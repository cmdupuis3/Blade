// Mixed-parallelism (hybrid backend) tests — MixedParallelismPlan.md.
// One source per case; the hybrid clause is INERT with gates off (the
// serial/omp oracle comes from the same source), and the hybrid build is
// differentially compared under mpiexec -n {1,3} × OMP_NUM_THREADS {1,4}
// (SPMD + rank-0 prints make output independent of both P and T).
// Skips cleanly without mpiexec, like MpiTests.
module Blade.Tests.HybridTests

open System
open System.IO
open Blade
open Blade.Lowering
open Blade.CodeGen
open Blade.Build
open Blade.Tests.TestHarness

let runHybridTests () =
    printHeader "Mixed Parallelism (hybrid) Tests"
    // The `where mpi, omp(...)` cases below assert the OMP half of the hybrid
    // reaches codegen. `BLADE_OMP_THREADS=1|0|off` (a BUILD knob,
    // CodeGen.ompThreadEmissionEnabled, meant to be set globally on a serial
    // deployment box) suppresses exactly that half -- MPI is out of its scope --
    // so an ambient setting would make these assertions fail for a reason that
    // is not a regression. Pinned unset for the block; restored on exit.
    use _ompThreads =
        let prior = System.Environment.GetEnvironmentVariable("BLADE_OMP_THREADS")
        System.Environment.SetEnvironmentVariable("BLADE_OMP_THREADS", null)
        { new System.IDisposable with
            member _.Dispose() = System.Environment.SetEnvironmentVariable("BLADE_OMP_THREADS", prior) }
    let mutable passed = 0
    let mutable failed = 0
    let check (name: string) (condition: bool) (detail: string) =
        if condition then
            printfn "  PASS: %s" name
            passed <- passed + 1
        else
            printfn "  FAIL: %s — %s" name detail
            failed <- failed + 1

    let outDir = "./generated_cpp_tests"
    if not (Directory.Exists outDir) then Directory.CreateDirectory outDir |> ignore
    let normalize (s: string) =
        s.Split('\n')
        |> Array.filter (fun l -> not (l.Contains "completed in"))
        |> Array.map (_.TrimEnd())
        |> String.concat "\n"
        |> fun x -> x.Trim()
    let codegenOf (testName: string) (src: string) : Result<string, string> =
        match lower src with
        | Error e -> Error ($"lower: {e}")
        | Ok ir -> Ok (fst (CodeGen.genSelfContainedProgramFromIR ir testName))
    let compileRunSerial (testName: string) (src: string) : Result<string, string> =
        match codegenOf testName src with
        | Error e -> Error e
        | Ok cpp ->
            CodeGen.deployRuntimeHeaders outDir
            let f = Path.Combine(outDir, testName + ".cpp")
            File.WriteAllText(f, cpp)
            match compileCpp f outDir with
            // Preserve the "Skipped: ..." marker verbatim so callers can tell a
            // toolchain skip from a genuine compile failure by the failure's type (BuildFailure.isSkip).
            // Wrapping it in "compile: ..." destroyed that distinction.
            | Error e when Blade.Build.BuildFailure.isSkip e -> Error (Blade.Build.BuildFailure.text e)
            | Error e -> Error ($"compile: {e}")
            | Ok exe ->
                match runExecutable exe with
                | Ok (0, out) -> Ok out
                | Ok (code, out) -> Error ($"exit {code}: {(out.Substring(0, min 200 out.Length))}")
                | Error e -> Error (Blade.Build.BuildFailure.text e)

    // ---------------------------------------------------------------
    // 1. Parse-level order table
    // ---------------------------------------------------------------
    printfn "\n--- order table (parse) ---"
    let parseErrOf (src: string) : string =
        match Parser.parseProgram src with
        | Error e -> e.Message
        | Ok _ -> ""
    let kernelWith (clause: string) =
        $"let f = lambda(x, y) where comm(x, y), {clause} -> x * y\n"
    check "mpi, omp accepted" (parseErrOf (kernelWith "mpi, omp(x: 1)") = "") (parseErrOf (kernelWith "mpi, omp(x: 1)"))
    check "mpi, cuda accepted" (parseErrOf (kernelWith "mpi, cuda(block: 64)") = "") (parseErrOf (kernelWith "mpi, cuda(block: 64)"))
    check "omp, mpi rejected with steering"
        ((parseErrOf (kernelWith "omp(x: 1), mpi")).Contains "did you mean `where mpi, omp(...)`")
        (parseErrOf (kernelWith "omp(x: 1), mpi"))
    check "omp, cuda rejected (one iteration space, two owners)"
        ((parseErrOf (kernelWith "omp(x: 1), cuda(block: 64)")).Contains "cannot be both OpenMP-host and CUDA-device")
        (parseErrOf (kernelWith "omp(x: 1), cuda(block: 64)"))
    check "cuda-first rejected (device owns the leaf)"
        ((parseErrOf (kernelWith "cuda(block: 64), omp(x: 1)")).Contains "nothing nests inside a device kernel")
        (parseErrOf (kernelWith "cuda(block: 64), omp(x: 1)"))
    check "duplicate mpi rejected" ((parseErrOf (kernelWith "mpi, mpi")).Contains "twice") ""
    check "three strategies rejected"
        ((parseErrOf (kernelWith "mpi, omp(x: 1), cuda(block: 64)")).Contains "At most two")
        (parseErrOf (kernelWith "mpi, omp(x: 1), cuda(block: 64)"))

    // ---------------------------------------------------------------
    // 2. Gate-off inertness: `mpi, omp` with gates off ==
    //    the plain omp kernel, byte-identical C++.
    // ---------------------------------------------------------------
    printfn "\n--- degradation: hybrid == omp-only with gates off ---"
    let denseSrc (clause: string) = sprintf """
type RIdx = Idx<4>
type CIdx = Idx<3>
let A: Array<Float64 like RIdx, CIdx> = [
    [1.0, 2.0, 3.0],
    [2.0, 4.0, 6.0],
    [4.0, 3.0, 2.0],
    [5.0, 5.0, 5.0]]
let R = method_for(A) <@> lambda(x) where %s -> x * 2.0 + 1.0 |> compute
"""
                                        clause
    // Same testName for both: it is embedded in the emitted timing line,
    // and the comparison must be over the CODE, not the label.
    (match codegenOf "hyb_degrade" (denseSrc "mpi, omp(x: 1)"),
           codegenOf "hyb_degrade" (denseSrc "omp(x: 1)") with
     | Ok a, Ok b ->
         check "gates off: `mpi, omp` emits byte-identical C++ to `omp`" (a = b)
             ($"lengths {a.Length} vs {b.Length}")
     | Error e, _ | _, Error e -> check "gates off degradation" false e)

    // ---------------------------------------------------------------
    // 3. mpi+cuda over a DENSE rectangular nest: loud not-yet-emitted
    //    guard (the simplicial hybrid IS emitted — tested below); codegen
    //    only, no nvcc needed.
    // ---------------------------------------------------------------
    printfn "\n--- mpi+cuda dense: loud not-yet-emitted guard ---"
    (try
        try
            CodeGen.setCudaEmitMode true
            CodeGen.setMpiEmitMode true
            match lower (denseSrc "mpi, cuda(block: 64)") with
            | Error e -> check "mpi+cuda dense lowers" false e
            | Ok ir ->
                (try
                    CodeGen.genSelfContainedProgramFromIR ir "hyb_mpicuda_dense" |> ignore
                    check "mpi+cuda dense: loud not-yet-emitted guard" false "codegen succeeded?"
                 with ex ->
                    check "mpi+cuda dense: loud not-yet-emitted guard"
                        (ex.Message.Contains "dense rectangular nests") ex.Message)
        finally
            CodeGen.setCudaEmitMode false
            CodeGen.setMpiEmitMode false
     with ex -> check "mpi+cuda dense guard" false ex.Message)

    // ---------------------------------------------------------------
    // 4. Hybrid differentials (need mpiexec; skip otherwise): dense,
    //    simplicial comoment, and <&!> co-fusion — serial oracle vs
    //    mpiexec -n {1,3} × OMP_NUM_THREADS {1,4}.
    // ---------------------------------------------------------------
    printfn "\n--- hybrid differentials (mpi outer, omp inner) ---"
    let simplicialSrc (clause: string) = sprintf """
type VarIdx = Idx<4>
type TimeIdx = Idx<3>
let A: Array<Float64 like VarIdx, TimeIdx> = [
    [1.0, 2.0, 3.0],
    [2.0, 4.0, 6.0],
    [4.0, 3.0, 2.0],
    [5.0, 5.0, 5.0]]
let m2 = method_for(A, A) <@> lambda(x: Array<Float64 like TimeIdx>, y: Array<Float64 like TimeIdx>) where comm(x, y), %s -> prodsum(x, y) / 3.0 |> compute
"""
                                             clause
    let cofuseSrc (clause: string) = sprintf """
type RIdx = Idx<4>
type CIdx = Idx<3>
let A: Array<Float64 like RIdx, CIdx> = [
    [1.0, 2.0, 3.0],
    [2.0, 4.0, 6.0],
    [4.0, 3.0, 2.0],
    [5.0, 5.0, 5.0]]
let (u, v) = (method_for(A) <@> lambda(x) where %s -> x * 2.0 + 1.0) <&!> (method_for(A) <@> lambda(x) where %s -> x + 100.0) |> compute
"""
                                         clause clause
    // Probe the ENVIRONMENT here, up front, so that below this point a failure
    // of the serial oracle can be treated as a genuine failure rather than as
    // an ambiguous "maybe the toolchain is missing" skip.
    let hybCaps = Blade.Build.capabilities.Value
    if not hybCaps.HasGpp then
        SkipLines.skipf "  SKIP hybrid differentials: g++ not found"
    elif not Blade.Build.hasMpiLink.Value then
        SkipLines.skipf "  SKIP hybrid differentials: g++ cannot compile and link an MPI program"
    elif Blade.Build.mpiexecPath.Value.IsNone then
        SkipLines.skipf "  SKIP hybrid differentials: mpiexec not found"
    else
        let hybridDifferential (label: string) (src: string) (expectMarkers: (string * string) list) =
            match compileRunSerial ($"hyb_{label}_ref") src with
            // A missing toolchain is a SKIP; a lowering error, a compile failure,
            // or a nonzero exit of the ORACLE side is a FAILURE. Previously every
            // oracle error printed SKIP, which silently DELETED the differential:
            // the whole set of hybrid-vs-serial assertions for this case just
            // stopped running, and the block still reported all-green. The
            // hybrid side already used the skip test for exactly this distinction;
            // this applies the same rule to the oracle side.
            | Error e when Blade.Tests.Runner.isSkipNote e ->
                SkipLines.skipf "  SKIP hybrid %s: serial reference unavailable (%s)" label e
            | Error e ->
                check ($"hybrid {label}: serial reference builds and runs") false e
            | Ok refOut when String.IsNullOrWhiteSpace (normalize refOut) ->
                // An empty oracle makes every `normalize out = normalize refOut`
                // comparison below a vacuous "" = "".
                check ($"hybrid {label}: serial reference produced output") false
                    "serial reference printed nothing -- nothing to differentiate against"
            | Ok refOut ->
                try
                    try
                        CodeGen.setMpiEmitMode true
                        match codegenOf ($"hyb_{label}_mpi") src with
                        | Error e -> check ($"hybrid {label}: lowers under gate") false e
                        | Ok cpp ->
                            for (what, marker) in expectMarkers do
                                check ($"hybrid {label}: {what}") (hasOmpPin cpp marker)
                                    ($"marker '{marker}' missing")
                            CodeGen.deployRuntimeHeaders outDir
                            let f = Path.Combine(outDir, $"hyb_{label}_mpi.cpp")
                            File.WriteAllText(f, cpp)
                            (match compileCpp f outDir with
                             | Error e ->
                                 if Blade.Build.BuildFailure.isSkip e then SkipLines.skipf "  SKIP hybrid %s (compile skipped): %s" label (Blade.Build.BuildFailure.text e)
                                 else check ($"hybrid {label}: compiles") false (Blade.Build.BuildFailure.text e)
                             | Ok exe ->
                                 for ranks in [1; 3] do
                                     for threads in ["1"; "4"] do
                                         let prior = Environment.GetEnvironmentVariable "OMP_NUM_THREADS"
                                         Environment.SetEnvironmentVariable("OMP_NUM_THREADS", threads)
                                         (try
                                             match runExecutableMpi ranks exe with
                                             | Ok (0, out) ->
                                                 check ($"hybrid {label}: -n {ranks} × OMP {threads} == serial")
                                                     (normalize out = normalize refOut)
                                                     ($"hybrid: {((normalize out).Substring(0, min 160 (normalize out).Length))}")
                                             | Ok (code, out) ->
                                                 check ($"hybrid {label}: -n {ranks} × OMP {threads} runs") false
                                                     ($"exit {code}: {(out.Substring(0, min 160 out.Length))}")
                                             | Error e -> check ($"hybrid {label}: -n {ranks} × OMP {threads} runs") false (Blade.Build.BuildFailure.text e)
                                          finally
                                             Environment.SetEnvironmentVariable("OMP_NUM_THREADS", prior)))
                    finally
                        CodeGen.setMpiEmitMode false
                with ex -> check ($"hybrid {label}") false ex.Message
        hybridDifferential "dense" (denseSrc "mpi, omp(x: 1)")
            [ ("thread-aware MPI init", "MPI_THREAD_FUNNELED")
              ("omp pragma present", "#pragma omp")
              ("slab decomposition present", "__blade_mpi_lo_") ]
        hybridDifferential "simplicial" (simplicialSrc "mpi, omp(x: 1)")
            [ ("thread-aware MPI init", "MPI_THREAD_FUNNELED")
              ("cell-range pragma", "#pragma omp parallel for")
              ("packed cell-range loop", "__blade_c") ]
        hybridDifferential "cofuse" (cofuseSrc "mpi, omp(x: 1)")
            [ ("thread-aware MPI init", "MPI_THREAD_FUNNELED")
              ("shared-slab omp pragma", "#pragma omp")
              ("shared slab bounds", "__blade_mpi_lo_") ]
        // Pure-mpi keeps plain MPI_Init byte-for-byte (regen-diff discipline).
        (try
            try
                CodeGen.setMpiEmitMode true
                match codegenOf "hyb_puretest" (simplicialSrc "mpi") with
                | Ok cpp ->
                    check "pure mpi: keeps MPI_Init (no thread-aware init)"
                        (cpp.Contains "MPI_Init(&argc, &argv);" && not (cpp.Contains "MPI_THREAD_FUNNELED")) ""
                | Error e -> check "pure mpi: lowers" false e
            finally
                CodeGen.setMpiEmitMode false
         with ex -> check "pure mpi init check" false ex.Message)
        // Co-fusion inner-backend agreement under <&!>: mixed omp/serial
        // inner rejects with steering.
        (try
            try
                CodeGen.setMpiEmitMode true
                let mixedSrc = """
type RIdx = Idx<4>
type CIdx = Idx<3>
let A: Array<Float64 like RIdx, CIdx> = [
    [1.0, 2.0, 3.0],
    [2.0, 4.0, 6.0],
    [4.0, 3.0, 2.0],
    [5.0, 5.0, 5.0]]
let (u, v) = (method_for(A) <@> lambda(x) where mpi, omp(x: 1) -> x * 2.0) <&!> (method_for(A) <@> lambda(x) where mpi -> x + 1.0) |> compute
"""
                match lower mixedSrc with
                | Error e -> check "cofuse mixed-inner: lowers" false e
                | Ok ir ->
                    let (cpp, warnings) = CodeGen.genSelfContainedProgramFromIR ir "hyb_mixed_inner"
                    let combined = cpp + "\n" + String.concat "\n" warnings
                    check "cofuse mixed-inner under <&!>: loud agreement reject"
                        (combined.Contains "mixed serial/omp INNER")
                        (combined.Substring(0, min 300 combined.Length))
            finally
                CodeGen.setMpiEmitMode false
         with ex ->
            check "cofuse mixed-inner under <&!>: loud agreement reject"
                (ex.Message.Contains "mixed serial/omp INNER") ex.Message)

    // ---------------------------------------------------------------
    // 5. MPI/CUDA (phase 3): rank-scoped device launches over packed
    // cell-ranges + cell-range Allgatherv. Needs nvcc + GPU + cl.exe +
    // mpiexec; skips cleanly otherwise (CudaTests discipline). The .cu is
    // built as a self-contained MSVC DLL (nvcc -shared) linked directly by
    // the g++/-lmsmpi host.
    // ---------------------------------------------------------------
    printfn "\n--- mpi+cuda (phase 3): rank-scoped simplicial launches ---"
    (let caps = Blade.Build.capabilities.Value
     let mpicudaSrc (clause: string) = sprintf """
type NIdx = Idx<6>
let A: Array<Float64 like NIdx> = [1.0, 2.0, 4.0, 8.0, 16.0, 32.0]
let m2 = method_for(A, A) <@> lambda(x, y) where comm(x, y), %s -> x * y |> compute
"""
                                          clause
     if not (caps.HasNvcc && caps.HasGpu && caps.HasCl) then
         SkipLines.skipf "  SKIP mpi+cuda: requires nvcc + GPU + cl.exe (nvcc=%b, gpu=%b, cl=%b)" caps.HasNvcc caps.HasGpu caps.HasCl
     elif not caps.HasGpp then
         // The host half of the hybrid build (and the serial oracle) is g++.
         SkipLines.skipf "  SKIP mpi+cuda: g++ not found (host half of the hybrid build)"
     elif not Blade.Build.hasMpiLink.Value then
         SkipLines.skipf "  SKIP mpi+cuda: g++ cannot compile and link an MPI program"
     elif Blade.Build.mpiexecPath.Value.IsNone then
         SkipLines.skipf "  SKIP mpi+cuda: mpiexec not found"
     else
         match compileRunSerial "hyb_mpicuda_ref" (mpicudaSrc "mpi, cuda(block: 64)") with
         // Toolchain absence is already ruled out by the gates above, so a
         // failing oracle here is a real failure, not a skip. (It used to print
         // SKIP, which deleted every mpi+cuda assertion below it.)
         | Error e when Blade.Tests.Runner.isSkipNote e -> SkipLines.skipf "  SKIP mpi+cuda: serial reference unavailable (%s)" e
         | Error e -> check "mpi+cuda: serial reference builds and runs" false e
         | Ok refOut when String.IsNullOrWhiteSpace (normalize refOut) ->
             check "mpi+cuda: serial reference produced output" false
                 "serial reference printed nothing -- nothing to differentiate against"
         | Ok refOut ->
             try
                 try
                     CodeGen.setMpiEmitMode true
                     CodeGen.setCudaEmitMode true
                     match lower (mpicudaSrc "mpi, cuda(block: 64)") with
                     | Error e -> check "mpi+cuda: lowers under both gates" false e
                     | Ok ir ->
                         let (cpp, _) = CodeGen.genSelfContainedProgramFromIR ir "hyb_mpicuda"
                         match CodeGen.getCudaFileContent () with
                         | None -> check "mpi+cuda: emits a .cu" false "no cuda kernels collected"
                         | Some cu ->
                             check "mpi+cuda: rank-scoped kernel (lo/hi range params)"
                                 (cu.Contains "__blade_rlo" && cu.Contains "__blade_rhi") ""
                             check "mpi+cuda: per-rank device selection"
                                 (cu.Contains "cudaSetDevice") ""
                             check "mpi+cuda: dllexport'd wrapper (DLL build)"
                                 (cu.Contains "__declspec(dllexport)") ""
                             check "mpi+cuda: host restores pool via cell-range Allgatherv"
                                 (cpp.Contains "MPI_Allgatherv" && cpp.Contains "__blade_mpi_lo_") ""
                             CodeGen.deployRuntimeHeaders outDir
                             let cppFile = Path.Combine(outDir, "hyb_mpicuda.cpp")
                             let cuFile = Path.Combine(outDir, "hyb_mpicuda.cu")
                             File.WriteAllText(cppFile, cpp)
                             File.WriteAllText(cuFile, cu)
                             (match compileCudaMpiHybrid cuFile cppFile outDir with
                              | Error e ->
                                  if Blade.Build.BuildFailure.isSkip e then SkipLines.skipf "  SKIP mpi+cuda (compile skipped): %s" (Blade.Build.BuildFailure.text e)
                                  else check "mpi+cuda: hybrid build (nvcc DLL + g++ host)" false (Blade.Build.BuildFailure.text e)
                              | Ok exe ->
                                  check "mpi+cuda: hybrid build (nvcc DLL + g++ host)" true ""
                                  for ranks in [1; 3] do
                                      (match runExecutableMpi ranks exe with
                                       | Ok (0, out) ->
                                           check ($"mpi+cuda: -n {ranks} == serial")
                                               (normalize out = normalize refOut)
                                               ($"hybrid: {((normalize out).Substring(0, min 160 (normalize out).Length))}")
                                       | Ok (code, out) ->
                                           check ($"mpi+cuda: -n {ranks} runs") false
                                               ($"exit {code}: {(out.Substring(0, min 200 out.Length))}")
                                       | Error e -> check ($"mpi+cuda: -n {ranks} runs") false (Blade.Build.BuildFailure.text e))
                                  // ONE FAILURE EXIT ACROSS THE DLL
                                  // (blade_dll_panic.hpp): with no visible
                                  // device every CUDA call in the kernels DLL
                                  // fails. The DLL used to check none of them
                                  // (an uninitialised slab came back as the
                                  // result); now the first failure is the
                                  // HOST's BL8005 through the panic the host
                                  // bound in -- one report, exit nonzero, and
                                  // rank 0's run record carrying the code.
                                  let recPath = Path.GetFullPath(Path.Combine(outDir, "hyb_mpicuda.record.json"))
                                  if File.Exists recPath then File.Delete recPath
                                  let priors =
                                      [ "CUDA_VISIBLE_DEVICES"; "BLADE_RUN_RECORD" ]
                                      |> List.map (fun k -> (k, Environment.GetEnvironmentVariable k))
                                  Environment.SetEnvironmentVariable("CUDA_VISIBLE_DEVICES", "-1")
                                  Environment.SetEnvironmentVariable("BLADE_RUN_RECORD", recPath)
                                  try
                                      match runExecutableMpi 1 exe with
                                      | Ok (code, out) ->
                                          let reports = out.Split('\n') |> Array.filter (fun l -> l.Contains "error[BL8005]") |> Array.length
                                          check "mpi+cuda: a device failure inside the DLL is the host's BL8005, reported once"
                                              (code <> 0 && reports = 1 && out.Contains "CUDA runtime call")
                                              ($"exit {code}: {(out.Substring(0, min 400 out.Length))}")
                                          check "mpi+cuda: the run record is written on the DLL-side failure, carrying BL8005"
                                              (File.Exists recPath
                                               && (File.ReadAllText recPath).Contains "\"status\":{\"ok\":false,\"code\":\"BL8005\"")
                                              (if File.Exists recPath then File.ReadAllText recPath else $"no file at {recPath}")
                                      | Error e -> check "mpi+cuda: no-device run" false (Blade.Build.BuildFailure.text e)
                                  finally
                                      for (k, p) in priors do Environment.SetEnvironmentVariable(k, p))
                 finally
                     CodeGen.setMpiEmitMode false
                     CodeGen.setCudaEmitMode false
             with ex -> check "mpi+cuda hybrid" false ex.Message)

    printStandaloneFooter "Mixed Parallelism (hybrid)" passed failed (SkipLines.take ())
    if failed > 0 then 1 else 0
