// Toolchain probing and C++/CUDA build orchestration for the Blade compiler:
// capability detection, compileCpp/compileCuda/compileCudaSplit, executable
// running, and the backend-requirement resolution shared by the CLI and the
// test harness.
module Blade.Build

open System
open System.IO
open System.Diagnostics
open System.Runtime.InteropServices

type Process = System.Diagnostics.Process
type ProcessStartInfo = System.Diagnostics.ProcessStartInfo

/// WHY A NATIVE BUILD OR RUN PRODUCED NOTHING (K17): the typed failure of every compile*/build*/run* function
/// below, in place of a sentence callers told apart by its text. Each case carries the fields a caller decides on
/// and the exact sentence that was printed before (`text`), so every printed line is byte for byte what it was.
/// A failure is CONSTRUCTED only by the named functions of the `BuildFailure` module (one per sentence shape),
/// so its fields and its text cannot disagree; callers match on the cases and print `BuildFailure.text e`.
type BuildFailure =
    /// Not attempted: the toolchain piece the program needs is absent, or the mode does not take it (memcheck x
    /// MPI / NetCDF / CUDA / device DLLs, no clang for BLADE_LLVM). Tests SKIP on it.
    | Skipped of reason: string
    /// A tool the requested mode needs is not usable (memcheck's clang64 or cl.exe with INCLUDE, mpiexec, nvcc or
    /// cl.exe for an emitted cuBLAS dispatch, a deployed llvm source that is missing).
    | ToolMissing of tool: string * text: string
    /// The tool ran and rejected its input: the tool, its exit code, its combined output (what
    /// CliCommands.backendRejection and Doctor read) and the sentence.
    | CompileFailed of tool: string * exitCode: int * output: string * text: string
    /// A compile or a run did not finish within its limit (seconds).
    | TimedOut of what: string * seconds: int * text: string
    /// A process could not be started, or a file step failed: the exception's message and the sentence.
    | ProcessError of what: string * message: string * text: string
    /// The printed sentence. The override exists for the test harness's interpolations (`$"...{e}"`); in src a
    /// message names its printer: `BuildFailure.text e`.
    override this.ToString() =
        match this with
        | Skipped why -> "Skipped: " + why
        | ToolMissing (_, t) | CompileFailed (_, _, _, t) | TimedOut (_, _, t) | ProcessError (_, _, t) -> t

/// The constructors of BuildFailure, one per sentence shape, and its readers.
module BuildFailure =
    /// The sentence a failure prints.
    let text (f: BuildFailure) : string = f.ToString()
    /// Not attempted (a test skips): "Skipped: <why>".
    let isSkip (f: BuildFailure) = match f with Skipped _ -> true | _ -> false
    /// A skip, or a tool an optional mode needs that is missing (what the memcheck tests skip on).
    let isSkipOrToolMissing (f: BuildFailure) = match f with Skipped _ | ToolMissing _ -> true | _ -> false
    /// The tool's own output of a rejected compile.
    let compilerOutput (f: BuildFailure) : string option =
        match f with CompileFailed (_, _, out, _) -> Some out | _ -> None
    /// A compile the SANITIZER toolchain rejected (its option or its runtime library is missing): a CompileFailed
    /// whose tool OUTPUT names the sanitizer. Read from the tool's own output, never from the sentence (whose
    /// Command line carries -fsanitize for every memcheck build). It is what a memcheck test skips on; any other
    /// rejection of a memcheck build is a failure of the generated code, and a test fails on it.
    let sanitizerUnavailable (f: BuildFailure) : bool =
        match f with
        | CompileFailed (_, _, out, _) ->
            out.Contains("sanitize", StringComparison.OrdinalIgnoreCase) || out.Contains("clang_rt", StringComparison.OrdinalIgnoreCase)
        | _ -> false

    let skipped (why: string) = Skipped why
    let toolMissing (tool: string) (sentence: string) = ToolMissing (tool, sentence)
    /// A subprocess that exited non-zero (runProc): "<exe> failed (exit N):\n<output>\nCommand: <exe> <args>".
    let processFailed (exe: string) (args: string) (exitCode: int) (output: string) =
        CompileFailed (exe, exitCode, output, $"{exe} failed (exit {exitCode}):\n{output}\nCommand: {exe} {args}")
    /// A subprocess past its limit (runProc): "<exe> timed out".
    let processTimedOut (exe: string) (timeoutMs: int) = TimedOut (exe, timeoutMs / 1000, $"{exe} timed out")
    /// A subprocess that could not run (runProc): "<exe> exception: <message>".
    let processException (exe: string) (message: string) = ProcessError (exe, message, $"{exe} exception: {message}")
    /// g++ rejected the program, with its output and the command (or the "with no output" twin).
    let gppFailed (exitCode: int) (output: string) (args: string) =
        if String.IsNullOrWhiteSpace output then
            CompileFailed ("g++", exitCode, output, $"Compilation failed (exit {exitCode}) with no output. Command: g++ {args}")
        else
            CompileFailed ("g++", exitCode, output, $"Compilation failed (exit {exitCode}):\n{output}\nCommand: g++ {args}")
    /// g++ past its 300 s limit.
    let gppTimedOut () = TimedOut ("g++", 300, "Compilation timed out after 300s")
    /// The g++ build could not run: the exception and its stack.
    let gppException (ex: exn) = ProcessError ("g++", ex.Message, $"Compilation exception: {ex.Message}\n{ex.StackTrace}")
    /// nvcc rejected the program (or the "with no output" twin, which names the command).
    let nvccFailed (exitCode: int) (output: string) (args: string) =
        if String.IsNullOrWhiteSpace output then
            CompileFailed ("nvcc", exitCode, output, $"CUDA compilation failed (exit {exitCode}) with no output. Command: nvcc {args}")
        else
            CompileFailed ("nvcc", exitCode, output, $"CUDA compilation failed (exit {exitCode}):\n{output}")
    /// nvcc past its 120 s limit.
    let nvccTimedOut () = TimedOut ("nvcc", 120, "CUDA compilation timed out after 120s")
    /// The nvcc build could not run.
    let nvccException (ex: exn) = ProcessError ("nvcc", ex.Message, $"CUDA compilation exception: {ex.Message}\n{ex.StackTrace}")
    /// The memcheck build could not run.
    let memcheckException (ex: exn) = ProcessError ("memcheck", ex.Message, $"Memcheck compilation exception: {ex.Message}\n{ex.StackTrace}")
    /// A file step of the build failed: `sentence` names the file and the reason.
    let fileStepFailed (what: string) (message: string) (sentence: string) = ProcessError (what, message, sentence)
    /// The cuBLAS device half failed: the same failure, its sentence under "cuBLAS device build failed:".
    let cublasDeviceFailed (inner: BuildFailure) =
        let t = "cuBLAS device build failed:\n" + text inner
        match inner with
        | Skipped why -> ToolMissing ("nvcc", "cuBLAS device build failed:\nSkipped: " + why)
        | ToolMissing (tool, _) -> ToolMissing (tool, t)
        | CompileFailed (tool, code, out, _) -> CompileFailed (tool, code, out, t)
        | TimedOut (what, s, _) -> TimedOut (what, s, t)
        | ProcessError (what, m, _) -> ProcessError (what, m, t)
    /// A program run past its limit: what it printed before (`detail`).
    let runTimedOut (seconds: int) (detail: string) =
        TimedOut ("program", seconds, $"Execution timed out after {seconds}s ({detail})")
    /// An mpiexec run past its 60 s limit.
    let mpiRunTimedOut () = TimedOut ("mpiexec", 60, "Execution timed out after 60s (mpiexec)")
    /// A program could not be started.
    let runException (message: string) = ProcessError ("program", message, $"Execution exception: {message}")

// Backend capability detection + toolchain resolution.
//
// CUDA is a backend *mode*: which test targets the device is decided during
// codegen, so by compile time the backend requirement is *inferred* from
// the generated output (presence of device kernels), not declared per-test.
// Capabilities are advertised once at startup and intersected against each
// test's inferred requirement; an unsatisfiable requirement is SKIPPED with
// a reason, not failed. The host-compiler choice is a per-(platform,
// backend) resolution, never a per-test axis.

// Shared host-compiler optimization flags: ONE value, consumed by
// compileCppWithExtra AND by every test block that shells out to g++ on its
// own (tests/Differential.fs, Benchmarks.fs, OmpTests.fs, AllocTests.fs,
// OrbWreathTests.fs) via `Build.optFlags`, since Build.fs compiles first in
// Blade.fsproj. Excludes `-std=`, a per-site property (orb_wreath_tests.cpp
// needs c++20).
//
// `-march=native` lets GCC use the build machine's full ISA. BLADE_MARCH
// makes that reproducible:
//   unset  -> `native` (default)
//   `off`  -> no -march flag (portable / cross-machine repro)
//   other  -> `-march=<value>` verbatim (e.g. `skylake`, `x86-64-v3`)
//
// `-ffp-contract` defaults to `fast` (FMA on): Blade is FAST BY DEFAULT, and
// floating-point reproducibility is the opt-in (formalism 2.4, "Fast by
// default"). Contraction fuses a*b+c into one rounding, so a default build
// may round differently from the interpreter (src/Interp/Numerics.fs is
// bit-pinned to non-FMA scalar semantics); that is outside the cross-lane
// contract by design. The reproducible modes are `where repro` per function
// (BLADE_REPRO_FN: noinline + -ffp-contract=off on the body),
// `BLADE_FP_CONTRACT=off` per build, and the differential harnesses, which
// PIN `BLADE_FP_CONTRACT=off` for their own runs (tests/InterpDiff.fs,
// tests/DiffOracle.fs) -- byte-identity is a property of those gates and of
// builds that ask for it, not of default user builds.
//   unset  -> `fast` (default: FMA on)
//   other  -> `-ffp-contract=<value>` verbatim (`fast` | `on` | `off`)
// The `fma(a, b, c)` intrinsic is the explicit, lane-identical form: it is its
// own IR node rendered std::fma / Math.FusedMultiplyAdd / llvm.fma.f64, so it
// fuses under `off` and cannot be unfused under `fast` -- write it where the
// single rounding IS the algorithm (error-free transformations, double-double).
//
// `-fno-math-errno` is unconditional and is a VECTORIZATION flag, not a
// fast-math one. Without it GCC must treat `sqrt` (and fabs/floor/ceil/trunc/
// round) as a call that may write the global `errno`, which is a side effect no
// vector form can reproduce -- so a `sqrt(a)` map over an array does not
// vectorize at all under `-O3 -march=native`. With it the same loop reports
// "loop vectorized using 32 byte vectors". The dropped side effect is
// unobservable here: `src/cpp/` never reads `errno`, and the VALUES are
// untouched (IEEE-754 sqrt is correctly rounded either way), so this is
// bit-exact and safe for the byte-identity differential gates.
//
// `-fno-trapping-math` is unconditional and is the other half of that
// vectorization (G427): `-fno-math-errno` is enough for `sqrt` only. GCC's
// vector floor / ceil / trunc / round, and turning an `if` around
// floating-point arithmetic into a select, also need to know that no
// operation's exception FLAG is observed, or the loop stays scalar. Nothing
// in `src/cpp/` reads the flags or unmasks a trap; no VALUE changes (every
// operation is still the IEEE one, in the written association), so the
// byte-identity gates keep it. Measured 2026-12-14 (bench/mypi, medians of 5):
// the two wavefront programs, whose loops divide and `floor`, 1.8x.
//
// `-fwrapv` is unconditional and is a SEMANTICS flag: Blade's Int32/Int64
// arithmetic wraps (two's complement), in every lane. The interpreter wraps
// because .NET integer arithmetic is unchecked (src/Interp/Numerics.fs
// computeReal); the LLVM lane wraps because EmitLlvm puts no `nsw`/`nuw` on
// integer instructions. Without the flag, signed overflow is undefined in
// C++ and g++ -O3 uses that: it folds `x + 1 > x` to `true`, so the compiled
// program disagreed with the interpreter at the maximum
// (tests/corpus/functions/133). The cost is the loop optimizations that
// assume a signed counter cannot overflow, and Blade's generated loops count
// with unsigned `size_t`, which wraps anyway. Measured 2026-09-22 (g++, -O3
// -march=native, 7 interleaved runs, medians): an Int64 polynomial reduce over
// 6e7 cells, a 3e7-step Int64 LCG recurrence and a 4001 x 3999 Int64 outer
// product with partial folds ran 0.98-1.00x the old time; examples/03
// assembles byte-identically and examples/01 differs only in instruction
// order. Division is NOT covered: `x / 0` and `MIN / -1` stay faults in both
// lanes, not wrapped values.
//
// These are FUNCTIONS, not module-level values, so a harness may set the
// env var mid-process and have it honored by the next compile -- a
// module-level `let` would freeze the default at first touch.
//
// The CUDA paths below stay at -O2: nvcc translates host flags for its host
// compiler (cl.exe on Windows) and -march does not pass through cleanly there.

/// The `-march=` fragment (leading space included, or "" when disabled).
let private marchFlag () =
    match Knobs.raw Knobs.march with
    | null | "" -> " -march=native"
    | v when v.Trim().ToLowerInvariant() = "off" -> ""
    | v -> $" -march={v.Trim()}"

/// The `-ffp-contract=` fragment (leading space included).
let private fpContractFlag (mode: string) =
    $" -ffp-contract={mode}"

/// The first line of `g++ --version`, "" when g++ does not answer. Memoized for the process, as `gppIdentity`
/// (which reads it) is.
let private gppVersionLine : Lazy<string> =
    lazy (
        try
            let psi = ProcessStartInfo("g++", "--version")
            psi.RedirectStandardOutput <- true
            psi.RedirectStandardError <- true
            psi.UseShellExecute <- false
            psi.CreateNoWindow <- true
            use proc = Blade.Nullness.startProcess psi
            let out = Blade.Runtime.readToEndOffPool proc.StandardOutput
            Blade.Runtime.readToEndOffPool proc.StandardError |> ignore
            proc.WaitForExit(10000) |> ignore
            match out.Result.Split('\n') |> Array.tryHead with
            | Some l -> l.Trim()
            | None -> ""
        with _ -> "")

/// The version (major, minor) in a `g++ --version` line: the first dotted number outside the parentheses (the
/// vendor's note, `(Ubuntu 14.2.0-4ubuntu2) 14.2.0`). None for a clang that answers to the name, or an unknown
/// spelling.
let internal gppVersionOf (versionLine: string) : (int * int) option =
    if versionLine.Contains "clang" then None
    else
        let bare = System.Text.RegularExpressions.Regex.Replace(versionLine, @"\([^)]*\)", " ")
        let m = System.Text.RegularExpressions.Regex.Match(bare, @"(?<![\w.])(\d+)\.(\d+)")
        if m.Success then Some (int m.Groups[1].Value, int m.Groups[2].Value) else None

/// The major version alone.
let internal gppMajorOf (versionLine: string) : int option =
    gppVersionOf versionLine |> Option.map fst

/// THE g++ 15 / 16 PERMUTATION FAULT (gap G780; the account is in src/cpp/blade_portability.hpp, which turns the
/// faulty pass off in the source, for programs compiled by hand). The same option on Blade's own command line covers
/// the code of the standard headers that come before that pragma. For g++ 15 and later, no upper bound: no fixed
/// release is known. BLADE_GCC_PERM_GUARD=off drops both guards.
/// The option turns the pass off for the whole unit, so the define beside it tells the header to leave its pragma out:
/// g++ compiles a program less well when that pragma reaches it through the precompiled prelude (gap G1154:
/// bench/rvsearch 2.05 s against 1.5 s).
let internal permutationGuardFlagsFor (setting: string) (major: int option) : string =
    match setting, major with
    | ("off" | "0"), _ -> " -DBLADE_KEEP_FORWPROP"
    | _, Some n when n >= 15 -> " -fno-tree-forwprop -DBLADE_KEEP_FORWPROP"
    | _ -> ""

/// THE g++ 15.0 to 15.2 ALTERNATING-FMA FAULT (gap G1066, GCC PR 124802; the default g++ of Ubuntu 26.04 is 15.2).
/// Under `-ffp-contract=fast` and an FMA -march, the vectorizer's pattern for `a * b -+ c` (vfmaddsub) takes a
/// permutation of a product for the product, so the program computes `(a*b) * (a*b) -+ c`, without a message. The
/// pattern asks for `fast`, so `on` (contraction inside one expression only) never reaches it. The flag comes after
/// `fpContractFlag`'s, and the last one counts. The header has the same guard for programs compiled by hand;
/// For GCC 15.0 through 15.2 the driver always defines BLADE_KEEP_FP_CONTRACT
/// so a precompiled header cannot override its decision (G1154).
let private contractPolicyFor (setting: string) (mode: string) (version: (int * int) option) =
    match version with
    | Some (15, minor) when minor < 3 ->
        match setting, mode with
        | ("off" | "0"), _ -> " -DBLADE_KEEP_FP_CONTRACT", mode
        | _, "fast" -> fpContractFlag "on" + " -DBLADE_KEEP_FP_CONTRACT", "on"
        | _ -> " -DBLADE_KEEP_FP_CONTRACT", mode
    | _ -> "", mode

let internal contractGuardFlagsFor setting mode version =
    contractPolicyFor setting mode version |> fst

/// The guards against the permutation faults of the g++ on PATH.
let private guardsFor setting mode version =
    let guard, effective = contractPolicyFor setting mode version
    permutationGuardFlagsFor setting (version |> Option.map fst) + guard, effective

let internal permutationGuardFlags () : string =
    guardsFor (Knobs.gccPermGuardMode ()) (Knobs.fpContractMode ()) (gppVersionOf gppVersionLine.Value) |> fst

/// BLADE_VECTOR_WIDTH=512: the preference for the whole program (leading space
/// included). `auto` needs no flag: the generator asks loop by loop. x86 only,
/// where g++ knows the option.
let private vectorWidthFlag () =
    let x86 =
        match System.Runtime.InteropServices.RuntimeInformation.ProcessArchitecture with
        | System.Runtime.InteropServices.Architecture.X64 | System.Runtime.InteropServices.Architecture.X86 -> true
        | _ -> false
    match Knobs.vectorWidthMode () with
    | Knobs.Width512 when x86 -> " -mprefer-vector-width=512"
    | _ -> ""

/// Host-compiler optimization flags shared by every g++ invocation.
/// Currently `-O3 -march=native -ffp-contract=fast -fno-math-errno
/// -fno-trapping-math -fwrapv` by default (see the env vars above; the errno,
/// trapping and wrapv flags are unconditional), and the permutation guards on a
/// g++ that needs them. Re-evaluated per call so harness env pins take effect.
let internal optFlagsAndContractFor setting mode version =
    let guards, effective = guardsFor setting mode version
    let flags = "-O3" + marchFlag () + fpContractFlag mode + " -fno-math-errno -fno-trapping-math -fwrapv" + vectorWidthFlag () + guards
    flags, effective

let private optFlagsAndContract () =
    optFlagsAndContractFor (Knobs.gccPermGuardMode ()) (Knobs.fpContractMode ()) (gppVersionOf gppVersionLine.Value)

let optFlags () = optFlagsAndContract () |> fst

// ---------------------------------------------------------------------------
// The BLADE_LLVM lane's gates (docs/plans/plan-llvm-backend.md section 5).
//
// FUNCTIONS, never module-level `let`s, for the reason stated above: a harness
// (or a sweep script) that pins BLADE_LLVM mid-process must have the pin
// honored on the next call.
// ---------------------------------------------------------------------------

/// Whether `blade run` / `compile` / `emit` try the direct LLVM back end first.
/// UNSET IS THE DEFAULT AND MEANS OFF: with the variable absent every lane in
/// the compiler behaves byte-for-byte as it did before the back end existed.
let llvmEnabled () : bool = Knobs.flag Knobs.llvm false

/// BLADE_MEMCHECK_CXX, the clang++ the memcheck profile tries before the
/// MSYS2 clang64 default: the raw value, untrimmed, when it is not empty.
let internal memcheckCxxOverride () : string option =
    match Knobs.raw Knobs.memcheckCxx with
    | Blade.Nullness.NullOrEmpty -> None
    | Blade.Nullness.NonEmpty overridden -> Some overridden

/// Optimization flags for the clang lane. `-O3` plus the SAME `BLADE_MARCH`
/// mapping the g++ lane uses, so an A/B between the two back ends compares
/// like with like. No `-ffp-contract`: LLVM IR contracts only where the
/// `contract` fast-math flag is present, and EmitLlvm emits none -- the
/// default emission is already byte-identity-shaped.
///
/// `-fno-math-errno` is carried for flag PARITY with `optFlags`, but measure
/// before crediting it: on this lane clang's input is a `.ll`, and the flag
/// only changes what the C FRONT END emits. It cannot retroactively annotate
/// declarations that are already in the IR, and `EmitLlvm.libmUnary` declares
/// `@sqrt` with `nofree nounwind willreturn` -- no `memory(none)` -- so LLVM
/// must still assume the call writes errno. A/B measured on a 1023-cell
/// `sqrt` map: the loop vectorizes with the flag NEITHER on nor off. Closing
/// the gap means emitting the attribute in EmitLlvm, not adding a flag here.
///
/// `-fwrapv` is carried for the same parity. The `.ll` half already wraps by
/// construction (EmitLlvm emits no `nsw`/`nuw`); the flag governs whatever C++
/// the clang driver still compiles on this lane.
let llvmOptFlags () = "-O3" + marchFlag () + " -fno-math-errno -fwrapv"

/// Let LLVM's loop vectorizer take an IN-ORDER floating-point reduction: the
/// loop body (the terms) runs packed and the accumulator still adds them one
/// at a time in ascending order, so every bit of the serial chain is kept --
/// this licenses nothing a `reassoc`-free `.ll` does not already say. g++ does
/// this by default; LLVM does it only with the flag, so without it an
/// unlicensed or BLADE_FP_REPRO=1 fold stayed wholly scalar in this lane while
/// the C++ lane vectorized its terms (bench gap G33: band's repro build, two
/// divisions per cell, 12.1 -> 4.7 ms with the checksum unchanged). The
/// vectorizer's cost model still decides per loop. Passed on the program's own
/// `.ll` compile only -- the shim and the tile core are C and keep their flags.
let llvmOrderedReductionsFlag = " -mllvm -force-ordered-reductions"

/// Turn a loop nest over a whole dense array into one loop. This lane's arrays
/// are one block, row after row, so a cell's place in `a * c + b` is the same
/// running number in every operand; the short rows of a 59 x 17 array no longer
/// cost a loop start and a scalar rest each. LLVM has the pass and leaves it
/// off; it runs it before unrolling and vectorizing, and only on a nest whose
/// indices appear together as `row * length + column`. Program `.ll` only.
let llvmLoopFlattenFlag = " -mllvm -enable-loop-flatten"

type HostPlatform = PWindows | PLinux | PMacOS

/// The environment's toolchain capabilities.
///
/// Every field is backed by its OWN memoized probe, forced on first read and
/// never again in the process. Property syntax at the call sites is unchanged
/// (`caps.HasGpp`), but the cost model is: a consumer pays only for the tools
/// it actually asks about. That matters because the probes are subprocess
/// launches on wildly different budgets (measured: g++ 167 ms, nvcc 138 ms,
/// cl 52 ms, `nvidia-smi -L` 510 ms) while the overwhelmingly common consumer
/// -- the CpuOnly / RequiresMpi arms of `resolveCompile`, i.e. every plain
/// `blade compile` / `blade run` -- reads `HasGpp` and nothing else. Probing
/// all four eagerly cost ~700 ms on every such invocation.
///
/// A "report the environment" consumer (the harness's end-of-run banner) does
/// legitimately read all four, and pays for all four, once.
[<Sealed>]
type Capabilities (platform: HostPlatform,
                   gpp: Lazy<bool>,
                   nvcc: Lazy<bool>,
                   cl: Lazy<bool>,
                   gpu: Lazy<bool>) =
    member _.Platform = platform
    member _.HasGpp   = gpp.Value
    member _.HasNvcc  = nvcc.Value
    member _.HasCl    = cl.Value      // cl.exe on PATH (the host compiler nvcc drives on Windows)
    member _.HasGpu   = gpu.Value     // a runnable CUDA device is present

/// Backend requirement inferred from generated source. `RequiresCuda` when
/// codegen emitted at least one device kernel; `RequiresMpi` when the program
/// includes <mpi.h> (needs the per-OS MPI link flag and mpiexec at run); `CpuOnly` otherwise.
type BackendReq = CpuOnly | RequiresCuda | RequiresMpi

/// Resolution of (capabilities, requirement) into a concrete compile action.
type CompilePlan =
    | UseGpp
    | UseNvcc                 // nvcc drives host compiler: cl.exe (Windows) / g++ (Linux)
    | SkipCompile of string   // human-readable reason

/// Probe whether a tool responds to a version/help query on PATH. Public:
/// `blade doctor` probes setup-adjacent tools (make, gfortran, git, coqc)
/// through the same helper rather than growing a twin.
let probeTool (exe: string) (args: string) : bool =
    try
        let psi = ProcessStartInfo(exe, args)
        psi.RedirectStandardOutput <- true
        psi.RedirectStandardError <- true
        psi.UseShellExecute <- false
        psi.CreateNoWindow <- true
        use proc = Blade.Nullness.startProcess psi
        // Drain to avoid pipe deadlock; we only care that it launched + exited.
        proc.StandardOutput.ReadToEnd() |> ignore
        proc.StandardError.ReadToEnd() |> ignore
        proc.WaitForExit(10000) |> ignore
        proc.ExitCode = 0
    with _ -> false

/// Marker-based tool probe: success = the tool launched and its combined
/// output contains `marker`, for tools whose exit codes are not
/// trustworthy as a presence signal (MS-MPI's mpiexec exits nonzero from a bare help query).
let private probeToolLoose (exe: string) (args: string) (marker: string) : bool =
    try
        let psi = ProcessStartInfo(exe, args)
        psi.RedirectStandardOutput <- true
        psi.RedirectStandardError <- true
        psi.UseShellExecute <- false
        psi.CreateNoWindow <- true
        use proc = Blade.Nullness.startProcess psi
        let out = proc.StandardOutput.ReadToEnd()
        let err = proc.StandardError.ReadToEnd()
        proc.WaitForExit(10000) |> ignore
        (out + err).IndexOf(marker, StringComparison.OrdinalIgnoreCase) >= 0
    with _ -> false

/// Probe for a runnable CUDA device: `nvidia-smi -L` lists devices and exits
/// 0 with a non-empty list when at least one GPU is present -- a proxy for a
/// real `cudaGetDeviceCount` probe that avoids compiling one.
let private probeGpu () : bool =
    try
        let psi = ProcessStartInfo("nvidia-smi", "-L")
        psi.RedirectStandardOutput <- true
        psi.RedirectStandardError <- true
        psi.UseShellExecute <- false
        psi.CreateNoWindow <- true
        use proc = Blade.Nullness.startProcess psi
        let out = proc.StandardOutput.ReadToEnd()
        proc.StandardError.ReadToEnd() |> ignore
        proc.WaitForExit(10000) |> ignore
        proc.ExitCode = 0 && out.Contains("GPU")
    with _ -> false

/// The host platform. A pure remap of `Platforms.os` -- the ONE detection
/// site -- so no subprocess is involved and it is computed eagerly wherever
/// a Capabilities is built.
let private hostPlatform () =
    match Platforms.os with
    | Platforms.Windows -> PWindows
    | Platforms.MacOS -> PMacOS
    | Platforms.Linux -> PLinux

// One memoized probe per tool, at module level so the memo outlives any
// individual Capabilities value (repeat `detectCapabilities ()` calls share
// them). `lazy` in F# is LazyThreadSafetyMode.ExecutionAndPublication, which
// is what the parallel test harness needs: at most one subprocess per tool per
// process, no matter how many threads ask at once.
//
// These stay probes-behind-lazies rather than cached booleans read from the
// environment: nothing here consults an env var, so the "env gates are
// functions" rule (marchFlag/fpContractFlag above, LinAlgPatterns' BLAS gate)
// is untouched -- a harness that pins BLADE_* mid-process still gets the pin
// honored, because those gates were never part of this record.
let private gppProbe  : Lazy<bool> = lazy (probeTool "g++" "--version")
let private nvccProbe : Lazy<bool> = lazy (probeTool "nvcc" "--version")
/// PATH presence of clang, for the BLADE_LLVM lane. Memoized alongside the
/// other tool probes and exempt from the "gates are functions" rule for the
/// same reason they are: it consults no environment variable, only whether a
/// tool answers.
let private clangPathProbe : Lazy<bool> = lazy (probeTool "clang" "--version")
let private clProbe   : Lazy<bool> = lazy (hostPlatform () = PWindows && probeTool "cl" "/?")
let private gpuProbe  : Lazy<bool> = lazy (probeGpu ())

/// Build the capability view. Free to call: it wires up the shared per-tool
/// lazies and runs no probe by itself.
let detectCapabilities () : Capabilities =
    Capabilities(hostPlatform (), gppProbe, nvccProbe, clProbe, gpuProbe)

/// Capabilities are environment-global; one shared view for every consumer.
let capabilities = lazy (detectCapabilities ())

/// Where a process launch looks for a tool given by bare name, in order: this
/// executable's directory, the working directory, on Windows the system
/// directories, then PATH.
let private toolSearchDirs () : string list =
    let exeDir =
        match Environment.ProcessPath with
        | null -> []
        | p -> Blade.Nullness.directoryOf p |> Option.toList
    let systemDirs =
        if Platforms.os = Platforms.Windows then
            [ Environment.SystemDirectory
              Environment.GetFolderPath(Environment.SpecialFolder.Windows) ]
        else []
    let pathDirs =
        match Environment.GetEnvironmentVariable "PATH" with
        | null -> []
        | p -> p.Split(Path.PathSeparator) |> Array.map (fun d -> d.Trim().Trim('"')) |> Array.toList
    exeDir @ [ Environment.CurrentDirectory ] @ systemDirs @ pathDirs
    |> List.filter (fun d -> d <> "")

/// The file a launch of `tool` runs: `tool` itself (as spelled) when it names
/// a file by path, else the full path of the first match in `dirs`. Windows
/// runs a name without an extension as `<name>.exe`. None when there is no
/// such file.
let internal resolveToolIn (dirs: string list) (tool: string) : string option =
    let spellings (p: string) =
        if Platforms.os <> Platforms.Windows then [ p ]
        elif Path.HasExtension p then [ p; p + ".exe" ]
        else [ p + ".exe" ]
    if tool = "" then None
    elif tool.IndexOfAny([| '/'; '\\' |]) >= 0 then
        spellings tool |> List.tryFind (fun p -> File.Exists p)
    else
        dirs
        |> List.collect (fun d -> spellings (Path.Combine(d, tool)))
        |> List.tryFind (fun p -> File.Exists p)
        |> Option.map (fun p -> Path.GetFullPath p)

/// `resolveToolIn` over the directories a launch searches.
let internal resolveTool (tool: string) : string option = resolveToolIn (toolSearchDirs ()) tool

let private msys2Clang = @"C:\msys64\clang64\bin\clang.exe"

/// The place besides PATH `resolveClang` looks, as a message says it.
let internal clangFallbackNote : string =
    if Platforms.os = Platforms.Windows then @" or at C:\msys64\clang64\bin" else ""

/// Resolve the clang that compiles the BLADE_LLVM lane's `.ll`, in the
/// documented order: the BLADE_LLVM_CLANG override (used VERBATIM, so a bad
/// value fails loudly instead of being silently replaced), then `clang` on
/// PATH, then the MSYS2 clang64 root the memcheck lane already depends on.
/// The PATH answer is the FULL PATH of the file found, so the clang that is
/// launched is the one `clangStamp` identifies.
/// A function, not a value: the override is an environment variable.
let resolveClang () : string option =
    match Knobs.raw Knobs.llvmClang with
    | null | "" ->
        if clangPathProbe.Value then Some (resolveTool "clang" |> Option.defaultValue "clang")
        else
            if Platforms.os = Platforms.Windows && File.Exists msys2Clang then Some msys2Clang else None
    | over -> Some (over.Trim())

/// Whether g++ is actually present and runnable on PATH. Delegates to the
/// same `probeTool "g++" "--version"` probe that resolveCompile/DiffOracle/
/// InterpDiff already consult (a hardcoded `true` would report a box
/// without g++ as a test FAILURE instead of a skip).
let checkGppAvailable () = capabilities.Value.HasGpp

/// Infer the backend requirement from generated source: CUDA codegen emits
/// `__global__`-qualified kernels, CPU codegen never does, so the inference
/// flips automatically once device kernels appear in the output.
let inferBackendReq (generatedSource: string) : BackendReq =
    if generatedSource.Contains("__global__") then RequiresCuda
    elif generatedSource.Contains("#include <mpi.h>") then RequiresMpi
    else CpuOnly

/// Resolve (capabilities, requirement) into a compile action. A test never
/// picks a compiler; it produces a BackendReq and this picks the toolchain.
/// MPI compiles with plain g++ (compileCpp appends the per-OS MPI link flag
/// when it sees the mpi.h include); a missing MPI import lib fails the g++
/// link loudly.
let resolveCompile (caps: Capabilities) (req: BackendReq) : CompilePlan =
    match req, caps.Platform with
    | CpuOnly, _ when not caps.HasGpp           -> SkipCompile "requires g++, not found"
    | CpuOnly, _                                -> UseGpp
    | RequiresMpi, _ when not caps.HasGpp       -> SkipCompile "requires g++, not found"
    | RequiresMpi, _                            -> UseGpp
    | RequiresCuda, _ when not caps.HasNvcc     -> SkipCompile "requires CUDA, nvcc not found"
    | RequiresCuda, PMacOS                      -> SkipCompile "CUDA unsupported on macOS"
    | RequiresCuda, PWindows when not caps.HasCl -> SkipCompile "requires CUDA, cl.exe not found (nvcc host compiler)"
    | RequiresCuda, _                           -> UseNvcc

/// Run a subprocess, capturing combined output. Shared by the split-compile
/// steps and the device-shim build (`buildCublasDevice`); Ok () on exit 0, else Error with the captured output.
let runProc (exe: string) (args: string) (timeoutMs: int) : Result<unit, BuildFailure> =
    try
        let psi = ProcessStartInfo(exe, args)
        psi.RedirectStandardOutput <- true
        psi.RedirectStandardError <- true
        psi.UseShellExecute <- false
        psi.CreateNoWindow <- true
        use proc = Blade.Nullness.startProcess psi
        let outT = Blade.Runtime.readToEndOffPool proc.StandardOutput
        let errT = Blade.Runtime.readToEndOffPool proc.StandardError
        if not (proc.WaitForExit(timeoutMs)) then
            (try proc.Kill true with _ -> ())
            Error (BuildFailure.processTimedOut exe timeoutMs)
        else
            let combined =
                [ if not (String.IsNullOrWhiteSpace outT.Result) then yield outT.Result
                  if not (String.IsNullOrWhiteSpace errT.Result) then yield errT.Result ]
                |> String.concat "\n"
            if proc.ExitCode = 0 then Ok ()
            else Error (BuildFailure.processFailed exe args proc.ExitCode combined)
    with ex -> Error (BuildFailure.processException exe ex.Message)

/// nvcc's HOST-compiler flags, one definition per role so every CUDA build
/// line agrees. `-fwrapv` rides every g++ host pass (Linux): integer
/// overflow WRAPS (formalism section 2.4), as on every other g++ line
/// (optFlags). MSVC (the Windows host) has no such flag and is documented as
/// outside that clause; `/Zc:preprocessor` is there because CCCL
/// (thrust/complex.h) refuses MSVC's traditional preprocessor.
let cudaSharedHostFlags (onWindows: bool) : string =
    if onWindows then "-shared -Xcompiler /Zc:preprocessor"
    else "-shared -Xcompiler -fPIC,-fwrapv"

/// Host flags for a whole-program `.cu` compile (compileCuda) and for the
/// `.cu` half of the split build (compileCudaSplit).
let cudaProgramHostFlags (onWindows: bool) : string =
    if onWindows then "-Xcompiler /Zc:preprocessor"
    else "-Xcompiler -Werror=float-conversion,-Werror=narrowing,-fwrapv"

/// nvcc's DEVICE contraction flag (leading space included, or ""). nvcc fuses
/// `a*b + c` in device code unless told not to (`-fmad=true` is its default),
/// so a build that does not contract passes `-fmad=false`; a contracting build
/// adds nothing. `Knobs.fpContracting` is the reading, so the device follows
/// BLADE_FP_CONTRACT exactly where the host lanes do.
let cudaContractFlag () : string =
    if Knobs.fpContracting () then "" else " -fmad=false"

// The nvcc command lines that compile DEVICE code, one function each, so
// `blade test build-lines` can read them without a GPU. The host-only `.cpp`
// half and the link step of the split build (compileCudaSplit) carry no device
// code to contract and take no such flag.

/// The cuBLAS shim's shared library (buildCublasDevice).
let internal cublasDeviceArgs (onWindows: bool) (libFile: string) (cuFile: string) : string =
    $"-std=c++17 -O2{cudaContractFlag ()} {cudaSharedHostFlags onWindows} -o \"{libFile}\" \"{cuFile}\" -lcublas"

/// A whole-program `.cu` (compileCuda).
let internal cudaProgramArgs (onWindows: bool) (exeFile: string) (cuFile: string) : string =
    $"-std=c++17 -O2{cudaContractFlag ()} {cudaProgramHostFlags onWindows} -o \"{exeFile}\" \"{cuFile}\""

/// The `.cu` half of the split build (compileCudaSplit). `/Zc:preprocessor`:
/// CCCL refuses MSVC's traditional preprocessor. `-fwrapv`: integer overflow
/// WRAPS on every g++ host half (optFlags); MSVC has no such flag.
let internal cudaObjectArgs (onWindows: bool) (objFile: string) (cuFile: string) : string =
    let host = if onWindows then "/Zc:preprocessor" else "-fwrapv"
    $"-std=c++17 -O2{cudaContractFlag ()} -Xcompiler {host} -c -o \"{objFile}\" \"{cuFile}\""

/// The device DLL of the hybrid MPI + CUDA build (compileCudaMpiHybrid).
let internal cudaSharedArgs (onWindows: bool) (libFile: string) (cuFile: string) : string =
    $"-std=c++17 -O2{cudaContractFlag ()} {cudaSharedHostFlags onWindows} -o \"{libFile}\" \"{cuFile}\""

/// The include line a cuBLAS-dispatching program carries, analogous to the
/// `blade_linalg.hpp` / `blade_lapack.hpp` sniffs below: codegen writes it
/// exactly when `LinAlgPatterns.resolveNodeRoute` picked the device backend.
let private cublasShimInclude = "#include \"blade_linalg_cuda.hpp\""

/// Builds the DEVICE half of a cuBLAS-dispatching program and returns the
/// link input the host compile needs. A separate translation unit is
/// required because g++ (mingw-w64 on Windows) cannot include
/// `<cuda_runtime.h>` / `<cublas_v2.h>`, so the shim's definitions are
/// compiled by nvcc and reached across an unmangled `extern "C"` boundary.
/// On Windows it is a shared library, not an object: nvcc drives cl.exe,
/// so a device object would carry the MSVC ABI against the host's MinGW
/// ABI -- linking them directly is the fragility `compileCudaSplit` warns
/// about. Instead the nvcc half is a self-contained DLL with dllexport'd
/// `extern "C"` entry points that MinGW links via the export table, so the
/// ABI boundary is the C-ABI call alone.
///
/// The `.cu` is generated here (just an `#include` of the deployed shim
/// header) since it is build plumbing with no per-program content. A
/// missing toolchain is a hard error, not a skip: codegen already emitted
/// `blade_cuda_*` calls under an explicitly-set `BLADE_CUBLAS`, so failing
/// loudly here mirrors `blade_linalg.hpp`'s `#error` guarantee.
let buildCublasDevice (cppFullPath: string) : Result<string, BuildFailure> =
    let caps = capabilities.Value
    if not caps.HasNvcc then
        Error (BuildFailure.toolMissing "nvcc" "cuBLAS dispatch was emitted (BLADE_CUBLAS is on) but nvcc was not found on PATH; \
               the device half of blade_linalg_cuda.hpp cannot be built")
    elif caps.Platform = PWindows && not caps.HasCl then
        Error (BuildFailure.toolMissing "cl.exe" "cuBLAS dispatch was emitted (BLADE_CUBLAS is on) but cl.exe was not found on PATH; \
               nvcc needs it as its host compiler on Windows (run from a VS x64 Native Tools prompt)")
    elif caps.Platform = PMacOS then
        Error (BuildFailure.toolMissing "nvcc" "cuBLAS dispatch was emitted (BLADE_CUBLAS is on) but CUDA is unsupported on macOS")
    else
        let onWindows = caps.Platform = PWindows
        let srcDir = match Blade.Nullness.directoryOf cppFullPath with Some d -> d | None -> Blade.Failure.unreachable "build" $"the C++ file {cppFullPath} has no directory"
        let stem = Blade.Nullness.fileStem cppFullPath
        let cuFile = Path.Combine(srcDir, stem + "_cublas.cu")
        let libExt = if onWindows then ".dll" else ".so"
        let libFile = Path.Combine(srcDir, stem + "_cublas" + libExt)
        let cuText =
            String.concat "\n"
                [ "// Generated by Blade.Build.buildCublasDevice -- the DEVICE translation unit"
                  "// for this program's cuBLAS dispatch. nvcc defines __CUDACC__, so the shim"
                  "// header below expands to its definitions rather than its host prototypes."
                  "#include \"blade_linalg_cuda.hpp\""
                  "" ]
        // A failed write is reported, not swallowed: nvcc would otherwise
        // compile whatever stale `.cu` happened to be there.
        match (try File.WriteAllText(cuFile, cuText); None with ex -> Some ex.Message) with
        | Some why -> Error (BuildFailure.fileStepFailed cuFile why $"could not write the cuBLAS device translation unit {cuFile}: {why}")
        | None ->
        // /Zc:preprocessor: CCCL headers refuse MSVC's traditional
        // preprocessor (same rule as compileCudaSplit / compileCudaMpiHybrid).
        match runProc "nvcc" (cublasDeviceArgs onWindows libFile cuFile) 300000 with
        | Error e -> Error e
        | Ok () -> Ok libFile

/// The directories a compiled library's own dependencies load from (Windows: the g++ runtime beside the compiler,
/// OpenBLAS beside its import library). A program finds them on PATH; a host that loads a library must be told.
let runtimeLibraryDirs () : string list =
    if Platforms.os <> Platforms.Windows then []
    else
        let path = match Environment.GetEnvironmentVariable "PATH" with | null -> "" | p -> p
        let gpp =
            path.Split(Path.PathSeparator)
            |> Array.tryFind (fun d -> try File.Exists (Path.Combine(d.Trim(), "g++.exe")) with _ -> false)
        let blas = Toolchain.get Knobs.openblasDir.Name |> Option.map (fun d -> Path.Combine(d, "bin"))
        [ gpp; blas ] |> List.choose id |> List.map _.Trim() |> List.filter Directory.Exists |> List.distinct

/// Best-effort copy of a runtime DLL to the exe's directory, so a memcheck
/// build keeps running outside the shell environment that produced it.
/// `searchDirs` (the compiler's own bin directory) are probed before PATH.
/// Silence on failure is deliberate: the exe still runs fine in any shell
/// whose PATH carries the DLL, so a copy problem must not fail the compile.
let private copyRuntimeDllBesideExe (searchDirs: string list) (exeFullPath: string) (dllName: string) : unit =
    try
        let exeDir = match Blade.Nullness.directoryOf exeFullPath with Some d -> d | None -> Blade.Failure.unreachable "build" $"the executable {exeFullPath} has no directory"
        let target = Path.Combine(exeDir, dllName)
        if not (File.Exists target) then
            let pathDirs =
                match Environment.GetEnvironmentVariable "PATH" with
                | null -> []
                | p -> p.Split(Path.PathSeparator) |> Array.toList
            searchDirs @ pathDirs
            |> List.tryPick (fun d ->
                try
                    let c = Path.Combine(d.Trim(), dllName)
                    if File.Exists c then Some c else None
                with _ -> None)
            |> Option.iter (fun src -> File.Copy(src, target, true))
    with _ -> ()

/// Memcheck (BLADE_MEMCHECK=1) compile: a Debug+AddressSanitizer build of the
/// generated C++, pairing the blade_memcheck.hpp instrumentation codegen
/// included with a runtime that actually feeds it allocation events.
///
/// Windows drives cl.exe, NOT g++: the MSYS2 ucrt64 toolchain ships no
/// libasan (`-fsanitize=address` dies at link), while MSVC's ASan is present
/// and its /openmp:llvm front end accepts the `collapse` clauses codegen
/// emits (measured working together with /fsanitize=address, 2026-08-09).
/// cl.exe needs a vcvars64 environment; INCLUDE unset is a hard, actionable
/// error rather than a silent fallback to g++, which would produce a program
/// whose report line says asan=0. /Od /Zi keeps this an honest Debug build;
/// the ASan runtime is ALWAYS a DLL since VS 17.7, so the two runtime DLLs
/// are copied beside the exe afterwards. The .obj (and its /Fd sidecar) are
/// deleted on success -- they'd otherwise litter the .blade's directory --
/// but the linker's .pdb next to the exe is KEPT: ASan symbolizes error
/// stacks from it at run time.
///
/// Deliberately unsupported (clean error, so a census records the skip
/// instead of chasing a broken link): MPI programs, netcdf provider
/// programs, and extra link inputs (nvcc-built device DLLs) -- each needs
/// its own MSVC link recipe that no current memcheck consumer exercises.
///
/// Every arm passes `-DBLADE_POOL_CACHE_OFF=1` (`/D` for cl): the runtime's
/// retained-block cache (nested_array_utilities.hpp, `blade_pool`) would turn
/// a free into a no-op the leak counter cannot see and hide a use-after-free
/// from ASan. The header also self-disables on `__SANITIZE_ADDRESS__`, but the
/// define is the contract -- BLADE_MEMCHECK is an environment setting, and an
/// environment setting is no preprocessor macro until a command line makes it
/// one.
///
/// `srcText` is the generated source the caller just wrote to `cppFile`, when
/// it still has it in memory; `None` falls back to reading the file back.
let compileCppMemcheck (srcText: string option) (extraLinkInputs: string list) (cppFile: string) (_outputDir: string) : Result<string, BuildFailure> =
    try
        let onWindows = Platforms.os = Platforms.Windows
        let exeExt = Platforms.exeExtension
        let cppFullPath = Path.GetFullPath(cppFile)
        let exeFullPath = Path.GetFullPath(Blade.Nullness.changeExtension cppFile exeExt)
        let source =
            match srcText with
            | Some t -> t
            | None -> (try File.ReadAllText cppFullPath with _ -> "")
        if not (List.isEmpty extraLinkInputs) then
            Error (BuildFailure.skipped "memcheck does not support extra link inputs (device DLLs)")
        elif source.Contains "#include <mpi.h>" then
            Error (BuildFailure.skipped "memcheck does not support MPI programs")
        elif source.Contains "#include <netcdf.h>" then
            Error (BuildFailure.skipped "memcheck does not support netcdf provider programs")
        elif onWindows then
            // Preferred Windows lane: MSYS2 clang64 clang++. MSVC's front end
            // dies with C1061 ("blocks nested too deeply") on the deep IIFE
            // chains physics-scale programs emit (~300 nested lambdas at only
            // 72 lexical brace levels, measured 2026-08-09) and no flag
            // raises that limit; clang parses the same file given
            // -fbracket-depth=1024. BLADE_MEMCHECK_CXX overrides the probe
            // for a non-default clang location.
            let clangxx =
                [ match memcheckCxxOverride () with
                  | Some overridden -> yield overridden
                  | None -> ()
                  yield @"C:\msys64\clang64\bin\clang++.exe" ]
                |> List.tryFind File.Exists
            match clangxx with
            | Some cxx ->
                // No -Werror=float-conversion/narrowing here, unlike the g++
                // lane: clang's float-conversion net is wider than gcc's, and
                // a memcheck build is a measurement run, not the enforcement
                // gate the release compile already provides.
                let args =
                    $"-std=c++17 -O0 -g -fwrapv -fopenmp -fsanitize=address -fbracket-depth=1024 -Wno-c++20-extensions -DBLADE_POOL_CACHE_OFF=1 -o \"{exeFullPath}\" \"{cppFullPath}\""
                match runProc cxx args 300000 with
                | Error e -> Error e
                | Ok () ->
                    // The clang64 build links its runtimes dynamically; all
                    // four live in the compiler's own bin directory.
                    let cxxDir = match Path.GetDirectoryName cxx with null -> "" | d -> d   // a compiler path always has one
                    for dll in [ "libclang_rt.asan_dynamic-x86_64.dll"; "libc++.dll"; "libomp.dll"; "libunwind.dll" ] do
                        copyRuntimeDllBesideExe [cxxDir] exeFullPath dll
                    Ok exeFullPath
            | None ->
            // Fallback: MSVC cl.exe (measured working for shallow programs;
            // /openmp:llvm accepts codegen's collapse clauses alongside
            // /fsanitize=address). Requires a vcvars64 environment.
            if not capabilities.Value.HasCl then
                Error (BuildFailure.toolMissing "memcheck" "memcheck requires MSYS2 clang64 (pacman -S mingw-w64-clang-x86_64-clang mingw-w64-clang-x86_64-compiler-rt mingw-w64-clang-x86_64-llvm-openmp) or cl.exe on PATH (vcvars64 / VS x64 Native Tools environment)")
            elif String.IsNullOrEmpty(Environment.GetEnvironmentVariable "INCLUDE") then
                Error (BuildFailure.toolMissing "memcheck" "memcheck found cl.exe but INCLUDE is unset -- run from a vcvars64 / VS x64 Native Tools environment (or install MSYS2 clang64)")
            else
                let objPath = Blade.Nullness.changeExtension cppFullPath ".obj"
                let fdPath = Blade.Nullness.changeExtension cppFullPath "_obj.pdb"
                let args =
                    $"/nologo /fsanitize=address /Zi /Od /MT /std:c++17 /EHsc /openmp:llvm /DBLADE_POOL_CACHE_OFF=1 /Fo\"{objPath}\" /Fd\"{fdPath}\" /Fe\"{exeFullPath}\" \"{cppFullPath}\""
                match runProc "cl" args 300000 with
                | Error e -> Error e
                | Ok () ->
                    for leftover in [objPath; fdPath] do
                        try File.Delete leftover with _ -> ()
                    // clang_rt DLL: required (ASan is dynamic-only since VS
                    // 17.7). libomp DLL: only used when a parallel region
                    // actually runs, same best-effort copy either way.
                    copyRuntimeDllBesideExe [] exeFullPath "clang_rt.asan_dynamic-x86_64.dll"
                    copyRuntimeDllBesideExe [] exeFullPath "libomp140.x86_64.dll"
                    Ok exeFullPath
        else
            // Linux/macOS: g++/clang++ carry ASan natively; -O0 -g mirrors
            // the /Od /Zi profile. LeakSanitizer is off by default
            // (blade_runtime.hpp's __asan_default_options).
            let args =
                $"-std=c++17 -O0 -g -fwrapv -fopenmp -fsanitize=address -Werror=float-conversion -Werror=narrowing -DBLADE_POOL_CACHE_OFF=1 -o \"{exeFullPath}\" \"{cppFullPath}\""
            match runProc "g++" args 300000 with
            | Error e -> Error e
            | Ok () -> Ok exeFullPath
    with ex ->
        Error (BuildFailure.memcheckException ex)

// ---------------------------------------------------------------------------
// Content-addressed executable cache (docs/plan-compile-speed.md Stage 4.1)
//
// 89% of a full `blade test` is g++, and a suite re-run compiles a translation
// unit byte-identical to the one it compiled last time. The cache turns that
// re-compile into a file copy: key = SHA256 over everything g++ reads or is
// told (compiler identity, command line, the .cpp, the 13 deployed runtime
// headers, the identity of every explicitly-linked DLL), value = the produced
// executable under <cache root>/exe-cache (Platforms.cacheRoot).
//
// The key errs toward OVER-invalidation: every emission-relevant env gate
// (BLADE_MARCH / BLADE_FP_CONTRACT / BLADE_BLAS+OPENBLAS_DIR / BLADE_CUBLAS /
// NETCDF_DIR) reaches the key through the flags or the source text it already
// changes, so no gate needs its own hash term -- but a gate that changed
// NEITHER could not have changed the output either.
// ---------------------------------------------------------------------------

/// Where the cache lives, or `None` when it is off. Read PER CALL like every
/// other env gate in this file (a harness may pin it mid-process):
///   unset | `1` | `on` | `true`  -> <cache root>/exe-cache
///   `0` | `off` | `false`        -> disabled
///   an ABSOLUTE path             -> that directory
///   anything else                -> disabled (an unreadable setting must not
///                                   silently serve stale binaries)
let internal exeCacheDir () : string option =
    let defaultDir () = Platforms.cacheRoot () |> Option.map (fun root -> Path.Combine(root, "exe-cache"))
    match Knobs.directory Knobs.exeCache true with
    | Knobs.Parse.DefaultDirectory -> defaultDir ()
    | Knobs.Parse.NoDirectory -> None
    | Knobs.Parse.AtDirectory t -> Some t

/// `[cache] hit/store <hash8>` tracing on stderr. `compileCppWithExtraSource`
/// takes no verbose parameter (it is reached from the CLI, the REPL and five
/// test blocks), so the flag travels as a process-level env pin -- the same
/// spelling `--memcheck` uses for BLADE_MEMCHECK. `blade run --verbose` sets it
/// during argument parsing (Cli.fs).
let internal exeCacheVerbose () = Knobs.flag Knobs.exeCacheVerbose false

/// The compiler's identity: resolved g++ path + the first line of
/// `g++ --version`. Memoized for the process (one subprocess, ~50-170 ms, and
/// only on the first compile of a run) -- a g++ upgrade mid-process is not a
/// case worth a probe per compile. `lazy` is ExecutionAndPublication, so the
/// parallel harness launches it at most once.
let private gppIdentity : Lazy<string> =
    lazy (
        let resolved =
            let exeName = if Platforms.os = Platforms.Windows then "g++.exe" else "g++"
            match Environment.GetEnvironmentVariable "PATH" with
            | null -> None
            | p ->
                p.Split(Path.PathSeparator)
                |> Array.tryPick (fun d ->
                    try
                        if String.IsNullOrWhiteSpace d then None
                        else
                            let c = Path.Combine(d.Trim(), exeName)
                            if File.Exists c then Some c else None
                    with _ -> None)
        $"""{(defaultArg resolved "g++")}|{gppVersionLine.Value}""")

/// What `-march=native` ACTUALLY SELECTED on this machine, hashed.
///
/// `-march=native` is CPU-dependent codegen behind CPU-INDEPENDENT TEXT. The
/// flag reads the same everywhere, so two machines with different CPUs hash to
/// the same key for binaries that are not interchangeable, and a cache shared
/// between them hands one machine a binary built for the other's instruction
/// set. That is not hypothetical: a CI cache shared across heterogeneous
/// runners did exactly this, and every compile-and-run test in the lane
/// "compiled" -- a cache hit is a file copy -- and then died with
/// STATUS_ILLEGAL_INSTRUCTION (0xC000001D), including one with no provider or
/// external library in it at all.
///
/// Asking the compiler is the authoritative answer: `-Q --help=target` prints
/// the target options `native` resolved to, so a CPU difference that changes
/// codegen changes this string and one that does not, does not. Memoized like
/// `gppIdentity` (one subprocess per run, on the first compile), and empty on
/// any failure, which returns the key to exactly what it was before.
let private nativeTargetIdentity : Lazy<string> =
    lazy (
        try
            let psi = ProcessStartInfo("g++", "-march=native -Q --help=target")
            psi.RedirectStandardOutput <- true
            psi.RedirectStandardError <- true
            psi.UseShellExecute <- false
            psi.CreateNoWindow <- true
            use proc = Blade.Nullness.startProcess psi
            let out = Blade.Runtime.readToEndOffPool proc.StandardOutput
            Blade.Runtime.readToEndOffPool proc.StandardError |> ignore
            proc.WaitForExit(10000) |> ignore
            use sha = System.Security.Cryptography.SHA256.Create()
            sha.ComputeHash(System.Text.Encoding.UTF8.GetBytes out.Result)
            |> Array.map _.ToString("x2")
            |> String.concat ""
        with _ -> "")

/// The runtime headers' contribution to the key, computed once per process:
/// all 13 shipped header texts (~264 KB), name-tagged. They are static files
/// beside the binary and already memoized by CodeGen, so hashing them costs
/// one SHA pass on the first compile and nothing afterwards.
///
/// This hashes the SHIPPED headers, while g++ reads the copies deployed beside
/// the .cpp -- `deployRuntimeHeaders` runs before every compile and rewrites
/// any deployed file whose content differs, so at g++ time the two agree
/// (that is exactly the hand-edit workflow its doc comment describes).
let private runtimeHeaderDigest : Lazy<string> =
    lazy (
        try
            use sha = System.Security.Cryptography.SHA256.Create()
            let sb = System.Text.StringBuilder()
            for name in CodeGen.runtimeHeaderNames do
                sb.Append(name).Append(' ').Append(CodeGen.runtimeHeaderText name).Append(' ') |> ignore
            sha.ComputeHash(System.Text.Encoding.UTF8.GetBytes(sb.ToString()))
            |> Array.map _.ToString("x2")
            |> String.concat ""
        with _ -> "")

/// `#include "x"` / `#include <x>` lines of a text, by FILE NAME (a relative
/// path is reduced to its leaf: every runtime header is deployed flat beside
/// the .cpp).
let private includeLineRx =
    System.Text.RegularExpressions.Regex(
        "^[ \\t]*#[ \\t]*include[ \\t]*[\"<]([^\">\\r\\n]+)[\">]",
        System.Text.RegularExpressions.RegexOptions.Multiline)

let private includedFileNames (text: string) : string list =
    [ for m in includeLineRx.Matches text -> Blade.Nullness.fileName (m.Groups[1].Value.Trim()) ]

/// Per runtime header: the hash of its (name, text) and the runtime headers
/// its own text names. Computed once per process, like `runtimeHeaderDigest`.
let private runtimeHeaderFacts : Lazy<Map<string, string * string list>> =
    lazy (
        let registry = Set.ofList CodeGen.runtimeHeaderNames
        use sha = System.Security.Cryptography.SHA256.Create()
        CodeGen.runtimeHeaderNames
        |> List.map (fun name ->
            let text = CodeGen.runtimeHeaderText name
            let hash =
                sha.ComputeHash(System.Text.Encoding.UTF8.GetBytes(name + " " + text))
                |> Array.map _.ToString("x2")
                |> String.concat ""
            (name, (hash, includedFileNames text |> List.filter registry.Contains)))
        |> Map.ofList)

/// The runtime headers' contribution to ONE program's executable-cache key:
/// the headers its text includes, closed under the headers those include
/// (docs/plans/plan-test-tiers.md, P1). Hashing all of them, as the key did
/// before, made an edit to a header only a handful of programs include
/// (blade_lapack.hpp, blade_tilecache.hpp) invalidate every cached executable.
///
/// Sound because a generated program reaches a runtime header only through an
/// include LINE: its own (codegen writes one per header it uses) or one in a
/// header it already reached. Every include line counts, whatever conditional
/// surrounds it, so the set can only be too large, never too small. A name
/// outside the registry (a system header, a file some other step deploys) is
/// ignored here exactly as the whole-set digest ignored it.
///
/// Empty on any failure, which returns the key to "no header contribution" --
/// the same degradation `runtimeHeaderDigest` has.
let private runtimeHeaderDigestFor (cppText: string) : string =
    try
        let facts = runtimeHeaderFacts.Value
        let rec close (seen: Set<string>) (todo: string list) : Set<string> =
            match todo with
            | [] -> seen
            | h :: rest when seen.Contains h -> close seen rest
            | h :: rest ->
                match facts.TryFind h with
                | Some (_, deps) -> close (seen.Add h) (deps @ rest)
                | None -> close seen rest
        close Set.empty (includedFileNames cppText)
        |> Set.toList
        |> List.map (fun h -> h + ":" + fst (facts[h]))
        |> String.concat " "
    with _ -> ""

/// Size + mtime of every shared library named outright on the link line
/// (netcdf.dll, libopenblas.so). Their PATH is already in `args`, but their CONTENT is
/// not: a reinstalled OpenBLAS at the same path must invalidate.
let private linkedDllStamp (args: string) : string =
    args.Split('"')
    |> Array.filter (fun p ->
        p.EndsWith(Platforms.sharedLibExtension, StringComparison.OrdinalIgnoreCase)
        || (Platforms.os = Platforms.Linux && (Blade.Nullness.fileName p).Contains ".so."))
    |> Array.map (fun p ->
        try
            let fi = FileInfo(p)
            if fi.Exists then $"{p}:{fi.Length}:{fi.LastWriteTimeUtc.Ticks}" else $"{p}:missing"
        with _ -> $"{p}:?")
    |> String.concat ";"

/// The cache key for one g++ invocation. `exeFullPath`/`cppFullPath` are
/// replaced by placeholders: WHERE the translation unit sits does not change
/// what g++ produces from it, and that is what lets the same program compiled
/// in two directories share one entry.
let private exeCacheKey (args: string) (cppText: string) (exeFullPath: string) (cppFullPath: string) : string =
    let normalizedArgs =
        args.Replace(exeFullPath, "<EXE>").Replace(cppFullPath, "<CPP>")
    let material =
        String.concat " "
            [ "blade-exe-cache-v2"
              gppIdentity.Value
              normalizedArgs
              // Only when the flag is `native`, and deliberately: an explicit
              // `-march=x86-64-v3` is portable text `normalizedArgs` already
              // carries, and `BLADE_MARCH=off` selects nothing CPU-specific.
              // So the common non-native configurations keep the keys they had
              // rather than being invalidated for a hazard they do not have.
              (if (marchFlag ()).Contains "native" then nativeTargetIdentity.Value else "")
              runtimeHeaderDigestFor cppText
              linkedDllStamp args
              cppText ]
    use sha = System.Security.Cryptography.SHA256.Create()
    sha.ComputeHash(System.Text.Encoding.UTF8.GetBytes material)
    |> Array.map _.ToString("x2")
    |> String.concat ""

// Eviction caps. Entries are whole executables (~150 KB-2 MB each), so both a
// count and a byte ceiling are needed; a trip on either prunes oldest-mtime
// first down to 3/4 of the cap, so eviction runs rarely rather than on every
// store past the line.
//
// The entry cap was 8192 until the test-tier plan (docs/plans/plan-test-tiers.md,
// P1): one full gate -- the default suite, the interpreter and optimizer
// differentials, the LLVM lane's C++ oracle -- compiles more distinct programs
// than that, so a gate evicted its own entries and the next run started cold.
// At the observed ~126 KB per entry, 32768 entries are about 4 GB, under the
// byte ceiling, which stays the limit that matters for large executables.
let private exeCacheMaxEntries = 32768
let private exeCacheMaxBytes = 6L * 1024L * 1024L * 1024L

/// Prune the cache when either ceiling is exceeded. Called only on STORE (a
/// hit does no directory scan). Every delete is race-tolerant: a concurrent
/// process may have removed or be reading the same entry.
let private evictExeCache (dir: string) : unit =
    try
        let entries = DirectoryInfo(dir).GetFiles("*.exe")
        let total = entries |> Array.sumBy _.Length
        if entries.Length > exeCacheMaxEntries || total > exeCacheMaxBytes then
            let targetCount = (exeCacheMaxEntries * 3) / 4
            let targetBytes = (exeCacheMaxBytes / 4L) * 3L
            let oldestFirst = entries |> Array.sortBy _.LastWriteTimeUtc
            let mutable count = entries.Length
            let mutable bytes = total
            for f in oldestFirst do
                if count > targetCount || bytes > targetBytes then
                    let len = f.Length
                    try
                        f.Delete()
                        count <- count - 1
                        bytes <- bytes - len
                    with _ ->
                        // Another process holds or already removed it; it still
                        // stops counting against us on the next scan.
                        count <- count - 1
                        bytes <- bytes - len
    with _ -> ()

// ---------------------------------------------------------------------------
// The tile store of revision reuse (docs/plans/structural/04, 3.1): a local
// on-disk store beside the exe cache, gated by BLADE_TILE_CACHE with the exe
// cache's grammar EXCEPT that unset means OFF (the mechanism is opt-in). The
// generated program locates it at run time (blade_tilecache.hpp's `dir()`);
// the compiler reads the same variable to decide whether to emit tile
// phases at all (CodeGenTiles.tileCacheEnabled) and to evict here.
// ---------------------------------------------------------------------------

let tileCacheDir () : string option =
    let defaultDir () = Platforms.cacheRoot () |> Option.map (fun root -> Path.Combine(root, "tile-cache"))
    match Knobs.directory Knobs.tileCache false with
    | Knobs.Parse.DefaultDirectory -> defaultDir ()
    | Knobs.Parse.NoDirectory -> None
    | Knobs.Parse.AtDirectory t -> Some t

/// The exe cache's caps, applied to tile files: oldest-mtime first, down to
/// 3/4 of whichever cap tripped. BOTH caps matter and for the exe cache's
/// reason -- a tile holds one chunk's worth of OUTPUT CELLS, so a coarse
/// grid makes them large (8 tiles of a 4000 x 4000 float64 field are 128 MB,
/// measured) and a count cap alone would let the store reach hundreds of
/// gigabytes before it evicted anything.
///
/// The tile COUNT cap keeps the value the two stores shared (8192) when the
/// exe cache's was raised: nothing has measured a tile store against it.
let tileCacheMaxEntries = 8192

let evictTileCache (dir: string) : unit =
    try
        if Directory.Exists dir then
            let entries = DirectoryInfo(dir).GetFiles("*.tile", SearchOption.AllDirectories)
            let total = entries |> Array.sumBy _.Length
            if entries.Length > tileCacheMaxEntries || total > exeCacheMaxBytes then
                let targetCount = (tileCacheMaxEntries * 3) / 4
                let targetBytes = (exeCacheMaxBytes / 4L) * 3L
                let mutable count = entries.Length
                let mutable bytes = total
                for f in entries |> Array.sortBy _.LastWriteTimeUtc do
                    if count > targetCount || bytes > targetBytes then
                        let len = f.Length
                        (try f.Delete() with _ -> ())
                        count <- count - 1
                        bytes <- bytes - len
    with _ -> ()

/// The toolchain identity a tile-enabled program carries
/// (`-DBLADE_TOOLCHAIN_ID=...`): the exe cache's key terms other than the
/// program text and the DLL stamp -- compiler, flags, what `-march=native`
/// selected, the runtime headers -- so bits compiled by a different
/// toolchain never share a tile file, without hashing at run time.
let private toolchainIdentity (flags: string) : string =
    let material =
        String.concat " "
            [ "blade-toolchain-v1"
              gppIdentity.Value
              flags
              (if (marchFlag ()).Contains "native" then nativeTargetIdentity.Value else "")
              runtimeHeaderDigest.Value ]
    use sha = System.Security.Cryptography.SHA256.Create()
    sha.ComputeHash(System.Text.Encoding.UTF8.GetBytes material)
    |> Array.map _.ToString("x2")
    |> String.concat ""
    |> fun h -> h.Substring(0, 16)

/// Process-wide counters for the test harness's timing report
/// (docs/plans/plan-test-tiers.md, P0): how many g++ processes ran and for how
/// long, how many compiles the executable cache served, how many programs ran.
/// Counting only -- nothing reads these to decide anything. One lock: every
/// update sits beside a process launch or a file copy.
module CompileStats =
    let private gate = obj ()
    let mutable private cacheHits = 0
    let mutable private gppRuns = 0
    let mutable private gppTicks = 0L
    let mutable private programRuns = 0
    let mutable private programTicks = 0L

    let recordCacheHit () : unit =
        lock gate (fun () -> cacheHits <- cacheHits + 1)

    let recordGpp (elapsed: TimeSpan) : unit =
        lock gate (fun () ->
            gppRuns <- gppRuns + 1
            gppTicks <- gppTicks + elapsed.Ticks)

    let recordRun (elapsed: TimeSpan) : unit =
        lock gate (fun () ->
            programRuns <- programRuns + 1
            programTicks <- programTicks + elapsed.Ticks)

    /// (cache hits, g++ runs, g++ seconds summed over processes,
    ///  program runs, program seconds summed over processes).
    let snapshot () : int * int * float * int * float =
        lock gate (fun () ->
            (cacheHits, gppRuns, TimeSpan.FromTicks(gppTicks).TotalSeconds,
             programRuns, TimeSpan.FromTicks(programTicks).TotalSeconds))

    // The precompiled prelude (below): compiles that used one, preludes built
    // and the time that took, compiles re-run without one after failing with it.
    let mutable private pchUses = 0
    let mutable private pchBuilds = 0
    let mutable private pchBuildTicks = 0L
    let mutable private pchRetries = 0

    let recordPchUse () : unit =
        lock gate (fun () -> pchUses <- pchUses + 1)

    let recordPchBuild (elapsed: TimeSpan) : unit =
        lock gate (fun () ->
            pchBuilds <- pchBuilds + 1
            pchBuildTicks <- pchBuildTicks + elapsed.Ticks)

    let recordPchRetry () : unit =
        lock gate (fun () -> pchRetries <- pchRetries + 1)

    /// (compiles that used a prelude, preludes built, seconds building them,
    ///  compiles re-run without one).
    let pchSnapshot () : int * int * float * int =
        lock gate (fun () ->
            (pchUses, pchBuilds, TimeSpan.FromTicks(pchBuildTicks).TotalSeconds, pchRetries))

/// Cache lookup. On a hit the entry is copied to `exeFullPath` (the exact file
/// a real compile would have written) and its mtime is bumped so eviction sees
/// it as recently used. Any failure -- a racing evictor deleted it, the copy
/// was denied -- reports a miss and the real compile proceeds.
let private tryExeCacheHit (dir: string) (key: string) (exeFullPath: string) : bool =
    try
        let entry = Path.Combine(dir, key + ".exe")
        if not (File.Exists entry) then false
        else
            File.Copy(entry, exeFullPath, true)
            // File.Copy carries the SOURCE mtime across on Windows, which
            // would date a hit to whenever the entry was first published.
            // Both files are stamped now: the delivered exe so it looks
            // exactly as freshly built as it behaves, the entry so eviction
            // reads mtime as last-USED.
            let now = DateTime.UtcNow
            (try File.SetLastWriteTimeUtc(exeFullPath, now) with _ -> ())
            (try File.SetLastWriteTimeUtc(entry, now) with _ -> ())
            if exeCacheVerbose () then eprintfn "[cache] hit %s" (key.Substring(0, 8))
            true
    with _ -> false

/// Publish a freshly compiled executable. Written to a unique temp name in the
/// cache directory first, then File.Move'd into place -- the move is atomic
/// within the volume, so a concurrent reader never sees a half-copied entry.
/// Losing the race (another process published the same key first) is a no-op:
/// the two files are the same content by construction.
let private storeExeCache (dir: string) (key: string) (exeFullPath: string) : unit =
    try
        let entry = Path.Combine(dir, key + ".exe")
        if not (File.Exists entry) then
            Directory.CreateDirectory dir |> ignore
            let tmp = Path.Combine(dir, $"""{key}.{(Guid.NewGuid().ToString("N"))}.tmp""")
            File.Copy(exeFullPath, tmp, true)
            (try File.Move(tmp, entry)
             with _ -> (try File.Delete tmp with _ -> ()))
            if exeCacheVerbose () then eprintfn "[cache] store %s" (key.Substring(0, 8))
            evictExeCache dir
    with _ -> ()

// ---------------------------------------------------------------------------
// The precompiled prelude (docs/plans/plan-test-tiers.md, P6).
//
// A generated program opens with a block of #include lines (about seventeen
// standard headers and the core runtime headers), and parsing them is about two
// thirds of a cold compile. Nearly every program opens with one of two such
// blocks, so each block is compiled ONCE per flag set into a GCC precompiled
// header and handed to later compiles with `-include`.
//
// What keeps the compiled program the same:
//   - The prelude is the program's OWN leading block: the include lines that
//     precede everything else in its text, in its order. Putting them first a
//     second time changes nothing -- every header is guarded, and GCC matches a
//     guarded header already in the precompiled file by size and checksum, not
//     by path -- so the translation unit is the one g++ would have read. A
//     program with anything ahead of its first include (a non-default pool
//     policy's #define lines) has no leading block and compiles as before.
//   - The precompiled file is built with the compile's own flags (every -D and
//     -f among them) from the same header text the compile deploys beside the
//     .cpp, and is keyed on both, on the compiler and on the CPU that
//     `-march=native` resolves to.
//   - ANY failure of a compile that used the prelude is re-run without it, and
//     that second result is the one reported. So a stale or unusable
//     precompiled file costs time, never a verdict, and every diagnostic text
//     is the plain compile's.
//   - The emitted text and the executable-cache key do not change: the output
//     is the same program (the generated assembly was compared byte for byte).
//
// BLADE_PCH: unset / 1 / on = <cache root>/pch-cache; 0 / off =
// disabled; an absolute path = that directory. Read per call.
// Its `--verbose` lines carry the executable cache's `[cache]` prefix, which
// the harnesses that compare a verbose run's stderr already strip.
// ---------------------------------------------------------------------------

let internal pchCacheDir () : string option =
    let defaultDir () = Platforms.cacheRoot () |> Option.map (fun root -> Path.Combine(root, "pch-cache"))
    match Knobs.directory Knobs.pch true with
    | Knobs.Parse.DefaultDirectory -> defaultDir ()
    | Knobs.Parse.NoDirectory -> None
    | Knobs.Parse.AtDirectory t -> Some t

/// One line of a leading block: an include and nothing else but a `//` comment.
let private leadingIncludeRx =
    System.Text.RegularExpressions.Regex(
        "^[ \\t]*#[ \\t]*include[ \\t]*([\"<][^\">]+[\">])[ \\t]*(//.*)?$")

/// The include lines that open `cppText`, as their `<x>` / `"x"` operands in
/// order. Blank lines and whole-line `//` comments are passed over; the block
/// ends at the first line that is anything else. A line ending in a backslash
/// ends it too (a spliced comment could swallow the next line).
let private leadingIncludeBlock (cppText: string) : string list =
    use reader = new StringReader(cppText)
    let block = ResizeArray<string>()
    let mutable go = true
    while go do
        match reader.ReadLine() with
        | null -> go <- false
        | line ->
            let s = line.Trim()
            if s.EndsWith "\\" then go <- false
            else
                let m = leadingIncludeRx.Match line
                if m.Success then block.Add (m.Groups[1].Value)
                elif not (s = "" || s.StartsWith "//") then go <- false
    List.ofSeq block

/// A block shorter than this is not worth a precompiled file.
let private pchMinIncludes = 8

/// Precompiled files kept (about 76 MB each at the usual block): oldest-used
/// first down to 3/4 when the count is exceeded, like the executable cache.
let private pchMaxEntries = 12

/// A prelude that failed this many compiles which then succeeded without it
/// is dropped for the rest of the process and its file deleted, so a stale
/// file is rebuilt instead of doubling every compile.
let private pchMaxStrikes = 3

type private PchState =
    | PchReady of string
    | PchUnusable

let private pchMemo = System.Collections.Concurrent.ConcurrentDictionary<string, PchState>()
let private pchStrikes = System.Collections.Concurrent.ConcurrentDictionary<string, int>()
let private pchGate = obj ()

let private pchKey (compileHalf: string) (preludeText: string) : string =
    let material =
        String.concat " "
            [ "blade-pch-v1"
              gppIdentity.Value
              compileHalf
              (if (marchFlag ()).Contains "native" then nativeTargetIdentity.Value else "")
              runtimeHeaderDigestFor preludeText
              preludeText ]
    use sha = System.Security.Cryptography.SHA256.Create()
    sha.ComputeHash(System.Text.Encoding.UTF8.GetBytes material)
    |> Array.map _.ToString("x2")
    |> String.concat ""
    |> fun h -> h.Substring(0, 32)

/// Prune the store: the oldest-used precompiled files past the cap, and the
/// first-sighting markers (directories that never got a file) older than a
/// week. Race-tolerant like the executable cache's eviction.
let private evictPchCache (dir: string) : unit =
    try
        let subdirs = DirectoryInfo(dir).GetDirectories()
        let built =
            subdirs
            |> Array.choose (fun d ->
                let gch = FileInfo(Path.Combine(d.FullName, "blade_prelude.hpp.gch"))
                if gch.Exists then Some (d, gch.LastWriteTimeUtc) else None)
        if built.Length > pchMaxEntries then
            let keep = (pchMaxEntries * 3) / 4
            for (d, _) in built |> Array.sortBy snd |> Array.truncate (built.Length - keep) do
                (try d.Delete true with _ -> ())
        let stale = DateTime.UtcNow.AddDays -7.0
        for d in subdirs do
            if not (File.Exists (Path.Combine(d.FullName, "blade_prelude.hpp.gch")))
               && d.LastWriteTimeUtc < stale then
                (try d.Delete true with _ -> ())
    with _ -> ()

/// Build `<keyDir>/blade_prelude.hpp.gch`. The runtime headers are deployed
/// into the key directory (the same text every compile deploys beside its
/// .cpp), the precompiled file is written under a temporary name and moved
/// into place, so a concurrent reader never sees half of one.
let private buildPrecompiledPrelude (dir: string) (keyDir: string) (compileHalf: string) (preludeText: string) : bool =
    let prelude = Path.Combine(keyDir, "blade_prelude.hpp")
    let gch = prelude + ".gch"
    let tmp = Path.Combine(keyDir, $"""blade_prelude.{(Guid.NewGuid().ToString("N"))}.tmp""")
    try
        CodeGen.deployRuntimeHeaders keyDir
        if not (File.Exists prelude && File.ReadAllText prelude = preludeText) then
            File.WriteAllText(prelude, preludeText)
        let psi = ProcessStartInfo("g++", $"{compileHalf} -x c++-header \"{prelude}\" -o \"{tmp}\"")
        psi.RedirectStandardOutput <- true
        psi.RedirectStandardError <- true
        psi.UseShellExecute <- false
        psi.CreateNoWindow <- true
        let watch = Stopwatch.StartNew ()
        use proc = Blade.Nullness.startProcess psi
        let stdoutTask = Blade.Runtime.readToEndOffPool proc.StandardOutput
        let stderrTask = Blade.Runtime.readToEndOffPool proc.StandardError
        let finished = proc.WaitForExit(120000)
        if not finished then (try proc.Kill true with _ -> ())
        stdoutTask.Result |> ignore
        let stderr = stderrTask.Result
        CompileStats.recordPchBuild watch.Elapsed
        if finished && proc.ExitCode = 0 && File.Exists tmp then
            (try File.Move(tmp, gch) with _ -> ())
            (try File.Delete tmp with _ -> ())
            if exeCacheVerbose () then eprintfn "[cache] pch built %s" (Path.GetFileName keyDir)
            evictPchCache dir
            File.Exists gch
        else
            (try File.Delete tmp with _ -> ())
            if exeCacheVerbose () then
                eprintfn "[cache] pch build failed %s: %s" (Path.GetFileName keyDir) (stderr.Trim())
            false
    with _ ->
        (try File.Delete tmp with _ -> ())
        false

/// The precompiled prelude for this compile, if one is ready: (memo key, path of
/// `blade_prelude.hpp`). A block is precompiled at its SECOND sighting -- the
/// first leaves only an empty key directory -- so a one-off include block (a
/// hand-written harness program) never pays for a file nobody reuses. The
/// build runs under one process-wide gate: the other workers that want the
/// same prelude wait for it instead of each building their own.
let private tryPrecompiledPrelude (compileHalf: string) (cppText: string) : (string * string) option =
    match pchCacheDir () with
    | None -> None
    | Some dir ->
        try
            let block = leadingIncludeBlock cppText
            if List.length block < pchMinIncludes then None
            else
                let preludeText = block |> List.map (fun i -> "#include " + i + "\n") |> String.concat ""
                let key = pchKey compileHalf preludeText
                // The process-wide memo is per STORE: a harness may point
                // BLADE_PCH at another directory mid-process.
                let memoKey = dir + "|" + key
                let ready () =
                    match pchMemo.TryGetValue memoKey with
                    | true, PchReady p when File.Exists (p + ".gch") -> Some (Some (memoKey, p))
                    | true, PchUnusable -> Some None
                    | _ -> None
                match ready () with
                | Some r -> r
                | None ->
                    lock pchGate (fun () ->
                        match ready () with
                        | Some r -> r
                        | None ->
                            let keyDir = Path.Combine(dir, key)
                            let prelude = Path.Combine(keyDir, "blade_prelude.hpp")
                            let gch = prelude + ".gch"
                            if File.Exists gch then
                                // Stamped as used, once per process, for eviction.
                                (try File.SetLastWriteTimeUtc(gch, DateTime.UtcNow) with _ -> ())
                                pchMemo[memoKey] <- PchReady prelude
                                Some (memoKey, prelude)
                            elif not (Directory.Exists keyDir) then
                                Directory.CreateDirectory keyDir |> ignore
                                None
                            elif buildPrecompiledPrelude dir keyDir compileHalf preludeText then
                                pchMemo[memoKey] <- PchReady prelude
                                Some (memoKey, prelude)
                            else
                                pchMemo[memoKey] <- PchUnusable
                                None)
        with _ -> None

/// A compile failed with the prelude and succeeded without it. After
/// `pchMaxStrikes` of those the prelude is dropped for this process and its
/// file deleted (the next process rebuilds it).
let private notePreludeOnlyFailure (key: string) : unit =
    let strikes = pchStrikes.AddOrUpdate(key, 1, fun _ n -> n + 1)
    if strikes >= pchMaxStrikes then
        match pchMemo.TryGetValue key with
        | true, PchReady p ->
            pchMemo[key] <- PchUnusable
            (try File.Delete (p + ".gch") with _ -> ())
            if exeCacheVerbose () then
                eprintfn "[cache] pch dropped %s after %d failures" (Path.GetFileName (Path.GetDirectoryName p)) strikes
        | _ -> pchMemo[key] <- PchUnusable

/// The include line that makes a translation unit a shared library (CodeGen.genSelfContainedProgram).
let private libraryInclude = "#include \"blade_library.hpp\""

/// The compile half and the link half of an MPI program's g++ line, each with a
/// leading space per flag. Windows: MSYS2's `msmpi` package is on g++'s default
/// paths. Elsewhere it is not (Debian and Fedora keep mpi.h in a directory of
/// the implementation's own), so the implementation's compiler wrapper is asked:
/// `mpicxx -show` prints the command it would run, in Open MPI and in MPICH.
/// Only its search paths, libraries and linker options are taken, never its
/// optimization flags. (`-Wl,` whole: a run path can be spelled as two of them,
/// `-Wl,-rpath -Wl,/opt/openmpi/lib`.)
let private mpiBuildFlags : Lazy<string * string> =
    lazy (
        let bare = ("", " " + Platforms.mpiLinkFlag)
        if Platforms.os = Platforms.Windows then bare
        else
            try
                let psi = ProcessStartInfo("mpicxx", "-show")
                psi.RedirectStandardOutput <- true
                psi.RedirectStandardError <- true
                psi.UseShellExecute <- false
                use proc = Blade.Nullness.startProcess psi
                let out = Blade.Runtime.readToEndOffPool proc.StandardOutput
                Blade.Runtime.readToEndOffPool proc.StandardError |> ignore
                if not (proc.WaitForExit 10000) then
                    (try proc.Kill true with _ -> ())
                    bare
                else
                    let tokens = out.Result.Split([| ' '; '\t'; '\n' |], StringSplitOptions.RemoveEmptyEntries) |> Array.toList
                    let pick (prefixes: string list) =
                        tokens
                        |> List.filter (fun t -> prefixes |> List.exists (fun p -> t.StartsWith(p, StringComparison.Ordinal)))
                        |> List.map (fun t -> " " + t)
                        |> String.concat ""
                    match pick ["-l"] with
                    | "" -> bare
                    | _ -> (pick ["-I"], pick ["-L"; "-l"; "-Wl,"])
            with _ -> bare)

/// Compile a C++ file with g++. `extraLinkInputs` are appended after the
/// source (linker order) -- e.g. the hybrid mpi+cuda build passes the
/// nvcc-built device DLL here (MinGW links DLL export tables directly).
/// Under BLADE_MEMCHECK=1 the whole invocation is rerouted to the
/// Debug+ASan profile instead (codegen already included the matching
/// blade_memcheck.hpp instrumentation in the same process).
///
/// `srcText`: the generated source, when the caller still holds the string it
/// wrote to `cppFile` moments ago. Every backend decision below (netcdf, mpi,
/// BLAS/LAPACK, cuBLAS device half) is a substring sniff of that same text, so
/// passing it avoids reading the file back off disk. `None` reads it ONCE and
/// reuses that one read for all four sniffs.
let compileCppWithExtraSource (srcText: string option) (extraLinkInputs: string list) (cppFile: string) (outputDir: string) : Result<string, BuildFailure> =
    if CodeGen.memcheckEnabled () then compileCppMemcheck srcText extraLinkInputs cppFile outputDir else
    try
        // A library build (`blade build-lib`) announces itself by its include line, like every back end below.
        let isLibrary = (match srcText with Some t -> t.Contains libraryInclude | None -> false)
        // Not the platform's own extension: the executable cache stamps every DLL its command line names.
        let exeExt = if isLibrary then ".bladelib" else Platforms.exeExtension
        let exeFile = Blade.Nullness.changeExtension cppFile exeExt
        
        let cppFullPath = Path.GetFullPath(cppFile)
        let exeFullPath = Path.GetFullPath(exeFile)
        
        let ompFlag = "-fopenmp"

        // The one view of the generated source every sniff below shares:
        // handed in by the caller that just wrote it, or read back exactly
        // once. (This used to be three independent File.ReadAllText calls of
        // the same file, one per sniff.)
        let cppText =
            match srcText with
            | Some t -> t
            | None -> (try File.ReadAllText cppFullPath with _ -> "")

        // Backstops the Blade type system: implicit float->integer narrowing
        // in generated C++ must be a hard error. -Wnarrowing alone only
        // catches brace-init, not assignment; -Wconversion is broader but
        // flags legitimate cases (size_t loop counters vs int literals).
        let safetyFlags = "-Werror=float-conversion -Werror=narrowing"

        // Provider programs emit `#include <netcdf.h>`, needing the netcdf
        // header at compile and library at link -- not on g++'s default
        // search path in the common Windows case (MSVC-built netCDF with
        // an MSVC-format import lib). Resolution (NETCDF_DIR comes through
        // Toolchain.get: process env first, blade.toolchain.json second):
        //   - NETCDF_DIR set: add -I<dir>/include, link the shared library
        //     Platforms.findSharedLib locates under the prefix (the direct
        //     DLL/.so path); falls back to -L<dir>/lib -lnetcdf.
        //   - NETCDF_DIR unset: bare -lnetcdf (default package-manager
        //     install: MSYS2 pacman, apt, brew).
        let needsNetcdf = cppText.Contains "#include <netcdf.h>"

        // MPI programs include <mpi.h> and call the MPI C API (mpiBuildFlags).
        let needsMpi = cppText.Contains "#include <mpi.h>"
        let (mpiCompileFlags, mpiFlags) = if needsMpi then mpiBuildFlags.Value else ("", "")
        let netcdfFlags =
            if not needsNetcdf then ""
            else
                (match Toolchain.get Knobs.netcdfDir.Name with
                 | None -> " -lnetcdf"
                 | Some dir ->
                     let incFlag = sprintf " -I\"%s\"" (Path.Combine(dir, "include"))
                     let linkFlag =
                         match Platforms.findSharedLib dir "netcdf" with
                         | Some lib -> $" \"{lib}\"" + Platforms.runtimePathArg lib
                         | None -> sprintf " -L\"%s\" -lnetcdf" (Path.Combine(dir, "lib"))
                     incFlag + linkFlag)

        // Linalg-dispatch programs emit `#include "blade_linalg.hpp"` and
        // call blade_linalg::* for gram/matmul/dot/gemv. The header is
        // BLAS-only (`#error`s without the define); codegen consults the
        // SAME gate this line does (`LinAlgPatterns.blasAvailable`), so
        // within one process "include present" and "gate on" cannot
        // disagree -- an emit and a compile with different gates fails
        // loudly at the `#error` rather than silently miscompiling.
        //
        // Gate semantics are the four TIERS of `LinAlgPatterns.resolveBlasTier`
        // (BLADE_BLAS=0 off / BLADE_BLAS_LINK explicit / OPENBLAS_DIR prefix /
        // BLADE_BLAS=1 bare-system); default-off since BLAS may differ in the
        // last ULP and the differentials demand byte-identical output. The
        // tier's EXPANSION into compile/link halves -- defines, include dirs,
        // library inputs, the MKL header-flavor define -- is
        // `LinAlgPatterns.blasBuildFlags`: one gate, one expansion, consumed
        // here.
        let usesLinalgShim = cppText.Contains "#include \"blade_linalg.hpp\""
        let blasGateOn = Blade.LinAlgPatterns.blasAvailable ()
        // LAPACK gets its own sniff arm and define, so a BLAS-only program
        // stays distinguishable from a LAPACK-carrying one (same
        // #error-on-mismatch guarantee as BLAS). On the OpenBLAS tiers its
        // gate rides the BLAS resolution (LAPACKE is bundled); on the
        // explicit tier it requires BLADE_LAPACK_LINK -- see lapackAvailable.
        let usesLapackShim = cppText.Contains "#include \"blade_lapack.hpp\""
        let lapackGateOn = Blade.LinAlgPatterns.lapackAvailable ()
        // Split into a COMPILE half (defines + -I, precedes the source) and
        // a LINK half (library inputs, follows it); DEFINES stay per-header
        // (`wantsBlas`/`wantsLapack` each gate on include-present AND its own flag).
        let wantsBlas = usesLinalgShim && blasGateOn
        let wantsLapack = usesLapackShim && lapackGateOn
        let (blasCompileFlags, blasLinkFlags) =
            if not (wantsBlas || wantsLapack) then ("", "")
            else Blade.LinAlgPatterns.blasBuildFlags wantsBlas wantsLapack

        // The DEVICE half. `blade_linalg_cuda.hpp`'s include line is written
        // by codegen exactly when a node route resolved to `CudaBlas`; the
        // resulting shared library joins `extraLinkInputs`, linked after
        // the source. Handled here rather than at each caller, so every
        // caller gets it without knowing the backend exists.
        let deviceBuild =
            if cppText.Contains cublasShimInclude then
                buildCublasDevice cppFullPath |> Result.map (fun lib -> [lib])
            else Ok []
        match deviceBuild with
        | Error e -> Error (BuildFailure.cublasDeviceFailed e)
        | Ok deviceInputs ->

        let extraFlags = (extraLinkInputs @ deviceInputs) |> List.map (fun p -> $" \"{Path.GetFullPath p}\"") |> String.concat ""
        // The run record's build policy and library routes (blade_run_record.hpp
        // stringizes these). On the COMMAND LINE, not in the emitted text, so
        // the .cpp stays environment-free; the executable cache keys on args.
        let hostFlags, fpc = optFlagsAndContract ()
        let rrDefines =
            let tok (frag: string) =
                match frag.IndexOf '=' with
                | -1 -> "off"
                | i -> frag.Substring(i + 1).Trim()
            let march = (let f = marchFlag () in if f = "" then "off" else tok f)
            let flag (b: bool) = if b then "1" else "0"
            $" -DBLADE_RR_MARCH={march} -DBLADE_RR_FPC={fpc} -DBLADE_RR_REASSOC={flag (Blade.CodeGenState.fpReassocEnabled ())} -DBLADE_RR_BLAS={flag wantsBlas} -DBLADE_RR_LAPACK={flag wantsLapack} -DBLADE_RR_CUBLAS={flag (not (List.isEmpty deviceInputs))}"
        // Revision reuse: a program with a tiled binding (the include line is
        // written by codegen exactly then) carries the toolchain identity its
        // tile files are keyed under; the store is evicted here, never in C++.
        let tileDefines =
            if cppText.Contains "#include \"blade_tilecache.hpp\"" then
                (match tileCacheDir () with Some d -> evictTileCache d | None -> ())
                let tid = toolchainIdentity (hostFlags + " " + ompFlag)
                $" -DBLADE_TOOLCHAIN_ID={tid}"
            else ""
        // Split at the output: `compileHalf` is everything that decides how a
        // header is compiled (the precompiled prelude is built with exactly
        // it); `args` is the same text as before the split, so the executable
        // cache's keys are unchanged.
        // -Bsymbolic: the library's own array new / delete, never the host's (a Windows DLL binds that way anyway).
        let (libCompile, libLink) =
            if not isLibrary then ("", "")
            elif Platforms.os = Platforms.Windows then ("", " -shared")
            else (" -fPIC -fvisibility=hidden", " -shared -Wl,-Bsymbolic")
        let compileHalf = $"-std=c++17 {hostFlags}{rrDefines}{tileDefines} {ompFlag} {safetyFlags}{blasCompileFlags}{mpiCompileFlags}{libCompile}"
        let linkHalf = $"{libLink} -o \"{exeFullPath}\" \"{cppFullPath}\"{extraFlags}{netcdfFlags}{mpiFlags}{blasLinkFlags}"
        let args = compileHalf + linkHalf
        
        // The executable cache (Stage 4.1, above). v1 scope, deliberately
        // narrow -- every excluded lane is one whose inputs are not fully
        // captured by (args, cppText, headers):
        //   - extra link inputs / the cuBLAS device half: the .dll or .so was
        //     built by another toolchain in this same run; its content is not
        //     in the key.
        //   - memcheck: rerouted to compileCppMemcheck long before this point.
        let cacheSlot =
            if not (List.isEmpty extraLinkInputs) || not (List.isEmpty deviceInputs) then None
            else
                match exeCacheDir () with
                | None -> None
                | Some dir -> Some (dir, exeCacheKey args cppText exeFullPath cppFullPath)

        match cacheSlot with
        | Some (dir, key) when tryExeCacheHit dir key exeFullPath ->
            CompileStats.recordCacheHit ()
            Ok exeFullPath
        | _ ->

        // One g++ process: Error = it timed out; Ok = (exit code, its output).
        let runGpp (gppArgs: string) : Result<int * string, BuildFailure> =
            let psi = ProcessStartInfo("g++", gppArgs)
            psi.RedirectStandardOutput <- true
            psi.RedirectStandardError <- true
            psi.UseShellExecute <- false
            psi.CreateNoWindow <- true

            use proc = Blade.Nullness.startProcess psi
            // Drain both streams on dedicated threads -- never the thread pool (Runtime.readToEndOffPool)
            let stdoutTask = Blade.Runtime.readToEndOffPool proc.StandardOutput
            let stderrTask = Blade.Runtime.readToEndOffPool proc.StandardError

            let gppWatch = Stopwatch.StartNew ()
            // 300s: spectra-scale generated programs (rank-2 transforms, capped
            // at 65536 cells) can legitimately push g++ this long under -O3.
            if not (proc.WaitForExit(300000)) then
                (try proc.Kill true with _ -> ())
                Error (BuildFailure.gppTimedOut ())
            else
                let stdout = stdoutTask.Result
                let stderr = stderrTask.Result
                let allOutput =
                    [if not (String.IsNullOrWhiteSpace stdout) then yield stdout
                     if not (String.IsNullOrWhiteSpace stderr) then yield stderr]
                    |> String.concat "\n"
                CompileStats.recordGpp gppWatch.Elapsed
                Ok (proc.ExitCode, allOutput)

        // The precompiled prelude (above), when one is ready for this program's
        // leading include block and these flags. A program that carries an
        // `#error` guard is refused by g++ either way, so it is not offered one.
        // ANY failure with the prelude is re-run without it: the verdict and
        // the text reported are always the plain compile's.
        let prelude =
            if cppText.Contains "#error" then None
            else tryPrecompiledPrelude compileHalf cppText
        let outcome =
            match prelude with
            | None -> runGpp args
            | Some (pchKey, preludePath) ->
                match runGpp ($"{compileHalf} -include \"{preludePath}\"{linkHalf}") with
                | Ok (0, out) ->
                    CompileStats.recordPchUse ()
                    Ok (0, out)
                | _ ->
                    CompileStats.recordPchRetry ()
                    let plain = runGpp args
                    (match plain with
                     | Ok (0, _) -> notePreludeOnlyFailure pchKey
                     | _ -> ())
                    plain

        match outcome with
        | Error e -> Error e
        | Ok (0, _) ->
            // Publish for the next identical translation unit. Best-effort:
            // a store that fails costs a future recompile, never this result.
            (match cacheSlot with
             | Some (dir, key) -> storeExeCache dir key exeFullPath
             | None -> ())
            Ok exeFullPath
        | Ok (exitCode, allOutput) ->
            Error (BuildFailure.gppFailed exitCode allOutput args)
    with ex ->
        Error (BuildFailure.gppException ex)

/// `compileCppWithExtraSource` for a caller that does not hold the generated
/// source in memory (it is read back off disk, once).
let compileCppWithExtra (extraLinkInputs: string list) (cppFile: string) (outputDir: string) : Result<string, BuildFailure> =
    compileCppWithExtraSource None extraLinkInputs cppFile outputDir

/// Compile a C++ file with g++ (no extra link inputs), passing the generated
/// source the caller just wrote so the backend sniffs need no disk read.
let compileCppSource (srcText: string option) (cppFile: string) (outputDir: string) : Result<string, BuildFailure> =
    compileCppWithExtraSource srcText [] cppFile outputDir

/// Compile a C++ file with g++ (no extra link inputs).
let compileCpp (cppFile: string) (outputDir: string) : Result<string, BuildFailure> =
    compileCppWithExtraSource None [] cppFile outputDir

/// Compile a CUDA (.cu) file with nvcc. nvcc auto-selects the host compiler
/// (cl.exe on Windows, g++ on Linux). Host-side warning flags are passed
/// through with -Xcompiler. Mirrors compileCpp's subprocess machinery.
let compileCuda (cuFile: string) (_outputDir: string) : Result<string, BuildFailure> =
    try
        let exeExt = Platforms.exeExtension
        let exeFile = Blade.Nullness.changeExtension cuFile exeExt
        let cuFullPath = Path.GetFullPath(cuFile)
        let exeFullPath = Path.GetFullPath(exeFile)

        // Host-compiler passthrough for the narrowing safety net: nvcc's own
        // front-end doesn't accept -Werror=float-conversion, so route it via
        // -Xcompiler (cl.exe uses different flag spellings, so Windows drops
        // the g++-specific ones and relies on nvcc/cl defaults).
        let args = cudaProgramArgs (Platforms.os = Platforms.Windows) exeFullPath cuFullPath

        let psi = ProcessStartInfo("nvcc", args)
        psi.RedirectStandardOutput <- true
        psi.RedirectStandardError <- true
        psi.UseShellExecute <- false
        psi.CreateNoWindow <- true

        use proc = Blade.Nullness.startProcess psi
        let stdoutTask = Blade.Runtime.readToEndOffPool proc.StandardOutput
        let stderrTask = Blade.Runtime.readToEndOffPool proc.StandardError

        if not (proc.WaitForExit(120000)) then
            try proc.Kill true with _ -> ()
            Error (BuildFailure.nvccTimedOut ())
        else

        let stdout = stdoutTask.Result
        let stderr = stderrTask.Result
        let allOutput =
            [if not (String.IsNullOrWhiteSpace stdout) then yield stdout
             if not (String.IsNullOrWhiteSpace stderr) then yield stderr]
            |> String.concat "\n"

        if proc.ExitCode = 0 then
            Ok exeFullPath
        else
            Error (BuildFailure.nvccFailed proc.ExitCode allOutput args)
    with ex ->
        Error (BuildFailure.nvccException ex)

/// Compiles a CUDA program split across two files: nvcc compiles the .cu
/// (device kernels) to an object, g++ compiles the .cpp (host program -- no
/// CUDA syntax, only an extern "C" prototype) to an object, then nvcc links
/// both (resolving the CUDA runtime automatically). The extern "C" launch
/// wrapper is the unmangled boundary symbol both compilers agree on.
let compileCudaSplit (cuFile: string) (cppFile: string) (outputDir: string) : Result<string, BuildFailure> =
    let onWindows = Platforms.os = Platforms.Windows
    let exeExt = Platforms.exeExtension
    let cuFull = Path.GetFullPath(cuFile)
    let cppFull = Path.GetFullPath(cppFile)
    let objExt = Platforms.objExtension
    let cuObj = Blade.Nullness.changeExtension cuFull (".cu" + objExt)
    let cppObj = Path.ChangeExtension(cppFull, ".cpp" + objExt)
    let exeFull = Path.GetFullPath(Path.Combine(outputDir, (Blade.Nullness.fileStem cppFile) + exeExt))
    if onWindows then
        // Windows: pure MSVC toolchain, nvcc-orchestrated -- nvcc drives
        // cl.exe as the host compiler for both halves, then links, keeping
        // a single C++ ABI (no cross-ABI link fragility). Requires cl.exe
        // on PATH. No OpenMP here: the rank-1 cuda host half has no
        // parallel loop. /Zc:preprocessor (CCCL refuses MSVC's traditional
        // preprocessor) applies to the .cu compile only.
        let nvccCu  = cudaObjectArgs true cuObj cuFull
        let nvccCpp = $"-std=c++17 -O2 -c -o \"{cppObj}\" \"{cppFull}\""
        let nvccLink = $"-std=c++17 -O2 -o \"{exeFull}\" \"{cuObj}\" \"{cppObj}\""
        match runProc "nvcc" nvccCu 120000 with
        | Error e -> Error e
        | Ok () ->
            match runProc "nvcc" nvccCpp 120000 with
            | Error e -> Error e
            | Ok () ->
                match runProc "nvcc" nvccLink 120000 with
                | Error e -> Error e
                | Ok () -> Ok exeFull
    else
        // Linux: nvcc compiles the .cu (host code via g++), g++ compiles the
        // .cpp; both share the g++ ABI, so the split + link is safe.
        // `-fwrapv` on both host halves: integer overflow WRAPS (formalism
        // section 2.4), as on every other g++ line (optFlags). MSVC hosts (the
        // Windows arm above) have no such flag and are outside that clause.
        let nvccCu = cudaObjectArgs false cuObj cuFull
        let gppCpp = $"-std=c++17 -O2 -fwrapv -fopenmp -Werror=float-conversion -Werror=narrowing -c -o \"{cppObj}\" \"{cppFull}\""
        let nvccLink = $"-std=c++17 -O2 -Xcompiler -fopenmp -o \"{exeFull}\" \"{cuObj}\" \"{cppObj}\""
        match runProc "nvcc" nvccCu 120000 with
        | Error e -> Error e
        | Ok () ->
            match runProc "g++" gppCpp 60000 with
            | Error e -> Error e
            | Ok () ->
                match runProc "nvcc" nvccLink 120000 with
                | Error e -> Error e
                | Ok () -> Ok exeFull

/// Hybrid mpi+cuda build: the .cu becomes a self-contained MSVC DLL (nvcc
/// -shared drives cl.exe; the launch wrappers are dllexport'd extern "C"),
/// and the host .cpp takes the g++ path (-fopenmp, -lmsmpi) linking the DLL
/// directly (MinGW reads DLL export tables, as for netcdf.dll) so no
/// MS-MPI SDK import lib or cross-ABI object link is needed.
let compileCudaMpiHybrid (cuFile: string) (cppFile: string) (outputDir: string) : Result<string, BuildFailure> =
    let caps = capabilities.Value
    if not caps.HasNvcc then Error (BuildFailure.skipped "requires CUDA, nvcc not found")
    elif caps.Platform = PWindows && not caps.HasCl then Error (BuildFailure.skipped "requires CUDA, cl.exe not found (nvcc host compiler)")
    elif not caps.HasGpp then Error (BuildFailure.skipped "requires g++, not found")
    else
        let cuFull = Path.GetFullPath cuFile
        let dllExt = if caps.Platform = PWindows then ".dll" else ".so"
        let dllFull = Path.Combine(Path.GetFullPath outputDir, Blade.Nullness.fileStem cuFile + "_cuda" + dllExt)
        // /Zc:preprocessor on Windows: CCCL (thrust/complex.h) refuses MSVC's
        // traditional preprocessor (see compileCudaSplit).
        match runProc "nvcc" (cudaSharedArgs (caps.Platform = PWindows) dllFull cuFull) 180000 with
        | Error e -> Error e
        | Ok () -> compileCppWithExtra [dllFull] cppFile outputDir

/// Identity stamp for one clang binary without spawning it: path, size,
/// mtime ticks. A replaced or upgraded clang changes the stamp — the same
/// stamp-not-hash choice `linkedDllStamp` makes for toolchain binaries.
///
/// The stamp is of the FILE the name launches: a bare name (BLADE_LLVM_CLANG
/// is used verbatim, so it may be one) is looked up in `dirs` first, and a
/// link is followed. It used to stamp the name as given, so a clang found on
/// PATH was always `clang:missing` and an upgrade kept every cached program.
let internal clangStampIn (dirs: string list) (clang: string) : string =
    try
        match resolveToolIn dirs clang with
        | None -> $"{clang}:missing"
        | Some path ->
            let target =
                match File.ResolveLinkTarget(path, true) with
                | null -> path
                | t -> t.FullName
            let fi = FileInfo(target)
            $"{target}:{fi.Length}:{fi.LastWriteTimeUtc.Ticks}"
    with _ -> $"{clang}:?"

let private clangStamp (clang: string) : string = clangStampIn (toolSearchDirs ()) clang

/// The preprocessor defines the shim is compiled with, beyond `-c -O2`. A
/// memcheck build (BLADE_MEMCHECK=1) compiles the allocator with its
/// retained-block cache OFF (`blade_llvm_shim.c`, BLADE_POOL_CACHE_OFF): a
/// cached free is no free at all to a leak counter, and it hides a
/// use-after-free. The ENVIRONMENT setting is not a C define by itself; this is
/// where it becomes one. Read per call, like every environment gate here.
/// BLADE_POOL_CENSUS turns the shim's count of blocks on beside it (gap G78).
///
/// BLADE_POOL_RETAIN (round-3 A4, gap G52): a NON-default pool-retention
/// policy becomes `-DBLADE_POOL_MAX_BLOCK=<bytes> -DBLADE_POOL_BUDGET=<bytes>`
/// here -- the C++ lane's twin defines, which that lane writes into the
/// emitted text instead. They are part of `flags`, so they enter the shim
/// object's identity hash and, through it, `llvmExeCacheKey`. The default
/// adds nothing (the default shim object and its key are unchanged in shape).
/// Its `small` arm (gap G677) adds `-DBLADE_POOL_SMALL=1` the same way.
let internal llvmShimDefines () : string =
    let retention = Blade.Toolchain.poolRetention ()
    Blade.Toolchain.warnPoolRetention retention
    let pool =
        Blade.Toolchain.poolRetentionDefines retention
        @ (Blade.Toolchain.poolPlacementDefines (Blade.Toolchain.poolPlacement ()) |> List.filter (fun (name, _) -> name <> "BLADE_POOL_ALIGN_MIN"))
        |> List.map (fun (name, bytes) -> $" -D{name}={bytes}")
        |> String.concat ""
    (if CodeGen.memcheckEnabled () then " -DBLADE_POOL_CACHE_OFF=1 -DBLADE_POOL_CENSUS=1" else "") + pool

/// What a clang link of the shim adds: clang links no libm by itself, and on
/// Windows it is part of ucrt.
let internal clangLibmArg = if Platforms.os = Platforms.Windows then "" else " -lm"

/// What `-march=native` ACTUALLY SELECTED for one clang on this machine,
/// hashed -- the LLVM lane's twin of `nativeTargetIdentity`, and missing from
/// its key until the same failure found it. `llvmOptFlags` passes `-march=native`
/// as TEXT, identical on every runner, while the vector ISA behind it is not:
/// a binary built on an AVX-512 Xeon runner, cached, and restored onto one
/// without AVX-512 dies at STATUS_ILLEGAL_INSTRUCTION (-1073741795) -- and
/// only the programs whose hot loops vectorized with EVEX-only instructions
/// do, so a few tests per night went red on a lane that "compiles and links"
/// every time, because a cache hit is a file copy, not a compile.
///
/// Asks CLANG, not g++ (this lane runs with no g++ in the loop, and the two
/// may not resolve `native` alike): `-###` prints the cc1 line without
/// compiling, and only its `-target-cpu` / `-target-feature` tokens are kept,
/// so the working directory and the input name the line also carries cannot
/// perturb the key. One subprocess per clang path per run; empty on failure,
/// the same choice `nativeTargetIdentity` makes.
let private clangFacts =
    System.Collections.Concurrent.ConcurrentDictionary<string, struct (string * int option)>()

/// The major version in what clang prints about itself ("Ubuntu clang version
/// 18.1.3 (1ubuntu1)" is 18), or None when it names none.
let internal clangMajorIn (text: string) : int option =
    let m = System.Text.RegularExpressions.Regex.Match(text, @"\bclang version (\d+)")
    if m.Success then Some (int m.Groups[1].Value) else None

/// The `-###` line's two answers: the native target's identity (above) and the
/// compiler's major version, which clang prints ahead of it.
let private clangFactsOf (clang: string) : struct (string * int option) =
    clangFacts.GetOrAdd(clang, fun clang ->
        try
            let devNull = if Platforms.os = Platforms.Windows then "NUL" else "/dev/null"
            let psi = ProcessStartInfo(clang, $"-### -march=native -x c -c - -o {devNull}")
            psi.RedirectStandardInput <- true
            psi.RedirectStandardOutput <- true
            psi.RedirectStandardError <- true
            psi.UseShellExecute <- false
            psi.CreateNoWindow <- true
            use proc = Blade.Nullness.startProcess psi
            proc.StandardInput.Close()
            Blade.Runtime.readToEndOffPool proc.StandardOutput |> ignore
            let err = Blade.Runtime.readToEndOffPool proc.StandardError
            proc.WaitForExit(10000) |> ignore
            let tokens =
                err.Result.Split([| ' '; '\t'; '\r'; '\n' |], StringSplitOptions.RemoveEmptyEntries)
                |> Array.map _.Trim('"')
            let selected =
                tokens
                |> Array.pairwise
                |> Array.choose (fun (flag, value) ->
                    if flag = "-target-cpu" || flag = "-target-feature" then Some $"{flag} {value}" else None)
            let identity =
                if selected.Length = 0 then ""
                else
                    use sha = System.Security.Cryptography.SHA256.Create()
                    sha.ComputeHash(System.Text.Encoding.UTF8.GetBytes(String.concat "\n" selected))
                    |> Array.map _.ToString("x2")
                    |> String.concat ""
            struct (identity, clangMajorIn err.Result)
        with _ -> struct ("", None))

let private clangNativeTargetIdentity (clang: string) : string =
    let struct (identity, _) = clangFactsOf clang
    identity

/// The first clang major version whose SLP vectorizer this lane trusts.
let internal clangSlpTrustedFrom = 19

/// The flag that keeps an OLDER clang's SLP vectorizer off the lane's code (gap
/// G802, owner's ruling 2026-12-24): clang 18 compiles a licensed three-cell fold
/// wrongly for AVX-512 (the third product of each sum is dropped, silently), and
/// is right with the flag; 19.1.1 and 20.1.2 are right without it. Any target,
/// and also a clang that does not say its version: the fault gives a wrong value
/// and no sign of it. The loop vectorizer stays on.
let internal clangSlpFlagFor (major: int option) : string =
    match major with
    | Some m when m >= clangSlpTrustedFrom -> ""
    | _ -> " -fno-slp-vectorize"

let internal clangSlpFlag (clang: string) : string =
    let struct (_, major) = clangFactsOf clang
    clangSlpFlagFor major

let private clangMacros = System.Collections.Concurrent.ConcurrentDictionary<struct (string * string), Set<string>>()

/// The macros clang predefines for the target this lane compiles for
/// (`-march=` included): what a runtime header would test with `#if`. One run
/// of the preprocessor per clang and setting; empty on failure.
let private clangTargetMacros (clang: string) : Set<string> =
    let march = marchFlag ()
    clangMacros.GetOrAdd(struct (clang, march), fun _ ->
        try
            let devNull = if Platforms.os = Platforms.Windows then "NUL" else "/dev/null"
            // features.h (by way of math.h) says whether the C library is glibc
            let psi = ProcessStartInfo(clang, $"-E -dM{march} -x c -include math.h {devNull}")
            psi.RedirectStandardOutput <- true
            psi.RedirectStandardError <- true
            psi.UseShellExecute <- false
            psi.CreateNoWindow <- true
            use proc = Blade.Nullness.startProcess psi
            let err = Blade.Runtime.readToEndOffPool proc.StandardError
            let out = proc.StandardOutput.ReadToEnd()
            proc.WaitForExit(10000) |> ignore
            err.Wait()
            out.Split('\n')
            |> Array.choose (fun l -> match l.Split(' ', 3) with | [| "#define"; name; _ |] | [| "#define"; name |] -> Some name | _ -> None)
            |> Set.ofArray
        with _ -> Set.empty)

/// The vector forms blade_vecmath.h has on clang's target, as cells per call:
/// none, four (AVX2 and FMA) or four and eight (AVX-512). The header's own test.
let internal clangVecmathLanes (clang: string) : int list =
    let has = clangTargetMacros clang
    if not (List.forall has.Contains [ "__linux__"; "__GLIBC__"; "__x86_64__"; "__AVX2__"; "__FMA__" ]) then []
    elif has.Contains "__AVX512F__" then [ 4; 8 ]
    else [ 4 ]

/// 512-bit vectors for the program's own code (BLADE_VECTOR_WIDTH). LLVM, like
/// g++, prefers 256 bits on every Intel CPU with AVX-512, by the tuning feature
/// `prefer-256-bit`; a `.ll` takes no `-mprefer-vector-width` (that is an
/// option of the C front end), so the feature is taken off instead. `auto`: on
/// a target with AVX512-BF16, the C++ lane's rule (blade_portability.hpp). For the whole program, where the C++ lane chooses
/// loop by loop: g++ loses on a loop that reads across rows, because it finds
/// each row through a table of pointers; this lane's arrays are flat.
let internal clangWidthFlag (clang: string) : string =
    let target (macro: string) = (clangTargetMacros clang).Contains macro
    match Knobs.vectorWidthMode () with
    | Knobs.Width512 when target "__x86_64__" -> " -Xclang -target-feature -Xclang -prefer-256-bit"
    | Knobs.WidthAuto when target "__AVX512BF16__" -> " -Xclang -target-feature -Xclang -prefer-256-bit"
    | _ -> ""


/// Build the BLADE_LLVM lane's runtime shim into `outputDir`, returning the
/// object to link and its IDENTITY (a hash of everything the `clang -c` reads
/// or is told: the shim source text, the full flag/define string, and the
/// clang stamp).
///
/// The object is NAMED by that identity (`blade_llvm_shim-<hash>.o`) and reused
/// only when a file of exactly that name exists. It used to be one fixed name
/// reused by TIMESTAMP alone, so a memcheck build in a directory that already
/// held a normal build linked the normal object -- the retained-block cache
/// silently ON under the leak counter (bench/notes/microkernel-sketches-review.md (removed 2026-10-24; in git history at cf2028cc)
/// M0). Now two configurations sharing a directory each link their own object,
/// and a rebuild in the same configuration is still one link input, not a C
/// compile. The identity also enters the executable cache key
/// (`llvmExeCacheKey`), so a cached exe is never one linked against a
/// differently-configured shim.
let internal buildLlvmShim (clang: string) (outputDir: string) : Result<string * string, BuildFailure> =
    let dir = Path.GetFullPath outputDir
    let src = Path.Combine(dir, EmitLlvm.shimFileName)
    if not (File.Exists src) then
        Error (BuildFailure.toolMissing "llvm shim" $"llvm shim source missing at {src} (EmitLlvm.deployShim should have written it)")
    else
        let flags = "-c -O2" + clangSlpFlag clang + llvmShimDefines ()
        let srcText = File.ReadAllText src
        // The headers the shim #includes from its own directory (deployed
        // beside it by EmitLlvm.deployShim): their text is part of what the
        // compile reads, so it is part of the identity -- an edited header
        // must never link a stale object.
        let headerTexts =
            EmitLlvm.shimIncludedHeaders |> List.map (fun h ->
                let p = Path.Combine(dir, h)
                if File.Exists p then h + "\n" + File.ReadAllText p else h + ":missing")
        let identity =
            use sha = System.Security.Cryptography.SHA256.Create()
            sha.ComputeHash(System.Text.Encoding.UTF8.GetBytes(String.concat "\n" ([ "blade-llvm-shim-v1"; clangStamp clang; flags; srcText ] @ headerTexts)))
            |> Array.map _.ToString("x2")
            |> String.concat ""
        let stem = Path.GetFileNameWithoutExtension EmitLlvm.shimFileName
        let obj = Path.Combine(dir, $"{stem}-{identity.Substring(0, 16)}{Platforms.objExtension}")
        if File.Exists obj then Ok (obj, identity)
        else
            // Compile beside the final name and move into place, so a compile
            // killed half way never leaves a truncated object under a name
            // the next build would trust. The private name is unique per
            // BUILD, not per process: the parallel corpus runner builds the
            // first few programs of a directory at once, in one process.
            let tmp = obj + "." + Guid.NewGuid().ToString("N") + ".tmp"
            let args = $"{flags} -o \"{tmp}\" \"{src}\""
            match runProc clang args 120000 with
            | Error e ->
                (try File.Delete tmp with _ -> ())
                Error e
            | Ok () ->
                // Never over an object already there: the name is the content's
                // identity, so the build that got there first placed the same
                // object, and a linker may have it open (replacing it then is
                // "access denied" on Windows, which failed the program).
                try
                    File.Move(tmp, obj, false)
                    Ok (obj, identity)
                with ex ->
                    (try File.Delete tmp with _ -> ())
                    if File.Exists obj then Ok (obj, identity)
                    else Error (BuildFailure.fileStepFailed obj ex.Message $"llvm shim object could not be placed at {obj}: {ex.Message}")

/// The LLVM lane's twin of `exeCacheKey` (Stage 4.1). Differences, each
/// deliberate: the compiler identity is the clang STAMP, not `gppIdentity`;
/// the runtime input is the shim SOURCE text (the `.o` is a link input whose
/// content the argument string cannot see); the native-target identity is
/// clang's own resolution of `native`; and the version tag is its own, so the
/// two lanes can never collide on a key. v2: v1 keys carried no CPU identity,
/// so no v1 entry can say which CPU it was built for and none is trusted.
/// v3: the runtime input is the shim OBJECT's identity (`buildLlvmShim`:
/// source + flags + defines + clang), not the source text alone, so a
/// memcheck (cache-off) exe and a normal one can never share an entry; the
/// object's path is normalized out of the argument text like the exe's.
let private llvmExeCacheKey (clang: string) (args: string) (llText: string) (shimIdentity: string) (shimObjPath: string) (exeFullPath: string) (llFullPath: string) : string =
    let normalizedArgs = args.Replace(exeFullPath, "<EXE>").Replace(llFullPath, "<LL>").Replace(shimObjPath, "<SHIM>")
    let shimText = shimIdentity
    let material =
        String.concat " "
            [ "blade-llvm-exe-cache-v3"
              clangStamp clang
              normalizedArgs
              // Only when the flag is `native`, as in `exeCacheKey`: an
              // explicit `-march=` is portable text `normalizedArgs` carries.
              (if (marchFlag ()).Contains "native" then clangNativeTargetIdentity clang else "")
              shimText
              llText ]
    use sha = System.Security.Cryptography.SHA256.Create()
    sha.ComputeHash(System.Text.Encoding.UTF8.GetBytes material)
    |> Array.map _.ToString("x2")
    |> String.concat ""

// ---------------------------------------------------------------------------
// The LLVM lane's TILE CORE object (bench/notes/microkernel-sketches-review.md (removed 2026-10-24; in git history at cf2028cc)
// item M6): blade_llvm_tiles.c over blade_tiles.h -- the same arithmetic core
// the C++ lane's blade_pgemm::dsyrk_tri includes -- compiled by clang as C.
//
// SEPARATE from the print/panic/alloc shim on purpose: the shim is built
// `-O2` with no target or contraction flags (its job is I/O bytes), while the
// tile must be built with the lane's NUMERIC policy, so one object per policy.
// The object is CONTENT-ADDRESSED: its file name carries the key (source +
// header text, clang stamp, the full flag string, and -- when -march is
// native -- what native resolved to), so a BLADE_FP_CONTRACT or BLADE_MARCH
// switch in the same build directory compiles and links a DIFFERENT object
// instead of reusing a stale one by timestamp. Only programs whose `.ll`
// calls the core get it compiled or linked at all.
// ---------------------------------------------------------------------------

/// The clang flags the tile object is built with: the lane's own optimization
/// flags plus the contraction mode its IR uses (`contract` per instruction
/// <=> `-ffp-contract=fast`), so the tile contracts exactly where the nest it
/// replaces would. Re-read per call (env pins).
let llvmTilesFlags () : string =
    $"-c -x c -std=c11 {(llvmOptFlags ())}{(EmitLlvm.tilesContractFlag ())}"

/// The tile object's identity key (hex, 16 chars used in the file name).
let private llvmTilesKey (clang: string) (flags: string) (srcText: string) (hdrText: string) : string =
    let material =
        String.concat "\n"
            [ "blade-llvm-tiles-v1"
              clangStamp clang
              flags
              (if (marchFlag ()).Contains "native" then clangNativeTargetIdentity clang else "")
              srcText
              hdrText ]
    use sha = System.Security.Cryptography.SHA256.Create()
    sha.ComputeHash(System.Text.Encoding.UTF8.GetBytes material)
    |> Array.map _.ToString("x2")
    |> String.concat ""

/// Build (or reuse) the tile-core object in `outputDir` for the CURRENT
/// policy, returning its path and its key. Expects EmitLlvm.deployShim to have
/// written blade_llvm_tiles.c and its two headers beside the `.ll`.
let buildLlvmTilesObject (clang: string) (outputDir: string) : Result<string * string, BuildFailure> =
    let dir = Path.GetFullPath outputDir
    let src = Path.Combine(dir, EmitLlvm.tilesSourceFileName)
    let hdrs = [ EmitLlvm.tilesHeaderFileName; EmitLlvm.tilesCoreHeaderFileName; EmitLlvm.pickHeaderFileName ] |> List.map (fun h -> Path.Combine(dir, h))
    if not (File.Exists src) || not (hdrs |> List.forall File.Exists) then
        Error (BuildFailure.toolMissing "llvm tile core" $"llvm tile core source missing at {src} (EmitLlvm.deployShim should have written it)")
    else
        let flags = llvmTilesFlags () + clangSlpFlag clang
        let key = llvmTilesKey clang flags (File.ReadAllText src) (hdrs |> List.map File.ReadAllText |> String.concat "\n")
        let obj =
            Path.Combine(dir, Blade.Nullness.fileStem EmitLlvm.tilesSourceFileName
                              + "-" + key.Substring(0, 16) + Platforms.objExtension)
        if File.Exists obj then Ok (obj, key)
        else
            // Compile to a private name, then move: a concurrent build in the
            // same directory never links a half-written object.
            let tmp = obj + "." + Guid.NewGuid().ToString("N") + ".tmp"
            match runProc clang $"{flags} -I \"{dir}\" -o \"{tmp}\" \"{src}\"" 120000 with
            | Error e -> Error e
            | Ok () ->
                (try File.Move(tmp, obj, true) with _ -> ())
                if File.Exists obj then Ok (obj, key)
                elif File.Exists tmp then Ok (tmp, key)
                else Error (BuildFailure.fileStepFailed obj "vanished" $"llvm tile core object vanished after compiling {src}")

/// Build (or reuse) the bitcode of blade_llvm_inline.c in `outputDir`: the
/// runtime calls the program makes once per cell, linked into its module
/// before clang optimizes it. Content-addressed like the tile object.
let private buildLlvmInlineBitcode (clang: string) (outputDir: string) : Result<string * string, BuildFailure> =
    let dir = Path.GetFullPath outputDir
    let src = Path.Combine(dir, EmitLlvm.inlineSourceFileName)
    let hdrs = EmitLlvm.shimIncludedHeaders |> List.map (fun h -> Path.Combine(dir, h))
    if not (File.Exists src) || not (hdrs |> List.forall File.Exists) then
        Error (BuildFailure.toolMissing "llvm inline runtime" $"llvm inline runtime source missing at {src} (EmitLlvm.deployShim should have written it)")
    else
        let flags = $"-c -emit-llvm -x c -std=c11 {(llvmOptFlags ())}{(clangSlpFlag clang)}"
        let key = llvmTilesKey clang flags (File.ReadAllText src) (hdrs |> List.map File.ReadAllText |> String.concat "\n")
        let bc = Path.Combine(dir, Blade.Nullness.fileStem EmitLlvm.inlineSourceFileName + "-" + key.Substring(0, 16) + ".bc")
        if File.Exists bc then Ok (bc, key)
        else
            let tmp = bc + "." + Guid.NewGuid().ToString("N") + ".tmp"
            match runProc clang $"{flags} -I \"{dir}\" -o \"{tmp}\" \"{src}\"" 120000 with
            | Error e -> Error e
            | Ok () ->
                (try File.Move(tmp, bc, true) with _ -> ())
                if File.Exists bc then Ok (bc, key)
                elif File.Exists tmp then Ok (tmp, key)
                else Error (BuildFailure.fileStepFailed bc "vanished" $"llvm inline runtime vanished after compiling {src}")

/// Build (or reuse) the object of the math functions the program calls
/// (blade_llvm_vecmath.c, one BLADE_VEC_<FN> each) in `outputDir`.
let private buildLlvmVecmathObject (clang: string) (outputDir: string) (functions: string list) : Result<string * string, BuildFailure> =
    let dir = Path.GetFullPath outputDir
    let src = Path.Combine(dir, EmitLlvm.vecmathSourceFileName)
    let hdrs = EmitLlvm.vecmathIncludedHeaders |> List.map (fun h -> Path.Combine(dir, h))
    if not (File.Exists src) || not (hdrs |> List.forall File.Exists) then
        Error (BuildFailure.toolMissing "llvm vector math" $"llvm vector math source missing at {src} (EmitLlvm.deployShim should have written it)")
    else
        let defines = functions |> List.map (fun fn -> $" -DBLADE_VEC_{fn.ToUpperInvariant ()}") |> String.concat ""
        // no contraction: the bodies write out every fused operation themselves
        let flags = $"-c -x c -std=gnu11 {(llvmOptFlags ())} -ffp-contract=off{(clangSlpFlag clang)}{defines}"
        let key = llvmTilesKey clang flags (File.ReadAllText src) (hdrs |> List.map File.ReadAllText |> String.concat "\n")
        let obj = Path.Combine(dir, Blade.Nullness.fileStem EmitLlvm.vecmathSourceFileName + "-" + key.Substring(0, 16) + Platforms.objExtension)
        if File.Exists obj then Ok (obj, key)
        else
            let tmp = obj + "." + Guid.NewGuid().ToString("N") + ".tmp"
            match runProc clang $"{flags} -I \"{dir}\" -o \"{tmp}\" \"{src}\"" 120000 with
            | Error e -> Error e
            | Ok () ->
                (try File.Move(tmp, obj, true) with _ -> ())
                if File.Exists obj then Ok (obj, key)
                elif File.Exists tmp then Ok (tmp, key)
                else Error (BuildFailure.fileStepFailed obj "vanished" $"llvm vector math object vanished after compiling {src}")

/// What the emitted module does not say, because it depends on the target: the
/// vector forms of the math functions it calls. LLVM looks for them by name in
/// the module, and drops a declaration nothing uses unless it is kept.
let internal vecmathDeclarations (lanes: int list) (functions: string list) : string =
    if List.isEmpty lanes || List.isEmpty functions then ""
    else
        let forms = [ for fn in functions do for n in lanes -> fn, n ]
        let declared =
            forms |> List.map (fun (fn, n) ->
                let v = $"<{n} x double>"
                let args = if EmitLlvm.vecmathIsBinary fn then $"{v}, {v}" else v
                $"declare {v} @{EmitLlvm.vecmathVector fn n}({args}) nofree nosync nounwind willreturn memory(none)")
        let kept = forms |> List.map (fun (fn, n) -> $"ptr @{EmitLlvm.vecmathVector fn n}") |> String.concat ", "
        String.concat "\n"
            ([ ""; "; the vector forms on this target (Build.vecmathDeclarations)" ] @ declared
             @ [ $"@llvm.compiler.used = appending global [{forms.Length} x ptr] [{kept}], section \"llvm.metadata\""; "" ])

/// Compile and link a `.ll` the LLVM lane emitted into an executable.
///
/// ONE clang invocation does the whole back half -- textual IR in, native
/// executable out (probe P2 in the plan: no `opt`/`llc` orchestration is
/// needed, and none is wanted, since every fact the lane emits is designed for
/// the stock -O3 pipeline). `-Wno-override-module` silences the one benign
/// warning the deliberate absence of a target triple produces.
///
/// Cached like the g++ lane (same directory, same BLADE_EXE_CACHE gate, same
/// eviction) so a rebuild of unchanged source is a file copy on both lanes —
/// the plan's "no exe cache inverts the 4.5x on warm rebuilds" gap, closed.
let compileLlvmProgram (llFile: string) (outputDir: string) : Result<string, BuildFailure> =
    if CodeGen.memcheckEnabled () then
        Error (BuildFailure.skipped "LLVM does not support --memcheck (Debug + AddressSanitizer). Disable BLADE_LLVM.")
    else
    match resolveClang () with
    | None -> Error (BuildFailure.skipped "BLADE_LLVM is on but no clang was found (set BLADE_LLVM_CLANG)")
    | Some clang ->
        let dir = Path.GetFullPath outputDir
        let llFull, vecmathFunctions =
            let given = Path.GetFullPath llFile
            let text = try File.ReadAllText given with _ -> ""
            let functions =
                EmitLlvm.vecmathFunctions
                |> List.filter (fun fn -> text.Contains $"@{EmitLlvm.vecmathScalar fn}(")
            match vecmathDeclarations (if functions.IsEmpty then [] else clangVecmathLanes clang) functions with
            | "" -> given, functions
            | more ->
                let full = Path.Combine(dir, Blade.Nullness.fileStem llFile + ".target.ll")
                File.WriteAllText(full, text + more)
                full, functions
        let exeFull = Path.Combine(dir, Blade.Nullness.fileStem llFile + Platforms.exeExtension)
        // The tile core (M6) links only into programs that call it; its key
        // joins the exe cache key below (the object path in `args` lives in a
        // per-run directory, so the KEY is what identifies it).
        let tiles =
            let usesTiles =
                try (let t = File.ReadAllText llFull in EmitLlvm.tilesObjectSymbols |> List.exists (fun s -> t.Contains ("@" + s))) with _ -> false
            if usesTiles then buildLlvmTilesObject clang dir |> Result.map Some else Ok None
        let inlined =
            let callsOne =
                EmitLlvm.factEnabled EmitLlvm.factInline
                && (try (let t = File.ReadAllText llFull in EmitLlvm.inlineSymbols |> List.exists (fun s -> t.Contains ("@" + s + "("))) with _ -> false)
            if callsOne then buildLlvmInlineBitcode clang dir |> Result.map Some else Ok None
        let vecmath =
            if vecmathFunctions.IsEmpty then Ok None
            else buildLlvmVecmathObject clang dir vecmathFunctions |> Result.map Some
        match tiles, inlined, vecmath with
        | Error e, _, _ | _, Error e, _ | _, _, Error e -> Error e
        | Ok tiles, Ok inlined, Ok vecmath ->
        let vecmathArg, vecmathIdentity =
            match vecmath with
            | Some (obj, key) -> $" \"{obj}\"", $"\nvecmath:{key}"
            | None -> "", ""
        // (its path lives in a per-run directory: the key identifies it)
        let inlineArg, inlineIdentity =
            match inlined with
            | Some (bc, key) -> $" -Xclang -mlink-builtin-bitcode -Xclang \"{bc}\"", $"\ninline:{key}"
            | None -> "", ""
        let tilesArg, tilesIdentity =
            match tiles with
            | Some (obj, key) -> $" \"{obj}\"", $"\ntiles:{key}"
            | None -> "", ""
        match buildLlvmShim clang dir with
        | Error e -> Error e
        | Ok (shimObj, shimIdentity) ->
            let flatten = if EmitLlvm.factEnabled EmitLlvm.factFlatten then llvmLoopFlattenFlag else ""
            let args =
                $"{(llvmOptFlags ())}{(clangSlpFlag clang)}{(clangWidthFlag clang)}{llvmOrderedReductionsFlag}{flatten} -Wno-override-module{inlineArg} -o \"{exeFull}\" \"{llFull}\" \"{shimObj}\"{tilesArg}{vecmathArg}{clangLibmArg}"
            // A key that cannot be built (unreadable .ll) just skips the
            // cache, never the compile.
            let cacheSlot =
                match exeCacheDir () with
                | None -> None
                | Some cdir ->
                    try
                        let llText = File.ReadAllText llFull
                        // The paths of the extra link inputs lie in this run's own
                        // folder; their keys are in the identity below.
                        let keyArgs =
                            [ inlineArg; tilesArg; vecmathArg ]
                            |> List.filter (fun a -> a <> "")
                            |> List.fold (fun (t: string) a -> t.Replace(a, "")) args
                        Some (cdir, llvmExeCacheKey clang keyArgs llText (shimIdentity + tilesIdentity + inlineIdentity + vecmathIdentity) shimObj exeFull llFull)
                    with _ -> None
            match cacheSlot with
            | Some (cdir, key) when tryExeCacheHit cdir key exeFull -> Ok exeFull
            | _ ->
                match runProc clang args 180000 with
                | Error e -> Error e
                | Ok () ->
                    (match cacheSlot with
                     | Some (cdir, key) -> storeExeCache cdir key exeFull
                     | None -> ())
                    Ok exeFull

/// Compiles a generated source file according to its backend requirement,
/// resolved against the environment's capabilities. A skip is reported as
/// `Error (Skipped <reason>)`, which downstream skip handling reads with `BuildFailure.isSkip`.
/// `srcText` is the generated source the caller just wrote to `srcFile`, when
/// it still holds it; the g++ arm uses it instead of reading the file back.
let compileForBackendSource (srcText: string option) (caps: Capabilities) (req: BackendReq) (srcFile: string) (outputDir: string) : Result<string, BuildFailure> =
    match resolveCompile caps req with
    | UseGpp          -> compileCppSource srcText srcFile outputDir
    // ASan cannot instrument device code, and nvcc's host-side ASan story on
    // Windows is unsupported; a memcheck run of a CUDA-emitting program is a
    // skip, not a silently-uninstrumented build.
    | UseNvcc when CodeGen.memcheckEnabled () ->
        Error (BuildFailure.skipped "memcheck does not support the CUDA backend")
    | UseNvcc         -> compileCuda srcFile outputDir
    | SkipCompile why -> Error (BuildFailure.skipped why)

/// `compileForBackendSource` for a caller without the source in memory.
let compileForBackend (caps: Capabilities) (req: BackendReq) (srcFile: string) (outputDir: string) : Result<string, BuildFailure> =
    match resolveCompile caps req with
    | UseGpp          -> compileCpp srcFile outputDir
    // ASan cannot instrument device code, and nvcc's host-side ASan story on
    // Windows is unsupported; a memcheck run of a CUDA-emitting program is a
    // skip, not a silently-uninstrumented build.
    | UseNvcc when CodeGen.memcheckEnabled () ->
        Error (BuildFailure.skipped "memcheck does not support the CUDA backend")
    | UseNvcc         -> compileCuda srcFile outputDir
    | SkipCompile why -> Error (BuildFailure.skipped why)


/// Windows: make a launched program resolve netcdf.dll's dependency set from
/// the NetCDF install itself. A provider program links netcdf dynamically;
/// the loader finds netcdf.dll via PATH but resolves its own imports (its
/// bundled zlib1.dll among them) through the same PATH order, where MSYS2
/// ucrt64 -- ahead of the install because g++ needs it -- ships a shadowing
/// zlib1.dll, and the exe dies at startup with STATUS_ENTRYPOINT_NOT_FOUND
/// before main. Prepending <NETCDF_DIR>/bin lets the install's own
/// dependency set win. Read per call, like the other environment gates.
let private prependNetcdfBin (psi: ProcessStartInfo) =
    if Platforms.os = Platforms.Windows then
        match Toolchain.get Knobs.netcdfDir.Name with
        | Some dir when dir <> "" ->
            let bin = Path.Combine(dir, "bin")
            if Directory.Exists bin then
                let cur = match psi.Environment.TryGetValue "PATH" with | true, v -> v | _ -> ""
                psi.Environment["PATH"] <- bin + ";" + cur
        | _ -> ()

/// Name the way a compiled program DIED, from its exit code, or None for an
/// ordinary exit. A Blade program exits 0, or 1 through blade_rt::panic after
/// printing its own `error[BLxxxx]` line; anything else came from the OS
/// killing it, and before this `blade run` printed nothing at all -- the
/// program's stdout (often empty) and a bare nonzero status.
///
/// Windows reports an unhandled SEH exception as its NTSTATUS, which .NET
/// surfaces as a NEGATIVE int32. POSIX shells and .NET report a signal death
/// as 128 + signo. STATUS_ILLEGAL_INSTRUCTION is worth its hint: the usual
/// cause is an executable built with -march=native (the default) running on a
/// different CPU, e.g. a stale exe-cache entry or a copied binary.
/// The advice under a BL8017 report (the compiled program's own line, or describeCrashExit's).
let private stackOverflowNote =
    "  = note: bound the recursion's depth, or write the sequential structure as a recursive array (`let rec`) or a fold"
let describeCrashExit (exitCode: int) : string option =
    let nt (name: string) (hint: string) =
        let hex = (uint32 exitCode).ToString("X8")
        Some ($"program crashed: {name} (0x{hex}){hint}")
    if Platforms.os = Platforms.Windows then
        match uint32 exitCode with
        | 0xC0000005u -> nt "STATUS_ACCESS_VIOLATION" ""
        | 0xC0000094u -> nt "STATUS_INTEGER_DIVIDE_BY_ZERO" ""
        | 0xC0000095u -> nt "STATUS_INTEGER_OVERFLOW" ""
        // The program's own recursion ran out of stack: the interpreter's BL8017 panic, said by the
        // OS. The compiled program reports it itself first, naming the function its
        // shadow stack holds (blade_runtime.hpp / blade_llvm_shim.c, a vectored handler installed at
        // start: nothing per call); describeCrashExitAfter then adds only the note. This line is the
        // report when the program could not (another thread, a CUDA program, a build without it).
        | 0xC00000FDu ->
            Some ($"error[BL8017]: {StackGuard.programOverflowMessage} (STATUS_STACK_OVERFLOW, 0xC00000FD)\n"
                  + stackOverflowNote)
        | 0xC000001Du ->
            nt "STATUS_ILLEGAL_INSTRUCTION"
                " -- usually an executable built for another CPU (-march=native; set BLADE_MARCH or clear the exe cache)"
        | 0xC0000096u -> nt "STATUS_PRIVILEGED_INSTRUCTION" ""
        | 0xC000008Cu -> nt "STATUS_ARRAY_BOUNDS_EXCEEDED" ""
        | 0xC000008Eu -> nt "STATUS_FLOAT_DIVIDE_BY_ZERO" ""
        | 0xC0000409u -> nt "STATUS_STACK_BUFFER_OVERRUN" " (a fail-fast abort)"
        | 0xC0000374u -> nt "STATUS_HEAP_CORRUPTION" ""
        | 0xC0000135u -> nt "STATUS_DLL_NOT_FOUND" " (a runtime DLL is missing from PATH)"
        | 0xC0000139u -> nt "STATUS_ENTRYPOINT_NOT_FOUND" " (a runtime DLL on PATH is the wrong version)"
        | 0xC000013Au -> nt "STATUS_CONTROL_C_EXIT" ""
        | code when code >= 0xC0000000u -> nt "unhandled exception" ""
        | _ -> None
    else
        let sg (name: string) = Some ($"program crashed: {name} (exit {exitCode})")
        match exitCode with
        | 132 -> sg "SIGILL (illegal instruction -- an executable built for another CPU?)"
        | 134 -> sg "SIGABRT"
        | 135 -> sg "SIGBUS"
        | 136 -> sg "SIGFPE"
        | 137 -> sg "SIGKILL"
        | 139 -> sg "SIGSEGV"
        | _ -> None

/// describeCrashExit, given what the program wrote: a program that already reported its own stack
/// overflow (the `error[BL8017]` line of its handler, naming the function) gets only the note,
/// so the sentence is never printed twice.
let describeCrashExitAfter (exitCode: int) (programOutput: string) : string option =
    if Platforms.os = Platforms.Windows && uint32 exitCode = 0xC00000FDu
       && programOutput.Contains "error[BL8017]: " then
        Some (stackOverflowNote.TrimStart() + " (STATUS_STACK_OVERFLOW, 0xC00000FD)")
    elif Platforms.os <> Platforms.Windows && (exitCode = 139 || exitCode = 135)
         && programOutput.Contains "error[BL8017]: " then
        Some (stackOverflowNote.TrimStart() + $" (exit {exitCode})")
    else describeCrashExit exitCode
/// Run a compiled executable with an explicit working directory. `blade run`
/// builds in a private scratch directory but runs the program where its SOURCE
/// lives, so relative data paths keep resolving exactly as they did when the
/// executable was written beside the source.
let internal runExecutableInWithRecord (recordPath: string option) (cwd: string) (exeFile: string) : Result<int * string, BuildFailure> =
    try
        let exeFullPath = Path.GetFullPath(exeFile)
        let psi = ProcessStartInfo(exeFullPath)
        psi.RedirectStandardOutput <- true
        psi.RedirectStandardError <- true
        psi.UseShellExecute <- false
        psi.CreateNoWindow <- true
        psi.WorkingDirectory <- cwd
        prependNetcdfBin psi
        recordPath |> Option.iter (fun p -> psi.Environment["BLADE_RUN_RECORD"] <- p)
        
        use proc = Blade.Nullness.startProcess psi
        // Drain both streams on dedicated threads -- never the thread pool (Runtime.readToEndOffPool)
        let stdoutTask = Blade.Runtime.readToEndOffPool proc.StandardOutput
        let stderrTask = Blade.Runtime.readToEndOffPool proc.StandardError
        
        // 120s: simulation-scale examples (thousands of spectral steps) can
        // legitimately run long; corpus tests still finish well under a second.
        // Memcheck runs get 600s: /Od plus ASan interception is a 5-20x
        // slowdown on exactly those simulation-scale programs.
        let timeoutMs = if CodeGen.memcheckEnabled () then 600000 else 120000
        let runWatch = Stopwatch.StartNew ()
        if proc.WaitForExit(timeoutMs) then
            CompileStats.recordRun runWatch.Elapsed
            let stdout = stdoutTask.Result
            let stderr = stderrTask.Result
            let output = if String.IsNullOrEmpty(stderr) then stdout else stdout + "\n[stderr]: " + stderr
            Ok (proc.ExitCode, output)
        else
            try proc.Kill true with _ -> ()
            // WHAT IT MANAGED TO SAY, before it stopped saying anything.
            //
            // A bare "timed out after 120s" is not a diagnosis: it cannot
            // distinguish a program that hung before it printed a thing from
            // one that printed every correct value and then hung on the way
            // out, and those two have nothing in common but the symptom.
            //
            // The success path is untouched -- it still reads to end, so the
            // captured bytes stay byte-identical for the differential gates
            // that compare them. This is only reachable once the process is
            // dead, and killing it closes its pipe ends, which is exactly what
            // lets the readers complete with the partial content. Bounded, so
            // a wedged reader cannot turn a timeout into a second hang.
            let grab (t: System.Threading.Tasks.Task<string>) =
                try (if t.Wait 5000 then t.Result else "") with _ -> ""
            let describe (label: string) (text: string) =
                if String.IsNullOrWhiteSpace text then $"no {label}"
                else
                    let lines =
                        text.Replace("\r\n", "\n").Split('\n')
                        |> Array.filter (fun l -> l.Trim() <> "")
                    $"{lines.Length} line(s) of {label}, last: {(lines[lines.Length - 1].Trim())}"
            let printedOut = describe "stdout" (grab stdoutTask)
            let printedErr = describe "stderr" (grab stderrTask)
            Error (BuildFailure.runTimedOut (timeoutMs / 1000) $"{printedOut}; {printedErr}")
    with ex ->
        Error (BuildFailure.runException ex.Message)

let runExecutableIn (cwd: string) (exeFile: string) : Result<int * string, BuildFailure> =
    runExecutableInWithRecord None cwd exeFile

/// Run a compiled executable in its own directory (the harness contract).
let runExecutable (exeFile: string) : Result<int * string, BuildFailure> =
    runExecutableIn (match Blade.Nullness.directoryOf (Path.GetFullPath exeFile) with Some d -> d | None -> Blade.Failure.unreachable "build" $"the executable {exeFile} has no directory") exeFile

// MPI launch support (mpiexec resolution + wrapped execution)

/// Locates mpiexec. The MS-MPI installer updates the MACHINE-scope PATH,
/// which already-running processes never see, so a bare PATH lookup is the
/// last resort. Probe order: process-env MSMPI_BIN -> machine-scope
/// MSMPI_BIN -> the well-known install path -> bare "mpiexec" (marker-
/// probed; MS-MPI's exit codes are untrustworthy). Lazy: resolved once.
let mpiexecPath : Lazy<string option> =
    lazy (
        let mpiexecName = if Platforms.os = Platforms.Windows then "mpiexec.exe" else "mpiexec"
        let fromEnv (scope: EnvironmentVariableTarget option) =
            try
                let v =
                    match scope with
                    | Some s -> Knobs.rawInScope Knobs.msmpiBin s
                    | None -> (match Toolchain.get Knobs.msmpiBin.Name with Some d -> d | None -> null)
                match v with
                | null | "" -> None
                | d -> Some (Path.Combine(d, mpiexecName))
            with _ -> None
        let onWindows = Platforms.os = Platforms.Windows
        [ fromEnv None
          (if onWindows then fromEnv (Some EnvironmentVariableTarget.Machine) else None)
          (if onWindows then Some @"C:\Program Files\Microsoft MPI\Bin\mpiexec.exe" else None)
          Some "mpiexec" ]
        |> List.choose id
        |> List.tryFind (fun exe ->
            if Path.IsPathRooted exe then File.Exists exe
            else probeToolLoose exe "-help" "mpi"))

/// Whether g++ can compile+link an MPI program (mpiBuildFlags resolvable --
/// the MSYS2 msmpi package on Windows, the OpenMPI/MPICH dev package
/// elsewhere): one real link probe in a temp dir, lazy so ordinary
/// invocations never pay for it.
let hasMpiLink : Lazy<bool> =
    lazy (
        try
            let dir = Path.Combine(Path.GetTempPath(), "blade_mpi_probe")
            Directory.CreateDirectory(dir) |> ignore
            let src = Path.Combine(dir, "mpi_probe.cpp")
            File.WriteAllText(src,
                "#include <mpi.h>\nint main(int argc, char** argv){ MPI_Init(&argc,&argv); MPI_Finalize(); return 0; }\n")
            let exe = Path.Combine(dir, "mpi_probe" + Platforms.exeExtension)
            let (compileFlags, linkFlags) = mpiBuildFlags.Value
            let psi = ProcessStartInfo("g++", $"-std=c++17{compileFlags} \"{src}\"{linkFlags} -o \"{exe}\"")
            psi.RedirectStandardOutput <- true
            psi.RedirectStandardError <- true
            psi.UseShellExecute <- false
            psi.CreateNoWindow <- true
            use proc = Blade.Nullness.startProcess psi
            proc.StandardOutput.ReadToEnd() |> ignore
            proc.StandardError.ReadToEnd() |> ignore
            proc.WaitForExit(30000) |> ignore
            proc.ExitCode = 0
        with _ -> false)

/// Run a compiled MPI executable under `mpiexec -n <ranks>`. Same
/// stream/timeout discipline as runExecutable; mpiexec propagates a failing
/// rank's exit code. 60s timeout (multi-process startup is slower than a bare exe).
let internal runExecutableMpiInWithRecord (recordPath: string option) (cwd: string) (ranks: int) (exeFile: string) : Result<int * string, BuildFailure> =
    match mpiexecPath.Value with
    | None -> Error (BuildFailure.toolMissing "mpiexec" $"mpiexec not found ({Platforms.mpiRuntimeHint})")
    | Some mpiexec ->
        try
            let exeFullPath = Path.GetFullPath(exeFile)
            let psi = ProcessStartInfo(mpiexec, $"-n {ranks} \"{exeFullPath}\"")
            psi.RedirectStandardOutput <- true
            psi.RedirectStandardError <- true
            psi.UseShellExecute <- false
            psi.CreateNoWindow <- true
            psi.WorkingDirectory <- cwd
            prependNetcdfBin psi
            recordPath |> Option.iter (fun p -> psi.Environment["BLADE_RUN_RECORD"] <- p)
            // The rank count is the user's own: Open MPI refuses more ranks than
            // cores unless told otherwise (its 4.x name, then its 5.x name), and
            // MS-MPI and MPICH do not. A value the user set stays.
            if Platforms.os <> Platforms.Windows then
                for (name, value) in [ "OMPI_MCA_rmaps_base_oversubscribe", "1"
                                       "PRTE_MCA_rmaps_default_mapping_policy", ":oversubscribe" ] do
                    if not (psi.Environment.ContainsKey name) then psi.Environment[name] <- value
            use proc = Blade.Nullness.startProcess psi
            let stdoutTask = Blade.Runtime.readToEndOffPool proc.StandardOutput
            let stderrTask = Blade.Runtime.readToEndOffPool proc.StandardError
            if proc.WaitForExit(60000) then
                let stdout = stdoutTask.Result
                let stderr = stderrTask.Result
                let output = if String.IsNullOrEmpty(stderr) then stdout else stdout + "\n[stderr]: " + stderr
                Ok (proc.ExitCode, output)
            else
                try proc.Kill true with _ -> ()
                Error (BuildFailure.mpiRunTimedOut ())
        with ex ->
            Error (BuildFailure.runException ex.Message)

let runExecutableMpiIn (cwd: string) (ranks: int) (exeFile: string) : Result<int * string, BuildFailure> =
    runExecutableMpiInWithRecord None cwd ranks exeFile

/// `runExecutableMpiIn` in the executable's own directory.
let runExecutableMpi (ranks: int) (exeFile: string) : Result<int * string, BuildFailure> =
    runExecutableMpiIn (match Blade.Nullness.directoryOf (Path.GetFullPath exeFile) with Some d -> d | None -> Blade.Failure.unreachable "build" $"the executable {exeFile} has no directory") ranks exeFile

/// Sanitize a generated artifact name (cross-platform). Existing ASCII names
/// retain their spelling. Native Windows toolchains can change Unicode argv
/// output paths, so project non-ASCII characters to '_' and disambiguate their
/// original UTF-8 spelling with a fixed-size digest (no per-character growth).
let sanitizeFileName (name: string) : string =
    let sanitized =
        name
            .Replace("&&", "_and_")
            .Replace("||", "_or_")
            .Replace(" ", "_")
            .Replace(":", "")
            .Replace("/", "_")
            .Replace("\\", "_")
            .Replace("(", "")
            .Replace(")", "")
            .Replace("|", "_")
            .Replace("&", "_")
            .Replace("+", "_")
            .Replace(",", "_")
            .Replace("<", "_")
            .Replace(">", "_")
            .Replace("\"", "")
            .Replace("*", "_")
            .Replace("?", "_")
    if sanitized |> Seq.forall (fun c -> int c <= 127) then sanitized
    else
        let ascii = String(sanitized |> Seq.map (fun c -> if int c <= 127 then c else '_') |> Seq.toArray)
        let digest = System.Security.Cryptography.SHA256.HashData(System.Text.Encoding.UTF8.GetBytes name)
        ascii + "_u" + Convert.ToHexString(digest).Substring(0, 16)
