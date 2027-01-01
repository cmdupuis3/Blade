// The `blade test` blocks that exercise the CLI surface itself (smoke, strict
// pins, surfacing, ide serve/eval/cells/references) plus the `blade test <key>`
// category dispatch. Split out of Cli.fs: compiles after CliCommands.fs (these
// blocks drive compileFile/checkFile/emitFile) and before Cli.fs (dispatchInner
// routes `test` verbs here).
module Blade.CliSelfTests

open System
open System.IO
open Blade.Build
open Blade.Tests.Runner
open Blade.Tests.RunAll
open Blade.Tests.Basic
open Blade.Tests.Loops
open Blade.Tests.Symmetry
open Blade.Tests.Reynolds
open Blade.Tests.Arity
open Blade.Tests.Functions
open Blade.Tests.Structs
open Blade.Tests.SumTypes
open Blade.Tests.Interfaces
open Blade.Tests.Modules
open Blade.Tests.Guards
open Blade.Tests.Combinators
open Blade.Tests.Tuples
open Blade.Tests.RecursiveArrays
open Blade.Tests.Segments
open Blade.Tests.StackJoin
open Blade.Tests.Bracketed
open Blade.Tests.IndexTypes
open Blade.Tests.Mutability
open Blade.Tests.Static
open Blade.Tests.Units
open Blade.Tests.Sqlish
open Blade.Tests.Normalize
open Blade.Tests.Unify
open Blade.Tests.ValidateArrow
open Blade.Tests.ExprAttrs
open Blade.Tests.CodeGenSubst
open Blade.Tests.FuncArrays
open Blade.Tests.Ppl
open Blade.Tests.Math
open Blade.Tests.Rand
open Blade.Tests.Spectra
open Blade.Tests.Fallback
open Blade.Tests.Sgs
open Blade.Lowering

module TH = Blade.Tests.TestHarness
open Blade.CliCommands

/// The environment knobs that change what the compiler EMITS, how the program
/// is BUILT, or what it PRINTS -- every one read per call from the process
/// environment, so a developer's shell reaches straight into a test run.
/// `blade test` clears them all for its duration (and restores them after).
///
/// The suites were written against the pristine default, and that is a
/// correctness matter, not a preference: corpus EXPECT pins are exact printed
/// values (BLAS routes and reassociated folds are licensed to differ in the
/// last ULP; FP contraction likewise), emission-shape tests assert the default
/// loop nests and pass set (BLADE_FUSION / BLADE_CSE / ... off changes the
/// emitted text), `interp` / `diff-oracle` must never run gate-on
/// (MathElaborate: the synthesized Jacobi is the verification truth), and
/// BLADE_PRINT would silently drop every binding a pin reads. A developer whose
/// shell carried OPENBLAS_DIR for notebook work saw ~8 reds that vanished when
/// run "clean" -- the same shape as every knob below.
///
/// The BLAS explicit tier's keys (BLADE_BLAS_LINK / _INCLUDE / _FLAVOR,
/// BLADE_LAPACK_LINK / _INCLUDE) are here too: BLADE_BLAS_LINK alone selects
/// that tier. Clearing is not enough for the BLAS gate, though: an unset
/// variable falls back to blade.toolchain.json (Toolchain.get), which
/// `blade setup` writes, so the suite would still run BLAS-on wherever setup
/// had recorded a BLAS install. `suitePinnedKnobs` therefore pins BLADE_BLAS
/// OFF for the run, which outranks every tier key from either source.
///
/// Blocks that exercise a knob set and restore it in-process, which this clear
/// does not disturb. Deliberately NOT here: BLADE_MEMCHECK (an ASan corpus
/// run is a real workflow -- it changes the build profile, not what a correct
/// program prints), BLADE_EXE_CACHE (where binaries are cached, not what they
/// are; the cache keys on the emitted text), BLADE_STDLIB, the non-BLAS
/// toolchain locators (BLADE_LLVM_CLANG, BLADE_TOOLCHAIN_FILE, NETCDF_DIR,
/// MSMPI_BIN) and BLADE_INTERP_TIMEOUT_MS (a harness diagnostic).
let internal suiteClearedKnobs =
    [ "OPENBLAS_DIR"; "BLADE_BLAS"; "BLADE_CUBLAS"
      "BLADE_BLAS_LINK"; "BLADE_BLAS_INCLUDE"; "BLADE_BLAS_FLAVOR"; "BLADE_BLAS_PREFER"
      "BLADE_LAPACK_LINK"; "BLADE_LAPACK_INCLUDE"
      "BLADE_PRINT"; "BLADE_PRINT_BITS"; "BLADE_MEMBER_VERBOSE"; "BLADE_JOIN_REPORT"
      "BLADE_FP_REASSOC"; "BLADE_FP_REPRO"; "BLADE_MATH"; "BLADE_FP_CONTRACT"; "BLADE_NAN_POISON"; "BLADE_MARCH"; "BLADE_VECTOR_WIDTH"; "BLADE_GCC_PERM_GUARD"
      "BLADE_OMP_THREADS"
      "BLADE_REC_BAND_ROWS"; "BLADE_REC_BAND_FRONTS"
      "BLADE_TILE_CACHE"; "BLADE_TILE_CACHE_VERBOSE"
      "BLADE_LLVM"; "BLADE_LLVM_BRICKS"; "BLADE_LLVM_FACTS"
      "BLADE_AD_HALO_GATHER"; "BLADE_SHAPE_SPEC_CAP"; "BLADE_RUN_RECORD"
      "BLADE_GEMM_TILE"; "BLADE_SYRK_TILE"; "BLADE_ANTISYM_TILE"; "BLADE_SIMPLEX_TILE"; "BLADE_ORBIT_FOLD"
      "BLADE_DOMAIN_DIAGONAL"; "BLADE_WALKED_READS"; "BLADE_NATIVE_BODIES"; "BLADE_TILE_TUNE"; "BLADE_FOLD_LANES"; "BLADE_SHORT_FUSE"; "BLADE_FLAT_ROWS"; "BLADE_FOLD_ROW_SLOTS"
      "BLADE_ORBIT_SCATTER"; "BLADE_ORBIT_PULL"; "BLADE_JOIN_THREADS"
      "BLADE_POOL_RETAIN"; "BLADE_POOL_HUGE"; "BLADE_POOL_ALIGN"; "BLADE_POOL_MID"; "BLADE_WORKSPACE_CENSUS"; "BLADE_PRIVATE_SPOOL"; "BLADE_INTERP_READING"
      "BLADE_SESSION_INTERP_STEPS" ]
    @ Blade.Optimize.optimizerGates

/// Knobs `blade test` SETS (after the clear above) rather than leaves unset,
/// because unset falls back to blade.toolchain.json. Blocks that test BLAS set
/// BLADE_BLAS themselves, which overrides this in their scope. The BLAS
/// preference is pinned to `native` (today's default) for the same reason: a
/// machine whose toolchain file says `library` -- or `BLADE_BLAS_FLAVOR=mkl`,
/// under which `auto` resolves to `library` -- would otherwise flip every
/// BLAS-on dispatch pin. The preference's own cases set it in their scope.
/// BLADE_POOL_RETAIN is pinned `default` (the default policy; since round 4
/// wave 6 `off` is the pre-wave-6 arm) for the same reason:
/// a toolchain file that persisted the retention arm would otherwise put its
/// defines into every program the suite emits.
/// BLADE_PRINT_FORM is pinned `test` (P3-26): every corpus pin, doc fence and
/// harness reads the test print form, and a program a block spawns through
/// `blade run` (which defaults to the DISPLAY form) inherits the pin.
let internal suitePinnedKnobs = [ "BLADE_BLAS", "off"; "BLADE_OMP_MIN_LENGTH", "0"; "BLADE_BLAS_PREFER", "native"; "BLADE_POOL_RETAIN", "default"; "BLADE_PRINT_FORM", "test" ]

/// A program the LLVM lane REFUSES (it has no complex values), so `blade plan`
/// under BLADE_LLVM=1 falls back to the C++ lane -- the cli case that pins the
/// pool-retention scope of a fallback (a Float32 program, before round 6).
let private poolFallbackSource = "let z: Complex128 = complex(1.5, 2.0)\nlet w = z * z\n"

/// Run `f` in the suite's pristine environment: every `suiteClearedKnobs`
/// variable unset, every `suitePinnedKnobs` variable pinned, the caller's
/// values restored afterwards. Says in one line which ambient values it is
/// ignoring (unless `quiet`).
let internal withSuiteEnvironment (quiet: bool) (f: unit -> 'a) : 'a =
    let keys = (suiteClearedKnobs @ List.map fst suitePinnedKnobs) |> List.distinct
    let saved = keys |> List.map (fun k -> (k, System.Environment.GetEnvironmentVariable k))
    let ambient = saved |> List.filter (fun (_, v) -> not (isNull v))
    if not quiet && not ambient.IsEmpty then
        let names = ambient |> List.map (fun (k, v) -> $"{k}={v}") |> String.concat " "
        eprintfn "test: ignoring ambient %s for this run (the suites assume the default emission; blocks that exercise a knob set it themselves)" names
    for (k, _) in ambient do System.Environment.SetEnvironmentVariable(k, null)
    for (k, v) in suitePinnedKnobs do System.Environment.SetEnvironmentVariable(k, v)
    try f ()
    finally
        for (k, v) in saved do System.Environment.SetEnvironmentVariable(k, v)

// --- `blade` CLI cases as data (K18) ---
//
// A case of the CLI smoke block that is ONE child `blade` run -- files written
// into the block's directory, one argument list, a child-only environment, and
// checks on the exit code and the output -- is a `CliCase` row, run by
// `runCliCases`. A case that compares two runs, parses its output or works in
// process stays code in `runCliSmokeTestsWith`.

/// One check on a child run. A `Line*` check reads the FIRST stdout line
/// (CRLF normalized) that starts with its prefix, `<none>` when there is none.
type internal CliExpect =
    | ExitIs of int
    | ExitIsNot of int
    | OutHas of string
    | OutLacks of string
    | ErrHas of string
    | ErrLacks of string
    /// stdout + stderr
    | AnyHas of string
    | AnyLacks of string
    | LineIs of prefix: string * exact: string
    | LineStarts of prefix: string * start: string
    | LineHas of prefix: string * part: string
    | LineLacks of prefix: string * part: string
    /// At least one stdout line, trimmed, starts with the prefix, and every
    /// such line contains every part.
    | LinesAll of prefix: string * parts: string list
    /// No directory of this name in the case's working directory after the run.
    | DirLacks of string

/// The detail text of a case's result line.
type internal CliDetail =
    | OutErr
    | ErrText
    /// The first stdout line starting with the prefix (as `Line*`), then stderr.
    | LineErr of prefix: string
    /// The first n characters of stdout.
    | OutHead of int
    /// The inner detail on a failure, nothing on a pass.
    | OnFail of CliDetail

type internal CliCase =
    { /// The result-line name.
      Name: string
      /// Relative path -> text, written into the working directory before the run.
      Files: (string * string) list
      /// The verb and its arguments.
      Args: string list
      /// The CHILD environment, in `spawnWith`'s convention: a null value unsets.
      Env: (string * (string | null)) list
      /// Every check must hold for a pass.
      Expect: CliExpect list
      Detail: CliDetail }

/// The default row: rows are written `{ cliCase with ... }` and name only what differs from it
/// (no files, no arguments, the inherited environment, out + err as the detail).
let internal cliCase = { Name = ""; Files = []; Args = []; Env = []; Expect = []; Detail = OutErr }

/// The first stdout line (CRLF normalized) that starts with `prefix`, `<none>` when there is none.
let internal cliLineStarting (prefix: string) (out: string) : string =
    out.Replace("\r\n", "\n").Split('\n') |> Array.tryFind (fun l -> l.StartsWith prefix) |> Option.defaultValue "<none>"

let private cliExpectHolds (dir: string) (code: int, out: string, err: string) (expect: CliExpect) : bool =
    match expect with
    | ExitIs n -> code = n
    | ExitIsNot n -> code <> n
    | OutHas s -> out.Contains s
    | OutLacks s -> not (out.Contains s)
    | ErrHas s -> err.Contains s
    | ErrLacks s -> not (err.Contains s)
    | AnyHas s -> (out + err).Contains s
    | AnyLacks s -> not ((out + err).Contains s)
    | LineIs (prefix, exact) -> cliLineStarting prefix out = exact
    | LineStarts (prefix, start) -> (cliLineStarting prefix out).StartsWith start
    | LineHas (prefix, part) -> (cliLineStarting prefix out).Contains part
    | LineLacks (prefix, part) -> not ((cliLineStarting prefix out).Contains part)
    | LinesAll (prefix, parts) ->
        let lines = out.Split('\n') |> Array.map (_.Trim()) |> Array.filter (fun (l: string) -> l.StartsWith prefix)
        lines.Length > 0 && lines |> Array.forall (fun l -> parts |> List.forall (fun (p: string) -> l.Contains p))
    | DirLacks name -> not (Directory.Exists(Path.Combine(dir, name)))

let rec private cliDetailText (detail: CliDetail) (passed: bool) (out: string, err: string) : string =
    match detail with
    | OutErr -> out + err
    | ErrText -> err
    | LineErr prefix -> cliLineStarting prefix out + err
    | OutHead n -> out.Substring(0, min n out.Length)
    | OnFail inner -> if passed then "" else cliDetailText inner passed (out, err)

/// Run `jobs` at once, as many as there are processors, and give their results in order.
/// For work that is child `blade` processes: each builds in a private directory of its own
/// (CliCommands.buildRoot), so two runs of one source do not meet. A job must not write a file
/// another job reads, and must not set an environment variable of THIS process: every child
/// started meanwhile would inherit it.
let private cliParallel (jobs: (unit -> 'T) list) : 'T list =
    let jobs = Array.ofList jobs
    let results : 'T option array = Array.create jobs.Length None
    let options = System.Threading.Tasks.ParallelOptions(MaxDegreeOfParallelism = max 1 Environment.ProcessorCount)
    System.Threading.Tasks.Parallel.For(0, jobs.Length, options, fun i -> results[i] <- Some (jobs[i] ())) |> ignore
    results |> Array.map Option.get |> List.ofArray

/// Run `cases` in `dir`: write each case's files, run `blade` through
/// `spawnWith` (environment, working directory, arguments), check, and record
/// one result line per case, in order, under the case's name. Cases run side by
/// side in batches; a batch ends before a case that would change a file already
/// in `dir`, which an earlier case may be reading.
let internal runCliCases
        (spawnWith: (string * (string | null)) list -> string -> string list -> int * string * string)
        (record: string -> TH.Outcome -> string -> unit)
        (dir: string) (cases: CliCase list) : unit =
    let changesFile (path: string, text: string) =
        let full = Path.Combine(dir, path)
        File.Exists full && File.ReadAllText full <> text
    let batch = ResizeArray<CliCase>()
    let runBatch () =
        let runs = batch |> Seq.map (fun c () -> spawnWith c.Env dir c.Args) |> List.ofSeq |> cliParallel
        for (cliCase, (code, out, err)) in Seq.zip batch runs do
            let passed = cliCase.Expect |> List.forall (cliExpectHolds dir (code, out, err))
            record cliCase.Name (if passed then TH.Pass else TH.Fail) (cliDetailText cliCase.Detail passed (out, err))
        batch.Clear()
    for cliCase in cases do
        if cliCase.Files |> List.exists changesFile then runBatch ()
        for (path, text) in cliCase.Files do
            if not (File.Exists (Path.Combine(dir, path))) || changesFile (path, text) then
                File.WriteAllText(Path.Combine(dir, path), text)
        batch.Add cliCase
    runBatch ()

// --- The `blade test` key map's types (K18; the table and its resolver are
// at the dispatcher, `testKeyTable` / `resolveTestInvocation`) ---

/// What a `blade test <key>` row runs.
[<NoEquality; NoComparison>]
type internal TestKeyRun =
    /// These blocks, in order; exit 0 iff none of them failed.
    | Blocks of (unit -> TH.BlockResult) list
    /// A lane that computes its own exit code.
    | Exits of (unit -> int)
    /// A run that reads the dispatcher's own resolution (the blocks that
    /// check it, and the suite that runs them), handed it when it runs.
    | WithResolver of ((string list -> TestInvocation) -> int)

and [<NoEquality; NoComparison>] internal TestKeyRow =
    { /// The spellings, the main one first.
      Keys: string list
      Run: TestKeyRun }

/// What the words after `blade test` ask for.
and [<NoEquality; NoComparison>] internal TestInvocation =
    | FullSuite of FullSuiteOptions
    | IrOnly
    | GenOnly
    /// A single-word key of `testKeyTable`.
    | Key of TestKeyRow
    | Knobs of string list
    | DocsPage of string
    /// A differential lane given a name that is no corpus directory it can run.
    | UnknownLaneCategory of lane: string * cat: string
    /// A differential lane over one corpus directory.
    | LaneCategory of lane: string * cat: string
    | LlvmBackendCategory of string
    /// Print the blocks the change since this git reference calls for.
    | Affected of string
    /// A corpus category (display name, tests).
    | Category of string * (string * string) list
    | UnknownCategory of string
    | Unrecognized

/// What every block of the CLI smoke tests shares: `runCliSmokeTestsWith`' result recorder, its
/// child-run helpers (built once, after the helpers) and the `blade test` resolver it is handed.
[<NoEquality; NoComparison>]
type internal CliSmokeContext =
    { Record: string -> TH.Outcome -> string -> unit
      RecordCase: string -> bool -> string -> unit
      Spawn: string -> string list -> int * string * string
      SpawnWith: (string * (string | null)) list -> string -> string list -> int * string * string
      Beside: string -> string list
      SelfExe: string option
      ResolveTest: string list -> TestInvocation }

/// `cliParallel` over jobs that record cases: each is handed a context that holds its records
/// back, and they go to `ctx` in the order of the list, so the block prints what a serial run
/// prints.
let private cliParallelCases (ctx: CliSmokeContext) (jobs: (CliSmokeContext -> unit) list) : unit =
    let held =
        jobs
        |> List.map (fun job () ->
            let records = ResizeArray<string * TH.Outcome * string>()
            let record name outcome detail = records.Add((name, outcome, detail))
            job { ctx with Record = record
                           RecordCase = fun name cond detail -> record name (if cond then TH.Pass else TH.Fail) detail }
            records)
        |> cliParallel
    for records in held do
        for (name, outcome, detail) in records do ctx.Record name outcome detail

let private cliSmokeCompileRun (ctx: CliSmokeContext) : unit =
    let { Record = record } = ctx
    let runTest = "compile+run one-liner from fresh temp dir"
    if not capabilities.Value.HasGpp then
        record runTest TH.Skip "requires g++, not found"
    else
        let tmpDir = Path.Combine(Path.GetTempPath(), "blade_cli_smoke_" + Guid.NewGuid().ToString("N"))
        Directory.CreateDirectory(tmpDir) |> ignore
        try
            let srcFile = Path.Combine(tmpDir, "smoke.edgi")
            File.WriteAllText(srcFile, "let x: Int64 = 1 + 2 * 3\n")
            match compileToExe srcFile None false false with
            | Error e ->
                record runTest TH.Fail (e.Replace("\n", " | "))
            | Ok exePath ->
                (match runExecutable exePath with
                 | Error e -> record runTest TH.Fail (BuildFailure.text e)
                 | Ok (0, output) when output.Contains "x = 7" ->
                     record runTest TH.Pass ""
                 | Ok (code, output) ->
                     record runTest TH.Fail $"exit {code}, output: {output.Trim()}")
                // Non-verbose compiles must clean up: only source + executable remain.
                let leftovers =
                    Directory.GetFiles(tmpDir)
                    |> Array.map Blade.Nullness.fileName
                    |> Array.filter (fun f ->
                        f.EndsWith(".cpp") || f.EndsWith(".cu") || f.EndsWith(".hpp") || f.EndsWith(".h"))
                if Array.isEmpty leftovers then
                    record "no intermediates left behind" TH.Pass ""
                else
                    record "no intermediates left behind" TH.Fail (String.concat ", " leftovers)
        finally
            try Directory.Delete(tmpDir, true) with _ -> ()

let private cliSmokeSuiteEnvironment (ctx: CliSmokeContext) : unit =
    let { Record = record } = ctx
    // --- the suite environment: BLAS stays off whatever the shell or the
    // toolchain file says. Clearing alone left two ways in: the explicit
    // tier's own keys (BLADE_BLAS_LINK selects it) and blade.toolchain.json,
    // which an UNSET variable falls back to.
    (let blasCase = "suite environment: BLAS off despite ambient tier keys and a toolchain file"
     let tcFile = Path.Combine(Path.GetTempPath(), $"blade_suite_env_{Guid.NewGuid():N}.json")
     let pinned = [ "BLADE_TOOLCHAIN_FILE", tcFile; "BLADE_BLAS_LINK", "-lmkl_rt"; "BLADE_BLAS", "1" ]
     let prior = pinned |> List.map (fun (k, _) -> (k, Environment.GetEnvironmentVariable k))
     try
        File.WriteAllText(tcFile, "{\"BLADE_BLAS\": \"1\", \"OPENBLAS_DIR\": \"C:/opt/openblas\", \"BLADE_BLAS_LINK\": \"-lopenblas\"}")
        Blade.Toolchain.refresh ()
        for (k, v) in pinned do Environment.SetEnvironmentVariable(k, v)
        let inside =
            withSuiteEnvironment true (fun () ->
                (Blade.LinAlgPatterns.resolveBlasTier (), Blade.LinAlgPatterns.blasAvailable (),
                 Environment.GetEnvironmentVariable "BLADE_BLAS_LINK"))
        let restored = Environment.GetEnvironmentVariable "BLADE_BLAS_LINK" = "-lmkl_rt"
                       && Environment.GetEnvironmentVariable "BLADE_BLAS" = "1"
        match inside with
        | (Blade.LinAlgPatterns.TierOff, false, null) when restored -> record blasCase TH.Pass ""
        | (tier, avail, link) ->
            record blasCase TH.Fail $"tier {tier}, blasAvailable {avail}, BLADE_BLAS_LINK inside = {link}, restored after = {restored}"
     finally
        for (k, v) in prior do Environment.SetEnvironmentVariable(k, v)
        (try File.Delete tcFile with _ -> ())
        Blade.Toolchain.refresh ())

let private cliSmokePrintSelection (ctx: CliSmokeContext) : unit =
    let { Record = record; RecordCase = recordCase } = ctx
    // --- `--print <names>`: which top-level bindings the program prints ---
    //
    // The CLI has always printed EVERY top-level binding, which is what makes
    // a program's own output dominate its cost on a large array (the scale run
    // of docs/plans/structural/04: 231 MB of stdout hid every saved chunk
    // read). The selection is a MODE, pinned process-wide (BLADE_PRINT), read
    // by codegen's print pass AND the interpreter's, so the two lanes print
    // one set and a differential run still compares like with like.
    //
    // Emission-only cases need no toolchain; the run cases skip without g++.
    let printSrc =
        "let x: Int64 = 1 + 2 * 3\n\
         let y = x * 2\n\
         let z = Float64([1.0, 2.0, 3.0])\n"
    let withPrint (v: string option) (f: unit -> unit) =
        let prior = System.Environment.GetEnvironmentVariable "BLADE_PRINT"
        System.Environment.SetEnvironmentVariable("BLADE_PRINT", (Option.toObj v))
        try f () finally System.Environment.SetEnvironmentVariable("BLADE_PRINT", prior)
    let cppOf (label: string) (src: string) : Result<string, string> =
        match Blade.Lowering.lower src with
        | Error e -> Error e
        | Ok ir -> Ok (fst (Blade.CodeGen.genSelfContainedProgramFromIR ir label))
    (match cppOf "print_all" printSrc with
     | Error e -> record "print: default emission" TH.Fail e
     | Ok all ->
         recordCase "print: unset prints every binding"
             (all.Contains "\"x = \"" && all.Contains "\"y = \"" && all.Contains "\"z = [\"") ""
         withPrint (Some "y") (fun () ->
             match cppOf "print_y" printSrc with
             | Error e -> record "print: --print y emission" TH.Fail e
             | Ok sel ->
                 recordCase "print: a selection emits the named binding's print and no other"
                     (sel.Contains "\"y = \"" && not (sel.Contains "\"x = \"") && not (sel.Contains "\"z = [\"")) ""
                 // Everything ELSE about the program is untouched: a selection
                 // changes what is printed, never what is computed.
                 recordCase "print: a selection changes only the print block"
                     (sel.Contains "int64_t x = " && sel.Contains "int64_t y = ") "")
         withPrint (Some "y, z") (fun () ->
             match cppOf "print_yz" printSrc with
             | Error e -> record "print: multi-name selection" TH.Fail e
             | Ok sel ->
                 recordCase "print: names separate on commas and spaces"
                     (sel.Contains "\"y = \"" && sel.Contains "\"z = [\"" && not (sel.Contains "\"x = \"")) "")
         withPrint (Some "totl") (fun () ->
             // A typo must be LOUD: a silently empty print block looks exactly
             // like a program that computed nothing.
             match cppOf "print_typo" printSrc with
             | Error e -> record "print: an unknown name refuses" TH.Fail e
             | Ok sel ->
                 recordCase "print: an unknown name splices a refusal naming it and the real bindings"
                     (sel.Contains "#error" && sel.Contains "totl" && sel.Contains "x, y, z") ""))
    // A name that IS a binding but never prints (a deferred loop value) is
    // refused the same way: asked for by name, silence is the typo's twin.
    withPrint (Some "w") (fun () ->
        match cppOf "print_deferred" (printSrc + "let w = method_for(z) <@> lambda(v) -> v * 2.0\n") with
        | Error e -> record "print: a deferred binding refuses" TH.Fail e
        | Ok sel ->
            recordCase "print: selecting a never-materialized loop value splices a refusal"
                (sel.Contains "#error" && sel.Contains "deferred loop value" && sel.Contains "|> compute") "")
    // A binding holding a FUNCTION has no printed form in either lane. A
    // non-generic alias (`g`) printed nothing and exited 0; a generic alias
    // (`h`, removed by monomorphization) was reported as "not a top-level
    // binding", which it is. Both refuse by name, as a function, in both lanes.
    let fnSrc =
        "function sq(x: Float64) -> Float64 = x * x\n\
         function total(x: T^1) -> T^0 = reduce(x, (+))\n\
         let g = sq\n\
         let h = total\n\
         let r = g(3.0) + h(Float64([1.0, 2.0]))\n"
    for (sel, what) in [ ("g", "a non-generic function alias"); ("h", "an eliminated generic function alias") ] do
        withPrint (Some sel) (fun () ->
            (match cppOf ("print_fn_" + sel) fnSrc with
             | Error e -> record $"print: selecting {what} refuses" TH.Fail e
             | Ok cpp ->
                 recordCase $"print: selecting {what} splices a function refusal"
                     (cpp.Contains "#error" && cpp.Contains $"{sel} is a function"
                      && not (cpp.Contains "not a top-level binding")) "")
            (match Blade.Lowering.lower fnSrc with
             | Error e -> record $"print: the interpreter refuses {what}" TH.Fail e
             | Ok ir ->
                 let r = Blade.Interp.Run.runProgram ir ("print_fn_interp_" + sel) Blade.Interp.Value.defaultLimits
                 recordCase $"print: the interpreter refuses {what} the same way"
                     (r.ExitCode <> 0 && r.Stderr.Contains $"{sel} is a function") r.Stderr))
    // A TUPLE and a STRUCT print now (spelled like their literals), so
    // selecting one prints it; a binding of a kind with NO printed form (a
    // sum-type value) is refused by name in both lanes -- it used to emit an
    // empty print block and exit 0.
    let aggSrc =
        "struct P {\n    a: Float64,\n    b: Float64\n}\n\
         type Direction = North | South\n\
         let t = (Int64(1), Float64(2.0))\n\
         let p = P { a = 1.0, b = 2.0 }\n\
         let d = South\n"
    for sel in [ "t"; "p" ] do
        withPrint (Some sel) (fun () ->
            match cppOf ("print_agg_" + sel) aggSrc with
            | Error e -> record $"print: selecting the aggregate {sel} prints it" TH.Fail e
            | Ok cpp ->
                recordCase $"print: selecting the aggregate {sel} prints it"
                    (cpp.Contains $"cout << \"{sel} = \";" && not (cpp.Contains "#error")) "")
    withPrint (Some "d") (fun () ->
        (match cppOf "print_agg_d" aggSrc with
         | Error e -> record "print: selecting a binding with no printed form refuses" TH.Fail e
         | Ok cpp ->
             recordCase "print: selecting a binding with no printed form splices a refusal"
                 (cpp.Contains "#error" && cpp.Contains "d : " && cpp.Contains "has no printed form") "")
        (match Blade.Lowering.lower aggSrc with
         | Error e -> record "print: the interpreter refuses a binding with no printed form" TH.Fail e
         | Ok ir ->
             let r = Blade.Interp.Run.runProgram ir "print_agg_interp" Blade.Interp.Value.defaultLimits
             recordCase "print: the interpreter refuses a binding with no printed form the same way"
                 (r.ExitCode <> 0 && r.Stderr.Contains "has no printed form") r.Stderr))
    // Elaborator-internal `__` bindings (`__ppl_cen_A`, `__dist_dx_k1`) are not
    // echoed by default -- a ppl program printed a screenful of them -- but a
    // bare expression's `__expr<n>` is the user's value and prints, and a
    // selected internal name prints.
    let internalSrc = "let __hidden = 1\nlet shown: Int64 = 2\n3 + 4\n"
    (match cppOf "internal_names" internalSrc with
     | Error e -> record "print: elaborator-internal bindings are not echoed" TH.Fail e
     | Ok cpp ->
         recordCase "print: elaborator-internal bindings are not echoed (a bare expression still is)"
             (cpp.Contains "\"shown = \"" && not (cpp.Contains "\"__hidden = \"") && cpp.Contains "\"__expr") "")
    withPrint (Some "__hidden") (fun () ->
        match cppOf "internal_names_sel" internalSrc with
        | Error e -> record "print: a selected internal binding prints" TH.Fail e
        | Ok cpp -> recordCase "print: a selected internal binding prints" (cpp.Contains "\"__hidden = \"") "")
    (match Blade.Lowering.lower internalSrc with
     | Error e -> record "print: the interpreter hides internal bindings too" TH.Fail e
     | Ok ir ->
         let r = Blade.Interp.Run.runProgram ir "internal_names_interp" Blade.Interp.Value.defaultLimits
         let out = r.Stdout.Replace("\r\n", "\n")
         recordCase "print: the interpreter hides internal bindings too"
             (out.Contains "shown = 2" && not (out.Contains "__hidden") && out.Contains "__expr") out)
    // A runtime GUARD panic (here the computed-row extent check, BL8006) is
    // located at the declaration being emitted: it used to pass `nullptr, 0`,
    // which a notebook showed at 1:1. (No file here -- the source is a string
    // -- so the location is the line alone; `blade run` adds the file.)
    (match cppOf "guard_line" "let n = reduce(Int64([1, 2]), (+))\nlet row = Float64(0..n)\nlet final: Array<Float64 like Idx<2>, Idx<4>> = [row, row]\n" with
     | Error e -> record "guards: a runtime guard panic carries its declaration's line" TH.Fail e
     | Ok cpp ->
         recordCase "guards: a runtime guard panic carries its declaration's line"
             (cpp.Contains "\"array literal extent mismatch\", nullptr, 3)" && not (cpp.Contains "\"array literal extent mismatch\", nullptr, 0)")) "")
    // The two lanes agree under one pin: the interpreter prints the same set.
    withPrint (Some "y") (fun () ->
        match Blade.Lowering.lower printSrc with
        | Error e -> record "print: interpreter honours the pin" TH.Fail e
        | Ok ir ->
            let r = Blade.Interp.Run.runProgram ir "print_interp" Blade.Interp.Value.defaultLimits
            let out = r.Stdout.Replace("\r\n", "\n")
            recordCase "print: the interpreter prints the same selection as codegen"
                (out.Contains "y = 14" && not (out.Contains "x = 7")) out)
    // End to end through the user-facing compile+run path.
    if not capabilities.Value.HasGpp then
        record "print: compiled run honours the selection" TH.Skip "requires g++, not found"
    else
        let pDir = Path.Combine(Path.GetTempPath(), "blade_print_sel_" + Guid.NewGuid().ToString("N"))
        Directory.CreateDirectory(pDir) |> ignore
        try
            let srcFile = Path.Combine(pDir, "psel.blade")
            File.WriteAllText(srcFile, printSrc)
            withPrint (Some "y") (fun () ->
                match compileToExe srcFile None false false with
                | Error e -> record "print: compiled run honours the selection" TH.Fail e
                | Ok exe ->
                    match runExecutable exe with
                    | Ok (0, out) ->
                        recordCase "print: compiled run honours the selection"
                            (out.Contains "y = 14" && not (out.Contains "x = 7") && not (out.Contains "z = ")) out
                    | Ok (code, out) -> record "print: compiled run honours the selection" TH.Fail $"exit {code}: {out}"
                    | Error e -> record "print: compiled run honours the selection" TH.Fail (BuildFailure.text e))
        finally
            try Directory.Delete(pDir, true) with _ -> ()

let private cliSmokeFlagsHelpIce (ctx: CliSmokeContext) : unit =
    let { RecordCase = recordCase } = ctx
    // --- One flag parser for every file verb ---
    //
    // Only `run` used to parse its flags; every other verb matched an exact
    // argv shape, so `check f --verbose`, `compile f --verbose`,
    // `emit f --verbose -o x` failed as "unrecognized command".
    let parses verb toks = parseVerbArgs verb toks
    recordCase "flags: check accepts --verbose after the file"
        (match parses "check" [ "f.blade"; "--verbose" ] with
         | Ok o -> o.File = Some "f.blade" && o.Verbose
         | Error _ -> false) ""
    recordCase "flags: emit takes --verbose and -o in any order"
        (match parses "emit" [ "--verbose"; "f.blade"; "-o"; "x.cpp" ], parses "emit" [ "f.blade"; "-o"; "x.cpp"; "--verbose" ] with
         | Ok a, Ok b -> a = b && a.Output = Some "x.cpp" && a.Verbose
         | _ -> false) ""
    recordCase "flags: compile takes --verbose before -o"
        (match parses "compile" [ "f.blade"; "--verbose"; "-o"; "out.exe" ] with
         | Ok o -> o.Output = Some "out.exe" && o.Verbose
         | Error _ -> false) ""
    recordCase "flags: only plan accepts mandatory transpose replay"
        (match parses "plan" [ "--verify-transposes"; "f.blade"; "--json" ], parses "run" [ "f.blade"; "--verify-transposes" ] with
         | Ok o, Error _ -> o.VerifyTransposes && o.Json && o.File = Some "f.blade"
         | _ -> false) ""
    recordCase "flags: whole-program verbs opt into Lean or explicitly turn it off"
        ([ "check"; "plan"; "emit"; "compile"; "run" ] |> List.forall (fun verb ->
            match parses verb [ "--verify-lean"; "f.blade" ], parses verb [ "f.blade"; "--no-verify-lean" ], parses verb [ "f.blade" ] with
            | Ok on, Ok off, Ok unset -> on.VerifyLean = Some true && off.VerifyLean = Some false && unset.VerifyLean = None
            | _ -> false)) ""
    recordCase "flags: conflicting Lean options and IDE verification are refused"
        ([ "plan", [ "--no-verify-lean"; "--verify-transposes" ]
           "plan", [ "--verify-transposes"; "--no-verify-lean" ]
           "compile", [ "--verify-lean"; "--no-verify-lean" ]
           "ide check", [ "--verify-lean" ] ]
         |> List.forall (fun (verb, flags) -> Result.isError (parses verb ("f.blade" :: flags)))) ""
    recordCase "flags: ide check takes --json on either side of the file"
        (match parses "ide check" [ "f.blade"; "--json" ], parses "ide check" [ "--json"; "f.blade" ] with
         | Ok a, Ok b -> a.File = Some "f.blade" && b.File = Some "f.blade"
         | _ -> false) ""
    recordCase "flags: an unknown flag is named, with what the verb accepts"
        (match parses "check" [ "f.blade"; "--bogus" ] with
         | Error msg -> msg.Contains "--bogus" && msg.Contains "check" && msg.Contains "--verbose"
         | Ok _ -> false) ""
    recordCase "flags: a flag another verb owns is refused by this one"
        (match parses "check" [ "f.blade"; "-o"; "x" ], parses "run" [ "f.blade"; "--mpi"; "0" ] with
         | Error a, Error b -> a.Contains "-o" && b.Contains "positive"
         | _ -> false) ""
    recordCase "flags: ide check explains why it takes no --strict-pins"
        (match parses "ide check" [ "f.blade"; "--strict-pins" ] with
         | Error msg -> msg.Contains "--strict-pins" && msg.Contains "BL4010"
         | Ok _ -> false) ""

    // --- The help text: current file extension, every mode flag ---
    let help =
        let sw = new StringWriter()
        let prior = Console.Out
        Console.SetOut sw
        try printUsage () finally Console.SetOut prior
        sw.ToString()
    recordCase "help: speaks .blade, not the pre-rename .edgi" (not (help.Contains ".edgi") && help.Contains ".blade") ""
    recordCase "help: documents --print, --run-record and test <key>"
        (help.Contains "--print" && help.Contains "--run-record" && help.Contains "test <key>"
         && help.Contains "multifile" && help.Contains "opt-diff" && help.Contains "Unavailable on `blade test`") ""

    // --- BL9002: generated code the C++ back end rejects is a Blade bug ---
    let cppPath = Path.Combine(Path.GetTempPath(), "blade-build", "prog-1-2-3", "prog.cpp")
    // Failures built through the same named functions Build uses (K17: a BuildFailure is constructed only there).
    let gxxFailure = BuildFailure.gppFailed 1 $"{cppPath}: In function 'int main()':\n{cppPath}:12:8: error: redeclaration of 'double scale'\n{cppPath}:10:8: note: 'double scale' previously declared here" "-O3"
    let gxx = BuildFailure.text gxxFailure
    recordCase "ICE: a g++ error in the generated file is a back-end rejection"
        (backendRejection gxxFailure cppPath = Some "error: redeclaration of 'double scale'") ""
    recordCase "ICE: an #error refusal keeps its own text (BL7004 channel / header gate)"
        ((backendRejection (BuildFailure.gppFailed 1 $"{cppPath}:3:2: error: #error BLAS gate off" "-O3") cppPath).IsNone) ""
    recordCase "ICE: a link failure is a toolchain problem, not generated code"
        ((backendRejection (BuildFailure.gppFailed 1 "C:/msys64/ucrt64/bin/ld.exe: cannot find -lnetcdf\ncollect2.exe: error: ld returned 1 exit status" "-O3") cppPath).IsNone) ""
    (let dir = Path.Combine(Path.GetTempPath(), "blade_ice_" + Guid.NewGuid().ToString("N"))
     Directory.CreateDirectory dir |> ignore
     try
         let r = reportBackendRejection "error: redeclaration of 'double scale'" gxx cppPath dir false |> _.Text
         recordCase "ICE: rendered as BL9002, naming the first error, the source and the kept log"
             (r.Contains "BL9002" && r.Contains "redeclaration of 'double scale'" && r.Contains cppPath
              && r.Contains "not in your program" && File.Exists(Path.Combine(dir, "backend-errors.log"))) (if r.Contains "BL9002" then "" else r)
     finally
         try Directory.Delete(dir, true) with _ -> ())

let private cliVerbsUsageCases : CliCase list =
    // A bare `blade` STARTED THE FULL SUITE in the current directory.
    [ { cliCase with
          Name = "cli: bare `blade` prints usage (and does not start the suite)"
          Expect = [ ExitIs 0; OutHas "Usage:"; DirLacks "generated_cpp_tests" ]
          Detail = OnFail (OutHead 200) }
      { cliCase with
          Name = "cli: `check f --verbose` is a check, not an unrecognized command"
          Files = [ ("v.blade", "let x: Int64 = 1 + 2 * 3\n") ]
          Args = [ "check"; "v.blade"; "--verbose" ]
          Expect = [ ExitIs 0; OutHas "OK" ] }
      { cliCase with
          Name = "cli: a missing timing path is refused before the suite starts"
          Args = [ "test"; "corpus-wiring"; "--timings" ]
          Expect = [ ExitIs 2; ErrHas "--timings requires"; OutLacks "TOTAL" ] }
      { cliCase with
          Name = "cli: a flag is not a timing path"
          Args = [ "test"; "corpus-wiring"; "--timings"; "--verbose" ]
          Expect = [ ExitIs 2; ErrHas "--timings requires"; OutLacks "TOTAL" ] }
      { cliCase with
          Name = "cli: a C++ test block cannot be reported as an LLVM corpus category"
          Args = [ "test"; "--llvm-backend"; "multifile" ]
          Expect = [ ExitIs 1; ErrHas "single-file corpus category"; OutLacks "Corpus back end: LLVM" ] }
      { cliCase with
          Name = "cli: test refuses --print"
          Args = [ "test"; "corpus-wiring"; "--print"; "x" ]
          Expect = [ ExitIs 2; ErrHas "--print is not valid"; OutLacks "TOTAL" ] }
      { cliCase with
          Name = "cli: emit rejects an unknown print binding"
          Args = [ "emit"; "v.blade"; "--print"; "nonexistent" ]
          Expect = [ ExitIs 1; ErrHas "BL7004" ] }
      { cliCase with
          Name = "cli: a refused plan returns the emission diagnostic in JSON without decisions"
          Args = [ "plan"; "v.blade"; "--json"; "--print"; "nonexistent" ]
          Expect = [ ExitIs 1; ErrHas "BL7004"; OutHas "\"ok\":false"; OutHas "\"code\":\"BL7004\""; OutLacks "\"decisions\"" ] }
      { cliCase with
          Name = "cli: plan accepts a known print binding"
          Args = [ "plan"; "v.blade"; "--json"; "--print"; "x" ]
          Expect = [ ExitIs 0; OutHas "\"decisions\":"; ErrLacks "BL7004" ] }
      { cliCase with
          Name = "cli: LLVM refuses a run record before building"
          Env = [ ("BLADE_LLVM", "1") ]
          Args = [ "run"; "v.blade"; "--run-record"; "unsupported.json" ]
          Expect = [ ExitIs 1; ErrHas "LLVM does not support --run-record"; OutLacks "x = " ] }
      { cliCase with
          Name = "cli: LLVM refuses a memcheck run before building"
          Env = [ ("BLADE_LLVM", "1") ]
          Args = [ "run"; "v.blade"; "--memcheck" ]
          Expect = [ ExitIs 1; ErrHas "LLVM does not support --memcheck"; OutLacks "x = " ] }
      { cliCase with
          Name = "cli: LLVM refuses a memcheck build under the equivalent environment pin"
          Env = [ "BLADE_LLVM", "1"; "BLADE_MEMCHECK", "1" ]
          Args = [ "compile"; "v.blade" ]
          Expect = [ ExitIs 1; ErrHas "LLVM does not support --memcheck" ] }
      { cliCase with
          Name = "cli: split CUDA cannot silently lose a translation unit on stdout"
          Files = [ ("cuda.blade", "let A = Float64([1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0])\nlet R = method_for(A) <@> lambda(x) where cuda(block: 64) -> x * 2.0 + 1.0 |> compute\n") ]
          Args = [ "emit"; "cuda.blade"; "--cuda" ]
          Expect = [ ExitIs 1; ErrHas "Split CUDA emission requires -o"; OutLacks "__launch_" ] }
      { cliCase with
          Name = "cli: `test interp <typo>` is a clean usage error, not BL9001"
          Args = [ "test"; "interp"; "no-such-category" ]
          Expect = [ ExitIs 1; ErrHas "unknown corpus category 'no-such-category'"; ErrLacks "BL9001" ]
          Detail = OnFail ErrText } ]

/// The usage cases after `test llvm goldens` (which `cliSmokeVerbs` checks in process).
let private cliVerbsUsageLaterCases : CliCase list =
    [ // `check` LOWERS: a construct that typechecks but has no lowering
      // rule where it sits is refused by check itself -- coded BL6002 and
      // spanned at the expression -- not first by `emit`, spanless.
      // The subject is diagnostics/091's: a sequenced rand draw is a top-level
      // `let` value by definition (a function uses the addressed family).
      { cliCase with
          Name = "cli: `check` reports a lowering refusal as spanned BL6002"
          Files =
            [ ("cf.blade",
              "import rand as r\n"
              + "function f(k: Int64) -> Float64 = {\n"
              + "    let u = r.uniform(k, 5)\n"
              + "    reduce(u, (+))\n"
              + "}\n"
              + "let s = f(3)\n") ]
          Args = [ "check"; "cf.blade" ]
          Expect = [ ExitIsNot 0; ErrHas "BL6002"; ErrHas "cf.blade:3:13"; OutLacks "OK" ] }
      // `plan` records the decisions only code generation makes (here the
      // packed storage and triangular nest `comm` buys for one array),
      // in the text form and in the JSON, whose field set is unchanged.
      { cliCase with
          Name = "cli: `plan` lists the storage and iteration decisions codegen makes"
          Files =
            [ ("cov.blade",
              "type TimeIdx = Idx<2>\n"
              + "let A: Array<Float64 like Idx<2>, TimeIdx> = [[1.0, 2.0], [3.0, 4.0]]\n"
              + "let k = lambda(a: Array<Float64 like TimeIdx>, b: Array<Float64 like TimeIdx>) where comm(a, b) -> prodsum(a, b)\n"
              + "let r = method_for(A, A) <@> k |> compute\n") ]
          Args = [ "plan"; "cov.blade" ]
          Expect =
            [ ExitIs 0; OutHas "[symmetric-storage v1] r"; OutHas "[triangular-iteration v1] r"
              OutLacks "-- 0 optimization decision(s)" ] }
      { cliCase with
          Name = "cli: `plan --json` carries them in the unchanged decision schema"
          Args = [ "plan"; "cov.blade"; "--json" ]
          Expect =
            [ ExitIs 0; OutHas "\"rule\":\"symmetric-storage\""; OutHas "\"outcome\":\"applied\""
              OutHas "\"version\":1"; OutHas "\"evidence\":["; OutHas "\"inputs\":" ] }
      // Every declared symmetry claim gets ONE verdict, printed by `plan`
      // (deep review 2 row L13; TypeCheckIde.ClaimVerdicts): PROVED by
      // deduction (here the ring normal form, which the parity tables miss),
      // CONSISTENT (evaluated at every sample, not proved), LICENCE (under
      // reynolds); UNEVALUATED (the evaluator stops at a named construct) is
      // accepted with the warning BL4023 (the case after the next two).
      // Corpus witnesses: symmetry/179 to 182, 058 and 240 to 259.
      { cliCase with
          Name = "cli: `plan` prints one verdict line per declared symmetry claim"
          Files =
            [ ("claims.blade",
              "let A: Array<Float64 like Idx<4>> = [1.0, -2.0, 3.5, 0.25]\n"
              + "let W: Array<Float64 like Idx<3>, Idx<2>> = [[1.0, 2.0], [0.5, -1.0], [3.0, 0.25]]\n"
              + "let p = method_for(W, W) <@> lambda(a: T^1, b: T^1) where comm(a, b) -> reduce(a * b + a + b, (+)) |> compute\n"
              + "let c = method_for(A, A) <@> lambda(a, b) where comm(a, b) -> if a > b then 1.0 / a else 1.0 / b |> compute\n"
              + "let mut G: Float64 = 0.0\n"
              + "let u = method_for(A, A) <@> lambda(a, b) where comm(a, b) -> { G = 0.0; G = G + a; G + b } |> compute\n"
              + "let d = method_for(A, A) <@> lambda(a, b) where comm(a, b) -> if a < b then b - a else a - b |> compute\n"
              + "let r = method_for(A, A) <@> reynolds(lambda(x, y) where comm(x, y) -> x / y) |> compute\n"
              + "let mut N: Float64 = 0.0\n"
              + "let w = method_for(A, A) <@> lambda(a, b) where comm(a, b) -> { N = N + 1.0; a + b } |> compute\n") ]
          Args = [ "plan"; "claims.blade" ]
          Expect =
            [ ExitIs 0
              OutHas "claims: 6 declared symmetry claim(s)"
              OutHas "comm(a, b) on <kernel> @ 3:30: PROVED -- equal as polynomials"
              // 1 / max(a, b): at +0 and -0 the two orders are two infinities,
              // so no prover claims it.
              OutHas "comm(a, b) on <kernel> @ 4:30: CONSISTENT -- no counterexample at 14 evaluated sample(s)"
              // A kernel whose value reads what it writes is judged with the
              // writes followed (decision 2); one that only counts its calls is
              // judged on its value.
              OutHas "comm(a, b) on <kernel> @ 6:30: PROVED -- equal as polynomials (the ring normal form: exact for integers; floats up to rounding); the body's writes (`G`) are followed in order, both orders starting from one state, and the state they leave is not judged"
              OutHas "comm(a, b) on <kernel> @ 7:30: PROVED -- equal by cases on the order of the parameters"
              OutHas "comm(x, y) on <kernel> @ 8:30: LICENCE"
              OutHas "comm(a, b) on <kernel> @ 10:30: PROVED -- mirror-exact (the parity tables: both orders are the same floating-point computation); judged on the value, which does not read what the body writes (`N`)"
              OutLacks "[symmetry-claim" ]
          Detail = OnFail (OutHead 2000) }
      { cliCase with
          Name = "cli: `plan --json` carries the claim verdicts in `claims`, beside the decisions"
          Args = [ "plan"; "claims.blade"; "--json" ]
          Expect =
            [ ExitIs 0; OutHas "\"claims\":[{\"rule\":\"symmetry-claim\""
              OutHas "\"subject\":\"comm(a, b) on <kernel>\""; OutHas "\"verdict: CONSISTENT\"" ] }
      { cliCase with
          Name = "cli: `ide check --json` carries the claim verdicts in `claims`"
          Args = [ "ide"; "check"; "--json"; "claims.blade" ]
          Expect =
            [ ExitIs 0; OutHas "\"claims\":[{\"line\":3,\"col\":30"
              OutHas "\"owner\":\"<kernel>\",\"claim\":\"comm(a, b)\",\"verdict\":\"PROVED\""
              OutHas "\"owner\":\"<kernel>\",\"claim\":\"comm(a, b)\",\"verdict\":\"CONSISTENT\"" ] }
      // An UNEVALUATED claim warns, BL4023 (the owner's ruling of 2026-12-16 on
      // deep review 2), in `plan` as in `check`, and the editor check still
      // carries its verdict beside the warning.
      { cliCase with
          Name = "cli: a claim outside what the checker reads is accepted with a warning (BL4023), naming the construct"
          Files =
            [ ("unevaluated.blade",
              "let A: Array<Float64 like Idx<4>> = [1.0, -2.0, 3.5, 0.25]\n"
              + "let mut B: Array<Float64 like Idx<4>> = [0.0, 0.0, 0.0, 0.0]\n"
              + "let u = method_for(A, A) <@> lambda(a, b) where comm(a, b) -> { B(0) = a; B(0) + b } |> compute\n") ]
          Args = [ "check"; "unevaluated.blade" ]
          Expect = [ ExitIs 0; ErrHas "warning[BL4023]"; ErrHas "taken on trust"; ErrHas "it reads `B` before the body has written the whole of it" ]
          Detail = OnFail ErrText }
      { cliCase with
          Name = "cli: `ide check --json` carries an unread claim's UNEVALUATED verdict beside its BL4023 warning"
          Args = [ "ide"; "check"; "--json"; "unevaluated.blade" ]
          Expect =
            [ ExitIs 0; OutHas "BL4023"; OutHas "\"severity\":\"warning\""
              OutHas "\"verdict\":\"UNEVALUATED\",\"reason\":\"the value may depend on earlier calls: it reads `B` before the body has written the whole of it" ] }
      // What the provers read since 2026-12-16 (ledger G496 to G499): one claim
      // per shape, each PROVED, none warned about.
      { cliCase with
          Name = "cli: claims over ranges, generic rows, values compared, quotients, sorts and passed-in functions are PROVED (G496-G499)"
          Files =
            [ ("shapes.blade",
              "from stats import mean\ntype C = Idx<4>\n"
              + "let A: Array<Float64 like Idx<3>> = [1.0, 2.5, -3.0]\n"
              + "let Y: Array<Float64 like Idx<2>, C> = [[2.0, -1.0, 3.0, 5.0], [1.0, 4.0, -2.0, 3.0]]\n"
              + "function both(g: Float64 -> Float64, x: Float64, y: Float64) -> Float64 = g(x) + g(y)\n"
              + "function form(a: Array<Float64 like C>, b: Array<Float64 like C>) where comm(a, b) -> Float64 = reduce(method_for(range<C>, range<C>) <@> lambda(i, j) -> a(i) * b(j) * Float64(i * j), (+), axes = 2)\n"
              + "let k7 = method_for(Y, Y) <@> lambda(a, b) where comm(a, b) -> mean((a - mean(a)) * (b - mean(b))) |> compute\n"
              + "let k8 = method_for(Y, Y) <@> lambda(a, b) where comm(a, b) -> reduce(a * b, (+)) / (sqrt(reduce(a * a, (+))) * sqrt(reduce(b * b, (+)))) |> compute\n"
              + "let k9 = method_for(A, A) <@> lambda(a, b) where comm(a, b) -> if abs(a) > abs(b) then a * a else b * b |> compute\n"
              + "let k10 = method_for(A, A) <@> lambda(a, b) where anticomm(a, b) -> a / (a + b) - 0.5 |> compute\n"
              + "let k11 = method_for(Y, Y) <@> lambda(a, b) where comm(a, b) -> prodsum(sort(a, lambda(v) -> v), sort(b, lambda(v) -> v)) |> compute\n"
              + "let k12 = method_for(A, A) <@> lambda(a, b) where comm(a, b) -> both(lambda(t) -> t * t, a, b) |> compute\n") ]
          Args = [ "plan"; "shapes.blade" ]
          Expect =
            [ ExitIs 0
              OutHas "comm(a, b) on form @ 6:10: PROVED"; OutHas "@ 7:31: PROVED"; OutHas "@ 8:31: PROVED"; OutHas "@ 9:31: PROVED -- equal by cases"
              OutHas "@ 10:32: PROVED -- equal as rational functions"; OutHas "@ 11:32: PROVED"; OutHas "@ 12:32: PROVED" ]
          Detail = OnFail (OutHead 4000) }
      // A fold's reorder licence needs associativity besides the `comm`
      // claim (ledger G444): a commutative, non-associative kernel keeps the
      // serial chain and `plan` says why; an associative user kernel keeps
      // its lanes. Corpus witnesses: symmetry/260 to 263.
      { cliCase with
          Name = "cli: `plan` declines the reassociated fold of a commutative kernel not proved associative, keeps it for one proved (G444)"
          Files =
            [ ("assoc.blade",
              "let A = Float64(0..20) * 0.5 + 1.0\n"
              + "let t = reduce(A, lambda(a, b) where comm(a, b) -> (a + b) / 2.0)\n"
              + "let s = reduce(A, lambda(a, b) where comm(a, b) -> a + b + 0.0)\n"
              + "let m = reduce(A, lambda(a, b) where comm(a, b) -> if a > b then a else b)\n") ]
          Args = [ "plan"; "assoc.blade" ]
          Expect =
            [ ExitIs 0
              OutHas "[fold-form v1] t @ 2:1: declined -- serial (associativity not proved: f(f(a, b), c) and f(a, f(b, c)) are not equal as polynomials or by cases"
              OutHas "[fold-form v1] s @ 3:1: applied [fold form: K-lanes(8)"
              OutHas "[fold-form v1] m @ 4:1: applied [fold form: K-lanes(8)"
              OutHas "comm(a, b) on <fold kernel> @ 2:19: PROVED" ]
          Detail = OnFail (OutHead 3000) }
      { cliCase with
          Name = "cli: a row claim that compact storage would serve wrongly is refused with the two rows (L12)"
          Files =
            [ ("l12.blade",
              "type R = Idx<3>\n"
              + "let Y: Array<Float64 like R, Idx<4>> = [[0.5, -1.0, 2.0, 0.25], [1.5, 0.75, -0.5, 1.0], [-2.0, 0.5, 1.25, -0.75]]\n"
              + "let k = method_for(Y, Y) <@> lambda(a, b) where comm(a, b) -> reduce(a * a * b, (+)) |> compute\n") ]
          Args = [ "check"; "l12.blade" ]
          Expect = [ ExitIsNot 0; ErrHas "BL4013"; ErrHas "at a = [2], b = [1] the body is 4" ]
          Detail = OnFail ErrText } ]

let private cliVerbsPoolCases (poolEnv: string -> (string | null) -> (string * (string | null)) list) (emptyToolchain: string) (armToolchain: string) (defaultLine: string) : CliCase list =
    // round 4 wave 6 (G185 (a)): `off` / `0` is the PRE-WAVE-6 limits,
    // a non-default arm restated as defines
    [ { cliCase with
          Name = "cli: `plan` build line names `off` as the pre-wave-6 4 MB / 8 MB limits"
          Args = [ "plan"; "cov.blade" ]
          Env = poolEnv emptyToolchain "off"
          Expect =
            [ ExitIs 0
              LineIs ("build: ", "build: pool retention: BLADE_POOL_RETAIN=0 (env BLADE_POOL_RETAIN) -> 4 MB / 8 MB per thread (the pre-wave-6 limits, C++ lane blade_pool, restated as defines; the default since round 4 wave 6 is 32 MB / 64 MB per thread; the run record's policy.pool says which arm ran)") ]
          Detail = LineErr "build: " }
      { cliCase with
          Name = "cli: `plan` build line names the BLADE_POOL_RETAIN=1 arm in the C++ lane, per thread"
          Args = [ "plan"; "cov.blade" ]
          Env = poolEnv emptyToolchain "1"
          Expect =
            [ ExitIs 0
              LineIs ("build: ", "build: pool retention: BLADE_POOL_RETAIN=1 (env BLADE_POOL_RETAIN) -> 64 MB / 96 MB per thread (opt-in arm, C++ lane blade_pool; a released pool of 16 KB .. 64 MB stays committed until reuse, eviction, flush or thread exit, so T threads may retain T x 96 MB and the peak working set can rise without any reuse; it moves the release out of the timed region, it is not less work; the run record's policy.pool says which arm ran)") ]
          Detail = LineErr "build: " }
      { cliCase with
          Name = "cli: `plan` reads the arm from the toolchain file when the variable is unset"
          Args = [ "plan"; "cov.blade" ]
          Env = poolEnv armToolchain null
          Expect =
            [ ExitIs 0
              LineStarts ("build: ", "build: pool retention: BLADE_POOL_RETAIN=1 (blade.toolchain.json) -> 64 MB / 96 MB per thread") ]
          Detail = LineErr "build: " }
      { cliCase with
          Name = "cli: `plan` lets env `default` override a toolchain file's arm"
          Args = [ "plan"; "cov.blade" ]
          Env = poolEnv armToolchain "default"
          Expect = [ ExitIs 0; LineIs ("build: ", defaultLine) ]
          Detail = LineErr "build: " }
      { cliCase with
          Name = "cli: `plan --json` carries an explicit retention pair, per-thread in the C++ lane"
          Args = [ "plan"; "cov.blade"; "--json" ]
          Env = poolEnv emptyToolchain "16:48"
          Expect =
            [ ExitIs 0
              OutHas "\"build\":{\"pool_retain\":{\"arm\":\"pair\",\"setting\":\"16:48\""
              OutHas "\"max_block\":16777216,\"budget\":50331648,\"budget_scope\":\"per-thread\",\"runtime\":\"cpp-blade_pool\"" ] }
      { cliCase with
          Name = "cli: `plan` build line names the small-block cache of BLADE_POOL_RETAIN=small (gap G677)"
          Args = [ "plan"; "cov.blade" ]
          Env = poolEnv emptyToolchain "small"
          Expect =
            [ ExitIs 0
              LineStarts ("build: ", "build: pool retention: BLADE_POOL_RETAIN=small (env BLADE_POOL_RETAIN) -> 32 MB / 64 MB per thread (the default limits); small-block cache on (opt-in): ") ]
          Detail = LineErr "build: " }
      { cliCase with
          Name = "cli: `plan --json` carries small_block beside the limits of 1+small"
          Args = [ "plan"; "cov.blade"; "--json" ]
          Env = poolEnv emptyToolchain "1+small"
          Expect =
            [ ExitIs 0
              OutHas "\"arm\":\"retain\",\"setting\":\"1+small\""
              OutHas "\"small_block\":512," ] }
      { cliCase with
          Name = "cli: `plan` reads a malformed retention pair (max > budget) as the default, with a warning"
          Args = [ "plan"; "cov.blade" ]
          Env = poolEnv emptyToolchain "96:64"
          Expect =
            [ ExitIs 0
              LineStarts ("build: ", "build: pool retention: default (32 MB / 64 MB per thread) -- BLADE_POOL_RETAIN='96:64'")
              ErrHas "warning: BLADE_POOL_RETAIN='96:64'" ] } ]

let private cliVerbsLlvmPoolCases (llvmEnv: string -> (string * string) list) : CliCase list =
    [ { cliCase with
          Name = "cli: `plan` under BLADE_LLVM=1 scopes the arm to the shim's ONE process budget, no run record"
          Args = [ "plan"; "cov.blade" ]
          Env = llvmEnv "1"
          Expect =
            [ ExitIs 0; OutHas "lane: LLVM"
              LineStarts ("build: ", "build: pool retention: BLADE_POOL_RETAIN=1 (env BLADE_POOL_RETAIN) -> 64 MB / 96 MB per process (opt-in arm, LLVM lane shim allocator: ONE 96 MB budget for the process")
              LineHas ("build: ", "atexit flush"); LineHas ("build: ", "writes NO run record")
              LineLacks ("build: ", "per thread"); LineLacks ("build: ", "T threads") ] }
      { cliCase with
          Name = "cli: `plan` under BLADE_LLVM=1 names the default as the shim's process budget"
          Args = [ "plan"; "cov.blade" ]
          Env = llvmEnv "default"
          Expect =
            [ ExitIs 0; OutHas "lane: LLVM"
              LineIs ("build: ", "build: pool retention: default (32 MB / 64 MB per process, the LLVM lane's shim allocator)") ]
          Detail = LineErr "build: " }
      { cliCase with
          Name = "cli: `plan --json` under BLADE_LLVM=1 says budget_scope process"
          Args = [ "plan"; "cov.blade"; "--json" ]
          Env = llvmEnv "16:48"
          Expect =
            [ ExitIs 0; OutHas "\"lane\":\"llvm\""
              OutHas "\"budget_scope\":\"process\",\"runtime\":\"llvm-shim\""; OutLacks "per-thread" ] } ]

let private cliVerbsLaneCppCases (laneEnv: (string | null) -> (string * (string | null)) list) : CliCase list =
    [ { cliCase with
          Name = "cli: `plan` (C++ lane) reports the BLAS route and the thread pragma applied"
          Files =
            [ ("lane.blade",
              "type V = Idx<7>\ntype S = Idx<11>\n"
              + "let x = method_for(range<V>, range<S>) <@> lambda(i, s) where omp(i: 1) -> Float64(i * 11 + s) * 0.25 |> compute\n"
              + "let g = method_for(x, x) <@> lambda(a: Array<Float64 like S>, b: Array<Float64 like S>) where comm(a, b) -> prodsum(a, b) |> compute\n") ]
          Args = [ "plan"; "lane.blade" ]
          Env = laneEnv null
          Expect =
            [ ExitIs 0; OutHas "[blas-routing v1] g"; OutHas ": applied [Syrk"; OutLacks "lane: "
              OutHas "[omp v1] x"; OutLacks "the LLVM lane" ] } ]

let private cliVerbsLaneLlvmCases (laneEnv: (string | null) -> (string * (string | null)) list) : CliCase list =
    [ { cliCase with
          Name = "cli: `plan` under BLADE_LLVM=1 reports the LLVM lane's decisions"
          Args = [ "plan"; "lane.blade" ]
          Env = laneEnv "1"
          Expect =
            [ ExitIs 0; OutHas "lane: LLVM (BLADE_LLVM=1)"
              LinesAll ("[blas-routing v1]", [ "declined -- the LLVM lane has no BLAS/LAPACK route" ])
              LinesAll ("[omp v1]", [ "declined -- the LLVM lane has no thread-level form"; "[omp] requested but emitted serial" ]) ] }
      { cliCase with
          Name = "cli: `plan --json` under BLADE_LLVM=1 names the lane"
          Args = [ "plan"; "lane.blade"; "--json" ]
          Env = laneEnv "1"
          Expect = [ ExitIs 0; OutHas "\"lane\":\"llvm\"" ] } ]

let private cliVerbsFoldFormCases (rowslotsSrc: string) (slotEnvKnob: (string | null) -> (string | null) -> (string * (string | null)) list) (slotEnv: (string | null) -> (string * (string | null)) list) (pullEnv: (string | null) -> (string | null) -> (string * (string | null)) list) (tileEnv: (string | null) -> (string * (string | null)) list) : CliCase list =
    // THE PRECEDENCE (round 3, W2-0a): this walk is one BOTH the row
    // slots and the ordered orbit scatter admit; by default the
    // scatter is taken and the row-slot record says it yielded.
    [ { cliCase with
          Name = "cli: `plan` (C++ lane, BLADE_FP_REPRO=1) reports the ordered orbit scatter taken over the admitted row-slot form"
          Files = [ ("rowslots.blade", rowslotsSrc) ]
          Args = [ "plan"; "rowslots.blade" ]
          Env = slotEnv null
          Expect =
            [ ExitIs 0
              OutHas "applied [fold form: ordered orbit scatter (rank 2, extent 521, row groups of 4)"
              OutHas ("declined -- row-slot form: " + Blade.OrbitFold.rowSlotsYieldedToScatter + " [" + Blade.OrbitFold.rowSlotsYieldedForm)
              OutHas "the ordered orbit scatter runs serially (its chains thread only as a wavefront; the threaded complete-row form admitted but yielded"
              OutLacks "fold form: threaded complete rows (repro): 521" ] }
      // BLADE_FOLD_ROW_SLOTS=prefer: the round-2 order and its records.
      { cliCase with
          Name = "cli: `plan` (C++ lane, BLADE_FP_REPRO=1, BLADE_FOLD_ROW_SLOTS=prefer) reports the threaded complete-row form applied"
          Args = [ "plan"; "rowslots.blade" ]
          Env = slotEnvKnob null "prefer"
          Expect =
            [ ExitIs 0
              OutHas ": applied [fold form: threaded complete rows (repro): 521 row folds"
              // G35 PRECEDENCE under prefer: the scatter the same walk admits is recorded as yielded
              OutHas "declined -- ordered orbit scatter not taken: the threaded complete-row form (G35) is taken under the omp request (BLADE_FOLD_ROW_SLOTS=prefer" ] }
      // The LLVM lane (no threads, no row slots) is unchanged: its
      // emitter's own record says it scatters, and the C++ lane's
      // yielded row-slot record is restated in this lane's words.
      { cliCase with
          Name = "cli: `plan` under BLADE_LLVM=1 restates the yielded row-slot form, and the LLVM emitter's own record says it scatters"
          Args = [ "plan"; "rowslots.blade" ]
          Env = slotEnv "1"
          Expect =
            [ ExitIs 0
              OutHas "declined -- the LLVM lane has no thread runtime (no threaded complete-row form); this lane's scatter record for the walk says which form it runs"
              OutHas "applied [fold form: ordered orbit scatter (rank 2, extent 521, row groups of 4)"
              OutHas "(recorded by the LLVM lane's emitter); C++ lane: applied"
              OutLacks "fold form: one accumulator chain with `reassoc nsz` (LLVM lane; the vectorizer picks the lanes); C++ lane fold form: ordered orbit scatter (repro" ] }
      // ...and under prefer the C++ lane's row slots are restated as
      // the serial walk the LLVM lane scatters (both records say so).
      { cliCase with
          Name = "cli: `plan` under BLADE_LLVM=1, BLADE_FOLD_ROW_SLOTS=prefer restates the row-slot form, and the LLVM emitter's own record says it scatters"
          Args = [ "plan"; "rowslots.blade" ]
          Env = slotEnvKnob "1" "prefer"
          Expect =
            [ ExitIs 0
              OutHas "declined -- the LLVM lane has no thread runtime: it runs this walk serially in the same association"
              OutHas "applied [fold form: ordered orbit scatter (rank 2, extent 521, row groups of 4)"
              OutHas "(recorded by the LLVM lane's emitter); C++ lane: declined -- ordered orbit scatter not taken: the threaded complete-row form (G35)"
              OutHas "C++ lane: applied"
              OutLacks "fold form: one accumulator chain with `reassoc nsz` (LLVM lane; the vectorizer picks the lanes); C++ lane fold form: threaded complete rows" ] }
      // A walk the scatter declines (the body reads the mirror cell
      // too): the row slots are the C++ form by default, and the LLVM
      // lane's form is the serial walk.
      { cliCase with
          Name = "cli: `plan` (C++ lane, BLADE_FP_REPRO=1) keeps the threaded complete-row form where the scatter declines"
          Files = [ ("rowslots_walk.blade", rowslotsSrc.Replace("g(i, j) * g(i, j)", "g(i, j) * g(j, i)")) ]
          Args = [ "plan"; "rowslots_walk.blade" ]
          Env = slotEnv null
          Expect =
            [ ExitIs 0
              OutHas ": applied [fold form: threaded complete rows (repro): 521 row folds"
              OutLacks "admitted but yielded" ] }
      { cliCase with
          Name = "cli: `plan` under BLADE_LLVM=1 restates the row-slot form as the LLVM lane's serial walk (scatter declined)"
          Args = [ "plan"; "rowslots_walk.blade" ]
          Env = slotEnv "1"
          Expect =
            [ ExitIs 0
              OutHas "declined -- the LLVM lane has no thread runtime: it runs the serial walk"
              OutHas "C++ lane: applied"
              OutLacks "fold form: one accumulator chain with `reassoc nsz` (LLVM lane; the vectorizer picks the lanes); C++ lane fold form: threaded complete rows" ] }
      // THE ROW-OWNED PULL (round 3, D-P3) is the C++ lane's thread
      // team over the rank-3 scatter's leaf chains: the C++ plan
      // says applied (form + omp record); under BLADE_LLVM=1 the
      // record is the LLVM emitter's own serial scatter (the C++
      // verdict trailing) and the team's omp record is declined;
      // the pull's decline (knob off) is restated as this lane's.
      { cliCase with
          Name = "cli: `plan` (C++ lane, BLADE_FP_REPRO=1) reports the row-owned pull applied with its team"
          Files =
            [ ("pull3.blade",
              "type Var = Idx<13>\ntype Obs = Idx<2>\n"
              + "let x = method_for(range<Var>, range<Obs>) <@> lambda(i, s) -> Float64((i * 3 + s * 5) % 7) - 2.0 |> compute\n"
              + "let t = method_for(x, x, x) <@> lambda(a: Array<Float64 like Obs>, b: Array<Float64 like Obs>, c: Array<Float64 like Obs>) where comm(a, b, c) -> prodsum(a, b, c) |> compute\n"
              + "let s = reduce(method_for(range<Var>) <@> lambda(i) -> reduce(method_for(range<Var>) <@> lambda(j) -> reduce(method_for(range<Var>) <@> lambda(k) -> t(i, j, k) * t(i, j, k), (+)), (+)), lambda(u, v) where omp -> u + v, 0.0)\n") ]
          Args = [ "plan"; "pull3.blade" ]
          Env = pullEnv null null
          Expect =
            [ ExitIs 0
              OutHas "row-owned pull on a thread team"
              OutHas "applied [omp parallel num_threads(T) + ascending row claims + team-completion barrier" ] }
      { cliCase with
          Name = "cli: `plan` under BLADE_LLVM=1 restates the pull as the LLVM emitter's serial scatter, its team declined"
          Args = [ "plan"; "pull3.blade" ]
          Env = pullEnv "1" null
          Expect =
            [ ExitIs 0
              OutHas "lane: LLVM"
              OutHas "applied [fold form: ordered orbit scatter (rank 3, extent 13, row groups of 4, shared pair chains 91 of 169): one pass"
              OutHas "(recorded by the LLVM lane's emitter); C++ lane: applied"
              OutLacks "row-owned pull on a thread team; "
              OutHas "declined -- the LLVM lane has no thread-level form"
              OutLacks "applied [omp parallel num_threads(T) + ascending row claims" ] }
      { cliCase with
          Name = "cli: `plan` under BLADE_LLVM=1 restates the pull's decline in this lane's words"
          Args = [ "plan"; "pull3.blade" ]
          Env = pullEnv "1" "0"
          Expect =
            [ ExitIs 0
              OutHas "declined -- the LLVM lane has no thread runtime (no row-owned pull form)"
              OutHas "C++ lane: declined -- row-owned pull scatter not taken: disabled by BLADE_ORBIT_PULL=0"
              OutLacks "fold form: one accumulator chain with `reassoc nsz` (LLVM lane; the vectorizer picks the lanes); C++ lane fold form: row-owned pull" ] }
      // THE LLVM SCATTER RECORD IS THE EMITTER'S OWN: a scatter is
      // never claimed for a walk the lane does not take, and a Float32
      // strict walk the C++ lane scatters is not claimed for a lane that
      // cannot emit it.
      //
      // A walk over a DEFERRED compact source: the kernel reads h(i, j)
      // of the deferred map h over the stored pool g. A kernel reads a
      // deferred value privately where a cell executes the read
      // (formalism 10.2): nothing is forced before the fold, so there is
      // no stored pool to scatter over, and both lanes record the scatter
      // as declined ("the compact array is a deferred computation"). The
      // read sits in a kernel that runs once per cell, so evaluating h's
      // kernel at each read would repeat it: the one-cell read is declined
      // on that cost condition, and h, which is total, is computed once
      // into its private memo slot, filled at its binding (fill mode
      // eager, L30), which every read then reads as a stored array. The
      // scatter over such a source is not recovered in this round (the
      // owner's decision, ledger G373); s is the same value, bit for bit,
      // in both lanes and as it was when the scatter was taken.
      { cliCase with
          Name = "cli: `plan` under BLADE_LLVM=1 reads a deferred compact source from its private memo slot and records the scatter declined, as the C++ lane does"
          Files =
            [ ("scatter_unforced.blade",
              "type Var = Idx<5>\ntype Obs = Idx<3>\n"
              + "function radd(a: Float64, b: Float64) where repro -> Float64 = a + b\n"
              + "let x = method_for(range<Var>, range<Obs>) <@> lambda(i, s) -> Float64((i * 7 + s * 3) % 11) * 0.37 |> compute\n"
              + "let g = method_for(x, x) <@> lambda(a: Array<Float64 like Obs>, b: Array<Float64 like Obs>) where comm(a, b) -> prodsum(a, b) |> compute\n"
              + "let h = method_for(g) <@> lambda(v: Float64) -> v * 0.25 + 1.0\n"
              + "let s = reduce(method_for(range<Var>) <@> lambda(i) -> reduce(method_for(range<Var>) <@> lambda(j) -> h(i, j), radd, 0.5), radd, 0.0)\n") ]
          Args = [ "plan"; "scatter_unforced.blade" ]
          Env = [ ("BLADE_LLVM", "1"); ("BLADE_FP_REPRO", "1") ]
          Expect =
            [ ExitIs 0
              OutHas "lane: LLVM"
              OutHas "[private-memo v1] h @ 6:1: applied [one slot (fill mode eager), filled at the map's binding and kept"
              OutHas "[one-cell-read v1] h @ 6:1: declined -- "
              OutHas "so the kernel would be evaluated per read; the map's cells are computed once instead"
              OutHas "declined -- ordered orbit scatter not taken: the compact array is a deferred computation (no pool to walk)"
              OutLacks "applied [fold form: ordered orbit scatter"
              OutLacks "the compact array is an unforced computation, not a stored pool (LLVM lane" ] }
      { cliCase with
          Name = "cli: `plan` (C++ lane) reads a deferred compact source from its private memo slot and records the scatter declined"
          Args = [ "plan"; "scatter_unforced.blade" ]
          Env = [ ("BLADE_LLVM", null); ("BLADE_FP_REPRO", "1") ]
          Expect =
            [ ExitIs 0
              OutHas "[private-memo v1] h @ 6:1: applied [one slot (fill mode eager), filled at the map's binding and kept"
              OutHas "[one-cell-read v1] h @ 6:1: declined -- "
              OutHas "so the kernel would be evaluated per read; the map's cells are computed once instead"
              OutHas "declined -- ordered orbit scatter not taken: the compact array is a deferred computation (no pool to walk)"
              OutLacks "applied [fold form: ordered orbit scatter" ] }
      // A RETURNED ARRAY IS THE CALLER'S OWN (ledger G364): `whole` returns `arr`
      // and `pass` its parameter, and a write to one of the two names never reaches
      // the other, so the deferred map `g` reads the same cells before and after.
      // The memo changes no value: on = off, in the C++ lane and in the LLVM lane.
      // (Until 2026-12-16 the two shared storage and b was 1000 in every lane.)
      { cliCase with
          Name = "cli: `run` (C++ lane, memo on) a write through a returned module array (G364)"
          Files =
            [ ("gate_whole.blade",
              "type I = Idx<4>\n"
              + "let arr: Array<Int64 like I> = [1, 2, 3, 4]\n"
              + "let g = method_for(arr) <@> lambda(v) -> v * 10\n"
              + "function whole() -> Array<Int64 like I> = arr\n"
              + "function rd(i: Nat<I>) -> Int64 = g(i)\n"
              + "let a = rd(0)\n"
              + "let mut w = whole() |> compute\n"
              + "w(0) = 100\n"
              + "let b = rd(0)\n"
              + "let c = arr(0)\n")
              ("gate_pass.blade",
              "type I = Idx<4>\n"
              + "let mut arr: Array<Int64 like I> = [1, 2, 3, 4]\n"
              + "function pass(x: Array<Int64 like I>) -> Array<Int64 like I> = x\n"
              + "let u = pass(arr) |> compute\n"
              + "let g = method_for(u) <@> lambda(v) -> v * 10\n"
              + "function rd(i: Nat<I>) -> Int64 = g(i)\n"
              + "let a = rd(0)\n"
              + "arr(0) = 100\n"
              + "let b = rd(0)\n") ]
          Args = [ "run"; "gate_whole.blade"; "--print-form"; "test" ]
          Env = [ ("BLADE_LLVM", null); ("BLADE_PRIVATE_MEMO", null) ]
          Expect = [ ExitIs 0; OutHas "a = 10"; OutHas "b = 10"; OutLacks "b = 1000"; OutHas "c = 1"; OutLacks "c = 100" ] }
      // The length cutoff (G430): both arms of a run-time length test, and an integer-valued program
      // whose answer does not depend on the arm.
      { cliCase with
          Name = "cli: `run --omp-min-length 100`: loops of a run-time length on their threaded arm"
          Files =
            [ ("minlen.blade",
              "function half(a: T^1) -> T^1 = method_for(a) <@> lambda(v) where omp(v: 1) -> v * 0.5 |> compute\n"
              + "type I = Idx<1201>\nlet x: Array<Float64 like I> = Float64(range<I>)\n"
              + "let m = compound(x, mask(x, lambda(v) -> v > 200.0))\n"
              + "let h = method_for(m) <@> lambda(v) where omp(v: 1) -> v * 0.5 |> compute\nlet k = half(x)\nlet ks = reduce(k, (+))\n"
              + "let s = reduce(h, lambda(u, v) where omp, comm(u, v) -> u + v, 10.0)\n"
              + "let top = reduce(h, lambda(u, v) where omp, comm(u, v) -> if u > v then u else v, 0.0)\n"
              + "let d = reduce(method_for(x) <@> lambda(v) -> v + v, lambda(u, v) where omp, comm(u, v) -> u + v, 1.0)\n") ]
          Args = [ "run"; "minlen.blade"; "--print-form"; "test"; "--omp-min-length"; "100" ]
          Env = [ ("BLADE_LLVM", null); ("OMP_NUM_THREADS", "4") ]
          Expect = [ ExitIs 0; OutHas "s = 350260.0"; OutHas "top = 600.0"; OutHas "ks = 360300.0"; OutHas "d = 1441201.0" ] }
      { cliCase with
          Name = "cli: `run --omp-min-length 1000000`: the same loops on their serial arm, the same values"
          Args = [ "run"; "--omp-min-length"; "1000000"; "minlen.blade"; "--print-form"; "test" ]
          Env = [ ("BLADE_LLVM", null); ("OMP_NUM_THREADS", "4") ]
          Expect = [ ExitIs 0; OutHas "s = 350260.0"; OutHas "top = 600.0"; OutHas "ks = 360300.0"; OutHas "d = 1441201.0" ] }
      { cliCase with
          Name = "cli: `plan` names the cutoff as the reason a licensed loop is serial"
          Args = [ "plan"; "minlen.blade"; "--omp-min-length"; "1000000" ]
          Env = [ ("BLADE_LLVM", null) ]
          Expect = [ ExitIs 0; OutHas "under the 1,000,000 that pay for a thread team (BLADE_OMP_MIN_LENGTH / --omp-min-length)" ] }
      { cliCase with
          Name = "cli: `--omp-min-length` takes a whole number of cells"
          Args = [ "run"; "minlen.blade"; "--omp-min-length"; "-5" ]
          Expect = [ ExitIs 1; ErrHas "--omp-min-length requires a whole number of cells, 0 or more (default 500000" ] }
      // `--blas-prefer`: both sides of the switch, over an environment that says the opposite.
      { cliCase with
          Name = "cli: `emit --blas-prefer library` sends an eligible gram(A, A) to ?syrk"
          Files = [ ("prefer.blade", "let A: Array<Float32 like Idx<24>, Idx<40>> = method_for(range<Idx<24>>, range<Idx<40>>) <@> lambda(i, s) -> Float32(i + s) |> compute\nlet G = gram(A, A)\n") ]
          Args = [ "emit"; "prefer.blade"; "--blas-prefer"; "library" ]
          Env = [ ("BLADE_LLVM", null); ("BLADE_BLAS", "1"); ("BLADE_BLAS_PREFER", "native") ]
          Expect = [ ExitIs 0; OutHas "blade_linalg::blade_gram_same_s("; OutLacks "blade_pgemm::ssyrk_tri(" ] }
      { cliCase with
          Name = "cli: `emit --blas-prefer native` keeps it on Blade's tile"
          Args = [ "emit"; "--blas-prefer"; "native"; "prefer.blade" ]
          Env = [ ("BLADE_LLVM", null); ("BLADE_BLAS", "1"); ("BLADE_BLAS_PREFER", "library") ]
          Expect = [ ExitIs 0; OutHas "blade_pgemm::ssyrk_tri("; OutLacks "blade_linalg::blade_gram_same_s(" ] }
      { cliCase with
          Name = "cli: `--blas-prefer library` with no BLAS library on says that it has no effect"
          Args = [ "emit"; "prefer.blade"; "--blas-prefer"; "library" ]
          Env = [ ("BLADE_LLVM", null); ("BLADE_BLAS", "0") ]
          Expect = [ ExitIs 0; OutHas "blade_pgemm::ssyrk_tri("; ErrHas "--blas-prefer library has no effect" ] }
      { cliCase with
          Name = "cli: `--blas-prefer` refuses a stray value"
          Args = [ "emit"; "prefer.blade"; "--blas-prefer"; "fastest" ]
          Expect = [ ExitIs 1; ErrHas "--blas-prefer requires auto, native or library" ] }
      { cliCase with
          Name = "cli: `run` (C++ lane, memo off) a write through a returned module array (G364): the same values"
          Args = [ "run"; "gate_whole.blade"; "--print-form"; "test" ]
          Env = [ ("BLADE_LLVM", null); ("BLADE_PRIVATE_MEMO", "0") ]
          Expect = [ ExitIs 0; OutHas "a = 10"; OutHas "b = 10"; OutLacks "b = 1000"; OutHas "c = 1"; OutLacks "c = 100" ] }
      { cliCase with
          Name = "cli: `run` (LLVM lane, memo on) a write through a returned module array (G364)"
          Args = [ "run"; "gate_whole.blade"; "--print-form"; "test" ]
          Env = [ ("BLADE_LLVM", "1"); ("BLADE_PRIVATE_MEMO", null) ]
          Expect = [ ExitIs 0; OutLacks "llvm lane refused"; OutHas "a = 10"; OutHas "b = 10"; OutLacks "b = 1000"; OutHas "c = 1"; OutLacks "c = 100" ] }
      { cliCase with
          Name = "cli: `run` (LLVM lane, memo off) a write through a returned module array (G364): the same values"
          Args = [ "run"; "gate_whole.blade"; "--print-form"; "test" ]
          Env = [ ("BLADE_LLVM", "1"); ("BLADE_PRIVATE_MEMO", "0") ]
          Expect = [ ExitIs 0; OutLacks "llvm lane refused"; OutHas "a = 10"; OutHas "b = 10"; OutLacks "b = 1000"; OutHas "c = 1"; OutLacks "c = 100" ] }
      { cliCase with
          Name = "cli: `run` (C++ lane, memo on) a map over a passed-through alias, then a write (G364)"
          Args = [ "run"; "gate_pass.blade"; "--print-form"; "test" ]
          Env = [ ("BLADE_LLVM", null); ("BLADE_PRIVATE_MEMO", null) ]
          Expect = [ ExitIs 0; OutHas "a = 10"; OutHas "b = 10"; OutLacks "b = 1000" ] }
      { cliCase with
          Name = "cli: `run` (C++ lane, memo off) a map over a passed-through alias, then a write (G364): the same values"
          Args = [ "run"; "gate_pass.blade"; "--print-form"; "test" ]
          Env = [ ("BLADE_LLVM", null); ("BLADE_PRIVATE_MEMO", "0") ]
          Expect = [ ExitIs 0; OutHas "a = 10"; OutHas "b = 10"; OutLacks "b = 1000" ] }
      { cliCase with
          Name = "cli: `run` (LLVM lane, memo on) a map over a passed-through alias, then a write (G364)"
          Args = [ "run"; "gate_pass.blade"; "--print-form"; "test" ]
          Env = [ ("BLADE_LLVM", "1"); ("BLADE_PRIVATE_MEMO", null) ]
          Expect = [ ExitIs 0; OutLacks "llvm lane refused"; OutHas "a = 10"; OutHas "b = 10"; OutLacks "b = 1000" ] }
      { cliCase with
          Name = "cli: `run` (LLVM lane, memo off) a map over a passed-through alias, then a write (G364): the same values"
          Args = [ "run"; "gate_pass.blade"; "--print-form"; "test" ]
          Env = [ ("BLADE_LLVM", "1"); ("BLADE_PRIVATE_MEMO", "0") ]
          Expect = [ ExitIs 0; OutLacks "llvm lane refused"; OutHas "a = 10"; OutHas "b = 10"; OutLacks "b = 1000" ] }
      // REVIEW F1 (ledger G364): `(if ..) |> compute` and a block under compute are
      // copies of `x`, so `w(0) = 7` reaches nothing the deferred map `g` reads, with
      // the memo on and off, in both compiled lanes. (They handed out `x` itself
      // until 2026-12-16: b was 121 and 81.0.)
      { cliCase with
          Name = "cli: `run` (C++ lane, memo on) an if-selected compute aliasing a may-fail map's input (review F1): the write stays in the copy"
          Files =
            [ ("f1_if_mayfail.blade",
              "type I = Idx<3>\n"
              + "let mut x: Array<Int64 like I> = [1, 2, 3]\n"
              + "let ys: Array<Int64 like I> = [10, 20, 30]\n"
              + "let c: Int64 = 1\n"
              + "let g = method_for(x) <@> lambda(v) -> 840 / v\n"
              + "function rd(q: Int64) -> Int64 = q + g(0)\n"
              + "let a = rd(1)\n"
              + "let mut w = (if c > 0 then x else ys) |> compute\n"
              + "w(0) = 7\n"
              + "let b = rd(1)\n"
              + "let x0 = x(0)\n")
              ("f1_block_mayfail.blade",
              "type I = Idx<3>\n"
              + "let mut x: Array<Int64 like I> = [1, 2, 3]\n"
              + "let g = method_for(x) <@> lambda(v) -> 840 / v\n"
              + "function rd(q: Int64) -> Int64 = q + g(0)\n"
              + "let a = rd(1)\n"
              + "let mut w = { let t = 1\n    x } |> compute\n"
              + "w(0) = 7\n"
              + "let b = rd(1)\n"
              + "let x0 = x(0)\n")
              ("f1_if_total.blade",
              "type I = Idx<3>\n"
              + "type J = Idx<2>\n"
              + "let mut x: Array<Float64 like I> = [1.0, 2.0, 3.0]\n"
              + "let ys: Array<Float64 like I> = [10.0, 20.0, 30.0]\n"
              + "let mut x2: Array<Float64 like J, I> = [[1.0, 2.0, 3.0], [4.0, 5.0, 6.0]]\n"
              + "let c: Int64 = 1\n"
              + "let g = method_for(x) <@> lambda(v) -> v * 10.0\n"
              + "let g2 = method_for(x2) <@> lambda(v) -> v * 10.0\n"
              + "function rd(q: Float64) -> Float64 = q + g(0) + g2(0, 0)\n"
              + "let a = rd(1.0)\n"
              + "let mut w = (if c > 0 then x else ys) |> compute\n"
              + "w(0) = 7.0\n"
              + "let b = rd(1.0)\n"
              + "let x0 = x(0) + x2(0, 0)\n")
              ("f1_block_total.blade",
              "type I = Idx<3>\n"
              + "type J = Idx<2>\n"
              + "let mut x: Array<Float64 like I> = [1.0, 2.0, 3.0]\n"
              + "let ys: Array<Float64 like I> = [10.0, 20.0, 30.0]\n"
              + "let mut x2: Array<Float64 like J, I> = [[1.0, 2.0, 3.0], [4.0, 5.0, 6.0]]\n"
              + "let c: Int64 = 1\n"
              + "let g = method_for(x) <@> lambda(v) -> v * 10.0\n"
              + "let g2 = method_for(x2) <@> lambda(v) -> v * 10.0\n"
              + "function rd(q: Float64) -> Float64 = q + g(0) + g2(0, 0)\n"
              + "let a = rd(1.0)\n"
              + "let mut w = { let t = 1\n    x } |> compute\n"
              + "w(0) = 7.0\n"
              + "let b = rd(1.0)\n"
              + "let x0 = x(0) + x2(0, 0)\n") ]
          Args = [ "run"; "f1_if_mayfail.blade"; "--print-form"; "test" ]
          Env = [ ("BLADE_LLVM", null); ("BLADE_PRIVATE_MEMO", null) ]
          Expect = [ ExitIs 0; OutHas "a = 841"; OutHas "b = 841"; OutHas "x0 = 1" ] }
      { cliCase with
          Name = "cli: `run` (C++ lane, memo off) an if-selected compute aliasing a may-fail map's input (review F1): the same values"
          Args = [ "run"; "f1_if_mayfail.blade"; "--print-form"; "test" ]
          Env = [ ("BLADE_LLVM", null); ("BLADE_PRIVATE_MEMO", "0") ]
          Expect = [ ExitIs 0; OutHas "a = 841"; OutHas "b = 841"; OutHas "x0 = 1" ] }
      { cliCase with
          Name = "cli: `run` (LLVM lane, memo on) an if-selected compute aliasing a may-fail map's input (review F1): the write stays in the copy"
          Args = [ "run"; "f1_if_mayfail.blade"; "--print-form"; "test" ]
          Env = [ ("BLADE_LLVM", "1"); ("BLADE_PRIVATE_MEMO", null) ]
          Expect = [ ExitIs 0; OutLacks "llvm lane refused"; OutHas "a = 841"; OutHas "b = 841"; OutHas "x0 = 1" ] }
      { cliCase with
          Name = "cli: `run` (LLVM lane, memo off) an if-selected compute aliasing a may-fail map's input (review F1): the same values"
          Args = [ "run"; "f1_if_mayfail.blade"; "--print-form"; "test" ]
          Env = [ ("BLADE_LLVM", "1"); ("BLADE_PRIVATE_MEMO", "0") ]
          Expect = [ ExitIs 0; OutLacks "llvm lane refused"; OutHas "a = 841"; OutHas "b = 841"; OutHas "x0 = 1" ] }
      { cliCase with
          Name = "cli: `run` (C++ lane, memo on) a block compute aliasing a may-fail map's input (review F1): the write stays in the copy"
          Args = [ "run"; "f1_block_mayfail.blade"; "--print-form"; "test" ]
          Env = [ ("BLADE_LLVM", null); ("BLADE_PRIVATE_MEMO", null) ]
          Expect = [ ExitIs 0; OutHas "a = 841"; OutHas "b = 841"; OutHas "x0 = 1" ] }
      { cliCase with
          Name = "cli: `run` (C++ lane, memo off) a block compute aliasing a may-fail map's input (review F1): the same values"
          Args = [ "run"; "f1_block_mayfail.blade"; "--print-form"; "test" ]
          Env = [ ("BLADE_LLVM", null); ("BLADE_PRIVATE_MEMO", "0") ]
          Expect = [ ExitIs 0; OutHas "a = 841"; OutHas "b = 841"; OutHas "x0 = 1" ] }
      { cliCase with
          Name = "cli: `run` (LLVM lane, memo on) a block compute aliasing a may-fail map's input (review F1): the write stays in the copy"
          Args = [ "run"; "f1_block_mayfail.blade"; "--print-form"; "test" ]
          Env = [ ("BLADE_LLVM", "1"); ("BLADE_PRIVATE_MEMO", null) ]
          Expect = [ ExitIs 0; OutLacks "llvm lane refused"; OutHas "a = 841"; OutHas "b = 841"; OutHas "x0 = 1" ] }
      { cliCase with
          Name = "cli: `run` (LLVM lane, memo off) a block compute aliasing a may-fail map's input (review F1): the same values"
          Args = [ "run"; "f1_block_mayfail.blade"; "--print-form"; "test" ]
          Env = [ ("BLADE_LLVM", "1"); ("BLADE_PRIVATE_MEMO", "0") ]
          Expect = [ ExitIs 0; OutLacks "llvm lane refused"; OutHas "a = 841"; OutHas "b = 841"; OutHas "x0 = 1" ] }
      { cliCase with
          Name = "cli: `run` (C++ lane, memo on) an if-selected compute aliasing a total map's input (review F1): the write stays in the copy"
          Args = [ "run"; "f1_if_total.blade"; "--print-form"; "test" ]
          Env = [ ("BLADE_LLVM", null); ("BLADE_PRIVATE_MEMO", null) ]
          Expect = [ ExitIs 0; OutHas "a = 21.0"; OutHas "b = 21.0"; OutHas "x0 = 2.0" ] }
      { cliCase with
          Name = "cli: `run` (C++ lane, memo off) an if-selected compute aliasing a total map's input (review F1): the same values"
          Args = [ "run"; "f1_if_total.blade"; "--print-form"; "test" ]
          Env = [ ("BLADE_LLVM", null); ("BLADE_PRIVATE_MEMO", "0") ]
          Expect = [ ExitIs 0; OutHas "a = 21.0"; OutHas "b = 21.0"; OutHas "x0 = 2.0" ] }
      { cliCase with
          Name = "cli: `run` (LLVM lane, memo on) an if-selected compute aliasing a total map's input (review F1): the write stays in the copy"
          Args = [ "run"; "f1_if_total.blade"; "--print-form"; "test" ]
          Env = [ ("BLADE_LLVM", "1"); ("BLADE_PRIVATE_MEMO", null) ]
          Expect = [ ExitIs 0; OutLacks "llvm lane refused"; OutHas "a = 21.0"; OutHas "b = 21.0"; OutHas "x0 = 2.0" ] }
      { cliCase with
          Name = "cli: `run` (LLVM lane, memo off) an if-selected compute aliasing a total map's input (review F1): the same values"
          Args = [ "run"; "f1_if_total.blade"; "--print-form"; "test" ]
          Env = [ ("BLADE_LLVM", "1"); ("BLADE_PRIVATE_MEMO", "0") ]
          Expect = [ ExitIs 0; OutLacks "llvm lane refused"; OutHas "a = 21.0"; OutHas "b = 21.0"; OutHas "x0 = 2.0" ] }
      { cliCase with
          Name = "cli: `run` (C++ lane, memo on) a block compute aliasing a total map's input (review F1): the write stays in the copy"
          Args = [ "run"; "f1_block_total.blade"; "--print-form"; "test" ]
          Env = [ ("BLADE_LLVM", null); ("BLADE_PRIVATE_MEMO", null) ]
          Expect = [ ExitIs 0; OutHas "a = 21.0"; OutHas "b = 21.0"; OutHas "x0 = 2.0" ] }
      { cliCase with
          Name = "cli: `run` (C++ lane, memo off) a block compute aliasing a total map's input (review F1): the same values"
          Args = [ "run"; "f1_block_total.blade"; "--print-form"; "test" ]
          Env = [ ("BLADE_LLVM", null); ("BLADE_PRIVATE_MEMO", "0") ]
          Expect = [ ExitIs 0; OutHas "a = 21.0"; OutHas "b = 21.0"; OutHas "x0 = 2.0" ] }
      { cliCase with
          Name = "cli: `run` (LLVM lane, memo on) a block compute aliasing a total map's input (review F1): the write stays in the copy"
          Args = [ "run"; "f1_block_total.blade"; "--print-form"; "test" ]
          Env = [ ("BLADE_LLVM", "1"); ("BLADE_PRIVATE_MEMO", null) ]
          Expect = [ ExitIs 0; OutLacks "llvm lane refused"; OutHas "a = 21.0"; OutHas "b = 21.0"; OutHas "x0 = 2.0" ] }
      { cliCase with
          Name = "cli: `run` (LLVM lane, memo off) a block compute aliasing a total map's input (review F1): the same values"
          Args = [ "run"; "f1_block_total.blade"; "--print-form"; "test" ]
          Env = [ ("BLADE_LLVM", "1"); ("BLADE_PRIVATE_MEMO", "0") ]
          Expect = [ ExitIs 0; OutLacks "llvm lane refused"; OutHas "a = 21.0"; OutHas "b = 21.0"; OutHas "x0 = 2.0" ] }
      { cliCase with
          Name = "cli: `plan` (C++ lane) scatters a Float32 strict walk"
          Files =
            [ ("scatter_f32.blade",
              "type Var = Idx<5>\ntype Obs = Idx<3>\n"
              + "let x = method_for(range<Var>, range<Obs>) <@> lambda(i, s) -> Float32(Float64((i * 7 + s * 3) % 11) * 0.37) |> compute\n"
              + "let g = method_for(x, x) <@> lambda(a: Array<Float32 like Obs>, b: Array<Float32 like Obs>) where comm(a, b) -> prodsum(a, b) |> compute\n"
              + "let s = reduce(method_for(range<Var>) <@> lambda(i) -> reduce(method_for(range<Var>) <@> lambda(j) -> g(i, j) * g(i, j), (+)), (+))\n") ]
          Args = [ "plan"; "scatter_f32.blade" ]
          Env = [ ("BLADE_LLVM", null); ("BLADE_FP_REPRO", "1") ]
          Expect = [ ExitIs 0; OutHas "applied [fold form: ordered orbit scatter (rank 2, extent 5" ] }
      // Since round 6 the LLVM lane EMITS this Float32 program; its own
      // scatter is Float64 / Int64 only, so its emitter declines it
      // (the walk, bitwise the scatter under repro) and the record
      // says so beside the C++ lane's applied scatter.
      { cliCase with
          Name = "cli: `plan` under BLADE_LLVM=1 does not claim a Float32 scatter for the LLVM lane"
          Args = [ "plan"; "scatter_f32.blade" ]
          Env = [ ("BLADE_LLVM", "1"); ("BLADE_FP_REPRO", "1") ]
          Expect =
            [ ExitIs 0
              OutHas "lane: LLVM"
              OutHas "declined -- ordered orbit scatter not taken: the accumulator or element type is not Float64 / Int64 (LLVM lane)"
              OutLacks "applied [fold form: ordered orbit scatter" ] }
      // THE TILE CORE (M6): a gram above the crossover, BLAS off,
      // materializes through the shared C core in the LLVM lane, and
      // the plan says so in this lane's words (not the C++ lane's
      // dsyrk_tri, which this executable does not contain).
      { cliCase with
          Name = "cli: `plan` under BLADE_LLVM=1 reports the syrk tile through the shared C core"
          Files =
            [ ("tile.blade",
              "type V = Idx<61>\ntype S = Idx<31>\n"
              + "let x = method_for(range<V>, range<S>) <@> lambda(i, s) -> Float64(i * 11 + s) * 0.25 |> compute\n"
              + "let g = method_for(x, x) <@> lambda(a: Array<Float64 like S>, b: Array<Float64 like S>) where comm(a, b) -> prodsum(a, b) |> compute\n") ]
          Args = [ "plan"; "tile.blade" ]
          Env = tileEnv null
          Expect =
            [ ExitIs 0
              OutHas "fold form: syrk tile (shared C core), KC=31"
              OutHas "[microkernel v1] g @ "
              OutHas ": applied [packed syrk tile (shared C core" ] }
      { cliCase with
          Name = "cli: `plan` under BLADE_LLVM=1, BLADE_SYRK_TILE=0 reports the tile declined"
          Args = [ "plan"; "tile.blade" ]
          Env = tileEnv "0"
          Expect =
            [ ExitIs 0
              OutHas "declined -- BLADE_SYRK_TILE=0/off: the brick nest"
              OutLacks "fold form: syrk tile (shared C core)" ] } ]

let private cliVerbsRowTileCases (rowEnv: string -> (string | null) -> (string | null) -> (string * (string | null)) list) : CliCase list =
    [ for repro in ([ null; "1" ]: (string | null) list) do
          let build = if isNull repro then "default" else "BLADE_FP_REPRO=1"
          yield
              { cliCase with
                  Name = $"cli: `plan` under BLADE_LLVM=1 ({build}) reports the antisym tile through the shared C core"
                  Args = [ "plan"; "anti.blade" ]
                  Env = rowEnv "BLADE_ANTISYM_TILE" null repro
                  Expect =
                    [ ExitIs 0
                      OutHas "fold form: antisym tile (shared C core) sequential"
                      // the LLVM lane is the serial regime: anti_g's default is 1 there
                      OutHas ("whole chain per tile, " + Blade.CodeGenExprSupport.antisymSerialDefaultNote Blade.CodeGenExprSupport.antisymNoTeamRequested)
                      OutHas "[microkernel v1] l @ "
                      OutHas ": applied [antisym tile (shared C core" ] }
          yield
              { cliCase with
                  Name = $"cli: `plan` under BLADE_LLVM=1 ({build}) reports the simplex tile through the shared C core"
                  Args = [ "plan"; "sym3.blade" ]
                  Env = rowEnv "BLADE_SIMPLEX_TILE" null repro
                  Expect =
                    [ ExitIs 0
                      OutHas "fold form: simplex tile (shared C core) with W panel, KC=67, live-accumulator edges, then / d per cell"
                      OutHas "[microkernel v1] t @ "
                      OutHas ": applied [simplex tile (shared C core" ] }
      yield
          { cliCase with
              Name = "cli: `plan` under BLADE_LLVM=1, BLADE_ANTISYM_TILE=0 reports the tile declined"
              Args = [ "plan"; "anti.blade" ]
              Env = rowEnv "BLADE_ANTISYM_TILE" "0" null
              Expect =
                [ ExitIs 0
                  OutHas "declined -- BLADE_ANTISYM_TILE=0/off: the plain per-cell nest"
                  OutLacks "fold form: antisym tile (shared C core)" ] } ]

let private cliVerbsSimplexDeclineCases (rowEnv: string -> (string | null) -> (string | null) -> (string * (string | null)) list) : CliCase list =
    [ { cliCase with
          Name = "cli: `plan` under BLADE_LLVM=1, BLADE_SIMPLEX_TILE=0 reports the tile declined"
          Args = [ "plan"; "sym3.blade" ]
          Env = rowEnv "BLADE_SIMPLEX_TILE" "0" null
          Expect =
            [ ExitIs 0
              OutHas "declined -- BLADE_SIMPLEX_TILE=0/off: the plain per-cell nest"
              OutLacks "fold form: simplex tile (shared C core)" ] } ]

let private cliVerbsCompoundCases (compoundEnv: (string | null) -> (string * (string | null)) list) (compactionLine: string) (rankedLine: string) : CliCase list =
    [ for llvm in ([ null; "1" ]: (string | null) list) do
          let lane = if isNull llvm then "C++ lane" else "BLADE_LLVM=1"
          yield
              { cliCase with
                  Name = $"cli: `plan` ({lane}) reports the rank-1 compound as the compaction"
                  Args = [ "plan"; "compound1.blade" ]
                  Env = compoundEnv llvm
                  Expect =
                    [ ExitIs 0; OutHas "[compound v1] y @ "; OutHas compactionLine ]
                    @ (if isNull llvm then [] else [ OutHas "lane: LLVM (BLADE_LLVM=1)" ]) }
          // The rank-2 compound stays hashed; under BLADE_LLVM=1 the
          // lane refuses the program (the plan is the C++ lane's,
          // which is the executable that will run).
          yield
              { cliCase with
                  Name = $"cli: `plan` ({lane}) reports the rank-2 compound as mask bits"
                  Args = [ "plan"; "compound2.blade" ]
                  Env = compoundEnv llvm
                  Expect = [ ExitIs 0; OutHas "[compound v1] h @ "; OutHas rankedLine; OutLacks compactionLine ] } ]

let private cliSmokeVerbs (ctx: CliSmokeContext) : unit =
    let { Record = record; RecordCase = recordCase; SpawnWith = spawnWith; SelfExe = selfExe } = ctx
    if selfExe.IsNone then
        record "cli: bare `blade` prints usage" TH.Skip "no Blade executable beside the test assembly"
    else
        let dir = Path.Combine(Path.GetTempPath(), "blade_cli_verbs_" + Guid.NewGuid().ToString("N"))
        Directory.CreateDirectory dir |> ignore
        try
            let runCases = runCliCases spawnWith record dir
            runCases cliVerbsUsageCases
            let splitDir = Directory.CreateDirectory(Path.Combine(dir, "split")).FullName
            let host = Path.Combine(splitDir, "renamed.cpp")
            let device = Path.Combine(splitDir, "renamed_kernels.cu")
            let code, out, err = spawnWith [] dir [ "emit"; "cuda.blade"; "--cuda"; "-o"; host ]
            recordCase "cli: emit --cuda writes the host and the companion beside the requested output"
                (code = 0 && File.Exists host && File.Exists device
                 && (File.ReadAllText host).Contains "__launch_"
                 && (File.ReadAllText device).Contains "__launch_"
                 && (File.ReadAllText device).Contains "__global__ void __cuda_") (out + err)
            // ...but the guard must not refuse a lane's RESERVED words: it once
            // knew only `all` / `corpus` for llvm, and CI's `test llvm goldens`
            // step died on it. The goldens themselves are CI's step; this pins
            // only that the word gets past the guard -- resolved through the
            // dispatcher in process (T17: a child `blade test llvm goldens`
            // RAN the goldens, outlived the 180-second spawn limit and passed
            // on the timeout text).
            (let name = "cli: `test llvm goldens` is not refused as an unknown category"
             match ctx.ResolveTest [ "llvm"; "goldens" ] with
             | LaneCategory ("llvm", "goldens") -> record name TH.Pass ""
             | UnknownLaneCategory (lane, cat) -> record name TH.Fail $"refused: unknown corpus category '{cat}' for `test {lane}`"
             | _ -> record name TH.Fail "resolved to another invocation than the llvm lane over `goldens`")
            runCases cliVerbsUsageLaterCases
            // BLADE_POOL_RETAIN (round-3 A4, gap G52): the plan's build line
            // names the runtime pool-retention policy -- the default, the
            // opt-in arm with its per-thread honesty, a malformed value read
            // as the default (with a warning line) -- and the JSON carries it.
            // Every case names its toolchain file (an isolated fixture): an
            // UNSET variable falls back to the file, and a machine whose
            // blade.toolchain.json persisted the arm must not move these pins.
            let emptyToolchain = Path.Combine(dir, "pool_tc_empty.json")
            File.WriteAllText(emptyToolchain, "{}")
            let armToolchain = Path.Combine(dir, "pool_tc_retain1.json")
            File.WriteAllText(armToolchain, "{\"BLADE_POOL_RETAIN\": \"1\"}")
            let poolEnv (file: string) (v: string | null) : (string * (string | null)) list = [ ("BLADE_TOOLCHAIN_FILE", file); ("BLADE_POOL_RETAIN", v); ("BLADE_LLVM", null) ]
            let buildLine (out: string) = cliLineStarting "build: " out
            let defaultLine = "build: pool retention: default (32 MB / 64 MB per thread)"
            let (codeU, outU, errU) = spawnWith (poolEnv emptyToolchain null) dir [ "plan"; "cov.blade" ]
            let (codeO, outO, errO) = spawnWith (poolEnv emptyToolchain "default") dir [ "plan"; "cov.blade" ]
            recordCase "cli: `plan` build line for an unset and a `default` default is exactly the plain default line (no provenance)"
                (codeU = 0 && codeO = 0 && buildLine outU = defaultLine && buildLine outO = defaultLine)
                ($"unset: '{buildLine outU}' / default: '{buildLine outO}' {errU}{errO}")
            runCases (cliVerbsPoolCases poolEnv emptyToolchain armToolchain defaultLine)
            // The LLVM lane holds its pools in the shim allocator: ONE process
            // budget, an atexit flush, and no run record. The scope follows
            // the lane that BUILDS the program -- an LLVM refusal falls back to
            // the C++ lane, and so does the scope.
            if (Blade.Build.resolveClang ()).IsNone then
                record "cli: `plan` under BLADE_LLVM=1 scopes the pool budget per process" TH.Skip "no clang (the LLVM lane is unavailable)"
            else
                let llvmEnv (v: string) = [ ("BLADE_TOOLCHAIN_FILE", emptyToolchain); ("BLADE_POOL_RETAIN", v); ("BLADE_LLVM", "1") ]
                runCases (cliVerbsLlvmPoolCases llvmEnv)
                File.WriteAllText(Path.Combine(dir, "pool_fallback.blade"), poolFallbackSource)
                let (code, out, err) = spawnWith (llvmEnv "1") dir [ "plan"; "pool_fallback.blade"; "--json" ]
                let (code2, out2, err2) = spawnWith (llvmEnv "1") dir [ "plan"; "pool_fallback.blade" ]
                recordCase "cli: `plan` under BLADE_LLVM=1 with an LLVM refusal keeps the C++ lane's per-thread scope"
                    (code = 0 && code2 = 0 && out.Contains "\"lane\":\"cpp\"" && out.Contains "\"budget_scope\":\"per-thread\",\"runtime\":\"cpp-blade_pool\""
                     && out2.Contains "but the LLVM lane refused" && (buildLine out2).Contains "96 MB per thread (opt-in arm, C++ lane blade_pool")
                    (out + err + out2 + err2)
            // LANE-CORRECT PLAN (bench gap G23 / G11). The same gram with the
            // BLAS gate forced on routes to syrk in the C++ lane; with
            // BLADE_LLVM=1 the LLVM lane takes the program, links no OpenBLAS
            // and opens no thread team, so the plan must say declined for both
            // -- never `[blas-routing v1] ...: applied`. The C++ twin (same
            // knobs minus BLADE_LLVM) is the control that keeps it non-vacuous.
            let laneEnv (llvm: string | null) : (string * (string | null)) list = [ ("BLADE_BLAS", "1"); ("BLADE_LLVM", llvm); ("BLADE_OMP_THREADS", null); ("BLADE_FP_REPRO", null) ]
            runCases (cliVerbsLaneCppCases laneEnv)
            if (Blade.Build.resolveClang ()).IsNone then
                record "cli: `plan` under BLADE_LLVM=1 reports the LLVM lane's decisions" TH.Skip "no clang (the LLVM lane is unavailable)"
            else
                runCases (cliVerbsLaneLlvmCases laneEnv)
                // THE ROW-SLOT FORM (G35) is the C++ lane's thread team; the
                // LLVM lane runs the same rows serially, and its plan says so
                // in its own words -- never the generic `reassoc nsz` line a
                // fold form it does not know would get. C++ twin as control.
                let rowslotsSrc =
                    "type Var = Idx<521>\ntype Obs = Idx<3>\n"
                    + "let x = method_for(range<Var>, range<Obs>) <@> lambda(i, s) -> Float64((i * 7 + s * 3) % 11) * 0.37 |> compute\n"
                    + "let g = method_for(x, x) <@> lambda(a: Array<Float64 like Obs>, b: Array<Float64 like Obs>) where comm(a, b) -> prodsum(a, b) |> compute\n"
                    + "let s = reduce(method_for(range<Var>) <@> lambda(i) -> reduce(method_for(range<Var>) <@> lambda(j) -> g(i, j) * g(i, j), (+)), lambda(u, v) where omp -> u + v, 0.0)\n"
                let slotEnvKnob (llvm: string | null) (knob: string | null) : (string * (string | null)) list = [ ("BLADE_LLVM", llvm); ("BLADE_FP_REPRO", "1"); ("BLADE_OMP_THREADS", null); ("BLADE_FOLD_ROW_SLOTS", knob) ]
                let slotEnv (llvm: string | null) = slotEnvKnob llvm null
                let pullEnv (llvm: string | null) (knob: string | null) : (string * (string | null)) list = [ ("BLADE_LLVM", llvm); ("BLADE_FP_REPRO", "1"); ("BLADE_OMP_THREADS", null); ("BLADE_TILE_TUNE", "pull_min=0"); ("BLADE_ORBIT_PULL", knob) ]
                let tileEnv (knob: string | null) : (string * (string | null)) list = [ ("BLADE_BLAS", "off"); ("BLADE_LLVM", "1"); ("BLADE_SYRK_TILE", knob); ("BLADE_FP_REPRO", null) ]
                runCases (cliVerbsFoldFormCases rowslotsSrc slotEnvKnob slotEnv pullEnv tileEnv)
                // THE ROW-CONTRACTION TILE CORES (M7 / M8): the antisym pair
                // and the rank-3 simplex through the same shared C core, in
                // the default AND the repro build (no reorder licence used),
                // declined by their knobs -- in this lane's words.
                File.WriteAllText(Path.Combine(dir, "anti.blade"),
                    "type P = Idx<61>\ntype C = Idx<2>\ntype S = Idx<401>\n"
                    + "let z = method_for(range<P>, range<C>, range<S>) <@> lambda(i, c, s) -> Float64(i * 3 + c + s) |> compute\n"
                    + "let l = method_for(z, z) <@> lambda(a: Array<Float64 like C, S>, b: Array<Float64 like C, S>) where anticomm(a, b) -> prodsum(a((0 : C)), b((1 : C))) - prodsum(b((0 : C)), a((1 : C))) |> compute\n")
                File.WriteAllText(Path.Combine(dir, "sym3.blade"),
                    "type V = Idx<29>\ntype S = Idx<67>\nlet static n: Int64 = 67\n"
                    + "let x = method_for(range<V>, range<S>) <@> lambda(i, s) -> Float64((i * 7 + s * 3) % 5) - 2.0 |> compute\n"
                    + "let t = method_for(x, x, x) <@> lambda(a: Array<Float64 like S>, b: Array<Float64 like S>, c: Array<Float64 like S>) where comm(a, b, c) -> prodsum(a, b, c) / Float64(n) |> compute\n")
                let rowEnv (knob: string) (value: string | null) (repro: string | null) : (string * (string | null)) list =
                    [ ("BLADE_BLAS", "off"); ("BLADE_LLVM", "1"); ("BLADE_FP_REPRO", repro)
                      ("BLADE_ANTISYM_TILE", null); ("BLADE_SIMPLEX_TILE", null); (knob, value) ]
                runCases (cliVerbsRowTileCases rowEnv)
                // THE ANTISYM ROW GROUPS, EXECUTED (corpus symmetry/173's
                // program -- which the corpus runs under the default G = 1 --
                // under the cache-budget policy, anti_g=0: row groups of 4, 4
                // and a ragged 2 at p = 61, n = 401): the same printed values
                // as the default build, and the NumPy-checked pins, both lanes.
                File.WriteAllText(Path.Combine(dir, "anti132.blade"),
                    "type P = Idx<61>\ntype C = Idx<2>\ntype S = Idx<401>\n"
                    + "let (ss, l02, l0_last, l_g0_cross, l_g1_mid, l_g2_far) = {\n"
                    + "    let z = method_for(range<P>, range<C>, range<S>) <@> lambda(i, c, s) -> Float64((i * 5 + c * 3 + s) % 7) - 3.0 |> compute\n"
                    + "    let l = method_for(z, z) <@> lambda(a: Array<Float64 like C, S>, b: Array<Float64 like C, S>) where anticomm(a, b) -> (prodsum(a((0 : C)), b((1 : C))) - prodsum(b((0 : C)), a((1 : C)))) * 0.5 |> compute\n"
                    + "    let total = reduce(method_for(range<P>) <@> lambda(i) -> reduce(method_for(range<P>) <@> lambda(j) -> l(i, j) * l(i, j), (+)), (+))\n"
                    + "    (total, l(0, 2), l(0, 60), l(23, 26), l(36, 41), l(47, 59))\n"
                    + "}\n")
                let values (out: string) =
                    out.Replace("\r\n", "\n").Split('\n') |> Array.filter (fun l -> l.Contains " = ") |> String.concat "; "
                for lane in ([ null; "1" ]: (string | null) list) do
                    let laneName = if isNull lane then "C++" else "LLVM"
                    let env (tune: string | null) : (string * (string | null)) list =
                        [ ("BLADE_BLAS", "off"); ("BLADE_LLVM", lane); ("BLADE_FP_REPRO", null)
                          ("BLADE_ANTISYM_TILE", null); ("BLADE_TILE_TUNE", tune); ("BLADE_EXE_CACHE", "0") ]
                    let (c0, o0, e0) = spawnWith (env null) dir [ "run"; "anti132.blade" ]
                    let (c1, o1, e1) = spawnWith (env "anti_g=0") dir [ "run"; "anti132.blade" ]
                    let v0, v1 = values o0, values o1
                    recordCase $"cli: antisym row groups of 4 (anti_g=0) print the default build's values ({laneName} lane)"
                        (c0 = 0 && c1 = 0 && v0 = v1
                         && v1.Contains "ss = 598045803.5" && v1.Contains "l02 = -600.5" && v1.Contains "l0_last = 202.5"
                         && v1.Contains "l_g0_cross = -199.0" && v1.Contains "l_g1_mid = 604.0" && v1.Contains "l_g2_far = 597.0")
                        ($"default: {v0} | anti_g=0: {v1} | " + e0 + e1)
                runCases (cliVerbsSimplexDeclineCases rowEnv)
                // THE COMPOUND REPRESENTATION (G9): a rank-1 `compound(dense,
                // mask)` is the compaction in both lanes (the plan line passes
                // through unchanged under BLADE_LLVM=1, which emits exactly
                // these compounds); a rank-2 mask is indexed by its bits.
                File.WriteAllText(Path.Combine(dir, "compound1.blade"),
                    "type I = Idx<9>\n"
                    + "let a: Array<Int64 like I> = [5, -1, 4, -2, 3, -3, 2, -4, 1]\n"
                    + "let keep = mask(a, lambda(v) -> v > 0)\n"
                    + "let y = compound(a, keep)\n"
                    + "let s = reduce(y, (+))\n")
                File.WriteAllText(Path.Combine(dir, "compound2.blade"),
                    "type R = Idx<2>\ntype C = Idx<3>\n"
                    + "let g: Array<Int64 like R, C> = [[1, 2, 3], [4, 5, 6]]\n"
                    + "let h = compound(g, mask(g, lambda(v) -> v % 2 == 0))\n")
                let compoundEnv (llvm: string | null) : (string * (string | null)) list = [ ("BLADE_BLAS", "off"); ("BLADE_LLVM", llvm); ("BLADE_FP_REPRO", null) ]
                // compound1's let-bound mask takes compaction fusion
                // (Blade.Optimize.planCompactionFusion): the same
                // representation, counted in the mask pass and gathered in one
                // pass at the compound, and -- `s` only folds it -- its kept
                // positions elided (v2, T4b's demand census).
                let compactionLine =
                    ": applied [representation: rank-1 compaction (counted in the mask pass, gathered in one pass -- compaction fusion; no hash table; positions elided: the demand census found no consumer that reads them)"
                let rankedLine =
                    "applied [representation: mask bits with a kept-cell count per word (compound_index_t<2>; a keyed read is two loads and a popcount; no hash table;"
                runCases (cliVerbsCompoundCases compoundEnv compactionLine rankedLine)
        finally
            try Directory.Delete(dir, true) with _ -> ()

let private cliSmokeCompactionFusion (ctx: CliSmokeContext) : unit =
    let { Record = record; RecordCase = recordCase; SpawnWith = spawnWith; SelfExe = selfExe } = ctx
    // --- COMPACTION FUSION, run (Blade.Optimize.planCompactionFusion) ---
    // The licensed fold form and the LLVM lane's arithmetic are invisible to
    // the repro-pinned differentials, so the knob is compared here, at run
    // time, over NON-DYADIC data (n = 1003: four 256-cell blocks and a tail):
    // full fusion, and the fold alone (B4a: a mask read between the mask and
    // the compound declines the compaction), in both lanes. Identity regime
    // (BLADE_FP_REPRO=1 BLADE_FP_CONTRACT=off): gate off and on print the SAME
    // checksum AND the same residual `checksum - floor(checksum)`, whose 15
    // printed digits resolve every bit of the checksum (the subtraction is
    // exact). Default build: within 1e-12 relative.
    if not capabilities.Value.HasGpp || selfExe.IsNone then
        record "compaction fusion: gate off vs on at run time" TH.Skip "requires g++ and the Blade executable"
    else
        let dir = Path.Combine(Path.GetTempPath(), "blade_cli_cfuse_" + Guid.NewGuid().ToString("N"))
        Directory.CreateDirectory dir |> ignore
        try
            let body (between: string) =
                "type Ix = Idx<1003>\n"
                + "function gen(k: Int64) -> Float64 = {\n"
                + "    let h1 = ((k + 10000019) * 1103515245 + 12345) % 2147483648\n"
                + "    let h2 = (h1 * (h1 / 4096 + 1)) % 2147483648\n"
                + "    2.0 * (Float64(h2) / 2147483648.0)\n"
                + "}\n"
                + "let x = method_for(range<Ix>) <@> lambda(i) -> gen(Int64(i)) |> compute\n"
                + "let keep = mask(x, lambda(v) -> v > 1.0)\n"
                + between
                + "let y = compound(x, keep)\n"
                + "let checksum = reduce(y * y, (+))\n"
                + "let resid = checksum - floor(checksum)\n"
            File.WriteAllText(Path.Combine(dir, "full.blade"), body "")
            File.WriteAllText(Path.Combine(dir, "b4a.blade"), body "let k0 = keep(3)\n")
            // v2 with the kept positions DEMANDED (an alias: the census does
            // not follow it), so they are filled (in the mask pass under
            // `gather`).
            File.WriteAllText(Path.Combine(dir, "held.blade"),
                body "" + "let w = y\nlet held = reduce(w, (+))\n")
            // T4c: THREE companions over one mask (x itself, an Int64 column,
            // a Float64 column) share ONE selection index; an alias of the
            // last (the census does not follow it) keeps the shared positions,
            // a form both lanes take. The folds over two of them are the
            // self-product (fed in the joint pass under repro), the third a
            // plain sum.
            File.WriteAllText(Path.Combine(dir, "shared.blade"),
                (body "let c2 = method_for(range<Ix>) <@> lambda(i) -> (Int64(i) * 7) % 13 |> compute\nlet c3 = method_for(range<Ix>) <@> lambda(i) -> gen(Int64(i) + 77) |> compute\n")
                + "let y2 = compound(c2, keep)\n"
                + "let y3 = compound(c3, keep)\n"
                + "let w3 = y3\n"
                + "let t3 = reduce(y3 * y3, (+)) + Float64(reduce(y2, (+))) + reduce(w3, (+))\n"
                + "let both = checksum + t3\n")
            let valueOf (key: string) (out: string) =
                out.Split('\n') |> Array.tryPick (fun l ->
                    let t = l.Trim()
                    if t.StartsWith(key + " = ") then Some (t.Substring(key.Length + 3)) else None)
            // The settings compared: the gate off, the b4 mirror (round 2),
            // the v2 default (T4b), the opt-in mask-site gather (`gather`, T4a
            // + T4b), and `gather` with the selectivity cap at 0 (its two-pass
            // fallback).
            let settings : (string * (string | null)) list = [ ("0", null); ("b4", null); ("1", null); ("unshared", null); ("gather", null); ("gather", "sel_cap=0") ]
            let label (gate: string, tune: string | null) = if isNull tune then gate else $"{gate}+{tune}"
            cliParallelCases ctx
              [ for llvm in ([ null; "1" ]: (string | null) list) do
                  for prog in [ "full"; "b4a"; "held"; "shared" ] -> fun { RecordCase = recordCase } ->
                    let lane = if isNull llvm then "C++" else "LLVM"
                    let runWith (gate: string, tune: string | null) (repro: bool) =
                        let env : (string * (string | null)) list =
                            [ ("BLADE_BLAS", "off"); ("BLADE_LLVM", llvm); ("BLADE_COMPACTION_FUSION", gate)
                              ("BLADE_TILE_TUNE", tune)
                              ("BLADE_FP_REPRO", (if repro then "1" else null))
                              ("BLADE_FP_CONTRACT", (if repro then "off" else null)) ]
                        spawnWith env dir [ "run"; $"{prog}.blade"; "--print"; (if prog = "shared" then "checksum,resid,both" else "checksum,resid"); "--verbose" ]
                    // `--verbose` names the emitted file on stderr: `.ll` is the LLVM lane.
                    let laneOk (o: string) = isNull llvm || o.Contains ".ll"
                    let key = if prog = "shared" then "both" else "checksum"
                    let ident = settings |> List.map (fun s -> let (c, o, e) = runWith s true in (s, c, valueOf key o, valueOf "resid" o, o + e))
                    let (_, _, k0, r0, _) = List.head ident
                    let same = ident |> List.forall (fun (_, c, k, r, oe) -> c = 0 && laneOk oe && k = k0 && r = r0 && r.IsSome)
                    let shown = ident |> List.map (fun (s, _, k, r, _) -> $"{label s}: {k} / {r}") |> String.concat "; "
                    recordCase $"cli: compaction fusion ({lane}, {prog}) identity regime: gate off == b4 == on == unshared == gather (and sel_cap=0), every bit"
                        same shown
                    let dflt = settings |> List.map (fun s -> let (c, o, e) = runWith s false in (s, c, valueOf key o, o + e))
                    let close =
                        match dflt with
                        | (_, c0, Some a, _) :: rest when c0 = 0 ->
                            let fa = Double.Parse a
                            rest |> List.forall (fun (_, c, k, oe) ->
                                match k with
                                | Some b when c = 0 && laneOk oe -> abs (fa - Double.Parse b) <= 1e-12 * abs fa
                                | _ -> false)
                        | _ -> false
                    let shownD = dflt |> List.map (fun (s, _, k, _) -> $"{label s}: {k}") |> String.concat "; "
                    recordCase $"cli: compaction fusion ({lane}, {prog}) default build: gate off vs b4 vs on vs unshared vs gather (and sel_cap=0) within 1e-12"
                        close shownD ]
            // A RUN-TIME source extent (C++ lane: the LLVM lane bakes range
            // extents): `gather`'s single pass runs under a run-time cap test,
            // and with sel_cap=0 that test fails, so the mask pass only counts and
            // the compound runs B4's pass into the same buffers and feeds the
            // same chain. Identity regime: every setting, every bit.
            File.WriteAllText(Path.Combine(dir, "dyn.blade"),
                "function gen(k: Int64) -> Float64 = {\n"
                + "    let h1 = ((k + 10000019) * 1103515245 + 12345) % 2147483648\n"
                + "    let h2 = (h1 * (h1 / 4096 + 1)) % 2147483648\n"
                + "    2.0 * (Float64(h2) / 2147483648.0)\n"
                + "}\n"
                + "let k = reduce(Int64([300, 400, 303]), (+))\n"
                + "let ks = 0..k |> compute\n"
                + "let x = method_for(ks) <@> lambda(i) -> gen(i) |> compute\n"
                + "let keep = mask(x, lambda(v) -> v > 1.0)\n"
                + "let y = compound(x, keep)\n"
                + "let checksum = reduce(y * y, (+))\n"
                + "let resid = checksum - floor(checksum)\n"
                + "let m = extents(y)\n")
            // T4c over the same run-time axis: two companions (x and a second
            // column) share one selection; under `gather` the mask pass
            // gathers both while n is under the cap, else the first companion
            // runs the joint pass into the same buffers and chains.
            File.WriteAllText(Path.Combine(dir, "dyn2.blade"),
                "function gen(k: Int64) -> Float64 = {\n"
                + "    let h1 = ((k + 10000019) * 1103515245 + 12345) % 2147483648\n"
                + "    let h2 = (h1 * (h1 / 4096 + 1)) % 2147483648\n"
                + "    2.0 * (Float64(h2) / 2147483648.0)\n"
                + "}\n"
                + "let k = reduce(Int64([300, 400, 303]), (+))\n"
                + "let ks = 0..k |> compute\n"
                + "let x = method_for(ks) <@> lambda(i) -> gen(i) |> compute\n"
                + "let c2 = method_for(ks) <@> lambda(i) -> gen(i + 5) |> compute\n"
                + "let keep = mask(x, lambda(v) -> v > 1.0)\n"
                + "let y = compound(x, keep)\n"
                + "let y2 = compound(c2, keep)\n"
                + "let checksum = reduce(y * y, (+)) + reduce(y2 * y2, (+))\n"
                + "let resid = checksum - floor(checksum)\n"
                + "let m = extents(y2)\n")
            let dynRunOf (prog: string) (gate: string, tune: string | null) =
                let env : (string * (string | null)) list =
                    [ ("BLADE_BLAS", "off"); ("BLADE_LLVM", null); ("BLADE_COMPACTION_FUSION", gate); ("BLADE_TILE_TUNE", tune)
                      ("BLADE_FP_REPRO", "1"); ("BLADE_FP_CONTRACT", "off") ]
                let (c, o, e) = spawnWith env dir [ "run"; $"{prog}.blade"; "--print"; "checksum,resid,m" ]
                ((gate, tune), c, valueOf "checksum" o, valueOf "resid" o, valueOf "m" o, e)
            let dynSameOf (dyn: ((string * (string | null)) * int * string option * string option * string option * string) list) =
                let (_, _, dk, dr, dm, _) = List.head dyn
                dyn |> List.forall (fun (_, c, k, r, m, _) -> c = 0 && k = dk && r = dr && m = dm && r.IsSome && m.IsSome)
            let dyn, dyn2 =
                [ for prog in [ "dyn"; "dyn2" ] do
                    for s in settings -> fun () -> dynRunOf prog s ]
                |> cliParallel
                |> List.splitAt settings.Length
            let dynSame = dynSameOf dyn
            let dyn2Same = dynSameOf dyn2
            // W1-4 review finding 7, the KNOB-OFF TWINS of corpus loops/537-539
            // and symmetry/137: a writer hidden in a side-table operand (a
            // random key, another compound's operand) between a producer and
            // its fold. With the schedule's knob on, the interval audit sees
            // the payload and declines; off, the two-pass form runs. Both
            // print the as-written value, in each regime the schedule exists.
            let hiddenBump = "function bump(a: mut Array<Float64 like I>) -> Int64 = {\n    a(0) = 9.0\n    7\n}\n"
            File.WriteAllText(Path.Combine(dir, "hb1.blade"),
                "import rand as r\ntype I = Idx<2>\n" + hiddenBump
                + "let x: Array<Float64 like I> = [1.0, 2.0]\nlet mut p = method_for(x) <@> lambda(v) -> v + 1.0 |> compute\n"
                + "let noise = r.uniform(bump(p), 1)\nlet s = reduce(method_for(p) <@> lambda(v) -> v * v, (+), 0.0)\n")
            File.WriteAllText(Path.Combine(dir, "hb1c.blade"),
                "type I = Idx<2>\nfunction bumped(a: mut Array<Float64 like I>) -> Array<Float64 like I> = {\n    a(0) = 9.0\n    let b = a + 0.0 |> compute\n    b\n}\n"
                + "let x: Array<Float64 like I> = [1.0, 2.0]\nlet other = mask(x, lambda(v) -> v > 0.5)\nlet mut p = method_for(x) <@> lambda(v) -> v + 1.0 |> compute\n"
                + "let zz = compound(bumped(p), other)\nlet s = reduce(method_for(p) <@> lambda(v) -> v * v, (+), 0.0)\n")
            File.WriteAllText(Path.Combine(dir, "hhot.blade"),
                "import rand as r\ntype I = Idx<2>\ntype J = Idx<2>\nfunction bump(a: mut Array<Float64 like I, J>) -> Int64 = {\n    a(0, 0) = 9.0\n    7\n}\n"
                + "let mut p = method_for(range<I, J>) <@> lambda(i, j) -> Float64(1.0) |> compute\nlet noise = r.uniform(bump(p), 1)\n"
                + "let s = reduce(method_for(p) <@> lambda(row) -> prodsum(row, row), (+), 0.0)\n")
            File.WriteAllText(Path.Combine(dir, "hcrow.blade"),
                "import rand as r\ntype I = Idx<2>\nfunction bump(a: mut Array<Float64 like SymIdx<2, I>>) -> Int64 = {\n    a(0, 1) = 9.0\n    7\n}\n"
                + "let x: Array<Float64 like I> = [1.0, 2.0]\nlet mut p = method_for(x, x) <@> lambda(a, b) where comm(a, b) -> a + b |> compute\n"
                + "let noise = r.uniform(bump(p), 1)\n"
                + "let s = reduce(method_for(range<I>) <@> lambda(i) -> reduce(method_for(range<I>) <@> lambda(j) -> p(i, j), (+)), lambda(a, b) where omp -> a + b, 0.0)\n")
            cliParallelCases ctx
              [ for (prog, knob, regimes, want) in
                    [ ("hb1", "BLADE_CELL_EPILOGUE", [ true; false ], "90.0")
                      ("hb1c", "BLADE_CELL_EPILOGUE", [ true; false ], "90.0")
                      ("hhot", "BLADE_HOT_ROW", [ true; false ], "84.0")
                      ("hcrow", "BLADE_COMPACT_ROW_CLASSES", [ false ], "24.0") ] do
                  for repro in regimes -> fun { RecordCase = recordCase } ->
                    let runK (v: string | null) =
                        let env : (string * (string | null)) list =
                            [ ("BLADE_BLAS", "off"); ("BLADE_LLVM", null); (knob, v)
                              ("BLADE_FP_REPRO", (if repro then "1" else null))
                              ("BLADE_FP_CONTRACT", (if repro then "off" else null)) ]
                        let (c, o, _) = spawnWith env dir [ "run"; $"{prog}.blade"; "--print"; "s" ]
                        (c, valueOf "s" o)
                    let (c1, s1) = runK null
                    let (c0, s0) = runK "0"
                    let build = if repro then "identity regime" else "default build"
                    recordCase $"cli: hidden side-table writer ({prog}, {build}): {knob} on == off == the as-written s = {want}"
                        (c1 = 0 && c0 = 0 && s1 = Some want && s0 = Some want) ($"on: {s1}; off: {s0}") ]
            recordCase "cli: compaction fusion (C++, run-time extent) identity regime: gate off == b4 == on == gather == gather over the cap (the guarded fallback), every bit"
                dynSame (dyn |> List.map (fun (s, c, k, r, m, e) -> $"{label s}: exit {c} {k} / {r} / {m} {e}") |> String.concat "; ")
            recordCase "cli: compaction fusion (C++, run-time extent, two companions sharing one selection) identity regime: gate off == b4 == on == unshared == gather == gather over the cap (the first companion's guarded joint pass), every bit"
                dyn2Same (dyn2 |> List.map (fun (s, c, k, r, m, e) -> $"{label s}: exit {c} {k} / {r} / {m} {e}") |> String.concat "; ")
            // dyn2's ROUTE (T4c fix round, review finding 3): the emitted C++
            // takes the shared selection -- by default one joint pass at `y`;
            // under `gather` the run-time cap comparison at the mask and the
            // first companion's guarded joint pass (its false edge) -- so the
            // value twins above compare the shared route, not two private ones.
            let emitWith (gate: string | null) =
                let env : (string * (string | null)) list = [ ("BLADE_BLAS", "off"); ("BLADE_LLVM", null); ("BLADE_COMPACTION_FUSION", gate); ("BLADE_TILE_TUNE", null) ]
                let (c, o, e) = spawnWith env dir [ "emit"; "dyn2.blade" ]
                (c, o + e)
            let (cd, od) = emitWith null
            let (cg, og) = emitWith "gather"
            recordCase "cli: dyn2's emission takes the shared selection (one index, one joint pass at `y` over the run-time grid)"
                (cd = 0 && od.Contains "compound_index_t<1>* keep__sel = new compound_index_t<1>(\"keep__sel\", keep__sel_grid, keep__count, compound_index_t<1>::positions_elided)"
                 && od.Contains "keep__sel_q += (size_t)keep__sel_pool[keep__sel_i];")
                (if od.Length > 400 then od.Substring(0, 400) else od)
            recordCase "cli: dyn2 under `gather`: the run-time cap comparison at the mask, the guarded joint pass at the first companion"
                (cg = 0 && og.Contains "const bool keep__one = (size_t)(" && og.Contains "if (!keep__one) {"
                 && og.Contains "keep__sv0[keep__sel_q] = keep__sel_d0[keep__sel_i];" && og.Contains "keep__sv1[keep__sel_q] = keep__sel_d1[keep__sel_i];")
                (if og.Length > 400 then og.Substring(0, 400) else og)
            // T4c fix round (review findings 1-2): the NEWLY admitted singleton
            // shapes and the storage-proof probes, each run by default, gate
            // off, `unshared` and `gather`, in both lanes: the same printed
            // values, and -- for the failing twin -- the same first failure
            // (code and line). Integer-valued data: exact in every build.
            let t4cHead = "type Ix = Idx<1003>\nlet x = method_for(range<Ix>) <@> lambda(i) -> Float64((Int64(i) * 37) % 11) - 4.0 |> compute\nlet c = method_for(range<Ix>) <@> lambda(i) -> Float64(Int64(i) % 7) |> compute\n"
            let semiHead = "type Row = Idx<2003>\ntype Ev = Idx<101>\nlet elig = method_for(range<Ev>) <@> lambda(e) -> (Int64(e) * 199) % 20011 |> compute\nlet cust = method_for(range<Row>) <@> lambda(i) -> (Int64(i) * 7919 + 13) % 20011 |> compute\nlet amt = method_for(range<Row>) <@> lambda(i) -> Float64((Int64(i) * 31) % 1000) |> compute\n"
            let boomLine = "let z0 = Int64(floor(x(1)))\nlet boom = 10 / z0\n"
            let semiBoom = "let z0 = cust(0) - 13\nlet boom = 10 / z0\n"
            let twins =
                [ ("s_other", t4cHead + "let keep = mask(x, lambda(v) -> v > 1.0)\nlet y = compound(c, keep)\nlet chk = reduce(y * y, (+)) + Float64(extents(y))\n", "chk")
                  ("s_other_fail", t4cHead + "let keep = mask(x, lambda(v) -> v > 1.0)\n" + boomLine + "let y = compound(c, keep)\nlet chk = reduce(y * y, (+)) + Float64(extents(y))\n", "chk")
                  ("s_probe_src", semiHead + "let keep = mask(cust, lambda(c) -> contains(elig, c))\nlet y = compound(cust, keep)\nlet chk = Float64(reduce(y, (+))) + Float64(extents(y))\n", "chk")
                  ("s_probe_src_fail", semiHead + "let keep = mask(cust, lambda(c) -> contains(elig, c))\n" + semiBoom + "let y = compound(cust, keep)\nlet chk = Float64(reduce(y, (+))) + Float64(extents(y))\n", "chk")
                  ("s_semiagg", semiHead + "let keep = mask(cust, lambda(c) -> contains(elig, c))\nlet y = compound(amt, keep)\nlet chk = reduce(y, (+)) + Float64(extents(y))\n", "chk")
                  ("s_semiagg_fail", semiHead + "let keep = mask(cust, lambda(c) -> contains(elig, c))\n" + semiBoom + "let y = compound(amt, keep)\nlet chk = reduce(y, (+)) + Float64(extents(y))\n", "chk")
                  ("p_alias_deferred", "type I = Idx<3>\nlet x: Array<Float64 like I> = [1.0, 2.0, 3.0]\nlet lazy_col = method_for(x) <@> lambda(v) -> v + 10.0\nlet alias_col = lazy_col\nlet keep = mask(x, lambda(v) -> v > 0.0)\nlet y1 = compound(x, keep)\nlet y2 = compound(alias_col, keep)\nlet n = extents(y2)\nlet chk = reduce(y2, (+))\n", "n,chk")
                  ("p_alias_stored", "type I = Idx<3>\nlet x: Array<Float64 like I> = [1.0, 2.0, 3.0]\nlet col = method_for(x) <@> lambda(v) -> v + 10.0 |> compute\nlet alias_col = col\nlet keep = mask(x, lambda(v) -> v > 1.5)\nlet y1 = compound(x, keep)\nlet y2 = compound(alias_col, keep)\nlet chk = reduce(y2, (+)) + reduce(y1, (+))\n", "chk")
                  ("p_mask_src_deferred", "type Ix = Idx<13>\nlet x = method_for(range<Ix>) <@> lambda(i) -> Float64((Int64(i) * 3) % 13)\nlet c2 = method_for(range<Ix>) <@> lambda(i) -> Int64(i) * 10 |> compute\nlet c3 = method_for(range<Ix>) <@> lambda(i) -> Float64(Int64(i)) * 0.5 |> compute\nlet keep = mask(x, lambda(v) -> v > 5.5)\nlet y2 = compound(c2, keep)\nlet y3 = compound(c3, keep)\nlet chk = Float64(reduce(y2, (+))) + reduce(y3, (+))\n", "chk")
                  ("p_mask_src_stored", "type Ix = Idx<13>\nlet x = method_for(range<Ix>) <@> lambda(i) -> Float64((Int64(i) * 3) % 13) |> compute\nlet c2 = method_for(range<Ix>) <@> lambda(i) -> Int64(i) * 10 |> compute\nlet c3 = method_for(range<Ix>) <@> lambda(i) -> Float64(Int64(i)) * 0.5 |> compute\nlet keep = mask(x, lambda(v) -> v > 5.5)\nlet y2 = compound(c2, keep)\nlet y3 = compound(c3, keep)\nlet chk = Float64(reduce(y2, (+))) + reduce(y3, (+))\n", "chk") ]
            for (prog, src, _) in twins do
                File.WriteAllText(Path.Combine(dir, prog + ".blade"), src)
            let firstFailure (out: string) =
                let m = Text.RegularExpressions.Regex.Match(out, @"error\[(BL\d{4})\][^\n]*(?:\n[^\n]*?\.blade:(\d+))?")
                if m.Success then Some (m.Groups[1].Value + "@" + m.Groups[2].Value) else None
            cliParallelCases ctx
              [ for llvm in ([ null; "1" ]: (string | null) list) do
                  for (prog, _, prints) in twins -> fun { RecordCase = recordCase } ->
                    let lane = if isNull llvm then "C++" else "LLVM"
                    let runT (gate: string | null) =
                        let env : (string * (string | null)) list = [ ("BLADE_BLAS", "off"); ("BLADE_LLVM", llvm); ("BLADE_COMPACTION_FUSION", gate); ("BLADE_TILE_TUNE", null); ("BLADE_FP_REPRO", null); ("BLADE_FP_CONTRACT", null) ]
                        let (c, o, e) = spawnWith env dir [ "run"; $"{prog}.blade"; "--print"; prints ]
                        let vals = prints.Split(',') |> Array.map (fun k -> valueOf k o) |> List.ofArray
                        (gate, c, vals, firstFailure (o + "\n" + e))
                    let rs = ([ null; "0"; "unshared"; "gather" ]: (string | null) list) |> List.map runT
                    let (_, c0, v0, f0) = List.head rs
                    let fails = prog.EndsWith "_fail"
                    let same = rs |> List.forall (fun (_, c, v, f) -> c = c0 && v = v0 && f = f0)
                    let shaped =
                        if fails then c0 <> 0 && (match f0 with Some f -> f.StartsWith "BL8013@" | None -> false)
                        else c0 = 0 && v0 |> List.forall Option.isSome
                    let what = if fails then "the same first failure (BL8013 at its own line)" else "the same values"
                    recordCase $"cli: T4c twins ({lane}, {prog}): default == gate off == unshared == gather -- {what}"
                        (same && shaped)
                        (rs |> List.map (fun (g, c, v, f) -> let gn = (match g with null -> "default" | g -> g) in $"{gn}: exit {c} {v} {f}") |> String.concat "; ") ]
            // The empty unseeded fold aborts BL8003 at the FOLD's own line (5),
            // after the fused compaction (line 4), gate on and off, both
            // lanes, both builds (under repro the chain was fed in the pass).
            File.WriteAllText(Path.Combine(dir, "empty.blade"),
                "type Ix = Idx<1003>\n"
                + "let x = method_for(range<Ix>) <@> lambda(i) -> Float64(Int64(i)) |> compute\n"
                + "let keep = mask(x, lambda(v) -> v > 5000.0)\n"
                + "let y = compound(x, keep)\n"
                + "let checksum = reduce(y * y, (+)) + Float64(extents(y))\n")
            cliParallelCases ctx
              [ for llvm in ([ null; "1" ]: (string | null) list) do
                  for repro in [ false; true ] -> fun { RecordCase = recordCase } ->
                    let lane = if isNull llvm then "C++" else "LLVM"
                    let build = if repro then "repro" else "default"
                    let ok =
                        [ "0"; "b4"; "1"; "gather" ] |> List.forall (fun gate ->
                            let env : (string * (string | null)) list =
                                [ ("BLADE_BLAS", "off"); ("BLADE_LLVM", llvm); ("BLADE_COMPACTION_FUSION", gate)
                                  ("BLADE_FP_REPRO", (if repro then "1" else null)) ]
                            let (code, out, err) = spawnWith env dir [ "run"; "empty.blade" ]
                            let all = out + err
                            code <> 0 && all.Contains "error[BL8003]" && all.Contains "empty.blade:5")
                    recordCase $"cli: compaction fusion ({lane}, {build}): the empty fold aborts BL8003 at its own line, gate off, b4, on and gather" ok "" ]
            // COMPACT ROW CLASSES (Blade.Optimize.planCompactRowClasses): the
            // licensed checksum of a compact producer's orbit fold is summed
            // per packed row and combined in row order, so its bits do not
            // depend on the team: OMP_NUM_THREADS 1 / 3 / 8 and the serial
            // build (BLADE_OMP_THREADS=1) print the same checksum AND exact
            // residual. Non-dyadic cells (exp); within 1e-12 of the gate-off
            // orbit pass.
            File.WriteAllText(Path.Combine(dir, "rows.blade"),
                "type Pts = Idx<101>\n"
                + "type Dim = Idx<2>\n"
                + "let pts = method_for(range<Pts>, range<Dim>) <@> lambda(i, d) -> Float64((Int64(i) * 37 + Int64(d) * 11) % 97) / 97.0 |> compute\n"
                + "let k = method_for(pts, pts) <@> lambda(a: Array<Float64 like Dim>, b: Array<Float64 like Dim>) where comm(a, b), omp(a: 1) -> {\n"
                + "    let dx = a((0 : Dim)) - b((0 : Dim))\n"
                + "    let dy = a((1 : Dim)) - b((1 : Dim))\n"
                + "    exp(-(dx * dx + dy * dy))\n"
                + "} |> compute\n"
                + "let ss = reduce(method_for(range<Pts>) <@> lambda(i) -> reduce(method_for(range<Pts>) <@> lambda(j) -> k(i, j) * k(i, j), (+)), lambda(u, v) where omp -> u + v, 0.0)\n"
                + "let resid = ss - floor(ss)\n")
            let rowsRun (env: (string * (string | null)) list) =
                let (code, out, err) = spawnWith ([ ("BLADE_BLAS", "off"); ("BLADE_FP_REPRO", null); ("BLADE_LLVM", null) ] @ env) dir [ "run"; "rows.blade"; "--print"; "ss,resid" ]
                (code, valueOf "ss" out, valueOf "resid" out, err)
            // OBSERVED teams: the omp-coverage instrumentation (codegen test
            // mode) prints each parallel region's actual team size; the
            // program prints every binding, so the stored producer cells are
            // compared too, not only the checksum. OMP_DYNAMIC=false and no
            // thread limit; a team the host cannot give is reported as such.
            let instrumented =
                CodeGen.setOmpTestMode true
                try compileToExe (Path.Combine(dir, "rows.blade")) (Some (Path.Combine(dir, "rows_instr.exe"))) false false
                finally CodeGen.setOmpTestMode false
            match instrumented with
            | Error e -> recordCase "cli: compact row classes: observed teams 1 / 3 / 8 give identical output" false e
            | Ok exe ->
                let envKeys = [ "OMP_NUM_THREADS"; "OMP_DYNAMIC"; "OMP_THREAD_LIMIT"; "BLADE_COMPACT_ROW_CLASSES" ]
                let prior = envKeys |> List.map (fun k -> (k, Environment.GetEnvironmentVariable k))
                let runT (t: string) =
                    Environment.SetEnvironmentVariable("OMP_NUM_THREADS", t)
                    Environment.SetEnvironmentVariable("OMP_DYNAMIC", "false")
                    Environment.SetEnvironmentVariable("OMP_THREAD_LIMIT", null)
                    match runExecutable exe with
                    | Ok (0, out) ->
                        let lines = out.Replace("\r\n", "\n").Split('\n')
                        let team =
                            lines |> Array.tryPick (fun l ->
                                let m = Text.RegularExpressions.Regex.Match(l, @"^\[omp-coverage\] region=k teamsz=(\d+)")
                                if m.Success then Some (int (m.Groups[1].Value)) else None)
                        let values =
                            lines |> Array.filter (fun l -> not (l.StartsWith "[omp-coverage]") && not (l.Contains " completed in "))
                            |> String.concat "\n"
                        Some (team, values)
                    | _ -> None
                let runs =
                    try [ for t in [ 1; 3; 8 ] -> (t, runT (string t)) ]
                    finally for (k, v) in prior do Environment.SetEnvironmentVariable(k, v)
                let teamOf (r: (int option * string) option) = match r with Some (Some n, _) -> string n | _ -> "unobserved"
                let observed = runs |> List.map (fun (t, r) -> $"T={t}: team {teamOf r}") |> String.concat ", "
                let available = runs |> List.filter (fun (t, r) -> match r with Some (Some n, _) -> n = t | _ -> false)
                match runs with
                | (_, Some (Some 1, v1)) :: _ when available.Length = 3 ->
                    let same = runs |> List.forall (fun (_, r) -> match r with Some (_, v) -> v = v1 | None -> false)
                    recordCase "cli: compact row classes: observed teams 1 / 3 / 8 print identical output (stored cells and checksum)" same observed
                | _ when available.Length >= 2 ->
                    let vs = available |> List.choose (fun (_, r) -> match r with Some (_, v) -> Some v | None -> None)
                    record "cli: compact row classes: observed teams 1 / 3 / 8 print identical output (stored cells and checksum)"
                        (if vs |> List.forall ((=) vs.Head) then TH.Skip else TH.Fail) $"not every team was available ({observed}); the available ones agree: {(vs |> List.forall ((=) vs.Head))}"
                | _ ->
                    record "cli: compact row classes: observed teams 1 / 3 / 8 print identical output (stored cells and checksum)" TH.Skip $"teams unavailable on this host: {observed}"
            // The uninstrumented binary, requested teams and the serial build.
            let teams =
                [ for t in [ "1"; "3"; "8" ] -> rowsRun [ ("OMP_NUM_THREADS", t); ("OMP_DYNAMIC", "false"); ("BLADE_OMP_THREADS", null); ("BLADE_COMPACT_ROW_CLASSES", null) ] ]
                @ [ rowsRun [ ("OMP_NUM_THREADS", null); ("BLADE_OMP_THREADS", "1"); ("BLADE_COMPACT_ROW_CLASSES", null) ] ]
            let (_, s0, r0, _) = teams.Head
            let identical = teams |> List.forall (fun (c, s, r, _) -> c = 0 && s.IsSome && r.IsSome && s = s0 && r = r0)
            let shown = teams |> List.map (fun (c, s, r, e) -> $"{c}:{s}/{r} {e}") |> String.concat "; "
            recordCase "cli: compact row classes: T = 1 / 3 / 8 and the serial build print identical bits" identical shown
            let (c9, s9, _, e9) = rowsRun [ ("OMP_NUM_THREADS", "8"); ("BLADE_OMP_THREADS", null); ("BLADE_COMPACT_ROW_CLASSES", "0") ]
            let close =
                match s0, s9 with
                | Some a, Some b when c9 = 0 -> abs (Double.Parse a - Double.Parse b) <= 1e-12 * abs (Double.Parse a)
                | _ -> false
            recordCase "cli: compact row classes: within 1e-12 of the gate-off orbit pass" close ($"on: {s0}; off: {s9} {e9}")
            // BOTH LANES, gate off vs on (<= 1e-12 within each lane), and C++
            // vs LLVM at the same tolerance (their per-row trees differ: the
            // C++ lane's sq/sum<8> or eight lanes, the LLVM vectorizer's
            // own). Non-dyadic symmetric data with a NONZERO outer seed, and a
            // strict pool with a kernel of unknown parity (two classes plus
            // the zero class; the last row's class is empty); n = 101 leaves
            // row tails of every length.
            File.WriteAllText(Path.Combine(dir, "rows2.blade"),
                "type Pts = Idx<101>\n"
                + "type Dim = Idx<2>\n"
                + "let pts = method_for(range<Pts>, range<Dim>) <@> lambda(i, d) -> Float64((Int64(i) * 37 + Int64(d) * 11) % 97) / 97.0 |> compute\n"
                + "let k = method_for(pts, pts) <@> lambda(a: Array<Float64 like Dim>, b: Array<Float64 like Dim>) where comm(a, b) -> exp(-(a((0 : Dim)) - b((0 : Dim))) * (a((0 : Dim)) - b((0 : Dim))) - a((1 : Dim)) * b((1 : Dim))) |> compute\n"
                + "let ss = reduce(method_for(range<Pts>) <@> lambda(i) -> reduce(method_for(range<Pts>) <@> lambda(j) -> k(i, j) * k(i, j), (+)), (+), 0.37)\n"
                + "let w = method_for(pts, pts) <@> lambda(a: Array<Float64 like Dim>, b: Array<Float64 like Dim>) where anticomm(a, b) -> a((0 : Dim)) * b((1 : Dim)) - b((0 : Dim)) * a((1 : Dim)) |> compute\n"
                + "let sa = reduce(method_for(range<Pts>) <@> lambda(i) -> reduce(method_for(range<Pts>) <@> lambda(j) -> w(i, j) * w(i, j) + w(i, j), (+)), (+))\n")
            let runLane (llvm: string | null) (gate: string) =
                let (code, out, err) =
                    spawnWith [ ("BLADE_BLAS", "off"); ("BLADE_FP_REPRO", null); ("BLADE_LLVM", llvm); ("BLADE_COMPACT_ROW_CLASSES", gate) ]
                        dir [ "run"; "rows2.blade"; "--print"; "ss,sa"; "--verbose" ]
                let laneOk = isNull llvm || err.Contains ".ll" || out.Contains ".ll"
                (code = 0 && laneOk, valueOf "ss" out, valueOf "sa" out)
            let near (a: string option) (b: string option) =
                match a, b with
                | Some x, Some y -> let (fx, fy) = (Double.Parse x, Double.Parse y) in abs (fx - fy) <= 1e-12 * max (abs fx) 1.0
                | _ -> false
            let cOn = runLane null "1"
            let cOff = runLane null "0"
            let lOn = runLane "1" "1"
            let lOff = runLane "1" "0"
            let show ((ok, a, b): bool * string option * string option) = $"{ok}:{a}/{b}"
            for (lane, (okOn, ssOn, saOn), (okOff, ssOff, saOff)) in [ ("C++", cOn, cOff); ("LLVM", lOn, lOff) ] do
                recordCase $"cli: compact row classes ({lane}): gate off vs on within 1e-12 (symmetric + seed, strict unknown parity)"
                    (okOn && okOff && near ssOn ssOff && near saOn saOff)
                    ($"on {show (okOn, ssOn, saOn)}; off {show (okOff, ssOff, saOff)}")
            let (_, cSs, cSa) = cOn
            let (_, lSs, lSa) = lOn
            recordCase "cli: compact row classes: C++ vs LLVM within 1e-12" (near cSs lSs && near cSa lSa)
                ($"C++ {cSs}/{cSa}; LLVM {lSs}/{lSa}")
            // The bench shape itself (p = 2503), when the checkout is beside
            // the binary: gate off vs on within 1e-12 in both lanes.
            let pairSrc =
                let root = Path.GetFullPath(Path.Combine(AppContext.BaseDirectory, "..", "..", ".."))
                Path.Combine(root, "bench", "kernels", "pairkernel", "pairkernel.blade")
            if not (File.Exists pairSrc) then
                record "cli: compact row classes: pairkernel p=2503 gate off vs on within 1e-12" TH.Skip "bench/kernels/pairkernel/pairkernel.blade is not beside the binary"
            else
                File.Copy(pairSrc, Path.Combine(dir, "pairkernel.blade"), true)
                let runPk (llvm: string | null) (gate: string) =
                    let (code, out, err) =
                        spawnWith [ ("BLADE_BLAS", "off"); ("BLADE_FP_REPRO", null); ("BLADE_LLVM", llvm); ("BLADE_COMPACT_ROW_CLASSES", gate) ]
                            dir [ "run"; "pairkernel.blade"; "--print"; "checksum"; "--verbose" ]
                    let laneOk = isNull llvm || err.Contains ".ll" || out.Contains ".ll"
                    (code = 0 && laneOk, valueOf "checksum" out)
                for llvm in ([ null; "1" ]: (string | null) list) do
                    let lane = if isNull llvm then "C++" else "LLVM"
                    let (ok1, v1) = runPk llvm "1"
                    let (ok0, v0) = runPk llvm "0"
                    recordCase $"cli: compact row classes ({lane}): pairkernel p=2503 gate off vs on within 1e-12" (ok1 && ok0 && near v1 v0) ($"on {v1}; off {v0}")
            // B4's fold-only LLVM product stays UNDECORATED in the default
            // build (no `contract`, so it cannot fuse into the add); with the
            // gate off the materialized map keeps its ordinary flags.
            let emitLl (gate: string) =
                let (code, out, _) =
                    spawnWith [ ("BLADE_BLAS", "off"); ("BLADE_FP_REPRO", null); ("BLADE_FP_CONTRACT", null); ("BLADE_LLVM", "1"); ("BLADE_COMPACTION_FUSION", gate) ]
                        dir [ "emit"; "b4a.blade" ]
                (code, out)
            let (eOn, llOn) = emitLl "1"
            let (eOff, llOff) = emitLl "0"
            let bare (ll: string) = Text.RegularExpressions.Regex.IsMatch(ll, @"= fmul double %")
            recordCase "cli: compaction fusion (LLVM, b4a) default build: the fold's self-product is an undecorated fmul"
                (eOn = 0 && eOff = 0 && bare llOn && not (bare llOff)) ""
        finally
            try Directory.Delete(dir, true) with _ -> ()

// --- AGGREGATE-ONLY GROUPING: fixtures, helpers and rows (K18) ---
//
// The block below compares runs with each other (gate off vs on, lane vs
// lane, every lane vs the interpreter), so no case of it is one `CliCase`
// run. What is data is the set of fixtures and the three families of rows:
// the gate-identity programs (`GroupAggGateCase`), the guard-location
// fixtures (`GuardLocCase`) and the cancellation arms (`CancelArm`).

/// (1) The key -> group map (blade_member.h, the C core both lanes run): a
/// g++-built driver streams keys of several shapes (few / many distinct,
/// Int64 extremes, a run of growth) and checks every answer against a
/// first-occurrence std::unordered_map reference, that a new group's record
/// is all-zero, that records written before a growth survive it, and that
/// an injected allocation failure is REPORTED (init 0 / group -1, the map
/// unchanged) and every free releases every allocation.
let private groupAggGkmapDriver =
    String.concat "\n"
        [ "#include <cstdio>"
          "#include <cstdint>"
          "#include <cstdlib>"
          "#include <vector>"
          "#include <unordered_map>"
          "static unsigned long long g_fail = 0;"
          "static int g_ord = 0, g_live = 0;"
          "static void* t_malloc(size_t n) { int k = g_ord++; if (k < 64 && ((g_fail >> k) & 1ull)) return nullptr; void* p = std::malloc(n); if (p) g_live++; return p; }"
          "static void* t_calloc(size_t n, size_t s) { int k = g_ord++; if (k < 64 && ((g_fail >> k) & 1ull)) return nullptr; void* p = std::calloc(n, s); if (p) g_live++; return p; }"
          "static void t_free(void* p) { if (p) { g_live--; std::free(p); } }"
          "#define BLADE_MEMBER_MALLOC(b) t_malloc(b)"
          "#define BLADE_MEMBER_CALLOC(n, s) t_calloc((n), (s))"
          "#define BLADE_MEMBER_FREE(p) t_free(p)"
          "#include \"blade_member.h\""
          "static uint64_t s_ = 0x2545F4914F6CDD1Dull;"
          "static uint64_t nx() { s_ ^= s_ << 13; s_ ^= s_ >> 7; s_ ^= s_ << 17; return s_; }"
          "int main() {"
          "    const int64_t ex[] = {INT64_MIN, INT64_MAX, 0, -1, 1, INT64_MIN + 1, INT64_MAX - 1};"
          "    const int distinct[] = {1, 2, 15, 16, 17, 1009, 100003};"
          "    long rows = 0, bad = 0;"
          "    for (int shape = 0; shape < 3; shape++)"
          "    for (int di = 0; di < 7; di++) {"
          "        const int d = distinct[di];"
          "        std::vector<int64_t> pool((size_t)d);"
          "        for (int i = 0; i < d; i++) pool[i] = shape == 0 ? (int64_t)i * 7919 + 13 : shape == 1 ? (int64_t)nx() : ex[i % 7] ^ (int64_t)(i / 7);"
          "        blade_gkmap_i64 t;"
          "        g_fail = 0; g_ord = 0; g_live = 0;"
          "        if (!blade_gkmap_init_i64(&t, 3)) { bad++; continue; }"
          "        std::unordered_map<int64_t, int64_t> ref;"
          "        const int n = d * 3 + 11;"
          "        for (int r = 0; r < n; r++) {"
          "            int64_t k = pool[(size_t)(r < d ? r : (int)(nx() % (uint64_t)d))];"
          "            auto it = ref.find(k);"
          "            int64_t want = it == ref.end() ? (int64_t)ref.size() : it->second;"
          "            if (it == ref.end()) ref.emplace(k, want);"
          "            int64_t g = blade_gkmap_group_i64(&t, k);"
          "            if (g != want) { bad++; if (bad < 5) std::printf(\"BAD group d=%d r=%d got %lld want %lld\\n\", d, r, (long long)g, (long long)want); continue; }"
          "            blade_gk_slot* rec = blade_gkmap_record_i64(&t, g);"
          "            if (rec[0].i == 0 && (rec[1].i != 0 || rec[2].d != 0.0)) bad++;"
          "            rec[0].i++; rec[1].i += k; rec[2].d += 1.0;"
          "            rows++;"
          "        }"
          "        if (blade_gkmap_count_i64(&t) != (int64_t)ref.size()) bad++;"
          "        // every record survived every growth: count, key sum, float count"
          "        for (auto& kv : ref) { blade_gk_slot* rec = blade_gkmap_record_i64(&t, kv.second); if (rec[0].i <= 0 || (double)rec[0].i != rec[2].d || (int64_t)((uint64_t)rec[0].i * (uint64_t)kv.first) != rec[1].i) bad++; }"
          "        blade_gkmap_free_i64(&t);"
          "        if (g_live != 0) { bad++; std::printf(\"BAD leak d=%d live=%d\\n\", d, g_live); }"
          "    }"
          "    // allocation failure: init's k-th allocation, then a growth's (table or records)"
          "    long reported = 0;"
          "    for (int k = 0; k < 4; k++) {"
          "        blade_gkmap_i64 t; g_fail = 1ull << k; g_ord = 0; g_live = 0;"
          "        if (blade_gkmap_init_i64(&t, 2)) bad++; else reported++;"
          "        if (g_live != 0) bad++;"
          "    }"
          "    for (int k = 4; k < 12; k++) {"
          "        blade_gkmap_i64 t; g_fail = 0; g_ord = 0; g_live = 0;"
          "        if (!blade_gkmap_init_i64(&t, 2)) { bad++; continue; }"
          "        g_fail = 1ull << k;"
          "        int64_t last = 0, failedAt = -1;"
          "        for (int64_t key = 0; key < 200; key++) { last = blade_gkmap_group_i64(&t, key * 31); if (last < 0) { failedAt = key; break; } }"
          "        if (failedAt < 0) bad++; else {"
          "            reported++;"
          "            if (blade_gkmap_count_i64(&t) != failedAt) bad++;"
          "            for (int64_t key = 0; key < failedAt; key++) if (blade_gkmap_group_i64(&t, key * 31) != key) bad++;"
          "        }"
          "        blade_gkmap_free_i64(&t);"
          "        if (g_live != 0) bad++;"
          "    }"
          "    std::printf(\"GKMAP CORE: %ld rows, %ld failures reported, %ld bad\\n\", rows, reported, bad);"
          "    return bad == 0 ? 0 : 1;"
          "}"
          "" ]

let private groupAggGen =
    "function gen(k: Int64, seed: Int64) -> Float64 = {\n"
    + "    let h1 = ((k + seed) * 1103515245 + 12345) % 2147483648\n"
    + "    let h2 = (h1 * (h1 / 4096 + 1)) % 2147483648\n"
    + "    2.0 * (Float64(h2) / 2147483648.0)\n"
    + "}\n"

// a scalar fingerprint over random data, positional and dynamic
let private groupAggProg (keyType: string) (keyExpr: string) =
    "type Ix = Idx<3001>\ntype G = Idx<37>\n" + groupAggGen
    + $"function agg(k: Array<{keyType} like Ix>, x: Array<Float64 like Ix>) -> Float64 = {{\n"
    + "    let gk = group_keys(k)\n    let g = group_by(x, gk)\n"
    + "    let s = method_for(g) <@> lambda(r: Array<Float64 like RaggedIdx<_>>) -> reduce(r, (+)) |> compute\n"
    + "    let q = method_for(g) <@> lambda(r: Array<Float64 like RaggedIdx<_>>) -> prodsum(r, r) |> compute\n"
    + "    let t = method_for(g) <@> lambda(r: Array<Float64 like RaggedIdx<_>>) -> reduce(r, lambda(a, b) -> a * 0.75 + b, 0.5) |> compute\n"
    + "    prodsum(s, s) + reduce(q, (+)) + reduce(t, (+))\n}\n"
    + $"let keys = method_for(range<Ix>) <@> lambda(i) -> {keyExpr} |> compute\n"
    + "let xs = method_for(range<Ix>) <@> lambda(i) -> gen(Int64(i), 20000038) |> compute\n"
    + "let checksum = agg(keys, xs)\n"

// EVERY state printed per group: the four state machines; signed
// zeros (an all -0.0 group, a -0.0 seed); a singleton at the FINAL
// row (group 3); a nonzero seed; the ordered non-commutative Int64
// fold, seeded and unseeded; cancellation inside a group (1e16,
// -1e16, 1.0); a positional EMPTY group (4) for the seeded, prodsum
// and count states. Positional, so both lanes route it.
let private groupAggStatesBody (regimeKeys: string) (keyType: string) =
    "type Row = Idx<9>\n" + regimeKeys
    + $"function st(k: Array<{keyType} like Row>, x: Array<Float64 like Row>, w: Array<Int64 like Row>) = {{\n"
    + "    let gk = group_keys(k)\n    let g = group_by(x, gk)\n    let gw = group_by(w, gk)\n"
    + "    let t = method_for(g) <@> lambda(r: Array<Float64 like RaggedIdx<_>>) -> reduce(r, (+), 0.75) |> compute\n"
    + "    let z = method_for(g) <@> lambda(r: Array<Float64 like RaggedIdx<_>>) -> reduce(r, lambda(a, b) -> a + b, -0.0) |> compute\n"
    + "    let q = method_for(g) <@> lambda(r: Array<Float64 like RaggedIdx<_>>) -> prodsum(r, r) |> compute\n"
    + "    let n = method_for(g) <@> lambda(r: Array<Float64 like RaggedIdx<_>>) -> extents(r) |> compute\n"
    + "    let f = method_for(gw) <@> lambda(r: Array<Int64 like RaggedIdx<_>>) -> reduce(r, lambda(a, b) -> 3 * a + b, 5) |> compute\n"
    + "    (t, z, q, n, f)\n}\n"
    + "let x: Array<Float64 like Row> = [-0.0, 1e16, -0.0, 0.1, -1e16, 0.2, -0.0, 1.0, -0.0]\n"
    + "let w: Array<Int64 like Row> = [1, 2, 3, 4, 5, 6, 7, 8, 9]\n"
    + "let (t, z, q, n, f) = st(keys, x, w)\n"

// FINDING 1's producers: a COUNT-only and an UNUSED grouped array
// whose producer FAILS (10 / 0). Module-level deferred (`lazy`):
// declined (not proved stored), as written in both gates; the LLVM
// lane refuses the deferred module read (pre-existing) and the C++
// lane runs. Body producer (`|> compute`d at its own site, so
// stored and admitted): the producer fails at its own statement,
// before the grouping, in both gates and both lanes.
let private groupAggLazyHead = "type Two = Idx<2>\nlet den: Array<Int64 like Two> = [1, 0]\nlet lazy = method_for(den) <@> lambda(d) -> 10 / d\nlet k: Array<Int64 like Two> = [7, 7]\nlet v: Array<Int64 like Two> = [3, 4]\n"
let private groupAggBodyHead = "type Two = Idx<2>\nlet den: Array<Int64 like Two> = [1, 0]\nlet k: Array<Int64 like Two> = [7, 7]\nlet v: Array<Int64 like Two> = [3, 4]\n"

/// The run-time fixtures, in the order the block writes them.
let private groupAggFixtures : (string * string) list =
    [ ("gpos.blade", groupAggProg "G" "Int64(floor(gen(Int64(i), 10000019) * 18.5))")
      ("gdyn.blade", groupAggProg "Int64" "7919 * Int64(floor(gen(Int64(i), 10000019) * 18.5)) + 13")
      ("gstates.blade",
       groupAggStatesBody "type G = Idx<5>\nlet keys: Array<G like Row> = [0, 1, 0, 2, 1, 2, 0, 1, 3]\n" "G")
      // the UNSEEDED machine over the same data (no empty group: an
      // unseeded empty group is the BL8003 fixture below)
      ("gunseeded.blade",
       "type Row = Idx<9>\ntype G = Idx<4>\n"
       + "function un(k: Array<G like Row>, x: Array<Float64 like Row>, w: Array<Int64 like Row>) = {\n"
       + "    let gk = group_keys(k)\n    let g = group_by(x, gk)\n    let gw = group_by(w, gk)\n"
       + "    let u = method_for(g) <@> lambda(r: Array<Float64 like RaggedIdx<_>>) -> reduce(r, (+)) |> compute\n"
       + "    let f = method_for(gw) <@> lambda(r: Array<Int64 like RaggedIdx<_>>) -> reduce(r, lambda(a, b) -> 3 * a + b) |> compute\n"
       + "    (u, f)\n}\n"
       + "let keys: Array<G like Row> = [0, 1, 0, 2, 1, 2, 0, 1, 3]\n"
       + "let x: Array<Float64 like Row> = [-0.0, 1e16, -0.0, 0.1, -1e16, 0.2, -0.0, 1.0, -0.0]\n"
       + "let w: Array<Int64 like Row> = [1, 2, 3, 4, 5, 6, 7, 8, 9]\n"
       + "let (u, f) = un(keys, x, w)\n")
      // the dynamic regime's arrays (the LLVM lane refuses a function's
      // dynamic-extent array result -- pre-existing -- so C++ only)
      ("gdynstates.blade",
       groupAggStatesBody "let keys: Array<Int64 like Row> = [7, 3, 7, 9, 3, 9, 7, 3, 11]\n" "Int64")
      ("gcancel.blade",
       "type Row = Idx<12>\n"
       + "function agg(k: Array<Int64 like Row>, x: Array<Float64 like Row>) -> Float64 = {\n"
       + "    let gk = group_keys(k)\n    let g = group_by(x, gk)\n"
       + "    let s = method_for(g) <@> lambda(r: Array<Float64 like RaggedIdx<_>>) -> reduce(r, (+)) |> compute\n"
       + "    prodsum(s, s)\n}\n"
       + "let keys: Array<Int64 like Row> = [5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6]\n"
       + "let xs: Array<Float64 like Row> = [1e16, -1e16, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 1.0, 1e8, -1e8, 1.0]\n"
       + "let checksum = agg(keys, xs)\n")
      // COMPLETE-FAILURE fixtures (review finding 4): 066's unseeded
      // empty group (BL8003 at the peel), 073's positional key past the
      // last group (BL8006 at the grouping), 074's intervening BL8013 --
      // tuple results, so the LLVM lane routes them too.
      ("f066.blade",
       "type Region = Idx<3>\ntype Row = Idx<4>\n"
       + "function agg(k: Array<Region like Row>, v: Array<Int64 like Row>) = {\n"
       + "    let gk = group_keys(k)\n    let g = group_by(v, gk)\n"
       + "    let n = method_for(g) <@> lambda(r: Array<Int64 like RaggedIdx<_>>) -> extents(r) |> compute\n"
       + "    let s = method_for(g) <@> lambda(r: Array<Int64 like RaggedIdx<_>>) -> reduce(r, lambda(a, b) -> 3 * a + b) |> compute\n"
       + "    (n, s)\n}\n"
       + "let keys: Array<Region like Row> = [0, 2, 0, 2]\nlet vals: Array<Int64 like Row> = [1, 2, 3, 4]\nlet (n, s) = agg(keys, vals)\n")
      ("f073.blade",
       "type Region = Idx<3>\ntype Row = Idx<5>\n"
       + "function agg(k: Array<Region like Row>, v: Array<Int64 like Row>) = {\n"
       + "    let gk = group_keys(k)\n    let g = group_by(v, gk)\n"
       + "    let s = method_for(g) <@> lambda(r: Array<Int64 like RaggedIdx<_>>) -> reduce(r, (+), 0) |> compute\n"
       + "    (s, s)\n}\n"
       + "let keys = method_for(range<Row>) <@> lambda(i) -> (Int64(i) * 2) % 5 |> compute\n"
       + "let vals: Array<Int64 like Row> = [1, 2, 3, 4, 5]\nlet (s, s2) = agg(keys, vals)\n")
      ("f074.blade",
       "type Region = Idx<3>\ntype Row = Idx<4>\n"
       + "function agg(k: Array<Region like Row>, v: Array<Int64 like Row>, d: Int64) = {\n"
       + "    let gk = group_keys(k)\n    let g = group_by(v, gk)\n    let z = 10 / d\n"
       + "    let s = method_for(g) <@> lambda(r: Array<Int64 like RaggedIdx<_>>) -> reduce(r, lambda(a, b) -> 3 * a + b) |> compute\n"
       + "    (z, s)\n}\n"
       + "let keys: Array<Region like Row> = [0, 2, 0, 2]\nlet vals: Array<Int64 like Row> = [1, 2, 3, 4]\nlet (z, s) = agg(keys, vals, 0)\n")
      ("wcount.blade",
       groupAggLazyHead + "function counts(key: Array<Int64 like Two>) -> Int64 = {\n    let gk = group_keys(key)\n    let g = group_by(lazy, gk)\n"
       + "    let n = method_for(g) <@> lambda(r: Array<Int64 like RaggedIdx<_>>) -> extents(r) |> compute\n    reduce(n, (+))\n}\nlet total = counts(k)\n")
      ("wunused.blade",
       groupAggLazyHead + "function sums(key: Array<Int64 like Two>, x: Array<Int64 like Two>) -> Int64 = {\n    let gk = group_keys(key)\n    let g = group_by(x, gk)\n    let unused = group_by(lazy, gk)\n"
       + "    let s = method_for(g) <@> lambda(r: Array<Int64 like RaggedIdx<_>>) -> reduce(r, (+)) |> compute\n    reduce(s, (+))\n}\nlet total = sums(k, v)\n")
      ("wbodycount.blade",
       groupAggBodyHead + "function counts(key: Array<Int64 like Two>, dd: Array<Int64 like Two>) -> Int64 = {\n    let p = method_for(dd) <@> lambda(d) -> 10 / d |> compute\n    let gk = group_keys(key)\n    let g = group_by(p, gk)\n"
       + "    let n = method_for(g) <@> lambda(r: Array<Int64 like RaggedIdx<_>>) -> extents(r) |> compute\n    reduce(n, (+))\n}\nlet total = counts(k, den)\n")
      ("wbodyunused.blade",
       groupAggBodyHead + "function sums(key: Array<Int64 like Two>, x: Array<Int64 like Two>, dd: Array<Int64 like Two>) -> Int64 = {\n    let p = method_for(dd) <@> lambda(d) -> 10 / d |> compute\n    let gk = group_keys(key)\n    let g = group_by(x, gk)\n    let unused = group_by(p, gk)\n"
       + "    let s = method_for(g) <@> lambda(r: Array<Int64 like RaggedIdx<_>>) -> reduce(r, (+)) |> compute\n    reduce(s, (+))\n}\nlet total = sums(k, v, den)\n")
      // FINDING 2's type witness: a singleton Int64 group of
      // 9007199254740993 and a multirow one, folded by a Float64-valued
      // kernel into an Int64 aggregate. The plan declines; each lane's
      // own outcome is identical in both gates (the C++ lane rejects the
      // emitted conversion, BL9002, and the LLVM lane rounds through
      // double -- a pre-existing ordinary-fold typing discrepancy,
      // recorded in gap G71, not fixed here).
      ("wtype.blade",
       "type Row = Idx<3>\ntype Region = Idx<2>\n"
       + "function f(k: Array<Region like Row>, v: Array<Int64 like Row>) = {\n    let gk = group_keys(k)\n    let g = group_by(v, gk)\n"
       + "    let s = method_for(g) <@> lambda(r: Array<Int64 like RaggedIdx<_>>) -> reduce(r, lambda(a, b) -> Float64(a) + Float64(b)) |> compute\n    (s, s)\n}\n"
       + "let keys: Array<Region like Row> = [0, 1, 1]\nlet vals: Array<Int64 like Row> = [9007199254740993, 9007199254740993, 2]\nlet (s, s2) = f(keys, vals)\n") ]

let private groupAggLaneOf (llvm: string | null) = if isNull llvm then "C++" else "LLVM"
let private groupAggRoutedLl (oe: string) = oe.Contains ".ll" && not (oe.Contains "falling back to C++")
let private groupAggRouteOk (llvm: string | null) (oe: string) = if isNull llvm then not (oe.Contains ".ll") else groupAggRoutedLl oe
let private groupAggEnv (llvm: string | null) (gate: string | null) (repro: bool) (extra: (string * (string | null)) list) : (string * (string | null)) list =
    [ ("BLADE_BLAS", "off"); ("BLADE_LLVM", llvm); ("BLADE_GROUP_AGG", gate)
      ("BLADE_FP_REPRO", (if repro then "1" else null))
      ("BLADE_FP_CONTRACT", (if repro then "off" else null))
      ("BLADE_PRINT_BITS", "1") ] @ extra

/// (exit, stdout, stderr) of one run, the build's `--verbose` lines stripped from stderr
let private groupAggRun (ctx: CliSmokeContext) (dir: string) (prog: string) (env: (string * (string | null)) list) =
    let (c, o, e) = ctx.SpawnWith env dir [ "run"; $"{prog}.blade"; "--verbose" ]
    let strip (s: string) =
        s.Replace("\r\n", "\n").Split('\n')
        |> Array.filter (fun l -> not (l.StartsWith "[Emit]" || l.StartsWith "[Build]" || l.StartsWith "[cache]" || l.Contains " completed in "))
        |> String.concat "\n"
    (c, strip o, strip e, o + e)

let private groupAggPlanned (ctx: CliSmokeContext) (dir: string) (prog: string) (fn: string) (env: (string * (string | null)) list) =
    let (_, o, e) = ctx.SpawnWith env dir [ "plan"; $"{prog}.blade" ]
    let t = o + e
    if t.Contains $"[group-aggregate v1] {fn} @ " && t.Contains $"[group-aggregate v1] {fn} @ " then
        let line = t.Replace("\r\n", "\n").Split('\n') |> Array.find (fun l -> l.Contains $"[group-aggregate v1] {fn} @ ")
        if line.Contains ": applied [" then "applied" elif line.Contains "disabled by BLADE_GROUP_AGG" then "disabled" else "declined"
    else "no record"

type private GroupAggExit =
    | ExitZero
    | ExitNonZero

/// One gate-identity program: gate off vs on, one lane, the plan the gate-on
/// build must record, the exit, and the abort code pinned in BOTH gates.
type private GroupAggGateCase =
    { Prog: string
      Fn: string
      Plan: string
      Exit: GroupAggExit
      Code: string option
      What: string }

/// Gate off vs on, one lane: identical exit, stdout (raw bits) and
/// stderr; route; the plan applied on / disabled off (or the
/// expected decline in both); an abort fixture also pins its
/// expected code in BOTH gates, so a build failure (BL9002) or any
/// other abort cannot stand in for the intended run-time one.
let private groupAggGateIdentity (ctx: CliSmokeContext) (dir: string) (llvm: string | null) (row: GroupAggGateCase) : unit =
    let { Prog = prog; Fn = fn; Plan = expectPlan; Code = expectCode; What = what } = row
    let lane = groupAggLaneOf llvm
    let (c0, o0, e0, oe0) = groupAggRun ctx dir prog (groupAggEnv llvm "0" true [])
    let (c1, o1, e1, oe1) = groupAggRun ctx dir prog (groupAggEnv llvm null true [])
    let p0 = groupAggPlanned ctx dir prog fn (groupAggEnv llvm "0" true [])
    let p1 = groupAggPlanned ctx dir prog fn (groupAggEnv llvm null true [])
    let planOk = if expectPlan = "applied" then p0 = "disabled" && p1 = "applied" else p1 = expectPlan
    let codeOk =
        match expectCode with
        | Some code -> (o0 + e0).Contains $"error[{code}]" && (o1 + e1).Contains $"error[{code}]" && not ((o1 + e1).Contains "error[BL9002]")
        | None -> true
    let exitOk = match row.Exit with ExitZero -> c1 = 0 | ExitNonZero -> c1 <> 0
    let ok = c0 = c1 && exitOk && o0 = o1 && e0 = e1 && groupAggRouteOk llvm oe0 && groupAggRouteOk llvm oe1 && planOk && codeOk
    let codeText = match expectCode with Some code -> $", code {code} in both gates" | None -> ""
    ctx.RecordCase $"cli: group aggregate ({lane}, {prog}) {what}: gate off == on (exit, stdout with raw bits, complete stderr), route {lane}, plan {expectPlan}{codeText}"
        ok ($"exit {c0}/{c1}; plan {p0}/{p1}; stdout same={o0 = o1}; stderr same={e0 = e1}; on: {o1.Trim()} {e1.Trim()}")

/// The gate-identity programs both lanes run, lane by lane in this order.
let private groupAggGateCases : GroupAggGateCase list =
    [ { Prog = "gpos"; Fn = "agg"; Plan = "applied"; Exit = ExitZero; Code = None; What = "random positional data, scalar fingerprint" }
      { Prog = "gdyn"; Fn = "agg"; Plan = "applied"; Exit = ExitZero; Code = None; What = "random dynamic data, scalar fingerprint" }
      { Prog = "gstates"; Fn = "st"; Plan = "applied"; Exit = ExitZero; Code = None; What = "every state per group (seeded 0.75 / -0.0, prodsum, count, 3a+b seeded; signed zeros; final-row singleton; empty group)" }
      { Prog = "gunseeded"; Fn = "un"; Plan = "applied"; Exit = ExitZero; Code = None; What = "the unseeded machine per group (Float64 and the ordered 3a+b Int64; signed zeros; final-row singleton)" }
      { Prog = "f066"; Fn = "agg"; Plan = "applied"; Exit = ExitNonZero; Code = Some "BL8003"; What = "complete failure: unseeded empty group, BL8003 at the peel" }
      { Prog = "f073"; Fn = "agg"; Plan = "applied"; Exit = ExitNonZero; Code = Some "BL8006"; What = "complete failure: positional key past the last group, BL8006 at the grouping" }
      { Prog = "f074"; Fn = "agg"; Plan = "applied"; Exit = ExitNonZero; Code = Some "BL8013"; What = "complete failure: an intervening BL8013 before the peel's BL8003" }
      { Prog = "wbodycount"; Fn = "counts"; Plan = "applied"; Exit = ExitNonZero; Code = Some "BL8013"; What = "a failing (stored) producer of a COUNT-only grouped array fails at its own statement" }
      { Prog = "wbodyunused"; Fn = "sums"; Plan = "applied"; Exit = ExitNonZero; Code = Some "BL8013"; What = "a failing (stored) producer of an UNUSED grouped array fails at its own statement" } ]

/// The gate-identity program only the C++ lane runs (after both lanes' rows).
let private groupAggGateCppCases : GroupAggGateCase list =
    [ { Prog = "gdynstates"; Fn = "st"; Plan = "applied"; Exit = ExitZero; Code = None; What = "every state per group, the dynamic regime (C++ only: the LLVM lane refuses a function's dynamic-extent ARRAY result; gdyn's dynamic scalar and gcancel run both lanes)" } ]

/// The deferred-producer forms decline, so both gates run the CSR;
/// the C++ lane, and the LLVM lane, which since W4B-B (gap G75)
/// evaluates the deferred module map privately in the function body
/// instead of refusing the read: the same BL8013, no fallback
let private groupAggDeferredProducers (ctx: CliSmokeContext) (dir: string) : unit =
    for (prog, fn) in [ ("wcount", "counts"); ("wunused", "sums") ] do
        let (c0, o0, e0, _) = groupAggRun ctx dir prog (groupAggEnv null "0" true [])
        let (c1, o1, e1, _) = groupAggRun ctx dir prog (groupAggEnv null null true [])
        let p1 = groupAggPlanned ctx dir prog fn (groupAggEnv null null true [])
        let (cl, oll, ell, ol) = groupAggRun ctx dir prog (groupAggEnv "1" null true [])
        // the abort's identity, as the LLVM differential reads it: the
        // first `error[...]` line and its `  --> file:line` location
        // `blade run` relays the program's stderr behind a `[stderr]: `
        // prefix, so the diagnostic is found by its `error[` token
        let firstDiag (s: string) =
            let ls = s.Replace("\r\n", "\n").Split('\n')
            match ls |> Array.tryFindIndex (fun l -> l.Contains "error[") with
            | Some i ->
                let d = ls[i].Substring(ls[i].IndexOf "error[")
                let loc = if i + 1 < ls.Length && ls[i + 1].TrimStart().StartsWith "-->" then ls[i + 1].Trim() else "<no location>"
                d + " | " + loc
            | None -> "<no diagnostic>"
        let dCpp = firstDiag (o1 + "\n" + e1)
        let dLl = firstDiag (oll + "\n" + ell)
        ctx.RecordCase $"cli: group aggregate ({prog}) a DEFERRED failing producer of a count-only / unused grouped array: declined, BL8013 in both gates (C++) and in the LLVM lane (routed there, the same first diagnostic, location and exit)"
            (p1 = "declined" && c0 <> 0 && c0 = c1 && e0 = e1 && o0 = o1 && dCpp.StartsWith "error[BL8013]"
             && groupAggRoutedLl ol && cl = c1 && dLl = dCpp)
            ($"plan {p1}; exit {c0}/{c1}; LLVM exit {cl}; C++ [{dCpp}]; LLVM [{dLl}]")

/// THE MIXED-TYPE FOLD (first look's finding 2; second look's HIGH):
/// a Float64-valued kernel folded into an Int64 accumulator. Base
/// split on it (the C++ lane BL9002, the LLVM lane rounding through
/// double: 9007199254740992, 9007199254740994 for 9007199254740993);
/// since R11 the lowering refuses it, BL3020 at one location, in both
/// lanes and both gates (nothing is emitted, so no route to check).
/// The group-aggregate type decline keeps its own fixture
/// (OptimizeTests decision_group_agg_declined_mixed_type_fold).
let private groupAggMixedTypeFold (ctx: CliSmokeContext) (dir: string) : unit =
    let firstDiagLoc (s: string) =
        let ls = s.Replace("\r\n", "\n").Split('\n')
        match ls |> Array.tryFindIndex (fun l -> l.Contains "error[") with
        | Some i ->
            let d = ls[i].Substring(ls[i].IndexOf "error[")
            let code = if d.Length >= 13 then d.Substring(0, 13) else d
            let loc = if i + 1 < ls.Length && ls[i + 1].TrimStart().StartsWith "-->" then ls[i + 1].Trim() else "<no location>"
            code + " | " + loc
        | None -> "<no diagnostic>"
    let wtypeRuns =
        [ for llvm in ([ null; "1" ]: (string | null) list) do
            for gate in ([ "0"; null ]: (string | null) list) do
                let (c, o, e, _) = groupAggRun ctx dir "wtype" (groupAggEnv llvm gate true [])
                yield (c, firstDiagLoc (o + "\n" + e)) ]
    let wtypeFirst = snd (List.head wtypeRuns)
    ctx.RecordCase "cli: group aggregate (wtype) a Float64-valued fold into an Int64 aggregate: refused BL3020 at one location in both lanes and both gates (R11)"
        (wtypeRuns |> List.forall (fun (c, d) -> c <> 0 && d = wtypeFirst)
         && wtypeFirst.StartsWith "error[BL3020]" && not (wtypeFirst.EndsWith "<no location>"))
        (wtypeRuns |> List.map (fun (c, d) -> $"exit {c}: {d}") |> String.concat "; ")

/// THE INLINE EFFECTFUL KEY PRODUCER (Codex second look at e6eadfa2,
/// BLOCKER): a top-level `group_keys` over an unforced inline map
/// whose kernel bumps a captured counter. Every lane evaluates the
/// producer once per CSR pass (pre-existing: calls = [6] over two
/// rows and three passes); the LLVM lane's C-core map route is taken
/// ONLY over a stored key pool, so this program keeps the linear scan
/// (an unknown key lands in bucket 0: sizes = [2, 0]) and never
/// numbers a group past the CSR it sized. The C++ lane refuses the
/// program (BL7004, pre-existing). Per lane, both gates, routed.
let private groupAggInlineKeyProducer (ctx: CliSmokeContext) (dir: string) : unit =
    File.WriteAllText(Path.Combine(dir, "winline.blade"),
        "type One = Idx<1>\ntype Two = Idx<2>\nlet mut calls: Array<Int64 like One> = [0]\nlet rows: Array<Int64 like Two> = [0, 0]\n"
        + "function next_key(c: mut Array<Int64 like One>, x: Int64) -> Int64 = {\n    c(0) = c(0) + 1\n    c(0)\n}\n"
        + "let gk = group_keys(method_for(rows) <@> lambda(x) -> next_key(calls, x))\nlet sizes = extents(gk)\n")
    for llvm in ([ null; "1" ]: (string | null) list) do
        let lane = groupAggLaneOf llvm
        let (c0, o0, e0, oe0) = groupAggRun ctx dir "winline" (groupAggEnv llvm "0" false [])
        let (c1, o1, e1, oe1) = groupAggRun ctx dir "winline" (groupAggEnv llvm null false [])
        let ok =
            if isNull llvm then
                c0 <> 0 && c1 <> 0 && (o0 + e0).Contains "error[BL7004]" && (o1 + e1).Contains "error[BL7004]" && o0 = o1 && e0 = e1
            else
                groupAggRoutedLl oe0 && groupAggRoutedLl oe1 && c0 = 0 && c1 = 0 && o0 = o1 && e0 = e1
                && o1.Contains "sizes = [2, 0]" && o1.Contains "calls = [6]"
        let expectText = if isNull llvm then "BL7004 in both gates (the C++ lane refuses it, pre-existing)" else "routed, exit 0, sizes = [2, 0], calls = [6] in both gates (the linear scan: no group past the CSR)"
        ctx.RecordCase $"cli: group keys ({lane}, winline) an inline writing key producer: {expectText}"
            ok ($"exit {c0}/{c1}; {o1.Trim()} {e1.Trim()}")

// THE GUARD LOCATION RULE (gap G76), ONE failure text in all three
// lanes: a runtime guard panic (BL8002 non-exhaustive match, BL8003
// empty fold, BL8006 key) raised in the body of a callable the
// program NAMED -- a function, a let-bound lambda -- is located at
// that name's recorded declaration, through a plain `let x = f(..)`
// and a destructuring `let (a, b) = f(..)` alike (the LLVM lane
// INLINES a tuple-returning call: it used to locate the guard at the
// caller's binding, which a destructuring let does not have, and
// print no `-->` line); a block-local one has no recorded
// declaration and is located nowhere in every lane; an anonymous
// lambda's guard takes its enclosing declaration. An operator panic
// (BL8013 / BL8014) names its own line. The frames are the
// functions the program called, innermost first: the scalar ragged
// peel runs its kernel body INLINED in every lane (no `lambda in s`
// frame -- the LLVM lane used to push one). Each fixture's COMPLETE
// failure lines (error, `-->`, every frame, in order) are pinned and
// must be IDENTICAL in the C++ lane, the LLVM lane and the
// interpreter (run in-process on the lowered file, its declaration
// table installed from the program), gate on and off (T3's planned
// grouping and peels), and with the A7c kept inline requested
// (BLADE_EPILOGUE_LEGS=1: a callee that may fail is never inlined,
// so its guard keeps the function's location). The ORDER: ord1 /
// ord2 swap a match guard and a division.
let private gkFn (ret: string) (tail: string) =
    "type Region = Idx<3>\ntype Row = Idx<5>\n"
    + $"function agg(k: Array<Region like Row>, v: Array<Int64 like Row>){ret} = {{\n"
    + "    let gk = group_keys(k)\n    let g = group_by(v, gk)\n"
    + "    let s = method_for(g) <@> lambda(r: Array<Int64 like RaggedIdx<_>>) -> reduce(r, (+), 0) |> compute\n"
    + $"    {tail}\n}}\n"
    + "let keys = method_for(range<Row>) <@> lambda(i) -> (Int64(i) * 2) % 5 |> compute\n"
    + "let vals: Array<Int64 like Row> = [1, 2, 3, 4, 5]\n"
let private peelFn (ret: string) (tail: string) =
    "type Region = Idx<3>\ntype Row = Idx<4>\n"
    + $"function agg(k: Array<Region like Row>, v: Array<Int64 like Row>){ret} = {{\n"
    + "    let gk = group_keys(k)\n    let g = group_by(v, gk)\n"
    + "    let s = method_for(g) <@> lambda(r: Array<Int64 like RaggedIdx<_>>) -> reduce(r, lambda(a, b) -> 3 * a + b) |> compute\n"
    + $"    {tail}\n}}\n"
    + "let keys: Array<Region like Row> = [0, 2, 0, 2]\nlet vals: Array<Int64 like Row> = [1, 2, 3, 4]\n"
let private matchFn (ret: string) (body: string) (tail: string) = $"function cls(i: Int64, d: Int64){ret} = {{\n{body}    {tail}\n}}\n"
let private mGuard = "    let m: Int64 = match i with\n        | 5 -> 1\n"
let private dGuard = "    let q = 10 / d\n"
let private castFn (ret: string) (tail: string) = $"function h(x: Float64){ret} = {{\n    let n = Int64(floor(x))\n    {tail}\n}}\nlet zz: Float64 = 0.0\n"
let private a7cSource =
    "type Ix = Idx<1003>\n"
    + "function inputs(m: Int64) -> Array<Float64 like Ix> = {\n    method_for(range<Ix>) <@> lambda(i) -> Float64(Int64(i) % m) |> compute\n}\n"
    + "function kernel(x: Array<Float64 like Ix>, y: Array<Float64 like Ix>, k: Int64) -> Float64 = {\n"
    + "    let y2 = method_for(zip(x, y)) <@> lambda(u, v) -> 2.0 * u + v |> compute\n"
    + "    let s = reduce(method_for(y2) <@> lambda(w) -> w * w, lambda(p, q) -> p + q, 0.0)\n"
    + "    let m: Int64 = match k with\n        | 5 -> 1\n"
    + "    s + Float64(m)\n}\n"
    + "let (checksum, input_checksum) = {\n    let x = inputs(7)\n    let y = inputs(5)\n"
    + "    (kernel(x, y, 4), reduce(x, (+)) + reduce(y, (+)))\n}\n"
let private blockFn (destructure: bool) =
    "let base = Int64([10, 20, 30])\nlet r = {\n    let k: Int64 = 0\n"
    + "    function cap(i: Int64) = {\n        let q = base(1) / (i - k)\n        let m: Int64 = match q with\n            | 5 -> 1\n"
    + (if destructure then "        (q, m)\n    }\n    let (u, v) = cap(5)\n    u + v\n}\n" else "        q + m\n    }\n    cap(5)\n}\n")
let private bl8006 = "error[BL8006]: index out of bounds: a group_keys key outside 0 .. 2"
let private bl8003 = "error[BL8003]: reduce: empty array, no reduction possible"
let private bl8002 = "error[BL8002]: Blade: non-exhaustive match"
let private bl8013 = "error[BL8013]: integer division by zero"
let private bl8014 = "error[BL8014]: float-to-integer conversion of NaN or an out-of-range value"

/// One guard-location fixture: the source (written as `<Fixture>.blade`), the
/// error line, the `-->` line number in its file (None = unlocated), the
/// frames innermost first, and extra environment for every run.
type private GuardLocCase =
    { Fixture: string
      Source: string
      ErrorLine: string
      Line: int option
      Frames: string list
      Extra: (string * string) list }

let private guardLocCase (fixture: string) (source: string) (error: string) (line: int option) (frames: string list) : GuardLocCase =
    { Fixture = fixture; Source = source; ErrorLine = error; Line = line; Frames = frames; Extra = [] }

let private guardLocCases : GuardLocCase list =
    [ guardLocCase "gloc_tuple" (gkFn "" "(s, 1)" + "let (s, one) = agg(keys, vals)\n") bl8006 (Some 3) [ "agg" ]
      guardLocCase "gloc_plain" (gkFn " -> Int64" "reduce(s, (+))" + "let t = agg(keys, vals)\n") bl8006 (Some 3) [ "agg" ]
      guardLocCase "eloc_tuple" (peelFn "" "(s, 1)" + "let (s, one) = agg(keys, vals)\n") bl8003 (Some 3) [ "agg" ]
      guardLocCase "eloc_plain" (peelFn " -> Int64" "reduce(s, (+))" + "let t = agg(keys, vals)\n") bl8003 (Some 3) [ "agg" ]
      guardLocCase "mloc_tuple" (matchFn "" mGuard "(m, m + 1)" + "let (a, b) = cls(4, 1)\n") bl8002 (Some 1) [ "cls" ]
      guardLocCase "mloc_plain" (matchFn " -> Int64" mGuard "m + 1" + "let a = cls(4, 1)\n") bl8002 (Some 1) [ "cls" ]
      guardLocCase "ord1" (matchFn "" (mGuard + dGuard) "(m, q)" + "let (a, b) = cls(4, 0)\n") bl8002 (Some 1) [ "cls" ]
      guardLocCase "ord2" (matchFn "" (dGuard + mGuard) "(m, q)" + "let (a, b) = cls(4, 0)\n") bl8013 (Some 2) [ "cls" ]
      guardLocCase "cast_tuple" (castFn "" "(n, n + 1)" + "let (a, b) = h(zz / zz)\n") bl8014 (Some 2) [ "h" ]
      guardLocCase "cast_plain" (castFn " -> Int64" "n + 1" + "let a = h(zz / zz)\n") bl8014 (Some 2) [ "h" ]
      guardLocCase "nested" (matchFn "" mGuard "(m, m)" + "function outer(i: Int64) -> Int64 = {\n    let (x, y) = cls(i, 1)\n    x + y\n}\nlet a = outer(4)\n") bl8002 (Some 1) [ "cls"; "outer" ]
      guardLocCase "lam_in_fn" "type R = Idx<3>\nfunction f(k: Int64) = {\n    let v = method_for(range<R>) <@> lambda(i) -> match Int64(i) + k with\n        | 5 -> Int64(1)\n    |> compute\n    (v, Int64(1))\n}\nlet (a, b) = f(1)\n" bl8002 (Some 2) [ "f" ]
      guardLocCase "let_lambda" "let k = lambda(i: Int64) -> match i with\n    | 5 -> Int64(1)\nlet base = Int64([10, 20, 30])\nlet a = k(base(0) - 6)\n" bl8002 (Some 1) [ "k" ]
      guardLocCase "block_tuple" (blockFn true) bl8002 None [ "cap" ]
      guardLocCase "block_plain" (blockFn false) bl8002 None [ "cap" ]
      // an anonymous kernel inside the block-local function has no place either (gap G983)
      guardLocCase "block_kernel" "type R = Idx<3>\nlet base = Int64([10, 20, 30])\nlet r = {\n    let k: Int64 = base(0) - 10\n    function cap(i: Int64) -> Int64 = {\n        let v = method_for(range<R>) <@> lambda(j) -> match Int64(j) + i + k with\n            | 5 -> Int64(1)\n        |> compute\n        reduce(v, (+))\n    }\n    cap(5)\n}\n" bl8002 None [ "cap" ]
      guardLocCase "a7c_default" a7cSource bl8002 (Some 5) [ "kernel" ]
      { guardLocCase "a7c_kept_inline" a7cSource bl8002 (Some 5) [ "kernel" ] with Extra = [ ("BLADE_EPILOGUE_LEGS", "1") ] }
      // W4B-D (the second Codex look of W4-3, NEW 4): a PROGRAM-WRITTEN
      // name that merely starts with `lambda` is a named callable, located
      // at its own declaration in every lane (the interpreter's
      // anonymous test used to be a prefix test)
      guardLocCase "lname_tuple" ((matchFn "" mGuard "(m, m + 1)").Replace("function cls(", "function lambda_guard(") + "let (a, b) = lambda_guard(4, 1)\n") bl8002 (Some 1) [ "lambda_guard" ]
      guardLocCase "lname_plain" ((matchFn " -> Int64" mGuard "m + 1").Replace("function cls(", "function lambda_guard(") + "let a = lambda_guard(4, 1)\n") bl8002 (Some 1) [ "lambda_guard" ]
      guardLocCase "lname_let" "let lambda_kernel = lambda(i: Int64) -> match i with\n    | 5 -> Int64(1)\nlet base = Int64([10, 20, 30])\nlet a = lambda_kernel(base(0) - 6)\n" bl8002 (Some 1) [ "lambda_kernel" ]
      // ...and a MULTI-MODULE program (NEW 3): a guard raised in an
      // IMPORTED function's body is located at that function's line in
      // ITS file (GuardLib.blade, written below) -- module qualification
      // copies the program record, and the declaration table travels in
      // it -- through a destructuring call, a plain call (BL8002) and a
      // ragged peel (BL8003)
      guardLocCase "mm_tuple" "import GuardLib\nlet (a, b) = GuardLib.classify(4)\n" bl8002 (Some 3) [ "classify" ]
      guardLocCase "mm_plain" "import GuardLib\nlet a = GuardLib.pick(4)\n" bl8002 (Some 8) [ "pick" ]
      guardLocCase "mm_peel" "import GuardLib\nlet keys: Array<GuardLib.Region like GuardLib.Row> = [0, 2, 0, 2]\nlet vals: Array<Int64 like GuardLib.Row> = [1, 2, 3, 4]\nlet t = GuardLib.agg(keys, vals)\n" bl8003 (Some 15) [ "agg" ]
      // an IMPORTED fold kernel folded in a `where repro` body runs its repro
      // TWIN (gap G80): the first failure, its location in the defining
      // module's file and the frames are the origin's
      guardLocCase "mm_fold" "import GuardLib\nlet w: Array<Int64 like Idx<3>> = [4, 0, 2]\nfunction folded() where repro -> Int64 = reduce(w, GuardLib.idiv, 100)\nlet s = folded()\n" bl8013 (Some 21) [ "idiv"; "folded" ]
      // ...and a GUARD in the twin, located at the ORIGIN's declaration (the
      // twin's span is copied from it after module qualification)
      // a guard in a NAMED fold kernel used OUTSIDE a repro body: the C++ lane
      // calls the function, so it is located at its declaration -- the LLVM
      // lane, which inlines the kernel, used to say the fold's line (W4B-D
      // found it; EmitLlvm.applyKernelFramed now takes the callee's declaration)
      guardLocCase "fk_local" "let w: Array<Int64 like Idx<3>> = [4, 0, 2]\nfunction gsel(a: Int64, b: Int64) -> Int64 = {\n    let m: Int64 = match b with\n        | 5 -> 1\n    a + m\n}\nfunction folded() -> Int64 = reduce(w, gsel, 100)\nlet s = folded()\n" bl8002 (Some 2) [ "gsel"; "folded" ]
      guardLocCase "mm_foldguard" "import GuardLib\nlet w: Array<Int64 like Idx<3>> = [4, 0, 2]\nfunction folded() where repro -> Int64 = reduce(w, GuardLib.gsel, 100)\nlet s = folded()\n" bl8002 (Some 22) [ "gsel"; "folded" ] ]

// the imported module of the mm_ cases; its line numbers are pinned above
let private guardLibSource =
    "module GuardLib\n\nfunction classify(i: Int64) = {\n    let m: Int64 = match i with\n        | 5 -> 1\n    (m, m + 1)\n}\n"
    + "function pick(i: Int64) -> Int64 = {\n    let m: Int64 = match i with\n        | 5 -> 1\n    m + 1\n}\n"
    + "type Region = Idx<3>\ntype Row = Idx<4>\n"
    + "function agg(k: Array<Region like Row>, v: Array<Int64 like Row>) -> Int64 = {\n"
    + "    let gk = group_keys(k)\n    let g = group_by(v, gk)\n"
    + "    let s = method_for(g) <@> lambda(r: Array<Int64 like RaggedIdx<_>>) -> reduce(r, lambda(a, b) -> 3 * a + b) |> compute\n"
    + "    reduce(s, (+))\n}\n"
    + "function idiv(a: Int64, b: Int64) -> Int64 = a / b\n"
    + "function gsel(a: Int64, b: Int64) -> Int64 = {\n    let m: Int64 = match b with\n        | 5 -> 1\n    a + m\n}\n"

/// A run's failure lines (error, `-->`, frames). The `-->` path names the file
/// as each lane was given it, so it is reduced to its file name.
let private guardLocFailureLines (text: string) : string list =
    text.Replace("\r\n", "\n").Split('\n')
    |> Array.map (fun l -> if l.StartsWith "[stderr]: " then l.Substring 10 else l)
    |> Array.filter (fun l -> l.StartsWith "error[" || l.StartsWith "  --> " || l.StartsWith "  at ")
    |> Array.map (fun l -> if l.StartsWith "  --> " then "  --> " + Path.GetFileName(l.Substring 6) else l)
    |> List.ofArray

/// One guard-location fixture (already written) through every compiled lane and
/// gate: (tag, failed on the right route, its failure lines) per run. Child
/// processes only, so the fixtures' runs go side by side.
let private groupAggGuardLaneLines (ctx: CliSmokeContext) (dir: string) (row: GuardLocCase) : (string * bool * string list) list =
    [ for llvm in ([ null; "1" ]: (string | null) list) do
        for gate in ([ null; "0" ]: (string | null) list) do
            let (c, o, e, oe) = groupAggRun ctx dir row.Fixture (groupAggEnv llvm gate false row.Extra)
            let tag = $"""{groupAggLaneOf llvm}, gate {(if isNull gate then "on" else "off")}"""
            yield (tag, c <> 0 && groupAggRouteOk llvm oe, guardLocFailureLines (o + "\n" + e)) ]

/// One guard-location fixture: its compiled lanes' lines and the interpreter's,
/// which runs here, in process and one at a time (it sets the fixture's extra
/// environment in THIS process).
let private groupAggGuardLocation (ctx: CliSmokeContext) (dir: string) (row: GuardLocCase) (laneLines: (string * bool * string list) list) : unit =
    let { Fixture = prog; Source = src; ErrorLine = errLine; Line = line; Frames = frames; Extra = extra } = row
    let locFileOf (prog: string) = if prog.StartsWith "mm_" then "GuardLib" else prog
    let wantLines =
        [ errLine ]
        @ (match line with Some n -> [ $"  --> {locFileOf prog}.blade:{n}" ] | None -> [])
        @ (frames |> List.map (fun f -> "  at " + f))
    let interpLines =
        let path = Path.Combine(dir, prog + ".blade")
        let guards = extra |> List.map (fun (k, v) -> let prior = Environment.GetEnvironmentVariable k in Environment.SetEnvironmentVariable(k, v); (k, prior))
        try
            match fst (Blade.Lowering.lowerFileDiag path src) with
            | Error _ -> ("interpreter", false, [ "<lowering failed>" ])
            | Ok (ir, _) ->
                // the program is run AFTER another program's lowering
                // replaced this flow's ambient declaration table, and in
                // ANOTHER flow (a Task, as the interpreter differential
                // runs it): the table it locates guards from is the one
                // the program carries (IRProgram.DeclSpans), never an
                // ambient one (the second Codex look of W4-3, NEW 3). The
                // optimizer's plan tables ARE ambient (one object per
                // lowering, K8): the program's own are read here, before
                // the decoy replaces them, and installed in the Task
                // (Runner.withLoweredPlans; decision 6, lead ruling L24)
                let plans = Blade.OptimizePlans.plans ()
                Blade.Lowering.lower "function decoy(i: Int64) -> Int64 = i + 1\nlet zz = decoy(1)\n" |> ignore
                let res =
                    System.Threading.Tasks.Task.Run(fun () ->
                        let r =
                            Blade.Tests.Runner.withLoweredPlans plans (fun () ->
                                Blade.Interp.Run.runProgram ir prog Blade.Interp.Value.defaultLimits)
                        // a plan table the interpreter ignored is a transport defect of this harness (L27)
                        Blade.Tests.Runner.requirePlanTransport r
                        r).Result
                ("interpreter", res.ExitCode <> 0, guardLocFailureLines res.Stderr)
        finally
            for (k, prior) in guards do Environment.SetEnvironmentVariable(k, prior)
    let all = laneLines @ [ interpLines ]
    let bad = all |> List.filter (fun (_, ran, ls) -> not ran || ls <> wantLines)
    let (_, _, firstLines) = all.Head
    ctx.RecordCase $"""cli: guard location ({prog}) G76: ONE failure text in C++ / LLVM (gate on and off) and the interpreter: [{String.concat " | " (wantLines |> List.map (fun l -> l.Trim()))}]"""
        bad.IsEmpty
        (match bad with
         | (tag, ran, ls) :: _ -> $"""{tag}: ran={ran}: {String.concat " | " ls}"""
         | [] -> String.concat " | " firstLines)

/// ...and the PLANNED paths those fixtures cross (the second Codex look
/// of W4-3, NEW 5): T3's aggregate-only grouping APPLIES to the
/// gk / peel fixtures with the gate on (so the planned guards are the
/// ones located) and is disabled with it off; the A7c fixture records
/// NO applied producer-input-leg plan in either arm -- its callee may
/// fail, so the call stays a call and its guard the function's. (mm_peel's
/// imported gg is NOT a T3 path: its key is a parameter whose call site is
/// in another module, which v1 does not audit -- the ordinary peel runs.)
let private groupAggGuardPlans (ctx: CliSmokeContext) (dir: string) : unit =
    for prog in [ "gloc_tuple"; "gloc_plain"; "eloc_tuple"; "eloc_plain" ] do
        let fn = "agg"
        let on = groupAggPlanned ctx dir prog fn (groupAggEnv null null false [])
        let off = groupAggPlanned ctx dir prog fn (groupAggEnv null "0" false [])
        ctx.RecordCase $"cli: guard location ({prog}) G76: T3's grouping is the planned path -- applied with the gate on, disabled off"
            (on = "applied" && off = "disabled") $"on: {on}; off: {off}"
    // A7c: the plan RUNS (exit 0) and says what it did with the region --
    // the sibling pass joins the two INPUT folds (`reduce(x, (+)) +
    // reduce(y, (+))`, applied, 2 folds) WITHOUT inlining `kernel` (a
    // callee that may fail is not inlined, so there is no producer for
    // A7c's legs to ride and no `[epilogue-legs v1]` record at all) --
    // and no producer-input-leg plan is applied, in either arm
    for (prog, extra) in [ ("a7c_default", []); ("a7c_kept_inline", [ ("BLADE_EPILOGUE_LEGS", "1") ]) ] do
        let (code, o, e) = ctx.SpawnWith (groupAggEnv null null false extra) dir [ "plan"; $"{prog}.blade" ]
        let ls = (o + e).Replace("\r\n", "\n").Split('\n')
        let sibling = ls |> Array.filter (fun l -> l.Contains "[sibling-folds v1]" && l.Contains ": applied [2 folds over ")
        let legs = ls |> Array.filter (fun l -> l.Contains "[epilogue-legs v1]")
        let applied = legs |> Array.filter (fun l -> l.Contains ": applied [")
        let ok = code = 0 && sibling.Length = 1 && Array.isEmpty applied
        ctx.RecordCase $"cli: guard location ({prog}) G76: the plan runs, joins the two input folds without inlining the failing callee, and applies no producer-input-leg plan"
            ok
            $"plan exit {code}; sibling joins applied: {sibling.Length}; epilogue-legs records {legs.Length}, applied {applied.Length}"

/// One arm of the cancellation fixture: its gate and FP regime, the value
/// each lane must print (with its bits) and the plan it must record.
type private CancelArm =
    { Arm: string
      Gate: string | null
      Repro: bool
      WantCpp: string
      WantLlvm: string
      Plan: string }

// prodsum(s, s) with s = (the 1e16 group's sum, 1.0): the chain
// gives 2 for the first group (5.0 in all); today's C++ K-lane
// form gives 0 (1.0); the LLVM lane's flagged recurrence gives 2.
let private cancelFive = "checksum = 5.0 #4014000000000000"
/// The C++ lane's value with the gate off in a default build: the CSR form reorders the
/// licensed sum, so this is the value of ONE reordering, not a contract. It was 1.0 until
/// the fold took 32 chains (perf review, lane b2, 6e910f4a) and is 2.0 since.
let private cancelTwo = "checksum = 2.0 #4000000000000000"

let private cancelArms : CancelArm list =
    [ { Arm = "strict, gate on"; Gate = null; Repro = true; WantCpp = cancelFive; WantLlvm = cancelFive; Plan = "applied" }
      { Arm = "strict, gate off"; Gate = "0"; Repro = true; WantCpp = cancelFive; WantLlvm = cancelFive; Plan = "disabled" }
      { Arm = "default build, gate on"; Gate = null; Repro = false; WantCpp = cancelFive; WantLlvm = cancelFive; Plan = "applied" }
      { Arm = "default build, gate off"; Gate = "0"; Repro = false; WantCpp = cancelTwo; WantLlvm = cancelFive; Plan = "disabled" } ]

/// THE CANCELLATION FIXTURE, every arm (review finding 6): exit 0,
/// the route, and the exact expected value with its bits.
let private groupAggCancellation (ctx: CliSmokeContext) (dir: string) (llvm: string | null) (arm: CancelArm) : unit =
    let lane = groupAggLaneOf llvm
    let env = groupAggEnv llvm arm.Gate arm.Repro []
    let want = if isNull llvm then arm.WantCpp else arm.WantLlvm
    let wantPlan = arm.Plan
    let (c, o, _, oe) = groupAggRun ctx dir "gcancel" env
    let p = groupAggPlanned ctx dir "gcancel" "agg" env
    let got = o.Replace("\r\n", "\n").Split('\n') |> Array.tryFind (fun l -> l.StartsWith "checksum = ")
    ctx.RecordCase $"cli: group aggregate ({lane}) cancellation fixture [1e16, -1e16, 1, 0, 0, 0, 0, 0, 1], {arm.Arm}: exit 0, route {lane}, plan {wantPlan}, value {want}"
        (c = 0 && groupAggRouteOk llvm oe && p = wantPlan && got = Some want)
        ($"exit {c}; plan {p}; got {got}")

let private cliSmokeGroupAggregate (ctx: CliSmokeContext) : unit =
    let { Record = record; RecordCase = recordCase; SelfExe = selfExe } = ctx
    // --- AGGREGATE-ONLY GROUPING (Blade.Optimize.planGroupAggregate, round 3 W3-1, gap G71) ---
    // (1) The key -> group map (blade_member.h, the C core both lanes run):
    // `groupAggGkmapDriver`. (2) Run time: gate
    // off vs on, per lane, comparing the COMPLETE output (exit status, stdout
    // with every Float64's raw bits through BLADE_PRINT_BITS, the complete
    // stderr of an abort) with the route and the plan asserted -- every state
    // machine, signed zeros, a final-row singleton, nonzero seeds, the ordered
    // 3a+b fold, an empty group, the three failure orders (066 / 073 / 074),
    // the review's failing count-only / unused producers and its mixed-type
    // fold; and every arm of the CANCELLATION fixture with its exact expected
    // value (the pass keeps the written order in every build: gap G71).
    if not capabilities.Value.HasGpp || selfExe.IsNone then
        record "group aggregate: the C core and the knob at run time" TH.Skip "requires g++ and the Blade executable"
    else
        let dir = Path.Combine(Path.GetTempPath(), "blade_cli_gagg_" + Guid.NewGuid().ToString("N"))
        Directory.CreateDirectory dir |> ignore
        try
            Blade.CodeGen.deployRuntimeHeaders dir
            let drv = Path.Combine(dir, "gkmap_core.cpp")
            File.WriteAllText(drv, groupAggGkmapDriver)
            (match Build.compileCpp drv dir with
             | Error e -> recordCase "group aggregate: the key -> group map (blade_member.h) driver" false (BuildFailure.text e)
             | Ok exe ->
                 match runExecutable exe with
                 | Error e -> recordCase "group aggregate: the key -> group map (blade_member.h) driver" false (BuildFailure.text e)
                 | Ok (code, out) ->
                     let summary = out.Replace("\r\n", "\n").Split('\n') |> Array.tryFind (fun l -> l.StartsWith "GKMAP CORE:") |> Option.defaultValue out
                     recordCase "group aggregate: the key -> group map numbers groups by first occurrence, zeroes new records, keeps records across growth, reports every allocation failure and frees everything"
                         (code = 0 && summary.EndsWith " 12 failures reported, 0 bad") summary)
            // (2) RUN TIME. Every comparison below is of the COMPLETE output
            // -- stdout with BLADE_PRINT_BITS=1 (each Float64 followed by its
            // raw IEEE-754 bits, so the comparison is of bits, not of printed
            // digits), the exit status, and the full stderr for an abort --
            // between the gate OFF (`BLADE_GROUP_AGG=0`) and ON, per lane, with
            // the route asserted (the LLVM runs must take the `.ll` lane) and
            // the plan asserted applied (gate on) / disabled (gate off) by
            // `blade plan`, in the identity regime (BLADE_FP_REPRO=1
            // BLADE_FP_CONTRACT=off) unless named otherwise.
            for (file, text) in groupAggFixtures do File.WriteAllText(Path.Combine(dir, file), text)
            File.WriteAllText(Path.Combine(dir, "GuardLib.blade"), guardLibSource)
            for row in guardLocCases do File.WriteAllText(Path.Combine(dir, row.Fixture + ".blade"), row.Source)
            let lanes : (string | null) list = [ null; "1" ]
            cliParallelCases ctx
                [ for llvm in lanes do
                    for row in groupAggGateCases -> fun ctx -> groupAggGateIdentity ctx dir llvm row
                  for row in groupAggGateCppCases -> fun ctx -> groupAggGateIdentity ctx dir null row
                  yield fun ctx -> groupAggDeferredProducers ctx dir
                  yield fun ctx -> groupAggMixedTypeFold ctx dir
                  yield fun ctx -> groupAggInlineKeyProducer ctx dir ]
            let laneLines = guardLocCases |> List.map (fun row () -> groupAggGuardLaneLines ctx dir row) |> cliParallel
            for (row, lines) in List.zip guardLocCases laneLines do groupAggGuardLocation ctx dir row lines
            cliParallelCases ctx
                [ yield fun ctx -> groupAggGuardPlans ctx dir
                  for llvm in lanes do
                    for arm in cancelArms -> fun ctx -> groupAggCancellation ctx dir llvm arm ]
        finally
            try Directory.Delete(dir, true) with _ -> ()

let private cliSmokeMembershipHoist (ctx: CliSmokeContext) : unit =
    let { Record = record; RecordCase = recordCase; SpawnWith = spawnWith; SelfExe = selfExe } = ctx
    // --- MEMBERSHIP HOISTING (Blade.Optimize.planMembershipHoist, round 3 B-T1) ---
    // (1) The C core itself (blade_member.h, the one text both lanes run): a
    // g++-built driver builds 220 sets -- empty, tiny, at the linear
    // crossover, dense, near the bitmap density bound, wide random 64-bit,
    // Int64 extremes, heavy duplicates -- under each of the four chooser
    // settings, checks every probe (each key, its +/-1 neighbours, the
    // extremes, random keys) against the naive scan and that every free
    // releases every allocation, and prints the representation each build
    // chose, which must be Optimize.memberChooseRep's PREFERRED answer (the
    // plan record's restatement of the chooser) since every allocation
    // succeeds. Then DETERMINISTIC ALLOCATOR-FAILURE INJECTION through the
    // header's allocation hooks (Codex diff review of W2-1, finding 3): the
    // bitmap's words failing (-> hash), then also the hash keys or its
    // occupancy failing (-> linear), a hash-preferred set's keys or occupancy
    // failing (-> linear): each answers the naive booleans, leaves nothing
    // allocated after its free (a half-made table freed at once), and REPORTS
    // the route -- preferred, actual and why -- in the struct and through
    // `blade_member_note_i64`'s stderr line (BLADE_MEMBER_VERBOSE=1). (2) One
    // program with a host of each shape, run in BOTH lanes under the knob
    // unset, off and forced linear / bitmap / hash: every run prints the same
    // output AND, under BLADE_MEMBER_VERBOSE=1, each lane's builds report
    // exactly the expected hosts and representations (none at all with the
    // knob off) -- a route assertion, not only a value one. (3) `blade plan`
    // names each forced representation.
    if not capabilities.Value.HasGpp || selfExe.IsNone then
        record "member hoist: the C core and the knob at run time" TH.Skip "requires g++ and the Blade executable"
    else
        let dir = Path.Combine(Path.GetTempPath(), "blade_cli_member_" + Guid.NewGuid().ToString("N"))
        Directory.CreateDirectory dir |> ignore
        try
            Blade.CodeGen.deployRuntimeHeaders dir
            let driver =
                String.concat "\n"
                    [ "#include <cstdio>"
                      "#include <cstdint>"
                      "#include <cstdlib>"
                      "#include <vector>"
                      "// the header's allocation hooks: bit k of g_fail fails the k-th allocation of a build"
                      "static unsigned long long g_fail = 0;"
                      "static int g_ord = 0, g_live = 0;"
                      "static void* t_malloc(size_t n) { int k = g_ord++; if (k < 64 && ((g_fail >> k) & 1ull)) return nullptr; void* p = std::malloc(n); if (p) g_live++; return p; }"
                      "static void* t_calloc(size_t n, size_t s) { int k = g_ord++; if (k < 64 && ((g_fail >> k) & 1ull)) return nullptr; void* p = std::calloc(n, s); if (p) g_live++; return p; }"
                      "static void t_free(void* p) { if (p) { g_live--; std::free(p); } }"
                      "#define BLADE_MEMBER_MALLOC(b) t_malloc(b)"
                      "#define BLADE_MEMBER_CALLOC(n, s) t_calloc((n), (s))"
                      "#define BLADE_MEMBER_FREE(p) t_free(p)"
                      "#include \"blade_member.h\""
                      "static uint64_t s_ = 0x2545F4914F6CDD1Dull;"
                      "static uint64_t nx() { s_ ^= s_ << 13; s_ ^= s_ >> 7; s_ ^= s_ << 17; return s_; }"
                      "static int64_t wrapAdd(int64_t a, int64_t b) { return (int64_t)((uint64_t)a + (uint64_t)b); }"
                      "static long probe_all(const blade_member_i64& t, const std::vector<int64_t>& v, const std::vector<int64_t>& ps) {"
                      "    long bad = 0;"
                      "    for (size_t q = 0; q < ps.size(); q++) {"
                      "        int naive = 0;"
                      "        for (size_t i = 0; i < v.size(); i++) if (v[i] == ps[q]) { naive = 1; break; }"
                      "        if (blade_member_test_i64(&t, ps[q]) != naive) bad++;"
                      "    }"
                      "    return bad;"
                      "}"
                      "static std::vector<int64_t> probes_of(const std::vector<int64_t>& v) {"
                      "    const int64_t ex[] = {INT64_MIN, INT64_MAX, 0, -1, 1, INT64_MIN + 1, INT64_MAX - 1};"
                      "    std::vector<int64_t> ps;"
                      "    for (size_t i = 0; i < v.size(); i++) { ps.push_back(v[i]); ps.push_back(wrapAdd(v[i], 1)); ps.push_back(wrapAdd(v[i], -1)); }"
                      "    for (int k = 0; k < 7; k++) ps.push_back(ex[k]);"
                      "    for (int k = 0; k < 64; k++) ps.push_back((int64_t)nx());"
                      "    return ps;"
                      "}"
                      "int main() {"
                      "    const int sizes[] = {0, 1, 2, 15, 16, 17, 63, 64, 65, 211, 1009};"
                      "    const int64_t ex[] = {INT64_MIN, INT64_MAX, 0, -1, 1, INT64_MIN + 1, INT64_MAX - 1};"
                      "    long cases = 0, probes = 0, bad = 0;"
                      "    for (int shape = 0; shape < 5; shape++)"
                      "    for (int si = 0; si < 11; si++) {"
                      "        const int m = sizes[si];"
                      "        std::vector<int64_t> v((size_t)m);"
                      "        for (int i = 0; i < m; i++) {"
                      "            uint64_t r = nx();"
                      "            if (shape == 0) v[i] = (int64_t)(r % 101) - 50;"
                      "            else if (shape == 1) v[i] = (int64_t)(r % (uint64_t)(64 * (m + 1))) - 1000;"
                      "            else if (shape == 2) v[i] = (int64_t)r;"
                      "            else if (shape == 3) v[i] = ex[r % 7];"
                      "            else v[i] = (int64_t)(r % 3) * 1000003;"
                      "        }"
                      "        int64_t lo = 0, hi = 0;"
                      "        for (int i = 0; i < m; i++) { if (i == 0 || v[i] < lo) lo = v[i]; if (i == 0 || v[i] > hi) hi = v[i]; }"
                      "        std::vector<int64_t> ps = probes_of(v);"
                      "        for (int forced = 0; forced <= 3; forced++) {"
                      "            blade_member_i64 t;"
                      "            g_fail = 0; g_ord = 0;"
                      "            blade_member_build_i64(&t, m ? v.data() : nullptr, (int64_t)m, forced);"
                      "            std::printf(\"K %d %d %d %lld %lld %d %d\\n\", m, forced, t.kind, (long long)lo, (long long)hi, t.preferred, t.fallback);"
                      "            long b = probe_all(t, v, ps);"
                      "            probes += (long)ps.size();"
                      "            if (b) { bad += b; std::printf(\"BAD m=%d forced=%d kind=%d: %ld probes\\n\", m, forced, t.kind, b); }"
                      "            blade_member_free_i64(&t);"
                      "            if (t.kind != BLADE_MEMBER_NONE) { bad++; std::printf(\"BAD free did not reset\\n\"); }"
                      "            if (g_live != 0) { bad++; std::printf(\"BAD leak m=%d forced=%d live=%d\\n\", m, forced, g_live); g_live = 0; }"
                      "            cases++;"
                      "        }"
                      "    }"
                      "    std::printf(\"MEMBER CORE: %ld builds, %ld probes, %ld bad\\n\", cases, probes, bad);"
                      "    // ---- allocator-failure injection ----"
                      "#if defined(_WIN32)"
                      "    _putenv(\"BLADE_MEMBER_VERBOSE=1\");"
                      "#else"
                      "    setenv(\"BLADE_MEMBER_VERBOSE\", \"1\", 1);"
                      "#endif"
                      "    std::vector<int64_t> dense, wide;"
                      "    for (int i = 0; i < 17; i++) dense.push_back((int64_t)(i * 3) - 7);       // bitmap-preferred (span 49)"
                      "    for (int i = 0; i < 40; i++) wide.push_back((int64_t)(nx() | 1ull));      // hash-preferred (a wide span)"
                      "    struct F { const char* id; const std::vector<int64_t>* v; unsigned long long fail; };"
                      "    const F fs[] = { {\"F1\", &dense, 1ull}, {\"F2\", &dense, 3ull}, {\"F3\", &dense, 5ull},"
                      "                     {\"F4\", &wide, 1ull}, {\"F5\", &wide, 2ull}, {\"F6\", &wide, 0ull} };"
                      "    for (const F& c : fs) {"
                      "        std::vector<int64_t> ps = probes_of(*c.v);"
                      "        blade_member_i64 t;"
                      "        g_live = 0; g_ord = 0; g_fail = c.fail;"
                      "        blade_member_build_i64(&t, c.v->data(), (int64_t)c.v->size(), 0);"
                      "        int liveBuild = g_live;"
                      "        blade_member_note_i64(&t, c.id, \"s\");"
                      "        long b = probe_all(t, *c.v, ps);"
                      "        int pref = t.preferred, kind = t.kind, fb = t.fallback;"
                      "        blade_member_free_i64(&t);"
                      "        std::printf(\"F %s %d %d %d %d %d %ld\\n\", c.id, pref, kind, fb, liveBuild, g_live, b);"
                      "    }"
                      "    return bad == 0 ? 0 : 1;"
                      "}"
                      "" ]
            let drv = Path.Combine(dir, "member_core.cpp")
            File.WriteAllText(drv, driver)
            (match Build.compileCpp drv dir with
             | Error e -> recordCase "member hoist: the C core (blade_member.h) driver" false (BuildFailure.text e)
             | Ok exe ->
                 match runExecutable exe with
                 | Error e -> recordCase "member hoist: the C core (blade_member.h) driver" false (BuildFailure.text e)
                 | Ok (code, out) ->
                     let lines = out.Replace("\r\n", "\n").Split('\n')
                     let kinds =
                         lines |> Array.choose (fun l ->
                             let p = l.Split(' ')
                             if p.Length = 8 && p[0] = "K" then
                                 Some (int64 (p[1]), int (p[2]), int (p[3]), int64 (p[4]), int64 (p[5]), int (p[6]), int (p[7]))
                             else None)
                     let disagree =
                         kinds |> Array.filter (fun (m, forced, kind, lo, hi, pref, fb) ->
                             let want = Blade.Optimize.memberChooseRep m lo hi forced
                             want <> kind || want <> pref || fb <> 0)
                     let used = kinds |> Array.map (fun (_, _, k, _, _, _, _) -> k) |> Set.ofArray
                     let summary = lines |> Array.tryFind (fun l -> l.StartsWith "MEMBER CORE:") |> Option.defaultValue "(no summary)"
                     recordCase "member hoist: the C core (blade_member.h): every probe of every representation is integer == against every cell, every free releases every allocation"
                         (code = 0 && summary.EndsWith " 0 bad" && kinds.Length = 220) summary
                     recordCase "member hoist: the C core's chooser is Optimize.memberChooseRep's PREFERRED representation (the plan record's restatement), case for case, and with every allocation made the actual one is it"
                         // G185 (b), round 4 wave 6: 1 <= M <= 16 under the chooser is 0 = none (nothing built, the as-written scan)
                         (kinds.Length = 220 && disagree.Length = 0 && used = set [ 0; 1; 2; 3 ])
                         ($"{disagree.Length} disagreements of {kinds.Length}; representations seen: {used}")
                     // (id, preferred, actual, fallback bits, live after build, report text)
                     let wantF =
                         [ ("F1", 2, 3, 1, 2, "preferred bitmap, actual hash -- the bitmap's words could not be allocated")
                           ("F2", 2, 1, 3, 0, "preferred bitmap, actual linear -- the bitmap's words, then the hash table, could not be allocated")
                           ("F3", 2, 1, 3, 0, "preferred bitmap, actual linear -- the bitmap's words, then the hash table, could not be allocated")
                           ("F4", 3, 1, 2, 0, "preferred hash, actual linear -- the hash table could not be allocated")
                           ("F5", 3, 1, 2, 0, "preferred hash, actual linear -- the hash table could not be allocated")
                           ("F6", 3, 3, 0, 2, "preferred hash, actual hash") ]
                     for (id, pref, kind, fb, liveB, report) in wantF do
                         let got =
                             lines |> Array.tryPick (fun l ->
                                 let p = l.Split(' ')
                                 if p.Length = 8 && p[0] = "F" && p[1] = id then Some (int (p[2]), int (p[3]), int (p[4]), int (p[5]), int (p[6]), int64 (p[7])) else None)
                         let reported =
                             lines |> Array.exists (fun l ->
                                 let t = l.Replace("[stderr]: ", "")
                                 t.StartsWith $"[member] {id}: set s, M " && t.TrimEnd().EndsWith report)
                         recordCase $"member hoist: allocator-failure injection {id}: preferred {pref} -> actual {kind} (fallback {fb}), the naive booleans, nothing left allocated after free, the route reported"
                             (got = Some (pref, kind, fb, liveB, 0, 0L) && reported) ($"saw {got}; report found {reported}"))
            // (2) one program, a host of each shape, both lanes, every setting
            let prog =
                String.concat "\n"
                    [ "type Row = Idx<11>"
                      "type Ev = Idx<37>"
                      "type Big = Idx<211>"
                      "let customer: Array<Int64 like Row> = [3, 1, 3, 2, 1, 4, 3, 9, -5, 0, -5]"
                      "let small = Int64([3, 3, 1, -5])"
                      "let evens = Int64([0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 44, 46, 58, 60])"
                      "let wide = [9223372036854775807, -9223372036854775807 - 1, 0, -1, 1, 1000000007, -1000000007, 4611686018427387904, -4611686018427387904, 123456789012345, -98765432109876, 77, -77, 1 - 9223372036854775807, 9223372036854775806, 5, 5, 0]"
                      "let none = compound(customer, mask(customer, lambda(v) -> v > 100))"
                      "let picked = compound(customer, mask(customer, lambda(v) -> v % 3 == 0))"
                      "let k_small = mask(customer, lambda(c) -> contains(small, c))"
                      "let k_even = mask(customer, lambda(c) -> contains(evens, c + 1))"
                      "let k_wide = mask(customer, lambda(c) -> contains(wide, c * 1000000007))"
                      "let k_none = mask(customer, lambda(c) -> contains(none, c))"
                      "let k_pick = mask(customer, lambda(c) -> !contains(picked, c))"
                      "let elig = method_for(range<Ev>) <@> lambda(e) -> (Int64(e) - 18) * 1000003 |> compute"
                      "let cust = method_for(range<Big>) <@> lambda(i) -> ((Int64(i) * 7) % 61 - 30) * 1000003 |> compute"
                      "let flags = method_for(cust) <@> lambda(c) where omp -> contains(elig, c) |> compute"
                      "let fp = reduce(method_for(range<Big>) <@> lambda(i) -> if flags(i) then Int64(i) * 31 else 1, (+), 7)"
                      "" ]
            File.WriteAllText(Path.Combine(dir, "hosts.blade"), prog)
            // the printed VALUES only: `blade run` relays the program's stderr after
            // its stdout (`[stderr]: ...`), where the build reports go
            let strip (o: string) =
                o.Replace("\r\n", "\n").Split('\n')
                |> Array.filter (fun l -> not (l.Contains " completed in ") && l.Trim() <> "" && not (l.StartsWith "[stderr]") && not (l.StartsWith "[member] "))
                |> String.concat "\n"
            let memberReports (o: string) (e: string) =
                (o + "\n" + e).Replace("\r\n", "\n").Split('\n')
                |> Array.map (fun l -> if l.StartsWith "[stderr]: " then l.Substring 10 else l)
                |> Array.filter (fun l -> l.StartsWith "[member] ")
                |> List.ofArray
            // each setting's EXPECTED builds: host -> the representation it
            // prefers and builds (every allocation succeeds here); the knob
            // off builds nothing. G185 (b), round 4 wave 6: under the chooser
            // the LITERAL 4-key `small` is not hoisted (no build, no report),
            // the run-time 5-key `picked` builds `none` (the as-written scan),
            // and `elig` (span 36,000,109 within the 2^26-bit cap) is a bitmap
            let hosts = [ "k_small"; "k_even"; "k_wide"; "k_none"; "k_pick"; "flags" ]
            let expectedReps (s: string | null) : (string * string) list option =
                let all reps = Some (List.zip hosts reps)
                match s with
                | null -> Some [ ("k_even", "bitmap"); ("k_wide", "hash"); ("k_none", "linear"); ("k_pick", "none"); ("flags", "bitmap") ]
                | "linear" -> all [ "linear"; "linear"; "linear"; "linear"; "linear"; "linear" ]
                | "bitmap" -> all [ "bitmap"; "bitmap"; "hash"; "linear"; "bitmap"; "bitmap" ]
                | "hash" -> all [ "hash"; "hash"; "hash"; "linear"; "hash"; "hash" ]
                | _ -> None
            let settings : (string | null) list = [ null; "0"; "linear"; "bitmap"; "hash" ]
            let runs =
                [ for llvm in ([ null; "1" ]: (string | null) list) do
                    for s in settings do
                        let env : (string * (string | null)) list = [ ("BLADE_BLAS", "off"); ("BLADE_LLVM", llvm); ("BLADE_MEMBER_HOIST", s); ("BLADE_MEMBER_VERBOSE", "1") ]
                        let (c, o, e) = spawnWith env dir [ "run"; "hosts.blade"; "--verbose" ]
                        let lane = if isNull llvm then "C++" else "LLVM"
                        let laneOk = isNull llvm || e.Contains ".ll"
                        let reports = memberReports o e
                        let routeOk =
                            match expectedReps s with
                            | None -> reports.IsEmpty
                            | Some reps ->
                                reports.Length = reps.Length
                                && reps |> List.forall (fun (h, r) ->
                                        reports |> List.exists (fun l -> l.StartsWith $"[member] {h}: " && l.EndsWith $"preferred {r}, actual {r}"))
                        yield (lane, (match s with null -> "unset" | s -> s), c, strip o, laneOk, routeOk, reports.Length) ]
            let (_, _, c0, o0, _, _, _) = List.head runs
            let agree = runs |> List.forall (fun (_, _, c, o, laneOk, _, _) -> c = 0 && laneOk && o = o0)
            let routes = runs |> List.forall (fun (_, _, _, _, _, routeOk, _) -> routeOk)
            let shown =
                runs |> List.map (fun (l, s, c, o, laneOk, routeOk, n) ->
                    let verdict = if o = o0 then "same" else "DIFFERS"
                    $"{l}/{s}: exit {c}, lane {laneOk}, {verdict}, {n} build report(s), route {routeOk}") |> String.concat "; "
            recordCase "member hoist: both lanes, knob unset / 0 / linear / bitmap / hash -- every run prints the same output"
                (c0 = 0 && agree && o0.Contains "k_small = [true, true, true, false, true, false, true, false, true, false, true]") shown
            recordCase "member hoist: both lanes report every expected build (host, preferred = actual representation) under each setting, and none with the knob off"
                routes shown
            // (2b) ALIAS CHAINS (Codex diff review of W2-1, finding 2), gate on
            // and off, both lanes: a one- and a two-hop alias of a DEFERRED map
            // build nothing (no report: never a build ahead of the map's
            // materialization; the LLVM lane stores the alias class at its
            // forcing event, gap G60, and runs it itself), a two-hop alias
            // of a literal builds exactly one structure with the gate on and
            // none with it off; every run prints the same values.
            File.WriteAllText(Path.Combine(dir, "alias_deferred.blade"),
                String.concat "\n"
                    [ "type Three = Idx<3>"
                      "type Row = Idx<5>"
                      "let src: Array<Int64 like Row> = [1, 4, 3, 9, 2]"
                      "let lazy = method_for(range<Three>) <@> lambda(i) -> Int64(i) + 1"
                      "let B = lazy"
                      "let C = B"
                      "let flags_b = method_for(src) <@> lambda(v) -> contains(B, v) |> compute"
                      "let flags_c = method_for(src) <@> lambda(v) -> contains(C, v) |> compute"
                      "" ])
            File.WriteAllText(Path.Combine(dir, "alias_stored.blade"),
                String.concat "\n"
                    [ "type Row = Idx<5>"
                      "let src: Array<Int64 like Row> = [1, 4, 3, 9, 2]"
                      "let stored = Int64([4, 9, 7, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33])"
                      "let S1 = stored"
                      "let S2 = S1"
                      "let flags_s = method_for(src) <@> lambda(v) -> contains(S2, v) |> compute"
                      "" ])
            for (prog, onReports) in [ ("alias_deferred", 0); ("alias_stored", 1) ] do
                let aliasRuns =
                    [ for llvm in ([ null; "1" ]: (string | null) list) do
                        for gate in ([ null; "0" ]: (string | null) list) do
                            let env : (string * (string | null)) list = [ ("BLADE_BLAS", "off"); ("BLADE_LLVM", llvm); ("BLADE_MEMBER_HOIST", gate); ("BLADE_MEMBER_VERBOSE", "1") ]
                            let (c, o, e) = spawnWith env dir [ "run"; $"{prog}.blade"; "--verbose" ]
                            let reports = (memberReports o e).Length
                            let want = if isNull gate then onReports else 0
                            // the LLVM lane runs both chains itself: since W4-1 (gap G60) a
                            // force of a deferred alias class stores ONE pool for every
                            // member, so the deferred chain's contains reads stored cells
                            // there too (it used to refuse an unstored set and fall back)
                            let laneOk =
                                if isNull llvm then true
                                else e.Contains ".ll"
                            let lane = if isNull llvm then "C++" else "LLVM"
                            let g = if isNull gate then "on" else "off"
                            yield ($"{lane}/{g}", c, strip o, reports = want && laneOk, reports) ]
                let (_, ca, oa, _, _) = List.head aliasRuns
                let okAll = aliasRuns |> List.forall (fun (_, c, o, r, _) -> c = 0 && o = oa && r)
                let shownA = aliasRuns |> List.map (fun (k, c, _, r, n) -> $"{k}: exit {c}, {n} report(s), route {r}") |> String.concat "; "
                recordCase $"member hoist: {prog} -- gate on / off, both lanes: the same values, {onReports} build(s) with the gate on, none off"
                    (ca = 0 && okAll) shownA
            // (3) the plan names each forced representation
            for (knob, rep) in [ ("linear", "linear"); ("bitmap", "bitmap"); ("hash", "hash") ] do
                let (c, o, _) = spawnWith [ ("BLADE_MEMBER_HOIST", knob) ] dir [ "plan"; "hosts.blade" ]
                recordCase $"member hoist: `plan` under BLADE_MEMBER_HOIST={knob} names the forced (preferred) representation"
                    (c = 0 && o.Contains "[member-hoist v1] k_even" && o.Contains $"preferred representation: {rep} (span 61, M 20) -- forced by BLADE_MEMBER_HOIST={knob}") ""
        finally
            try Directory.Delete(dir, true) with _ -> ()

let private cliSmokeHashJoin (ctx: CliSmokeContext) : unit =
    let { Record = record; RecordCase = recordCase; SpawnWith = spawnWith; SelfExe = selfExe } = ctx
    // --- HASH EQUIJOIN (Blade.Optimize.planEquiJoin, round 3 W3-2, item T2) ---
    // (1) The join's C core (blade_join_* in blade_member.h): a g++-built
    // driver builds the CSR over right-key sets of several shapes -- empty,
    // one row, all equal (skew), a small span with negatives, a span at the
    // counting-sort bound, wide random 64-bit, Int64 extremes, heavy
    // duplicates -- with the positional flag off and on, and checks, for every
    // probe key (each right key, its +/-1 neighbours, the extremes, random
    // keys), that the bucket's rows are EXACTLY the right rows j holding that
    // key, ASCENDING (the naive scan's list: forward-filled, stable, bags kept),
    // and -1 exactly when the scan finds none; every free releases every
    // allocation; then each allocation of a build fails in turn (the header's
    // hooks): the build returns -1 with nothing left allocated. (2) The run
    // time: sql-joins-shaped programs COMPILED with BLADE_JOIN_REPORT=1 report
    // the form each build took (`[join] ...`: the counting sort for a small or
    // positional span, the hash for a wide one) and print the same values as
    // the gate off (the six as-written passes).
    if not capabilities.Value.HasGpp || selfExe.IsNone then
        record "hash join: the C core and the run-time route" TH.Skip "requires g++ and the Blade executable"
    else
        let dir = Path.Combine(Path.GetTempPath(), "blade_cli_join_" + Guid.NewGuid().ToString("N"))
        Directory.CreateDirectory dir |> ignore
        try
            Blade.CodeGen.deployRuntimeHeaders dir
            let driver =
                String.concat "\n"
                    [ "#include <cstdio>"
                      "#include <cstdint>"
                      "#include <cstdlib>"
                      "#include <vector>"
                      "static int g_ord = 0, g_live = 0, g_failat = -1;"
                      "static void* t_malloc(size_t n) { int k = g_ord++; if (k == g_failat) return nullptr; void* p = std::malloc(n ? n : 1); if (p) g_live++; return p; }"
                      "static void* t_calloc(size_t n, size_t s) { int k = g_ord++; if (k == g_failat) return nullptr; void* p = std::calloc(n ? n : 1, s ? s : 1); if (p) g_live++; return p; }"
                      "static void t_free(void* p) { if (p) { g_live--; std::free(p); } }"
                      "#define BLADE_MEMBER_MALLOC(b) t_malloc(b)"
                      "#define BLADE_MEMBER_CALLOC(n, s) t_calloc((n), (s))"
                      "#define BLADE_MEMBER_FREE(p) t_free(p)"
                      "#include \"blade_member.h\""
                      "static uint64_t s_ = 0x9E3779B97F4A7C15ull;"
                      "static uint64_t nx() { s_ ^= s_ << 13; s_ ^= s_ >> 7; s_ ^= s_ << 17; return s_; }"
                      "static int64_t wrapAdd(int64_t a, int64_t b) { return (int64_t)((uint64_t)a + (uint64_t)b); }"
                      "static long check(const blade_join_csr_i64& t, const std::vector<int64_t>& rk) {"
                      "    const int64_t ex[] = {INT64_MIN, INT64_MAX, 0, -1, 1, INT64_MIN + 1, INT64_MAX - 1};"
                      "    std::vector<int64_t> ps;"
                      "    for (size_t i = 0; i < rk.size(); i++) { ps.push_back(rk[i]); ps.push_back(wrapAdd(rk[i], 1)); ps.push_back(wrapAdd(rk[i], -1)); }"
                      "    for (int k = 0; k < 7; k++) ps.push_back(ex[k]);"
                      "    for (int k = 0; k < 64; k++) ps.push_back((int64_t)nx());"
                      "    long bad = 0;"
                      "    if (t.off[t.nb] != (int64_t)rk.size()) bad++;"
                      "    for (size_t q = 0; q < ps.size(); q++) {"
                      "        std::vector<int64_t> naive;"
                      "        for (size_t j = 0; j < rk.size(); j++) if (rk[j] == ps[q]) naive.push_back((int64_t)j);"
                      "        int64_t b = blade_join_lookup_i64(&t, ps[q]);"
                      "        std::vector<int64_t> got;"
                      "        if (b >= 0) { if (b >= t.nb) { bad++; continue; } for (int64_t x = t.off[b]; x < t.off[b + 1]; x++) got.push_back(t.perm[x]); }"
                      "        if (got != naive) bad++;"
                      "    }"
                      "    return bad;"
                      "}"
                      "int main() {"
                      "    const int sizes[] = {0, 1, 2, 7, 64, 211, 1009};"
                      "    const int64_t ex[] = {INT64_MIN, INT64_MAX, 0, -1, 1, INT64_MIN + 1, INT64_MAX - 1};"
                      "    long builds = 0, bad = 0, direct = 0, hash = 0;"
                      "    for (int shape = 0; shape < 7; shape++)"
                      "    for (int si = 0; si < 7; si++) {"
                      "        const int m = sizes[si];"
                      "        std::vector<int64_t> rk((size_t)m);"
                      "        for (int i = 0; i < m; i++) {"
                      "            uint64_t r = nx();"
                      "            if (shape == 0) rk[i] = 5;"
                      "            else if (shape == 1) rk[i] = (int64_t)(r % 17) - 8;"
                      "            else if (shape == 2) rk[i] = (int64_t)(r % 4096);"
                      "            else if (shape == 3) rk[i] = (int64_t)r;"
                      "            else if (shape == 4) rk[i] = ex[r % 7];"
                      "            else if (shape == 5) rk[i] = (int64_t)(r % 3) * 1000003;"
                      "            else rk[i] = (int64_t)(r % 401);"
                      "        }"
                      "        for (int positional = 0; positional <= 1; positional++) {"
                      "            blade_join_csr_i64 t;"
                      "            g_ord = 0; g_live = 0; g_failat = -1;"
                      "            if (blade_join_build_i64(&t, m ? rk.data() : nullptr, (int64_t)m, positional) != 0) { bad++; std::printf(\"BAD build failed m=%d\\n\", m); continue; }"
                      "            if (t.kind == BLADE_JOIN_DIRECT) direct++; else if (t.kind == BLADE_JOIN_HASH) hash++;"
                      "            { int64_t lo = 0, hi = 0; for (int i = 0; i < m; i++) { if (i == 0 || rk[i] < lo) lo = rk[i]; if (i == 0 || rk[i] > hi) hi = rk[i]; }"
                      "              std::printf(\"K %d %d %d %lld %lld\\n\", m, positional, t.kind, (long long)lo, (long long)hi); }"
                      "            long b = check(t, rk);"
                      "            if (b) { bad += b; std::printf(\"BAD shape=%d m=%d positional=%d kind=%d: %ld\\n\", shape, m, positional, t.kind, b); }"
                      "            blade_join_free_i64(&t);"
                      "            if (t.kind != BLADE_JOIN_NONE || g_live != 0) { bad++; std::printf(\"BAD free m=%d live=%d\\n\", m, g_live); }"
                      "            builds++;"
                      "        }"
                      "    }"
                      "    // allocation failures: every allocation of a direct and of a hash build, in turn"
                      "    long fails = 0, failbad = 0;"
                      "    for (int form = 0; form < 2; form++) {"
                      "        std::vector<int64_t> rk;"
                      "        for (int i = 0; i < 97; i++) rk.push_back(form == 0 ? (int64_t)(i % 13) : (int64_t)nx());"
                      "        for (int k = 0; k < 8; k++) {"
                      "            blade_join_csr_i64 t;"
                      "            g_ord = 0; g_live = 0; g_failat = k;"
                      "            int rc = blade_join_build_i64(&t, rk.data(), (int64_t)rk.size(), 0);"
                      "            if (rc == 0) { if (g_ord <= k) { blade_join_free_i64(&t); break; } failbad++; blade_join_free_i64(&t); }"
                      "            else if (g_live != 0 || t.kind != BLADE_JOIN_NONE) failbad++;"
                      "            fails++;"
                      "        }"
                      "    }"
                      "    // the chooser's THRESHOLDS, below / at / above each, both positional flags:"
                      "    // the max(4 M, 4096) switch (its 4096 floor at M = 5, its 4 M branch at M = 1025"
                      "    // and 2000), the 2^20 positional force (M = 5, and M = 300000 where 4 M > 2^20),"
                      "    // the 2^26 span cap (M = 5, and M = 2^25 where 4 M > 2^26), M = 0, a negative lo,"
                      "    // the full Int64 span. blade_join_choose_i64 itself (no build: the shapes are too"
                      "    // large to allocate), compared with Optimize.joinChooseDirect line by line."
                      "    struct BC { long long m; long long lo; unsigned long long span_m1; };"
                      "    std::vector<BC> bc;"
                      "    const unsigned long long d[] = {0ull, 1ull, 2ull};"
                      "    for (int k = 0; k < 3; k++) {"
                      "        bc.push_back({5, 0, 4095ull + d[k]}); bc.push_back({5, -7, 4095ull + d[k]});"
                      "        bc.push_back({1025, 0, 4099ull + d[k]}); bc.push_back({2000, 0, 7999ull + d[k]});"
                      "        bc.push_back({5, 0, (1ull << 20) - 1 + d[k]}); bc.push_back({300000, 0, (1ull << 20) - 1 + d[k]});"
                      "        bc.push_back({5, 0, (1ull << 26) - 1 + d[k]}); bc.push_back({1ll << 25, 0, (1ull << 26) - 1 + d[k]});"
                      "    }"
                      "    bc.push_back({0, 0, 0}); bc.push_back({0, INT64_MIN, ~0ull}); bc.push_back({5, INT64_MIN, ~0ull}); bc.push_back({1, 42, 0});"
                      "    long nbc = 0;"
                      "    for (const BC& c : bc)"
                      "        for (int positional = 0; positional <= 1; positional++) {"
                      "            int64_t lo = (int64_t)c.lo; int64_t hi = (int64_t)((uint64_t)lo + c.span_m1);"
                      "            int kind = blade_join_choose_i64((int64_t)c.m, lo, hi, positional);"
                      "            std::printf(\"B %lld %d %d %lld %lld\\n\", c.m, positional, kind, (long long)lo, (long long)hi);"
                      "            nbc++;"
                      "        }"
                      "    std::printf(\"JOIN CORE: %ld builds (%ld counting sort, %ld hash), %ld bad; %ld injected failures, %ld bad\\n\", builds, direct, hash, bad, fails, failbad);"
                      "    return (bad == 0 && failbad == 0) ? 0 : 1;"
                      "}"
                      "" ]
            let drv = Path.Combine(dir, "join_core.cpp")
            File.WriteAllText(drv, driver)
            (match Build.compileCpp drv dir with
             | Error e -> recordCase "hash join: the C core (blade_join_*) driver" false (BuildFailure.text e)
             | Ok exe ->
                 match runExecutable exe with
                 | Error e -> recordCase "hash join: the C core (blade_join_*) driver" false (BuildFailure.text e)
                 | Ok (code, out) ->
                     let summary =
                         out.Replace("\r\n", "\n").Split('\n') |> Array.tryFind (fun l -> l.StartsWith "JOIN CORE:") |> Option.defaultValue "(no summary)"
                     let formsSeen = not (summary.Contains "(0 counting sort") && not (summary.Contains ", 0 hash)")
                     recordCase "hash join: the C core -- every bucket is exactly the right rows holding its key, ascending (forward-filled, bags kept), -1 exactly when none; both forms built; every free and every failed build releases everything"
                         (code = 0 && summary.Contains "98 builds" && summary.Contains " 0 bad; " && summary.EndsWith " 0 bad" && formsSeen) summary
                     // the plan record's restatement of the chooser
                     // (Optimize.joinChooseDirect) agrees with the C core, case for case
                     let kinds =
                         out.Replace("\r\n", "\n").Split('\n') |> Array.choose (fun l ->
                             let p = l.Split(' ')
                             if p.Length = 6 && p[0] = "K" then Some (int64 (p[1]), p[2] = "1", int (p[3]), int64 (p[4]), int64 (p[5])) else None)
                     let disagree =
                         kinds |> Array.filter (fun (m, pos, kind, lo, hi) ->
                             let wantDirect = Blade.Optimize.joinChooseDirect m lo hi pos
                             (kind = 1) <> wantDirect)
                     recordCase "hash join: the C core's form chooser is Optimize.joinChooseDirect's (the plan record's restatement), case for case"
                         (kinds.Length = 98 && disagree.Length = 0) ($"{disagree.Length} disagreements of {kinds.Length}")
                     // ... and at every THRESHOLD (below / at / above), both flags
                     let bounds =
                         out.Replace("\r\n", "\n").Split('\n') |> Array.choose (fun l ->
                             let p = l.Split(' ')
                             if p.Length = 6 && p[0] = "B" then Some (int64 (p[1]), p[2] = "1", int (p[3]), int64 (p[4]), int64 (p[5])) else None)
                     let bDisagree =
                         bounds |> Array.filter (fun (m, pos, kind, lo, hi) -> (kind = 1) <> Blade.Optimize.joinChooseDirect m lo hi pos)
                     // the thresholds really switch: each below / at pair differs where the rule says it must
                     let kindOf (m: int64) (pos: bool) (lo: int64) (spanM1: uint64) =
                         bounds |> Array.tryPick (fun (m', pos', kind, lo', hi') ->
                             if m' = m && pos' = pos && lo' = lo && uint64 hi' - uint64 lo' = spanM1 then Some kind else None)
                     let switches =
                         [ kindOf 5L false 0L 4095UL, kindOf 5L false 0L 4096UL                          // 4096 floor
                           kindOf 2000L false 0L 7999UL, kindOf 2000L false 0L 8000UL                    // the 4 M branch
                           kindOf 1025L false 0L 4099UL, kindOf 1025L false 0L 4100UL
                           kindOf 5L true 0L ((1UL <<< 20) - 1UL), kindOf 5L true 0L (1UL <<< 20)        // the positional force
                           kindOf (1L <<< 25) false 0L ((1UL <<< 26) - 1UL), kindOf (1L <<< 25) false 0L (1UL <<< 26) ] // the span cap
                         |> List.forall (fun (a, b) -> a = Some 1 && b = Some 2)
                     recordCase "hash join: the chooser's thresholds -- max(4 M, 4096) (its 4096 floor and its 4 M branch, M > 1024), the 2^20 positional force, the 2^26 span cap, M = 0, both positional flags -- below / at / above each: C core = Optimize.joinChooseDirect, and each switches DIRECT -> HASH exactly at its threshold"
                         (bounds.Length = 56 && bDisagree.Length = 0 && switches) ($"{bDisagree.Length} disagreements of {bounds.Length}; thresholds switch: {switches}"))
            // (2) the run-time route, gate on vs off
            let progs =
                [ ("hj_small",
                   [ "type L = Idx<7>"; "type R = Idx<5>"
                     "let lk: Array<Int64 like L> = [3, -1, 3, 8, 0, -1, 3]"
                     "let la: Array<Int64 like L> = [1, 2, 3, 4, 5, 6, 7]"
                     "let rk: Array<Int64 like R> = [-1, 3, 0, 3, -1]"
                     "let ra: Array<Int64 like R> = [10, 20, 30, 40, 50]"
                     "let rel = compound(method_for(la, ra) <@> lambda(l, r) -> l * 100 + r, mask(method_for(lk, rk) <@> lambda(l, r) -> l == r, lambda(e) -> e))"
                     "let n_rel = extents(rel)"
                     "let fp = reduce(rel, lambda(a, b) -> 3 * a + b, 0)" ],
                   "form counting sort, buckets 5; N 7, |J| 11")
                  ("hj_wide",
                   [ "type L = Idx<4>"; "type R = Idx<5>"
                     "let lk: Array<Int64 like L> = [1000000007, -5, 42, 1000000007]"
                     "let la: Array<Int64 like L> = [1, 2, 3, 4]"
                     "let rk: Array<Int64 like R> = [42, 1000000007, 7, 1000000007, -5]"
                     "let ra: Array<Int64 like R> = [10, 20, 30, 40, 50]"
                     "let rel = compound(method_for(la, ra) <@> lambda(l, r) -> l * 100 + r, mask(method_for(lk, rk) <@> lambda(l, r) -> l == r, lambda(e) -> e))"
                     "let n_rel = extents(rel)"
                     "let fp = reduce(rel, lambda(a, b) -> 3 * a + b, 0)" ],
                   "form hash, buckets 4; N 4, |J| 6")
                  ("hj_positional",
                   [ "type K = Idx<6>"; "type L = Idx<4>"; "type R = Idx<5>"
                     "let lk: Array<K like L> = [5, 0, 2, 5]"
                     "let la: Array<Int64 like L> = [1, 2, 3, 4]"
                     "let rk: Array<K like R> = [5, 1, 5, 0, 5]"
                     "let ra: Array<Int64 like R> = [10, 20, 30, 40, 50]"
                     "let rel = compound(method_for(la, ra) <@> lambda(l, r) -> l * 100 + r, mask(method_for(lk, rk) <@> lambda(l, r) -> l == r, lambda(e) -> e))"
                     "let n_rel = extents(rel)"
                     "let fp = reduce(rel, lambda(a, b) -> 3 * a + b, 0)" ],
                   "form counting sort, buckets 6; N 4, |J| 7") ]
            let strip (o: string) =
                o.Replace("\r\n", "\n").Split('\n')
                |> Array.filter (fun l -> not (l.Contains " completed in ") && l.Trim() <> "" && not (l.StartsWith "[stderr]") && not (l.StartsWith "[join] "))
                |> String.concat "\n"
            let joinReports (o: string) (e: string) =
                (o + "\n" + e).Replace("\r\n", "\n").Split('\n')
                |> Array.map (fun l -> if l.StartsWith "[stderr]: " then l.Substring 10 else l)
                |> Array.filter (fun l -> l.StartsWith "[join] ")
                |> List.ofArray
            // BLADE_JOIN_REPORT is a COMPILE-TIME gate (review W3-2 finding
            // 3): each program is COMPILED under one environment and its
            // executable RUN under another, so the two settings are pinned
            // independently -- compile-on / run-off reports, compile-off /
            // run-on (BLADE_JOIN_REPORT and BLADE_MEMBER_VERBOSE both set at
            // run time) does not; the gate off builds no CSR.
            let runExe (env: (string * (string | null)) list) (exe: string) =
                let psi = System.Diagnostics.ProcessStartInfo(exe)
                for (k, v) in env do
                    if isNull v then psi.Environment.Remove k |> ignore else psi.Environment[k] <- v
                psi.WorkingDirectory <- dir
                psi.RedirectStandardOutput <- true
                psi.RedirectStandardError <- true
                psi.UseShellExecute <- false
                psi.CreateNoWindow <- true
                use p = Blade.Nullness.startProcess psi
                let o = Blade.Runtime.readToEndOffPool p.StandardOutput
                let e = Blade.Runtime.readToEndOffPool p.StandardError
                if p.WaitForExit 120000 then (p.ExitCode, o.Result, e.Result) else ((try p.Kill true with _ -> ()); (-1, o.Result, "timed out"))
            let quiet : (string * (string | null)) list = [ ("BLADE_JOIN_REPORT", null); ("BLADE_MEMBER_VERBOSE", null) ]
            let loud = [ ("BLADE_JOIN_REPORT", "1"); ("BLADE_MEMBER_VERBOSE", "1") ]
            for (nm, lines, wantForm) in progs do
                File.WriteAllText(Path.Combine(dir, nm + ".blade"), String.concat "\n" (lines @ [ "" ]))
                let compileTo (tag: string) (env: (string * (string | null)) list) =
                    let exe = Path.Combine(dir, $"{nm}_{tag}.exe")
                    let (c, _, e) = spawnWith ([ ("BLADE_BLAS", "off"); ("BLADE_EXE_CACHE", "0") ] @ env) dir [ "compile"; nm + ".blade"; "-o"; exe ]
                    if c = 0 && File.Exists exe then Ok exe else Error ($"compile {tag}: exit {c}: {e}")
                match compileTo "rep" [ ("BLADE_JOIN_REPORT", "1"); ("BLADE_MEMBER_VERBOSE", null) ],
                      compileTo "norep" [ ("BLADE_JOIN_REPORT", null); ("BLADE_MEMBER_VERBOSE", "1") ],
                      compileTo "off" [ ("BLADE_JOIN_REPORT", "1"); ("BLADE_HASH_JOIN", "0") ] with
                | Ok exeRep, Ok exeNoRep, Ok exeOff ->
                    let (c1, o1, e1) = runExe quiet exeRep     // compile-on / run-off
                    let (c2, o2, e2) = runExe loud exeNoRep    // compile-off / run-on
                    let (c3, o3, e3) = runExe loud exeOff      // the gate off
                    let r1, r2, r3 = joinReports o1 e1, joinReports o2 e2, joinReports o3 e3
                    let same = strip o1 = strip o2 && strip o2 = strip o3
                    let routeOk = (r1 = [ $"[join] rel: CSR over rk, M 5, {wantForm}" ]) && r2.IsEmpty && r3.IsEmpty
                    recordCase $"hash join: {nm} -- compiled with BLADE_JOIN_REPORT=1 and run with no switch it reports `{wantForm}`; compiled without it and run with BLADE_JOIN_REPORT=1 BLADE_MEMBER_VERBOSE=1 it reports nothing; the gate off builds no CSR; all three print the same values"
                        (c1 = 0 && c2 = 0 && c3 = 0 && same && routeOk) ($"compile-on/run-off: {r1}; compile-off/run-on: {r2.Length} report(s); gate off: {r3.Length}; values same: {same}")
                | a, b, c ->
                    let why = [ a; b; c ] |> List.choose (function Error e -> Some e | Ok _ -> None) |> String.concat " | "
                    recordCase $"hash join: {nm} -- compile-time report gate" false why
        finally
            try Directory.Delete(dir, true) with _ -> ()

let private cliSmokeBuildDir (ctx: CliSmokeContext) : unit =
    let { Record = record; RecordCase = recordCase; Spawn = spawn; Beside = beside; SelfExe = selfExe } = ctx
    if not capabilities.Value.HasGpp || selfExe.IsNone then
        record "build dir: run writes nothing beside the source" TH.Skip "requires g++ and the Blade executable"
    else
        let dir = Path.Combine(Path.GetTempPath(), "blade_cli_build_" + Guid.NewGuid().ToString("N"))
        Directory.CreateDirectory dir |> ignore
        try
            File.WriteAllText(Path.Combine(dir, "a.blade"), "let x: Int64 = 1 + 2 * 3\n")
            File.WriteAllText(Path.Combine(dir, "b.blade"), "let y: Int64 = 40 + 2\n")
            // A header of the user's own that happens to share a runtime
            // header's name: no compile may touch it.
            File.WriteAllText(Path.Combine(dir, "index_types.h"), "// mine\n")
            // Two concurrent runs in ONE directory (the reported race), then
            // the directory must hold exactly what it held before.
            let t1 = System.Threading.Tasks.Task.Run(fun () -> spawn dir [ "run"; "a.blade" ])
            let t2 = System.Threading.Tasks.Task.Run(fun () -> spawn dir [ "run"; "b.blade" ])
            let (c1, o1, e1) = t1.Result
            let (c2, o2, e2) = t2.Result
            recordCase "build dir: two concurrent runs in one directory both succeed"
                (c1 = 0 && o1.Contains "x = 7" && c2 = 0 && o2.Contains "y = 42") (o1 + e1 + o2 + e2)
            recordCase "build dir: run leaves nothing beside the source"
                (beside dir = [ "a.blade"; "b.blade"; "index_types.h" ]) (String.concat ", " (beside dir))
            recordCase "build dir: a same-named file of the user's is untouched"
                (File.ReadAllText(Path.Combine(dir, "index_types.h")) = "// mine\n") ""
            // `compile` without -o still places the executable beside the
            // source (its documented output), and nothing else.
            let (c3, o3, e3) = spawn dir [ "compile"; "a.blade" ]
            let exeName = "a" + Platforms.exeExtension
            recordCase "build dir: compile places only the executable beside the source"
                (c3 = 0 && o3.Trim().EndsWith exeName
                 && beside dir = List.sort [ "a.blade"; "b.blade"; "index_types.h"; exeName ])
                (o3 + e3 + " | " + String.concat ", " (beside dir))
            // Flags after the file still work from a scratch build, and the
            // run record lands where it was asked for (not in the scratch dir).
            let rr = Path.Combine(dir, "rr.json")
            File.WriteAllText(rr, "{\"program\":\"stale\"}")
            let (c4, o4, e4) = spawn dir [ "run"; "a.blade"; "--run-record"; "rr.json" ]
            let fresh =
                try
                    use doc = System.Text.Json.JsonDocument.Parse(File.ReadAllText rr)
                    doc.RootElement.GetProperty("program").GetString() = "a"
                    && doc.RootElement.GetProperty("status").GetProperty("ok").GetBoolean()
                with ex when not (Blade.Failure.mustSurface ex) -> false
            recordCase "build dir: run --run-record replaces a stale file with a fresh JSON record"
                (c4 = 0 && fresh) (o4 + e4)
            let (c5, o5, e5) = spawn dir [ "run"; "a.blade"; "--run-record"; "." ]
            recordCase "build dir: an unwritable record destination fails the run"
                (c5 = 1 && e5.Contains "Failed to write run record") (o5 + e5)
            // The rename must fail while this handle denies delete sharing on
            // Windows. A failed publication leaves neither a partial file nor
            // a temporary sibling behind.
            if OperatingSystem.IsWindows() then
                File.WriteAllText(rr, "prior record")
                use held = File.Open(rr, FileMode.Open, FileAccess.Read, FileShare.Read)
                let c6, o6, e6 = spawn dir [ "run"; "a.blade"; "--run-record"; "rr.json" ]
                recordCase "build dir: a failed record replacement preserves the previous file"
                    (c6 = 1 && e6.Contains "Failed to write run record" && File.ReadAllText rr = "prior record"
                     && Directory.GetFiles(dir, ".blade-record-*.tmp").Length = 0) (o6 + e6)
        finally
            try Directory.Delete(dir, true) with _ -> ()

let private cliProviderRelativeCases : CliCase list =
    // From the PARENT directory: the relative store is found beside the source.
    [ { cliCase with
          Name = "provider paths: `check` resolves a relative store against the source directory"
          Args = [ "check"; Path.Combine("sub", "p.blade") ]
          Expect = [ ExitIs 0; OutHas "OK"; ErrLacks "BL2008" ] }
      { cliCase with
          Name = "provider paths: `plan` resolves it too"
          Args = [ "plan"; Path.Combine("sub", "p.blade") ]
          Expect = [ ExitIs 0; ErrLacks "BL2008" ] } ]

let private cliProviderStoreCases (sub: string) : CliCase list =
    // An absolute store path is untouched.
    [ { cliCase with
          Name = "provider paths: an absolute store path still resolves"
          Args = [ "check"; Path.Combine("sub", "r.blade") ]
          Expect = [ ExitIs 0; OutHas "OK" ] }
      // A store that is not there is still BL2008 at the load site, and
      // the message names where it was looked for.
      { cliCase with
          Name = "provider paths: a missing store is still BL2008, naming the resolved path"
          Args = [ "check"; Path.Combine("sub", "q.blade") ]
          Expect =
            [ ExitIsNot 0; ErrHas "BL2008"; ErrHas "no_such_store.csv"
              ErrHas (Path.Combine(Path.GetFullPath sub, "no_such_store.csv")) ] } ]

let private cliProviderRunCases : CliCase list =
    [ { cliCase with
          Name = "provider paths: `run` from another directory folds and runs"
          Args = [ "run"; Path.Combine("sub", "p.blade") ]
          Expect = [ ExitIs 0; OutHas "s = 10.0" ] } ]

let private cliSmokeProviderPaths (ctx: CliSmokeContext) : unit =
    let { Record = record; RecordCase = recordCase; Spawn = spawn; SpawnWith = spawnWith; SelfExe = selfExe } = ctx
    // --- Provider store paths resolve against the SOURCE directory ---
    //
    // `blade run` executes the program with the source file's directory as its
    // working directory, but the compile-time metadata read opened a relative
    // store path against the COMPILER's cwd: `blade run examples/09_...` from
    // the repo root died BL2008 while the same program run from examples/
    // worked. Every verb now resolves a relative store path against the source
    // file's directory at compile time (ProviderRegistry.SourceBase), and the
    // emitted C++ still carries the path as the program wrote it.
    if selfExe.IsNone then
        record "provider paths: check from another directory" TH.Skip "no Blade executable beside the test assembly"
    else
        let dir = Path.Combine(Path.GetTempPath(), "blade_cli_srcrel_" + Guid.NewGuid().ToString("N"))
        let sub = Path.Combine(dir, "sub")
        Directory.CreateDirectory sub |> ignore
        try
            File.WriteAllText(Path.Combine(sub, "data.csv"), "1.0,2.0\n3.0,4.0\n")
            let prog (path: string) =
                "import csv as csvd\n"
                + $"let h = csvd.load(\"{path}\")\n"
                + "let M: Array<Float64 like Idx<2>, Idx<2>> = h.vars.data |> csvd.read\n"
                + "let s = reduce(reduce(M, (+)), (+))\n"
            File.WriteAllText(Path.Combine(sub, "p.blade"), prog "data.csv")
            File.WriteAllText(Path.Combine(sub, "q.blade"), prog "no_such_store.csv")
            File.WriteAllText(Path.Combine(sub, "r.blade"), prog (Path.Combine(sub, "data.csv").Replace('\\', '/')))
            let runCases = runCliCases spawnWith record dir
            runCases cliProviderRelativeCases
            // The C++ names the store exactly as written: run time resolves it
            // against the executable's working directory, as it always did.
            let (code, out, err) = spawn dir [ "emit"; Path.Combine("sub", "p.blade") ]
            let asWritten =
                out.Contains "\"data.csv\""
                && not (out.Contains "sub/data.csv" || out.Contains "sub\\data.csv" || out.Contains "sub\\\\data.csv")
            recordCase "provider paths: `emit` compiles and bakes the path as written"
                (code = 0 && asWritten)
                (if code <> 0 then out + err elif not asWritten then "the C++ does not name the store as written" else "")
            runCases (cliProviderStoreCases sub)
            // With no source scope (the harness compiling a string), resolution
            // is the process working directory, as before.
            recordCase "provider paths: no scope leaves a relative path untouched"
                (Blade.ProviderRegistry.SourceBase.resolve "data/x.csv" = "data/x.csv"
                 && Blade.ProviderRegistry.SourceBase.within (Some sub) (fun () ->
                        Blade.ProviderRegistry.SourceBase.resolve "data.csv" = Path.Combine(Path.GetFullPath sub, "data.csv")
                        && Blade.ProviderRegistry.SourceBase.resolve "s3://bucket/x" = "s3://bucket/x")
                 && Blade.ProviderRegistry.SourceBase.current () = None)
                ""
            if capabilities.Value.HasGpp then
                runCases cliProviderRunCases
        finally
            try Directory.Delete(dir, true) with _ -> ()

let private cliSmokeReplAndModules (ctx: CliSmokeContext) : unit =
    let { Record = record; RecordCase = recordCase } = ctx
    // --- REPL / notebook: re-running a declaration cell replaces it ---
    //
    // The rebind key had no `struct` / `interface` / `impl` arm, so re-running
    // a struct cell APPENDED a second `struct P` (silently last-wins then, a
    // BL2009 refusal now) instead of replacing the first.
    recordCase "repl: struct, static struct, interface and impl cells have a rebind key"
        (Blade.ReplSession.bindingName "struct P { x: Float64 }" = Some "P"
         && Blade.ReplSession.bindingName "static struct Band { i: Int32<min=0, max=3> }" = Some "Band"
         && Blade.ReplSession.bindingName "interface Shape {" = Some "Shape"
         && Blade.ReplSession.bindingName "impl Shape for Box {" = Some "impl Shape for Box") ""
    (let (src, _) =
        Blade.ReplSession.assembleCells
            [ "struct P { x: Float64 }"; "let p = P { x = 1.0 }"; "struct P { x: Float64, y: Float64 }" ]
     let count = src.Split([| "struct P" |], StringSplitOptions.None).Length - 1
     recordCase "repl: a re-run struct cell replaces the first declaration" (count = 1) (if count = 1 then "" else src))

    // --- Module namespacing: both lanes print what the pins say ---
    //
    // The interpreter differential gate covers single-file categories only,
    // so the two multi-module programs whose NAMES the namespacing changed
    // are run through the interpreter here and held to their own pins (the
    // compiled lane is held to the same pins by `blade test multifile`).
    for (testName, files) in Blade.Tests.Corpus.multiFileCategory "multifile" do
        if testName.StartsWith "Same-named values across modules" || testName.StartsWith "Same-named functions across modules" then
            let label = $"modules: interpreter honours the pins of '{testName}'"
            match Blade.Lowering.lowerMultiSource files with
            | Error e -> record label TH.Fail e
            | Ok ir ->
                let r = Blade.Interp.Run.runProgram ir "modules_interp" Blade.Interp.Value.defaultLimits
                let pins = files |> List.collect (fun (_, src) -> Blade.Tests.Expect.parseExpectedValues src)
                match Blade.Tests.Expect.checkExpectedValues pins r.Stdout with
                | Ok () when not pins.IsEmpty -> record label TH.Pass ""
                | Ok () -> record label TH.Fail "no pins found"
                | Error errs -> record label TH.Fail (String.concat "; " errs + " | " + r.Stdout)

/// What an internal name the program never wrote contains: an arrow parameter's array instance
/// (`__arrow`), a generic specialization (`_HM_`), a lifted lambda, a call-site wrapper or a
/// partial-application parameter (`__lambda`, `__wrap`, `__pa`).
let private cliInternalNameMarks = [ "__arrow"; "_HM_"; "__lambda"; "__wrap"; "__pa" ]

let private cliNamesPlanCases : CliCase list =
    [ { cliCase with
          Name = "names: a plan decision inside an array instance names the declaration"
          Files =
            [ ("p.blade",
              "type L = Idx<3>\n"
              + "let A: Array<Float64 like L> = [1.0, 2.0, 3.0]\n"
              + "function centered(c) = {\n"
              + "    let m = (c(0) + c(1) + c(2)) / 3.0\n"
              + "    let m2 = (c(0) + c(1) + c(2)) / 3.0\n"
              + "    method_for(range<L>) <@> lambda(j) -> c(j) - m - m2\n"
              + "}\n"
              + "let r = centered(A) |> compute\n") ]
          Args = [ "plan"; "p.blade" ]
          Expect = [ ExitIs 0; OutHas "[cse v2] centered:" ] @ List.map AnyLacks cliInternalNameMarks
          Detail = OnFail OutErr }
      // Lambdas: a let-bound one is its binding (`k`), an unbound one
      // `lambda in e`, the checker's operator lifting of `a - mymean(a)`
      // the operator's function `(-) in c`; the hoist evidence names
      // the callee as written (`mymean`, not its specialization).
      { cliCase with
          Name = "names: plan subjects name a lambda by its binding, its scope, or its operator"
          Files =
            [ ("l.blade",
              "function mymean(row: Float64^1) -> Float64 = reduce(row, (+)) / Float64(extents(row))\n"
              + "let a = Float64([1.0, 2.0, 3.0, 4.0])\n"
              + "let c = a - mymean(a)\n"
              + "let e = method_for(a) <@> lambda(x) -> x - mymean(a) |> compute\n"
              + "let k = lambda(x: Float64) -> {\n"
              + "    let p = x * 2.0 + 1.0\n"
              + "    let q = x * 2.0 + 1.0\n"
              + "    p + q\n"
              + "}\n"
              + "let kk = k(1.0)\n") ]
          Args = [ "plan"; "l.blade" ]
          Expect =
            [ ExitIs 0
              OutHas "[invariant-hoist v1] (-) in c: applied [`mymean(a)` does not read the element"
              OutHas "[invariant-hoist v1] lambda in e: applied [`mymean(a)` does not read the element"
              OutHas "[cse v2] k: applied" ]
            @ List.map AnyLacks cliInternalNameMarks
          Detail = OnFail OutErr }
      // Closed-form enumerable domains (docs/plans/structural/06, bench
      // G4): `plan` names the ENUMERATION FORM per consumer -- the affine
      // nest's bounds in the struct's own field names, and whether the
      // consumer streams it (a fold) or fills an array (a map).
      { cliCase with
          Name = "domains: plan names the closed-form affine nest and its consumer"
          Files =
            [ ("d.blade",
              "let static n: Int64 = 13\n"
              + "let static w: Int64 = 3\n"
              + "static struct Band {\n"
              + "    i: Int32<min=0, max=n-1>,\n"
              + "    j: Int32<min=0, max=n-1>\n"
              + "} where abs(i - j) <= w\n"
              + "let s = reduce(method_for(range<Band>) <@> lambda(i, j) -> i * j, (+))\n"
              + "let R = method_for(range<Band>) <@> lambda(i, j) -> i + j |> compute\n") ]
          Args = [ "plan"; "d.blade" ]
          Expect =
            [ ExitIs 0
              OutHas "[domain-enum v1] s @ 7:1: applied [enumeration of Band: closed-form affine nest (2 level(s): i in [0, 12], j in [max(0, i - 3), min(12, i + 3)]), 79 cell(s); consumer: streamed fold"
              OutHas "[domain-enum v1] R @ 8:1: applied [enumeration of Band: closed-form affine nest"
              OutHas "consumer: map (the fill streams the nest" ]
          Detail = OnFail OutErr } ]

let private cliNamesAliasCases : CliCase list =
    // Gap G60: a fold through an alias of a deferred map fuses and
    // forces nothing, so neither name is materialized -- asked for by
    // name, `--print` refuses them (the absence the corpus pins cannot
    // state; loops/541).
    [ { cliCase with
          Name = "deferred alias: a fold through it forces neither name, so `--print g,g2` is refused (G60)"
          Files =
            [ ("alias.blade",
              "type Row = Idx<3>\n"
              + "let x: Array<Float64 like Row> = [1.0, 2.0, 3.0]\n"
              + "let g = method_for(x) <@> lambda(v) -> v * 2.0\n"
              + "let g2 = g\n"
              + "let s = reduce(g2, (+))\n") ]
          Args = [ "run"; "alias.blade"; "--print"; "g,g2" ]
          Expect = [ ExitIsNot 0; AnyHas "never materialized" ]
          Detail = OnFail OutErr } ]

let private cliSmokeNames (ctx: CliSmokeContext) : unit =
    let { Record = record; RecordCase = recordCase; Spawn = spawn; SpawnWith = spawnWith; SelfExe = selfExe } = ctx
    // --- An arrow parameter's array instance prints as its declaration ---
    //
    // A call handing an arrow parameter an array calls the declaration's ARRAY
    // INSTANCE, emitted as `walk__arrow1`; a generic declaration's
    // specialization is emitted as `divide_HM_<id>_<type>`. Neither is a name
    // the program wrote (formalism 4.3: the instance IS the declaration), so no
    // user-facing surface shows one: a panic's frames in either lane, `blade
    // plan`, the editor payload, the REPL's session names. The corpus pins the
    // frame by substring (functions/279-280, `// ABORT: at walk`), which
    // `at walk__arrow1` contains too -- the absence is asserted here.
    // The detail (a whole JSON payload, a panic) is shown only on failure.
    let expectCase name cond (detail: string) = recordCase name cond (if cond then "" else detail)
    // A lifted lambda's emitted `__lambda_<id>` (and the call-site wrappers
    // `__wrap_<id>` / partial-application parameters `__pa<id>`) are no name
    // the program wrote either: a lambda prints as the `let` binding it is
    // bound to, else `lambda in <scope>`; an operator function as its
    // section, `(/) in <scope>` (IR.anonymousCallableName).
    let internalName (s: string) = cliInternalNameMarks |> List.exists (fun (m: string) -> s.Contains m)
    let frameLines (s: string) =
        s.Replace("\r\n", "\n").Split('\n')
        |> Array.filter (fun l -> l.StartsWith "  at ")
        |> Array.map _.TrimEnd()
        |> List.ofArray
    let arrowAbort =
        "type L = Idx<3>\n"
        + "let A: Array<Float64 like L> = [1.0, 2.0, 3.0]\n"
        + "function walk(c, n: Int64) -> Float64 = if n == 0 then c(0) else c(n) + walk(c, n - 1)\n"
        + "function outer(m: T^1) = walk(m, 5)\n"
        + "let s = outer(A)\n"
    let hmAbort =
        "function divide(x: T^0, y: T^0) = x / y\n"
        + "let a = divide(Float64(4.0), Float64(2.0))\n"
        + "let i: Int64 = 1\n"
        + "let z: Int64 = 0\n"
        + "let b = divide(i, z)\n"
    // Lambdas: bound by a `let` (top level, nested, block-local), unbound
    // (a reduce kernel, a returned closure), an operator section, a partial
    // application bound by a `let`.
    let lambdaAborts =
        [ ("let-lambda",
           "let z: Int64 = 0\n"
           + "let f = lambda(x: Int64) -> x / z\n"
           + "function call_it(n: Int64) -> Int64 = f(n) + 1\n"
           + "let r = call_it(4)\n",
           [ "  at f"; "  at call_it" ])
          ("kernel-lambda",
           "let xs = Int64([4, 2, 0])\n"
           + "let r = reduce(xs, lambda(a, b) -> a / b)\n",
           [ "  at lambda in r" ])
          ("returned-closure",
           "function mk(i: Int64) = lambda(j: Int64) -> j / i\n"
           + "let g = mk(0)\n"
           + "let r = g(3)\n",
           [ "  at lambda in mk" ])
          ("nested-lambda",
           "let z: Int64 = 0\n"
           + "let outer = lambda(x: Int64) -> {\n"
           + "    let inner = lambda(y: Int64) -> y / z\n"
           + "    inner(x) + 1\n"
           + "}\n"
           + "let r = outer(5)\n",
           [ "  at inner"; "  at outer" ])
          ("block-lambda",
           "type L = Idx<3>\n"
           + "let A: Array<Float64 like L> = [1.0, 2.0, 3.0]\n"
           + "function h(n: Int64) -> Float64 = {\n"
           + "    let pick = lambda(i: Int64) -> A(i)\n"
           + "    pick(n) + 1.0\n"
           + "}\n"
           + "let v = h(7)\n",
           [ "  at pick"; "  at h" ])
          ("section",
           "let xs = Int64([4, 2, 0])\n"
           + "let r = reduce(xs, (/))\n",
           [ "  at (/) in r" ])
          ("partial-application",
           "function divide(a: Int64, b: Int64) -> Int64 = a / b\n"
           + "let g = divide(4)\n"
           + "let r = g(0)\n",
           [ "  at divide"; "  at g" ]) ]
    // Frames pushed at the failure site (gap G1157). `pick` can fail only at
    // its own checked subscript, so the C++ lane opens no frame for it on the
    // way in: the site pushes it, under the frames its callers keep. `down`
    // has the same one site and calls itself, so each level keeps its frame.
    let siteFrameAborts =
        [ ("site-frame",
           "type L = Idx<3>\n"
           + "let A: Array<Float64 like L> = [1.0, 2.0, 3.0]\n"
           + "function pick(i: Int64) -> Float64 = A(i)\n"
           + "function twice(i: Int64) -> Float64 = pick(i) + pick(i + 1)\n"
           + "function top(i: Int64) -> Float64 = twice(i) * 2.0\n"
           + "let v = top(7)\n",
           [ "  at pick"; "  at twice"; "  at top" ])
          ("site-frame-recursion",
           "type L = Idx<3>\n"
           + "let A: Array<Float64 like L> = [1.0, 2.0, 3.0]\n"
           + "function down(n: Int64, k: Int64) -> Float64 = if n == 0 then A(k) else down(n - 1, k) + 1.0\n"
           + "let v = down(2, 7)\n",
           [ "  at down"; "  at down"; "  at down" ]) ]
    let expectedFrames =
        [ ("arrow", arrowAbort, [ "  at walk"; "  at outer" ]); ("hm", hmAbort, [ "  at divide" ]) ]
        @ lambdaAborts @ siteFrameAborts
    for (tag, src, frames) in expectedFrames do
        let shown = frames |> List.map _.Trim() |> String.concat "; "
        let label = $"names: the interpreter's {tag} panic frames name the declaration ({shown})"
        match Blade.Lowering.lowerCaptured src with
        | Error e, _ -> record label TH.Fail e
        | Ok ir, _ ->
            let r = Blade.Interp.Run.runProgram ir $"names_{tag}" Blade.Interp.Value.defaultLimits
            expectCase label (frameLines r.Stderr = frames && not (internalName r.Stderr)) r.Stderr
    if not capabilities.Value.HasGpp || selfExe.IsNone then
        record "names: compiled panic frames name the declaration" TH.Skip "requires g++ and the Blade executable"
    else
        let dir = Path.Combine(Path.GetTempPath(), "blade_cli_names_" + Guid.NewGuid().ToString("N"))
        Directory.CreateDirectory dir |> ignore
        try
            for (tag, src, frames) in expectedFrames do
                File.WriteAllText(Path.Combine(dir, $"{tag}.blade"), src)
                let (code, out, err) = spawn dir [ "run"; $"{tag}.blade" ]
                let shown = frames |> List.map _.Trim() |> String.concat "; "
                expectCase $"names: the compiled {tag} panic frames name the declaration ({shown})"
                    // `run` relays the program's stderr on its own stdout.
                    (code <> 0 && frameLines (out + err) = frames && not (internalName (out + err))) (out + err)
            // The emission those two traces come from: `pick` has no BLADE_FRAME
            // and its site carries the frame; its callers and the recursion keep
            // the statement.
            let (code, out, err) = spawn dir [ "emit"; "site-frame.blade" ]
            expectCase "frames: a body that fails only at its own sites pushes its frame there, its callers on the way in"
                (code = 0 && out.Contains "blade_rt::panic_in(\"pick\", \"BL8006\"" && not (out.Contains "BLADE_FRAME(\"pick\"")
                 && out.Contains "BLADE_FRAME(\"twice\"" && out.Contains "BLADE_FRAME(\"top\"") (out + err)
            let (code, out, err) = spawn dir [ "emit"; "site-frame-recursion.blade" ]
            expectCase "frames: a body that calls itself keeps its frame on the way in"
                (code = 0 && out.Contains "BLADE_FRAME(\"down\"" && not (out.Contains "panic_in(")) (out + err)
        finally
            try Directory.Delete(dir, true) with _ -> ()
    // `blade plan`: a decision made inside an array instance is the origin's.
    if selfExe.IsNone then
        record "names: plan subjects name the declaration" TH.Skip "requires the Blade executable"
    else
        let dir = Path.Combine(Path.GetTempPath(), "blade_cli_names_plan_" + Guid.NewGuid().ToString("N"))
        Directory.CreateDirectory dir |> ignore
        try
            let runCases = runCliCases spawnWith record dir
            runCases cliNamesPlanCases
            // WHERE `Float64(x)` of an Int64 takes the split (CodeGenExprSupport):
            // only the closed-form domain's cell code -- the band kernel's callee
            // `phi` -- gets the vectorizable split; the scalar generator `gen`
            // keeps the one-instruction plain conversion (bench loose-ends item
            // 1: the split everywhere cost the input generators +27%). The two
            // spellings are the same double, so only the emission is pinned.
            File.WriteAllText(Path.Combine(dir, "c.blade"),
                "let static n: Int64 = 13\n"
                + "let static w: Int64 = 3\n"
                + "type Nx = Idx<n>\n"
                + "static struct Band {\n"
                + "    i: Int64<min=0, max=n-1>,\n"
                + "    j: Int64<min=0, max=n-1>\n"
                + "} where abs(i - j) <= w\n"
                + "function gen(k: Int64) -> Float64 = Float64((k * 1103515245 + 12345) % 2147483648) / 2147483648.0\n"
                + "function phi(i: Int64, j: Int64) -> Float64 = Float64(i - j) / Float64(w + 1)\n"
                + "let x = method_for(range<Nx>) <@> lambda(k) -> gen(Int64(k)) |> compute\n"
                + "let s = reduce(method_for(range<Band>) <@> lambda(i, j) -> phi(i, j) * x((i : Nx)), (+))\n")
            let (code, out, err) = spawn dir [ "emit"; "c.blade" ]
            // A function's body follows its definition line: a file-scope
            // `static double gen(...) {`, or -- for one that reads a module binding,
            // like `phi` reading `w` -- a main-local `... phi = [&](...) -> double {`.
            let cppLine (fn: string) =
                let lines = out.Split('\n')
                lines
                |> Array.tryFindIndex (fun l ->
                    let t = l.Trim()
                    t.EndsWith "{" && (t.StartsWith $"static double {fn}(" || t.Contains $" {fn} = [&]("))
                |> Option.map (fun i -> lines[i + 1 .. min (lines.Length - 1) (i + 4)] |> String.concat "\n")
                |> Option.defaultValue ""
            let phiCpp, genCpp = cppLine "phi", cppLine "gen"
            expectCase "conversion: C++ splits Float64(Int64) only in domain cell code (phi), plain cast in the scalar generator"
                (code = 0
                 && phiCpp.Contains "blade_arith::i64_to_f64(" && not (phiCpp.Contains "static_cast<double>(")
                 && genCpp.Contains "static_cast<double>(" && not (genCpp.Contains "i64_to_f64")) (out + err)
            let (code, out, err) = spawnWith [ ("BLADE_LLVM", "1") ] dir [ "emit"; "c.blade" ]
            let llBody (fn: string) =
                out.Split("\ndefine ")
                |> Array.tryFind (fun d -> (d.Split('\n')[0]).Contains $"@bl_{fn}_")
                |> Option.map (fun d -> d.Split("\n}")[0])
                |> Option.defaultValue ""
            let phiLl, genLl = llBody "phi", llBody "gen"
            expectCase "conversion: LLVM splits Float64(Int64) only in domain cell code (phi), plain sitofp in the scalar generator"
                (code = 0
                 && phiLl.Contains "lshr i64" && phiLl.Contains "sitofp i32" && not (phiLl.Contains "sitofp i64")
                 && genLl.Contains "sitofp i64" && not (genLl.Contains "lshr i64")) (out + err)
            // Gap G62 (round 3 wave 4, W4-1): a tuple with at most one member
            // that may fail keeps its single `std::make_tuple` line (no member
            // temporaries); two failing members are bound in SOURCE order, so
            // g++'s right-to-left argument order cannot pick the later failure.
            File.WriteAllText(Path.Combine(dir, "tup.blade"),
                "type Row = Idx<1>\n"
                + "let a: Array<Int64 like Row> = [1]\n"
                + "let z: Array<Int64 like Row> = [1]\n"
                + "let x0: Float64 = 3.0\n"
                + "let t: (Float64, Float64) = (1.0, 2.0)\n"
                + "let p = (x0 + 1.0, x0 * 2.0)\n"
                + "let u = (a((a(0) : Row)), 1 / z(0))\n")
            let (code, out, err) = spawn dir [ "emit"; "tup.blade" ]
            let i0 = out.IndexOf "u__m0 ="
            let i1 = out.IndexOf "u__m1 ="
            expectCase "tuples: an ordinary tuple keeps one make_tuple line; two failing members bind in source order (G62)"
                (code = 0
                 && out.Contains "std::tuple<double, double> t = std::make_tuple(1.0, 2.0);"
                 && out.Contains "std::tuple<double, double> p = std::make_tuple((x0 + 1.0), (x0 * 2.0));"
                 && not (out.Contains "t__m0") && not (out.Contains "p__m0")
                 && i0 >= 0 && i1 > i0
                 && out.Contains "std::make_tuple(u__m0, u__m1)") (out + err)
            runCases cliNamesAliasCases
        finally
            try Directory.Delete(dir, true) with _ -> ()
    // The editor payload and the REPL: the instance is the same declaration,
    // so it is no extra binding, reference, call or session name.
    (let src =
        "type L = Idx<3>\n"
        + "let A: Array<Float64 like L> = [1.0, 2.0, 3.0]\n"
        + "let v = Float64([10.0, 20.0, 30.0, 40.0])\n"
        + "function walk(c, n: Int64) -> Float64 = if n == 0 then c(0) else c(n) + walk(c, n - 1)\n"
        + "let s = walk(A, 2)\n"
        + "let sv = walk(v, 3)\n"
        + "let sf = walk(lambda(i) -> Float64(i), 3)\n"
        + "function twice(c) = reduce(method_for(range<L>) <@> lambda(j) -> walk(c, 1) * Float64(j), (+))\n"
        + "let tw = twice(A)\n"
     let occurrences (needle: string) (hay: string) = hay.Split([| needle |], StringSplitOptions.None).Length - 1
     let (json, code) = Blade.Ide.ideCheckSource (Path.Combine(Path.GetTempPath(), "names_ide.blade")) src
     expectCase "names: ide check lists no array instance (no `__arrow` binding, reference or call)"
         (code = 0 && not (internalName json)) json
     expectCase "names: ide check lists the declaration once, as a binding and as a reference"
         (occurrences "{\"name\":\"walk\",\"kind\":\"function\"," json = 2
          && occurrences "{\"name\":\"twice\",\"kind\":\"function\"," json = 2) json
     // A call that targets an instance (`walk(A, 2)`, `twice(A)`) is a use of
     // the declaration: find-references and rename see every call site.
     let refEntry (name: string) =
         let start = json.IndexOf("{\"name\":\"" + name + "\",\"kind\":\"function\",\"def\"")
         if start < 0 then "" else json.Substring(start, json.IndexOf("]}", start) - start)
     let walkRefs, twiceRefs = refEntry "walk", refEntry "twice"
     expectCase "names: a call of an array instance is a reference to the declaration"
         (walkRefs.Contains "{\"line\":5,\"col\":9," && walkRefs.Contains "{\"line\":6,\"col\":10,"
          && walkRefs.Contains "{\"line\":7,\"col\":10," && twiceRefs.Contains "{\"line\":9,\"col\":10,")
         (walkRefs + " | " + twiceRefs)
     let session = Blade.ReplSession.ReplTypes.sessionInfo src
     expectCase "names: the REPL's session names are the declarations, no array instance"
         (session.ContainsKey "walk" && session.ContainsKey "twice"
          && not (session |> Map.exists (fun k _ -> internalName k)))
         (session |> Map.toList |> List.map fst |> String.concat ", "))
    // Lambdas in the editor payload and the REPL's names: what the program
    // bound, never a lifted callable or a desugaring's parameter.
    (let src =
        "let z: Int64 = 2\n"
        + "let f = lambda(x: Int64) -> x / z\n"
        + "function mk(i: Int64) = lambda(j: Int64) -> j / i\n"
        + "let g = mk(2)\n"
        + "let xs = Int64([4, 2, 1])\n"
        + "let r = reduce(xs, lambda(a, b) -> a / b)\n"
        + "let s = reduce(xs, (/))\n"
        + "function add(a: Int64, b: Int64) -> Int64 = a + b\n"
        + "let h = add(4)\n"
        + "let q = add(_, 1)\n"
        + "let w = 10 / xs\n"
     let (json, code) = Blade.Ide.ideCheckSource (Path.Combine(Path.GetTempPath(), "names_ide_lambdas.blade")) src
     expectCase "names: ide check of lambdas lists no internal name (`__lambda`, `__wrap`, `__pa`)"
         (code = 0 && not (internalName json)) json
     let session = Blade.ReplSession.ReplTypes.sessionInfo src
     expectCase "names: the REPL's session names for lambdas are their bindings"
         (session.ContainsKey "f" && session.ContainsKey "g" && session.ContainsKey "h" && session.ContainsKey "q"
          && not (session |> Map.exists (fun k _ -> internalName k)))
         (session |> Map.toList |> List.map fst |> String.concat ", "))

/// The CLI smoke block; `resolveTest` is the `blade test` resolver (`resolveTestInvocation`,
/// defined after the key table, which runs this block).
let internal runCliSmokeTestsWith (resolveTest: string list -> TestInvocation) () : TH.BlockResult =
    let blockName = "CLI Smoke"
    TH.printHeader "CLI Smoke Test (blade run from a fresh directory)"
    let results = ResizeArray<string * TH.Outcome>()
    let record name outcome detail =
        TH.resultLine outcome name detail
        results.Add((name, outcome))
    let recordCase name cond detail = record name (if cond then TH.Pass else TH.Fail) detail
    // --- Builds happen in a private scratch directory, never beside the source ---
    //
    // `blade run` wrote the .cpp, ~15 runtime headers and the executable
    // beside the source and deleted "the headers it created" afterwards, so two
    // runs in one directory deleted each other's headers mid-compile, and every
    // run left an executable behind.
    let selfExe =
        [ Path.Combine(AppContext.BaseDirectory, "Blade.exe"); Path.Combine(AppContext.BaseDirectory, "Blade") ]
        |> List.tryFind File.Exists
    let rec spawn (cwd: string) (args: string list) : int * string * string = spawnWith [] cwd args
    /// `spawn` with extra environment for the CHILD only (null unsets), so a
    /// knob a case needs never leaks into this process's other blocks.
    and spawnWith (env: (string * (string | null)) list) (cwd: string) (args: string list) : int * string * string =
        match selfExe with
        | None -> (-1, "", "no Blade executable beside the test assembly")
        | Some exe ->
            let psi = System.Diagnostics.ProcessStartInfo(exe)
            for (k, v) in env do
                if isNull v then psi.Environment.Remove k |> ignore else psi.Environment[k] <- v
            for a in args do psi.ArgumentList.Add a
            psi.WorkingDirectory <- cwd
            psi.RedirectStandardOutput <- true
            psi.RedirectStandardError <- true
            psi.UseShellExecute <- false
            psi.CreateNoWindow <- true
            use p = Blade.Nullness.startProcess psi
            let o = Blade.Runtime.readToEndOffPool p.StandardOutput
            let e = Blade.Runtime.readToEndOffPool p.StandardError
            if p.WaitForExit 180000 then (p.ExitCode, o.Result, e.Result)
            else
                (try p.Kill true with _ -> ())
                (-1, o.Result, "timed out")
    let beside (dir: string) =
        Directory.GetFiles dir |> Array.map Blade.Nullness.fileName |> Array.sort |> List.ofArray
    let ctx = { Record = record; RecordCase = recordCase; Spawn = spawn; SpawnWith = spawnWith; Beside = beside; SelfExe = selfExe; ResolveTest = resolveTest }
    cliSmokeCompileRun ctx
    cliSmokeSuiteEnvironment ctx
    cliSmokePrintSelection ctx
    cliSmokeFlagsHelpIce ctx
    cliSmokeVerbs ctx
    cliSmokeCompactionFusion ctx
    cliSmokeGroupAggregate ctx
    cliSmokeMembershipHoist ctx
    cliSmokeHashJoin ctx
    cliSmokeBuildDir ctx
    cliSmokeProviderPaths ctx
    cliSmokeReplAndModules ctx
    cliSmokeNames ctx
    let count o = results |> Seq.filter (fun (_, r) -> r = o) |> Seq.length
    let passed, failed, skipped = count TH.Pass, count TH.Fail, count TH.Skip
    let failedNames = results |> Seq.filter (fun (_, r) -> r = TH.Fail) |> Seq.map fst |> List.ofSeq
    let parts =
        [ $"{passed} passed"; $"{failed} failed" ]
        @ (if skipped > 0 then [$"{skipped} skipped"] else [])
    TH.printFooter blockName parts
    { TH.BlockResult.Block = blockName
      Passed = passed
      Failed = failed
      Skipped = skipped
      FailedNames = failedNames }

/// Type-check a file without generating code

let private runStrictPinTests () : TH.BlockResult =
    let blockName = "Strict Pins"
    TH.printHeader "Strict Pin Mode (--strict-pins: unpinned deduction = build failure)"
    let results = ResizeArray<string * TH.Outcome>()
    let record name outcome detail =
        TH.resultLine outcome name detail
        results.Add((name, outcome))
    let unpinned =
        "function mymean(row) = reduce(row, (+)) / Float64(extents(row))\n\
         function covariance(a, b) = mymean((a - mymean(a)) * (b - mymean(b)))\n\
         let data = Float64([[1.0, 2.0, 3.0], [2.0, 4.0, 6.0]])\n\
         let result = object_for(covariance) <@> (data, data) |> compute\n"
    let pinned = unpinned.Replace("function covariance(a, b) =",
                                  "function covariance(a, b) where comm(a, b) =")
    let tmpDir = Path.Combine(Path.GetTempPath(), "blade_strict_pins_" + Guid.NewGuid().ToString("N"))
    Directory.CreateDirectory(tmpDir) |> ignore
    /// Run `f` with stdout/stderr captured; returns (result, captured text).
    let quietly (f: unit -> 'a) : 'a * string =
        let sw = new StringWriter()
        let (oldOut, oldErr) = (Console.Out, Console.Error)
        try
            Console.SetOut sw
            Console.SetError sw
            let r = f ()
            (r, sw.ToString())
        finally
            Console.SetOut oldOut
            Console.SetError oldErr
    try
        let unpinnedPath = Path.Combine(tmpDir, "unpinned.edgi")
        let pinnedPath = Path.Combine(tmpDir, "pinned.edgi")
        File.WriteAllText(unpinnedPath, unpinned)
        File.WriteAllText(pinnedPath, pinned)

        // Default behavior is UNCHANGED: the deduction is a warning, exit 0.
        let (code, out) = quietly (fun () -> checkFile unpinnedPath false)
        if code = 0 && out.Contains "where comm(a, b)" then
            record "check: default surfaces the suggestion as a warning (exit 0)" TH.Pass ""
        else
            record "check: default surfaces the suggestion as a warning (exit 0)" TH.Fail
                   $"exit {code}, output: {out.Trim()}"

        // Strict: the same suggestion becomes an error and fails the build.
        let (code, out) = quietly (fun () -> checkFile unpinnedPath true)
        if code = 1 && out.Contains "BL4010" && out.Contains "where comm(a, b)" then
            record "check --strict-pins: unpinned deduction is a BL4010 error (exit 1)" TH.Pass ""
        else
            record "check --strict-pins: unpinned deduction is a BL4010 error (exit 1)" TH.Fail
                   $"exit {code}, output: {out.Trim()}"

        // The suggestion is ACTIONABLE: applying the proposed pin clears it.
        let (code, out) = quietly (fun () -> checkFile pinnedPath true)
        if code = 0 then
            record "check --strict-pins: the pinned twin passes" TH.Pass ""
        else
            record "check --strict-pins: the pinned twin passes" TH.Fail
                   $"exit {code}, output: {out.Trim()}"

        // The compile/emit/run lane (all three funnel through compileFile).
        let ((result: Result<string * string list, string>), _) =
            quietly (fun () -> compileFile unpinnedPath false true)
        match result with
        | Error e when e.Contains "BL4010" ->
            record "compile lane --strict-pins: fails before codegen" TH.Pass ""
        | Error e ->
            record "compile lane --strict-pins: fails before codegen" TH.Fail
                   ($"""wrong error: {(e.Replace("\n", " | "))}""")
        | Ok _ ->
            record "compile lane --strict-pins: fails before codegen" TH.Fail "compiled instead of failing"

        let (result, _) = quietly (fun () -> compileFile unpinnedPath false false)
        match result with
        | Ok _ -> record "compile lane default: unaffected (still compiles)" TH.Pass ""
        | Error e ->
            record "compile lane default: unaffected (still compiles)" TH.Fail
                   (e.Replace("\n", " | "))
    finally
        try Directory.Delete(tmpDir, true) with _ -> ()
    let count o = results |> Seq.filter (fun (_, r) -> r = o) |> Seq.length
    let passed, failed, skipped = count TH.Pass, count TH.Fail, count TH.Skip
    let failedNames = results |> Seq.filter (fun (_, r) -> r = TH.Fail) |> Seq.map fst |> List.ofSeq
    let parts =
        [ $"{passed} passed"; $"{failed} failed" ]
        @ (if skipped > 0 then [$"{skipped} skipped"] else [])
    TH.printFooter blockName parts
    { TH.BlockResult.Block = blockName
      Passed = passed
      Failed = failed
      Skipped = skipped
      FailedNames = failedNames }

/// The IR validator's USER-error backstops report their own code at the
/// command line. The cast-obligation sweep (IRValidate check 1c) finds a
/// generic function's float-to-integer cast at an instance only
/// monomorphization produced -- `outer` maps the function over cells of its
/// own open variable, so no seam before it sees the Float64 (a function
/// forwarded as a value is instantiated at the use since G538, and the type
/// checker refuses that one itself). The compile lane used to stamp every
/// validation message BL6001 ("IR validation error") with "BL3019:" buried in
/// the text; it now maps them through IRValidate.diagnosticOfValidationMessage.
/// (The corpus harness matches a pinned code anywhere in the refusal text, so
/// casts/032 cannot see the difference; this block drives `compileFile`.)
let private runValidationCodeTests () : TH.BlockResult =
    let blockName = "Validation Codes"
    TH.printHeader "IR-validation backstops report their own code (compile lane)"
    let results = ResizeArray<string * TH.Outcome>()
    let record name outcome detail =
        TH.resultLine outcome name detail
        results.Add((name, outcome))
    let src =
        "function toint(x: T^0) -> Int64 = Int64(x)\n\
         function outer(xs: T^1) = method_for(xs) <@> toint |> compute\n\
         let r = outer(Float64([2.5, 1.5]))\n"
    let tmpDir = Path.Combine(Path.GetTempPath(), "blade_validation_codes_" + Guid.NewGuid().ToString("N"))
    Directory.CreateDirectory(tmpDir) |> ignore
    let quietly (f: unit -> 'a) : 'a =
        let sw = new StringWriter()
        let (oldOut, oldErr) = (Console.Out, Console.Error)
        try
            Console.SetOut sw
            Console.SetError sw
            f ()
        finally
            Console.SetOut oldOut
            Console.SetError oldErr
    try
        let path = Path.Combine(tmpDir, "backstop.blade")
        File.WriteAllText(path, src)
        let (result: Result<string * string list, string>) = quietly (fun () -> compileFile path false false)
        let name = "compile lane: the cast backstop is error[BL3019], not BL6001"
        match result with
        | Error e when e.Contains "BL3019" && not (e.Contains "BL6001") && e.Contains "(in function 'toint')" ->
            record name TH.Pass ""
        | Error e -> record name TH.Fail (e.Replace("\n", " | "))
        | Ok _ -> record name TH.Fail "compiled instead of failing"
        // The mapping itself: a structural message stays BL6001.
        let d = Blade.IRValidate.diagnosticOfValidationMessage "[IR Validation] in binding 'r': unresolved type variable T?7 in expression"
        let name = "a structural validation message stays BL6001"
        if d.Code = "BL6001" then record name TH.Pass "" else record name TH.Fail $"got {d.Code}"
    finally
        try Directory.Delete(tmpDir, true) with _ -> ()
    let count o = results |> Seq.filter (fun (_, r) -> r = o) |> Seq.length
    let passed, failed, skipped = count TH.Pass, count TH.Fail, count TH.Skip
    let failedNames = results |> Seq.filter (fun (_, r) -> r = TH.Fail) |> Seq.map fst |> List.ofSeq
    TH.printFooter blockName [ $"{passed} passed"; $"{failed} failed" ]
    { TH.BlockResult.Block = blockName
      Passed = passed
      Failed = failed
      Skipped = skipped
      FailedNames = failedNames }

/// Warning/suggestion SURFACING, end to end. Not expressible in the corpus:
/// drives `ide check --json` and the two console streams, which no corpus
/// harness touches (the diagnostics corpus never renders; the value corpus
/// compares OUTPUT, and a warning changes no value). Locks warnings/pin
/// suggestions surviving a file with a hard error, on both the CLI (S1) and editor JSON (S2).
let private runSurfacingTests () : TH.BlockResult =
    let blockName = "Surfacing"
    TH.printHeader "Warning Surfacing (codes, streams, and survival of the error path)"
    let results = ResizeArray<string * TH.Outcome>()
    let record name outcome detail =
        TH.resultLine outcome name detail
        results.Add((name, outcome))
    // The strict-pins `unpinned` twin (earns a BL4010 storage suggestion).
    let unpinned =
        "function mymean(row) = reduce(row, (+)) / Float64(extents(row))\n\
         function covariance(a, b) = mymean((a - mymean(a)) * (b - mymean(b)))\n\
         let data = Float64([[1.0, 2.0, 3.0], [2.0, 4.0, 6.0]])\n\
         let result = object_for(covariance) <@> (data, data) |> compute\n"
    // Plus an unrelated hard type error in a LATER declaration: the checker
    // must record the suggestion before it fails on the later error.
    let errPlusWarn = unpinned + "let boom = nosuchthing + 1.0\n"
    let tmpDir = Path.Combine(Path.GetTempPath(), "blade_surfacing_" + Guid.NewGuid().ToString("N"))
    Directory.CreateDirectory(tmpDir) |> ignore
    /// Run `f` with stdout and stderr captured SEPARATELY, so "warnings go to
    /// stderr, stdout stays pipeable" can actually be asserted.
    let quietly2 (f: unit -> 'a) : 'a * string * string =
        let (swOut, swErr) = (new StringWriter(), new StringWriter())
        let (oldOut, oldErr) = (Console.Out, Console.Error)
        try
            Console.SetOut swOut
            Console.SetError swErr
            let r = f ()
            (r, swOut.ToString(), swErr.ToString())
        finally
            Console.SetOut oldOut
            Console.SetError oldErr
    try
        let unpinnedPath = Path.Combine(tmpDir, "unpinned.edgi")
        let errPath = Path.Combine(tmpDir, "err_plus_warn.edgi")
        let pinnedPath = Path.Combine(tmpDir, "pinned.edgi")
        File.WriteAllText(unpinnedPath, unpinned)
        File.WriteAllText(errPath, errPlusWarn)
        File.WriteAllText(pinnedPath,
                          unpinned.Replace("function covariance(a, b) =",
                                           "function covariance(a, b) where comm(a, b) ="))

        // 1. ide check --json, ERROR path: the suggestion survives (S2).
        let (code, out, _) = quietly2 (fun () -> Blade.Ide.ideCheck errPath)
        let name = "ide check --json: BL4010 survives a file with a hard error"
        if code = 1 && out.Contains "\"severity\":\"error\"" && out.Contains "\"code\":\"BL4010\"" then
            record name TH.Pass ""
        else
            record name TH.Fail
                   $"exit {code}, json: {out.Trim()}"

        // 2. ...and so do the deduced facts (channel (f)) on that arm.
        let name = "ide check --json: deduced[] is populated on the error arm"
        if out.Contains "\"deduced\":[" && out.Contains "\"kind\":\"comm\"" then
            record name TH.Pass ""
        else
            record name TH.Fail $"json: {out.Trim()}"

        // 3. Control: the pinned twin is clean and claims nothing.
        let (code, out, _) = quietly2 (fun () -> Blade.Ide.ideCheck pinnedPath)
        let name = "ide check --json: the pinned twin yields no BL4010 (exit 0)"
        if code = 0 && not (out.Contains "BL4010") then
            record name TH.Pass ""
        else
            record name TH.Fail $"exit {code}, json: {out.Trim()}"

        // 4. `check`: warnings render as diagnostics on STDERR, keeping
        // stdout ("OK") pipeable.
        let (code, out, err) = quietly2 (fun () -> checkFile unpinnedPath false)
        let name = "check: the warning renders as warning[BL4010] on stderr, not stdout"
        if code = 0 && err.Contains "warning[BL4010]" && not (out.Contains "BL4010")
           && out.Contains "OK" then
            record name TH.Pass ""
        else
            record name TH.Fail
                   $"exit {code}, stdout: {out.Trim()}, stderr: {err.Trim()}"

        // 5. `check` on the erroring file still prints the warning (S1).
        let (code, _, err) = quietly2 (fun () -> checkFile errPath false)
        let name = "check: warnings print alongside the error instead of vanishing"
        if code = 1 && err.Contains "warning[BL4010]" && err.Contains "error[BL2001]" then
            record name TH.Pass ""
        else
            record name TH.Fail $"exit {code}, stderr: {err.Trim()}"

        // 6. The compile lane agrees (compile/emit/run all funnel here).
        let ((result: Result<string * string list, string>), _, err) =
            quietly2 (fun () -> compileFile errPath false false)
        let name = "compile lane: warnings print on the error arm too"
        match result with
        | Error _ when err.Contains "warning[BL4010]" -> record name TH.Pass ""
        | Error _ -> record name TH.Fail $"no warning on stderr: {err.Trim()}"
        | Ok _ -> record name TH.Fail "compiled instead of failing"

        // 7-9. The CERTIFICATE channels (BL4011's galilean twin BL4014, and
        // the CertFacts feed behind `deduced[]`). Test the DRAIN, not the
        // producer: stage a channel entry by hand, assert it surfaces, reset
        // -- catches a channel filled and then read by nobody.
        let testSpan : Blade.Ast.Span =
            { StartLine = 2; StartCol = 1; EndLine = 2; EndCol = 9; File = None }

        // 7. The code renders. Channel-independent: the diagnostic is built
        // directly, so this holds even with both inference passes absent.
        let galMsg =
            "function 'drift' judges boost-invariant with velocity parameter(s) u: \
             add 'where ml.galilean(u)'"
        let rendered =
            Blade.Diagnostics.Render.renderAll false None
                [ Blade.Diagnostics.mkWarning "BL4014" Blade.Diagnostics.PhConstraints
                                              testSpan galMsg ]
        let name = "BL4014 renders as a warning with its code"
        if rendered.Contains "warning[BL4014]" && rendered.Contains "boost-invariant" then
            record name TH.Pass ""
        else
            record name TH.Fail $"rendered: {rendered.Trim()}"

        // 8. GalCertSuggestions reaches the shared warning-diagnostic assembly
        // and survives `skipPins`: a certificate owns no storage decision, so
        // --strict-pins must not swallow it like it swallows BL4010.
        Blade.ML.Galilean.GalCertSuggestions.reset ()
        Blade.ML.Galilean.GalCertSuggestions.add galMsg testSpan
        let drained = Blade.Lowering.typeCheckWarningDiagnostics false
        let drainedStrict = Blade.Lowering.typeCheckWarningDiagnostics true
        Blade.ML.Galilean.GalCertSuggestions.reset ()
        let hasBL4014 (ds: Blade.Diagnostics.Diagnostic list) =
            ds |> List.exists (fun d -> d.Code = "BL4014" && d.Message.Contains "boost-invariant")
        let name = "typeCheckWarningDiagnostics: GalCertSuggestions surfaces as BL4014"
        if hasBL4014 drained then record name TH.Pass ""
        else
            record name TH.Fail
                   ($"""codes drained: {(drained |> List.map _.Code |> String.concat ",")}""")
        let name = "typeCheckWarningDiagnostics: BL4014 survives --strict-pins"
        if hasBL4014 drainedStrict then record name TH.Pass ""
        else
            record name TH.Fail
                   ($"""codes drained: {(drainedStrict |> List.map _.Code |> String.concat ",")}""")

        // 9. CertFacts reaches `deduced[]` as STRUCTURED data through the real
        // mapping and renderer. Both disciplines share a renderer arm, so a
        // typo in either kind string would silently drop `name` (the group).
        Blade.ML.Equiv.CertFacts.reset ()
        Blade.ML.Equiv.CertFacts.add
            { Owner = "rotate"; Discipline = "equiv"; Group = "O3"; Deps = ["helper"; "inner"] }
            testSpan
        Blade.ML.Equiv.CertFacts.add
            { Owner = "drift"; Discipline = "galilean"; Group = "u,v"; Deps = [] }
            testSpan
        let deducedJson = Blade.Ide.deducedJsonForTests ()
        Blade.ML.Equiv.CertFacts.reset ()
        let name = "ide deduced[]: CertFacts surface with kind, owner, group and deps"
        if deducedJson.Contains "\"kind\":\"equiv\"" && deducedJson.Contains "\"owner\":\"rotate\""
           && deducedJson.Contains "\"name\":\"O3\"" && deducedJson.Contains "\"left\":\"helper,inner\""
           && deducedJson.Contains "\"kind\":\"galilean\"" && deducedJson.Contains "\"name\":\"u,v\"" then
            record name TH.Pass ""
        else
            record name TH.Fail $"deduced json: {deducedJson.Trim()}"
    finally
        try Directory.Delete(tmpDir, true) with _ -> ()
    let count o = results |> Seq.filter (fun (_, r) -> r = o) |> Seq.length
    let passed, failed, skipped = count TH.Pass, count TH.Fail, count TH.Skip
    let failedNames = results |> Seq.filter (fun (_, r) -> r = TH.Fail) |> Seq.map fst |> List.ofSeq
    let parts =
        [ $"{passed} passed"; $"{failed} failed" ]
        @ (if skipped > 0 then [$"{skipped} skipped"] else [])
    TH.printFooter blockName parts
    { TH.BlockResult.Block = blockName
      Passed = passed
      Failed = failed
      Skipped = skipped
      FailedNames = failedNames }

// --- `ide serve` cases as data (K18) ---
//
// A case of the ide-serve block that is ONE conversation with `serveLoop` --
// requests in, checks on the exit code and the responses -- is a `ServeCase`
// row, run by `runServeCases`; the camera erasure's and the frame filter's
// single-call cases are `CameraCase` / `FrameCase` rows. A case that compares
// two results, reads the disk or calls another entry point stays code, in its
// place in `runIdeServeTests`.

let private ideServeCheckJson (id: int) (tier: string) (file: string) (sourceJson: string) =
    $"{{\"id\":{id},\"cmd\":\"check\",\"tier\":\"{tier}\",\"file\":\"{(Blade.Ide.jsonEscape file)}\",\"source\":\"{sourceJson}\"}}"
let private ideServeCheckReq (id: int) (tier: string) (file: string) (source: string) =
    ideServeCheckJson id tier file (Blade.Ide.jsonEscape source)
let private ideServePingReq (id: int) = $"{{\"id\":{id},\"cmd\":\"ping\"}}"
let private ideServeRenderReq (id: int) (session: string) (bindings: string list) (values: float list) =
    let bs = bindings |> List.map (fun b -> "\"" + b + "\"") |> String.concat ","
    let vs = values |> List.map (sprintf "%g") |> String.concat ","
    $"{{\"id\":{id},\"cmd\":\"render\",\"session\":\"{session}\","
    + $"\"bindings\":[{bs}],\"values\":[{vs}]}}"
let private ideServeShutdownReq = "{\"cmd\":\"shutdown\"}"

/// Feed a whole conversation and split the transcript on the framing
/// newline. The trailing "" is the proof that the LAST response was
/// newline-terminated too; anything else in the tail would be an unframed
/// write. Returns (exit code, responses, raw transcript).
let private ideServeDrive (requests: string list) : int * string list * string =
    let input = new StringReader(String.concat "\n" requests + "\n")
    let output = new StringWriter()
    let code = Blade.IdeServe.serveLoop compilerVersion (input :> TextReader) (output :> TextWriter)
    let raw = output.ToString()
    let parts = raw.Split('\n') |> Array.toList
    (code, (parts |> List.filter (fun p -> p <> "")), raw)

// An HM-polymorphic value binding: the typed AST keeps `T` for both lets
// (the scheme is only instantiated per call site), while monomorphization
// during lowering resolves them. Exactly the fast/full split.
let private ideServeHmSource = "function id(x: T) -> T = x\nlet r = id(Int64(42))\nlet s = id(Float64(3.5))\n"
// Earns a BL4010 pin suggestion plus a `covariance` binding -- the marks
// whose ABSENCE proves the next request started clean.
let private ideServeWarnSource =
    "function mymean(row) = reduce(row, (+)) / Float64(extents(row))\n\
     function covariance(a, b) = mymean((a - mymean(a)) * (b - mymean(b)))\n\
     let data = Float64([[1.0, 2.0, 3.0], [2.0, 4.0, 6.0]])\n\
     let result = object_for(covariance) <@> (data, data) |> compute\n"

/// One request of a conversation. A check's `file` is a name in the block's
/// directory (the request names it; nothing writes it).
type private ServeRequest =
    | Ping of id: int
    | Check of id: int * tier: string * file: string * source: string
    /// A check whose `source` is given as JSON string content, inserted as written.
    | CheckJson of id: int * tier: string * file: string * sourceJson: string
    | Render of id: int * session: string * bindings: string list * values: float list
    | Raw of string
    | Shutdown

/// One check on a conversation. `Reply*` read response i (0-based) and fail
/// when there is none; `One*` read the ONE reply of a one-check conversation:
/// the response when the loop exited 0 with exactly one, else a marker naming
/// the exit and the responses.
type private ServeExpect =
    | ServeExit of int
    | Replies of int
    | ReplyHas of int * string
    | ReplyLacks of int * string
    /// Response i contains the block directory's own name.
    | ReplyHasDirName of int
    | OneHas of string
    | OneLacks of string
    /// The ONE reply contains the text exactly this many times.
    | OneCount of string * int

type private ServeCase =
    { Name: string
      Requests: ServeRequest list
      Expect: ServeExpect list }

/// `needle`'s non-overlapping occurrences in `hay`, ordinal.
let private ideServeCount (needle: string) (hay: string) =
    let mutable n = 0
    let mutable i = hay.IndexOf(needle, StringComparison.Ordinal)
    while i >= 0 do
        n <- n + 1
        i <- hay.IndexOf(needle, i + needle.Length, StringComparison.Ordinal)
    n

let private ideServeHead (s: string) = if s.Length > 500 then s.Substring(0, 500) else s

/// Run `cases` in order against `serveLoop`, the block's directory `dir`
/// resolving each check's file, and record one result line per case.
let private runServeCases (record: string -> TH.Outcome -> string -> unit) (dir: string) (cases: ServeCase list) : unit =
    let request req =
        match req with
        | Ping id -> ideServePingReq id
        | Check (id, tier, file, source) -> ideServeCheckReq id tier (Path.Combine(dir, file)) source
        | CheckJson (id, tier, file, sourceJson) -> ideServeCheckJson id tier (Path.Combine(dir, file)) sourceJson
        | Render (id, session, bindings, values) -> ideServeRenderReq id session bindings values
        | Raw text -> text
        | Shutdown -> ideServeShutdownReq
    for serveCase in cases do
        let (code, responses, _) = ideServeDrive (serveCase.Requests |> List.map request)
        let one =
            match (code, responses) with
            | (0, [r]) -> r
            | (code, responses) -> sprintf "<exit %d, responses %A>" code responses
        let reply i = if i < responses.Length then Some (List.item i responses) else None
        let holds expect =
            match expect with
            | ServeExit n -> code = n
            | Replies n -> responses.Length = n
            | ReplyHas (i, s) -> (match reply i with Some r -> r.Contains s | None -> false)
            | ReplyLacks (i, s) -> (match reply i with Some r -> not (r.Contains s) | None -> false)
            | ReplyHasDirName i -> (match reply i with Some r -> r.Contains (Blade.Nullness.fileName dir) | None -> false)
            | OneHas s -> one.Contains s
            | OneLacks s -> not (one.Contains s)
            | OneCount (s, n) -> ideServeCount s one = n
        let onlyOne = serveCase.Expect |> List.forall (function OneHas _ | OneLacks _ | OneCount _ -> true | _ -> false)
        if serveCase.Expect |> List.forall holds then record serveCase.Name TH.Pass ""
        elif onlyOne then record serveCase.Name TH.Fail (ideServeHead one)
        else
            record serveCase.Name TH.Fail
                ($"exit {code}, responses: [" + String.concat "; " (responses |> List.map ideServeHead) + "]")

// 1. ping: the capability probe the extension uses to choose the serve
// lane over the one-shot lane.
let private ideServePingCases : ServeCase list =
    [ { Name = "ping answers with ok/serve/version and echoes the id"
        Requests = [ Ping 7; Shutdown ]
        Expect =
          [ ServeExit 0; Replies 1; ReplyHas (0, "\"id\":7"); ReplyHas (0, "\"ok\":true")
            ReplyHas (0, "\"serve\":1"); ReplyHas (0, $"\"version\":\"{compilerVersion}\"") ] } ]

// 6. A store that is not there. The checker refuses at the LOAD SITE
// (BL2008, line 2 col 13) rather than leaving it for lowering to
// report spanless; the bindings that did check still arrive (the
// editor keeps its hovers), the tier stays "full", and the loop
// survives. Hermetic: the store is missing on purpose, and the
// message doubles as proof that the loop resolved the provider path
// against the REQUEST file's directory.
let private ideServeStoreCases : ServeCase list =
    [ { Name = "full tier: a missing store is refused at its load site, payload and loop intact"
        Requests =
          [ Check (15, "full", "prov.blade", "import csv as csv\nlet store = csv.load(\"no_such_store.csv\")\nlet a: Int64 = 1\n")
            Ping 16; Shutdown ]
        Expect =
          [ ServeExit 0; Replies 2; ReplyHas (0, "\"tier\":\"full\""); ReplyHas (0, "\"code\":\"BL2008\"")
            ReplyHas (0, "\"line\":2,\"col\":13"); ReplyHas (0, "no_such_store.csv"); ReplyHas (0, "\"name\":\"a\"")
            ReplyHasDirName 0; ReplyHas (1, "\"id\":16") ] } ]

let private ideServeLoopCases : ServeCase list =
    // 7. A parse error is data, not an incident: diagnostics come back and
    // the loop takes the next request.
    [ { Name = "a parse error yields diagnostics and the loop survives it"
        Requests = [ Check (13, "fast", "hm.blade", "let ="); Ping 14; Shutdown ]
        Expect =
          [ ServeExit 0; Replies 2; ReplyHas (0, "\"id\":13"); ReplyHas (0, "\"severity\":\"error\"")
            ReplyHas (0, "\"bindings\":[]"); ReplyHas (1, "\"id\":14"); ReplyHas (1, "\"ok\":true") ] }
      // 8. THE daemon test. `warnSource` leaves a BL4010 suggestion, a
      // `covariance` binding and a kernel behind; the next request is a
      // different file and must inherit none of it.
      { Name = "consecutive checks of different files share no state"
        Requests =
          [ Check (21, "fast", "warn.blade", ideServeWarnSource)
            Check (22, "fast", "clean.blade", "let a: Int64 = 1\n")
            Shutdown ]
        Expect =
          [ ServeExit 0; Replies 2; ReplyHas (0, "BL4010"); ReplyHas (0, "\"name\":\"covariance\"")
            ReplyHas (1, "\"id\":22"); ReplyHas (1, "\"diagnostics\":[]"); ReplyLacks (1, "BL4010")
            ReplyLacks (1, "covariance"); ReplyHas (1, "\"kernels\":[]") ] }
      // 9. Malformed input: an error line, correlated where possible, and a
      // loop that keeps going.
      { Name = "malformed and unknown requests answer with errors, never crash"
        Requests =
          [ Raw "{not json}"; Raw "{\"id\":31,\"cmd\":\"fly\"}"; Raw "{\"id\":32,\"cmd\":\"check\"}"
            Ping 33; Shutdown ]
        Expect =
          [ ServeExit 0; Replies 4; ReplyHas (0, "\"id\":null"); ReplyHas (0, "\"error\"")
            ReplyHas (1, "\"id\":31"); ReplyHas (1, "fly"); ReplyHas (2, "\"id\":32"); ReplyHas (2, "\"error\"")
            ReplyHas (3, "\"id\":33") ] }
      // 10. Both exits: the verb stops reading immediately, and a closed
      // stdin is the same clean 0.
      { Name = "shutdown exits 0 and leaves the trailing request unread"
        Requests = [ Shutdown; Ping 41 ]
        Expect = [ ServeExit 0; Replies 0 ] }
      { Name = "stdin EOF exits 0 after answering everything it read"
        Requests = [ Ping 42 ]
        Expect = [ ServeExit 0; Replies 1; ReplyHas (0, "\"id\":42") ] } ]

let private ideServeRenderAndPayloadCases : ServeCase list =
    // Protocol refusals, and that the loop SURVIVES them: a bad render
    // request must not take the notebook's language server down with it.
    [ { Name = "render refuses a bindings/values mismatch and keeps serving"
        Requests = [ Render (1, "nb", [ "cam_r" ], [ 1.0; 2.0 ]); Ping 2; Shutdown ]
        Expect =
          [ ServeExit 0; Replies 2; ReplyHas (0, "\"error\""); ReplyHas (0, "1 bindings and 2 values")
            ReplyHas (1, "\"ok\":true") ] }
      { Name = "render on a session that has evaluated nothing says so"
        Requests = [ Render (1, "ghost", [ "cam_r" ], [ 0.1 ]); Ping 2; Shutdown ]
        Expect = [ ServeExit 0; Replies 2; ReplyHas (0, "evaluated nothing to render"); ReplyHas (1, "\"ok\":true") ] }
      // ---- What `blade check` reports, the editor reports ---------------
      // Each case below is a diagnostic the CLI printed and this payload
      // dropped, mis-placed, or could not correlate.

      // BL4010 is two things: the pin suggestion (which rides its own
      // channel as well as the warning log) and the constrained-domain
      // advisories (which ride the warning log alone). Skipping the code
      // wholesale to avoid a duplicate dropped the second kind entirely.
      { Name = "a constrained-domain advisory (BL4010 off the warning log) reaches the payload, at its span"
        Requests =
          [ Check (1, "fast", "domain.blade",
                   "static struct Prod { i: Int32<min=0, max=6>, j: Int32<min=0, max=6> } where (i * j) % 3 == 1\n"
                   + "let R = method_for(range<Prod>) <@> lambda(i, j) -> i * 10 + j |> compute\n")
            Shutdown ]
        Expect = [ OneCount ("\"code\":\"BL4010\"", 1); OneHas "not closed-form"; OneHas "\"line\":2,\"col\":20" ] }
      { Name = "a pin suggestion is still reported exactly once"
        Requests = [ Check (1, "fast", "warn.blade", ideServeWarnSource); Shutdown ]
        Expect = [ OneCount ("\"code\":\"BL4010\"", 1) ] }
      // A lowering refusal carries a span, and the full tier used to throw
      // it away: the CLI pointed at the expression, the editor at 1:1.
      // This is also the file that TYPECHECKS but will not lower: the fast
      // half of the payload survives intact beside the lowering diagnostic.
      // The subject is diagnostics/091's, as in the `check` case of the CLI.
      { Name = "tier=full reports a lowering refusal (BL6002) at ITS span, not 1:1, bindings intact"
        Requests =
          [ Check (1, "full", "lower.blade",
                   "import rand as r\n"
                   + "function f(k: Int64) -> Float64 = {\n"
                   + "    let u = r.uniform(k, 5)\n"
                   + "    reduce(u, (+))\n"
                   + "}\n"
                   + "let s = f(3)\n")
            Shutdown ]
        Expect =
          [ OneHas "\"tier\":\"full\""; OneHas "\"code\":\"BL6002\""; OneHas "\"line\":3,\"col\":13"
            OneHas "\"name\":\"f\""; OneHas "\"name\":\"s\"" ] }
      // "Void" is not a more concrete spelling of a static tuple's type; it
      // is what lowering leaves behind once the static evaluator has
      // consumed the binding.
      { Name = "tier=full never upgrades a binding's type to Void"
        Requests = [ Check (1, "full", "statictuple.blade", "let static dims = (2, 3)\nlet n: Int64 = 4\n"); Shutdown ]
        Expect = [ OneHas "\"name\":\"dims\""; OneLacks "\"concreteType\":\"Void\"" ] }
      // A store that cannot be read is reported AT THE LOAD, by the tier the
      // editor runs on every keystroke. It used to be reported nowhere on
      // the fast tier, and as whatever first needed the store's types on
      // the full one.
      { Name = "a store that cannot be read is BL2008 at the load site, on the fast tier"
        Requests =
          [ Check (1, "fast", "nostore.blade",
                   "import zarr as z\nlet s = z.load(\"definitely_absent_store\")\nlet n: Int64 = 1\n")
            Shutdown ]
        Expect = [ OneHas "\"code\":\"BL2008\""; OneHas "\"line\":2,\"col\":9"; OneHas "not a Zarr store" ] }
      // `"\ud83d"` is valid JSON and invalid UTF-16 (what a JavaScript
      // client writes for a buffer cut mid-emoji). The check must be
      // ANSWERED, under its own id: an id-less error cannot be correlated,
      // and the client's request then sits until its timeout kills the
      // process and every session with it.
      { Name = "a lone surrogate in `source` is checked and answered under the request's id"
        Requests = [ CheckJson (41, "fast", "sur.blade", "let s = \\\"\\ud83d\\\"\\nlet t = 1\\n"); Ping 42; Shutdown ]
        Expect =
          [ ServeExit 0; Replies 2; ReplyHas (0, "\"id\":41"); ReplyHas (0, "\"name\":\"t\"")
            ReplyLacks (0, "\"error\""); ReplyHas (1, "\"id\":42") ] } ]

/// One check on `cameraErasedSource`'s result. `Erased*` need an erased source
/// (Ok), `RefusedHas` a refusal (Error).
type private CameraExpect =
    | ErasedHas of string
    | ErasedStarts of string
    /// The first occurrence of the first text precedes that of the second.
    | ErasedBefore of string * string
    | RefusedHas of string

type private CameraCase =
    { Name: string
      Source: string
      Names: string list
      Csv: string
      Expect: CameraExpect list }

let private runCameraCases (record: string -> TH.Outcome -> string -> unit) (cases: CameraCase list) : unit =
    for cameraCase in cases do
        let result = Blade.IdeServe.cameraErasedSource cameraCase.Source cameraCase.Names cameraCase.Csv
        let holds expect =
            match expect, result with
            | ErasedHas s, Ok out -> out.Contains s
            | ErasedStarts s, Ok out -> out.StartsWith s
            | ErasedBefore (a, b), Ok out -> out.IndexOf a < out.IndexOf b
            | RefusedHas s, Error e -> e.Contains s
            | _ -> false
        if cameraCase.Expect |> List.forall holds then record cameraCase.Name TH.Pass ""
        else
            record cameraCase.Name TH.Fail
                (match result with Ok out -> "Ok " + out | Error e -> "Error " + e)

// THE RENDER FAST PATH. The camera stays in the CELL -- the notebook
// keeps saying where the lens points -- and what the lane COMPILES is
// that program with the camera erased into a run-time CSV read. The
// erased source is the same bytes for every camera, which is the whole
// mechanism: build once, re-run per gesture.
//
// Pinned on the erasure rather than end to end, because e2e costs a
// g++ build and the risk lives here: a slot mapped to the wrong
// binding renders a plausible picture of the wrong place.
let private ideServeCamSrc =
    "import plot\n\nlet a: Int64 = 1\n\nlet cam_cx: Float64 = -0.5\n"
    + "let cam_cy: Float64 = 0.25\nlet cam_r: Float64 = 0.004\nlet cam_px: Int64 = 256\n"
    + "\nlet z = cam_cx + cam_r\n"

let private ideServeCameraCases : CameraCase list =
    [ { Name = "the camera erasure rewrites each binding to its own CSV slot"
        Source = ideServeCamSrc
        Names = [ "cam_cx"; "cam_cy"; "cam_r" ]
        Csv = @"C:\tmp\camera.csv"
        Expect =
          [ ErasedStarts "import csv as __blade_cam_csv"
            ErasedHas "let cam_cx: Float64 = __blade_cam_slots(0, 0)"
            ErasedHas "let cam_cy: Float64 = __blade_cam_slots(0, 1)"
            ErasedHas "let cam_r: Float64 = __blade_cam_slots(0, 2)"
            // Not named, so not erased: the resolution stays literal.
            ErasedHas "let cam_px: Int64 = 256"
            // Forward slashes -- a Windows separator inside a Blade
            // string literal would read as an escape.
            ErasedHas "__blade_cam_csv.load(\"C:/tmp/camera.csv\")"
            // The reader precedes the EARLIEST camera binding, and so
            // precedes every use of the camera.
            ErasedBefore ("__blade_cam_slots = ", "let cam_cx: Float64 =") ] }
      { Name = "the camera erasure preserves bounded annotations and trailing comments"
        Source = "let cam_r: Float64<min=0.0, max=1.0> = 0.1 // keep\r\n"
        Names = [ "cam_r" ]
        Csv = "c.csv"
        Expect = [ ErasedHas "let cam_r: Float64<min=0.0, max=1.0> = __blade_cam_slots(0, 0) // keep\r\n" ] }
      { Name = "the camera erasure accepts an unannotated binding without counting a local shadow"
        Source = "function f() = { let cam_r = 0.2; cam_r }\nlet cam_r = 0.1\n"
        Names = [ "cam_r" ]
        Csv = "c.csv"
        Expect = [ ErasedHas "let cam_r = __blade_cam_slots(0, 0)"; ErasedHas "function f() = { let cam_r = 0.2; cam_r }" ] } ]

// ...and the refusals, which are the safety property. A camera name the
// erasure cannot pin down exactly once would leave a literal standing
// and render from a camera the caller never set -- silently, and to a
// picture that looks entirely reasonable.
let private ideServeCameraRefusalCases : CameraCase list =
    [ { Name = "the camera erasure refuses a name bound more than once"
        Source = "let cam_r: Float64 = 0.1\n\nlet cam_r = 0.2\n"
        Names = [ "cam_r" ]
        Csv = "c.csv"
        Expect = [ RefusedHas "cam_r"; RefusedHas "2 times" ] }
      { Name = "the camera erasure refuses a name that is not bound at all"
        Source = "let q: Int64 = 1\n"
        Names = [ "cam_r" ]
        Csv = "c.csv"
        Expect = [ RefusedHas "cam_r"; RefusedHas "0 times" ] }
      { Name = "the camera erasure refuses repeated requested binding names"
        Source = "let cam_r: Float64 = 0.1\n"
        Names = [ "cam_r"; "cam_r" ]
        Csv = "c.csv"
        Expect = [ RefusedHas "requested more than once" ] }
      { Name = "the camera reader preserves an indented declaration's whitespace"
        Source = "  let cam_r: Float64 = 0.1\r\n"
        Names = [ "cam_r" ]
        Csv = "c.csv"
        Expect = [ ErasedHas "read\n  let cam_r: Float64 = __blade_cam_slots(0, 0)\r\n" ] } ]

/// One case of `changedFrameIndices`: the previous run's digests, this run's,
/// and the indices it must send.
type private FrameCase =
    { Name: string
      Previous: string[]
      Digests: string[]
      Send: int[] }

let private runFrameCases (record: string -> TH.Outcome -> string -> unit) (cases: FrameCase list) : unit =
    for frameCase in cases do
        let sent = Blade.IdeServe.changedFrameIndices frameCase.Previous frameCase.Digests
        if sent = frameCase.Send then record frameCase.Name TH.Pass ""
        else record frameCase.Name TH.Fail ("[" + (sent |> Array.map string |> String.concat "; ") + "]")

let private ideServeFrameCases : FrameCase list =
    // A render re-runs the WHOLE program, so it re-emits every plot the
    // notebook has -- but a camera change can only alter the plots that read
    // the camera. Sending the rest replays the notebook into the panel: a
    // fixed tour under a stable id animates its entire descent again on
    // every zoom and lands back where it started, which is exactly how this
    // was reported.
    [ { Name = "an unchanged frame is not re-sent"
        Previous = [| "a"; "b"; "c" |]
        Digests = [| "a"; "b"; "c" |]
        Send = [||] }
      // ...and the direction that must never be wrong. Holding back a frame
      // that DID move leaves a stale picture on screen, so a differing digest
      // and anything past the end of the previous run both count as changed.
      { Name = "a moved frame is sent, and only that one"
        Previous = [| "a"; "b"; "c" |]
        Digests = [| "a"; "B"; "c" |]
        Send = [| 1 |] }
      { Name = "frames past the previous run's end are always sent"
        Previous = [| "a" |]
        Digests = [| "a"; "b"; "c" |]
        Send = [| 1; 2 |] }
      // The first render of a session has nothing to compare against, and the
      // panel has not seen this executable's output: send all of it.
      { Name = "the first render sends every frame"
        Previous = [||]
        Digests = [| "a"; "b" |]
        Send = [| 0; 1 |] } ]

/// Cases 2-5: the fast and full tiers on one buffer, and the framing of the
/// fast tier's response.
let private ideServeTierCases (record: string -> TH.Outcome -> string -> unit) (tmpDir: string) : unit =
    let hmPath = Path.Combine(tmpDir, "hm.blade")
    // 2. Fast tier: today's payload, on the BUFFER. `hmPath` is never
    // written to disk, so bindings can only have come from `source`.
    let (code, responses, raw) = ideServeDrive [ideServeCheckReq 11 "fast" hmPath ideServeHmSource; ideServeShutdownReq]
    let fastBody = match responses with [r] -> r | _ -> ""
    let name = "check tier=fast: id/tier echoed, bindings from the unsaved buffer"
    if code = 0 && not (File.Exists hmPath)
       && fastBody.Contains "\"id\":11" && fastBody.Contains "\"tier\":\"fast\""
       && fastBody.Contains "\"diagnostics\":[]" && fastBody.Contains "\"name\":\"r\""
       && not (fastBody.Contains "concreteType") then
        record name TH.Pass ""
    else
        record name TH.Fail (sprintf "exit %d, responses: %A" code responses)

    // 3. Framing: one \n-terminated line per response, and the payload's
    // own multi-line function signatures escaped INTO it, not through it.
    let name = "each response is exactly one newline-terminated line"
    if raw.EndsWith "\n" && raw.Split('\n').Length = 2 && fastBody.Contains "\\n" then
        record name TH.Pass ""
    else
        record name TH.Fail $"{raw.Split('\n').Length} newline-separated parts"

    // 4. Full tier: monomorphization adds `concreteType` only where it
    // actually knows more than the typed AST did. For an HM call it no
    // longer does: the call judgment instantiates the callee's signature
    // per call (docs/plans/plan-call-judgment.md), so the typed AST
    // already says `r: Int64` / `s: Float64` -- these used to read `T`,
    // the CALLEE's type variable leaking into the caller's binding, and
    // were upgraded here.
    let (code, responses, _) = ideServeDrive [ideServeCheckReq 12 "full" hmPath ideServeHmSource; ideServeShutdownReq]
    let fullBody = match responses with [r] -> r | _ -> ""
    let name = "check tier=full: HM value bindings are already concrete"
    if code = 0 && fullBody.Contains "\"tier\":\"full\""
       && fullBody.Contains "\"name\":\"r\",\"kind\":\"let\",\"line\":2,\"col\":1,\"type\":\"Int64\""
       && fullBody.Contains "\"name\":\"s\",\"kind\":\"let\",\"line\":3,\"col\":1,\"type\":\"Float64\"" then
        record name TH.Pass ""
    else
        record name TH.Fail $"exit {code}, response: {fullBody}"

    // 5. `concreteType` is emitted only as a genuinely different spelling:
    // a binding the typed AST already typed concretely gets none.
    let name = "full tier adds no concreteType where the type is already concrete"
    if not (fullBody.Contains "\"concreteType\"") then
        record name TH.Pass ""
    else
        record name TH.Fail $"response: {fullBody}"

/// 6b. Provider-read provenance, one binding per verb shape: `read`
/// and `stream` take the store view directly, `load_compound` takes
/// it first of two, and a `write` chases the named binding it
/// persists back to THAT binding's provenance. Hermetic: a real 2x2
/// int csv on disk, so the load typechecks and the fast tier keeps
/// its bindings; nothing here lowers, so csv's codegen-time
/// stream/load_compound refusals never fire.
let private ideServeProviderPayload (record: string -> TH.Outcome -> string -> unit) (tmpDir: string) : unit =
    Blade.ProviderStatics.install ()
    let provStoreCsv = Path.Combine(tmpDir, "prov_store.csv")
    File.WriteAllText(provStoreCsv, "1,2\n3,4\n")
    let provReadSource =
        "import csv as c\n"
        + sprintf "let store = c.load(\"%s\")\n" (provStoreCsv.Replace('\\', '/'))
        + "let obs = store.vars.data |> c.read\n"
        + "let strm = c.stream(store.vars.data)\n"
        + "let cmp = c.load_compound(store.vars.data, store.vars.data)\n"
        + sprintf "let saved = c.write(\"%s\", obs)\n"
                  ((Path.Combine(tmpDir, "prov_out.csv")).Replace('\\', '/'))
    let (provJson, provReadCode) =
        Blade.Ide.ideCheckSource (Path.Combine(tmpDir, "provread.blade")) provReadSource
    // The literal `"<field>":{...}` object inside `bname`'s binding
    // (bounded by the next `"name":` key), or a marker when absent.
    let fieldOf (field: string) (bname: string) =
        let key = sprintf "\"name\":\"%s\"" bname
        let start = provJson.IndexOf key
        if start < 0 then "no-binding" else
        let next = provJson.IndexOf("\"name\":\"", start + key.Length)
        let seg = if next < 0 then provJson.Substring start else provJson.Substring(start, next - start)
        let pk = sprintf "\"%s\":" field
        let ps = seg.IndexOf pk
        if ps < 0 then "none" else
        let pe = seg.IndexOf('}', ps)
        seg.Substring(ps + pk.Length, pe - ps - pk.Length + 1)
    let provOf = fieldOf "providerRead"
    let writeOf = fieldOf "providerWrite"
    let expectedProv = "{\"store\":\"store\",\"member\":\"vars.data\"}"
    let name = "check payload: providerRead covers read/stream/load_compound"
    if provReadCode = 0 && provOf "obs" = expectedProv && provOf "strm" = expectedProv
       && provOf "cmp" = expectedProv then
        record name TH.Pass ""
    else
        record name TH.Fail
               (sprintf "exit %d, obs=%s strm=%s cmp=%s" provReadCode
                        (provOf "obs") (provOf "strm") (provOf "cmp"))
    // A write faces the OPPOSITE direction: `saved` PERSISTS `obs`, so it
    // names where that array came from under `providerWrite` and carries
    // no `providerRead` at all.
    let name = "check payload: a write binding carries providerWrite, never providerRead"
    if provReadCode = 0 && writeOf "saved" = expectedProv && provOf "saved" = "none" then
        record name TH.Pass ""
    else
        record name TH.Fail
               (sprintf "exit %d, saved providerWrite=%s providerRead=%s" provReadCode
                        (writeOf "saved") (provOf "saved"))
    let name = "check payload: providers[] describes the loaded csv store"
    if provJson.Contains "\"store\":\"store\",\"alias\":\"c\",\"provider\":\"csv\"" then
        record name TH.Pass ""
    else
        record name TH.Fail (provJson.Substring(0, min 400 provJson.Length))

/// Cases 11-12: the one-shot lane `ide check --json`.
let private ideServeOneShotLane (record: string -> TH.Outcome -> string -> unit) (tmpDir: string) : unit =
    let hmPath = Path.Combine(tmpDir, "hm.blade")
    // 11. The refactor's own invariant: `ide check --json` still prints
    // exactly what `ideCheckSource` returns, so the extension's one-shot
    // fallback lane is unaffected by the serve work.
    File.WriteAllText(hmPath, ideServeHmSource)
    let (json, srcCode) = Blade.Ide.ideCheckSource hmPath ideServeHmSource
    let (swOut, oldOut) = (new StringWriter(), Console.Out)
    let cliCode = try Console.SetOut swOut; Blade.Ide.ideCheck hmPath finally Console.SetOut oldOut
    let name = "ide check --json still prints ideCheckSource's payload verbatim"
    if srcCode = cliCode && swOut.ToString().TrimEnd('\r', '\n') = json then
        record name TH.Pass ""
    else
        record name TH.Fail $"exit {srcCode} vs {cliCode}"

    // 12. ...including the missing-file arm, which lives only in the
    // printing wrapper now.
    let (code, out, _) =
        let (swOut, swErr) = (new StringWriter(), new StringWriter())
        let (oldOut, oldErr) = (Console.Out, Console.Error)
        try
            Console.SetOut swOut
            Console.SetError swErr
            let r = Blade.Ide.ideCheck (Path.Combine(tmpDir, "nope.blade"))
            (r, swOut.ToString(), swErr.ToString())
        finally
            Console.SetOut oldOut
            Console.SetError oldErr
    let name = "ide check --json on a missing file still emits JSON and exit 1"
    if code = 1 && out.Contains "File not found" && out.Contains "\"bindings\":[]" then
        record name TH.Pass ""
    else
        record name TH.Fail $"exit {code}, json: {out.Trim()}"

/// The camera erasure's two-result cases: the same erasure for every camera
/// value, and the refusal of every unsupported target.
let private ideServeCameraRelations (record: string -> TH.Outcome -> string -> unit) : unit =
    let name = "the camera erasure is unchanged when only typed camera values move"
    let moved = ideServeCamSrc.Replace("-0.5", "0.750000001").Replace("0.25", "-1.0").Replace("0.004", "0.000000000001")
    match Blade.IdeServe.cameraErasedSource ideServeCamSrc ["cam_cx"; "cam_cy"; "cam_r"] "c.csv",
          Blade.IdeServe.cameraErasedSource moved ["cam_cx"; "cam_cy"; "cam_r"] "c.csv" with
    | Ok before, Ok after when before = after -> record name TH.Pass ""
    | other -> record name TH.Fail (sprintf "%A" other)

    let name = "the camera erasure refuses static and destructured targets"
    let invalidTargets = [ "let static cam_r = 0.1\n"; "let (cam_r, other) = (0.1, 0.2)\n" ]
    let refused =
        invalidTargets |> List.forall (fun src ->
            match Blade.IdeServe.cameraErasedSource src ["cam_r"] "c.csv" with
            | Error e -> e.Contains "simple runtime let"
            | _ -> false)
    if refused then record name TH.Pass "" else record name TH.Fail "an unsupported target was not refused"

/// The camera crosses as text, so it has to cross EXACTLY: a lens moved
/// by one ulp at a 1e-13 half-span is a different picture.
let private ideServeCameraCsv (record: string -> TH.Outcome -> string -> unit) (tmpDir: string) : unit =
    let name = "a camera row round-trips its Float64s exactly"
    let camVals = [ -0.743643887037151; 0.131825904205330; 0.004 ]
    let camBack =
        (Blade.IdeServe.cameraCsvText camVals).Trim().Split(',')
        |> Array.map float |> List.ofArray
    if camBack = camVals then record name TH.Pass ""
    else record name TH.Fail (sprintf "%A" camBack)

    // (1e20 has a row of its own: it prints with an exponent, which already makes the table a Float64 one)
    for (name, file, whole) in [ ("a camera row of whole numbers is read back as Float64", "whole_camera.csv", [ 1.0; 0.0; -2.0 ])
                                 ("a camera row past the integers is read back as Float64", "far_camera.csv", [ 1e20; 3.0 ]) ] do
        let path = Path.Combine(tmpDir, file)
        File.WriteAllText(path, Blade.IdeServe.cameraCsvText whole)
        match Blade.CsvProvider.readVarData path Blade.CsvProvider.DataVarName with
        | Ok { Payload = Blade.ProviderRegistry.PFloats back } when List.ofArray back = whole -> record name TH.Pass ""
        | Ok _ -> record name TH.Fail "the table is not one of Float64, or holds other numbers"
        | Error e -> record name TH.Fail e

/// ---- Session directories of dead processes -------------------------
/// A killed daemon cannot remove its sessions' temp directories; the
/// next one to start does. Driven against a private root with a fake
/// liveness oracle: nothing here kills a process or waits a day.
let private ideServeSessionSweep (record: string -> TH.Outcome -> string -> unit) (tmpDir: string) (entryDir: string) : unit =
    let sweepRoot = Path.Combine(tmpDir, "sweep")
    let mkSession (suffix: string) (owner: int option) (ageHours: float) =
        let dir = Path.Combine(sweepRoot, Blade.ReplSession.sessionDirPrefix + suffix)
        Directory.CreateDirectory dir |> ignore
        File.WriteAllText(Path.Combine(dir, "session.blade"), "let x: Int64 = 1\n")
        (match owner with
         | Some pid -> File.WriteAllText(Path.Combine(dir, Blade.ReplSession.ownerMarkerName), string pid)
         | None -> ())
        Directory.SetLastWriteTimeUtc(dir, DateTime.UtcNow.AddHours(-ageHours))
        dir
    let liveOwned = mkSession "live0001" (Some 111) 48.0
    let deadOwned = mkSession "dead0001" (Some 222) 0.0
    let oldUnmarked = mkSession "old00001" None 48.0
    let newUnmarked = mkSession "new00001" None 1.0
    let unrelated = Path.Combine(sweepRoot, "not-a-session")
    Directory.CreateDirectory unrelated |> ignore
    let removed =
        Blade.ReplSession.sweepStaleSessionDirs sweepRoot (fun pid -> pid = 111) DateTime.UtcNow
    let name = "the session sweep removes a dead owner's directory and an old unmarked one, nothing else"
    if removed = 2
       && Directory.Exists liveOwned && not (Directory.Exists deadOwned)
       && not (Directory.Exists oldUnmarked) && Directory.Exists newUnmarked
       && Directory.Exists unrelated then record name TH.Pass ""
    else
        record name TH.Fail
            (sprintf "removed %d; live %b dead %b old %b new %b other %b" removed
                (Directory.Exists liveOwned) (Directory.Exists deadOwned)
                (Directory.Exists oldUnmarked) (Directory.Exists newUnmarked) (Directory.Exists unrelated))
    let name = "a new session directory names this process as its owner"
    let probe = Blade.ReplSession.ReplSession(entryDir)
    (try
        let marker = Path.Combine(probe.SessionDir, Blade.ReplSession.ownerMarkerName)
        if File.Exists marker && (File.ReadAllText marker).Trim() = string Environment.ProcessId then
            record name TH.Pass ""
        else record name TH.Fail $"no owner marker under {probe.SessionDir}"
     finally probe.Cleanup())

/// `blade ide serve`, driven IN-PROCESS through `serveLoop`'s TextReader /
/// TextWriter seam -- no spawn, no g++, no editor. What is under test is the
/// PROTOCOL (framing, id/tier echo, error containment) and the daemon's
/// hardest promise: that nothing leaks from one request into the next, since
/// the compiler's side-channels were written for a process that exits.
let private runIdeServeTests () : TH.BlockResult =
    let blockName = "IdeServe"
    TH.printHeader "ide serve (NDJSON protocol, tiers, and per-request isolation)"
    let results = ResizeArray<string * TH.Outcome>()
    let record name outcome detail =
        TH.resultLine outcome name detail
        results.Add((name, outcome))
    let tmpDir = Path.Combine(Path.GetTempPath(), "blade_ideserve_" + Guid.NewGuid().ToString("N"))
    Directory.CreateDirectory(tmpDir) |> ignore
    // serveLoop chdirs per request (provider relative paths) and restores on
    // exit; belt-and-braces here so a regression in that restore cannot
    // contaminate every later block in the suite.
    let entryDir = Directory.GetCurrentDirectory()
    try
        let runServe = runServeCases record tmpDir
        runServe ideServePingCases
        ideServeTierCases record tmpDir
        runServe ideServeStoreCases
        ideServeProviderPayload record tmpDir
        runServe ideServeLoopCases
        ideServeOneShotLane record tmpDir
        runCameraCases record ideServeCameraCases
        ideServeCameraRelations record
        runCameraCases record ideServeCameraRefusalCases
        ideServeCameraCsv record tmpDir
        runFrameCases record ideServeFrameCases
        runServe ideServeRenderAndPayloadCases
        ideServeSessionSweep record tmpDir entryDir
    finally
        Directory.SetCurrentDirectory entryDir
        try Directory.Delete(tmpDir, true) with _ -> ()
    let count o = results |> Seq.filter (fun (_, r) -> r = o) |> Seq.length
    let passed, failed, skipped = count TH.Pass, count TH.Fail, count TH.Skip
    let failedNames = results |> Seq.filter (fun (_, r) -> r = TH.Fail) |> Seq.map fst |> List.ofSeq
    let parts =
        [ $"{passed} passed"; $"{failed} failed" ]
        @ (if skipped > 0 then [$"{skipped} skipped"] else [])
    TH.printFooter blockName parts
    { TH.BlockResult.Block = blockName
      Passed = passed
      Failed = failed
      Skipped = skipped
      FailedNames = failedNames }

/// `blade ide surface` and the artifacts it feeds: the renderer's shape, the
/// serve lane's arm, and the checked-in protocol/ snapshots.
///
/// The FRESHNESS case is the point of the block. Everything else here is a
/// shape assertion; that one catches the failure that actually hurts -- a
/// compiler whose surface has moved without a regenerated surface.json, which
/// ships a quietly lying package to every downstream consumer.
///
/// A missing snapshot FAILS rather than skips. Blade.fsproj deploys both files
/// beside the binary precisely so this block cannot go vacuously green.
let private runSurfaceTests () : TH.BlockResult =
    let blockName = "Surface"
    TH.printHeader "ide surface (language surface, serve arm, committed snapshots)"
    let results = ResizeArray<string * TH.Outcome>()
    let record name outcome detail =
        TH.resultLine outcome name detail
        results.Add((name, outcome))
    /// Working tree first (a regenerated file takes effect without a rebuild),
    /// else the copy deployed beside the binary -- tests/Corpus.fs's precedent,
    /// for its reason. Returns the paths tried when nothing is found, because
    /// "which roots did you look in" is the whole diagnosis.
    let artifact (rel: string) : Result<string, string> =
        let candidates = [ Path.Combine(".", rel); Path.Combine(AppContext.BaseDirectory, rel) ]
        match candidates |> List.tryFind File.Exists with
        | Some p -> Ok p
        | None -> Error (candidates |> List.map Path.GetFullPath |> String.concat " ; ")
    /// Feed a whole conversation and split on the framing newline -- the same
    /// in-process seam runIdeServeTests drives.
    let drive (requests: string list) : int * string list * string =
        let input = new StringReader(String.concat "\n" requests + "\n")
        let output = new StringWriter()
        let code = Blade.IdeServe.serveLoop compilerVersion (input :> TextReader) (output :> TextWriter)
        let raw = output.ToString()
        let parts = raw.Split('\n') |> Array.toList
        (code, (parts |> List.filter (fun p -> p <> "")), raw)
    let surfaceJson = Blade.Ide.renderSurface compilerVersion
    let parsed = try Some (System.Text.Json.JsonDocument.Parse surfaceJson) with _ -> None

    // 1. It is JSON, and its envelope says which surface it is.
    let name = "renderSurface emits parseable JSON carrying version 1 and the compiler version"
    match parsed with
    | None -> record name TH.Fail (surfaceJson.Substring(0, min 200 surfaceJson.Length))
    | Some d ->
        let root = d.RootElement
        let ver = (try root.GetProperty("version").GetInt32() with _ -> -1)
        let cv = (try root.GetProperty("compilerVersion").GetString() with _ -> "")
        if ver = 1 && cv = compilerVersion then record name TH.Pass ""
        else record name TH.Fail $"version {ver}, compilerVersion '{cv}'"

    // Accessors over the parsed document; every later case reads through these,
    // so a missing field degrades to an empty list and a readable failure
    // rather than an exception that takes the whole block down.
    let rootOpt = parsed |> Option.map _.RootElement
    let strArrayIn (owner: System.Text.Json.JsonElement option) (field: string) : string list =
        match owner with
        | Some el ->
            (match el.TryGetProperty field with
             | true, a when a.ValueKind = System.Text.Json.JsonValueKind.Array ->
                 [ for x in a.EnumerateArray() -> defaultArg (Option.ofObj (x.GetString())) "" ]
             | _ -> [])
        | None -> []
    let strArray (field: string) = strArrayIn rootOpt field
    let objArray (field: string) (keys: string list) : string list list =
        match rootOpt with
        | Some el ->
            (match el.TryGetProperty field with
             | true, a when a.ValueKind = System.Text.Json.JsonValueKind.Array ->
                 [ for x in a.EnumerateArray() ->
                     keys |> List.map (fun k ->
                         match x.TryGetProperty k with
                         | true, v -> defaultArg (Option.ofObj (v.GetString())) ""
                         | _ -> "") ]
             | _ -> [])
        | None -> []
    let mathIntrinsic (kind: string) : string list =
        let owner =
            rootOpt |> Option.bind (fun el ->
                match el.TryGetProperty "mathIntrinsics" with
                | true, m -> Some m
                | _ -> None)
        strArrayIn owner kind

    // 2. Sentinels: one per list, chosen so a list going missing or arriving
    // re-ordered is caught without pinning contents that legitimately grow.
    let keywords = objArray "keywords" ["word"; "token"]
    let operators = strArray "operators"
    let builtins = strArray "builtins" |> Set.ofList
    let scalarTypes = strArray "scalarTypes"
    let builtinCalls = strArray "builtinCalls"
    // StaticEval's core table (knownBuiltinNames's first union member): the
    // names that are there no matter which registries have been installed.
    let coreBuiltins =
        [ "exp"; "log"; "log10"; "sqrt"; "sin"; "cos"; "tan"
          "sinh"; "cosh"; "tanh"; "asin"; "acos"; "atan"
          "floor"; "ceil"; "atan2"; "log_base"; "fma"
          "round"; "trunc"; "sign"; "erf"; "log2"; "log1p"; "expm1"; "hypot"
          "abs"; "min"; "max"; "length"; "prodsum" ]
    let name = "every list is present, ordered from its source of truth, and complete"
    let failures =
        [ if keywords |> List.tryHead <> Some ["let"; "KwLet"] then
            yield sprintf "keywords[0] = %A" (List.tryHead keywords)
          if keywords.Length <> Blade.Lexer.keywordEntries.Length then
            yield $"{keywords.Length} keywords, {Blade.Lexer.keywordEntries.Length} entries"
          if not (List.contains "<@>" operators) then yield "operators lacks <@>"
          if operators.Length <> Blade.Lexer.operatorEntries.Length then
            yield $"{operators.Length} operators, {Blade.Lexer.operatorEntries.Length} entries"
          if mathIntrinsic "binary" <> [ "atan2"; "hypot"; "log_base"; "max"; "min" ] then
            yield sprintf "binary intrinsics = %A" (mathIntrinsic "binary")
          if mathIntrinsic "ternary" <> ["fma"] then
            yield sprintf "ternary intrinsics = %A" (mathIntrinsic "ternary")
          if mathIntrinsic "unary" |> List.isEmpty then yield "unary intrinsics empty"
          if mathIntrinsic "complex" |> List.isEmpty then yield "complex intrinsics empty"
          if scalarTypes.Length <> 15 then yield $"{scalarTypes.Length} scalar types (expected 15)"
          for t in [ "Int32"; "Int64"; "Nat"; "Nat32"; "Nat64"; "Float32"; "Float64"; "Complex64"; "Complex128" ] do
              if not (List.contains t scalarTypes) then yield $"scalarTypes lacks {t}"
          for t in [ "Int"; "Float"; "Double" ] do
              if List.contains t scalarTypes then yield $"scalarTypes still lists removed spelling {t}"
          if scalarTypes <> Blade.TypeCheck.builtinScalarNames then yield "scalarTypes != builtinScalarNames"
          for b in coreBuiltins do
            if not (Set.contains b builtins) then yield $"builtins lacks {b}"
          let staticOnly = strArray "staticOnlyBuiltins" |> Set.ofList
          for b in [ "length" ] do
            if not (Set.contains b staticOnly) then yield $"staticOnlyBuiltins lacks {b}"
          for b in [ "exp"; "abs"; "fma"; "atan2"; "min"; "max"; "prodsum" ] do
            if Set.contains b staticOnly then yield $"staticOnlyBuiltins lists run-time {b}"
          if not (Set.isSubset staticOnly builtins) then yield "staticOnlyBuiltins is not a subset of builtins"
          if not (List.contains "hermitian" builtinCalls) then yield "builtinCalls lacks hermitian"
          if not (List.contains "display.emit" builtinCalls) then yield "builtinCalls lacks display.emit" ]
    if List.isEmpty failures then record name TH.Pass ""
    else record name TH.Fail (String.concat "; " failures)

    // 3. The diagnostics registry travels whole and in order, each code carrying
    // the phase its band implies -- what lets a client title a BLxxxx without
    // shipping a copy of Diagnostics.fs.
    let diagnostics = objArray "diagnostics" ["code"; "title"; "phase"]
    let expected =
        Blade.Diagnostics.Codes.registryEntries |> List.map (fun (c, t) -> [c; t])
    let name = "diagnostics mirror registryEntries in order, with a non-empty phase each"
    let codesMatch = (diagnostics |> List.map (List.truncate 2)) = expected
    let phasesOk = diagnostics |> List.forall (fun e -> List.length e = 3 && e[2] <> "")
    if codesMatch && phasesOk then
        record name TH.Pass $"{diagnostics.Length} codes"
    else
        record name TH.Fail
            (sprintf "%d emitted vs %d registered, phases ok: %b"
                     diagnostics.Length expected.Length phasesOk)

    // 4. The serve arm: same line plus the correlation id, an id-less request
    // is an error rather than an unframed response, and the loop survives both.
    let (code, responses, raw) =
        drive [ "{\"id\":5,\"cmd\":\"surface\"}"; "{\"cmd\":\"surface\"}"
                "{\"id\":6,\"cmd\":\"ping\"}"; "{\"cmd\":\"shutdown\"}" ]
    let name = "serve answers cmd surface with one framed line, requires an id, keeps going"
    match responses with
    | [dump; noId; pong] when code = 0
                              && dump.StartsWith "{\"id\":5,\"version\":1,\"compilerVersion\":"
                              && dump.Contains "\"keywords\":[{\"word\":\"let\""
                              && dump.Contains "\"diagnostics\":[{\"code\":\"BL0001\""
                              && noId.Contains "\"id\":null" && noId.Contains "surface"
                              && pong.Contains "\"id\":6" && raw.EndsWith "\n" ->
        record name TH.Pass ""
    | _ -> record name TH.Fail (sprintf "exit %d, responses: %A" code responses)

    // 5. FRESHNESS. The committed snapshot is what every consumer reads; this
    // is the only thing that keeps it honest. TrimEnd because the file carries
    // a trailing newline (and CRLF after a checkout on Windows) that the
    // renderer's single line does not.
    let name = "the committed protocol/surface.json matches this compiler's render"
    match artifact "protocol/surface.json" with
    | Error tried ->
        record name TH.Fail $"snapshot not found; looked in {tried}"
    | Ok path ->
        let onDisk = File.ReadAllText(path).TrimEnd('\r', '\n')
        if onDisk = surfaceJson then record name TH.Pass ""
        else
            // Report the first divergence: a 10 KB diff is unreadable, the
            // offset plus its neighbourhood names the field that moved.
            let at =
                Seq.zip onDisk surfaceJson
                |> Seq.tryFindIndex (fun (a, b) -> a <> b)
                |> Option.defaultValue (min onDisk.Length surfaceJson.Length)
            let ctx (s: string) = s.Substring(max 0 (at - 30), min 80 (s.Length - max 0 (at - 30)))
            record name TH.Fail
                ($"diverges at {at} (regenerate with `blade ide surface`)\n      file: {(ctx onDisk)}\n      live: {(ctx surfaceJson)}")

    // 6. The hand-authored knowledge base: the half of the package no generator
    // can produce, keyed by the SAME registry the surface carries so a new code
    // cannot ship undocumented. Every example path must exist AND mention its
    // code -- a stale path is worse than no example, because a client shows it.
    let kbDocPaths = ResizeArray<string>()
    let name = "protocol/data/diagnostics.json covers every registry code, with live examples"
    match artifact "protocol/data/diagnostics.json" with
    | Error tried ->
        record name TH.Fail $"knowledge base not found; looked in {tried}"
    | Ok path ->
        match (try Some (System.Text.Json.JsonDocument.Parse(File.ReadAllText path)) with _ -> None) with
        | None -> record name TH.Fail $"{path} is not JSON"
        | Some kb ->
            let entries =
                match kb.RootElement.TryGetProperty "codes" with
                | true, c when c.ValueKind = System.Text.Json.JsonValueKind.Object ->
                    [ for p in c.EnumerateObject() -> (p.Name, p.Value) ]
                | _ -> []
            let byCode = dict entries
            let strOf (el: System.Text.Json.JsonElement) (field: string) =
                match el.TryGetProperty field with
                | true, v when v.ValueKind = System.Text.Json.JsonValueKind.String ->
                    defaultArg (Option.ofObj (v.GetString())) ""
                | _ -> ""
            let listOf (el: System.Text.Json.JsonElement) (field: string) =
                match el.TryGetProperty field with
                | true, a when a.ValueKind = System.Text.Json.JsonValueKind.Array ->
                    [ for x in a.EnumerateArray() -> defaultArg (Option.ofObj (x.GetString())) "" ]
                | _ -> []
            for (_, e) in entries do kbDocPaths.AddRange(listOf e "docs")
            let problems =
                [ for (code, title) in Blade.Diagnostics.Codes.registryEntries do
                    match byCode.TryGetValue code with
                    | false, _ -> yield $"{code} absent"
                    | true, e ->
                        if strOf e "title" <> title then
                            yield $"""{code} title '{(strOf e "title")}' <> registry '{title}'"""
                        if strOf e "explanation" = "" then yield $"{code} has no explanation"
                        if strOf e "fix" = "" then yield $"{code} has no fix"
                        for ex in listOf e "examples" do
                            match artifact ex with
                            | Error _ -> yield $"{code} example missing: {ex}"
                            | Ok p ->
                                if not ((File.ReadAllText p).Contains code) then
                                    yield $"{code} example never mentions it: {ex}"
                  for (code, _) in entries do
                    if not (Blade.Diagnostics.Codes.isRegistered code) then
                        yield $"'{code}' is not a registered code" ]
            if List.isEmpty problems then record name TH.Pass $"{entries.Length} codes"
            else record name TH.Fail (problems |> List.truncate 6 |> String.concat "; ")

    // ...and its docs[] half, which points into docs/ -- repo-only, so this leg
    // alone skips when the suite runs from the deployed directory.
    let name = "knowledge-base docs[] paths resolve in the repo tree"
    if not (Directory.Exists "docs") then
        record name TH.Skip "no ./docs (running beside the binary)"
    else
        let missing = kbDocPaths |> Seq.distinct |> Seq.filter (File.Exists >> not) |> List.ofSeq
        if List.isEmpty missing then
            record name TH.Pass $"{kbDocPaths |> Seq.distinct |> Seq.length} paths"
        else record name TH.Fail (String.concat "; " missing)

    let count o = results |> Seq.filter (fun (_, r) -> r = o) |> Seq.length
    let passed, failed, skipped = count TH.Pass, count TH.Fail, count TH.Skip
    let failedNames = results |> Seq.filter (fun (_, r) -> r = TH.Fail) |> Seq.map fst |> List.ofSeq
    let parts =
        [ $"{passed} passed"; $"{failed} failed" ]
        @ (if skipped > 0 then [$"{skipped} skipped"] else [])
    TH.printFooter blockName parts
    { TH.BlockResult.Block = blockName
      Passed = passed
      Failed = failed
      Skipped = skipped
      FailedNames = failedNames }

/// The notebook lane: `ide serve`'s `eval` / `resetSession` commands, driven
/// through the same in-process `serveLoop` seam the block above uses. Every
/// case here rides the INTERPRETER, so the block needs no g++ and no spawn.
///
/// What is under test is REPL SEMANTICS on a structured wire: that a session
/// accumulates, that rebinding splices in place so dependents recompute, that
/// a rejected candidate leaves the session exactly as it was, that two
/// sessions sharing a name share nothing else, and that diagnostics arrive in
/// the CELL's coordinates rather than the assembled session file's -- the one
/// piece of arithmetic a notebook cannot do for itself.
let private runIdeEvalTests () : TH.BlockResult =
    let blockName = "IdeEval"
    TH.printHeader "ide serve eval (session semantics, bindings, cell-local diagnostics)"
    let results = ResizeArray<string * TH.Outcome>()
    let record name outcome detail =
        TH.resultLine outcome name detail
        results.Add((name, outcome))
    let esc = Blade.Ide.jsonEscape
    let evalReq (id: int) (session: string) (source: string) =
        $"{{\"id\":{id},\"cmd\":\"eval\",\"session\":\"{(esc session)}\",\"source\":\"{(esc source)}\"}}"
    let resetReq (id: int) (session: string) =
        $"{{\"id\":{id},\"cmd\":\"resetSession\",\"session\":\"{esc session}\"}}"
    let checkReq (id: int) (file: string) (source: string) =
        $"{{\"id\":{id},\"cmd\":\"check\",\"tier\":\"fast\",\"file\":\"{(esc file)}\",\"source\":\"{(esc source)}\"}}"
    let shutdownReq = "{\"cmd\":\"shutdown\"}"
    /// One conversation, one serveLoop, one sessions dictionary -- so every
    /// scenario below has to send its whole story in a single call.
    let drive (requests: string list) : int * string list * string =
        let input = new StringReader(String.concat "\n" requests + "\n")
        let output = new StringWriter()
        let code = Blade.IdeServe.serveLoop compilerVersion (input :> TextReader) (output :> TextWriter)
        let raw = output.ToString()
        let parts = raw.Split('\n') |> Array.toList
        (code, (parts |> List.filter (fun p -> p <> "")), raw)
    let entryDir = Directory.GetCurrentDirectory()
    try
        // 1. The base case: a declaration is kept SILENTLY -- a cell displays
        // its "return value" (a trailing bare expression) and nothing else, so
        // the binding's value is read back by a later bare-identifier cell.
        let (code, responses, _) =
            drive [ evalReq 1 "nb" "let x: Int64 = 2"; evalReq 2 "nb" "x"; shutdownReq ]
        let name = "eval keeps a declaration silently; a bare identifier reads it back"
        match responses with
        | [decl; probe] when code = 0 && decl.Contains "\"id\":1" && decl.Contains "\"kept\":true"
                             && decl.Contains "\"exitCode\":0" && decl.Contains "\"lane\":\"interp\""
                             && decl.Contains "\"elapsedMs\":"
                             && decl.Contains "\"bindings\":[]"
                             && decl.Contains "\"diagnostics\":[]"
                             && probe.Contains "{\"name\":\"\",\"type\":\"Int64\",\"value\":\"2\"}" ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, responses: %A" code responses)

        // 2. A bare expression evaluates against the session without joining
        // it, and reports under the EMPTY name -- the transient wrapper's own
        // name is an implementation detail the client never sees.
        let (code, responses, _) =
            drive [ evalReq 1 "nb" "let x: Int64 = 2"; evalReq 2 "nb" "x + 1"
                    evalReq 3 "nb" "x + 1"; shutdownReq ]
        let name = "a bare expression echoes under the empty name and is not kept"
        match responses with
        | [_; first; again] when code = 0
                                 && first.Contains "\"kept\":true"
                                 && first.Contains "{\"name\":\"\",\"type\":\"Int64\",\"value\":\"3\"}"
                                 // Not joining the session is what lets the
                                 // same expression echo twice instead of
                                 // diffing to silence the second time.
                                 && again.Contains "{\"name\":\"\",\"type\":\"Int64\",\"value\":\"3\"}" ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, responses: %A" code responses)

        // 2b. `x |> compute` of a STORED array is its copy in a session too
        // (round K, lane k10b: the respelling runs in the lowering funnel the
        // session shares): a write through the copy does not reach `a`.
        let (code, responses, _) =
            drive [ evalReq 1 "cp" "let a: Array<Float64 like Idx<3>> = [1.0, 2.0, 3.0]\nlet mut b = a |> compute\nb(0) = 9.0"
                    evalReq 2 "cp" "a(0) * 10.0 + b(0)"; shutdownReq ]
        let name = "a stored array's `|> compute` is a copy in a session"
        match responses with
        | [_; probe] when code = 0 && probe.Contains "\"value\":\"19" -> record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, responses: %s" code (String.concat " | " responses))

        // 2c. A caller that arrives in a LATER cell. Cell 1 alone proves g's read in range (rule
        // `range-proof`, src/OptimizeRanges.fs, THE CLOSED WORLD), so g has no check there. The session
        // lowers every cell again, the later call counts, and the read stops. A session that kept g's
        // code, or a value holding it (the waiting map, the lambda), would read past A here.
        let axis = "type L = Idx<3>\nlet A: Array<Float64 like L> = [1.0, 2.0, 3.0]\nfunction g(m: T^1, k: Int64) = m(k)\n"
        let laterCalls =
            [ "a function", "let s = g(A, 1)", "g(A, 2)", "let z = g(A, 7)"
              "a forwarding function", "function h(m: T^1, k: Int64) = g(m, k)\nlet s = h(A, 1)", "h(A, 2)", "let z = h(A, 7)"
              "a waiting map", "let r = method_for(range<L>) <@> lambda(i) -> g(A, Int64(i))", "r(2)", "let q: Int64 = 7\nlet z = r(q)"
              "a lambda", "let f = lambda(k: Int64) -> g(A, k)\nlet s = f(1)", "f(2)", "let z = f(7)"
              "a function that nothing called", "function never() = g(A, 7)\nlet s = g(A, 1)", "g(A, 2)", "let z = never()" ]
        for (what, first, inRange, outOfRange) in laterCalls do
            let (code, responses, _) =
                drive [ evalReq 1 "late" (axis + first); evalReq 2 "late" inRange; evalReq 3 "late" outOfRange
                        evalReq 4 "late" "z"; evalReq 5 "late" inRange; shutdownReq ]
            let name = $"{what} from an earlier cell, called out of range later, stops with BL8006"
            match responses with
            | [ defined; inside; outside; unbound; again ]
                when code = 0 && defined.Contains "\"kept\":true" && inside.Contains "\"value\":\"3.0\""
                     && outside.Contains "\"kept\":false" && outside.Contains "BL8006"
                     && unbound.Contains "\"kept\":false" && again.Contains "\"value\":\"3.0\"" -> record name TH.Pass ""
            | _ -> record name TH.Fail (sprintf "exit %d, responses: %s" code (String.concat " | " responses))
        // ... and one whose argument a later cell assigns
        let (code, responses, _) =
            drive [ evalReq 1 "late2" (axis + "let mut k: Int64 = 1\nlet s = g(A, k)"); evalReq 2 "late2" "k = 7\nlet z = g(A, k)"; shutdownReq ]
        let name = "a position that a later cell assigns is checked again"
        match responses with
        | [ first; later ] when code = 0 && first.Contains "\"kept\":true" && later.Contains "\"kept\":false" && later.Contains "BL8006" ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, responses: %s" code (String.concat " | " responses))

        // 3. THE session test. Rebinding `x` replaces the earlier snippet IN
        // PLACE, so the dependent expression recomputes rather than seeing a
        // shadowed duplicate (which would not even compile).
        let (code, responses, _) =
            drive [ evalReq 1 "nb" "let x: Int64 = 2"; evalReq 2 "nb" "let y = x * 10"
                    evalReq 3 "nb" "let x: Int64 = 5"; evalReq 4 "nb" "y"; shutdownReq ]
        let name = "rebinding a name splices in place and dependents recompute"
        match responses with
        | [_; _; rebind; after] when code = 0
                                     && rebind.Contains "\"kept\":true"
                                     && rebind.Contains "\"bindings\":[]"
                                     && after.Contains "{\"name\":\"\",\"type\":\"Int64\",\"value\":\"50\"}" ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, responses: %A" code responses)

        // 3b. The same rebind, but the cell OPENS WITH A COMMENT -- a prose
        // banner above the bindings, which is how a notebook cell is normally
        // written. `bindingName` used to read the raw snippet with a `^\s*`
        // anchor: `\s` spans newlines, so a BLANK-led declaration matched and a
        // COMMENT-led one did not. spliceDeclaration reads None as "no earlier
        // definition to supersede" and APPENDS, so the stale binding stayed put
        // and the rebind landed AFTER the dependent that had spliced in place --
        // which then read the old value. Nothing failed; the answer was wrong.
        //
        // Multi-binding, because that is the shape that shows the whole bug: `b`
        // (no comment above it) spliced correctly while `a` did not, so the
        // cell half-applied. 456 is the fixed answer; 756 was the bug.
        let (code, responses, _) =
            drive [ evalReq 1 "nb" "let a: Float64 = 1.0\nlet b: Float64 = 2.0\nlet c: Float64 = 3.0"
                    evalReq 2 "nb" "let s = a * 100.0 + b * 10.0 + c"
                    evalReq 3 "nb" "// the camera\nlet a: Float64 = 4.0\nlet b: Float64 = 5.0\nlet c: Float64 = 6.0"
                    evalReq 4 "nb" "s"; shutdownReq ]
        let name = "a comment-led rebind still supersedes (every binding in the cell)"
        match responses with
        | [_; _; rebind; after] when code = 0
                                     && rebind.Contains "\"kept\":true"
                                     && after.Contains "\"value\":\"456.0\"" ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, responses: %A" code responses)

        // 3c. DESTRUCTURING lets across cells. Every top-level `let (a, b) =`
        // used to lower to a binding named `_`, and the interpreter's session
        // memo is keyed by binding NAME -- so the second cell's destructure
        // adopted the FIRST cell's cached tuple ([1.5, 3.0] for pair(10.0)),
        // and a rebind of the same leaves, which the splice did not recognise
        // as a declaration, was appended and adopted the stale value too.
        // Now the binding is `_(a,b)`, the splice keys the cell by it, and the
        // memo drops it AND its leaves on a rebind. Three answers pin the three
        // fixes: the second pair, the rebound pair, and a dependent (17 = 7 + 10).
        let (code, responses, _) =
            drive [ evalReq 1 "nb" "function pair(x: Float64) -> (Float64, Float64) = (x, x * 2.0)"
                    evalReq 2 "nb" "let (a, b) = pair(1.5)"
                    evalReq 3 "nb" "let (c, d) = pair(10.0)
[c, d]"
                    evalReq 4 "nb" "let s = a + c"
                    evalReq 5 "nb" "// the pair
let (a, b) = pair(7.0)
[a, b]"
                    evalReq 6 "nb" "s"; shutdownReq ]
        let name = "destructuring lets are distinct across cells and rebind in place"
        match responses with
        | [_; _; second; _; rebound; after] when code = 0
                                                 && second.Contains "\"value\":\"[10.0, 20.0]\""
                                                 && rebound.Contains "\"value\":\"[7.0, 14.0]\""
                                                 && after.Contains "\"value\":\"17.0\"" ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, responses: %A" code responses)

        // 4. Two notebooks, one serve process, the same name in both: the
        // sessions are keyed independently or this whole design is unusable.
        let (code, responses, _) =
            drive [ evalReq 1 "nbA" "let x: Int64 = 2"; evalReq 2 "nbB" "let x: Int64 = 99"
                    evalReq 3 "nbA" "x"; evalReq 4 "nbB" "x"; shutdownReq ]
        let name = "two sessions with clashing names do not leak into each other"
        match responses with
        | [_; _; a; b] when code = 0
                            && a.Contains "{\"name\":\"\",\"type\":\"Int64\",\"value\":\"2\"}"
                            && b.Contains "{\"name\":\"\",\"type\":\"Int64\",\"value\":\"99\"}" ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, responses: %A" code responses)

        // 5. resetSession is the notebook's "restart kernel": every prior
        // binding goes, and an unknown key is a no-op rather than an error
        // (restart fires before the first cell has ever run).
        let (code, responses, _) =
            drive [ evalReq 1 "nb" "let x: Int64 = 2"; resetReq 2 "nb"; evalReq 3 "nb" "x"
                    resetReq 4 "never-seen"; shutdownReq ]
        let name = "resetSession clears the session and tolerates unknown keys"
        match responses with
        | [_; ok; gone; unknown] when code = 0
                                      && ok = "{\"id\":2,\"ok\":true}"
                                      && gone.Contains "\"kept\":false"
                                      && gone.Contains "Unbound variable: x"
                                      && unknown = "{\"id\":4,\"ok\":true}" ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, responses: %A" code responses)

        // 6. A rejected candidate is data, not damage: diagnostics come back
        // in the CELL's coordinates (the error is on the submission's SECOND
        // line, four lines into the assembled session file), no bindings are
        // claimed, and the session evaluates afterwards exactly as before.
        let (code, responses, _) =
            drive [ evalReq 1 "nb" "let x: Int64 = 2"
                    evalReq 2 "nb" "let bad: Int64 = 1\nlet worse = undefined_name_xyz"
                    evalReq 3 "nb" "x + 1"; shutdownReq ]
        let name = "a rejected snippet reports cell-local spans and leaves the session intact"
        match responses with
        | [_; bad; after] when code = 0
                               && bad.Contains "\"kept\":false" && bad.Contains "\"bindings\":[]"
                               && bad.Contains "\"severity\":\"error\",\"line\":2,\"col\":13"
                               && bad.Contains "Unbound variable: undefined_name_xyz"
                               && not (bad.Contains "elsewhere in session")
                               && after.Contains "\"kept\":true"
                               && after.Contains "{\"name\":\"\",\"type\":\"Int64\",\"value\":\"3\"}" ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, responses: %A" code responses)

        // 7. Sessions share the loop with the editor's own checking. A check
        // in between must neither see the session nor disturb it -- each eval
        // re-lowers from its own snippet list, and typeCheck resets its
        // AsyncLocal channels on the way in.
        let tmpDir = Path.Combine(Path.GetTempPath(), "blade_ideeval_" + Guid.NewGuid().ToString("N"))
        Directory.CreateDirectory(tmpDir) |> ignore
        let otherPath = Path.Combine(tmpDir, "other.blade")
        let (code, responses, _) =
            drive [ evalReq 1 "nb" "let x: Int64 = 2"
                    checkReq 2 otherPath "let unrelated: Int64 = 41 + 1\n"
                    evalReq 3 "nb" "x + 1"; shutdownReq ]
        let name = "a check interleaved between two evals disturbs neither"
        match responses with
        | [_; checked_; after] when code = 0
                                    && checked_.Contains "\"id\":2" && checked_.Contains "\"tier\":\"fast\""
                                    && checked_.Contains "\"diagnostics\":[]"
                                    && checked_.Contains "\"name\":\"unrelated\""
                                    && not (checked_.Contains "\"name\":\"x\"")
                                    && after.Contains "{\"name\":\"\",\"type\":\"Int64\",\"value\":\"3\"}" ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, responses: %A" code responses)

        // 8. The remap's hard case. A rebind splices MID-session, so the
        // failure it causes can land in a LATER snippet -- a position with no
        // meaning in this cell. Those clamp to 1:1 and say where they really
        // came from, instead of squiggling an innocent line.
        let (code, responses, _) =
            drive [ evalReq 1 "nb" "let xs = Float64([1.0, 2.0, 3.0])"
                    evalReq 2 "nb" "let tot = reduce(xs, (+))"
                    evalReq 3 "nb" "let xs: Float64 = 1.0"
                    evalReq 4 "nb" "tot"; shutdownReq ]
        let name = "a rebind that breaks a LATER snippet clamps and says so"
        match responses with
        | [_; _; broken; after] when code = 0
                                     && broken.Contains "\"kept\":false"
                                     && broken.Contains "\"line\":1,\"col\":1,\"endLine\":1,\"endCol\":1"
                                     && broken.Contains "elsewhere in session: reduce()"
                                     // ...and the session still holds the ARRAY.
                                     && after.Contains "{\"name\":\"\",\"type\":\"Float64\",\"value\":\"6.0\"}" ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, responses: %A" code responses)

        // 9. The display cap travels with the value: a notebook shows what the
        // REPL shows, five entries per bracket level and then `...`.
        let (code, responses, _) =
            drive [ evalReq 1 "nb" "[1, 2, 3, 4, 5, 6, 7]"; shutdownReq ]
        let name = "binding values carry the REPL's display elision"
        match responses with
        | [r] when code = 0 && r.Contains "\"value\":\"[1, 2, 3, 4, 5, ...]\"" ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, responses: %A" code responses)

        // 10. Framing, on a response whose own content contains newlines: the
        // multi-line submission escapes INTO the line, never through it.
        let (code, responses, raw) =
            drive [ evalReq 1 "nb" "let a: Int64 = 1\nlet b = undefined_name_xyz"; shutdownReq ]
        let name = "an eval response is exactly one newline-terminated line"
        if code = 0 && responses.Length = 1 && raw.EndsWith "\n" && raw.Split('\n').Length = 2 then
            record name TH.Pass ""
        else
            record name TH.Fail $"{raw.Split('\n').Length} newline-separated parts"

        // 11. A function declaration is silent like any declaration; a bare
        // reference to it still carries the signature the REPL would have
        // echoed, answered from the declaration's own binding.
        // (`p` is unannotated, so generic: the signature is `(T) -> T`.)
        let (code, responses, _) =
            drive [ evalReq 1 "nb" "function twice(p) = p * 2"; evalReq 2 "nb" "twice"; shutdownReq ]
        let name = "a bare function reference reports its signature and no value"
        match responses with
        | [decl; probe] when code = 0
                             && decl.Contains "\"kept\":true" && decl.Contains "\"bindings\":[]"
                             && probe.Contains "{\"name\":\"twice\",\"type\":\"(T) -> T\",\"value\":\"\"}" ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, responses: %A" code responses)

        // 12. A :paste-shaped cell declares several names at once. All of them
        // bind -- silently. A later cell reads any of them back.
        let (code, responses, _) =
            drive [ evalReq 1 "nb" "let m: Int64 = 3\nlet n = m + 4"; evalReq 2 "nb" "n"; shutdownReq ]
        let name = "a multi-declaration cell is silent and binds every name"
        match responses with
        | [decls; probe] when code = 0
                              && decls.Contains "\"kept\":true" && decls.Contains "\"bindings\":[]"
                              && probe.Contains "{\"name\":\"\",\"type\":\"Int64\",\"value\":\"7\"}" ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, responses: %A" code responses)

        // 13. Malformed eval requests answer like every other malformed
        // request -- and an UNKNOWN cmd still errors, which is the capability
        // probe both sides of the extension/compiler skew rely on.
        let (code, responses, _) =
            drive [ "{\"id\":31,\"cmd\":\"eval\",\"session\":\"nb\"}"
                    "{\"id\":32,\"cmd\":\"eval\",\"source\":\"let x = 1\"}"
                    "{\"id\":33,\"cmd\":\"resetSession\"}"
                    "{\"id\":34,\"cmd\":\"evaluate\",\"session\":\"nb\",\"source\":\"let x = 1\"}"
                    evalReq 35 "nb" "let x: Int64 = 1"; shutdownReq ]
        let name = "incomplete eval requests error without stopping the loop"
        match responses with
        | [noSource; noSession; noKey; unknownCmd; good] when
                code = 0
                && noSource.Contains "\"id\":31" && noSource.Contains "requires a \\\"source\\\""
                && noSession.Contains "\"id\":32" && noSession.Contains "requires a \\\"session\\\""
                && noKey.Contains "\"id\":33" && noKey.Contains "requires a \\\"session\\\""
                && unknownCmd.Contains "\"id\":34" && unknownCmd.Contains "evaluate"
                && good.Contains "\"kept\":true" ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, responses: %A" code responses)

        // 14. A runtime guard is a real program fault, not a rejection: the
        // interpreter's output is authoritative (no g++ is consulted), the
        // snippet is still not kept, and the panic reaches the client as a
        // diagnostic as well as on stderr -- a client that builds its error
        // card from the first diagnostic would otherwise have nothing to say.
        // An arithmetic fault is POSITIONED: the panic names the operator's
        // line (`--> line 1`, cell coordinates), and the diagnostic is rebuilt
        // from it at that line (column 1 -- the panic carries no column).
        let (code, responses, _) =
            drive [ evalReq 1 "nb" "let z: Int64 = 1 / 0"; evalReq 2 "nb" "let ok: Int64 = 6"
                    evalReq 3 "nb" "ok"; shutdownReq ]
        let name = "a runtime panic is not kept and names itself"
        match responses with
        | [panic; after; probe] when code = 0
                                     && panic.Contains "\"kept\":false" && panic.Contains "\"exitCode\":1"
                                     && panic.Contains "\"lane\":\"interp\"" && panic.Contains "\"bindings\":[]"
                                     && panic.Contains "\"stderr\":\"error[BL8013]: integer division by zero\\n  --> line 1\""
                                     && panic.Contains "\"severity\":\"error\",\"line\":1,\"col\":1"
                                     && panic.Contains "integer division by zero"
                                     // The panic's CODE is the diagnostic's code,
                                     // and the message is not re-prefixed with it.
                                     && panic.Contains "\"code\":\"BL8013\""
                                     && not (panic.Contains "\"message\":\"error[")
                                     && after.Contains "\"kept\":true"
                                     && probe.Contains "{\"name\":\"\",\"type\":\"Int64\",\"value\":\"6\"}" ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, responses: %A" code responses)

        // 14b. ...and when the guard carries a span it is POSITIONED: the
        // `  --> file:line` the panic prints is remapped onto the cell (a
        // struct constraint reports its `where` line, the cell's 4th), and a
        // span in an EARLIER cell says "elsewhere in session" rather than
        // squiggling this one.
        let (code, responses, _) =
            drive [ evalReq 1 "nb" "let a: Float64 = 1.0\nstruct Pos {\n    v: Float64\n} where v >= 0.0\nlet p = Pos { v = a - 5.0 }"
                    evalReq 2 "nb2" "struct Pos {\n    v: Float64\n} where v >= 0.0"
                    evalReq 3 "nb2" "let p = Pos { v = -5.0 }"
                    shutdownReq ]
        let name = "a runtime panic is positioned at its cell line with its code"
        match responses with
        | [here; _; elsewhere] when code = 0
                       && here.Contains "\"kept\":false"
                       && here.Contains "\"severity\":\"error\",\"line\":4,"
                       && here.Contains "\"message\":\"Constraint violation in Pos\",\"code\":\"BL8001\""
                       && elsewhere.Contains "\"message\":\"elsewhere in session: Constraint violation in Pos\",\"code\":\"BL8001\"" ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, responses: %A" code responses)

        // 14c. ...and the STDERR text says the same thing the diagnostic does.
        // The panic prints `  --> <session file>:<session line>`: a temp path
        // the user never wrote and a line counted across every cell in the
        // session. Both are internal; the client is shown the cell's line.
        let name = "a runtime panic's stderr names the cell line, not the session file"
        match responses with
        | [here; _; elsewhere] when here.Contains "--> line 4"
                                    && elsewhere.Contains "--> elsewhere in session"
                                    && not (here.Contains "session.blade")
                                    && not (here.Contains Blade.ReplSession.sessionDirPrefix)
                                    && not (elsewhere.Contains "session.blade") ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "responses: %A" responses)

        // 15. MIXED CELLS. A notebook cell is prose-driven and routinely ends a
        // run of declarations with the expression that shows what they did.
        // Classified as one declaration the cell passed through whole and the
        // file grammar rejected its last line (BL1999 "Expected declaration");
        // classified as one expression its FIRST line would have been the thing
        // that failed. It is neither: it is three statements -- and the cell
        // displays exactly ONE value, its trailing expression's.
        let (code, responses, _) =
            drive [ evalReq 1 "nb" "let t1: Int64 = 2\nlet t2: Int64 = 3\nt1 + t2"
                    evalReq 2 "nb" "t2"; shutdownReq ]
        let name = "a cell mixing declarations with a trailing expression runs whole"
        match responses with
        | [mixed; after] when code = 0
                              && mixed.Contains "\"kept\":true" && mixed.Contains "\"diagnostics\":[]"
                              && mixed.Contains "\"bindings\":[{\"name\":\"\",\"type\":\"Int64\",\"value\":\"5\"}]"
                              // The declarations JOINED the session; only the
                              // expression was transient.
                              && after.Contains "{\"name\":\"\",\"type\":\"Int64\",\"value\":\"3\"}" ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, responses: %A" code responses)

        // 16. Interleaving: every statement runs where the user wrote it (the
        // mid-cell expression too -- its effects land), but only the FINAL
        // statement displays, and here the final statement is `r * 2`. A
        // whole-array `bindings` equality, because "exactly one echo" is the
        // property under test.
        let (code, responses, _) =
            drive [ evalReq 1 "nb" "let p: Int64 = 10\nlet q = p * 2\nq + 1\nlet r = q + p\nr * 2"
                    shutdownReq ]
        let name = "an interleaved cell displays only its final expression"
        let expectedOrder =
            "\"bindings\":[{\"name\":\"\",\"type\":\"Int64\",\"value\":\"60\"}]"
        match responses with
        | [r] when code = 0 && r.Contains "\"kept\":true" && r.Contains expectedOrder ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, responses: %A" code responses)

        // 17. The regression the split must not cause: an expression-only cell
        // still evaluates against the session without joining it. Only the
        // last expression displays; the earlier one runs for effect.
        let (code, responses, _) =
            drive [ evalReq 1 "nb" "let e1: Int64 = 4"; evalReq 2 "nb" "e1 + 1\ne1 * 2"
                    evalReq 3 "nb" "e1 + 1\ne1 * 2"; shutdownReq ]
        let name = "an expression-only cell echoes its final value and joins nothing"
        let finalValue =
            "\"bindings\":[{\"name\":\"\",\"type\":\"Int64\",\"value\":\"8\"}]"
        match responses with
        | [_; first; again] when code = 0
                                 && first.Contains "\"kept\":true" && first.Contains finalValue
                                 // Re-running echoes again rather than diffing
                                 // to silence -- nothing was kept to diff against.
                                 && again.Contains finalValue ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, responses: %A" code responses)

        // 18. Re-running a mixed cell REPLACES its earlier contribution. Each
        // declaration supersedes its own predecessor in place, so nothing is
        // declared twice (which would not compile) and the expressions -- being
        // transient -- leave no second copy behind either.
        let (code, responses, _) =
            drive [ evalReq 1 "nb" "let m: Int64 = 1\nlet n = m + 1\nn * 10"
                    evalReq 2 "nb" "let m: Int64 = 5\nlet n = m + 1\nn * 10"
                    evalReq 3 "nb" "n"; shutdownReq ]
        let name = "re-running a mixed cell replaces it instead of redeclaring it"
        match responses with
        | [first; again; after] when code = 0
                                     && first.Contains "{\"name\":\"\",\"type\":\"Int64\",\"value\":\"20\"}"
                                     && again.Contains "\"kept\":true"
                                     && again.Contains "\"diagnostics\":[]"
                                     && again.Contains "{\"name\":\"\",\"type\":\"Int64\",\"value\":\"60\"}"
                                     && after.Contains "{\"name\":\"\",\"type\":\"Int64\",\"value\":\"6\"}" ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, responses: %A" code responses)

        // 19. THE reason a mixed cell is split into statements rather than
        // wrapped in place. `bindingName` reads a snippet's FIRST name, so a
        // whole-cell snippet holding `g1` and `g2` answers to `g1` alone -- and
        // a later cell rebinding `g1` would supersede the snippet entire,
        // taking `g2` down with it and leaving every downstream cell unbound.
        let (code, responses, _) =
            drive [ evalReq 1 "nb" "let g1: Int64 = 1\nlet g2: Int64 = 2\ng1 + g2"
                    evalReq 2 "nb" "let mut g1: Int64 = 7"
                    evalReq 3 "nb" "g1 + g2"; shutdownReq ]
        let name = "rebinding one name of a mixed cell leaves its other names standing"
        match responses with
        | [_; rebind; after] when code = 0
                                  && rebind.Contains "\"kept\":true"
                                  && after.Contains "{\"name\":\"\",\"type\":\"Int64\",\"value\":\"9\"}" ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, responses: %A" code responses)

        // 20. A call for EFFECT is a statement too. Its hidden wrapper is a
        // binding whose value is the call, so the call runs where it was
        // written and its `mut` write lands in the caller's buffer -- which the
        // read on the next line of the SAME cell has to see.
        let (code, responses, _) =
            drive [ evalReq 1 "nb"
                        ("let mut buf = Float64([0.0, 0.0, 0.0])\n"
                         + "function fill(out: mut Array<Float64 like Idx<3>>) = {\n"
                         + "    out(0) += 1.5\n}\nfill(buf)\nbuf")
                    shutdownReq ]
        let name = "a call-for-effect statement mutates what the next statement reads"
        match responses with
        | [r] when code = 0 && r.Contains "\"kept\":true"
                   && r.Contains "{\"name\":\"\",\"type\":\"Array<Float64 like Idx<3>>\",\"value\":\"[1.5, 0.0, 0.0]\"}" ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, responses: %A" code responses)

        // 21. The split's other half: a newline the PARSER goes on to skip is
        // not a statement boundary. A `where` clause on its own line is the
        // shape that proves it -- split there and both halves are nonsense.
        let (code, responses, _) =
            drive [ evalReq 1 "nb"
                        ("function csum(a: T^1, b: T^1)\nwhere comm(a, b) = {\n    a + b\n}\n"
                         + "csum(Float64([1.0, 2.0]), Float64([3.0, 4.0]))")
                    shutdownReq ]
        let name = "a where clause on its own line does not start a new statement"
        match responses with
        | [r] when code = 0 && r.Contains "\"kept\":true"
                   && r.Contains "\"value\":\"[4.0, 6.0]\"" ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, responses: %A" code responses)

        // 22. Same rule over a recursive array, whose `match`/`|` arms all sit
        // at depth 0 -- plus the name it binds. `let rec` is a `let` with a
        // modifier, and while `bindingNameRe` did not spell `rec` the notebook
        // echoed a binding literally called `rec`, with no type and no value.
        let (code, responses, _) =
            drive [ evalReq 1 "nb"
                        ("let rec seq: Array<Float64 like Idx<4>> =\n    match seq with\n"
                         + "    | zero -> zero\n    | zero :: s -> zero :: 1.0\n"
                         + "    | prefix :: n -> prefix :: prefix(n - 1) * 0.5 + 1.0\n"
                         + "reduce(seq, (+))")
                    evalReq 2 "nb" "seq"; shutdownReq ]
        let name = "a let rec statement stays whole and binds its own name"
        match responses with
        | [r; probe] when code = 0 && r.Contains "\"kept\":true"
                          && not (r.Contains "\"name\":\"rec\"")
                          && r.Contains "{\"name\":\"\",\"type\":\"Float64\",\"value\":\"6.125\"}"
                          // The rebindable name is `seq`, not `rec`: a later
                          // bare-identifier cell reads the array back.
                          && probe.Contains "{\"name\":\"\",\"type\":\"Array<Float64 like Idx<4>>\"" ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, responses: %A" code responses)

        // 23. `()` subscripts an array in Blade (`[]` is tuple access), so an
        // element write is `arr(0) = ...`. Missing from the reassignment
        // pattern it read as a bare expression, was wrapped in a TRANSIENT
        // binding, and its write left the session with the wrapper.
        let (code, responses, _) =
            drive [ evalReq 1 "nb" "let arr = Float64([1.0, 2.0, 3.0])\narr(0) = 9.0"
                    evalReq 2 "nb" "arr"; shutdownReq ]
        let name = "an element write is a reassignment and persists in the session"
        match responses with
        | [write; after] when code = 0
                              && write.Contains "\"kept\":true"
                              // A reassignment is a statement: silent, and the
                              // write persists for the next cell to read.
                              && write.Contains "\"bindings\":[]"
                              && after.Contains "\"value\":\"[9.0, 2.0, 3.0]\"" ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, responses: %A" code responses)

        // 24. A mixed cell that FAILS is still a rejection like any other: no
        // bindings claimed, the session untouched, and the diagnostic in the
        // CELL's coordinates -- which is what the per-statement placements are
        // for, since each statement is now its own snippet in the session file.
        let (code, responses, _) =
            drive [ evalReq 1 "nb" "let keepme: Int64 = 1"
                    evalReq 2 "nb" "let bad1: Int64 = 1\nlet bad2 = undefined_name_xyz + 1\nbad1"
                    evalReq 3 "nb" "keepme"; shutdownReq ]
        let name = "a failing mixed cell reports cell-local spans and keeps nothing"
        match responses with
        | [_; bad; after] when code = 0
                               && bad.Contains "\"kept\":false" && bad.Contains "\"bindings\":[]"
                               && bad.Contains "\"severity\":\"error\",\"line\":2,\"col\":12"
                               && not (bad.Contains "elsewhere in session")
                               && after.Contains "{\"name\":\"\",\"type\":\"Int64\",\"value\":\"1\"}" ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, responses: %A" code responses)

        // 25. A cell containing only the NAME of a generic kernel. The cell
        // lowers to a function-VALUE binding, which was a reachability root for
        // dead-polymorph elimination -- so it kept the generic and everything
        // its body calls alive with no call site to pin the type vars, and the
        // cell came back with a spray of BL6001 "unresolved type variable"
        // errors naming `mean` and two lifted lambdas. A cell that echoes a
        // function must not be able to fail IR validation.
        //
        // What is pinned is the CONTRACT, not the spelling of the rendered
        // type: the cell succeeds and carries NO diagnostics. The bare
        // reference pins the type echo the checker produces, which is what a
        // client actually displays.
        let (code, responses, _) =
            drive [ evalReq 1 "nb" "from stats import mean"
                    evalReq 2 "nb" "function covariance(a: T^1, b: T^1) where comm(a, b) = { (a - mean(a)) * (b - mean(b)) }"
                    evalReq 3 "nb" "covariance"
                    evalReq 4 "nb" "let after: Int64 = 6"
                    shutdownReq ]
        let name = "a bare reference to an unapplied generic echoes without diagnostics"
        match responses with
        | [_; decl; bare; after] when code = 0
                                      && decl.Contains "\"diagnostics\":[]"
                                      && bare.Contains "\"exitCode\":0"
                                      && bare.Contains "\"diagnostics\":[]"
                                      // stats.mean returns its row's element type
                                      // (decision 4 of deep review 2), so the
                                      // result is a row of the operands' own type.
                                      && bare.Contains "{\"name\":\"covariance\",\"type\":\"(T^1, T^1) -> T^1\",\"value\":\"\"}"
                                      && not (bare.Contains "BL6001")
                                      // The session survives it: a later cell
                                      // still evaluates against the same state.
                                      && after.Contains "\"kept\":true" ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, responses: %A" code responses)

        // 26. ...and it PRESENTS like the declaration it echoes. A bare
        // function reference is answered from the declaration's own binding --
        // its name, and the checker's rendering of the signature -- because
        // there is nothing else worth showing: the value has no printable form
        // and the transient wrapper's own IR type (`Arrow<T, T -> T>`) is the
        // engine's bookkeeping, not an answer to the question asked.
        //
        // Three spellings of the same request had three different answers.
        // `covariance` took the declaration path; `covariance // note` -- which
        // is how quickstart-1 section 10 writes it -- failed `identRe` against
        // the RAW text and fell through to the wrapper, reporting anonymously
        // and in raw IR; and `// note` ABOVE the name put the hidden `let it =`
        // on the comment line, where it swallowed the expression below and the
        // cell died with BL1999. All three now read as the declaration.
        let (code, responses, _) =
            drive [ evalReq 1 "nb" "function poly(a: T^1, b: T^1) where comm(a, b) = a + b"
                    evalReq 2 "nb" "poly"
                    evalReq 3 "nb" "poly   // : the commented spelling"
                    evalReq 4 "nb" "// a note above it\npoly"
                    evalReq 5 "nb" "function conc(x: Float64) -> Float64 = x + 1.0\nconc"
                    evalReq 6 "nb" "let plainval: Int64 = 6\nplainval"
                    shutdownReq ]
        let name = "a bare function reference echoes the declaration, comments and all"
        let pretty = "{\"name\":\"poly\",\"type\":\"(T^1, T^1) -> T^1\",\"value\":\"\"}"
        match responses with
        | [_; bare; commented; noted; mixed; valueCell] when code = 0
                    && bare.Contains pretty && commented.Contains pretty
                    && noted.Contains pretty && noted.Contains "\"diagnostics\":[]"
                    // The same rule inside a MIXED cell, where the echo is one
                    // statement among several -- and reported ONCE, not twice,
                    // though two statements name it.
                    && mixed.Contains "\"bindings\":[{\"name\":\"conc\",\"type\":\"(Float64) -> Float64\",\"value\":\"\"}]"
                    // A bare identifier naming a VALUE keeps the anonymous
                    // echo: it has a printed value, which is the thing asked for.
                    && valueCell.Contains "{\"name\":\"\",\"type\":\"Int64\",\"value\":\"6\"}" ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, responses: %A" code responses)

        // 27. STREAMED DISPLAY FRAMES (display-frames.md section 3). A cell
        // that runs for minutes wants its plot moving while it runs, so a
        // frame carrying the live-plot stream mime is forwarded the instant it
        // is produced as an out-of-band event line -- which the client parses
        // BEFORE the pending-id lookup, so it never settles the request.
        //
        // Three things are pinned, and the third is the one that costs if it
        // is wrong: the event line's exact shape, that a NON-stream frame is
        // untouched and still arrives in the response's `display` array, and
        // that a streamed frame is NOT also in that array. Section 3 forbids
        // delivering one frame twice, and the panel would draw it twice.
        let streamCell =
            "import display as d\nlet ok = d.emit_id(\"application/vnd.blade.plotstream.v1+json\", \"chan\", "
            + "\"{\\\"channel\\\":\\\"chan\\\",\\\"epoch\\\":-1,\\\"x\\\":[0],\\\"y\\\":[1]}\", "
            + "\"{\\\"stream\\\":true,\\\"backend\\\":\\\"plotly\\\"}\")"
        let plainCell =
            "import display as d\nlet png = d.emit(\"image/png\", \"AA==\")"
        let (code, responses, _) =
            drive [ evalReq 1 "nb" streamCell; evalReq 2 "nb" plainCell; shutdownReq ]
        let name = "a stream frame is forwarded live as an event line, not in display[]"
        let expectedEvent =
            "{\"event\":\"display\",\"id\":1,\"frame\":"
            + "{\"v\":1,\"mime\":\"application/vnd.blade.plotstream.v1+json\",\"encoding\":\"json\","
            + "\"data\":{\"channel\":\"chan\",\"epoch\":-1,\"x\":[0],\"y\":[1]},"
            + "\"meta\":{\"id\":\"chan\",\"stream\":true,\"backend\":\"plotly\"}}}"
        match responses with
        // The event precedes the response it belongs to: it is written as the
        // program runs, and the response only exists once the run is over.
        | [ev; streamed; replayEv; plain] when code = 0
                                               && ev = expectedEvent
                                               && streamed.Contains "\"id\":1" && streamed.Contains "\"kept\":true"
                                               && not (streamed.Contains "display")
                                               // A session re-runs every kept
                                               // cell, so eval 2 re-emits cell
                                               // 1's frame -- forwarded again
                                               // under ITS id. The id is
                                               // stable, so the panel merges
                                               // rather than appending.
                                               && replayEv.StartsWith "{\"event\":\"display\",\"id\":2,"
                                               && replayEv.Contains "\"id\":\"chan\""
                                               && plain.Contains "\"display\":[{\"v\":1,\"mime\":\"image/png\""
                                               && not (plain.Contains "plotstream") ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, responses: %A" code responses)

        // 28. THE SESSION MEMO across fresh domain elaboration. A cell whose
        // only novelty is a new `ml.*` op config makes MLElaborate splice its
        // generated function at the FRONT of the module, which shifts every
        // later declaration's lowering-pass SSA ids -- including the index-type
        // `Id`s inside an earlier ARRAY binding's type. The memo's type guard
        // compared those ids, so the whole session's arrays re-ran: measured at
        // 17 s/cell in a real notebook, and invisible from the outside, since a
        // memo hit and a recompute print the same value. `ad.grad` never showed
        // it because Grad splices each derivative beside its ROOT declaration
        // rather than at the front.
        //
        // Pinned on the adoption counts, because there is no other observable.
        // The last eval's tally is the one that survives to be read.
        let mlCell = "let static s2 = [(0, 0, 2)]\nlet lout = ml.linear(s2, s2, [2.0, 1.0, 0.0, 3.0], [5.0, 7.0])"
        let (code, responses, _) =
            drive [ evalReq 1 "nb" "import ml as ml"
                    evalReq 2 "nb" "let base_a = Float64([1.0, 2.0, 3.0])"
                    evalReq 3 "nb" mlCell
                    shutdownReq ]
        let adopted = Blade.Interp.Run.lastMemoAdopted
        let evaluated = Blade.Interp.Run.lastMemoEvaluated
        let name = "a new ml.* op in a later cell keeps the earlier binding's memo"
        match responses with
        | [_; _; ml] when code = 0 && ml.Contains "\"kept\":true" && ml.Contains "\"exitCode\":0"
                          // base_a adopted (initializer skipped); the ml cell's
                          // `lout` is the only one evaluated: its spec `s2` is
                          // read by the compiler alone, and is not lowered
                          // (Lowering.withoutUnreadTables).
                          && adopted = 1 && evaluated = 1 ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, adopted %d, evaluated %d, responses: %A"
                                        code adopted evaluated responses)

        // ...and a spec nobody reads costs the cells after it nothing either: both
        // stored bindings are adopted, and only the new one runs. It prints since
        // G865, so a program keeps it; a session prints what a cell asks for, and
        // asked for here it is lowered and has its value.
        let (code, responses, _) =
            drive [ evalReq 1 "nb" "import ml as ml"
                    evalReq 2 "nb" "let base_a = Float64([1.0, 2.0, 3.0])"
                    evalReq 3 "nb" mlCell
                    evalReq 4 "nb" "let later: Int64 = 7"
                    shutdownReq ]
        let adopted = Blade.Interp.Run.lastMemoAdopted
        let evaluated = Blade.Interp.Run.lastMemoEvaluated
        let name = "a static spec nobody reads costs a later cell no evaluation"
        match responses with
        | [_; _; _; later] when code = 0 && later.Contains "\"kept\":true" && adopted = 2 && evaluated = 1 ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, adopted %d, evaluated %d, responses: %s"
                                        code adopted evaluated (String.concat " | " responses))
        let (code, responses, _) =
            drive [ evalReq 1 "nb" "let static s2 = [(0, 0, 2)]\nlet static label = \"odd\""
                    evalReq 2 "nb" "s2"
                    evalReq 3 "nb" "label"
                    shutdownReq ]
        let name = "a cell that asks for a static table gets its value"
        match responses with
        | [_; spec; label] when code = 0 && spec.Contains "\"value\":\"[(0, 0, 2)]\"" && label.Contains "\"value\":\"odd\"" ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, responses: %s" code (String.concat " | " responses))

        // ...and the value it kept is still the right one. Adoption is only
        // worth anything if the skipped initializer would have produced this.
        let (code, responses, _) =
            drive [ evalReq 1 "nb" "import ml as ml"
                    evalReq 2 "nb" "let base_a = Float64([1.0, 2.0, 3.0])"
                    evalReq 3 "nb" mlCell
                    evalReq 4 "nb" "base_a"
                    shutdownReq ]
        let name = "a binding adopted across ml elaboration still reads back correctly"
        match responses with
        | [_; _; _; readback] when code = 0
                                   && readback.Contains "\"value\":\"[1.0, 2.0, 3.0]\"" ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, responses: %A" code responses)

        // 29. The negative control for 28, and the line the fix must not
        // cross: a REBIND splices in place, so the cached snippet range no
        // longer matches and the whole memo goes. Shape agreement is not
        // permission to reuse a value whose defining text changed.
        let (code, responses, _) =
            drive [ evalReq 1 "nb" "let base_a = Float64([1.0, 2.0, 3.0])"
                    evalReq 2 "nb" "let derived = reduce(base_a, (+))"
                    evalReq 3 "nb" "let base_a = Float64([4.0, 5.0, 6.0])"
                    shutdownReq ]
        let adopted = Blade.Interp.Run.lastMemoAdopted
        let name = "editing an earlier binding still drops the memo"
        match responses with
        | [_; _; rebind] when code = 0 && rebind.Contains "\"kept\":true" && adopted = 0 ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, adopted %d, responses: %A" code adopted responses)

        // ...and the dependent recomputes off the NEW value, not the cached one.
        let (code, responses, _) =
            drive [ evalReq 1 "nb" "let base_a = Float64([1.0, 2.0, 3.0])"
                    evalReq 2 "nb" "let derived = reduce(base_a, (+))"
                    evalReq 3 "nb" "let base_a = Float64([4.0, 5.0, 6.0])"
                    evalReq 4 "nb" "derived"
                    shutdownReq ]
        let name = "a dependent of an edited binding recomputes from the new value"
        match responses with
        | [_; _; _; readback] when code = 0 && readback.Contains "\"value\":\"15.0\"" ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, responses: %A" code responses)

        // 30. FRAME REPLAY. A binding that emits a display frame used to be
        // barred from the memo outright: it had to re-run so it could re-emit,
        // which made every plot in a session a fixed tax on EVERY later cell's
        // evaluation -- on a notebook that renders, most of the wall clock.
        // Now the frames travel in the memo beside the value and are replayed
        // in the binding's own position, so the plot costs nothing and the
        // run's frame sequence is the one it would have computed.
        //
        // Pinned on the adoption tally, because a memo hit and a recompute
        // produce the same frame -- which is the point, and the reason this
        // needs a counter to observe at all.
        let plotCell = "import display as d
let pic = d.emit(\"image/png\", \"AA==\")"
        let (code, responses, _) =
            drive [ evalReq 1 "nb" "let seed = Float64([1.0, 2.0, 3.0])"
                    evalReq 2 "nb" plotCell
                    evalReq 3 "nb" "let tail_v = reduce(seed, (+))"
                    shutdownReq ]
        let adopted = Blade.Interp.Run.lastMemoAdopted
        let name = "a plot binding is adopted from the memo and its frame replayed"
        match responses with
        // seed and pic both adopted -- the emitter no longer forces a re-run --
        // and the replayed frame still reaches the response's display array.
        | [_; _; last] when code = 0 && last.Contains "\"kept\":true"
                           && adopted = 2
                           && last.Contains "\"display\":[{\"v\":1,\"mime\":\"image/png\"" ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, adopted %d, responses: %A"
                                        code adopted responses)

        // ...and the line the replay must not cross. A cached PICTURE is as
        // stale as a cached value the moment the text above it changes: edit
        // the cell the plot reads and the memo must go, frames included, or
        // the panel shows a render of data no longer in the session. Pinned on
        // the tally rather than the frame, because `adopted = 0` says the
        // stronger thing -- nothing was reused, so nothing COULD be stale.
        let readingPlot =
            "import display as d
let total = reduce(seed, (+))
let shown = d.emit(\"image/png\", \"AA==\")"
        let (code, responses, _) =
            drive [ evalReq 1 "nb" "let seed = Float64([1.0, 2.0, 3.0])"
                    evalReq 2 "nb" readingPlot
                    evalReq 3 "nb" "let seed = Float64([10.0, 20.0, 30.0])"
                    shutdownReq ]
        let adopted = Blade.Interp.Run.lastMemoAdopted
        let name = "editing the data under a plot drops its cached frame too"
        match responses with
        | [_; _; rebind] when code = 0 && rebind.Contains "\"kept\":true" && adopted = 0 ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, adopted %d, responses: %A"
                                        code adopted responses)

        // ...and the replayed frame is the one the run would have computed,
        // not merely A frame: same id, same bytes, in the same position.
        let (code, responses, _) =
            drive [ evalReq 1 "nb" plotCell; shutdownReq ]
        let firstRun = responses |> List.tryHead |> Option.defaultValue ""
        let (code2, responses2, _) =
            drive [ evalReq 1 "nb" plotCell
                    evalReq 2 "nb" "let unrelated: Int64 = 1"
                    shutdownReq ]
        let name = "a replayed frame is byte-identical to the computed one"
        // Just the display array: the rest of the response legitimately
        // differs between the two evals (the second binds `unrelated`), and
        // the frame payload here carries no `]` of its own to confuse this.
        let frameOf (r: string) =
            let i = r.IndexOf "\"display\":["
            if i < 0 then "" else
            let j = r.IndexOf("]", i)
            if j < 0 then "" else r.Substring(i, j - i + 1)
        match responses2 with
        | [_; second] when code = 0 && code2 = 0
                           && frameOf firstRun <> ""
                           && frameOf second = frameOf firstRun ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d/%d, first %s, second %A"
                                        code code2 (frameOf firstRun) responses2)

        // 31. A MIXED cell with a MID-CELL expression. The cell runs as
        // `[a; it = a; b]` but commits `[a; b]`, so the next candidate never
        // lined up with the run's own snippet list: the prefix test matched
        // through `a`, called `b` dropped, and recomputed it -- measured at
        // 20-25 s under the plot cell after a training cell. The memo now
        // knows which of its snippets were transient and skips them, so `seed`,
        // `a` and `b` are all adopted and only the new cell's binding runs.
        let midCell = "let a = reduce(seed, (+))\na\nlet b = a * 2.0"
        let (code, responses, _) =
            drive [ evalReq 1 "nb" "let seed = Float64([1.0, 2.0, 3.0])"
                    evalReq 2 "nb" midCell
                    evalReq 3 "nb" "let c = b + 1.0"
                    shutdownReq ]
        let adopted = Blade.Interp.Run.lastMemoAdopted
        let evaluated = Blade.Interp.Run.lastMemoEvaluated
        let name = "a mid-cell expression does not drop the cell's later bindings from the memo"
        match responses with
        | [_; _; last] when code = 0 && last.Contains "\"kept\":true" && adopted = 3 && evaluated = 1 ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, adopted %d, evaluated %d, responses: %A"
                                        code adopted evaluated responses)

        // ...and the adopted values are the ones the cell computed.
        let (code, responses, _) =
            drive [ evalReq 1 "nb" "let seed = Float64([1.0, 2.0, 3.0])"
                    evalReq 2 "nb" midCell
                    evalReq 3 "nb" "let c = b + 1.0\nc"
                    shutdownReq ]
        let name = "bindings adopted past a mid-cell expression read back correctly"
        match responses with
        | [_; _; readback] when code = 0 && readback.Contains "\"value\":\"13.0\"" ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, responses: %A" code responses)

        // ...and a mid-cell expression that WRITES is a statement of the cell
        // (formalism 10.2, "In a session"): it stays in the session, so its run
        // is reusable like any other's.
        let pokeCell =
            "let mut buf = Float64([0.0, 0.0, 0.0])\n"
            + "function fill(out: mut Array<Float64 like Idx<3>>) = {\n"
            + "    out(0) += 1.5\n}\nfill(buf)\nlet after = buf(0)"
        let (code, responses, _) =
            drive [ evalReq 1 "nb" pokeCell
                    evalReq 2 "nb" "let d = after + 1.0\nd"
                    evalReq 3 "nb" "buf"
                    shutdownReq ]
        let name = "a mid-cell expression that writes through mut stays in the session"
        match responses with
        | [_; d; buf] when code = 0 && d.Contains "\"value\":\"2.5\"" && buf.Contains "\"value\":\"[1.5, 0.0, 0.0]\"" ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, responses: %A" code responses)

        // 31d. WHAT A SESSION KEEPS (gaps G850, G870, G892; the owner's rule of
        // 2026-12-24): a write to a session variable stays written for every
        // later cell, however it is spelled and whatever the variable's
        // storage, in the interpreter's lane and in the compiled one; a call
        // runs once; and an expression that only computes is not kept.
        // `expected`: per cell, the value the cell shows ("" = not judged).
        let keeps (name: string) (lane: string) (cells: (string * string) list) =
            let (code, responses, _) =
                drive ((cells |> List.mapi (fun i (source, _) -> evalReq (i + 1) "nb" source)) @ [ shutdownReq ])
            let right =
                code = 0 && responses.Length = cells.Length
                && List.forall2 (fun (r: string) (_, value: string) ->
                    r.Contains "\"exitCode\":0" && r.Contains $"\"lane\":\"{lane}\""
                    && (value = "" || r.Contains $"\"value\":\"{value}\"")) responses cells
            if right then record name TH.Pass ""
            else record name TH.Fail (sprintf "exit %d, responses: %s" code (String.concat "\n" responses))
        let dense = "let mut a: Array<Int64 like Idx<3>> = [1, 2, 3]"
        let poke = "function poke() -> Int64 = { a(0) = a(0) + 10; a(0) }"
        let compoundCell =
            "type R = Idx<3>\nlet g: Array<Bool like R> = [true, false, true]\n"
            + "let v: Array<Int64 like R> = [1, 2, 3]\nlet mut c = compound(v, g)"
        let sparseCell =
            "let vals: Array<Int64 like Idx<3>> = [1, 2, 3]\n"
            + "let keys: Array<(Int64, Int64) like Idx<3>> = [(0, 0), (0, 1), (2, 1)]\nlet mut s = sparse(vals, keys)"
        keeps "session: an element of a compound array stays written" "interp"
            [ compoundCell, ""; "c(2) = 100", ""; "c", "[1, 100]"; "reduce(c, (+))", "101" ]
        keeps "session: an element of a sparse array stays written" "interp"
            [ sparseCell, ""; "s((0, 1)) = 5", ""; "s((0, 1))", "5"; "reduce(s, (+))", "9" ]
        keeps "session: a cell's last call runs once" "interp"
            [ dense + "\nfunction snap(x: mut Array<Int64 like Idx<3>>) -> Array<Int64 like Idx<3>> = { x(0) = x(0) + 1; x }", ""
              "let r = snap(a)", ""; "a", "[2, 2, 3]"; "r", "[2, 2, 3]"; "a", "[2, 2, 3]" ]
        keeps "session: a call that writes is a statement" "interp"
            [ dense + "\n" + poke, ""; "poke()", "11"; "a", "[11, 2, 3]" ]
        keeps "session: a call that writes its mut argument is a statement" "interp"
            [ dense + "\nfunction bump(x: mut Array<Int64 like Idx<3>>) -> Int64 = { x(0) = x(0) + 10; x(0) }", ""
              "bump(a)", "11"; "a", "[11, 2, 3]" ]
        keeps "session: a block that writes is a statement" "interp"
            [ dense, ""; "{ a(0) = 7\n  a(0) }", "7"; "a", "[7, 2, 3]" ]
        keeps "session: a call that writes a compound array is a statement" "interp"
            [ compoundCell + "\nfunction put(k: Int64) -> Int64 = { c(2) = k; c(2) }", ""; "put(100)", "100"; "c", "[1, 100]" ]
        keeps "session: running a writing cell twice writes twice" "interp"
            [ dense + "\n" + poke, ""; "poke()", "11"; "poke()", "21"; "a", "[21, 2, 3]" ]
        keeps "session: a write by a call survives an earlier cell's new definition" "interp"
            [ dense, ""; poke, ""; "poke()", "11"; "let mut a: Array<Int64 like Idx<3>> = [5, 6, 7]", ""; "a", "[15, 6, 7]" ]
        keeps "session: a user's `it` does not replace a kept write" "interp"
            [ dense + "\n" + poke, ""; "poke()", "11"; "let it = 5", ""; "a", "[11, 2, 3]"; "it", "5" ]
        keeps "session: a new definition of a binding whose call wrote takes the write along" "interp"
            [ dense + "\n" + poke, ""; "let r = poke()", ""; "a", "[11, 2, 3]"; "let r = 7", ""; "a", "[1, 2, 3]" ]
        keeps "session: an expression that only computes is not kept" "interp"
            [ "function sq(x: Int64) -> Int64 = { let mut t = x; t = t * x; t }", ""; "sq(3)", "9"; "let it = 5", ""; "sq(4)", "16"; "it", "5" ]
        keeps "session: a subscript that is a call is still an assignment" "interp"
            [ dense + "\nfunction at(i: Int64) -> Int64 = i + 1", ""; "a(at(0)) = 5", ""; "a", "[1, 5, 3]" ]
        // (the interpreter declines `fill_random(mod)`, whose cells are C's `rand() % mod`: the
        // compiled lane runs the session. InterpDiff.interpExpectedUnsupported pins the decline.)
        keeps "session, compiled lane: writes stay, an assignment's and a call's" "gpp"
            [ sparseCell + "\nlet d: Array<Int64 like Idx<3>> = fill_random(10)\n" + dense + "\nfunction put(k: Int64) -> Int64 = { s((0, 1)) = k; s((0, 1)) }", ""
              "s((0, 1)) = 5", ""; "s((0, 1))", "5"; "put(50)", "50"; "s((0, 1))", "50"; "a", "[1, 2, 3]" ]
        // An array of more cells than the interpreter holds is refused, so the session
        // runs it compiled: its length was cut to 32 bits instead (gap G736).
        let refused =
            try Blade.Interp.ArrayOps.allocDense (Blade.Types.IRTScalar Blade.Types.ETInt64) [] [| 65536L; 65537L |] |> ignore; false
            with Blade.Interp.ArrayOps.ArrayOpUnsupported _ -> true
        if refused then record "interpreter: an array past Int32 cells is refused" TH.Pass ""
        else record "interpreter: an array past Int32 cells is refused" TH.Fail "it was allocated at a cut length"

        // 32. THE BORROW IN A SESSION (D14, gap G311; formalism 10.2 "In a
        // session"). A session is judged as one program -- the file's rule,
        // exactly -- so these pin WHICH sessions are refused (that must not
        // move) and, where the write, the binding and the use are in different
        // cells, that the refusal is reported in the cell being run, names the
        // other cell, and carries it as `related` data.
        let evalCell (id: int) (session: string) (source: string) (cell: string) =
            $"{{\"id\":{id},\"cmd\":\"eval\",\"session\":\"{(esc session)}\",\"source\":\"{(esc source)}\",\"cell\":\"{(esc cell)}\"}}"
        let bx = "let mut x: Array<Float64 like Idx<3>> = [1.0, 2.0, 3.0]"
        let bg = "let g = method_for(x) <@> lambda(v) -> v * 2.0"
        let bw = "x(0) = 5.0"
        let fileWording = "an uncomputed value bound over it before the write"
        // 32a. A kept cell reads g at top level, so g is used to the session's
        // end: a later cell's write under it is refused AT THE WRITE, in that
        // cell's coordinates, naming the labelled cell that bound g.
        let (code, responses, _) =
            drive [ evalCell 1 "nb" bx "1"; evalCell 2 "nb" bg "2"; evalCell 3 "nb" "let h = g(0)" "3"
                    evalCell 4 "nb" bw "4"; evalCell 5 "nb" "h" "5"; shutdownReq ]
        let name = "borrow, cross-cell: the write is refused in its own cell, naming the binding cell"
        match responses with
        | [_; _; _; w; after] when code = 0
                                   && w.Contains "\"kept\":false" && w.Contains "\"code\":\"BL4005\""
                                   && w.Contains "\"line\":1,\"col\":1,\"endLine\":1,\"endCol\":11"
                                   && w.Contains "a write to `x` in this cell while `g`, bound uncomputed in cell 2 (line 1)"
                                   && w.Contains "so it stays in use to the session's end"
                                   && w.Contains "in cell 2; run that cell again, then this one"
                                   && w.Contains "\"related\":[{\"message\":\"`g` is bound here, uncomputed\",\"input\":2,\"cell\":\"2\",\"line\":1,\"col\":1,"
                                   && not (w.Contains "elsewhere in session")
                                   && not (w.Contains fileWording)
                                   && after.Contains "{\"name\":\"\",\"type\":\"Float64\",\"value\":\"2.0\"}" ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, responses: %A" code responses)

        // 32b. The same refusal from the REPL's side of the engine: no label,
        // the `input` noun -- the other cell is named by its line's text.
        let replName = "borrow, cross-cell, REPL wording: the other input is quoted"
        let probe = Blade.ReplSession.ReplSession(entryDir)
        try
            probe.Noun <- "input"
            let declare (text: string) =
                probe.BeginSubmission None
                let (cand, idx) = probe.DeclarationCandidate text
                match probe.EvalCandidate(cand, None, None, ignore, [ { Index = idx; Prefix = 0; PrefixRow = 0; SubLine = 1 } ]) with
                | Blade.ReplSession.CandidateRan r when r.ExitCode = 0 -> probe.Commit cand; true
                | _ -> false
            let ok = declare bx && declare bg && declare "let h = g(0)"
            probe.BeginSubmission None
            let (cand, idx, hidden, row) = probe.AssignmentCandidate bw
            let placed : Blade.ReplSession.Placement = { Index = idx; Prefix = $"let {hidden} = ".Length; PrefixRow = row; SubLine = 1 }
            // the write's line in the assembled session (snippets joined by a blank line)
            let writeLine = 1 + (cand |> Seq.take idx |> Seq.sumBy (fun s -> s.Split('\n').Length + 1))
            match probe.EvalCandidate(cand, None, None, ignore, [ placed ]) with
            | Blade.ReplSession.CandidateRejected (_, [ d ], _)
                when ok && d.Code = "BL4005"
                     && d.Message.Contains $"a write to `x` in this input while `g`, bound uncomputed in an earlier input (line 1: `{bg}`)"
                     && d.Message.Contains "in that input; run it again, then this one"
                     // reported at the write the REPL is showing
                     && d.Span.StartLine = writeLine ->
                record replName TH.Pass ""
            | other -> record replName TH.Fail (sprintf "declared %b, outcome %A" ok other)
        finally probe.Cleanup()

        // 32c. G311's shape: an earlier cell WROTE x while nothing used g (a
        // bare `g` cell is not kept, so the write was accepted); this cell
        // READS g, so this cell is refused -- reported at the read, in this
        // cell, with the write's cell named and linked. Unlabelled cells: the
        // other places are quoted, and `related` carries the submission ordinals.
        let (code, responses, _) =
            drive [ evalReq 1 "nb" bx; evalReq 2 "nb" bg; evalReq 3 "nb" "g"; evalReq 4 "nb" bw
                    evalReq 5 "nb" "let c = g |> compute"; evalReq 6 "nb" bw; shutdownReq ]
        let name = "borrow, cross-cell: a read after an earlier cell's write is refused at the read"
        match responses with
        | [_; _; shown; written; read; again] when code = 0
                                                   && shown.Contains "\"kept\":true"
                                                   && written.Contains "\"kept\":true"
                                                   && read.Contains "\"kept\":false" && read.Contains "\"code\":\"BL4005\""
                                                   && read.Contains "\"line\":1,\"col\":1,"
                                                   && read.Contains "a write to `x` in an earlier cell (line 1: `x(0) = 5.0`) while `g`, bound uncomputed in an earlier cell (line 1: `let g = method_for(x)"
                                                   && read.Contains "(this cell reads it)"
                                                   && read.Contains "{\"message\":\"`g` is bound here, uncomputed\",\"input\":2,\"line\":1,\"col\":1,"
                                                   && read.Contains "{\"message\":\"`x` is written here\",\"input\":4,\"line\":1,\"col\":1,\"endLine\":1,\"endCol\":11}"
                                                   && not (read.Contains "elsewhere in session")
                                                   && again.Contains "\"kept\":true" ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, responses: %A" code responses)

        // 32d. What is NOT refused stays not refused: a write after cells that
        // only showed g (A) or folded it (B), and a binding computed where it
        // is bound (C), whose later display is the snapshot.
        let (code, responses, _) =
            drive [ evalReq 1 "a" bx; evalReq 2 "a" bg; evalReq 3 "a" "g"; evalReq 4 "a" bw
                    evalReq 5 "b" bx; evalReq 6 "b" bg; evalReq 7 "b" "reduce(g, (+))"; evalReq 8 "b" bw
                    evalReq 9 "c" bx; evalReq 10 "c" (bg + " |> compute"); evalReq 11 "c" "g"; evalReq 12 "c" bw
                    evalReq 13 "c" "g"; shutdownReq ]
        let name = "borrow in a session: shown, folded and computed values leave the write accepted"
        match responses with
        | [_; _; _; aw; _; _; bf; bw'; _; _; _; cw; cg] when code = 0
                                                            && aw.Contains "\"kept\":true"
                                                            && bf.Contains "\"value\":\"12.0\""
                                                            && bw'.Contains "\"kept\":true"
                                                            && cw.Contains "\"kept\":true"
                                                            && cg.Contains "\"value\":\"[2.0, 4.0, 6.0]\"" ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, responses: %A" code responses)

        // 32e. A write and its borrower in ONE cell keep the file's wording
        // and carry no `related` (both a split cell and the mixed one).
        let (code, responses, _) =
            drive [ evalReq 1 "nb" bx; evalReq 2 "nb" (bg + "\n" + bw + "\nlet h = g(0)")
                    evalReq 3 "m" bx; evalReq 4 "m" (bg + "\nlet h = g(0)"); evalReq 5 "m" bw; shutdownReq ]
        let name = "borrow, same cell: the file wording, at the write, no related"
        match responses with
        | [_; same; _; _; mixed] when code = 0
                                      && same.Contains "\"kept\":false"
                                      && same.Contains "\"line\":2,\"col\":1,\"endLine\":2,\"endCol\":11"
                                      && same.Contains fileWording && same.Contains "(at 7:1)"
                                      && not (same.Contains "\"related\"")
                                      // the binding is in cell 2, the write in cell 3: session form
                                      && mixed.Contains "\"kept\":false"
                                      && mixed.Contains "in this cell while `g`, bound uncomputed in an earlier cell (line 1:" ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, responses: %A" code responses)

        // 32f. The session remedy the message offers works: compute the value
        // where it is bound (re-running that cell rebinds it in place, before
        // the write), then the write is kept and the reader keeps the
        // pre-write value. (A snapshot AFTER the fact does not release g.)
        let (code, responses, _) =
            drive [ evalReq 1 "nb" bx; evalReq 2 "nb" bg; evalReq 3 "nb" "let h = g(0)"
                    evalReq 4 "nb" bw; evalReq 5 "nb" "let c = g |> compute"; evalReq 6 "nb" bw
                    evalReq 7 "nb" (bg + " |> compute"); evalReq 8 "nb" bw; evalReq 9 "nb" "h"
                    shutdownReq ]
        let name = "borrow in a session: computing at the binding releases it; a later snapshot does not"
        match responses with
        | [_; _; _; w1; snap; w2; recompute; w3; h] when code = 0
                                                         && w1.Contains "\"kept\":false"
                                                         && snap.Contains "\"kept\":true"
                                                         && w2.Contains "\"kept\":false"
                                                         && recompute.Contains "\"kept\":true"
                                                         && w3.Contains "\"kept\":true"
                                                         && h.Contains "\"value\":\"2.0\"" ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, responses: %A" code responses)

        // 32g. ...and from G311's side: after an earlier cell's write, g's cell
        // re-run with `|> compute` is placed before the write, so a copy of it
        // read now is the PRE-write value, as the same cells read as a file.
        let (code, responses, _) =
            drive [ evalReq 1 "nb" bx; evalReq 2 "nb" bg; evalReq 3 "nb" bw
                    evalReq 4 "nb" "let c = g |> compute"; evalReq 5 "nb" (bg + " |> compute")
                    evalReq 6 "nb" "let c = g |> compute\nc"; shutdownReq ]
        let name = "borrow in a session: after a write, recomputing g at its binding reads the pre-write cells"
        match responses with
        | [_; _; _; refused; _; c] when code = 0
                                        && refused.Contains "\"kept\":false"
                                        && c.Contains "\"value\":\"[2.0, 4.0, 6.0]\"" ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, responses: %A" code responses)

        // 33. THE MEMO AND A KEPT REASSIGNMENT. A rebind placed BEFORE an
        // earlier cell's write drops the snippets after it from the memo; one
        // of them is the write's wrapper `let __assign = x(0) = 5.0`, which the
        // reassignment scan has to see, or `x` is adopted at its END state and
        // the rebound `s` reads the written cell (5.0) where the same session
        // as a file reads 1.0.
        let (code, responses, _) =
            drive [ evalReq 1 "nb" bx; evalReq 2 "nb" "let s: Float64 = x(0)"; evalReq 3 "nb" bw
                    evalReq 4 "nb" "let s: Float64 = x(0) + 0.0"; evalReq 5 "nb" "s"; shutdownReq ]
        let name = "the memo does not adopt an array a dropped kept reassignment wrote"
        match responses with
        | [_; _; _; _; s] when code = 0 && s.Contains "{\"name\":\"\",\"type\":\"Float64\",\"value\":\"1.0\"}" ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, responses: %A" code responses)

        // 34. THE STEP BUDGET. An input that uses up the session's interpreter
        // budget (BLADE_SESSION_INTERP_STEPS) is compiled instead, where it
        // used to stop with BL8005. The compiled lane here is a stand-in that
        // answers 777 for every name it is asked about, a value the
        // interpreter cannot produce, so each response says which lane wrote
        // it without this block needing g++.
        let counter = "function count(k: Int64, acc: Int64) -> Int64 = if k == 0 then acc else count(k - 1, acc + 1)"
        let compiledCalls = ref 0
        let standIn (answer: Result<unit, string>) : Blade.ReplSession.CompiledLane =
            fun srcPath _ ->
                compiledCalls.Value <- compiledCalls.Value + 1
                match answer with
                | Error e -> Error (Blade.Diagnostics.DriverFailure.ofText e)
                | Ok () ->
                    let names = Blade.ReplSession.topLevelBindingNames (File.ReadAllText srcPath)
                    Ok (0, (names |> List.map (fun n -> $"{n} = 777\n") |> String.concat ""), "")
        /// Run `f` with the budget knob at `steps` (None = unset) and the
        /// stand-in compiled lane, restoring both.
        let underBudget (steps: string option) (lane: Blade.ReplSession.CompiledLane) (f: unit -> unit) =
            let knob = Blade.Knobs.sessionInterpSteps.Name
            let saved = Environment.GetEnvironmentVariable knob
            let wanted : string | null = match steps with Some s -> s | None -> null
            Environment.SetEnvironmentVariable(knob, wanted)
            Blade.ReplSession.installCompiledLane lane
            compiledCalls.Value <- 0
            try f ()
            finally
                Environment.SetEnvironmentVariable(knob, saved)
                Blade.ReplSession.installCompiledLane compiledReplLane

        underBudget (Some "3000") (standIn (Ok ())) (fun () ->
            let (code, responses, _) =
                drive [ evalReq 1 "nb" counter; evalReq 2 "nb" "let big = count(2000, 0)"; evalReq 3 "nb" "big"
                        evalReq 4 "nb" "let big = count(3, 0)"; evalReq 5 "nb" "big"; shutdownReq ]
            let name = "step budget: a cell over the budget is compiled, and so is the session after it, until that cell is redefined"
            match responses with
            | [decl; heavy; read; lighter; again]
                when code = 0
                     && decl.Contains "\"lane\":\"interp\""
                     && heavy.Contains "\"lane\":\"gpp\"" && heavy.Contains "\"kept\":true" && heavy.Contains "\"exitCode\":0"
                     && not (heavy.Contains "BL8005")
                     // no second interpreter attempt: straight to the compiled lane
                     && read.Contains "\"lane\":\"gpp\"" && read.Contains "{\"name\":\"\",\"type\":\"Int64\",\"value\":\"777\"}"
                     && lighter.Contains "\"lane\":\"interp\"" && lighter.Contains "\"kept\":true"
                     && again.Contains "\"lane\":\"interp\"" && again.Contains "{\"name\":\"\",\"type\":\"Int64\",\"value\":\"3\"}"
                     && compiledCalls.Value = 2 ->
                record name TH.Pass ""
            | _ -> record name TH.Fail (sprintf "exit %d, %d compiled runs, responses: %s" code compiledCalls.Value (String.concat " | " responses)))

        underBudget (Some "3000") (standIn (Ok ())) (fun () ->
            let (code, responses, _) =
                drive [ evalReq 1 "nb" counter; evalReq 2 "nb" "count(2000, 0)"
                        evalReq 3 "nb" "let m: Int64 = 4"; evalReq 4 "nb" "m"; shutdownReq ]
            let name = "step budget: a heavy bare expression is compiled alone; the cells after it are the interpreter's"
            match responses with
            | [_; heavy; light; read]
                when code = 0
                     && heavy.Contains "\"lane\":\"gpp\"" && heavy.Contains "{\"name\":\"\",\"type\":\"Int64\",\"value\":\"777\"}"
                     && light.Contains "\"lane\":\"interp\""
                     && read.Contains "\"lane\":\"interp\"" && read.Contains "{\"name\":\"\",\"type\":\"Int64\",\"value\":\"4\"}"
                     && compiledCalls.Value = 1 ->
                record name TH.Pass ""
            | _ -> record name TH.Fail (sprintf "exit %d, %d compiled runs, responses: %s" code compiledCalls.Value (String.concat " | " responses)))

        underBudget (Some "3000") (standIn (Error "no compiler here")) (fun () ->
            let (code, responses, _) =
                drive [ evalReq 1 "nb" counter; evalReq 2 "nb" "let big = count(2000, 0)"; evalReq 3 "nb" "big"; shutdownReq ]
            let name = "step budget: with no compiled lane to take it, the interpreter finishes the cell itself"
            match responses with
            | [_; heavy; read]
                when code = 0
                     && heavy.Contains "\"lane\":\"interp\"" && heavy.Contains "\"kept\":true"
                     && read.Contains "{\"name\":\"\",\"type\":\"Int64\",\"value\":\"2000\"}" ->
                record name TH.Pass ""
            | _ -> record name TH.Fail (sprintf "exit %d, responses: %s" code (String.concat " | " responses)))

        underBudget None (standIn (Ok ())) (fun () ->
            let (code, responses, _) =
                drive [ evalReq 1 "nb" counter; evalReq 2 "nb" "let big = count(2000, 0)"; evalReq 3 "nb" "big"; shutdownReq ]
            let name = "step budget: unset, the budget is the interpreter's own ceiling and an ordinary cell never leaves it"
            match responses with
            | [_; heavy; read]
                when code = 0 && heavy.Contains "\"lane\":\"interp\""
                     && read.Contains "{\"name\":\"\",\"type\":\"Int64\",\"value\":\"2000\"}"
                     && compiledCalls.Value = 0 ->
                record name TH.Pass ""
            | _ -> record name TH.Fail (sprintf "exit %d, %d compiled runs, responses: %s" code compiledCalls.Value (String.concat " | " responses)))

        // 35. WHOSE FRAMES. A session runs every earlier cell again, so an
        // eval's `display` carries the earlier cells' plots too; `displayOwn`
        // says which entries this submission's own statements drew. The id
        // cannot: two bare plotting cells take the same ordinal, since neither
        // joins the session.
        let png (b64: string) = $"d.emit(\"image/png\", \"{b64}\")"
        let idsOf (resp: string) =
            use doc = System.Text.Json.JsonDocument.Parse resp
            let mutable arr = Unchecked.defaultof<System.Text.Json.JsonElement>
            if doc.RootElement.TryGetProperty("display", &arr) then
                [ for f in arr.EnumerateArray() -> f.GetProperty("meta").GetProperty("id").GetString() ]
            else []
        let (code, responses, _) =
            drive [ evalReq 1 "nb" "import display as d"
                    evalReq 2 "nb" ("let a = " + png "AA=="); evalReq 3 "nb" ("let b = " + png "AQ==")
                    evalReq 4 "nb" (png "Ag=="); evalReq 5 "nb" (png "Aw==")
                    evalReq 6 "nb" ("let a = " + png "BA=="); evalReq 7 "nb" "let n: Int64 = 1"; shutdownReq ]
        let name = "displayOwn marks the frames the submission drew, among the earlier cells' it ran again"
        match responses with
        | [imp; a; b; bare1; bare2; rebind; quiet]
            when code = 0
                 && not (imp.Contains "display")
                 && a.Contains "\"displayOwn\":[true]"
                 && b.Contains "\"displayOwn\":[false,true]"
                 && bare1.Contains "\"displayOwn\":[false,false,true]"
                 && bare2.Contains "\"displayOwn\":[false,false,true]"
                 // the two bare cells' frames share an id: only `displayOwn`
                 // tells the second cell that the frame is its own
                 && List.tryLast (idsOf bare1) = List.tryLast (idsOf bare2)
                 && (idsOf bare1).Length = 3
                 // a redefinition runs in its old place
                 && rebind.Contains "\"displayOwn\":[true,false]"
                 && quiet.Contains "\"displayOwn\":[false,false]" ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, responses: %s" code (String.concat " | " responses))

        // 36. A REFUSAL OF THE COMPILED LANE (gap G994). The interpreter declines
        // a group_by result passed as an argument, and the C++ generator
        // refuses it by exception (sql-group-by/054): the cell gets the
        // diagnostic `blade run` prints, at the declaration, and the session
        // goes on. It used to answer an uncoded request error.
        let grouped =
            "function rowsums(g: T^2) = method_for(g) <@> lambda(r: T^1) -> reduce(r, (+)) |> compute\n"
            + "let region = Int64([0, 1, 0, 1])\nlet a = Float64([1.0, 2.0, 3.0, 4.0])\n"
            + "let gk = group_keys(region)\nlet ga = group_by(a, gk)"
        let (code, responses, _) =
            drive [ evalReq 1 "nb" grouped; evalReq 2 "nb" "// the call\nlet s = rowsums(ga)"; evalReq 3 "nb" "region(1)"; shutdownReq ]
        let name = "a refusal of the C++ generator is a diagnostic of the cell: its code, its lane, its line"
        match responses with
        | [decl; call; after]
            when code = 0
                 && decl.Contains "\"kept\":true"
                 && call.Contains "\"kept\":false" && call.Contains "\"lane\":\"gpp\""
                 && call.Contains "\"code\":\"BL7004\"" && call.Contains "\"severity\":\"error\",\"line\":2,"
                 && call.Contains "cannot be passed as a function argument"
                 && after.Contains "\"value\":\"1\"" ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, responses: %s" code (String.concat " | " responses))

        // 37. ...and an INTERNAL failure of that lane is shown, never taken for
        // "no compiled lane": alone it rejects the cell, and beside an answer
        // of the interpreter it is a warning.
        let contradiction : Blade.Diagnostics.Diagnostic =
            Blade.Diagnostics.Codes.internalFailure { Component = "test"; Message = "a contradiction"; Subject = None; Span = Blade.Ast.noSpan }
        let failing : Blade.ReplSession.CompiledLane =
            fun _ _ -> Error (Blade.Diagnostics.DriverFailure.ofDiagnostics false None [ contradiction ])
        underBudget (Some "3000") failing (fun () ->
            let (code, responses, _) =
                drive [ evalReq 1 "short" grouped; evalReq 2 "short" "let s = rowsums(ga)"
                        evalReq 3 "nb" counter; evalReq 4 "nb" "count(2000, 0)"; shutdownReq ]
            let name = "an internal failure of the compiled lane is reported: the cell's error, or a warning beside the interpreter's answer"
            match responses with
            | [_; short; _; heavy]
                when code = 0
                     && short.Contains "\"kept\":false" && short.Contains "\"code\":\"BL9001\"" && short.Contains "\"severity\":\"error\""
                     && heavy.Contains "\"lane\":\"interp\"" && heavy.Contains "\"value\":\"2000\""
                     && heavy.Contains "\"severity\":\"warning\"" && heavy.Contains "\"code\":\"BL9001\"" ->
                record name TH.Pass ""
            | _ -> record name TH.Fail (sprintf "exit %d, responses: %s" code (String.concat " | " responses)))

        // 38. An exception out of any phase of an eval is that eval's
        // diagnostic, and the session outlives it.
        let raising : Blade.ReplSession.CompiledLane = fun _ _ -> Blade.Failure.internalError "test" "a contradiction"
        underBudget (Some "3000") raising (fun () ->
            let (code, responses, _) =
                drive [ evalReq 1 "nb" counter; evalReq 2 "nb" "count(2000, 0)"; evalReq 3 "nb" "count(3, 0)"; shutdownReq ]
            let name = "an internal failure raised during an eval is BL9001 on the cell, and the next cell runs"
            match responses with
            | [_; heavy; after]
                when code = 0
                     && heavy.Contains "\"id\":2,\"kept\":false" && heavy.Contains "\"code\":\"BL9001\""
                     && after.Contains "\"value\":\"3\"" ->
                record name TH.Pass ""
            | _ -> record name TH.Fail (sprintf "exit %d, responses: %s" code (String.concat " | " responses)))

        try Directory.Delete(tmpDir, true) with _ -> ()
    finally
        Directory.SetCurrentDirectory entryDir
    let count o = results |> Seq.filter (fun (_, r) -> r = o) |> Seq.length
    let passed, failed, skipped = count TH.Pass, count TH.Fail, count TH.Skip
    let failedNames = results |> Seq.filter (fun (_, r) -> r = TH.Fail) |> Seq.map fst |> List.ofSeq
    let parts =
        [ $"{passed} passed"; $"{failed} failed" ]
        @ (if skipped > 0 then [$"{skipped} skipped"] else [])
    TH.printFooter blockName parts
    { TH.BlockResult.Block = blockName
      Passed = passed
      Failed = failed
      Skipped = skipped
      FailedNames = failedNames }

/// `checkCells`: the notebook lane's CHECK half, driven in-process like the
/// rest. The extension no longer assembles a notebook itself -- it ships the
/// ordered cell sources and reads back one window per cell -- so what is
/// under test is the assembly this repo now owns. The load-bearing case is a
/// REBIND: the later definition has to govern every downstream cell, because
/// the alternative (keeping the earlier one, which is what the extension's
/// own copy used to do) types the whole tail of a notebook off a superseded
/// literal. Plus the invariants a client cannot check for itself: one window
/// per cell, windows that never overlap, and a check that commits nothing to
/// an eval session.
let private runIdeCellsTests () : TH.BlockResult =
    let blockName = "IdeCells"
    TH.printHeader "ide serve checkCells (notebook assembly, per-cell windows)"
    let results = ResizeArray<string * TH.Outcome>()
    let record name outcome detail =
        TH.resultLine outcome name detail
        results.Add((name, outcome))
    let esc = Blade.Ide.jsonEscape
    let cellsReq (id: int) (tier: string) (file: string) (cells: string list) =
        let arr = cells |> List.map (fun c -> $"\"{esc c}\"") |> String.concat ","
        $"{{\"id\":{id},\"cmd\":\"checkCells\",\"tier\":\"{tier}\",\"file\":\"{(esc file)}\",\"cells\":[{arr}]}}"
    let evalReq (id: int) (session: string) (source: string) =
        $"{{\"id\":{id},\"cmd\":\"eval\",\"session\":\"{(esc session)}\",\"source\":\"{(esc source)}\"}}"
    let shutdownReq = "{\"cmd\":\"shutdown\"}"
    let drive (requests: string list) : int * string list * string =
        let input = new StringReader(String.concat "\n" requests + "\n")
        let output = new StringWriter()
        let code = Blade.IdeServe.serveLoop compilerVersion (input :> TextReader) (output :> TextWriter)
        let raw = output.ToString()
        let parts = raw.Split('\n') |> Array.toList
        (code, (parts |> List.filter (fun p -> p <> "")), raw)
    // Structural readers rather than substring matching: the point of these
    // assertions is the ARITHMETIC (which window a binding landed in), and a
    // literal JSON fragment would pin the layout instead of the property.
    let intProp (e: System.Text.Json.JsonElement) (name: string) =
        match e.TryGetProperty name with
        | true, v -> Some (v.GetInt32())
        | _ -> None
    let strProp (e: System.Text.Json.JsonElement) (name: string) =
        match e.TryGetProperty name with
        | true, v when v.ValueKind = System.Text.Json.JsonValueKind.String -> Some (Blade.Nullness.jsonText v)
        | _ -> None
    /// windows[] as (startLine, endLine, wrapLine option, wrapCol option).
    let windowsOf (json: string) =
        use doc = System.Text.Json.JsonDocument.Parse json
        match doc.RootElement.TryGetProperty "windows" with
        | true, ws ->
            [ for w in ws.EnumerateArray() ->
                (defaultArg (intProp w "startLine") 0, defaultArg (intProp w "endLine") 0,
                 intProp w "wrapLine", intProp w "wrapCol") ]
        | _ -> []
    /// A named binding's (line, type), if the payload reported one.
    let bindingOf (json: string) (name: string) =
        use doc = System.Text.Json.JsonDocument.Parse json
        match doc.RootElement.TryGetProperty "bindings" with
        | true, bs ->
            bs.EnumerateArray()
            |> Seq.tryFind (fun b -> strProp b "name" = Some name)
            |> Option.map (fun b -> (defaultArg (intProp b "line") 0, defaultArg (strProp b "type") ""))
        | _ -> None
    let diagCount (json: string) =
        use doc = System.Text.Json.JsonDocument.Parse json
        match doc.RootElement.TryGetProperty "diagnostics" with
        | true, ds -> ds.GetArrayLength()
        | _ -> -1
    let inWindow (startL, endL, _, _) line = line >= startL && line <= endL
    let tmpDir = Path.Combine(Path.GetTempPath(), "blade_idecells_" + Guid.NewGuid().ToString("N"))
    Directory.CreateDirectory(tmpDir) |> ignore
    let entryDir = Directory.GetCurrentDirectory()
    try
        let nbPath = Path.Combine(tmpDir, "demo.bladenb")
        // The sample notebook's own shape, and the one the extension got
        // wrong: a bare-expression cell sits BETWEEN two definitions of `xs`,
        // so neither "drop the earlier" nor "drop the later" is enough on its
        // own -- the later text has to take the earlier one's place.
        let demoCells =
            [ "let xs = Float64([1.0, 2.0, 3.0])"
              "reduce(xs, (+)) |> compute"
              "let xs = Float64([10.0, 20.0, 30.0, 40.0])"
              "let xloop = method_for(xs, xs)" ]

        // 1. The shape contract: one window per cell, in cell order.
        let (code, responses, _) = drive [ cellsReq 1 "fast" nbPath demoCells; shutdownReq ]
        let body = match responses with [r] -> r | _ -> ""
        let wins = windowsOf body
        let name = "checkCells echoes id/tier and returns one window per cell"
        if code = 0 && body.Contains "\"id\":1" && body.Contains "\"tier\":\"fast\""
           && List.length wins = List.length demoCells then
            record name TH.Pass ""
        else
            record name TH.Fail (sprintf "exit %d, %d windows for %d cells: %A"
                                         code (List.length wins) (List.length demoCells) wins)

        // 2. Windows partition the assembled source: a payload entry can
        // belong to at most one cell, or the client's fan-out would show the
        // same diagnostic twice.
        let name = "windows are well-formed and never overlap"
        let ordered = wins |> List.map (fun (s, e, _, _) -> (s, e)) |> List.sortBy fst
        let wellFormed = ordered |> List.forall (fun (s, e) -> s >= 1 && e >= s)
        let disjoint =
            ordered |> List.pairwise |> List.forall (fun ((_, e1), (s2, _)) -> s2 > e1)
        if wellFormed && disjoint then record name TH.Pass ""
        else record name TH.Fail (sprintf "%A" ordered)

        // 3. THE test. The rebind wins, so `xs` is the four-element literal
        // and it is reported inside the cell that WROTE it -- cell 2, not the
        // superseded cell 0.
        let name = "a rebound name is governed by the later definition"
        match bindingOf body "xs", wins with
        | Some (line, ty), _ when ty.Contains "Idx<4>" && not (ty.Contains "Idx<3>")
                                  && inWindow (List.item 2 wins) line
                                  && not (inWindow (List.item 0 wins) line) ->
            record name TH.Pass ""
        | b, _ -> record name TH.Fail (sprintf "xs binding %A, windows %A" b wins)

        // 4. The in-between use has to BIND -- that is the whole reason the
        // later text moves up rather than the earlier one surviving.
        let name = "the assembled source typechecks: the in-between use is not unbound"
        if diagCount body = 0 then record name TH.Pass ""
        else record name TH.Fail $"{diagCount body} diagnostics: {body}"

        // 5. A bare-expression cell cannot stand at top level in the file
        // grammar, so it carries a synthetic binding -- and the client needs
        // the prefix width to shift that line's columns back.
        let name = "a bare-expression cell is wrapped and reports wrapLine/wrapCol"
        match List.item 1 wins with
        | (s, _, Some wl, Some wc) when wl = s && wc > 0 && (bindingOf body "__cell1").IsSome ->
            record name TH.Pass ""
        | w -> record name TH.Fail (sprintf "cell 1 window %A" w)

        // 6. ...and only that cell does. A declaration cell is already legal.
        let name = "declaration cells carry no wrapper"
        let declWins = [ List.item 0 wins; List.item 2 wins; List.item 3 wins ]
        if declWins |> List.forall (fun (_, _, wl, wc) -> wl.IsNone && wc.IsNone) then
            record name TH.Pass ""
        else record name TH.Fail (sprintf "%A" declWins)

        // 7. Isolation, the promise `check` already makes: checkCells fires on
        // every keystroke, so committing anything to a session would corrupt
        // the notebook the user is actually running.
        let (code, responses, _) =
            drive [ evalReq 1 "nb" "let x: Int64 = 2"
                    cellsReq 2 "fast" nbPath [ "let unrelated: Int64 = 9" ]
                    evalReq 3 "nb" "x"; shutdownReq ]
        let name = "checkCells commits nothing to an eval session"
        match responses with
        | [_; checkBody; after] when code = 0
                                     && checkBody.Contains "\"name\":\"unrelated\""
                                     && not (checkBody.Contains "\"name\":\"x\"")
                                     && after.Contains "{\"name\":\"\",\"type\":\"Int64\",\"value\":\"2\"}" ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, responses: %A" code responses)

        // 8. The full tier reaches monomorphization here exactly as it does
        // for a single file -- a notebook is where HM values are most common.
        let (code, responses, _) =
            drive [ cellsReq 4 "full" nbPath [ "function id(x: T) -> T = x"; "let r = id(Int64(42))" ]; shutdownReq ]
        let fullBody = match responses with [r] -> r | _ -> ""
        // The HM binding is concrete in the typed AST itself now (the call
        // judgment instantiates `id` per call), so the full tier has nothing
        // to upgrade; what this pins is that the full tier still runs and
        // reports the concrete type.
        let name = "checkCells tier=full reports HM bindings concretely"
        if code = 0 && fullBody.Contains "\"tier\":\"full\""
           && fullBody.Contains "\"name\":\"r\"" && fullBody.Contains "\"type\":\"Int64\"" then
            record name TH.Pass ""
        else record name TH.Fail (sprintf "exit %d, responses: %A" code responses)

        // 9. The malformed-request arms, in the same shape the other commands
        // answer with -- an old extension probing a new compiler reads these.
        let (code, responses, _) =
            drive [ "{\"cmd\":\"checkCells\",\"file\":\"a\",\"cells\":[]}"
                    "{\"id\":41,\"cmd\":\"checkCells\",\"cells\":[]}"
                    $"{{\"id\":42,\"cmd\":\"checkCells\",\"file\":\"{esc nbPath}\"}}"
                    shutdownReq ]
        let name = "checkCells rejects a missing id, file, or cells array"
        match responses with
        | [noId; noFile; noCells] when code = 0
                                       && noId.Contains "\"id\":null" && noId.Contains "requires an integer"
                                       && noFile.Contains "\"id\":41" && noFile.Contains "requires a \\\"file\\\""
                                       && noCells.Contains "\"id\":42" && noCells.Contains "requires a \\\"cells\\\"" ->
            record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, responses: %A" code responses)

        // 10. `Unit` is the one declaration keyword the lexer capitalises, and
        // ReplSession.declRe used to spell it `unit` -- so a unit-declaration
        // cell missed the declaration lane and got wrapped in `let __cellN = `,
        // which cannot parse. It only ever showed up once `import units.SI`
        // moved OUT of the cell, because the import matched declRe for it.
        let unitCells =
            [ "import units.SI"
              "Unit day = 86400 * second"
              "let t: T<day>^0 = 1.5" ]
        let (code, responses, _) = drive [ cellsReq 61 "fast" nbPath unitCells; shutdownReq ]
        let unitBody = match responses with [r] -> r | _ -> ""
        let name = "a Unit-declaration cell is a declaration, not a wrapped expression"
        match windowsOf unitBody with
        | [_; (_, _, None, None); _] when code = 0 && diagCount unitBody = 0 ->
            record name TH.Pass ""
        | ws -> record name TH.Fail (sprintf "exit %d, %d diagnostics, windows %A: %s"
                                             code (diagCount unitBody) ws unitBody)

        // ...and a re-run of that cell has to REPLACE its earlier text, the way
        // every other declaration does. Appending a second `Unit day` would
        // redeclare it.
        let (code, responses, _) =
            drive [ cellsReq 62 "fast" nbPath
                        [ "import units.SI"; "Unit day = 86400 * second"
                          "Unit day = 43200 * second" ]
                    shutdownReq ]
        let rebindBody = match responses with [r] -> r | _ -> ""
        let name = "a rebound Unit declaration supersedes the earlier one"
        if code = 0 && diagCount rebindBody = 0 then record name TH.Pass ""
        else record name TH.Fail ($"exit {code}, {(diagCount rebindBody)} diagnostics: {rebindBody}")

        // 10b. A cell that MIXES declarations with bare expressions. The eval
        // lane splits such a cell into statements; the check lane keeps it in
        // one contiguous window (the wire carries one window per cell) and
        // wraps each bare expression where it stands. Unwrapped, the assembled
        // source does not parse -- and one parse error is the answer for the
        // WHOLE notebook, so a single mixed cell used to blank every other
        // cell's hovers and squiggles.
        let mixedCells =
            [ "let mx: Int64 = 2\nlet my: Int64 = 3\nmx + my"
              "let mz = mx * my" ]
        let (code, responses, _) = drive [ cellsReq 71 "fast" nbPath mixedCells; shutdownReq ]
        let mixedBody = match responses with [r] -> r | _ -> ""
        let name = "a mixed declaration/expression cell parses and typechecks"
        match windowsOf mixedBody with
        | [ (s0, e0, Some wl, Some wc); _ ] when code = 0 && diagCount mixedBody = 0
                                                 // The wrapper sits on the
                                                 // cell's THIRD line, not its first.
                                                 && wl = s0 + 2 && wl <= e0 && wc > 0
                                                 && (bindingOf mixedBody "mz").IsSome
                                                 && (bindingOf mixedBody "__cell0").IsSome ->
            record name TH.Pass ""
        | ws -> record name TH.Fail (sprintf "exit %d, %d diagnostics, windows %A: %s"
                                             code (diagCount mixedBody) ws mixedBody)

        // ...and a cell with SEVERAL bare expressions takes one wrapper each,
        // numbered so they cannot collide. The window still reports only the
        // first (there is one wrap pair on the wire); what matters here is that
        // all of them parsed.
        let (code, responses, _) =
            drive [ cellsReq 72 "fast" nbPath [ "let ma: Int64 = 1\nma + 1\nlet mb: Int64 = 2\nmb + 1" ]
                    shutdownReq ]
        let multiBody = match responses with [r] -> r | _ -> ""
        let name = "several bare expressions in one cell each take their own wrapper"
        match windowsOf multiBody with
        | [ (s0, _, Some wl, Some _) ] when code = 0 && diagCount multiBody = 0
                                            && wl = s0 + 1
                                            && (bindingOf multiBody "__cell0_0").IsSome
                                            && (bindingOf multiBody "__cell0_1").IsSome ->
            record name TH.Pass ""
        | ws -> record name TH.Fail (sprintf "exit %d, %d diagnostics, windows %A: %s"
                                             code (diagCount multiBody) ws multiBody)

        // 11. An empty notebook is a real state (a fresh .bladenb) and must
        // answer like any other, not fault.
        let (code, responses, _) = drive [ cellsReq 51 "fast" nbPath []; shutdownReq ]
        let name = "an empty cell list answers with an empty windows array"
        match responses with
        | [r] when code = 0 && r.Contains "\"id\":51" && windowsOf r = [] -> record name TH.Pass ""
        | _ -> record name TH.Fail (sprintf "exit %d, responses: %A" code responses)

        try Directory.Delete(tmpDir, true) with _ -> ()
    finally
        Directory.SetCurrentDirectory entryDir
    let count o = results |> Seq.filter (fun (_, r) -> r = o) |> Seq.length
    let passed, failed, skipped = count TH.Pass, count TH.Fail, count TH.Skip
    let failedNames = results |> Seq.filter (fun (_, r) -> r = TH.Fail) |> Seq.map fst |> List.ofSeq
    let parts =
        [ $"{passed} passed"; $"{failed} failed" ]
        @ (if skipped > 0 then [$"{skipped} skipped"] else [])
    TH.printFooter blockName parts
    { TH.BlockResult.Block = blockName
      Passed = passed
      Failed = failed
      Skipped = skipped
      FailedNames = failedNames }

/// The `references[]` array behind go-to-definition, find-all-references and
/// rename, driven through `ideCheckSource` in-process (no file on disk, no
/// toolchain). What is really under test is the JOIN: an entry is one BINDER,
/// so two shadowing `x`s have to come back as two entries with DISJOINT use
/// lists, and every span has to be the name TOKEN rather than the declaration
/// wrapped around it -- rename rewrites these spans literally.
let private runIdeReferencesTests () : TH.BlockResult =
    let blockName = "IdeReferences"
    TH.printHeader "ide references (definition/use spans, shadowing, name tokens)"
    let results = ResizeArray<string * TH.Outcome>()
    let record name outcome detail =
        TH.resultLine outcome name detail
        results.Add((name, outcome))
    /// One flat line per entry -- "name kind def [uses]" -- which is exactly
    /// the information a navigation provider consumes, and short enough that
    /// the expectations below can be whole-list equalities.
    let refsOf (source: string) : string list =
        let (json, _) = Blade.Ide.ideCheckSource "refs.blade" source
        use doc = System.Text.Json.JsonDocument.Parse json
        let spanText (e: System.Text.Json.JsonElement) =
            sprintf "%d:%d-%d:%d"
                (e.GetProperty("line").GetInt32()) (e.GetProperty("col").GetInt32())
                (e.GetProperty("endLine").GetInt32()) (e.GetProperty("endCol").GetInt32())
        [ for r in doc.RootElement.GetProperty("references").EnumerateArray() do
            let def = r.GetProperty "def"
            let defText =
                if def.ValueKind = System.Text.Json.JsonValueKind.Null then "null" else spanText def
            let uses = r.GetProperty("uses").EnumerateArray() |> Seq.map spanText |> List.ofSeq
            yield $"""{(r.GetProperty("name").GetString())} {(r.GetProperty("kind").GetString())} {defText} [{(String.concat " " uses)}]""" ]
    let expect name (source: string) (expected: string list) =
        let actual = refsOf source
        if actual = expected then record name TH.Pass ""
        else record name TH.Fail (sprintf "got %A" actual)

    // 1. The base case: a value binding, and both of its uses on the next line.
    expect "a let binding reports its name token and every use"
        "let x: Int64 = 10\nlet y = x + x\n"
        [ "x value 1:5-1:6 [2:9-2:10 2:13-2:14]"
          "y value 2:5-2:6 []" ]

    // 2. THE test. Same name, two binders: the module-level `x` is never read,
    // and the one shadowing it inside the function owns the only use. Keyed by
    // name instead of IRId, this would be one entry with a merged use list and
    // rename would corrupt the file.
    expect "a shadowed name yields two entries with disjoint uses"
        "let x: Int64 = 1\nfunction shadow(p) = {\n    let x = p + 1\n    x * 2\n}\n"
        [ "x value 1:5-1:6 []"
          "shadow function 2:10-2:16 []"
          "p param 2:17-2:18 [3:13-3:14]"
          "x local 3:9-3:10 [4:5-4:6]" ]

    // 2b. A static beside a wider value becomes its literal in the typed tree
    // (G531); the name is still a use of the static.
    expect "a static beside a wider value is still a use"
        "let static len = 100\nlet x: Int64 = 3\nlet y = len - x\nlet z = x + len\n"
        [ "len value 1:12-1:15 [3:9-3:12 4:13-4:16]"
          "x value 2:5-2:6 [3:15-3:16 4:9-4:10]"
          "y value 3:5-3:6 []"
          "z value 4:5-4:6 []" ]

    // 3. Function name and parameters, all from the parser's name tokens (the
    // decl's own span covers signature and body together and is useless here).
    expect "function and parameter definitions are name tokens, not declarations"
        "function scale(a, k) = a * k\n"
        [ "scale function 1:10-1:15 []"
          "a param 1:16-1:17 [1:24-1:25]"
          "k param 1:19-1:20 [1:28-1:29]" ]

    // 4. A binding inside a function body is "local", and its use resolves to
    // it rather than to anything at module level.
    expect "a function-body let is kind \"local\""
        "function body(n) = {\n    let acc = n + 1\n    acc * acc\n}\n"
        [ "body function 1:10-1:14 []"
          "n param 1:15-1:16 [2:15-2:16]"
          "acc local 2:9-2:12 [3:5-3:8 3:11-3:14]" ]

    // 5. Kernel parameters: a lambda can sit anywhere in an expression, so
    // these come from a full-tree sweep rather than the declaration walk.
    expect "lambda kernel parameters are reported like any other param"
        "let data = Float64([[1.0, 2.0], [3.0, 4.0]])\n\
         let out = object_for(lambda(u, w) -> u * w) <@> (data, data) |> compute\n"
        [ "data value 1:5-1:9 [2:50-2:54 2:56-2:60]"
          "out value 2:5-2:8 []"
          "u param 2:29-2:30 [2:38-2:39]"
          "w param 2:32-2:33 [2:42-2:43]" ]

    // 6. `type` names have no IRId and nothing ever refers to one through a
    // variable node, so they are def-only entries located in the source text.
    expect "a type declaration is a def-only entry of kind \"type\""
        "type Small = Idx<4>\nlet g: Int64 = 1\n"
        [ "Small type 1:6-1:11 []"
          "g value 2:5-2:6 []" ]

    // 7. Nothing compiler-generated leaks. The elaborators stamp the WHOLE
    // declaration's span onto every node they synthesize, so a phantom shows
    // up as a span wider than its own identifier -- the check below is exactly
    // that: every span is one line and exactly as wide as the name.
    let broadSource =
        "function mymean(row) = reduce(row, (+)) / Float64(extents(row))\n\
         function covariance(a, b) = mymean((a - mymean(a)) * (b - mymean(b)))\n\
         let data = Float64([[1.0, 2.0, 3.0], [2.0, 4.0, 6.0]])\n\
         let result = object_for(covariance) <@> (data, data) |> compute\n"
    let broad = refsOf broadSource
    let name = "no synthesized names and no declaration-wide phantom spans"
    let widthOk (line: string) =
        // "name kind L:C-L:C [L:C-L:C ...]"
        let parts = line.Split(' ')
        let nameLen = parts[0].Length
        let spans =
            line.Substring(line.IndexOf(parts[2]))
            |> _.Replace("[", " ").Replace("]", " ").Split([|' '|], StringSplitOptions.RemoveEmptyEntries)
        spans
        |> Array.forall (fun sp ->
            match sp.Split([|':'; '-'|]) with
            | [| l1; c1; l2; c2 |] -> l1 = l2 && int c2 - int c1 = nameLen
            | _ -> false)
    if not broad.IsEmpty
       && broad |> List.forall (fun l -> not (l.StartsWith "__"))
       && broad |> List.forall widthOk then
        record name TH.Pass ""
    else
        record name TH.Fail (sprintf "got %A" broad)

    // 8. A file with a type error still navigates: the checker's PARTIAL typed
    // program feeds references exactly as it already feeds bindings and calls.
    expect "a type error still yields references for the parts that checked"
        "let good: Int64 = 5\nfunction useit(v) = v + good\nlet bad: Int64 = \"nope\"\n"
        [ "good value 1:5-1:9 [2:25-2:29]"
          "useit function 2:10-2:15 []"
          "v param 2:16-2:17 [2:21-2:22]" ]

    // 9. A binding nobody reads is still renameable, so it still gets an entry.
    expect "an unused binding keeps an entry with an empty use list"
        "let orphan: Int64 = 42\n"
        [ "orphan value 1:5-1:11 []" ]

    // 10. `let rec` used to stamp the whole `match ... with` block onto its
    // pattern; a rename over that span would have eaten the declaration.
    expect "a `let rec` definition is the name token, not the whole declaration"
        "type Step = Idx<5>\n\
         let rec q: Array<Float64 like Step> = match q with\n\
         | zero -> zero\n\
         | prefix :: n -> prefix :: 1.0\n\
         let out = q\n"
        [ "Step type 1:6-1:10 []"
          "q value 2:9-2:10 [5:11-5:12]"
          "out value 5:5-5:8 []" ]

    // 11. An interface-impl method reaches the typed AST MANGLED (`Box__scale`),
    // which is not text that appears anywhere in the file; the name is taken
    // from the span instead, or rename would paste the mangling into the source.
    expect "an impl method is reported under its written name, not its mangled one"
        // Assembled line by line: the indentation is load-bearing for the
        // expected columns, and F#'s string continuations would eat it.
        (String.concat "\n"
            [ "interface Scalable {"
              "    function scale(self, factor: Float64) -> Float64"
              "}"
              "struct Box {"
              "    width: Float64,"
              "    height: Float64"
              "}"
              "impl Scalable for Box {"
              "    function scale(self, factor: Float64) -> Float64 = self.width * factor"
              "}"
              "" ])
        [ "Box type 4:8-4:11 []"
          "scale function 9:14-9:19 []"
          "self param 9:20-9:24 [9:56-9:60]"
          "factor param 9:26-9:32 [9:69-9:75]" ]

    // 12. The `bindings[]` companion change: `endLine`/`endCol` close the
    // DECLARATION span that `line`/`col` already opened, appended last so the
    // leading field run every existing client matches on is byte-identical.
    let (json, _) = Blade.Ide.ideCheckSource "refs.blade" "let x: Int64 = 10\n"
    let name = "bindings[] gained end corners without disturbing the leading fields"
    if json.Contains "\"name\":\"x\",\"kind\":\"let\",\"line\":1,\"col\":1,\"type\":\"Int64\""
       && json.Contains "\"endLine\":1,\"endCol\":18" then
        record name TH.Pass ""
    else
        record name TH.Fail json

    // 13. bindings[] types read as the program would SPELL them. A deduced
    // symmetric result over a NAMED index printed as the bare base name
    // (`Array<Float64 like AssetIdx>`, class and rank dropped: a compact
    // record's Tag names its COMPONENT space, not the class), a named dense
    // slot as `Idx<AssetIdx>`, an arity-polymorphic former as `Void` (its
    // binding is emitted inert), and a `Poly<T^1>` parameter lost its rank.
    let typesOf (source: string) : Map<string, string> =
        let (json, _) = Blade.Ide.ideCheckSource "types.blade" source
        use doc = System.Text.Json.JsonDocument.Parse json
        [ for b in doc.RootElement.GetProperty("bindings").EnumerateArray() do
            if b.GetProperty("kind").GetString() <> "param" then
                yield (Blade.Nullness.jsonText (b.GetProperty("name")),
                       (Blade.Nullness.jsonText (b.GetProperty("type"))).Replace("\n", "").Replace("    ", "")) ]
        |> Map.ofList
    let comomentSrc =
        String.concat "
"
            [ "type AssetIdx = Idx<4>"
              "type DayIdx = Idx<6>"
              "let R: Array<Float64 like AssetIdx, DayIdx> = ["
              "    [1.0, -2.0, 3.0, 0.5, -1.5, 2.0], [0.5, 0.8, -0.2, 0.4, 0.1, 0.6],"
              "    [2.0, 1.0, 0.0, 1.0, 3.0, -1.0], [-1.0, 0.0, 1.5, 2.5, 0.5, 1.0]]"
              "function mymean(row: T^1) -> T^0 = reduce(row, (+)) / Float64(extents(row))"
              "function centered_prod(xs: Poly<T^1>) -> T^1 = {"
              "    match arity(xs) with"
              "    | 1 ->"
              "        let head :: tail = xs"
              "        head - mymean(head)"
              "    | _ ->"
              "        let head :: tail = xs"
              "        (head - mymean(head)) * centered_prod(tail)"
              "}"
              "function comoment(xs: Poly<T^1>) where comm(xs) -> T^0 = mymean(centered_prod(xs))"
              "let M = object_for(comoment)"
              "let C2 = M <@> (R, R) |> compute"
              "let C3 = M <@> (R, R, R) |> compute"
              "" ]
    let types = typesOf comomentSrc
    let expectType name binding (expected: string) =
        match Map.tryFind binding types with
        | Some t when t = expected -> record name TH.Pass ""
        | other -> record name TH.Fail (sprintf "%s: got %A, want %s" binding other expected)
    expectType "bindings[]: a deduced SymIdx over a named index keeps its class and rank"
        "C2" "Array<Float64 like SymIdx<2, AssetIdx>>"
    expectType "bindings[]: ...at every pack width" "C3" "Array<Float64 like SymIdx<3, AssetIdx>>"
    expectType "bindings[]: a named dense slot prints as its alias, not Idx<Alias>"
        "R" "Array<Float64 like AssetIdx, DayIdx>"
    expectType "bindings[]: an arity-polymorphic former is a loop object, not Void" "M" "ObjectLoop<_>"
    (match Map.tryFind "comoment" types with
     | Some t when t.StartsWith "(xs: Poly<T^1, " -> record "bindings[]: a Poly<T^1> parameter keeps its rank" TH.Pass ""
     | other -> record "bindings[]: a Poly<T^1> parameter keeps its rank" TH.Fail (sprintf "got %A" other))
    // ...and the spelling the display shows is one the checker accepts.
    let (json, code) =
        Blade.Ide.ideCheckSource "types.blade"
            (comomentSrc + "let D2: Array<Float64 like SymIdx<2, AssetIdx>> = C2\n")
    let name = "the displayed SymIdx<2, AssetIdx> spelling is accepted as an ascription"
    if code = 0 && json.Contains "\"diagnostics\":[]" then record name TH.Pass ""
    else record name TH.Fail json
    // Diagnostics share the printer: a mismatch names both index types.
    let (json, _) =
        Blade.Ide.ideCheckSource "types.blade"
            (comomentSrc + "let D3: Array<Float64 like SymIdx<2, DayIdx>> = C2\n")
    let name = "a type mismatch spells a named compact class, not its numeric extent"
    if json.Contains "expected Array<Float64 like SymIdx<2, DayIdx>>, got Array<Float64 like SymIdx<2, AssetIdx>>" then
        record name TH.Pass ""
    else record name TH.Fail json

    // 14. The printer's three readings of a `names` entry (IRPrint.ppIndexTypeIn):
    // extent text fills the extent slot, the record's own (component) name
    // fills it on a compact class, and any other name on a compact class is a
    // WHOLE-class alias (indexNameMap's `type MySym = SymIdx<2, 4>`).
    let symRec : Blade.IR.IRIndexType =
        { Id = 9001; Rank = 2; Extent = Blade.IR.IRLit (Blade.IR.IRLitInt 4L)
          Symmetry = Blade.Types.SymSymmetric; Tag = Some "AssetIdx"; IxKind = Blade.Types.IxKPlain
          Kind = Blade.Types.SDimension; Dependencies = [] }
    let pin name (actual: string) (expected: string) =
        if actual = expected then record name TH.Pass "" else record name TH.Fail $"got {actual}, want {expected}"
    pin "ppIndexType: a compact record's tag fills its extent slot"
        (Blade.IRPrint.ppIndexType symRec) "SymIdx<2, AssetIdx>"
    pin "ppIndexTypeIn: the record's own name fills the extent slot"
        (Blade.IRPrint.ppIndexTypeIn (Map.ofList [(9001, "AssetIdx")]) symRec) "SymIdx<2, AssetIdx>"
    pin "ppIndexTypeIn: a whole-class alias prints bare"
        (Blade.IRPrint.ppIndexTypeIn (Map.ofList [(9001, "MySym")]) symRec) "MySym"
    pin "ppIndexTypeIn: extent text stays in the extent slot"
        (Blade.IRPrint.ppIndexTypeIn (Map.ofList [(9001, "_")]) { symRec with Tag = None }) "SymIdx<2, _>"
    pin "ppIndexTypeIn: extent text on a dense slot keeps the Idx<> form"
        (Blade.IRPrint.ppIndexTypeIn (Map.ofList [(9001, "4")])
            { symRec with Rank = 1; Symmetry = Blade.Types.SymNone; Tag = None }) "Idx<4>"

    let count o = results |> Seq.filter (fun (_, r) -> r = o) |> Seq.length
    let passed, failed, skipped = count TH.Pass, count TH.Fail, count TH.Skip
    let failedNames = results |> Seq.filter (fun (_, r) -> r = TH.Fail) |> Seq.map fst |> List.ofSeq
    let parts =
        [ $"{passed} passed"; $"{failed} failed" ]
        @ (if skipped > 0 then [$"{skipped} skipped"] else [])
    TH.printFooter blockName parts
    { TH.BlockResult.Block = blockName
      Passed = passed
      Failed = failed
      Skipped = skipped
      FailedNames = failedNames }

/// The single-file corpus category a `blade test <key>` names, as (display
/// name, tests), or None. Aliases first (display names and the historical
/// spellings), then ANY corpus directory by its literal name. Reject-only
/// directories come back marked "(rejects)" (Corpus.categoryTests), the one
/// classification RunAll's default suite and the interpreter differential use.
/// The corpus-wiring block asserts every directory on disk resolves here.
let internal resolveCategoryKey (cat: string) : (string * (string * string) list) option =
        match cat.ToLower().TrimStart('-') with
        | "basic" -> Some ("Basic", basicTests)
        | "intrinsics" -> Some ("Intrinsics", intrinsicsTests)
        | "casts" -> Some ("Casts", castsTests)
        | "ad" -> Some ("AD", adTests)
        | "ad-jvp" | "adjvp" -> Some ("AD JVP", adJvpTests)
        | "ad-jvp-comb" | "adjvpcomb" -> Some ("AD JVP Combinators", adJvpCombTests)
        | "loops" -> Some ("Loops", loopTests)
        | "symmetry" -> Some ("Symmetry", symmetryTests)
        | "reynolds" -> Some ("Reynolds", reynoldsTests)
        | "arity" -> Some ("Arity", arityTests)
        | "functions" -> Some ("Functions", functionTests)
        | "structs" -> Some ("Structs", structTests)
        | "struct-aborts" | "structaborts" -> Some ("Struct Aborts", structAbortTests)
        | "struct-mutual" | "mutual" -> Some ("Struct Mutual", structMutualTests)
        | "sum-types" | "sumtypes" -> Some ("Sum Types", sumTypeTests)
        | "interfaces" -> Some ("Interfaces", interfaceTests)
        | "modules" -> Some ("Modules", moduleTests)
        | "guards" -> Some ("Guards", guardTests)
        | "guard-combinators" | "guardcombinators" -> Some ("Guard Combinators", guardCombinatorTests)
        | "zero-combinators" | "zerocombinators" -> Some ("Zero Combinators", zeroCombinatorTests)
        | "sequence-combinators" | "sequencecombinators" -> Some ("Sequence Combinators", sequenceCombinatorTests)
        | "replicate" -> Some ("Replicate", replicateTests)
        | "anon-ranges" | "anonranges" -> Some ("Anonymous Ranges", anonRangeTests)
        | "recursive-arrays" | "recursivearrays" -> Some ("Recursive Arrays", recursiveArrayTests)
        | "segments" -> Some ("Segments", segmentsTests)
        | "tuple-views" | "tupleviews" -> Some ("Tuple Views", tupleViewTests)
        | "bracketed" -> Some ("Bracketed", bracketedTests)
        // The `Tuple<N>` surface layer (docs/plan-tuples-vs-arg-packs.md
        // 6b). Mixed category: positives plus "(rejects)" probes, so no
        // asRejectProbes wrapper.
        | "tuples" -> Some ("Tuples", tupleTests)
        | "index-types" | "indextypes" -> Some ("Index Types", indexTypeTests)
        | "static" -> Some ("Static", staticTests)
        | "units" -> Some ("Units", unitTests)
        | "unit-errors" | "uniterrors" -> Some ("Unit Errors", Blade.Tests.Corpus.categoryTests "unit-errors")
        | "mutability" -> Some ("Mutability", mutabilityTests)
        | "mutability-errors" | "mutabilityerrors" -> Some ("Mutability Errors", Blade.Tests.Corpus.categoryTests "mutability-errors")
        | "func-arrays" | "funcarrays" | "fa" -> Some ("Func Arrays", funcArrayTests)
        | "ppl" -> Some ("PPL", pplTests)
        | "math" -> Some ("Math", mathTests)
        | "rand" -> Some ("Rand", randTests)
        | "display" -> Some ("Display", Blade.Tests.Display.displayTests)
        | "display-errors" | "displayerrors" ->
            Some ("Display Errors", Blade.Tests.Corpus.categoryTests "display-errors")
        | "spectra" -> Some ("Spectra", spectraTests)
        | "fallback" -> Some ("Fallback", fallbackTests)
        | "stack-join" | "stackjoin" -> Some ("Stack/Join", stackJoinTests)
        | "sgs" -> Some ("SGS", sgsTests)
        | "ml-ops" | "mlops" -> Some ("ML Ops", mlOpsTests)
        | "ml-e2e" | "mle2e" -> Some ("ML E2E", mlE2eTests)
        | "ml-equiv" | "mlequiv" | "equiv" -> Some ("ML Equiv", mlEquivTests)
        // The full sql-* union, DISCOVERED like RunAll's default suite (a hand
        // list here silently missed unique-contains/semijoins/v24d-probes once).
        | "sqlish" | "sql" ->
            Some ("SQL-ish",
                  Blade.Tests.Corpus.singleFileCategories ()
                  |> List.filter (fun d -> d.StartsWith "sql-")
                  |> List.collect Blade.Tests.Corpus.categoryTests)
        | "deferred-concrete" | "deferredconcrete" -> Some ("Deferred Concrete", Blade.Tests.RunAll.deferredConcreteTests)
        | "memfree" -> Some ("Mem Free", Blade.Tests.RunAll.memfreeTests)
        | "memfree-stress" | "memfreestress" -> Some ("Mem Free Stress", Blade.Tests.RunAll.memfreeStressTests)
        | "trees" -> Some ("Trees", Blade.Tests.RunAll.treeTests)
        // Every other corpus directory answers to its LITERAL name
        // (`blade test inference-probes`, `blade test sql-group-by`), so no
        // category can lack a standalone key: the aliases above are spellings,
        // not the definition of what exists. Multi-file directories are the
        // `multifile` arm's.
        | key when List.contains key (Blade.Tests.Corpus.singleFileCategories ()) ->
            Some (key, Blade.Tests.Corpus.categoryTests key)
        | _ -> None

/// Whether `cat` names a corpus directory `test <lane> <cat>` can run: any
/// single-file category, plus the lane's own extra spellings (`opt-diff` and `llvm`
/// run the multi-file corpus too; `interp` walks EVERY multi-file directory,
/// as its no-category form does; `llvm` also takes its reserved words -- `all`,
/// `goldens`, `facts`, ... -- from `LlvmTests.llvmCategoryWords`).
let private corpusCategoryExists (lane: string) (cat: string) : bool =
    let extras () =
        match lane with
        | "opt-diff" | "optdiff" | "opt-diff-licensed" | "llvm" -> [ "multifile" ]
        | "interp" -> (try Blade.Tests.Corpus.multiFileCategories () with _ -> [])
        | _ -> []
    List.contains cat (extras ())
    || (lane = "llvm" && Blade.Tests.LlvmTests.isLlvmCategoryWord cat)
    || (try List.contains cat (Blade.Tests.Corpus.singleFileCategories ()) with _ -> false)

/// CORPUS WIRING: every directory under tests/corpus is consumed, by name, by
/// the lanes that claim to sweep the corpus. Part of the default suite.
///
/// A new corpus directory used to need three hand edits -- RunAll.allTests,
/// the key map above, and InterpDiff's slice -- and missing one was silent: the
/// directory simply never ran, and every summary line stayed green. The lists
/// are DERIVED from the directories on disk now; what is left to assert is
/// that the few hand-written facts still describe the disk: the exclusions
/// name real directories, every multi-file directory has a runner, and every
/// directory answers to `blade test <its-name>`.
let internal runCorpusWiringTestsWith (resolveTest: string list -> TestInvocation) () : TH.BlockResult =
    let blockName = "Corpus Wiring"
    TH.printHeader "Corpus Wiring (every tests/corpus directory is consumed)"
    let results = ResizeArray<string * TH.Outcome>()
    let record name ok detail =
        let outcome = if ok then TH.Pass else TH.Fail
        TH.resultLine outcome name detail
        results.Add((name, outcome))
    let single = Blade.Tests.Corpus.singleFileCategories ()
    let multi = Blade.Tests.Corpus.multiFileCategories ()
    let onDisk = Set.ofList (single @ multi)
    let missing (names: string seq) = names |> Seq.filter (fun n -> not (onDisk.Contains n)) |> List.ofSeq
    let listed (xs: string list) = if xs.IsEmpty then "" else String.concat ", " xs
    record "the corpus root has categories" (single.Length > 0) $"{single.Length} single-file, {multi.Length} multi-file"
    // The default suite: single-file directories run in allTests unless
    // another block owns them; multi-file ones need a runner by name.
    let elsewhere = Blade.Tests.RunAll.corpusOwnedElsewhere |> List.map fst
    record "every directory another block owns exists" (missing elsewhere).IsEmpty (listed (missing elsewhere))
    let unrunMulti = multi |> List.filter (fun d -> not (List.contains d Blade.Tests.RunAll.multiFileCategoriesRun))
    record "every multi-file directory has a runner in the default suite" unrunMulti.IsEmpty
        (if unrunMulti.IsEmpty then "" else $"no runner for: {listed unrunMulti} (add it to RunAll.multiFileCategoriesRun and wire its block)")
    record "every multi-file runner names a directory" (missing Blade.Tests.RunAll.multiFileCategoriesRun).IsEmpty
        (listed (missing Blade.Tests.RunAll.multiFileCategoriesRun))
    // The one reject-only definition.
    record "every reject-only category exists" (missing Blade.Tests.Corpus.rejectOnlyCategories).IsEmpty
        (listed (missing Blade.Tests.Corpus.rejectOnlyCategories))
    // The interpreter differential: everything but its named exclusions.
    let interpExcluded = Blade.Tests.InterpDiff.interpExcluded |> List.map fst
    record "every interpreter-differential exclusion names a directory" (missing interpExcluded).IsEmpty
        (listed (missing interpExcluded))
    // ...and its expected-unsupported set names real tests (a renamed test
    // would otherwise fail the differential as an unexpected skip, but a
    // DELETED one would leave a dead entry behind).
    let allTestNames =
        single |> List.collect (fun d -> Blade.Tests.Corpus.categoryTests d |> List.map fst) |> Set.ofList
    let deadUnsupported =
        Blade.Tests.InterpDiff.interpExpectedUnsupported |> List.map fst
        |> List.filter (fun n -> not (allTestNames.Contains n))
    record "every expected interp-unsupported entry names a corpus test" deadUnsupported.IsEmpty
        (listed deadUnsupported)
    // `test interp <dir>` accepts every directory it walks, multi-file ones
    // included (it used to refuse `multifile` as an unknown category).
    let interpRefused = (single @ multi) |> List.filter (fun d -> not (corpusCategoryExists "interp" d))
    record "every corpus directory is accepted by `test interp <dir>`" interpRefused.IsEmpty (listed interpRefused)
    // `blade test <dir>`: every single-file directory resolves, to ITS OWN
    // tests (an alias wired to the wrong list would resolve to other names).
    let misKeyed =
        single |> List.filter (fun d ->
            match resolveCategoryKey d with
            | None -> true
            | Some (_, tests) ->
                let want = Blade.Tests.Corpus.categoryTests d |> List.map fst
                (tests |> List.map fst) <> want)
    record "every single-file directory answers to blade test <its-name>" misKeyed.IsEmpty
        (if misKeyed.IsEmpty then "" else $"unresolved or mis-wired: {listed misKeyed}")
    // The usage's test-block keys (CliCommands.usageTestBlockKeys, printed by
    // a bare `blade`) are a hand list beside the dispatcher's key table: every
    // one must reach a test block, never the corpus-category fallback or the
    // unknown-category refusal.
    let unknownUsageKeys =
        Blade.CliCommands.usageTestBlockKeys |> List.filter (fun k ->
            match resolveTest [ k ] with
            | Key _ | Knobs _ -> false
            | _ -> true)
    record "every test-block key the usage lists resolves to a test block" unknownUsageKeys.IsEmpty
        (if unknownUsageKeys.IsEmpty then $"{Blade.CliCommands.usageTestBlockKeys.Length} keys" else $"not a test block: {listed unknownUsageKeys}")
    // The smoke sample (`blade test smoke`, the CI lane on every push) takes
    // at least one file from EVERY single-file directory: a directory it
    // skipped would be one a push never compiles.
    let smoke = Blade.Tests.Corpus.smokeSample ()
    let unsampled =
        single |> List.filter (fun d ->
            match smoke |> List.tryFind (fun (sd, _) -> sd = d) with
            | Some (_, tests) -> tests.IsEmpty
            | None -> true)
    record "every single-file directory is in the smoke sample" unsampled.IsEmpty
        (if unsampled.IsEmpty then $"{smoke |> List.sumBy (snd >> List.length)} programs from {smoke.Length} directories (stride {Blade.Tests.Corpus.smokeStride})" else $"not sampled: {listed unsampled}")
    // Every diagnostic CODE a pin names is one the registry knows. A pin is
    // matched against what the compiler EMITS, so a code can be raised, pinned
    // and green for months while Diagnostics.Codes -- and with it `ide
    // surface` and the knowledge base -- has never heard of it (BL1003 and
    // BL1004 were). The registry-side tests cannot see that: they only walk
    // codes that are already registered.
    let codeRe = System.Text.RegularExpressions.Regex @"\bBL\d{4}\b"
    let sources =
        (single |> List.collect (fun d ->
            Blade.Tests.Corpus.category d |> List.map (fun (n, src) -> ($"{d}: {n}", src))))
        @ (multi |> List.collect (fun d ->
            Blade.Tests.Corpus.multiFileCategory d
            |> List.collect (fun (n, parts) -> parts |> List.map (fun (_, src) -> ($"{d}: {n}", src)))))
    let unregisteredPins =
        [ for (where, src) in sources do
            let errorCodes = Blade.Tests.Expect.parseDiagPins src |> fst |> List.map _.PinCode
            let warnCodes = Blade.Tests.Expect.parseWarnPins src |> fst
            // every ALTERNATIVE of an `// ABORT: A || B` pin names a code
            // the registry must know, not only the first
            let abortCodes =
                Blade.Tests.Expect.parseAbortExpectations src
                |> List.collect Blade.Tests.Expect.abortPinAlternatives
                |> List.collect (fun s -> [ for m in codeRe.Matches s -> m.Value ])
            for c in List.distinct (errorCodes @ warnCodes @ abortCodes) do
                if codeRe.IsMatch c && not (Blade.Diagnostics.Codes.isRegistered c) then
                    yield (c, where) ]
    record "every diagnostic code a corpus pin names is registered" unregisteredPins.IsEmpty
        (if unregisteredPins.IsEmpty then $"{sources.Length} files"
         else
            unregisteredPins
            |> List.groupBy fst
            |> List.map (fun (c, hits) -> $"{c} ({hits.Length} files, e.g. {snd hits.Head})")
            |> String.concat "; "
            |> fun s -> s + " -- add it to Diagnostics.Codes.registryEntries, protocol/data/diagnostics.json and regenerate protocol/surface.json")
    // One test per NUMBER per directory (deep review R6): a citation like
    // `functions/656` must name one file.
    let dupNumbers = Blade.Tests.Corpus.duplicateNumbers ()
    record "no corpus number names two tests in one directory" dupNumbers.IsEmpty
        (if dupNumbers.IsEmpty then ""
         else
            let shown =
                dupNumbers |> List.truncate 8
                |> List.map (fun (d, n, names) -> $"""{d}/{n}: {String.concat " | " names}""")
                |> String.concat "; "
            $"{dupNumbers.Length} duplicated: {shown} -- renumber one file above the directory's highest number")
    // The pin grammar every lane reads (the compiled run, the interpreter
    // differential, the diff oracles all go through Expect): a NESTED Bool
    // pin -- what a rank-2 comparison prints -- is an assertion, not a
    // malformed line, and it is judged on its elements against either
    // printed row form.
    let nestedBoolSrc = "// EXPECT: m = [[false, true], [false, false]]"
    let nestedPins = Blade.Tests.Expect.parseExpectedValues nestedBoolSrc
    record "a nested Bool pin parses to its row-major elements"
        (nestedPins = [ Blade.Tests.Expect.ExpectedArray1DBool ("m", [false; true; false; false]) ]
         && (Blade.Tests.Expect.parseMalformedExpectLines nestedBoolSrc).IsEmpty)
        $"%A{nestedPins}"
    let judge (out: string) = Blade.Tests.Expect.checkExpectedValues nestedPins out
    record "a nested Bool pin matches the nested and the flat printed forms"
        (judge "m = [[false, true], [false, false]]\n" = Ok ()
         && judge "m = [false, true, false, false]\n" = Ok ()) ""
    record "a nested Bool pin refuses a differing element and a differing count"
        ((match judge "m = [[false, true], [false, true]]\n" with Error _ -> true | Ok () -> false)
         && (match judge "m = [[false, true]]\n" with Error _ -> true | Ok () -> false)) ""
    let badNested = "// EXPECT: m = [[false, maybe], [true, false]]\n// EXPECT: n = [[true], []]"
    record "a nested Bool pin with a non-Bool leaf or an empty row is malformed, not dropped"
        ((Blade.Tests.Expect.parseMalformedExpectLines badNested).Length = 2
         && (Blade.Tests.Expect.parseExpectedValues badNested).IsEmpty) ""
    // T11: an array of tuples or structs prints its cells like their literals,
    // so its pin is an assertion too: exact text, rank 1 or a rank-2 nest. An
    // unbalanced one is malformed.
    let aggSrc = "// EXPECT: t = [(1, a), (2, b)]\n// EXPECT: g = [[(1, true)], [(2, false)]]\n// EXPECT: p = [[P { x = 1.0 }], [P { x = 2.0 }]]"
    let aggPins = Blade.Tests.Expect.parseExpectedValues aggSrc
    record "an array of tuples or structs is a pin of its exact text"
        (aggPins = [ Blade.Tests.Expect.ExpectedAggregate ("t", "[(1, a), (2, b)]")
                     Blade.Tests.Expect.ExpectedAggregate ("g", "[[(1, true)], [(2, false)]]")
                     Blade.Tests.Expect.ExpectedAggregate ("p", "[[P { x = 1.0 }], [P { x = 2.0 }]]") ]
         && Blade.Tests.Expect.checkExpectedValues aggPins "t = [(1, a), (2, b)]\ng = [[(1, true)], [(2, false)]]\np = [[P { x = 1.0 }], [P { x = 2.0 }]]\n" = Ok ()
         && (Blade.Tests.Expect.parseMalformedExpectLines "// EXPECT: t = [(1, a), (2, b]").Length = 1) ""
    // The `// ABORT:` alternation (decision 6, 2026-12-08): `A || B` holds
    // when the output contains A or B; a plain pin is judged as before; the
    // pins of a test are a conjunction.
    let abortSrc = "// ABORT: BL8006 || BL8013\n// ABORT: .blade:4"
    let abortPins = Blade.Tests.Expect.parseAbortExpectations abortSrc
    let holds out = Blade.Tests.Expect.abortPinsHold out abortPins
    let outA = "error[BL8006]: index 7 outside Row\n  --> p.blade:4\n"
    let outB = "error[BL8013]: integer division by zero\n  --> p.blade:4\n"
    let outNeither = "error[BL8014]: float-to-int cast of a non-finite value\n  --> p.blade:4\n"
    record "an ABORT alternation parses to one pin of two alternatives"
        (abortPins = [ "BL8006 || BL8013"; ".blade:4" ]
         && Blade.Tests.Expect.abortPinAlternatives "BL8006 || BL8013" = [ "BL8006"; "BL8013" ]
         && Blade.Tests.Expect.hasAbortAlternation abortPins
         && not (Blade.Tests.Expect.hasAbortAlternation [ "BL8006"; ".blade:4" ])) ""
    record "an ABORT alternation holds on either alternative"
        (holds outA && holds outB) ""
    record "an ABORT alternation fails on neither alternative, and every other pin still must hold"
        (not (holds outNeither)
         && not (holds "error[BL8006]: index 7 outside Row\n  --> p.blade:9\n")) ""
    record "a plain ABORT pin behaves as before (the output contains it)"
        (Blade.Tests.Expect.abortPinHolds outA "outside Row"
         && not (Blade.Tests.Expect.abortPinHolds outB "outside Row")
         && Blade.Tests.Expect.abortPinAlternatives "outside Row" = [ "outside Row" ]) ""
    record "the output before an abort stops at the first error line"
        (Blade.Tests.Expect.textBeforeAbort ("x = 1\n" + outA) = "x = 1"
         && Blade.Tests.Expect.textBeforeAbort "x = 1\ny = 2" = "x = 1\ny = 2") ""
    let count o = results |> Seq.filter (fun (_, r) -> r = o) |> Seq.length
    let passed, failed = count TH.Pass, count TH.Fail
    let failedNames = results |> Seq.filter (fun (_, r) -> r = TH.Fail) |> Seq.map fst |> List.ofSeq
    TH.printFooter blockName [ $"{passed} passed"; $"{failed} failed" ]
    { TH.BlockResult.Block = blockName
      Passed = passed
      Failed = failed
      Skipped = 0
      FailedNames = failedNames }

/// Run the full suite, appending the CLI smoke block and the strict-pin block
/// (which live in this file -- see runAllTestsFullWith's doc comment for why they're passed in).
/// `resolveTest` is the `blade test` resolver the CLI smoke and corpus-wiring blocks read.
/// `lastBlocks`: blocks that read the key table itself, which is declared below
/// and whose `--llvm-backend` row runs this suite (without them).
let internal runFullSuiteWith (lastBlocks: (unit -> TH.BlockResult) list) (resolveTest: string list -> TestInvocation) (opts: FullSuiteOptions) =
    // The CLI block is one of the slow ones the integration run leaves out.
    let cli = if opts.Integration then [] else [ runCliSmokeTestsWith resolveTest ]
    let others =
        [ runStrictPinTests; runValidationCodeTests; runSurfacingTests; runSurfaceTests
          runIdeServeTests; runIdeEvalTests; runIdeCellsTests; runIdeReferencesTests
          (fun () -> Blade.Tests.KnobsTests.runKnobsSyncTests suiteClearedKnobs suitePinnedKnobs)
          Blade.Tests.IRTraversalTests.runIrTraversalFastTests
          Blade.Tests.IRWalkerCensus.runIrWalkerCensusFastTests
          Blade.Tests.EmitterNameTests.runEmitterNameSyncTests
          Blade.Tests.RingProverTests.runRingProverTests
          runCorpusWiringTestsWith resolveTest ]
    runAllTestsFullWith (cli @ others @ lastBlocks) opts

// --- The `blade test` key map as data (K18) ---
//
// Every single-word `blade test <key>` is a row of `testKeyTable`: its
// spellings and the blocks it runs. `resolveTestInvocation` turns the words
// after `test` into a `TestInvocation` WITHOUT running anything (it reads the
// corpus directory only where the dispatch has to: the unknown-category
// guard of the lane forms and the corpus-category fallback);
// `dispatchTestClean` runs what it resolved to. (The types are declared
// above the CLI smoke block, whose cases and the corpus-wiring block's read
// the resolver they are handed.)

/// The single-word keys, in the dispatcher's order (the first row naming a
/// key answers it).
let internal testKeyTable : TestKeyRow list =
    [ // The --strict-pins CLI gate standalone. In-process, no toolchain; also part of the full suite.
      { Keys = [ "strict-pins"; "strictpins" ]; Run = Blocks [ runStrictPinTests ] }
      // IR-validation backstops keep their own code at the CLI. In-process,
      // no toolchain; also part of the full suite.
      { Keys = [ "validation-codes"; "validationcodes" ]; Run = Blocks [ runValidationCodeTests ] }
      // THE SMOKE SAMPLE (Corpus.smokeSample): from every single-file corpus
      // directory its first file and every file numbered a multiple of
      // Corpus.smokeStride, reject probes included, on the default lane --
      // the corpus programs the CI `smoke` lane compiles and runs on every
      // push and pull request (the whole corpus is nightly).
      { Keys = [ "smoke" ]
        Run =
          Exits (fun () ->
              let sample = Blade.Tests.Corpus.smokeSample ()
              let tests = sample |> List.collect snd
              printfn "Smoke sample: %d programs from %d corpus directories (first file + every number divisible by %d)"
                  tests.Length sample.Length Blade.Tests.Corpus.smokeStride
              let r = runTestCategoryFull "Smoke" tests "./generated_cpp_tests"
              if r.Failed = 0 then 0 else 1) }
      { Keys = [ "ir-traversal"; "irtraversal" ]; Run = Blocks [ Blade.Tests.IRTraversalTests.runIrTraversalTests; Blade.Tests.IRWalkerCensus.runIrWalkerCensusTests ] }
      { Keys = [ "emitter-names"; "emitternames" ]; Run = Blocks [ Blade.Tests.EmitterNameTests.runEmitterNameTests ] }
      { Keys = [ "stack-guard"; "stackguard" ]; Run = Blocks [ Blade.Tests.StackGuardTests.runStackGuardTests ] }
      { Keys = [ "ring-prover"; "ringprover" ]; Run = Blocks [ Blade.Tests.RingProverTests.runRingProverTests ] }
      { Keys = [ "proof-links"; "prooflinks" ]; Run = Blocks [ Blade.Tests.ProofBridgeTests.runProofLinksTests ] }
      { Keys = [ "proof-bridge"; "proofbridge" ]; Run = Blocks [ Blade.Tests.ProofBridgeTests.runProofLinksTests; Blade.Tests.ProofBridgeTests.runProofBridgeTests ] }
      // Every tests/corpus directory is consumed by the default suite, the
      // interpreter differential and a `blade test <dir>` key. In-process,
      // no toolchain; also part of the full suite.
      { Keys = [ "corpus-wiring"; "corpuswiring" ]
        Run = WithResolver (fun resolve -> if (runCorpusWiringTestsWith resolve ()).Failed = 0 then 0 else 1) }
      // Every ```blade block in CLAUDE.md and docs/: checked through the
      // corpus front end, run when it pins values, refused when tagged
      // `rejects`; `sketch` blocks are skipped (tests/DocTests.fs).
      { Keys = [ "docs" ]; Run = Blocks [ (fun () -> Blade.Tests.DocTests.runDocTests None) ] }
      // Warning/suggestion surfacing: codes, streams, and survival of the checker's error path.
      { Keys = [ "surfacing" ]; Run = Blocks [ runSurfacingTests ] }
      // The language-surface dump: renderer shape, the serve arm, and the
      // committed protocol/ snapshots (freshness + the diagnostics KB).
      { Keys = [ "surface" ]; Run = Blocks [ runSurfaceTests ] }
      // The NDJSON daemon protocol, driven in-process. No toolchain, no spawn.
      { Keys = [ "ide-serve"; "ideserve" ]; Run = Blocks [ runIdeServeTests ] }
      // The notebook lane: session semantics over NDJSON, interpreter only.
      { Keys = [ "ide-eval"; "ideeval" ]; Run = Blocks [ runIdeEvalTests ] }
      // The notebook lane's check half: assembly + per-cell windows.
      { Keys = [ "ide-cells"; "idecells" ]; Run = Blocks [ runIdeCellsTests ] }
      // The navigation payload: definition/use spans, shadowing, name tokens.
      { Keys = [ "ide-references"; "idereferences"; "ide-refs" ]; Run = Blocks [ runIdeReferencesTests ] }
      // gram/matmul/dot/gemv route to blade_linalg:: when the BLAS gate is
      // on, else Blade's own loops; shim inclusion, routing policy table.
      // Plus the runtime contiguity probe (needs g++): n=2 packed-symmetric
      // must be REFUSED, not handed to BLAS past its pool.
      { Keys = [ "linalg" ]
        Run =
          Blocks
            [ Blade.Tests.LinAlgTests.runLinAlgEmissionTests
              Blade.Tests.LinAlgTests.runLinAlgProbeTests
              Blade.Tests.LinAlgTests.runLinAlgEmptyTests
              Blade.Tests.LinAlgTests.runSyrkTileTests
              Blade.Tests.LinAlgTests.runRowContractionTileTests
              Blade.Tests.LinAlgTests.runBlasTierTests ] }
      // Zero rows / columns on the BLAS and LAPACK adapters alone.
      { Keys = [ "linalg-empty" ]; Run = Blocks [ Blade.Tests.LinAlgTests.runLinAlgEmptyTests ] }
      // The antisym-pair and rank-3 simplex tiles alone: emission routes,
      // raw-bit vs the serial forms (contract=off) and the one-fma chains
      // (contract=fast), vfmadd census.
      { Keys = [ "row-tile"; "rowtile"; "antisym-tile"; "simplex-tile" ]; Run = Blocks [ Blade.Tests.LinAlgTests.runRowContractionTileTests ] }
      // The packed-triangle SYRK tile alone: raw-bit vs the serial prodsum
      // (contract=off) and the one-fma chain (contract=fast), vfmadd census.
      { Keys = [ "syrk-tile"; "syrktile" ]; Run = Blocks [ Blade.Tests.LinAlgTests.runSyrkTileTests ] }
      // The explicit K-lane vector fold forms (review M9/M14): raw-bit vs
      // the scalar model of the lane tree in both contraction modes, the
      // Path B partition threaded vs serial-within-chunk, vfmadd census.
      { Keys = [ "fold-lanes"; "foldlanes" ]; Run = Blocks [ Blade.Tests.LinAlgTests.runFoldLanesTests ] }
      // The vector bodies of exp, log, pow, sin and cos: raw bits vs the scalar libm, and the includes.
      { Keys = [ "vector-math" ]; Run = Blocks [ Blade.Tests.LinAlgTests.runVectorMathTests ] }
      // Structural pins for the doctor's rows and JSON shape; the probes
      // run for real but machine-dependent statuses are not asserted.
      { Keys = [ "doctor" ]; Run = Blocks [ Blade.Tests.DoctorTests.runDoctorTests ] }
      // Which capture each closure site emits: a closure VALUE copies
      // (`[=] ... mutable`), a kernel wrapper and a closure over a
      // reassigned binding keep `[&]`. Pure codegen string checks.
      { Keys = [ "closure-capture" ]; Run = Blocks [ Blade.Tests.Functions.runClosureCaptureEmissionTests ] }
      // `blade setup`'s pure halves: argument parsing + the toolchain-file
      // merge/remove roundtrip. No network, no git, no make.
      { Keys = [ "setup" ]; Run = Blocks [ Blade.Tests.SetupTests.runSetupTests ] }
      // The cross-module corpus (tests/corpus/multifile), standalone. Also
      // part of the full suite; broken out because it is the only slice that
      // exercises `lowerMultiSource` and therefore the only one that can see
      // a cross-module shape specialization.
      { Keys = [ "multifile" ]
        Run = Blocks [ (fun () -> runMultiFileTestsFull "Multi-File Modules" multiFileTests "./generated_cpp_tests") ] }
      // File-based module resolution + stdlib/units/SI.blade: search path,
      // transitive walk, cycle/duplicate/missing refusals, and the
      // byte-identity claim for a file with no imports. Needs real files, so
      // it writes a scratch tree under TEMP; front-end only apart from one
      // value case that skips without g++.
      { Keys = [ "module-resolve"; "moduleresolve"; "modres" ]; Run = Blocks [ Blade.Tests.ModuleResolveTests.runModuleResolveTests ] }
      // Which call sites earn a shape-specialized copy and which decline.
      // Pure lowering + codegen, no toolchain.
      { Keys = [ "shapespec"; "shape-spec" ]; Run = Blocks [ Blade.Tests.ShapeSpecTests.runShapeSpecTests ] }
      // Which index tags reach the flat elementwise path and which decline.
      // Pure lowering + codegen, no toolchain.
      { Keys = [ "flatpath"; "flat-path" ]; Run = Blocks [ Blade.Tests.FlatPathTests.runFlatPathTests ] }
      // Which caret-parameter reads carry a BL8006 guard: the array
      // instance at a named axis does, a proven position does not, and an
      // anonymous slot is proven or checked like a named one (G192 (1), both
      // lanes' emission). Pure lowering + codegen, no toolchain.
      { Keys = [ "instance-guards"; "instanceguards" ]; Run = Blocks [ Blade.Tests.IndexTypes.runInstanceGuardEmissionTests ] }
      // The halo access record and the reverse-mode halo route
      // differential: gather vs scatter, byte-for-byte on the same
      // programs. Emission pins run everywhere; the differential needs g++.
      { Keys = [ "access" ]; Run = Blocks [ Blade.Tests.AccessTests.runAccessTests ] }
      // The RNG mirror's Philox4x32-10 generator against Random123's
      // published known-answer vectors, and the `_at` address identities.
      { Keys = [ "rand-mirror" ]; Run = Blocks [ Blade.Tests.RandMirrorTests.runRandMirrorTests ] }
      // The precompiled prelude (Build.fs, BLADE_PCH): built at the second
      // sighting, used after, and a compile that fails with it re-run without.
      { Keys = [ "pch" ]; Run = Blocks [ Blade.Tests.PchTests.runPchTests ] }
      // nvcc's contraction flag and the clang stamp (Build.fs): no compiler runs.
      { Keys = [ "build-lines" ]; Run = Blocks [ Blade.Tests.BuildLineTests.runBuildLineTests ] }
      // Gap G92: a reassigned array frees its previous pool (owned move).
      { Keys = [ "owned-move"; "ownedmove" ]; Run = Blocks [ Blade.Tests.OwnedMoveTests.runOwnedMoveTests ] }
      // Decision G1285: the C++ lane's dense arrays without a row table (BLADE_FLAT_ROWS=1).
      { Keys = [ "flat-rows"; "flatrows" ]; Run = Blocks [ Blade.Tests.FlatRowsTests.runFlatRowsTests ] }
      // Gap G685: the storage decision of small arrays, the IR's half, the emitter's, and the two over the corpus.
      { Keys = [ "small-storage"; "smallstorage" ]; Run = Blocks [ Blade.Tests.SmallStorageTests.runSmallStorageTests ] }
      // The private memo v1's plan (decision-6 round, L13): each witness of
      // tests/corpus/private-memo's record, a cuda decline, an escaping use,
      // the gate. Pure lowering. (The corpus directory is `private-memo`.)
      { Keys = [ "private-memo-plan"; "privatememoplan" ]; Run = Blocks [ Blade.Tests.PrivateMemoTests.runPrivateMemoTests ] }
      // Decision G848: the NaN rule, on (off by default), over tests/nan-poison.
      { Keys = [ "nan-poison"; "nanpoison" ]; Run = Blocks [ Blade.Tests.NanPoisonTests.runNanPoisonTests ] }
      // Round-2 cell epilogues (B1 / B2r): the licensed and threaded forms
      // by raw bits, NEW vs BLADE_CELL_EPILOGUE=0, both contraction modes,
      // fixed team sizes; the LLVM lane's parity under the identity regime.
      { Keys = [ "cell-epilogue"; "cellepilogue" ]; Run = Blocks [ Blade.Tests.CellEpilogueTests.runCellEpilogueTests ] }
      // Wave 3 (E-G5): the threaded `let rec` step -- the threaded build
      // vs the threads-off build by raw bits (trajectory, scalar, observed
      // team) at fixed team sizes, licensed and repro.
      { Keys = [ "rec-step"; "recstep" ]; Run = Blocks [ Blade.Tests.RecStepTests.runRecStepTests ] }
      // The ordered orbit scatter executed in both lanes against walk-forced
      // twins under BLADE_FP_REPRO=1 BLADE_FP_CONTRACT=off: finite-value
      // identity, signed zero, NaN-equivalence, at every scatter_g and with
      // the knob off.
      { Keys = [ "orbit-scatter"; "orbitscatter" ]; Run = Blocks [ Blade.Tests.OrbitScatterTests.runOrbitScatterTests ] }
      // The semantic-equivalence layer's emission pins: freeze-idiom
      // recognition derives the break without the abort, `while` keeps
      // both, non-absorbing guards decline. Pure lowering + codegen.
      { Keys = [ "optimize" ]; Run = Blocks [ Blade.Tests.OptimizeTests.runOptimizeTests ] }
      // math.eigh routes to blade_lapack::blade_eigh_{packed,dense}_{s,d,c,z}
      // when the LAPACK gate is on with no explicit sweeps budget, else the
      // cyclic-Jacobi source; complex tuple typing; BLAS/LAPACK dependency
      // separation; inferEigh rejections (e.g. complex-symmetric).
      { Keys = [ "lapack" ]; Run = Blocks [ Blade.Tests.LapackTests.runLapackEmissionTests ] }
      // IR-level F# unit tests for the type normalizer. No Blade source pipeline.
      { Keys = [ "normalize" ]; Run = Blocks [ runNormalizeTests ] }
      // Display-frame BYTES + both channels (REPL sentinel line, `ide serve`
      // display array). Drives the interpreter and the session engine
      // directly -- no g++, no editor.
      { Keys = [ "display-frames" ]; Run = Blocks [ Blade.Tests.Display.runDisplayTests ] }
      // The GR render lane: renderPlot's frame bytes and argument rules, and
      // the worker protocol against a fake helper the block writes itself.
      // No GR needed -- the one case that wants a real gr-render skips.
      { Keys = [ "gr-render" ]; Run = Blocks [ Blade.Tests.GrRender.runGrRenderTests ] }
      // TypeCheck-level F# unit tests for the unify fast path: constructs
      // IRType values directly and calls unify. No Blade source pipeline.
      { Keys = [ "unify" ]; Run = Blocks [ runUnifyTests ] }
      // IR-level F# unit tests for the validateArrowShape gate at
      // mkVirtualArrayArrow entry. No Blade source pipeline.
      { Keys = [ "validate-arrow" ]; Run = Blocks [ runValidateArrowTests ] }
      // Type-level structural assertions on lowered Blade source: deduced IR
      // type (rank, per-group arity+symmetry, elem type) via matchesTypePattern. No codegen/run.
      { Keys = [ "type-structure" ]; Run = Blocks [ Blade.Tests.TypeStructure.runTypeStructureTests ] }
      // IR-level F# unit tests for the exprAttrs bottom-up attribute
      // computation. No Blade source pipeline.
      { Keys = [ "attrs" ]; Run = Blocks [ runAttrsTests ] }
      // F# unit tests for the contains-substitution mechanism in exprToCpp:
      // renders IR fragments with populated and empty SubstMaps. No Blade source pipeline.
      { Keys = [ "subst" ]; Run = Blocks [ runCodeGenSubstTests ] }
      // F# unit tests for the canonical ExprShape traversal:
      // childrenOf/rebuildWith round-trips, mapIRExpr identity, and
      // collectVarRefsIR completeness. No Blade source pipeline.
      { Keys = [ "shape" ]; Run = Blocks [ Blade.Tests.Shape.runShapeTests ] }
      // Differential gate: this binary vs the pinned ./oracle build over
      // the dense corpus slice -- identical printed VALUES required.
      { Keys = [ "diff-oracle" ]
        Run = Blocks [ (fun () -> Blade.Tests.DiffOracle.runDiffOracleTests true Blade.Tests.DiffOracle.denseSlice) ] }
      // Optimizer differential: every corpus program (single-file
      // categories + multifile) with every Blade.Optimize gate OFF vs ON.
      // Emission-only for programs the optimizer leaves untouched; the
      // rest are compiled and run both ways (needs g++). Standalone only.
      { Keys = [ "opt-diff"; "optdiff" ]
        Run = Blocks [ (fun () -> Blade.Tests.OptDiff.runOptDiffTests (Blade.Tests.Corpus.singleFileCategories ()) true) ] }
      // The optimizer differential under the DEFAULT floating-point policy
      // (licensed folds, contraction on), compared with the `test llvm`
      // token rule (tests/OptDiff.fs runOptDiffTestsWith). Standalone only;
      // the `opt-diff` lane's own time is unchanged.
      { Keys = [ "opt-diff-licensed" ]
        Run = Blocks [ (fun () -> Blade.Tests.OptDiff.runOptDiffTestsWith true (Blade.Tests.Corpus.singleFileCategories ()) true) ] }
      // Interpreter differential gate: tree-walking IR interpreter vs the
      // compiled binary over the supported corpus slice -- byte-identical normalized stdout required.
      { Keys = [ "interp" ]
        Run = Blocks [ (fun () -> Blade.Tests.InterpDiff.runInterpDiffTests (Blade.Tests.InterpDiff.currentSlice ())) ] }
      // Error-location tests: deliberately broken sources, asserting the reported line. No C++ pipeline.
      { Keys = [ "spans" ]; Run = Blocks [ Blade.Tests.Spans.runSpanTests ] }
      // Diagnostics core (renderer + registry) and the diagnostics corpus
      // (broken sources with pinned codes/spans). No C++ pipeline.
      // BL4011 suggestions: pinned (and pinned-ABSENT) over the ml-equiv corpus.
      { Keys = [ "diagnostics" ]
        Run =
          Blocks
            [ Blade.Tests.DiagnosticsCore.runDiagnosticsCoreTests
              Blade.Tests.DiagCorpus.runDiagCorpusTests
              Blade.Tests.DiagCorpus.runCertSuggestTests ] }
      // Deduction parity gate: the typed rep-status deduction vs the seam
      // inference, proposal by proposal over the ml-equiv corpus. In-process, no C++ pipeline; also part of the full suite.
      { Keys = [ "rep-differential"; "repdifferential" ]; Run = Blocks [ Blade.Tests.RepDifferential.runRepDifferentialTests ] }
      // Declared-certificate agreement gate: the typed walker's SECOND
      // OPINION on every certificate the elaboration seam already checked.
      // Zero disagreements over the ml-equiv corpus (else a compiler bug).
      { Keys = [ "rep-check"; "repcheck" ]; Run = Blocks [ Blade.Tests.RepCheckAgreement.runRepCheckAgreementTests ] }
      // Rejection-parity census: the only gate that looks at REFUSED
      // programs. For every ml-equiv reject-probe, measures what the typed
      // walker would say by shadowing the `ml.equiv` pin so it reaches typecheck.
      { Keys = [ "rep-reject"; "repreject" ]; Run = Blocks [ Blade.Tests.RepRejectCensus.runRepRejectCensusTests ] }
      // Differential-harness oracles checked against hand-computed / analytic values.
      { Keys = [ "oracles" ]; Run = Blocks [ Blade.Tests.OracleReview.runOracleTests ] }
      // OrbIdx cardinality fold, canonicalizer, segment-peeled traversal
      // stream, and rank/unrank pair (src/OrbRank.fs), pinned against
      // brute-force canonicalization as SET and ORDER (a read->write roundtrip can't catch an order mismatch).
      { Keys = [ "orbrank"; "orb-rank" ]; Run = Blocks [ Blade.Tests.OrbRankReview.runOrbRankTests ] }
      // TreeIdx shape validation, the derived preorder tables, and the
      // path <-> leaf-offset pair (src/TreeRank.fs), pinned against a
      // brute-force recursion over an independent nested-shape ADT as SET and ORDER, plus subtree contiguity.
      { Keys = [ "treerank"; "tree-rank" ]; Run = Blocks [ Blade.Tests.TreeRankReview.runTreeRankTests ] }
      // T_{j,l} Sym-power occurrence tables (SymPowerTables.fs): exact
      // rational kernel/Gram pins, the realization phase rule, realCG completeness.
      { Keys = [ "sympower"; "sympower-tables" ]; Run = Blocks [ Blade.Tests.SymPowerTablesReview.runSymPowerTablesTests ] }
      // Sym^k label basis checked against isotypic projectors from an
      // independent Casimir-Lagrange route (exact integer/rational).
      { Keys = [ "polyoracle"; "poly-oracle" ]; Run = Blocks [ Blade.Tests.PolyOracleReview.runPolyOracleTests ] }
      // Exact so(3) generator tables and the radical-vector Lie discharger
      // (MLLieDischarge.fs): assemble/exponentiate each table, compare
      // against the real Wigner action fit from solid harmonics, plus exact
      // algebra (skew-symmetry, brackets, Casimir) and negative controls.
      { Keys = [ "lietables"; "lie-tables" ]; Run = Blocks [ Blade.Tests.LieTablesReview.runLieTablesTests ] }
      // Sn permutation-module counting layer (MLPermSpec.fs): RGS partition
      // enumeration vs the Stirling recurrence and an independent
      // enumerator, witness-unitriangularity, perm_weight/bias_dim sizing.
      { Keys = [ "permspec"; "perm-spec" ]; Run = Blocks [ Blade.Tests.PermSpecReview.runPermSpecTests ] }
      // Coarsening-indicator basis checked for COMPLETENESS against the
      // exact rational Reynolds projector over Q; Gram closed form from an
      // independent union-find join. BigInteger fractions, no float/tolerance.
      { Keys = [ "permoracle"; "perm-oracle" ]; Run = Blocks [ Blade.Tests.PermOracleReview.runPermOracleTests ] }
      // Constrained-record COUNTING layer (StructIdxSpec.fs): box
      // enumeration over per-field INCLUSIVE bounds with a two-route
      // certificate (flat filter vs arrow-style heads filter, set AND
      // order), the CGm112 anchor sweep, idx_card(R) via resolveStatics.
      { Keys = [ "structidx"; "struct-idx" ]; Run = Blocks [ Blade.Tests.StructIdxSpecReview.runStructIdxSpecTests ] }
      // Independently coded recursive per-field enumerator over the same
      // solution sets, compared against StructIdxSpec.enumerateBox as SET and ORDER.
      { Keys = [ "structidxoracle"; "struct-idx-oracle" ]; Run = Blocks [ Blade.Tests.StructIdxOracle.runStructIdxOracleTests ] }
      // Point-group counting layer (MLPointSpec.fs): frozen {C4, D4} tables
      // and their integrity certificate (closure vs declared order,
      // orthogonality, FS indicators, R-Burnside trap sum), 9-vs-5 FS
      // contrast, generic e-weighted core vs MLSpec.homDim/homBlocks (15-spec sweep).
      { Keys = [ "pgspec"; "pg-spec" ]; Run = Blocks [ Blade.Tests.PointSpecReview.runPointSpecTests ] }
      // Emitted point-group Hom basis checked for COMPLETENESS against the
      // exact rational Reynolds projector over Q, Gram closed form d*I_e
      // per cell, three negative controls. BigInteger fractions throughout.
      { Keys = [ "pgoracle"; "pg-oracle" ]; Run = Blocks [ Blade.Tests.PgOracleReview.runPgOracleTests ] }
      // Standalone C++ runtime-layout tests for the contiguous-backing
      // allocate<>: contiguity/cardinality invariants value-checking Blade tests cannot catch.
      { Keys = [ "alloc" ]; Run = Blocks [ Blade.Tests.AllocTests.runAllocLayoutTests; Blade.Tests.AllocTests.runInterpLengthTests ] }
      // Standalone C++ wreath-class storage tests: segment-peeled traversal
      // order, cardinality fold, rank/unrank bijection, canon signs, overflow walls.
      { Keys = [ "orbwreath"; "orb-wreath" ]; Run = Blocks [ Blade.Tests.OrbWreathTests.runOrbWreathTests ] }
      // Codegen-string checks: `where omp(...)` reaches C++ as a pragma for
      // every kernel spelling, none for unannotated ones. No toolchain needed.
      { Keys = [ "omp-pragma" ]; Run = Blocks [ Blade.Tests.OmpTests.runOmpPragmaTests ] }
      // Comm-licensed parallel reductions: compile omp and serial spellings
      // of the same fold, diff values; Path-B determinism, collapse(2) gates. Needs g++.
      { Keys = [ "omp-reduce" ]; Run = Blocks [ Blade.Tests.OmpTests.runOmpReduceTests ] }
      // OpenMP thread-coverage: generate loop programs with codegen
      // test-mode instrumentation, compile -fopenmp, run with forced
      // threads, verify emitted pragmas form genuine parallel regions.
      { Keys = [ "omp-coverage" ]; Run = Blocks [ Blade.Tests.OmpTests.runOmpCoverageTests ] }
      // CLI smoke: compile+run a one-line .edgi via the user-facing compileToExe path.
      { Keys = [ "cli" ]; Run = WithResolver (fun resolve -> if (runCliSmokeTestsWith resolve ()).Failed = 0 then 0 else 1) }
      // CUDA kernel block (differential vs host-loop oracle) plus cuBLAS
      // swap-table verification. Skips without nvcc/GPU; on Windows run from x64 Native Tools prompt.
      // The toolchain-free buffer/emission checks ride along (they also run
      // in the full suite), so a targeted `test cuda` reaches them.
      { Keys = [ "cuda" ]
        Run =
          Blocks
            [ Blade.Tests.CudaTests.runBufferTypeTests
              Blade.Tests.CudaTests.runCudaTests
              Blade.Tests.CudaTests.runCublasSwapTests
              Blade.Tests.CudaTests.runCublasFailureExitTests ] }
      // MPI decomposition block (differential vs serial oracle under
      // mpiexec -n 1/2/4). Skips without g++ / -lmsmpi / mpiexec.
      { Keys = [ "mpi" ]; Run = Blocks [ Blade.Tests.MpiTests.runMpiTests ] }
      // The BLADE_LLVM lane: byte-pinned .ll emission (no toolchain needed)
      // plus the llvm-vs-C++ stdout differential over the scalar/functions/
      // loops corpora. STANDALONE ONLY -- deliberately absent from
      // isSuiteFlag and from FullSuiteOptions, so no combination of `blade
      // test` flags can fold it into the default suite: it spawns two native
      // compilers per corpus file. Skips cleanly without clang or g++.
      { Keys = [ "llvm" ]; Run = Exits Blade.Tests.LlvmTests.runLlvmTests }
      // The two-lane benchmark: codegen speed (IRProgram -> executable, per
      // lane) and runtime over four non-power-of-two shapes. Standalone for
      // the same reason `llvm` is, only more so -- it spawns hundreds of
      // compiler and executable invocations. Never fails on a slow ratio;
      // fails only on a refusal, a build error or a value disagreement.
      { Keys = [ "llvm-bench"; "llvmbench" ]; Run = Exits Blade.Tests.LlvmTests.runLlvmBench }
      // The ordinary suite with the CORPUS driven through the BLADE_LLVM lane
      // instead of the C++ emitter.
      //
      // Distinct from `blade test llvm`, and the distinction is the point.
      // That is a two-lane DIFFERENTIAL: it needs both compilers, and asks
      // whether the lanes agree. This runs ONE lane and judges it against the
      // corpus's own `// EXPECT:` pins -- no g++, one compiler per file, and
      // an answer about the LLVM lane that does not depend on the C++ lane
      // being right. Weaker per program (a pin covers only what it names) and
      // stronger in reach.
      //
      // A program the lane refuses SKIPS. It is never handed to the C++
      // emitter: `blade run`'s fallback is exactly wrong here, because it
      // would count C++ coverage as the LLVM lane's.
      { Keys = [ "--llvm-backend"; "llvm-backend" ]
        Run =
          WithResolver (fun resolve ->
              match resolveClang () with
              | None ->
                  eprintfn "test --llvm-backend: no clang found (put one on PATH, or set BLADE_LLVM_CLANG)."
                  eprintfn "      An error, not a skip: without clang EVERY corpus test would skip and the run would look green."
                  1
              | Some clang ->
                  printfn "Corpus back end: LLVM (clang: %s)" clang
                  printfn "A program the lane refuses is SKIPPED, never handed to the C++ emitter, so the totals below are this lane's own.\n"
                  setCorpusBackend LlvmBackend
                  try runFullSuiteWith [] resolve defaultFullSuiteOptions
                  finally setCorpusBackend CppBackend) }
      // Deliberately NOT a member of isSuiteFlag. Spelling it like one is a
      // reasonable guess given --omp/--cuda/--mpi, so say why it isn't
      // instead of letting it fall through to "Unknown test category".
      { Keys = [ "--llvm" ]
        Run =
          Exits (fun () ->
              eprintfn "test: --llvm is not a full-suite flag -- the llvm lane spawns two native compilers per corpus file, so it is standalone only."
              eprintfn "      Run 'blade test llvm' (or 'blade test llvm all' for every corpus category,"
              eprintfn "      'blade test llvm <corpus-dir>' / 'blade test llvm goldens' / 'blade test llvm-bench')."
              1) }
      // Differential timing: (r!)^d speedup of comm-annotation and
      // symmetric-type forms vs dense. Warns (never fails) on a slow ratio.
      { Keys = [ "timing" ]; Run = Blocks [ Blade.Tests.Benchmarks.runDifferentialTimingTests ] }
      // NetCDF provider tests 1-6 run against a mock NcFile. Tests 7-8 need
      // sample.nc + libnetcdf, else SKIP.
      { Keys = [ "netcdf" ]; Run = Exits Blade.Tests.NetcdfTests.runNetcdfTests }
      // Zarr provider tests. Hermetic (fixtures generated on the fly); only
      // the e2e compile+run blocks need g++ and skip without it.
      { Keys = [ "zarr" ]; Run = Exits Blade.Tests.ZarrTests.runZarrTests }
      // Four small Zarr programs: what the integration run holds of the block above.
      { Keys = [ "zarr-sample" ]; Run = Blocks [ Blade.Tests.ZarrTests.runZarrStreamSample ] }
      // CSV provider tests. Fully hermetic; only the e2e compile+run blocks
      // need g++ and skip without it.
      { Keys = [ "csv" ]; Run = Exits Blade.Tests.CsvTests.runCsvTests }
      // Icechunk provider tests. Fully hermetic; fixture repos are generated
      // on the fly by IcechunkWrite; only the e2e compile+run block needs
      // g++ and skips without it.
      { Keys = [ "icechunk" ]; Run = Exits Blade.Tests.IcechunkTests.runIcechunkTests }
      // The Python package (python/): pytest against this compiler. Skips
      // without a Python that has numpy and pytest (BLADE_PYTHON names one).
      { Keys = [ "python" ]; Run = Blocks [ Blade.Tests.PythonTests.runPythonTests ] }
      // The display print form (P3-26, src/PrintForm.fs): emission facts and
      // the three lanes' display text. Also in the default suite (RunAll.fs
      // yields `printForm`).
      { Keys = [ "print-form"; "printform" ]; Run = Blocks [ Blade.Tests.PrintFormTests.runPrintFormTests ] }
      // Input manifests + run records (plan-fortran-killer-2 section 7).
      // Also in the default suite (RunAll.fs yields `runRecord`).
      { Keys = [ "run-record"; "runrecord" ]; Run = Blocks [ Blade.Tests.RunRecordTests.runRunRecordTests ] }
      { Keys = [ "harness-integrity" ]; Run = Blocks [ Blade.Tests.RunAll.runHarnessIntegrityTests ] }
      // The icechunk checkout desugar (src/ProviderDesugar.fs). Pure
      // in-process AST rewrite; no toolchain, no fixtures, never skips.
      // Also in the default suite (RunAll.fs yields `providerDesugar`),
      // unlike the store-backed provider lanes.
      { Keys = [ "provider-desugar"; "providerdesugar" ]; Run = Exits Blade.Tests.ProviderDesugarTests.runProviderDesugarTests }
      // The example programs, run from their own directories and held to their
      // pins (also `blade test --examples`). Needs g++ and a checkout.
      { Keys = [ "examples" ]; Run = Blocks [ Blade.Tests.ExamplesTests.runExamplesTests ] }
      // Mixed-parallelism tests: order-table parse + gate-off degradation
      // run always; mpi+omp differentials need mpiexec and skip without it.
      { Keys = [ "hybrid" ]; Run = Exits Blade.Tests.HybridTests.runHybridTests } ]

/// The row that answers the single-word key `key`, if any.
let internal testKeyRow (key: string) : TestKeyRow option =
    testKeyTable |> List.tryFind (fun row -> List.contains key row.Keys)

/// TIER WIRING: the table behind `blade test integration` and `blade test
/// affected` (tests/TestMap.fs) still describes the harness: every key of
/// `testKeyTable` has exactly one row, every row names a key, no corpus
/// directory is spelled like the two verbs, and -- in a checkout -- every
/// source prefix matches a file. Part of the default suite.
let internal runTierWiringTests () : TH.BlockResult =
    let blockName = "Tier Wiring"
    TH.printHeader "Tier Wiring (every test key has a place in the integration run's table)"
    let results = ResizeArray<string * bool>()
    let check (name: string) (problems: string list) =
        TH.resultLine (if problems.IsEmpty then TH.Pass else TH.Fail) name (String.concat "; " problems)
        results.Add((name, problems.IsEmpty))
    let rows = Blade.Tests.TestMap.rows
    // borrow-oracle / borrow-gen / program-gen take arguments and are arms of the resolver,
    // not rows of the key table.
    let keys = (testKeyTable |> List.map (fun row -> List.head row.Keys)) @ [ "borrow-oracle"; "borrow-gen"; "program-gen" ]
    let named = rows |> List.map _.Key
    check "every test key has a row" [ for k in keys do if not (List.contains k named) then yield $"'{k}' has no row in tests/TestMap.fs" ]
    check "every row names a test key" [ for k in named do if not (List.contains k keys) then yield $"'{k}' is no `blade test` key" ]
    check "no key has two rows" [ for (k, n) in List.countBy id named do if n > 1 then yield $"'{k}' has {n} rows" ]
    check "no corpus directory is spelled like a verb"
        [ for d in Blade.Tests.Corpus.singleFileCategories () @ Blade.Tests.Corpus.multiFileCategories () do
            if d = "integration" || d = "affected" then yield $"tests/corpus/{d} is hidden by `blade test {d}`" ]
    // what a run may leave in the checkout (tests/CheckoutGuard.fs)
    check "a file a test leaves in the checkout counts, one a person writes does not"
        [ for (status, path, wanted) in
            [ ("!!", "tests/corpus/loops/blade_runtime.hpp", true); ("??", "tests/fixtures/csv_files/new.csv", true)
              (" M", "tests/fixtures/llvm/pool.ll", true); ("??", "out.nc", true); ("!!", "generated_omp_reduce/", true)
              ("??", "tests/corpus/loops/900_new.blade", false); (" M", "docs/testing.md", false); ("!!", "bin/", false)
              ("!!", "generated_cpp_tests/", false); ("!!", "proofs/BladeOptimal.vo", false) ] do
            if Blade.Tests.CheckoutGuard.counts status path <> wanted then yield $"{status} {path}: expected {wanted}" ]
    match Blade.Tests.TestMap.repoRoot () with
    | None -> printfn "  (source prefixes not checked: not inside a checkout)"
    | Some root ->
        let exists (prefix: string) =
            let full = System.IO.Path.Combine(root, prefix)
            System.IO.File.Exists full || System.IO.Directory.Exists full
            || (match Blade.Nullness.directoryOf full with
                | Some dir when System.IO.Directory.Exists dir ->
                    not (Seq.isEmpty (System.IO.Directory.EnumerateFiles(dir, Blade.Nullness.fileName full + "*")))
                | _ -> false)
        check "every source prefix matches a file"
            [ for row in rows do
                for s in Blade.Tests.TestMap.sourcesOf row do
                    if not (exists s) then yield $"{row.Key}: '{s}'" ]
    let failed = results |> Seq.filter (snd >> not) |> Seq.map fst |> List.ofSeq
    let passed = results.Count - failed.Length
    TH.printFooter blockName [ $"{passed} passed"; $"{failed.Length} failed" ]
    { Block = blockName; Passed = passed; Failed = failed.Length; Skipped = 0; FailedNames = failed }

/// The end of an integration run: is it green, and what is left to run.
let private integrationReport (suiteCode: int) : int =
    let missing =
        [ if not Blade.Build.capabilities.Value.HasGpp then yield "g++"
          if (Blade.Build.resolveClang ()).IsNone then yield "clang" ]
    printfn ""
    Blade.Tests.TestMap.printAffected "master"
    match missing with
    | [] -> suiteCode
    | tools ->
        printfn "INTEGRATION NOT GREEN: %s not found, so whole parts of the run were skipped." (String.concat " and " tools)
        1

/// Resolve the words after `test` without running anything.
let internal resolveTestInvocation (rest: string list) : TestInvocation =
    // `--omp` / `--cuda` / `--timing` / `--mpi` / `--interp` / `--diff-oracle` / `--examples`
    // opt the corresponding blocks into the full suite, in any combination;
    // each also has a standalone row in the table.
    let isSuiteFlag f =
        f = "--omp" || f = "--cuda" || f = "--timing" || f = "--mpi"
        || f = "--interp" || f = "--diff-oracle" || f = "--examples"
    match rest with
    | [] -> FullSuite defaultFullSuiteOptions
    | flags when flags |> List.forall isSuiteFlag ->
        FullSuite { IncludeOmp = List.contains "--omp" flags
                    IncludeCuda = List.contains "--cuda" flags
                    IncludeTiming = List.contains "--timing" flags
                    IncludeMpi = List.contains "--mpi" flags
                    IncludeInterpDiff = List.contains "--interp" flags
                    IncludeDiffOracle = List.contains "--diff-oracle" flags
                    IncludeExamples = List.contains "--examples" flags
                    Integration = false }
    | [ "integration" ] -> FullSuite { defaultFullSuiteOptions with Integration = true }
    | [ "affected" ] -> Affected "master"
    | [ "affected"; reference ] -> Affected reference
    | [ "tier-wiring" ] -> Key { Keys = [ "tier-wiring" ]; Run = Blocks [ runTierWiringTests ] }
    | [ "--ir-only" ] -> IrOnly
    | [ "--gen" ] -> GenOnly
    // Every single-word key. No arm above can take one (none is empty, a
    // suite flag, --ir-only or --gen), and every arm below that can take a
    // single word is the corpus-category fallback.
    | [ key ] when (testKeyRow key).IsSome -> Key (testKeyRow key).Value
    | "knobs" :: kargs -> Knobs kargs
    | [ ("ir-traversal" | "irtraversal"); "--write" ] -> Key { Keys = [ "ir-traversal" ]; Run = Blocks [ Blade.Tests.IRWalkerCensus.runIrWalkerCensusWrite ] }
    | [ ("proof-bridge" | "proofbridge" | "proof-links" | "prooflinks"); "--write" ] -> Key { Keys = [ "proof-links" ]; Run = Blocks [ Blade.Tests.ProofBridgeTests.runProofLinksWrite ] }
    | "program-gen" :: gargs -> Key { Keys = [ "program-gen" ]; Run = Exits (fun () -> Blade.Tests.ProgramGen.dispatchProgramGen gargs) }
    | (("borrow-oracle" | "borrow-gen") as bkey) :: bargs -> Key { Keys = [ bkey ]; Run = Exits (fun () -> if bkey = "borrow-gen" then Blade.Tests.BorrowGen.dispatchBorrowGen bargs else Blade.Tests.BorrowOracle.dispatchBorrowOracle bargs) }
    // Only the pages whose repo-relative path contains `page`.
    | [ "docs"; page ] -> DocsPage page
    // The differential lanes that take a LITERAL tests/corpus/<dir> name:
    // a name that is no such directory is a usage error, reported as one --
    // it used to escape as an exception from the corpus loader and surface as
    // BL9001, an "internal compiler error" for a typo.
    | [ ("diff-oracle" | "interp" | "opt-diff" | "optdiff" | "opt-diff-licensed" | "llvm") as lane; cat ]
            when not (corpusCategoryExists lane cat) ->
        UnknownLaneCategory (lane, cat)
    | [ ("diff-oracle" | "opt-diff" | "optdiff" | "opt-diff-licensed" | "interp" | "llvm") as lane; cat ] ->
        LaneCategory (lane, cat)
    | [ "--llvm-backend"; cat ] | [ cat; "--llvm-backend" ] -> LlvmBackendCategory cat
    | [ cat ] ->
        // Test a specific category: blade test basic, blade test loops, etc.
        match resolveCategoryKey cat with
        | Some (name, tests) -> Category (name, tests)
        | None -> UnknownCategory cat
    | _ -> Unrecognized

/// Run the full suite (Cli.fs's `--full` and `blade test`'s suite forms).
let internal runFullSuite opts = runFullSuiteWith [ runTierWiringTests ] resolveTestInvocation opts

/// Dispatch the `test` subcommand. `rest` is everything after "test".
///
/// Runs in `withSuiteEnvironment`: every `suiteClearedKnobs` variable UNSET and
/// BLADE_BLAS pinned off, the caller's values restored afterwards; says in one
/// line which ones it found set. `--print`
/// is refused outright: it selects which bindings a program prints, and the
/// corpus pins read the bindings it would drop.
let rec internal dispatchTest (rest: string list) : int =
    match rest with
    // An emission worker of `test opt-diff` (tests/OptDiff.fs): the parent's
    // suite environment, quietly, and no timing report -- its stdout is a pipe
    // the parent reads replies from.
    | "--opt-diff-worker" :: args ->
        withSuiteEnvironment true (fun () -> Blade.Tests.OptDiff.runOptDiffWorker args)
    | _ ->
    // Cli.fs strips `--print <names>` from argv (it is a mode for every verb)
    // and pins BLADE_PRINT before dispatch, so the flag is recognised from the
    // process command line rather than from `rest`.
    let argv = System.Environment.GetCommandLineArgs()
    let testVerbAt = argv |> Array.tryFindIndex (fun a -> a = "test")
    let printFlag =
        match testVerbAt with
        // Cli.fs strips the pair from ANY position, so look everywhere.
        | Some _ -> argv |> Array.contains "--print"
        | None -> false
    if printFlag then
        eprintfn "Error: --print is not valid on `blade test`: the corpus pins read every top-level binding, and --print would silence the ones it does not name."
        eprintfn "       Select a category instead (`blade test <category>`), or run one program with `blade run prog.blade --print a,b`."
        2
    elif (match testVerbAt with Some _ -> argv |> Array.contains "--print-form" | None -> false) then
        eprintfn "Error: --print-form is not valid on `blade test`: every pin, harness and differential gate reads the TEST print form, which `blade test` pins for its whole run (BLADE_PRINT_FORM=test)."
        eprintfn "       The display form is checked by its own block (`blade test print-form`); run one program with `blade run prog.blade --print-form display`."
        2
    else
    // `--timings <path>`: write the timing record (TestHarness.Timings) as
    // JSON. The table itself is printed after every run.
    let parsed =
        match rest |> List.tryFindIndex (fun a -> a = "--timings") with
        | Some i when i + 1 < rest.Length && not (String.IsNullOrWhiteSpace rest[i + 1] || rest[i + 1].StartsWith "-") ->
            let remaining = (rest |> List.take i) @ (rest |> List.skip (i + 2))
            if List.contains "--timings" remaining then Error "test takes at most one --timings"
            else Ok (Some rest[i + 1], remaining)
        | Some _ -> Error "--timings requires a destination path (e.g. test basic --timings times.json)"
        | None -> Ok (None, rest)
    match parsed with
    | Error why ->
        eprintfn "Error: %s" why
        2
    | Ok (timingsPath, rest) ->
        let code =
            TH.InternalLines.watching (fun () ->
                let code = withSuiteEnvironment false (fun () -> Blade.Tests.CheckoutGuard.watching (fun () -> dispatchTestClean rest))
                // (a full run's total has them already)
                TH.internalLinesBlock () |> Option.iter (fun block -> TH.printGrandTotal [ block ])
                if TH.InternalLines.reportedStrays () then 1 else code)
        TH.Timings.report timingsPath
        code

/// `dispatchTest` after the environment is made pristine: run what the words
/// resolve to (`resolveTestInvocation`).
and internal dispatchTestClean (rest: string list) : int =
    match resolveTestInvocation rest with
    | FullSuite opts when opts.Integration -> integrationReport (runFullSuite opts)
    | FullSuite opts -> runFullSuite opts
    | Affected reference ->
        Blade.Tests.TestMap.printAffected reference
        0
    | IrOnly -> runAllTests ()
    | GenOnly -> runAllTestsGenOnly ()
    | Key row ->
        match row.Run with
        | Blocks blocks ->
            let failed = blocks |> List.sumBy (fun block -> (block ()).Failed)
            if failed = 0 then 0 else 1
        | Exits lane -> lane ()
        | WithResolver lane -> lane resolveTestInvocation
    | Knobs kargs -> if (Blade.Tests.KnobsTests.runKnobsTests suiteClearedKnobs suitePinnedKnobs kargs).Failed = 0 then 0 else 1
    | DocsPage page ->
        let failed = (Blade.Tests.DocTests.runDocTests (Some page)).Failed
        if failed = 0 then 0 else 1
    | UnknownLaneCategory (lane, cat) ->
        let known =
            try Blade.Tests.Corpus.singleFileCategories () |> String.concat ", "
            with ex -> $"(the corpus itself was not found: {ex.Message})"
        eprintfn "error: unknown corpus category '%s' for `test %s` -- it takes a directory name under tests/corpus: %s" cat lane known
        1
    | LaneCategory (lane, cat) ->
        match lane with
        | "diff-oracle" ->
            // Single corpus category against the pinned oracle.
            let failed = (Blade.Tests.DiffOracle.runDiffOracleTests true [cat]).Failed
            if failed = 0 then 0 else 1
        | "opt-diff" | "optdiff" ->
            // One corpus category (the LITERAL tests/corpus/<dir> name).
            let failed =
                if cat = "multifile" then (Blade.Tests.OptDiff.runOptDiffTests [] true).Failed
                else (Blade.Tests.OptDiff.runOptDiffTests [ cat ] false).Failed
            if failed = 0 then 0 else 1
        | "opt-diff-licensed" ->
            let failed =
                if cat = "multifile" then (Blade.Tests.OptDiff.runOptDiffTestsWith true [] true).Failed
                else (Blade.Tests.OptDiff.runOptDiffTestsWith true [ cat ] false).Failed
            if failed = 0 then 0 else 1
        | "interp" ->
            // Single corpus category through the interpreter differential gate.
            let failed = (Blade.Tests.InterpDiff.runInterpDiffTests [cat]).Failed
            if failed = 0 then 0 else 1
        | _ ->
            // `llvm`: the same differential over ONE corpus directory. Like
            // `test interp <dir>`, this takes the LITERAL tests/corpus/<dir> name
            // (`blade test llvm index-types`), not a dispatch alias key.
            Blade.Tests.LlvmTests.runLlvmCategory cat
    | LlvmBackendCategory cat ->
        // The same back end over ONE category. This is the form you want while
        // growing the lane -- the whole suite is a long way to find out that a
        // single category still refuses everything -- and the form CI wants,
        // since a scoped lane fails fast and names what it covered.
        // Only corpus categories honour setCorpusBackend. Dispatching a test
        // block recursively here can run a C++-only block under an LLVM banner.
        match resolveCategoryKey cat with
        | None ->
            eprintfn "test --llvm-backend requires a single-file corpus category, got '%s'." cat
            1
        | Some (name, tests) ->
            match resolveClang () with
            | None ->
                eprintfn "test --llvm-backend: no clang found (put one on PATH, or set BLADE_LLVM_CLANG)."
                1
            | Some clang ->
                printfn "Corpus back end: LLVM (clang: %s), category: %s" clang cat
                printfn ""
                setCorpusBackend LlvmBackend
                try
                    let r = runTestCategoryFull name tests "./generated_cpp_tests"
                    if r.Failed = 0 then 0 else 1
                finally setCorpusBackend CppBackend
    | Category (name, tests) ->
        let r = runTestCategoryFull name tests "./generated_cpp_tests"
        if r.Failed = 0 then 0 else 1
    | UnknownCategory cat -> eprintfn "Unknown test category: %s" cat; 1
    | Unrecognized -> usageFailure ($"""unrecognized test invocation: test {(String.concat " " rest)}""")

// Top-level command dispatch.
