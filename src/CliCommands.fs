// The user-facing CLI commands: compile / run / check / emit, the REPL loop,
// and the shared failure-reporting helpers. Split out of Cli.fs, which keeps
// only dispatch; CliSelfTests.fs drives these commands under `blade test`.
module Blade.CliCommands

open System
open System.IO
open Blade.Build
open Blade.Lowering

let compilerVersion = Blade.RunRecord.bladeVersion

/// The test-block keys `blade test <key>` dispatches (CliSelfTests.dispatchTest),
/// and a sample of the corpus-category keys (one per tests/corpus/<dir>;
/// multiword ones also accept the unhyphenated spelling). Listed for `--help`.
let internal usageTestBlockKeys =
    [ "access"; "alloc"; "attrs"; "build-lines"; "cell-epilogue"; "cli"; "closure-capture"; "corpus-wiring"; "csv"; "cuda"; "diagnostics"; "display-frames"
      "docs"; "doctor"; "emitter-names"; "examples"
      "flat-rows"; "flatpath"; "gr-render"; "harness-integrity"; "hybrid"; "icechunk"; "ide-cells"; "ide-eval"; "ide-references"
      "ide-serve"; "instance-guards"; "knobs"; "lapack"; "lietables"; "linalg"; "linalg-empty"; "llvm"; "llvm-bench"; "module-resolve"; "mpi"
      "multifile"; "netcdf"; "normalize"; "omp-coverage"; "omp-pragma"; "omp-reduce"; "optimize"; "orbit-scatter"; "owned-move"; "pch"; "print-form"
      "oracles"; "orbrank"; "orbwreath"; "permoracle"; "permspec"; "pgoracle"; "pgspec"; "polyoracle"; "proof-bridge"; "proof-links"; "rec-step"
      "provider-desugar"; "python"; "rand-mirror"; "rep-check"; "rep-differential"; "rep-reject"; "row-tile"; "run-record"
      "setup"; "shape"; "shapespec"; "small-storage"; "smoke"; "spans"; "strict-pins"; "structidx"; "structidxoracle"; "subst"; "syrk-tile"; "fold-lanes"; "vector-math"
      "surface"; "surfacing"; "sympower"; "timing"; "treerank"; "type-structure"; "unify"
      "validate-arrow"; "validation-codes"; "zarr" ]

let internal usageCorpusKeys =
    [ "basic"; "intrinsics"; "casts"; "ad"; "ad-jvp"; "loops"; "symmetry"; "reynolds"; "arity"
      "functions"; "structs"; "sum-types"; "interfaces"; "modules"; "guards"; "tuples"; "index-types"
      "static"; "units"; "mutability"; "func-arrays"; "ppl"; "math"; "rand"; "display"; "spectra"
      "sgs"; "ml-ops"; "ml-e2e"; "ml-equiv"; "sql"; "trees"; "recursive-arrays"; "segments"; "..." ]

let printUsage () =
    let wrap (indent: string) (width: int) (words: string list) =
        let lines = ResizeArray<string>()
        let cur = System.Text.StringBuilder(indent)
        for w in words do
            if cur.Length > indent.Length && cur.Length + w.Length + 1 > width then
                lines.Add(cur.ToString())
                cur.Clear().Append(indent) |> ignore
            if cur.Length > indent.Length then cur.Append(' ') |> ignore
            cur.Append(w) |> ignore
        if cur.Length > indent.Length then lines.Add(cur.ToString())
        for l in lines do printfn "%s" l
    printfn "Blade Compiler v%s" compilerVersion
    printfn ""
    printfn "Usage: blade <command> [options]"
    printfn ""
    printfn "Commands (flags may appear in any order around the file):"
    printfn "  run <file.blade>                  Compile and run a Blade program. The build happens in a"
    printfn "                                    private scratch directory; the program runs with the"
    printfn "                                    source file's directory as its working directory"
    printfn "      --verbose                     ... keep the build directory and report its path"
    printfn "      --mpi <N>                     ... with `where mpi` kernels decomposed across"
    printfn "                                    N ranks (run under mpiexec)"
    printfn "      --memcheck                    ... as a Debug+AddressSanitizer build that prints"
    printfn "                                    a BLADE-MEMCHECK allocator-stats line on stderr"
    printfn "                                    at exit (Windows: needs MSYS2 clang64 or vcvars64;"
    printfn "                                    equivalently set BLADE_MEMCHECK=1). C++ only."
    printfn "      --cuda                        ... emitting `where cuda` kernels as device code"
    printfn "      --run-record <out.json>       ... writing the JSON run record (input manifest,"
    printfn "                                    observed identities, toolchain, status) at exit. C++ only."
    printfn "  compile <file.blade> [-o <exe>]   Compile to an executable (default: beside the source,"
    printfn "                                    named after it); prints its path. Also --verbose,"
    printfn "                                    --memcheck, --cuda"
    printfn "  build-lib <file.blade> [-o <lib>] Compile to a shared library other programs call (default:"
    printfn "                                    beside the source); prints its path"
    printfn "      --manifest <out.json>         ... writing the exported functions' types as JSON"
    printfn "      --export <a,b>                ... exporting these functions (default: every one with"
    printfn "                                    concrete parameter types)"
    printfn "      --append <more.blade>         ... compiling this text as if it ended the file"
    printfn "      --no-compile                  ... stopping at the manifest (no C++ compile)"
    printfn "  emit <file.blade> [-o <out.cpp>]  Emit C++ source without compiling (stdout without -o;"
    printfn "                                    with -o the runtime headers are deployed beside it)"
    printfn "      --cuda                        Split kernels require -o and go to <stem>_kernels.cu"
    printfn "  check <file.blade>                Type-check and lower (no code generation)"
    printfn "  plan <file.blade> [--json]        Type-check, lower and generate (no C++ compile), then"
    printfn "                                    list every optimization decision taken (rule, subject,"
    printfn "                                    applied/declined with reason, evidence) and the"
    printfn "                                    program's input manifest"
    printfn "      --verify-transposes           Require an eligible transpose rewrite"
    printfn "  doctor [--json]                   Report native-toolchain health: g++/OpenMP core"
    printfn "                                    (real compile+run), BLAS/LAPACK tier, NetCDF, MPI,"
    printfn "                                    CUDA, setup tools; exit 0 iff the g++ core works"
    printfn "  setup [--blas=MODE]               Bootstrap the environment: verify a BLAS config"
    printfn "                                    with the doctor probes, persist it to"
    printfn "                                    blade.toolchain.json; --blas=source builds OpenBLAS"
    printfn "                                    from the deps.json pin ('blade setup --help')"
    printfn "  ide check [--json] <file.blade>   Type-check and emit JSON diagnostics + binding types"
    printfn "                                    (machine-readable, for editor tooling)"
    printfn "  ide serve                         Persistent editor daemon: NDJSON check requests on"
    printfn "                                    stdin, one JSON response line each on stdout"
    printfn "                                    (tier fast = typecheck; full = + monomorphization)"
    printfn "  ide surface                       Dump the language surface -- keywords, operators,"
    printfn "                                    intrinsics, builtins, scalar types, builtin calls,"
    printfn "                                    BLxxxx registry -- as one JSON line (the generator"
    printfn "                                    for protocol/surface.json)"
    printfn "  repl                              Interactive session: each input recompiles and"
    printfn "                                    re-runs the accumulated program, printing new values"
    printfn "                                    with types; bare expressions evaluate and echo"
    printfn ""
    printfn "Testing (from the repository root; the scratch dir ./generated_cpp_tests is relative"
    printfn "to the working directory, so never run two suites from one directory):"
    printfn "  test                              Run the default full suite. Missing toolchain pieces"
    printfn "                                    SKIP rather than fail: read the ', N skipped' total"
    printfn "  test integration                  The routine check: the default suite without its slow"
    printfn "                                    blocks, plus a corpus sample of interp / opt-diff / llvm;"
    printfn "                                    ends with the blocks your change still calls for"
    printfn "  test affected [<ref>]             Print those blocks for the change since <ref> (master)"
    printfn "  test --omp --cuda --mpi --timing --interp --diff-oracle --examples"
    printfn "                                    ... opting the named blocks into the full suite (any"
    printfn "                                    combination)"
    printfn "  test --ir-only                    IR-only tests (fast, no C++ compilation)"
    printfn "  test <key>                        One test block or corpus category, standalone"
    printfn "  test interp [<dir>]               Diff the tree-walking interpreter against the compiled"
    printfn "                                    binary (<dir> = a literal tests/corpus/<dir> name)"
    printfn "  test diff-oracle [<dir>]          Diff printed values against the pinned ./oracle build"
    printfn "  test opt-diff [<dir>]             Diff every program with all optimizer gates OFF vs ON"
    printfn "  test opt-diff-licensed [<dir>]    ... the same under the default (licensed) FP policy, 1e-9 token rule"
    printfn "  test llvm [<dir>|all]             The BLADE_LLVM lane vs the C++ lane (standalone only)"
    printfn "  test borrow-oracle [<dir>...] [--strict] [--census <path>]"
    printfn "                                    Interpreter readings A (at the binding) vs B (at each use)"
    printfn "  test borrow-gen [--seed N] [--count K] [--out <dir>] [--interp-only] [--strict]"
    printfn "                                    Seeded borrow-class programs: readings A vs B, C++ vs interp"
    printfn "  test program-gen [<class>...] [--seed N] [--count K] [--only P] [--lanes interp,cpp,llvm,repro,nogates]"
    printfn "                                    [--out <dir>] [--emit] [--refusals]"
    printfn "                                    Seeded programs with known values on every lane; the classes:"
    printfn "                                    guards choices structs functions everyday"
    printfn "  test docs [<page>]                Check every ```blade block in CLAUDE.md and docs/"
    printfn "                                    (run it when it pins values; <page> filters by path)"
    printfn "  test smoke                        A fixed sample of the corpus (every directory's first file"
    printfn "                                    and every number divisible by 15; the CI push lane)"
    printfn "  test --llvm-backend [<category>]  The suite or one single-file corpus category with"
    printfn "                                    LLVM for the corpus back end"
    printfn "  Test-block keys:"
    wrap "    " 96 usageTestBlockKeys
    printfn "  Corpus-category keys (tests/corpus/<dir>):"
    wrap "    " 96 usageCorpusKeys
    printfn ""
    printfn "Options:"
    printfn "  --print <a,b>  Print only the named top-level bindings (every one by default; a name"
    printfn "                 that is not a binding is refused). Unavailable on `blade test`. The compiled"
    printfn "                 program and interpreter both honour it (equivalently BLADE_PRINT)."
    printfn "  --print-form test|display"
    printfn "                 Which spelling the program's prints use. run / compile / emit / plan default"
    printfn "                 to DISPLAY (shortest round-trip floats, units, bare expressions unlabelled,"
    printfn "                 sum types); TEST is the spelling // EXPECT: pins are written in (equivalently"
    printfn "                 BLADE_PRINT_FORM; blade test always uses the test form)."
    printfn "  --omp-min-length <n>"
    printfn "                 The shortest loop a `where omp` licence opens a thread team for, in cells"
    printfn "                 of simple arithmetic (default %d; a division counts as 1 cell more, an exp" Blade.Knobs.ompMinLengthDefault
    printfn "                 or sin as 32 more). 0 threads every licensed loop (BLADE_OMP_MIN_LENGTH)."
    printfn "  --blas-prefer auto|native|library"
    printfn "                 Who computes gram(A, A) and `comm` row products when a BLAS library is on:"
    printfn "                 Blade's own tile (native, and auto unless the library is MKL) or the library."
    printfn "                 Results agree to rounding, not to the bit (BLADE_BLAS_PREFER)."
    printfn "  --verify-lean | --no-verify-lean  Verify eligible IR and backend obligations"
    printfn "                                    (check, plan, emit, compile, run, default off)"
    printfn "  --verify-backend                  Require Lean validation of the emitted computation (emit, compile, run)"
    printfn "  --strict-pins  Fail the build on unpinned confirm-and-pin deductions"
    printfn "                 (BL4010, normally warnings). For CI: forces the pin"
    printfn "                 decision into source. check / compile / emit / run."
    printfn "  --no-cache     Always run g++, ignoring the content-addressed"
    printfn "                 executable cache (under %%LOCALAPPDATA%%\\Blade on Windows, ~/.cache/blade"
    printfn "                 elsewhere; BLADE_EXE_CACHE=0 / a path override it). compile / run / test."
    printfn "  --verbose      Show codegen warnings, keep build intermediates, and on an internal"
    printfn "                 error print the raw back-end log / .NET stack trace"
    printfn "  --help         Show this help"
    printfn ""
    printfn "Examples:"
    printfn "  blade run myprogram.blade"
    printfn "  blade run myprogram.blade --print total,mean"
    printfn "  blade emit myprogram.blade -o myprogram.cpp"
    printfn "  blade compile myprogram.blade -o myprogram.exe"
    printfn "  blade check myprogram.blade --strict-pins"
    printfn "  blade test"
    printfn "  blade test --interp"
    printfn "  blade test index-types"
    printfn "  blade test interp index-types"

/// Strict-pins mode. Confirm-and-pin SUGGESTIONS (BL4010) are warnings by
/// default: the deduction proposes, storage stays DENSE, nothing changes
/// until the user pins the annotation in source. `--strict-pins` promotes
/// every outstanding suggestion to a build ERROR, so a CI build fails on an
/// unpinned deduction that would change storage.
///
/// Reads the `PinSuggestions` side-channel `typeCheck` fills (structured
/// (message, kernel span) twin of the plain-string warnings) and renders each
/// through the ordinary diagnostic renderer, so a strict failure looks like
/// any other `error[BL4010]:`. None when strict mode is off or nothing outstanding.
let private strictPinFailure (strictPins: bool) (useColor: bool)
                             (sm: Blade.Diagnostics.SourceMap option) : string option =
    if not strictPins then None
    else
        match Blade.TypeCheckIde.PinSuggestions.get () |> List.distinct with
        | [] -> None
        | suggestions ->
            let ds =
                suggestions |> List.map (fun (msg, span) ->
                    Blade.Diagnostics.mkError "BL4010" Blade.Diagnostics.PhConstraints span msg
                    |> Blade.Diagnostics.withNote
                        "--strict-pins: an unpinned deduction that would change storage fails the build. Add the pin shown above, or drop --strict-pins for the default dense-until-pinned behavior.")
            Some (Blade.Diagnostics.Render.renderAll useColor sm ds)

/// EVERY non-zero exit must carry a diagnostic the user can act on: a compiler
/// that refuses a program and says nothing is indistinguishable from a crashed
/// one. The failure strings the compile driver hands back are
/// `Render.renderAll` output, and `renderAll` of the EMPTY list is the EMPTY
/// STRING -- a rendered diagnostic is never empty, since `render` always emits
/// a severity header, so the empty string can only mean the list was empty.
/// Printing that as-is exits 1 with a blank stderr and no .cpp, which is
/// exactly the mute failure this guard exists to prevent.
///
/// A non-empty message is printed byte for byte, as before; only the
/// nothing-to-say case changes, and it becomes a BL9001 internal error.
let internal reportFailure (message: string) : int =
    if String.IsNullOrWhiteSpace message then
        let useColor = not Console.IsErrorRedirected
        let d =
            Blade.Diagnostics.Codes.ice
                "the compilation failed but recorded no diagnostic, so there is nothing to \
                 report about your program. Re-run with --verbose and please report the input"
        eprintfn "%s" (Blade.Diagnostics.Render.render useColor None d)
    else
        eprintfn "%s" message
    1

/// Argument-shape failure: the usage text goes to stdout as before, but the
/// REASON goes to stderr, so a caller that only captures stderr (every sweep
/// script) sees why the invocation was rejected instead of an empty exit 1.
let internal usageFailure (reason: string) : int =
    eprintfn "error: %s" reason
    printUsage ()
    1

/// What a file verb's argument list parsed to.
type internal VerbArgs =
    { File: string option
      Output: string option
      Verbose: bool
      Json: bool
      VerifyTransposes: bool
      VerifyLean: bool option
      VerifyBackend: bool
      Mpi: int option
      Memcheck: bool
      Cuda: bool
      RunRecord: string option
      Manifest: string option
      Export: string list option
      Append: string option
      NoCompile: bool }

/// The flags each file verb accepts. `--strict-pins`, `--no-cache` and
/// `--print` are MODES stripped from argv before any verb sees it (see
/// dispatchInner), so they are not listed here.
let private verbFlags (verb: string) : string list =
    match verb with
    | "run" -> [ "--verbose"; "--mpi"; "--memcheck"; "--cuda"; "--run-record" ]
    | "compile" -> [ "-o"; "--verbose"; "--memcheck"; "--cuda" ]
    | "build-lib" -> [ "-o"; "--verbose"; "--manifest"; "--export"; "--append"; "--no-compile" ]
    | "emit" -> [ "-o"; "--verbose"; "--cuda" ]
    | "check" -> [ "--verbose" ]
    | "plan" -> [ "--json"; "--verbose"; "--verify-transposes" ]
    | "ide check" -> [ "--json" ]
    | _ -> []

let internal supportsLean = function
    | "check" | "plan" | "emit" | "compile" | "run" -> true
    | _ -> false

let internal isLeanFlag flag = flag = "--verify-lean" || flag = "--no-verify-lean" || flag = "--verify-backend"

/// ONE parser for every file verb: flags in any order around the single
/// source file, each verb accepting only the flags it has a meaning for.
/// Before this, only `run` parsed its flags; every other verb was an exact
/// argv shape, so `check f --verbose` or `emit f --verbose -o x` fell
/// through to "unrecognized command" -- an error that names nothing.
let internal parseVerbArgs (verb: string) (toks: string list) : Result<VerbArgs, string> =
    let allowed =
        if verb = "emit" || verb = "compile" || verb = "run" then
            "--verify-backend" :: "--verify-lean" :: "--no-verify-lean" :: verbFlags verb
        elif supportsLean verb then "--verify-lean" :: "--no-verify-lean" :: verbFlags verb
        else verbFlags verb
    let empty =
        { File = None; Output = None; Verbose = false; Json = false; VerifyTransposes = false; VerifyLean = None; VerifyBackend = false
          Mpi = None; Memcheck = false; Cuda = false; RunRecord = None
          Manifest = None; Export = None; Append = None; NoCompile = false }
    let accepted () =
        match allowed with
        | [] -> "it takes no options"
        | fs -> "it accepts: " + String.concat ", " fs
    let rec go (o: VerbArgs) toks =
        match toks with
        | [] -> Ok o
        | (f: string) :: _ when f.StartsWith "-" && not (List.contains f allowed) ->
            if f = "--strict-pins" && verb = "ide check" then
                Error "`ide check` does not take --strict-pins: its JSON payload reports every BL4010 pin suggestion as a warning for the client to promote (use `check --strict-pins` for a failing build)"
            else
                Error $"unknown option '{f}' for `{verb}` ({accepted ()})"
        | "--verbose" :: tl -> go { o with Verbose = true } tl
        | "--json" :: tl -> go { o with Json = true } tl
        | "--verify-backend" :: tl ->
            if o.VerifyLean = Some false then Error "--verify-backend conflicts with --no-verify-lean"
            elif o.VerifyBackend then Error "specify --verify-backend only once"
            else go { o with VerifyBackend = true } tl
        | "--no-verify-lean" :: _ when o.VerifyBackend -> Error "--verify-backend conflicts with --no-verify-lean"
        | flag :: tl when isLeanFlag flag ->
            let enabled = flag = "--verify-lean"
            if o.VerifyLean.IsSome then Error "specify --verify-lean or --no-verify-lean only once"
            elif not enabled && o.VerifyTransposes then Error "--verify-transposes conflicts with --no-verify-lean"
            else go { o with VerifyLean = Some enabled } tl
        | "--verify-transposes" :: _ when o.VerifyLean = Some false ->
            Error "--verify-transposes conflicts with --no-verify-lean"
        | "--verify-transposes" :: tl -> go { o with VerifyTransposes = true } tl
        | "--memcheck" :: tl -> go { o with Memcheck = true } tl
        | "--cuda" :: tl -> go { o with Cuda = true } tl
        | "-o" :: p :: tl when not (p.StartsWith "-") ->
            if o.Output.IsSome then Error $"`{verb}` takes at most one -o"
            else go { o with Output = Some p } tl
        | "-o" :: _ -> Error $"-o requires an output path (e.g. {verb} prog.blade -o out)"
        | "--mpi" :: n :: tl ->
            (match Int32.TryParse n with
             | true, v when v > 0 -> go { o with Mpi = Some v } tl
             | _ -> Error $"--mpi expects a positive rank count, got '{n}'")
        | [ "--mpi" ] -> Error "--mpi requires a rank count (e.g. run prog.blade --mpi 4)"
        | "--run-record" :: p :: tl when not (String.IsNullOrWhiteSpace p || p.StartsWith "--") ->
            if o.RunRecord.IsSome then Error "run takes at most one --run-record"
            else go { o with RunRecord = Some p } tl
        | "--manifest" :: p :: tl when not (p.StartsWith "--") -> go { o with Manifest = Some p } tl
        | "--manifest" :: _ -> Error "--manifest requires a destination path (e.g. build-lib prog.blade --manifest prog.json)"
        | "--append" :: p :: tl when not (p.StartsWith "--") -> go { o with Append = Some p } tl
        | "--append" :: _ -> Error "--append requires a file of Blade text"
        | "--export" :: names :: tl when not (names.StartsWith "--") ->
            go { o with Export = Some (names.Split(',', StringSplitOptions.RemoveEmptyEntries ||| StringSplitOptions.TrimEntries) |> Array.toList) } tl
        | "--export" :: _ -> Error "--export requires a comma-separated list of function names"
        | "--no-compile" :: tl -> go { o with NoCompile = true } tl
        | "--run-record" :: _ -> Error "--run-record requires a destination path (e.g. run prog.blade --run-record run.json)"
        | f :: tl when o.File.IsNone -> go { o with File = Some f } tl
        | f :: _ -> Error $"unexpected argument '{f}' for `{verb}` (it takes one source file)"
    go empty toks

/// The front half EVERY back end shares: parse, resolve file imports,
/// typecheck, lower, validate. Split out of `compileFile` so the C++ emitter
/// and the BLADE_LLVM lane consume ONE front-end pass -- a lane that refuses
/// and falls back must not make the program pay for two.
///
/// `mark` is the phase-timing sink; the caller owns the stopwatch so the marks
/// of both halves land on one timeline.
let rec private frontEndToIR (filePath: string) (strictPins: bool) (mark: string -> unit)
        : Result<Blade.IR.IRProgram * Blade.Diagnostics.SourceMap, Blade.Diagnostics.DriverFailure> =
    frontEndOfSource filePath (File.ReadAllText filePath) strictPins mark

/// `frontEndToIR` on a text that stands for `filePath` (its name in diagnostics, its directory for imports).
and private frontEndOfSource (filePath: string) (source: string) (strictPins: bool) (mark: string -> unit)
        : Result<Blade.IR.IRProgram * Blade.Diagnostics.SourceMap, Blade.Diagnostics.DriverFailure> =
    // Env-gated compiler perf counters (BLADE_PERF_COUNTERS=1); refreshed
    // here so the gate is live before the front end runs. See
    // docs/plan-compile-speed.md Stage 5.
    Blade.PerfCounters.refresh ()
    // Errors come back as coded, spanned Diagnostics, rendered rustc-style with source snippets.
    let useColor = not Console.IsErrorRedirected
    // `lowerFileDiag` resolves file-based imports (`import units.SI` ->
    // stdlib/units/SI.blade) first and lowers the whole set. With nothing
    // to resolve it IS `lowerDiag (Some filePath) source`.
    let lowered = lowerFileDiag filePath source
    mark "frontend-total(lowerFileDiag)"
    match lowered with
    | Error ds, sm ->
        // A file with a hard error has still EARNED every warning the checker produced before it failed.
        printTypeCheckWarnings useColor (Some sm) false
        Error (Blade.Diagnostics.DriverFailure.ofDiagnostics useColor (Some sm) ds)
    | Ok (ir, _), sm ->
        // Strict mode fails here, before codegen: the pin suggestions
        // REPLACE their warning twins (which are therefore not printed).
        match strictPinFailure strictPins useColor (Some sm) with
        | Some rendered -> Error (Blade.Diagnostics.DriverFailure.ofText rendered)
        | None ->
        printTypeCheckWarnings useColor (Some sm) false
        let validated = IRValidate.validateIR ir
        mark "validateIR"
        match validated with
        | Error errs ->
            let ds = errs |> List.map IRValidate.diagnosticOfValidationMessage
            Error (Blade.Diagnostics.DriverFailure.ofDiagnostics useColor (Some sm) ds)
        | Ok ir -> Ok (ir, sm)

/// Print (and drain) the coded warnings the lane that produced the artifact
/// raised while emitting it -- BL7005 today -- on stderr.
let private printEmitterWarnings (useColor: bool) (sm: Blade.Diagnostics.SourceMap) : unit =
    match Blade.Diagnostics.EmitterWarnings.drain () with
    | [] -> ()
    | ds -> eprintfn "%s" (Blade.Diagnostics.Render.renderAll useColor (Some sm) ds)

/// The C++ back half: IRProgram -> translation unit, plus the two
/// refusal channels codegen reports through.
let private cppBackendOfIR (options: Blade.CodeGenState.ProgramEmissionOptions)
                           (ir: Blade.IR.IRProgram) (testName: string) (sm: Blade.Diagnostics.SourceMap)
                           (verbose: bool) (timing: bool) (swAll: System.Diagnostics.Stopwatch)
                           (mark: string -> unit) : Result<string * string list, Blade.Diagnostics.DriverFailure> =
    let useColor = not Console.IsErrorRedirected
    // `options` carries the BLADE_PRIVATE_SPOOL grant ONLY from the verb
    // dispatch (Cli.fs: run / compile / emit / plan); the REPL, notebook, IDE
    // render lane and every test helper pass the default (no grant).
    let (cppCode, warnings) = CodeGen.genSelfContainedProgramFromIRWithOptions options ir testName
    mark "codegen"
    // A shape that reached codegen with no arm for it. Refuse HERE,
    // as a coded Blade diagnostic spanned at the declaration --
    // handing the emitted `BLADE_CODEGEN_ERROR_...` placeholder to
    // g++ instead reports a Blade back-end gap as an undeclared
    // C++ identifier. Deliberate codegen refusals are unaffected:
    // they keep their `#error` guard and their own wording.
    match CodeGen.takeUnhandledIRNodeDiagnostics () with
    | (_ :: _) as ds ->
        Error (Blade.Diagnostics.DriverFailure.ofDiagnostics useColor (Some sm) ds)
    | [] ->
    // DELIBERATE refusals (BL7004): the same messages the emitted
    // `#error` directives carry, reported as coded diagnostics
    // before g++ ever runs. Gated on the generated source actually
    // carrying a marker -- a rendered-then-discarded refusal
    // records a message but splices nothing, and must not fail a
    // program whose translation unit is clean.
    match CodeGen.takeCodegenRefusalDiagnostics cppCode with
    | (_ :: _) as ds ->
        Error (Blade.Diagnostics.DriverFailure.ofDiagnostics useColor (Some sm) ds)
    | [] ->
    mark "post-codegen-scans"
    if timing then
        eprintfn "[phase] compileFile total: %d ms (cpp %d chars)" swAll.ElapsedMilliseconds cppCode.Length
    if Blade.PerfCounters.enabled then
        // The IR walk is measurement-only, hence inside the gate.
        Blade.PerfCounters.noteIRNodes (IR.countProgramNodes ir)
        Blade.PerfCounters.report ()
    if verbose then
        for w in warnings do
            eprintfn "[Warning] %s" w
    else
        // A `where cuda` kernel that fell back to the host prints
        // WITHOUT --verbose: device emission is an explicit opt-in
        // (`--cuda` / the CUDA test phase), so "you asked and did not
        // get it" is the one codegen warning the user is entitled to
        // see unprompted. Every other warning keeps its --verbose gate,
        // and outside cuda emit mode this list is empty.
        for w in warnings do
            if w.StartsWith "[cuda] " then eprintfn "warning: %s" w
    // Coded emitter warnings (BL7005, G69's opt-in kept inline): unprompted,
    // on stderr, rendered like every diagnostic.
    printEmitterWarnings useColor sm
    Ok (cppCode, warnings)

/// Env-gated phase timing (BLADE_PHASE_TIMING=1); see docs/plan-compile-speed.md.
/// Returns the whole-run stopwatch, the per-phase `mark`, and the gate itself,
/// so front end and back half share ONE timeline however they are combined.
let private phaseTimers () =
    let timing = phaseTimingEnabled ()
    let swAll = System.Diagnostics.Stopwatch.StartNew()
    let sw = System.Diagnostics.Stopwatch.StartNew()
    let mark name =
        if timing then
            eprintfn "[phase] %s: %d ms" name sw.ElapsedMilliseconds
        sw.Restart()
    (timing, swAll, mark)

/// Compile a .blade file to C++ source. The C++ lane specifically: `blade
/// test` and every in-process harness reach the back end through here, and
/// they are not affected by BLADE_LLVM. The routing fork lives in
/// `compileArtifact` below.
let compileFile (filePath: string) (verbose: bool) (strictPins: bool) : Result<string * string list, string> =
    if not (File.Exists filePath) then
        Error $"File not found: {filePath}"
    else
        let testName = Blade.Nullness.fileStem filePath
        let (timing, swAll, mark) = phaseTimers ()
        match frontEndToIR filePath strictPins mark with
        | Error e -> Error e.Text
        | Ok (ir, sm) ->
            cppBackendOfIR Blade.CodeGenState.defaultProgramEmissionOptions ir testName sm verbose timing swAll mark
            |> Result.mapError _.Text

/// What a back end produced for one program: a C++ translation unit (with its
/// codegen warnings) or the LLVM lane's textual `.ll`.
type BackendArtifact =
    | CppArtifact of source: string * warnings: string list
    | LlvmArtifact of ll: string

/// Gate the validated IR before backend selection and executable cache lookup.
/// Keep reports on stderr so emit and run preserve their stdout contracts.
let private authorize mode =
    match mode with
    | ProofObligations.Off -> Ok ()
    | ProofObligations.On | ProofObligations.RequireBackend ->
        let report = LeanLayer.review mode
        match report.Outcome with
        | ProofObligations.Failed why -> Error (Blade.Diagnostics.DriverFailure.ofText $"Lean verification failed: {why}")
        | _ ->
            eprintfn "[Lean] %s" (LeanLayer.summary report)
            Ok ()

// Validate the artifact that will actually be returned, before writing a
// destination, staging a compile, consulting the cache or running a program.
let private verifyArtifact mode ir artifact =
    if mode = ProofObligations.Off then Ok artifact
    else
        let result =
            match artifact with
            | CppArtifact (text, _) -> BackendReplay.verify ir text
            | LlvmArtifact _ -> BackendReplay.Outside "LLVM emission"
        let refuse reason = Error (Blade.Diagnostics.DriverFailure.ofText $"Lean backend verification failed: {reason}")
        match result with
        | BackendReplay.Failed reason -> refuse reason
        | BackendReplay.Outside reason when mode = ProofObligations.RequireBackend ->
            refuse $"unsupported backend computation ({reason})"
        | BackendReplay.Outside reason ->
            eprintfn "[Lean] backend: unsupported (%s)" reason
            Ok artifact
        | BackendReplay.Verified (statements, cells, symbolic) ->
            let detail = if symbolic then " [symbolic kernels]" else ""
            eprintfn "[Lean] C++ computation: kernel-checked (%d statements, %d logical cells)%s" statements cells detail
            Ok artifact

/// Compile a .blade file through whichever back end the environment selects.
///
/// BLADE_LLVM UNSET IS TODAY'S BEHAVIOR, BYTE FOR BYTE: the fork below is not
/// even consulted. With the gate on, the LLVM lane gets first refusal on the
/// SAME IRProgram the C++ emitter would have consumed -- one front-end pass
/// either way -- and any refusal prints exactly one notice and hands the
/// program to the C++ lane unchanged. The lane can therefore only be
/// all-correct or absent, which is what lets it grow against a byte-pinned
/// corpus without ever half-compiling anything.
let private compileArtifactWithUnguarded mode (options: Blade.CodeGenState.ProgramEmissionOptions) (filePath: string) (verbose: bool) (strictPins: bool) : Result<BackendArtifact, Blade.Diagnostics.DriverFailure> =
    if not (File.Exists filePath) then
        Error (Blade.Diagnostics.DriverFailure.ofText $"File not found: {filePath}")
    else
        let testName = Blade.Nullness.fileStem filePath
        let (timing, swAll, mark) = phaseTimers ()
        let validated =
            frontEndToIR filePath strictPins mark
            |> Result.bind (fun result -> authorize mode |> Result.map (fun () -> result))
        match validated with
        | Error e -> Error e
        | Ok (ir, sm) ->
            let toCpp () =
                cppBackendOfIR options ir testName sm verbose timing swAll mark
                |> Result.map CppArtifact
                |> Result.bind (verifyArtifact mode ir)
            let fallback (reason: string) =
                eprintfn "[blade] llvm lane refused: %s; falling back to C++" reason
                toCpp ()
            if not (Build.llvmEnabled ()) then toCpp ()
            elif Blade.CodeGenState.cudaEmitModeEnabled () then fallback "--cuda requires C++ host code"
            else
                match Build.resolveClang () with
                | None -> fallback "no clang found (set BLADE_LLVM_CLANG)"
                | Some _ ->
                    match EmitLlvm.tryEmitProgramNamed testName ir with
                    | Error reason -> fallback reason
                    | Ok ll ->
                        mark "emit-llvm"
                        printEmitterWarnings (not Console.IsErrorRedirected) sm
                        // The omp census (G11): the lane has no thread runtime,
                        // so every `where omp` licence compiled serial. Printed
                        // unprompted, like the refusal notice above -- "you
                        // asked and did not get it" is never a --verbose detail.
                        match EmitLlvm.ompRequestedKernels ir with
                        | [] -> ()
                        | ks ->
                            eprintfn "[blade] llvm lane: %s (%s)" (EmitLlvm.ompCensusPhrase ()) (String.concat ", " ks)
                        verifyArtifact mode ir (LlvmArtifact ll)

/// The text of a file for the snippet of a diagnostic raised outside the front end (a
/// compile unit's BL7006, an exception a code generator raised): None when it cannot be read.
let internal sourceMapOfFile (filePath: string) : Blade.Diagnostics.SourceMap option =
    try Some (Blade.Diagnostics.SourceMap.ofSources [ (filePath, File.ReadAllText filePath) ])
    with ex when not (Blade.Failure.mustSurface ex) -> None

/// The artifact verbs' pipeline (emit, compile, run) as ONE COMPILE UNIT (TAILCALLS-OFF, StackGuard.compileUnit):
/// a BL7006 raised out of it, or swallowed by a catch-all inside it (front end, validation, either back end), is
/// the verb's coded failure instead of an artifact.
let compileArtifactWith mode (options: Blade.CodeGenState.ProgramEmissionOptions) (filePath: string) (verbose: bool) (strictPins: bool) : Result<BackendArtifact, Blade.Diagnostics.DriverFailure> =
    Blade.StackGuard.compileUnit (fun () -> compileArtifactWithUnguarded mode options filePath verbose strictPins) (fun d ->
        Error (Blade.Diagnostics.DriverFailure.ofDiagnostics (not Console.IsErrorRedirected) (sourceMapOfFile filePath) [ d ]))

/// The default-options spelling: no private-spool grant.
let compileArtifact (filePath: string) (verbose: bool) (strictPins: bool) : Result<BackendArtifact, Blade.Diagnostics.DriverFailure> =
    compileArtifactWith ProofObligations.Off Blade.CodeGenState.defaultProgramEmissionOptions filePath verbose strictPins

// ---------------------------------------------------------------------------
// Where a compile happens.
//
// `blade run` / `blade compile` used to write the .cpp, ~15 runtime headers
// and the executable BESIDE THE SOURCE, and to delete "the headers this
// compile created" afterwards. Two runs in one directory therefore raced: the
// second saw the first's headers, recorded them as not-its-own, and the first
// then deleted them out from under the second's g++; same-named programs
// overwrote each other's .cpp/.exe; and `blade run` left an executable behind
// every time (hundreds accumulated in tests/corpus). Every compile now builds
// in a PRIVATE scratch directory of its own and only ever deletes that
// directory. The executable cache keys on the translation unit's CONTENT with
// paths normalized out (Build.exeCacheKey), so a fresh directory per run costs
// no cache hits.
// ---------------------------------------------------------------------------

/// Root of the per-compile scratch directories.
let private buildRoot () = Path.Combine(Path.GetTempPath(), "blade-build")

/// Best-effort removal of scratch directories older than a day: a run that was
/// killed never reached its own cleanup. Never throws.
let private pruneStaleBuildDirs () =
    try
        let root = buildRoot ()
        if Directory.Exists root then
            let cutoff = DateTime.UtcNow.AddDays(-1.0)
            for d in Directory.GetDirectories root do
                try
                    if Directory.GetLastWriteTimeUtc d < cutoff then Directory.Delete(d, true)
                with _ -> ()
    with _ -> ()

/// A fresh, private build directory for one compile of `filePath`:
/// `<temp>/blade-build/<name>-<path hash>-<pid>-<nonce>`. The path hash keeps
/// two same-named sources apart in a listing; the pid + nonce make the
/// directory this compile's alone even when the same file is compiled
/// concurrently.
let private freshBuildDir (filePath: string) : string =
    pruneStaleBuildDirs ()
    let full = Path.GetFullPath filePath
    let tag =
        use sha = System.Security.Cryptography.SHA256.Create()
        sha.ComputeHash(Text.Encoding.UTF8.GetBytes(full.ToLowerInvariant()))
        |> Array.take 4 |> Array.map _.ToString("x2") |> String.concat ""
    let nonce = Guid.NewGuid().ToString("N").Substring(0, 8)
    let name = Build.sanitizeFileName (Blade.Nullness.fileStem full)
    let dir = Path.Combine(buildRoot (), $"{name}-{tag}-{Environment.ProcessId}-{nonce}")
    Directory.CreateDirectory dir |> ignore
    dir

let private removeBuildDir (dir: string) =
    try Directory.Delete(dir, true) with _ -> ()

/// P1-24's ICE half. A program that passed `check` and then failed to compile
/// as C++ is a BLADE bug: the checker accepted it, so the code the back end
/// generated for it should have compiled. That used to reach the user as a raw
/// g++ dump -- template noise about identifiers they never wrote, which reads
/// as a mistake in THEIR program. It is reported as BL9002 (internal codegen
/// invariant violated) instead, naming the first g++ error and where the
/// generated source and the full log were kept.
///
/// NOT every g++ failure qualifies, and the ones that do not keep their raw
/// text: a `#error` is a DELIBERATE refusal (the BL7004 channel reports the
/// ones codegen splices before g++ runs; a runtime header's own `#error` --
/// e.g. the BLAS shim without its define -- is an environment mismatch whose
/// text is the diagnosis), and a failure with no compiler error located in
/// the generated file (a linker error, a missing library, a timeout, no g++
/// at all) is about the toolchain, not about generated code. Only a CompileFailed (the tool ran and rejected its
/// input) can qualify, and its own OUTPUT is what is read (K17: no longer the printed sentence).
let internal backendRejection (failure: BuildFailure) (srcFile: string) : string option =
    match BuildFailure.compilerOutput failure with
    | None -> None
    | Some output when output.Contains "#error" -> None
    | Some output ->
        let fileName = Blade.Nullness.fileName srcFile
        output.Replace("\r\n", "\n").Split('\n')
        |> Array.tryFind (fun l ->
            l.Contains fileName && (l.Contains ": error:" || l.Contains ": error " || l.Contains ": fatal error:"))
        |> Option.map (fun l ->
            // Drop the `path:line:col: ` prefix: the path is named in a note.
            let i = l.IndexOf "error"
            if i > 0 then l.Substring(i).Trim() else l.Trim())

/// Render a back-end rejection (see backendRejection) as a BL9002 diagnostic,
/// keeping the raw log on disk (and on stderr under --verbose).
let internal reportBackendRejection (firstError: string) (rawLog: string) (srcFile: string) (buildDir: string) (verbose: bool) : Blade.Diagnostics.DriverFailure =
    let logPath = Path.Combine(buildDir, "backend-errors.log")
    (try File.WriteAllText(logPath, rawLog) with _ -> ())
    let d =
        Blade.Diagnostics.Codes.iceCodegen
            $"the C++ back end rejected the code Blade generated for this program, which passed type checking: {firstError}"
        |> Blade.Diagnostics.withNote $"generated source kept at {srcFile}; the full compiler log is {logPath} (--verbose prints it)"
    let useColor = not Console.IsErrorRedirected
    let failure = Blade.Diagnostics.DriverFailure.ofDiagnostics useColor None [ d ]
    if verbose then { failure with Text = failure.Text + "\n" + rawLog } else failure

/// Why `compileInto` failed, and whether it is a back-end rejection (BL9002, `reportBackendRejection`) whose build directory
/// must outlive the command because the diagnostic names files in it. A typed
/// flag (K17), where the text used to be searched for "BL9002".
type private CompileFailure = { Failure: Blade.Diagnostics.DriverFailure; KeepBuildDir: bool }

/// Split CUDA emission has two translation units even when the host has no
/// CUDA syntax. Name the companion after the actual host output.
let private writeCudaCompanion (hostPath: string) (cuda: string option) =
    cuda |> Option.map (fun source ->
        let dir = Path.GetFullPath hostPath |> Blade.Nullness.directoryOf |> Option.defaultValue "."
        let path = Path.Combine(dir, Blade.Nullness.fileStem hostPath + "_kernels.cu")
        File.WriteAllText(path, source)
        path)

/// Compile `filePath` inside `buildDir` (a private scratch directory): the
/// generated source, the runtime headers, and the executable all land there.
/// Returns the executable's path in `buildDir`, or the failure text (a
/// BL9002 diagnostic when the back end rejected generated code, see
/// backendRejection). Nothing outside `buildDir` is written or deleted.
let private compileInto mode (options: Blade.CodeGenState.ProgramEmissionOptions) (filePath: string) (buildDir: string) (verbose: bool) (strictPins: bool) : Result<string, CompileFailure> =
    // The generated source keeps the SOURCE's base name: it is spliced into
    // the emitted text (program name, timing lines), so a build directory
    // must not change what is emitted.
    let baseName = Blade.Nullness.fileStem filePath
    if Build.llvmEnabled () && CodeGen.memcheckEnabled () then
        Error { Failure = Blade.Diagnostics.DriverFailure.ofText "LLVM does not support --memcheck (Debug + AddressSanitizer). Disable BLADE_LLVM."; KeepBuildDir = false }
    else
    match compileArtifactWith mode options filePath verbose strictPins with
    | Error e -> Error { Failure = e; KeepBuildDir = false }
    | Ok (LlvmArtifact ll) ->
        // The LLVM lane's whole back half: write the .ll where the .cpp would
        // have gone, deploy the C shim beside it (the link input), and let
        // clang do IR -> executable in one step.
        let llFile = Path.Combine(buildDir, baseName + ".ll")
        File.WriteAllText(llFile, ll)
        EmitLlvm.deployShim buildDir
        if verbose then
            eprintfn "[Emit] %s" llFile
        match Build.compileLlvmProgram llFile buildDir with
        | Error e -> Error { Failure = Blade.Diagnostics.DriverFailure.ofText $"Compilation failed:\n{BuildFailure.text e}"; KeepBuildDir = false }
        | Ok exePath -> Ok exePath
    | Ok (CppArtifact (cppCode, _warnings)) ->
        // Infer backend from generated source: device kernels -> .cu + nvcc.
        let backendReq = inferBackendReq cppCode
        let ext = match backendReq with RequiresCuda -> ".cu" | RequiresMpi | CpuOnly -> ".cpp"
        let cppFile = Path.Combine(buildDir, baseName + ext)
        File.WriteAllText(cppFile, cppCode)
        // `blade run --cuda`: `where cuda` device kernels are collected
        // SEPARATELY from the host source (cudaKernelDefsCell), so
        // inferBackendReq -- which greps the host half -- cannot see them.
        // Write the .cu beside the host .cpp and split-compile (nvcc for the
        // .cu, host compiler for the .cpp, then link), exactly as the CUDA
        // test harness does. Without this, the host half's extern "C" launch
        // declarations dangle and the link fails.
        let cudaSplitFile = writeCudaCompanion cppFile (CodeGen.getCudaFileContent ())
        // Runtime headers are #include'd with plain quotes and no -I, so they
        // must sit next to the .cpp -- in THIS compile's own directory.
        CodeGen.deployRuntimeHeaders buildDir
        if verbose then
            eprintfn "[Emit] %s" cppFile
        match (match cudaSplitFile with
               | Some cuFile -> compileCudaSplit cuFile cppFile buildDir
               // cppCode is the exact text just written to cppFile; handing it
               // over spares the backend sniffs a read-back of what we wrote.
               | None -> compileForBackendSource (Some cppCode) capabilities.Value backendReq cppFile buildDir) with
        | Error e ->
            let rejectedIn =
                [ Some cppFile; cudaSplitFile ]
                |> List.choose id
                |> List.tryPick (fun f -> backendRejection e f |> Option.map (fun first -> (first, f)))
            match rejectedIn with
            | Some (first, f) -> Error { Failure = reportBackendRejection first (BuildFailure.text e) f buildDir verbose; KeepBuildDir = true }
            | None -> Error { Failure = Blade.Diagnostics.DriverFailure.ofText $"Compilation failed:\n{BuildFailure.text e}"; KeepBuildDir = false }
        | Ok exePath -> Ok exePath


/// Compile a .blade file to an executable. The build happens in a private
/// scratch directory (compileInto); the executable is then placed at
/// `outputPath`, or -- without one -- beside the source under the source's
/// name, which is where `blade compile` has always put it (the REPL's and the
/// notebook render lane's re-runnable binaries rely on that too). The scratch
/// directory is removed afterwards unless `verbose` (kept for inspection, and
/// named) or the back end rejected the generated code (BL9002 names files in
/// it).
let compileToExeWith mode (options: Blade.CodeGenState.ProgramEmissionOptions) (filePath: string) (outputPath: string option) (verbose: bool) (strictPins: bool) : Result<string, Blade.Diagnostics.DriverFailure> =
    if not (File.Exists filePath) then Error (Blade.Diagnostics.DriverFailure.ofText $"File not found: {filePath}")
    else
    let buildDir = freshBuildDir filePath
    let result =
        match compileInto mode options filePath buildDir verbose strictPins with
        | Error e -> Error e
        | Ok exePath ->
            let dest =
                match outputPath with
                | Some out -> Path.GetFullPath out
                | None ->
                    let srcDir = match Blade.Nullness.directoryOf (Path.GetFullPath filePath) with Some d -> d | None -> Blade.Failure.unreachable "cli" $"the source file {filePath} has no directory"
                    Path.Combine(srcDir, Blade.Nullness.fileName exePath)
            try
                let destDir = Blade.Nullness.directoryOf dest
                match destDir with Some d when d <> "" -> Directory.CreateDirectory d |> ignore | _ -> ()
                File.Copy(exePath, dest, true)
                // Runtime DLLs the build copied beside the executable (NetCDF,
                // OpenBLAS: Build.copyRuntimeDllBesideExe) travel with it.
                for dll in Directory.GetFiles(buildDir, "*.dll") do
                    let target = Path.Combine((match destDir with Some d -> d | None -> Blade.Failure.unreachable "cli compile" "the copied executable has no directory"), Blade.Nullness.fileName dll)
                    if not (File.Exists target) then
                        try File.Copy(dll, target) with _ -> ()
                if verbose then
                    eprintfn "[Compile] %s" dest
                Ok dest
            with ex -> Error { Failure = Blade.Diagnostics.DriverFailure.ofText $"Failed to place the executable at {dest}: {ex.Message}"; KeepBuildDir = false }
    match result with
    | Error f when f.KeepBuildDir -> ()
    | _ ->
        if verbose then eprintfn "[Build] kept %s" buildDir
        else removeBuildDir buildDir
    result |> Result.mapError _.Failure

/// The default-options spelling (no private-spool grant): the REPL, the
/// notebook / IDE render lanes and the test helpers come through here.
let compileToExe (filePath: string) (outputPath: string option) (verbose: bool) (strictPins: bool) : Result<string, string> =
    compileToExeWith ProofObligations.Off Blade.CodeGenState.defaultProgramEmissionOptions filePath outputPath verbose strictPins
    |> Result.mapError _.Text

/// `blade build-lib`: a shared library with one C entry point per exported function, and the manifest that
/// describes them (CodeGenLibrary.fs; docs/plans/plan-python-interop.md section 6). The manifest names every
/// source file the build read, with its hash, so a caller can tell when a library is out of date.
let buildLibrary (filePath: string) (outputPath: string option) (manifestPath: string option) (exports: string list option)
                 (append: string option) (compile: bool) (verbose: bool) : int =
    if not (File.Exists filePath) then reportFailure $"File not found: {filePath}"
    elif CodeGen.memcheckEnabled () then reportFailure "build-lib does not support BLADE_MEMCHECK: the instrumented runtime owns the allocator the library replaces"
    else
    let (timing, swAll, mark) = phaseTimers ()
    let source =
        let own = File.ReadAllText filePath
        match append with
        | Some extra -> own.TrimEnd() + "\n\n" + File.ReadAllText extra
        | None -> own
    let options = { Blade.CodeGenState.defaultProgramEmissionOptions with Library = Some { Exports = exports; AllowNone = not compile } }
    // (a library prints nothing, and an ambient print selection licenses nothing: what an exported function reads is kept)
    Blade.PrintSelection.forSession Set.empty (fun () ->
    match frontEndOfSource filePath source false mark with
    | Error e -> reportFailure e.Text
    | Ok (ir, sm) ->
    match cppBackendOfIR options ir (Blade.Nullness.fileStem filePath) sm verbose timing swAll mark with
    | Error e -> reportFailure e.Text
    | Ok (cpp, _) ->
    let json = Blade.Effects.Decisions.jsonString
    let sources =
        sm.Files |> Map.toList |> List.map fst |> List.filter File.Exists |> List.map (fun f ->
            use sha = System.Security.Cryptography.SHA256.Create()
            let digest = sha.ComputeHash(File.ReadAllBytes f) |> Array.map _.ToString("x2") |> String.concat ""
            $"    {{\"path\": {json (Path.GetFullPath f)}, \"sha256\": \"{digest}\"}}")
    let runtimeDirs = Build.runtimeLibraryDirs () |> List.map json |> String.concat ", "
    let sourceLines = String.concat ",\n" sources
    let manifest =
        (Blade.CodeGenState.libraryManifestCell ()).Value.TrimEnd().TrimEnd('}').TrimEnd()
        + $",\n  \"runtime_dirs\": [{runtimeDirs}],\n  \"sources\": [\n{sourceLines}]\n}}\n"
    let writeManifest () =
        match manifestPath with
        | Some p -> File.WriteAllText(p, manifest)
        | None -> ()
    if not compile then
        writeManifest ()
        (if manifestPath.IsNone then printf "%s" manifest)
        0
    else
    let buildDir = freshBuildDir filePath
    let cppFile = Path.Combine(buildDir, Blade.Nullness.fileStem filePath + ".cpp")
    File.WriteAllText(cppFile, cpp)
    CodeGen.deployRuntimeHeaders buildDir
    if verbose then eprintfn "[Emit] %s" cppFile
    match Build.compileForBackendSource (Some cpp) capabilities.Value CpuOnly cppFile buildDir with
    | Error e ->
        (match backendRejection e cppFile with
         | Some first -> reportFailure (reportBackendRejection first (BuildFailure.text e) cppFile buildDir verbose).Text
         | None ->
            (if not verbose then removeBuildDir buildDir)
            reportFailure $"Compilation failed:\n{BuildFailure.text e}")
    | Ok built ->
        let dest =
            match outputPath with
            | Some out -> Path.GetFullPath out
            | None -> Path.GetFullPath (Blade.Nullness.changeExtension filePath Platforms.sharedLibExtension)
        (match Blade.Nullness.directoryOf dest with Some d when d <> "" -> Directory.CreateDirectory d |> ignore | _ -> ())
        File.Copy(built, dest, true)
        writeManifest ()
        if verbose then eprintfn "[Build] kept %s" buildDir else removeBuildDir buildDir
        printfn "%s" dest
        0)

/// One stderr line naming an OS-level crash of the compiled program
/// (Build.describeCrashExit); the exit code itself is passed through unchanged.
let private reportCrash (filePath: string) (exitCode: int) (programOutput: string) : unit =
    // A compiled program that reported its own stack overflow (BL8017, blade_runtime.hpp's handler) names a
    // FUNCTION, which is all its shadow stack holds; the declaration's place is known here, where the program
    // was just lowered (IR.declSpanOf), so the report gets its `-->` line from this side.
    let overflowAt =
        if not (programOutput.Contains "error[BL8017]: ") then None
        else
            let m = System.Text.RegularExpressions.Regex.Match(programOutput, @"(?m)^  (?:in|under) `([^`\r\n]+)`")
            if not m.Success then None
            else
                let s = Blade.IR.declSpanOf m.Groups[1].Value
                if s.StartLine > 0 then
                    Some $"  --> {defaultArg s.File filePath}:{s.StartLine}:{max 1 s.StartCol} (the declaration of `{m.Groups[1].Value}`)"
                else None
    overflowAt |> Option.iter (eprintfn "%s")
    match describeCrashExitAfter exitCode programOutput with
    | Some line -> eprintfn "%s" line
    | None -> ()

/// Only publish a record from this build's private directory. An old record
/// in the destination can never substitute for a missing or truncated one.
let private publishRunRecord (staged: string) (destination: string) =
    try
        let data = File.ReadAllBytes staged
        use doc = System.Text.Json.JsonDocument.Parse(ReadOnlyMemory<byte>(data))
        let root = doc.RootElement
        if root.GetProperty("blade_run_record").GetInt32() <> 1 then
            Error "unknown run record version"
        else
            root.GetProperty("status").GetProperty("ok").GetBoolean() |> ignore
            // The build directory can be on another volume. Close a sibling
            // file successfully before replacing any prior record by rename.
            let dir = Blade.Nullness.directoryOf destination |> Option.defaultValue "."
            let temp = Path.Combine(dir, $".blade-record-{Guid.NewGuid():N}.tmp")
            // Never replace a device node such as /dev/full with a file.
            if Directory.Exists destination || (dir = "/dev" && File.Exists destination) then
                Error "expected a regular output file"
            else
                try
                    do
                        use stream = new FileStream(temp, FileMode.CreateNew, FileAccess.Write)
                        stream.Write(data, 0, data.Length)
                        stream.Flush(true)
                    File.Move(temp, destination, true)
                    Ok ()
                finally
                    if File.Exists temp then File.Delete temp
    with ex when not (Blade.Failure.mustSurface ex) -> Error ex.Message

/// Run a .blade file: compile and execute. `mpiRanks = Some n` switches on the
/// MPI emit gate (decomposed kernels + Init/Finalize + rank-0 printing),
/// links -lmsmpi, launches under `mpiexec -n n`. None = serial path.
///
/// The executable is built and run from a private scratch directory
/// (compileInto) and nothing is written beside the source; the program's
/// working directory is the SOURCE's directory, so relative data paths
/// resolve exactly as they did when the executable was written there.
let runFile mode (options: Blade.CodeGenState.ProgramEmissionOptions) (filePath: string) (verbose: bool) (mpiRanks: int option) (strictPins: bool) : int =
    if not (File.Exists filePath) then reportFailure $"File not found: {filePath}"
    else
    let srcDir = match Blade.Nullness.directoryOf (Path.GetFullPath filePath) with Some d -> d | None -> Blade.Failure.unreachable "cli" $"the source file {filePath} has no directory"
    let destination =
        match Blade.Knobs.raw Blade.Knobs.runRecord with
        | Blade.Nullness.NullOrEmpty -> None
        | Blade.Nullness.NonEmpty p -> Some (Path.GetFullPath(p, srcDir))
    if Build.llvmEnabled () && destination.IsSome then
        reportFailure "LLVM does not support --run-record (BLADE_RUN_RECORD). Disable BLADE_LLVM."
    else
    let buildDir = freshBuildDir filePath
    let staged = destination |> Option.map (fun _ -> Path.Combine(buildDir, "run-record.json"))
    let mutable keep = verbose
    try
        let runIt () =
            match compileInto mode options filePath buildDir verbose strictPins with
            | Error f ->
                if f.KeepBuildDir then keep <- true
                reportFailure f.Failure.Text
            | Ok exePath ->
                let ran =
                    match mpiRanks with
                    | None -> runExecutableInWithRecord staged srcDir exePath
                    | Some ranks -> runExecutableMpiInWithRecord staged srcDir ranks exePath
                match ran with
                | Error e ->
                    eprintfn "Runtime error: %s" (BuildFailure.text e)
                    1
                | Ok (exitCode, output) ->
                    printf "%s" output
                    reportCrash filePath exitCode output
                    match staged, destination with
                    | Some path, Some dest ->
                        match publishRunRecord path dest with
                        | Ok () -> exitCode
                        | Error why ->
                            eprintfn "Failed to write run record to %s: %s" dest why
                            if exitCode = 0 then 1 else exitCode
                    | _ -> exitCode
        match mpiRanks with
        | None -> runIt ()
        | Some _ ->
            CodeGen.setMpiEmitMode true
            try runIt () finally CodeGen.setMpiEmitMode false
    finally
        if keep then eprintfn "[Build] kept %s" buildDir
        else removeBuildDir buildDir

// Interactive REPL (`blade repl`): `blade run` semantics give REPL behavior
// for free, since every top-level binding prints its value. The REPL
// accumulates a session program in a temp file; each submitted snippet
// re-compiles and re-runs the WHOLE session, but echoes ONLY the value of the
// snippet's LAST top-level binding. Earlier bindings, and the synthetic
// `__`-internal bindings a `ppl.dist`/module call expands into, stay hidden.
// Rebinding a top-level name replaces the earlier definition in place
// (duplicate lets are a C++ redeclaration error) so downstream snippets still see it.
//
// A bare EXPRESSION snippet (`a`, `a + 1`) gets wrapped in a transient
// binding (`let it = <expr>`), run, echoed, and discarded, so the session
// stays untouched and repeating it echoes again -- unless it wrote to a session
// variable: then it is kept, as a reassignment is (formalism 10.2). A bare identifier naming a
// session FUNCTION echoes its signature from the typechecker alone.
//
// Output lines are type-annotated by an in-process parse+typecheck(+lower,
// for HM-monomorphized value types) of the same source -- see ReplTypes. The
// compiled session runs with the REPL process's own cwd, so relative data
// paths resolve where the user launched the REPL, not in the session temp dir.

/// Run a compiled session exe with an explicit working directory, capturing
/// stdout/stderr separately (runExecutable pins cwd to the exe's dir, which
/// would break relative data paths for REPL sessions).
let private runExeIn (cwd: string) (exeFile: string) : Result<int * string * string, string> =
    try
        let psi = System.Diagnostics.ProcessStartInfo(Path.GetFullPath exeFile)
        psi.RedirectStandardOutput <- true
        psi.RedirectStandardError <- true
        psi.UseShellExecute <- false
        psi.CreateNoWindow <- true
        psi.WorkingDirectory <- cwd
        use proc = Blade.Nullness.startProcess psi
        let stdoutTask = Blade.Runtime.readToEndOffPool proc.StandardOutput
        let stderrTask = Blade.Runtime.readToEndOffPool proc.StandardError
        if proc.WaitForExit(60000) then
            Ok (proc.ExitCode, stdoutTask.Result, stderrTask.Result)
        else
            (try proc.Kill true with _ -> ())
            Error "Execution timed out after 60s"
    with ex ->
        Error $"Execution exception: {ex.Message}"

/// The engine `blade repl` drives, shared with `ide serve`'s notebook lane:
/// the accumulating snippet list, rebind-in-place splicing, interp-first
/// evaluation and the ReplTypes annotation map all live in src/ReplSession.fs
/// (it has to compile before IdeServe.fs). What stays HERE is the interactive
/// front end -- prompts, classification branches, and every printed string.
module RS = Blade.ReplSession
module ReplTypes = Blade.ReplSession.ReplTypes

/// The g++ fallback lane, handed to the engine because `compileToExe` sits on
/// top of Build.fs and is unreachable from a file that compiles this early.
/// A refusal keeps its diagnostics (gap G994); the other failures are composed
/// exactly as the REPL has always printed them, so the caller only has to add
/// `[snippet not kept]`.
let private compileForSession (srcPath: string) : Result<string, Blade.Diagnostics.DriverFailure> =
    // A code generator's refusal may arrive as an exception, which the verbs
    // leave to `Cli.dispatch`. A session has no such boundary.
    try compileToExeWith ProofObligations.Off Blade.CodeGenState.defaultProgramEmissionOptions srcPath None false false
    with ex ->
        let d = Blade.Lowering.funnelDiagnosticIn "code generation" "BL2011" ex
        Error (Blade.Diagnostics.DriverFailure.ofDiagnostics false (sourceMapOfFile srcPath) [ d ])

/// The RENDER lane's two halves (IdeServe's `render` command): build a source
/// into an executable and hand back its PATH, and run an executable already
/// built. Split apart because the whole point of that lane is to do the second
/// WITHOUT the first -- a camera change re-runs a binary it compiled once.
let internal renderCompileLane (srcPath: string) : Result<string, string> =
    compileForSession srcPath |> Result.mapError _.Text

let internal renderRunLane (cwd: string) (exeFile: string) : Result<int * string * string, string> =
    runExeIn cwd exeFile

let internal compiledReplLane (srcPath: string) (cwd: string) : Result<int * string * string, Blade.Diagnostics.DriverFailure> =
    match compileForSession srcPath with
    | Error e -> Error e
    | Ok exePath ->
        match runExeIn cwd exePath with
        | Error e -> Error (Blade.Diagnostics.DriverFailure.ofText $"Runtime error: {e}")
        | Ok triple -> Ok triple

let replLoop () : int =
    printfn "Blade REPL (v%s) -- each submission echoes its last binding's (typed) value." compilerVersion
    printfn "A bare expression (e.g. `a`, `a + 1`) evaluates and echoes without joining the session,"
    printfn "unless it writes to a session variable: that write stays."
    printfn "Commands: :reset (clear session)  :show (print session)  :quit"
    printfn "Multi-line: unbalanced brackets continue on the next line, or use :paste ... :end"
    let engine = RS.ReplSession(Directory.GetCurrentDirectory())
    let session = engine.Snippets
    let mutable lastLines : string[] = [||]

    /// Evaluate `candidate` and echo ONLY `targetName`'s value line, type-
    /// annotated. Every earlier user binding, and every synthetic
    /// `__`-internal binding, stays hidden.
    ///
    /// The evaluation itself (one lowering, interpreter first, g++ only where
    /// the interpreter falls short) is the engine's; this is the PRINTING half
    /// of the old compileRunEcho, and every stream it writes to -- rendered
    /// diagnostics, the fallback notice, the annotated echo, `[snippet not
    /// kept]` -- is in the same order it always was. A clean run is committed
    /// here, as the engine says it leaves the session.
    ///
    /// `transient` is the synthetic name a bare expression was wrapped in
    /// (stripped in display), else None. Returns Some (lines, printedCount,
    /// info) on a clean exit, or None if the snippet must not be kept.
    let compileRunEcho (candidate: ResizeArray<string>) (current: RS.Placement) (targetName: string option) (transient: string option)
        : (string[] * int * Map<string, ReplTypes.Info>) option =
        let useColor = not Console.IsErrorRedirected
        engine.NextTransients <- (if transient.IsSome then Set.singleton current.Index else Set.empty)
        match engine.EvalCandidate(candidate, targetName, None, eprintfn "%s", [ current ]) with
        | RS.CandidateRejected (_, ds, sm) ->
            // The same diagnostics as compileToExe's Error arm.
            eprintfn "%s" (Blade.Diagnostics.Render.renderAll useColor (Some sm) ds)
            eprintfn "[snippet not kept]"
            None
        | RS.CandidateFailed msg ->
            eprintfn "%s" msg
            eprintfn "[snippet not kept]"
            None
        | RS.CandidateRan r ->
            // Interpreter lane: surface the same TypeCheck warnings the g++
            // path prints for itself, in the same place (before the echo).
            (match r.Warnings with
             | [] -> ()
             | ds -> eprintfn "%s" (Blade.Diagnostics.Render.renderAll useColor None ds))
            // Display frames (Blade-REPL/docs/display-frames.md section 4) go to
            // stdout, whole lines at column 0, BEFORE the echo and therefore
            // before the next prompt -- which is the frame terminator the
            // editor's REPL client scans for. This loop otherwise prints only
            // the echoed binding, so without this arm the pty channel would
            // carry no frames at all.
            //
            // Every accumulated snippet re-runs on every submission, so an
            // earlier submission's frames re-appear here. That is the spec's
            // section 10 replay contract: `meta.id`s are stable across re-runs,
            // so the panel merges them into the plots it already has. A human
            // reading a raw `blade repl` sees one long line per frame; the
            // editor strips them before the terminal ever shows them.
            for l in r.Lines do
                if l.StartsWith Blade.Display.Frame.Sentinel then printfn "%s" l
            let mutable printed = 0
            match r.Echo with
            | Some l -> printfn "%s" (ReplTypes.annotate r.Info transient l); printed <- 1
            | None -> ()
            if r.Stderr.Trim() <> "" then eprintfn "%s" (r.Stderr.Trim())
            if r.ExitCode = 0 then
                engine.Commit r.Committed
                Some (r.Lines, printed, r.Info)
            else
                eprintfn "[exit %d -- snippet not kept]" r.ExitCode
                None

    // A diagnostic about another submission names it an "input" (and quotes
    // its line: the prompt shows no numbers to name it by).
    engine.Noun <- "input"
    let evaluate (snippet: string) =
        let trimmed = snippet.Trim()
        if trimmed = "" then () else
        engine.BeginSubmission None
        let isDecl = RS.declRe.IsMatch (RS.classifyTarget trimmed)
        let assigned = if isDecl then None else RS.assignedRoot trimmed
        if isDecl then
            // Declaration: rebinding replaces the earlier definition IN PLACE
            // so later snippets referencing the name see the update.
            let (candidate, idx) = engine.DeclarationCandidate trimmed
            let current : RS.Placement = { Index = idx; Prefix = 0; PrefixRow = 0; SubLine = 1 }
            // The submission's "return value" is its LAST top-level binding
            // (a :paste block may declare several); echo only that one.
            let lastTarget =
                trimmed.Replace("\r\n", "\n").Split('\n')
                |> Array.choose RS.bindingName
                |> Array.tryLast
            match compileRunEcho candidate current lastTarget None with
            | None -> ()
            | Some (lines, printed, info) ->
                let mutable printed = printed
                // A final function/type binding produces no run output -- echo
                // its signature (abstract unless inference bound it concrete).
                match lastTarget with
                | Some name when printed = 0 ->
                    match Map.tryFind name info with
                    | Some (ReplTypes.RFunc s) ->
                        printfn "%s\n\t%s" name s
                        printed <- printed + 1
                    | _ -> ()
                | _ -> ()
                if printed = 0 then printfn "(ok)"   // defs print nothing new
                lastLines <- lines
        elif assigned.IsSome then
            // Reassignment (`b = b + 1`, `b += 1`, etc.): the engine wraps it
            // in a hidden binding whose value IS the ExprAssign, and KEEPS the
            // wrapper so the mutation persists.
            let (candidate, idx, hidden, row) = engine.AssignmentCandidate trimmed
            let current : RS.Placement = { Index = idx; Prefix = $"let {hidden} = ".Length; PrefixRow = row; SubLine = 1 }
            match compileRunEcho candidate current assigned None with
            | None -> ()                                    // static/unknown/etc -> not kept
            | Some (lines, printed, _) ->
                if printed = 0 then printfn "(ok)"          // e.g. array reassign isn't auto-printed
                lastLines <- lines
        else
            // Bare expression: `blade run` semantics only print top-level
            // BINDINGS, so wrap the expression in a transient one, run, and
            // echo its value. The engine keeps it only when it wrote to the
            // session.
            let curInfo = lazy (ReplTypes.sessionInfo (String.concat "\n\n" session + "\n"))
            let asFuncName =
                RS.bareIdentifier trimmed
                |> Option.bind (fun n ->
                    match Map.tryFind n curInfo.Value with
                    | Some (ReplTypes.RFunc s) -> Some (n, s)
                    | _ -> None)
            match asFuncName with
            | Some (n, s) ->
                // A function can't be let-bound just to echo it; print its
                // signature straight from the typechecker.
                printfn "%s\n\t%s" n s
            | None ->
                let (candidate, idx, transient, row) = engine.ExpressionCandidate trimmed
                let current : RS.Placement = { Index = idx; Prefix = $"let {transient} = ".Length; PrefixRow = row; SubLine = 1 }
                match compileRunEcho candidate current (Some transient) (Some transient) with
                | None -> ()
                | Some (_, printed, info) ->
                    if printed = 0 then
                        // Nothing printable (unit, deferred computation,
                        // function value): show the type alone if known.
                        match Map.tryFind transient info with
                        | Some (ReplTypes.RVal t) -> printfn "\t%s" (Blade.Ide.ppType t)
                        | _ -> printfn "(ok)"

    let bracketBalance (text: string) =
        let mutable d = 0
        for c in text do
            match c with
            | '(' | '[' | '{' -> d <- d + 1
            | ')' | ']' | '}' -> d <- d - 1
            | _ -> ()
        d

    let buffer = ResizeArray<string>()
    let mutable pasteMode = false
    let mutable finished = false
    while not finished do
        Console.Write(if pasteMode || buffer.Count > 0 then "  ... " else "blade> ")
        Console.Out.Flush()
        // Strip BOM/zero-width characters some clients prepend to piped input
        // (a U+FEFF-prefixed `let` otherwise defeats rebind detection).
        let readLine () =
            match Console.ReadLine() with
            | null -> null
            | l -> l.Replace("\uFEFF", "").Replace("\u200B", "")
        match readLine () with
        | null -> finished <- true
        | line when pasteMode ->
            if line.Trim() = ":end" then
                pasteMode <- false
                evaluate (String.concat "\n" buffer)
                buffer.Clear()
            else buffer.Add line
        | line when buffer.Count = 0 && line.Trim() = ":paste" -> pasteMode <- true
        | line when buffer.Count = 0 && (line.Trim() = ":quit" || line.Trim() = ":q") -> finished <- true
        | line when buffer.Count = 0 && line.Trim() = ":reset" ->
            engine.Reset()
            lastLines <- [||]
            printfn "(session cleared)"
        | line when buffer.Count = 0 && line.Trim() = ":show" ->
            // Hide the synthetic `let __assign... = <reassignment>` wrappers the assignment path appends.
            let visible =
                session
                |> Seq.filter (fun s -> RS.bindingName s |> Option.forall (fun n -> not (n.StartsWith "__assign")))
                |> List.ofSeq
            if List.isEmpty visible then printfn "(empty session)"
            else printfn "%s" (String.concat "\n\n" visible)
        | line ->
            buffer.Add line
            if bracketBalance (String.concat "\n" buffer) <= 0 then
                evaluate (String.concat "\n" buffer)
                buffer.Clear()
    engine.Cleanup()
    0

/// End-to-end CLI smoke test: compile and run a one-line .edgi from a FRESH
/// temp directory -- the only block exercising the user-facing path from a
/// bare directory (other runners pre-deploy runtime headers, masking a compileToExe that forgets to).

/// `blade plan <file>`: the optimization DECISION RECORD (plan-fortran-
/// killer-2.md section 3 step 5). Installs a Blade.Effects.Decisions
/// collector, runs the same parse -> typecheck -> lower -> generate pipeline
/// `emit` runs (the cost-only passes fire during lowering; storage,
/// iteration shape, OpenMP, BLAS routing, tile-cache and microkernel choices
/// during generation -- the C++ text is discarded), and prints one line
/// per decision: rule and version, subject, source position when the pass
/// had one, applied or declined with the first reason, and the evidence
/// the pass discharged. Diagnostic data only -- nothing here is a licence
/// to branch on an optimizer outcome from Blade source.
/// One emission decision, re-read for the LLVM lane (bench gap G23).
///
/// `blade plan` records its emission decisions by generating the C++ (the
/// only back end that records them). When BLADE_LLVM is on and the LLVM lane
/// takes the program, several of those are C++-ONLY routes the executable will
/// not contain -- the plan used to print `[blas-routing v1] applied` for a
/// program whose LLVM executable links no OpenBLAS. Each such record is
/// re-stated for the lane that will emit: declined with the lane's reason, the
/// C++ lane's own verdict kept as evidence. Decisions both lanes share (the
/// optimizer's, storage and iteration shape) pass through unchanged.
let internal llvmLaneDecision (d: Blade.Effects.Decision) : Blade.Effects.Decision =
    let cppVerdict =
        match d.Outcome with
        | Blade.Effects.Applied -> "C++ lane: applied"
        | Blade.Effects.Declined why -> $"C++ lane: declined -- {why}"
    let declined (why: string) (extra: string list) =
        { d with Outcome = Blade.Effects.Declined why; Evidence = extra @ (cppVerdict :: d.Evidence) }
    match d.Rule with
    | "blas-routing" ->
        declined "the LLVM lane has no BLAS/LAPACK route (its executable links no OpenBLAS or cuBLAS): Blade's own loops run" []
    | "omp" ->
        // The census phrase tag, as every C++ decline record carries it.
        declined (EmitLlvm.ompCensusReason ()) [ "[omp] requested but emitted serial" ]
    | "fold-form" ->
        // The C++ fold forms (simd reduction, K lanes, thread team, row jam,
        // BLAS dot) are that lane's. The LLVM lane folds with ONE accumulator
        // chain whose adds carry `reassoc nsz` when the fold is licensed
        // (`foldFmfLicensed`): exactly the folds the C++ lane did not leave
        // serial for want of a licence or under the repro build.
        let cppForm = d.Evidence |> List.tryHead |> Option.defaultValue ""
        // The orbit-class fold (Blade.OrbitFold) is BOTH lanes' form: the
        // LLVM lane runs the same recogniser and the same class nest, so the
        // record (taken or declined) holds for it as written -- except the
        // C++ lane's thread team (G32), which this lane has no runtime for:
        // its pass is the serial one.
        if cppForm.StartsWith "fold form: orbit-class fold" && cppForm.Contains Blade.OrbitFold.threadedSuffix then
            { d with Evidence = cppForm.Replace(Blade.OrbitFold.threadedSuffix, "; one serial pass (LLVM lane: no thread runtime)") :: List.tail d.Evidence }
        elif cppForm.StartsWith "fold form: orbit-class fold" then d
        // The ORDERED ORBIT SCATTER: the LLVM lane's version of every scatter
        // record is its EMITTER's own (EmitLlvm.tryOrbitScatter, merged in by
        // mergeLlvmScatterRecords before this function sees the rest); such a
        // record, and a shared-plan decline the merge passed through, holds
        // as written.
        elif d.Evidence |> List.contains Blade.OrbitFold.llvmScatterRecordTag then d
        elif (match d.Outcome with
              | Blade.Effects.Declined why -> why.Contains Blade.OrbitFold.scatterG35Precedence
              | _ -> false) then
            declined "the LLVM lane's emitter recorded no ordered-scatter decision for this walk (the C++ lane yielded it to its thread team)" []
        elif cppForm.StartsWith "fold form: ordered orbit scatter not taken" then d
        // The row-owned pull (round 3, D-P3) is the C++ lane's thread team
        // over the rank-3 scatter's leaf chains: this lane has none, so its
        // decline (and its reason) is the C++ lane's; the lane's own scatter
        // record for the walk says which form it runs.
        elif cppForm.StartsWith Blade.OrbitFold.pullDeclinedForm then
            declined "the LLVM lane has no thread runtime (no row-owned pull form); this lane's scatter record for the walk says which form it runs" []
        // A C++ orbit-action record (round 3, D-P2) the LLVM emitter recorded
        // nothing about: never claimed for this lane (its own record, when it
        // has one, was merged in above and carries the tag).
        elif Blade.OrbitFold.isActionRecord d then
            declined "the LLVM lane's emitter recorded no orbit-action decision for this site" []
        // A C++ scatter record the LLVM emitter recorded nothing about (it was
        // merged as unpartnered): never claimed for this lane.
        elif Blade.OrbitFold.isScatterRecord d then
            declined "the LLVM lane's emitter recorded no ordered-scatter decision for this walk" []
        // The C++ lane's threaded complete-row form (G35) is that lane's
        // thread team; this lane has no thread runtime and runs the same rows
        // serially, in the same association. When the strict scatter admitted
        // the walk in the C++ plan, whether this lane SCATTERS is its emitter's
        // own record (the scatter line for the same walk), not this marker.
        elif cppForm.StartsWith "fold form: threaded complete rows (repro)"
             && d.Evidence |> List.exists (fun e -> e.Contains Blade.OrbitFold.scatterServesSerialMarker) then
            declined "the LLVM lane has no thread runtime: it runs this walk serially in the same association -- the ordered orbit scatter where its own record for this walk says applied, else the serial walk" []
        elif cppForm.StartsWith "fold form: threaded complete rows (repro)" then
            declined "the LLVM lane has no thread runtime: it runs the serial walk (each row's fold, then the outer chain ascending from its seed -- the same association as the C++ lane's row slots)" []
        // A row-slot decline whose walk the C++ plan scatters -- declined by
        // its own admission, or admitted and yielded to the scatter (round 3).
        elif cppForm.StartsWith Blade.OrbitFold.rowSlotsScatterFormPrefix then
            declined "the LLVM lane has no thread runtime (no threaded complete-row form); this lane's scatter record for the walk says which form it runs" []
        elif cppForm.StartsWith "fold form: serial (no reorder licence"
           || cppForm.StartsWith "fold form: serial (repro" then
            declined "the fold keeps its serial association in the LLVM lane too" []
        // A7c (gap G69): the join's legs rode the producer's sweep -- in this
        // lane its one fused cell-epilogue loop, each leg with its OWN fold
        // flags (none when strict, `reassoc nsz` on its own licence).
        elif cppForm.StartsWith "fold form: producer-input legs" then
            { d with Evidence = "fold form: producer-input legs carried by the producer's one fused loop (LLVM lane: each leg its own chain and its own fold flags -- none when strict, `reassoc nsz` only on the leg's own licence)" :: d.Evidence }
        else
            { d with
                Outcome = Blade.Effects.Applied
                Evidence = [ "fold form: one accumulator chain with `reassoc nsz` (LLVM lane; the vectorizer picks the lanes)"
                             $"C++ lane {cppForm}" ] @ List.tail (if d.Evidence.IsEmpty then [ "" ] else d.Evidence) }
    | "microkernel" | "tile-cache" when d.Outcome = Blade.Effects.Applied ->
        declined $"C++-lane {d.Rule}: the LLVM lane emits its own loop nest" []
    // The short form replaces a call of the C++ lane's fold routine. This lane
    // has no such routine (EmitLlvm.emitProdSum, emitReduce).
    | "short-fold" ->
        declined "C++-lane short-fold: the LLVM lane calls no fold routine, every fold is a loop in place, with a constant trip count when the length is known" []
    | "flat-rows" ->
        declined "C++-lane flat-rows: this lane's dense arrays never have a table of row pointers" []
    | "row-dest" when d.Evidence |> List.exists (fun e -> e.Contains Blade.CodeGenSmallStorage.mapRowEvidence) ->
        declined "C++-lane row-dest: this lane copies the row a map's kernel returns" []
    | "vector-math" ->
        // The same functions in both lanes (blade_vecmath.h); this one finds them by the call's attribute.
        (match d.Outcome with
         | Blade.Effects.Applied when (match Build.resolveClang () with Some clang -> Build.clangVecmathLanes clang <> [] | None -> false) ->
            { d with Evidence = [ "a loop that clang vectorizes calls the four-cell or eight-cell form, with the scalar libm's bits (LLVM lane)" ] }
         | Blade.Effects.Applied -> declined "clang's target has no vector forms (they need x86-64 Linux with glibc, AVX2 and FMA)" []
         | Blade.Effects.Declined _ -> d)
    // The compound REPRESENTATION (rule `compound`, bench gap G9) holds for
    // both lanes as recorded: the LLVM lane emits exactly the compounds the
    // C++ lane compacts (a rank-1 mask over one dense axis, no trailing dims
    // -- the count, the kept-position fill and the gather by position in IR,
    // keyed reads by binary search) and refuses every other one, so a plan
    // this lane prints never carries a `compound` record it did not build.
    | "compound" -> d
    // A7c (gap G69): the planner's admission holds for both lanes; an
    // emitter record ("C++ lane: ...") is that lane's. The LLVM lane carries
    // the legs in its own fused cell-epilogue loop wherever that loop takes
    // the producer (EmitLlvm.tryBindFlatEpilogueProducer: a literal fold seed
    // and a builtin combine), and the C++ lane's lane-state / block forms are
    // not this lane's.
    | "epilogue-legs" when (d.Evidence |> List.exists (fun e -> e.StartsWith "C++ lane:"))
                           || (match d.Outcome with Blade.Effects.Declined why -> why.StartsWith "C++ lane:" | _ -> false) ->
        { d with Evidence = "LLVM lane: the legs ride this lane's one fused cell-epilogue loop wherever that loop takes the producer (a literal fold seed and a builtin combine); the forms below are the C++ lane's" :: d.Evidence }
    | _ -> d

/// The LLVM lane's ordered-scatter records are its EMITTER's own
/// (EmitLlvm.tryOrbitScatter, tagged OrbitFold.llvmScatterRecordTag): each C++
/// scatter record (taken, yielded to G35, or declined) is replaced by the
/// emitter's record for the same declaration span, in emission order (both
/// lanes walk the folds of a declaration in the same order), keeping the C++
/// verdict as trailing evidence and the C++ subject. A C++ record with no
/// partner stays (llvmLaneDecision re-states it: a shared-plan decline holds;
/// a taken / yielded scatter becomes "no LLVM decision recorded"); an emitter
/// record with no C++ partner is appended.
let internal mergeLlvmScatterRecords (ds: Blade.Effects.Decision list) (own: Blade.Effects.Decision list) : Blade.Effects.Decision list =
    let pending = System.Collections.Generic.List<Blade.Effects.Decision>(own)
    let merged =
        ds |> List.map (fun d ->
            if not (Blade.OrbitFold.isScatterRecord d || Blade.OrbitFold.isActionRecord d) then d
            else
                // an orbit-action record (round 3, D-P2) pairs only with the
                // emitter's own action record, a scatter record with a scatter's
                let kind (x: Blade.Effects.Decision) = Blade.OrbitFold.isActionRecord x
                match pending |> Seq.tryFindIndex (fun o -> o.Span = d.Span && kind o = kind d) with
                | Some ix ->
                    let o = pending[ix]
                    pending.RemoveAt ix
                    let cppVerdict =
                        match d.Outcome with
                        | Blade.Effects.Applied -> "C++ lane: applied"
                        | Blade.Effects.Declined why -> $"C++ lane: declined -- {why}"
                    { o with Subject = d.Subject; Evidence = o.Evidence @ [ cppVerdict ] }
                | None -> d)
    merged @ List.ofSeq pending

/// A record the LLVM emitter made ITSELF: the tile cores' (syrk M6, antisym
/// pair M7, rank-3 simplex M8), tagged `(shared C core)` in its evidence.
let internal isLlvmTileRecord (d: Blade.Effects.Decision) : bool =
    (d.Rule = "microkernel" || d.Rule = "fold-form")
    && d.Evidence |> List.exists (fun e -> e.Contains "(shared C core")

/// The tile a record is about, from its evidence: "syrk tile", "antisym
/// tile" or "simplex tile" (both lanes' records name it), else None.
let private tileKindOf (d: Blade.Effects.Decision) : string option =
    [ "syrk tile"; "antisym tile"; "simplex tile" ]
    |> List.tryFind (fun k -> d.Evidence |> List.exists (fun e -> e.Contains k))

/// The LLVM lane's plan: every C++ record `ds` re-stated by
/// `llvmLaneDecision`, EXCEPT that the lane's own tile-core records `own`
/// (M6 / M7 / M8) take the place of the C++ records for the SAME contraction
/// -- same rule, evidence naming the same tile, and the same declaration
/// span; failing a span match (a contraction inside a block, where the C++
/// lane names the block-local binding and this lane the enclosing
/// declaration), the next unclaimed record of that rule and tile in emission
/// order, which both lanes walk identically. The C++ verdict is kept as
/// trailing evidence and its subject (the C++ name the rest of the plan
/// uses) is adopted. A tile record with no C++ counterpart -- the C++ lane
/// routed the contraction to BLAS, which records no fold form -- is appended
/// under the BLAS record's subject.
let internal mergeLlvmTileRecords (ds: Blade.Effects.Decision list) (own: Blade.Effects.Decision list) : Blade.Effects.Decision list =
    let pending = System.Collections.Generic.List<Blade.Effects.Decision>(own)
    let claim (d: Blade.Effects.Decision) =
        match tileKindOf d with
        | None -> None
        | Some kind ->
            let sameTile (o: Blade.Effects.Decision) = o.Rule = d.Rule && tileKindOf o = Some kind
            match pending |> Seq.tryFindIndex (fun o -> sameTile o && o.Span = d.Span) with
            | Some ix -> Some ix
            | None ->
                // Only an own record no C++ record claims by span.
                let spanPartnered (o: Blade.Effects.Decision) =
                    ds |> List.exists (fun d2 -> d2.Rule = o.Rule && tileKindOf d2 = Some kind && d2.Span = o.Span)
                pending |> Seq.tryFindIndex (fun o -> sameTile o && not (spanPartnered o))
    let merged =
        ds |> List.map (fun d ->
            match claim d with
            | Some ix ->
                let o = pending[ix]
                pending.RemoveAt ix
                let cppVerdict =
                    match d.Outcome with
                    | Blade.Effects.Applied -> $"""C++ lane: applied ({(d.Evidence |> List.tryHead |> Option.defaultValue "")})"""
                    | Blade.Effects.Declined why -> $"C++ lane: declined -- {why}"
                { o with Subject = d.Subject; Evidence = o.Evidence @ [ cppVerdict ] }
            // Not this lane's tile, or a C++ syrk record for a contraction
            // this lane recorded nothing about: the ordinary re-statement.
            | None -> llvmLaneDecision d)
    // Unmatched (the C++ lane took the BLAS route): adopt the subject of that
    // route's record for the same declaration, so both lines name one value.
    let adopted =
        pending |> Seq.map (fun o ->
            match ds |> List.tryFind (fun d ->
                    d.Rule = "blas-routing" && d.Span = o.Span
                    && d.Evidence |> List.exists (fun e -> e.Contains "Syrk")) with
            | Some d -> { o with Subject = d.Subject }
            | None -> o)
        |> List.ofSeq
    merged @ adopted

/// A failed plan must never expose partial decisions as successful ones.
let private planFailure (filePath: string) json coverage (failure: Blade.Diagnostics.DriverFailure) =
    if json then
        let quote = Blade.Effects.Decisions.jsonString
        let diagnostics =
            failure.Diagnostics
            |> List.map (fun d -> $"{{\"code\":{quote d.Code},\"message\":{quote d.Message}}}")
            |> String.concat ","
        let extra =
            match coverage with
            | None -> ""
            | Some report -> ",\"proof_coverage\":" + LeanLayer.coverageJson report
        printfn """{"file":%s,"ok":false,"diagnostics":[%s],"error":%s%s}""" (quote filePath) diagnostics (quote failure.Text) extra
    reportFailure failure.Text

let planFile mode (options: Blade.CodeGenState.ProgramEmissionOptions) (filePath: string) (json: bool) (verifyTransposes: bool) : int =
    if not (File.Exists filePath) then
        planFailure filePath json None (Blade.Diagnostics.DriverFailure.ofText $"File not found: {filePath}")
    else
        Blade.Effects.Decisions.start ()
        // The same validation and refusal checks as emit. Capture folded
        // inputs before the C++ emitter consumes the compilation's fold log.
        let generate () =
            match frontEndToIR filePath false ignore with
            | Error failure -> Error (failure, None)
            | Ok (ir, sm) ->
                let report = LeanLayer.review mode
                match report.Outcome with
                | ProofObligations.Failed why ->
                    Error (Blade.Diagnostics.DriverFailure.ofText $"plan: Lean verification failed: {why}", Some report)
                | _ ->
                    let inputs = Blade.RunRecord.manifestOf ir.Modules (Blade.ProviderStatics.drainFoldLog ())
                    let timer = System.Diagnostics.Stopwatch.StartNew()
                    cppBackendOfIR options ir (Blade.Nullness.fileStem filePath) sm false false timer ignore
                    |> Result.map (fun _ -> ir, inputs, report)
                    |> Result.mapError (fun failure -> failure, None)
        let diagnostic d = Error (Blade.Diagnostics.DriverFailure.ofDiagnostics false (sourceMapOfFile filePath) [ d ], None)
        let generated =
            try Blade.StackGuard.compileUnit generate diagnostic
            with ex -> diagnostic (Blade.Lowering.funnelDiagnosticIn "code generation" "BL2011" ex)
        match generated with
        | Error (failure, coverage) ->
            Blade.Effects.Decisions.drain () |> ignore
            planFailure filePath json coverage failure
        | Ok (validated, inputs, report) ->
            let replays = report.Nodes
            // The symmetry-claim verdicts (TypeCheckIde.ClaimVerdicts) are not
            // optimization decisions: they print in their own section.
            let ds, claims =
                Blade.Effects.Decisions.drain ()
                |> List.partition (fun d -> d.Rule <> Blade.TypeCheckIde.ClaimVerdicts.rule)
            // LANE-CORRECT PLAN (bench gap G23). With BLADE_LLVM on, the plan
            // asks the same question `compileArtifact` asks -- does the LLVM
            // lane take this program? -- and, when it does, re-states the C++-
            // only routes for the lane that will actually emit. A refusal (or
            // no clang) means the C++ lane builds it, and the plan says so.
            // BLADE_LLVM unset: not consulted, the plan text is unchanged.
            let lane, ds =
                if not (Build.llvmEnabled ()) then None, ds
                else
                    let verdict =
                        match Build.resolveClang () with
                        | None -> Error "no clang found (set BLADE_LLVM_CLANG)"
                        | Some _ when Blade.CodeGenState.cudaEmitModeEnabled () -> Error "--cuda requires C++ host code"
                        | Some _ -> EmitLlvm.tryEmitProgramNamed (Blade.Nullness.fileStem filePath) validated
                    // The LLVM emitter's OWN records: only its tile-core
                    // decisions (M6) are plan material; anything a shared
                    // layer recorded while it ran is a duplicate of the C++
                    // pass above and is dropped.
                    let drained = Blade.Effects.Decisions.drain ()
                    let llvmOwn = drained |> List.filter isLlvmTileRecord
                    // ...and its own ordered-scatter decisions (taken or refused).
                    let llvmScatter = drained |> List.filter (fun d -> d.Evidence |> List.contains Blade.OrbitFold.llvmScatterRecordTag)
                    // ...and its loops that can stop the program (LlvmLoops.replayFaults).
                    let llvmFaults = drained |> List.filter (fun d -> d.Rule = "check-replay")
                    // One vector width for the program, where the C++ lane chooses per map.
                    let width : Blade.Effects.Decision =
                        let flag = match Build.resolveClang () with Some clang -> Build.clangWidthFlag clang | None -> ""
                        let setting = match Blade.Knobs.vectorWidthMode () with Blade.Knobs.Width256 -> "256" | Blade.Knobs.Width512 -> "512" | Blade.Knobs.WidthAuto -> "auto"
                        { Rule = "vector-width"; Version = 1; Span = Blade.Ast.noSpan; Subject = "program"
                          Outcome = (if flag <> "" then Blade.Effects.Applied else Blade.Effects.Declined $"BLADE_VECTOR_WIDTH={setting} on this target: the compiler's own preference")
                          Evidence = [ "512-bit vectors for every loop of the program (LLVM lane)" ] }
                    match verdict with
                    | Ok _ -> Some ("llvm", "LLVM (BLADE_LLVM=1): C++-only routes below are reported for this lane"), mergeLlvmTileRecords (mergeLlvmScatterRecords (ds |> List.filter (fun d -> d.Rule <> "vector-width" && d.Rule <> "check-replay")) llvmScatter) llvmOwn @ (width :: llvmFaults)
                    | Error reason -> Some ("cpp", $"C++ (BLADE_LLVM=1, but the LLVM lane refused: {reason})"), ds
            // The build line: the runtime allocator's pool-retention policy
            // (BLADE_POOL_RETAIN, round-3 A4 / gap G52) -- a runtime arm, not
            // an optimization decision, so it is not counted among them.
            let retention = Blade.Toolchain.poolRetention ()
            // The runtime that holds the pools is the lane that BUILDS it: the
            // LLVM shim (one process budget) only when that lane took the
            // program; C++ (per-thread) otherwise, a refusal / fallback included.
            let poolLane =
                match lane with
                | Some ("llvm", _) -> Blade.Toolchain.PoolLaneLlvm
                | _ -> Blade.Toolchain.PoolLaneCpp
            if json then
                let js = Blade.Effects.Decisions.renderJson filePath ds
                let laneJs =
                    match lane with
                    | Some (key, _) -> $",\"lane\":\"{key}\""
                    | None -> ""
                let buildJs =
                    let malformed =
                        match retention.Malformed with
                        | Some v -> Blade.Effects.Decisions.jsonString v
                        | None -> "null"
                    let smallJs = if retention.Small then $"\"small_block\":{Blade.Toolchain.poolSmallBlockBytes}," else ""
                    let poolRuntime =
                        match poolLane with
                        | Blade.Toolchain.PoolLaneLlvm -> "llvm-shim"
                        | Blade.Toolchain.PoolLaneCpp -> "cpp-blade_pool"
                    $",\"build\":{{\"pool_retain\":{{\"arm\":\"{retention.Arm}\",\"setting\":{Blade.Effects.Decisions.jsonString retention.Setting},\"source\":{Blade.Effects.Decisions.jsonString retention.Source},\"max_block\":{retention.MaxBlockBytes},\"budget\":{retention.BudgetBytes},\"budget_scope\":\"{Blade.Toolchain.poolBudgetScope poolLane}\",\"runtime\":\"{poolRuntime}\",{smallJs}\"malformed\":{malformed}}},\"print_form\":{Blade.Effects.Decisions.jsonString (Blade.PrintForm.describe ())}}}"
                // `{"file":..,"decisions":[..]}` -> add the manifest as a sibling.
                let claimsJs =
                    let cjs = Blade.Effects.Decisions.renderJson filePath claims
                    // `{"file":..,"decisions":[..]}` -> the array alone.
                    let i = cjs.IndexOf ",\"decisions\":"
                    cjs.Substring(i + ",\"decisions\":".Length, cjs.Length - i - ",\"decisions\":".Length - 1)
                let replayJs = if replays.IsEmpty then "" else ",\"transpose_replays\":" + LeanLayer.transposeJson report
                printfn "%s" (js.Substring(0, js.Length - 1) + laneJs + buildJs + replayJs + ",\"proof_coverage\":" + LeanLayer.coverageJson report + ",\"inputs\":" + Blade.RunRecord.renderJson inputs + ",\"claims\":" + claimsJs + "}")
            else
                printfn "plan: %s -- %d optimization decision(s)" filePath ds.Length
                if mode = ProofObligations.On then printfn "Lean %s" (LeanLayer.summary report)
                match lane with
                | Some (_, text) -> printfn "lane: %s" text
                | None -> ()
                printfn "build: %s" (Blade.Toolchain.describePoolRetention poolLane retention)
                printfn "build: %s" (Blade.Toolchain.describePoolPlacement (poolLane = Blade.Toolchain.PoolLaneLlvm) (Blade.Toolchain.poolPlacement ()))
                // The print form the program's prints use (P3-26, Blade.PrintForm),
                // with where it came from; a second `build:` line, after the pool's.
                printfn "build: print form: %s" (Blade.PrintForm.describe ())
                for d in ds do
                    printfn "  %s" (Blade.Effects.Decisions.render d)
                // One line per declared symmetry claim: its verdict and reason.
                if not claims.IsEmpty then
                    printfn "claims: %d declared symmetry claim(s) (PROVED / CONSISTENT / UNEVALUATED / LICENCE; a REFUTED claim is a BL4013 error)" claims.Length
                    for d in claims do
                        let field (p: string) = Blade.Effects.Decisions.evidenceField p d |> Option.defaultValue ""
                        let where = if d.Span.StartLine > 0 then $" @ {d.Span.StartLine}:{d.Span.StartCol}" else ""
                        printfn "  %s%s: %s -- %s" d.Subject where (field "verdict") (field "reason")
                printfn "inputs: %d (identity policy: `content` = folded at compile time, hashed; `version` = read at run time, size + mtime observed -- BLADE_RUN_RECORD=<path> writes the run record)" inputs.Length
                for e in inputs do
                    printfn "  %s" (Blade.RunRecord.renderEntry e)
            if verifyTransposes && (replays |> List.forall _.Site.IsNone) then
                reportFailure "plan: transpose verification failed: no eligible transpose rewrites to check"
            else 0

let checkFileWith mode (filePath: string) (strictPins: bool) : int =
    if not (File.Exists filePath) then
        reportFailure $"File not found: {filePath}"
    else
        let source = File.ReadAllText(filePath)
        let useColor = not Console.IsErrorRedirected
        // TAILCALLS-OFF: ONE COMPILE UNIT (StackGuard.compileUnit's rule, by hand because the verb prints as it
        // goes): a BL7006 raised out of a phase reaches Cli.dispatch; one swallowed inside by a catch-all is
        // answered below, before `OK`.
        let guardMark = Blade.StackGuard.mark ()
        // Same shape as compileFile's `lowerFileDiag`: parse the entry ONCE,
        // resolve file-based imports from that AST, then check the whole set as
        // ONE program. With nothing to resolve, the entry parse is the only
        // parse and `sources` is [(filePath, source)] -- byte for byte the
        // pre-module behavior, including the SourceMap key.
        match Blade.Parser.parseProgramWithFile (Some filePath) source with
        | Error e ->
            let sm = Blade.Diagnostics.SourceMap.ofSources [ (filePath, source) ]
            let d = Blade.Parser.diagnosticOfParseError (Some filePath) e
            reportFailure (Blade.Diagnostics.Render.render useColor (Some sm) d)
        | Ok entryProgram ->
        let resolution =
            match entryProgram.Modules with
            | [ m ] -> Blade.ModuleResolve.resolveParsedEntry filePath source m
            | _ -> Blade.ModuleResolve.resolveEntry filePath source
        let sources =
            match resolution.Errors, resolution.Files with
            | [], [ _single ] -> [ (filePath, source) ]
            | _, files -> Blade.ModuleResolve.sourcesOf files
        let sm = Blade.Diagnostics.SourceMap.ofSources sources
        if not (List.isEmpty resolution.Errors) then
            reportFailure (Blade.Diagnostics.Render.renderAll useColor (Some sm) resolution.Errors)
        else
        match (match resolution.Files with
               | [ _single ] -> Ok entryProgram
               | files -> Blade.ModuleResolve.parseResolvedFiles files) with
        | Error d ->
            reportFailure (Blade.Diagnostics.Render.render useColor (Some sm) d)
        | Ok program ->
            match Blade.TypeCheck.typeCheck program with
            | Error errors ->
                // S1: warnings earned before the error are printed, not dropped.
                printTypeCheckWarnings useColor (Some sm) false
                let ds = errors |> List.map Blade.TypeEnv.diagnosticOfCompileError
                reportFailure (Blade.Diagnostics.Render.renderAll useColor (Some sm) ds)
            | Ok (typed, builder, _) ->
                match strictPinFailure strictPins useColor (Some sm) with
                | Some rendered ->
                    // Strict mode: the pin suggestions ARE the failure. Their
                    // warning twins are dropped (same dedup rule as `blade ide
                    // check`) so each is reported exactly once, as an error;
                    // the twins are BL4010 by construction so filtering on the code is exact.
                    printTypeCheckWarnings useColor (Some sm) true
                    reportFailure rendered
                | None ->
                    // `check` LOWERS too (no C++): a construct that typechecks
                    // but sits where lowering has no rule for it -- `rand.<fam>`
                    // inside a function body -- is refused with
                    // its spanned BL6002 HERE, not only once `emit` runs. Same
                    // call and same exception mapping as the compile driver's
                    // lowerCheckedProgram.
                    let lowered =
                        try Ok (Blade.Lowering.lowerTypedProgram typed (Some program) builder)
                        with ex -> Error (Blade.Lowering.funnelDiagnostic "BL6001" ex)
                    printTypeCheckWarnings useColor (Some sm) false
                    match lowered with
                    | Error d -> reportFailure (Blade.Diagnostics.Render.render useColor (Some sm) d)
                    | Ok ir ->
                    // ...and VALIDATES what it lowered, as the compile driver
                    // does before code generation: an unresolved type variable
                    // left by monomorphization (BL6001) is a lowering failure,
                    // and `check` used to print OK for a program `run` then
                    // refused with it.
                    match Blade.IRValidate.validateIR ir with
                    | Error errs ->
                        let ds = errs |> List.map Blade.IRValidate.diagnosticOfValidationMessage
                        reportFailure (Blade.Diagnostics.Render.renderAll useColor (Some sm) ds)
                    | Ok _ ->
                    match Blade.StackGuard.swallowedSince guardMark with
                    | Some d -> reportFailure (Blade.Diagnostics.Render.render useColor (Some sm) d)
                    | None ->
                        match authorize mode with
                        | Error failure -> reportFailure failure.Text
                        | Ok () ->
                            printfn "OK"
                            0

let checkFile filePath strictPins = checkFileWith ProofObligations.Off filePath strictPins

/// Emit back-end source to file or stdout: C++ normally, textual LLVM IR when
/// the BLADE_LLVM lane took the program.
let emitFile mode (options: Blade.CodeGenState.ProgramEmissionOptions) (filePath: string) (outputPath: string option) (verbose: bool) (strictPins: bool) : int =
    match compileArtifactWith mode options filePath verbose strictPins with
    | Error e -> reportFailure e.Text
    | Ok artifact ->
        let text, cuda =
            match artifact with
            | CppArtifact (src, _) -> src, CodeGen.getCudaFileContent ()
            | LlvmArtifact ll -> ll, None
        match outputPath with
        | Some outPath ->
            // The write and the runtime deploy are the two ways an emit can
            // fail for a reason that is not about the program (read-only path,
            // full disk, a concurrent writer holding the destination). Name the
            // file rather than letting the top-level boundary report a bare
            // .NET message with no path in it.
            try
                File.WriteAllText(outPath, text)
                let companion = writeCudaCompanion outPath cuda
                let outDir = Path.GetDirectoryName(Path.GetFullPath(outPath))
                let outDir = match outDir with Blade.Nullness.NullOrEmpty -> "." | Blade.Nullness.NonEmpty d -> d
                // Ship the runtime next to the emitted source so the file
                // compiles as-is with no -I: the C++ headers for a .cpp,
                // the C shim for a .ll.
                (match artifact with
                 | CppArtifact _ -> CodeGen.deployRuntimeHeaders outDir
                 | LlvmArtifact _ -> EmitLlvm.deployShim outDir)
                if verbose then
                    eprintfn "[Emit] %s" outPath
                    companion |> Option.iter (eprintfn "[Emit] %s")
                0
            with ex when not (Blade.Failure.mustSurface ex) ->
                reportFailure $"Failed to write {outPath}: {ex.Message}"
        | None when cuda.IsSome ->
            reportFailure "Split CUDA emission requires -o <out.cpp> to write both the host and <out>_kernels.cu."
        | None ->
            printf "%s" text
            0

// `--strict-pins` regression block. A corpus entry can't express a FLAG's
// behavior, so this drives checkFile and compileFile (which compile/emit/run
// funnel through) against a temp file in-process. Uses corpus twins
// functions/026 (unpinned -> suggestion) / functions/029 (pin applied), inline so the test survives corpus renumbering.
