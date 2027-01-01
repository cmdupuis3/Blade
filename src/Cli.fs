// Command-line interface: argument parsing and command dispatch only.
// Main.fs is the entry point; the commands live in CliCommands.fs and the
// CLI self-test blocks in CliSelfTests.fs.
module Blade.Cli

open System
open System.IO
open Blade.Tests.RunAll
open Blade.CliCommands
open Blade.CliSelfTests

let private dispatchInner (args: string[]) : int =
    // Share the compiler version with the test-harness output helpers so every
    // block header reads "(vX.Y.Z)" consistently, including standalone runs.
    Blade.Tests.TestHarness.version <- compilerVersion
    // The REPL engine compiles long before the toolchain driver it needs for
    // its g++ fallback; hand it over once, here, so every front end that
    // reaches an unsupported node from this process gets the same lane.
    Blade.ReplSession.installCompiledLane compiledReplLane
    // ...and the RENDER FAST PATH its own, for the same reason and by the same
    // route: IdeServe.fs is compiled before Build.fs, so it cannot name
    // compileToExe. It needs the EXE PATH back, not just the run's output, so
    // that a camera change can re-run a binary it already built.
    Blade.IdeServe.installRenderLane renderCompileLane renderRunLane
    // Reset per-invocation provider state ahead of every verb: without it, the
    // icechunk axis mint table and the IDE stores side-channel carry over
    // whatever a previous compilation in this process minted, so a checkout's
    // axis could print `lat#2` for no reason in the source. Must land here,
    // not between typecheck and lowering, or it orphans identities typecheck
    // just minted. `test` and `repl` compile many programs per process, so
    // they re-arm this at their own boundaries (`Interp.Repl.lowerSessionDiag`,
    // and where the icechunk block regenerates a fixture in place).
    Blade.ProviderRegistry.IdeStores.reset ()
    Blade.IcechunkProvider.resetAxisMint ()
    // `--strict-pins` is a build MODE, not a positional argument, and only
    // means anything for the four verbs that own a typecheck. Strip it from
    // the argv the verb patterns match on so every arm shape accepts it in
    // any position; left in place for every other verb (unknown argument there).
    let strictPinVerb =
        args.Length >= 1 &&
        (match args[0] with
         | "check" | "compile" | "emit" | "run" -> true
         | _ -> false)
    let strictPins = strictPinVerb && Array.contains "--strict-pins" args
    let args = if strictPins then args |> Array.filter (fun a -> a <> "--strict-pins") else args
    // `--no-cache` is likewise a MODE, not a positional argument: it disables
    // the content-addressed executable cache for the verbs that own a g++
    // invocation. Like `--memcheck`, it travels as a process-level env pin
    // rather than a parameter, because the gate is read in Build.fs -- five
    // test blocks and the REPL reach that compile without passing through any
    // CLI-shaped option record. Stripped from argv so every verb pattern
    // accepts it in any position.
    let noCacheVerb =
        args.Length >= 1 &&
        (match args[0] with
         | "compile" | "build-lib" | "run" | "test" -> true
         | _ -> false)
    if noCacheVerb && Array.contains "--no-cache" args then
        System.Environment.SetEnvironmentVariable("BLADE_EXE_CACHE", "0")
    let args = if noCacheVerb then args |> Array.filter (fun a -> a <> "--no-cache") else args
    // `--print <names>` is a MODE like the two above: it selects WHICH
    // top-level bindings the compiled program prints (every one, by default).
    // The CLI has printed all of them since there was a CLI, which makes a
    // program's own output dominate its cost on a large array -- see
    // docs/plans/structural/04's scale run. It changes the EMISSION, so it
    // travels as a process-level env pin that codegen reads at its own site
    // (and the interpreter mirrors, so both lanes print one set); the
    // executable cache keys on the emitted text, so a selection can never
    // serve a binary that printed something else. Stripped as a PAIR from
    // argv so every verb pattern accepts it in any position.
    let printFlagErr =
        match args |> Array.tryFindIndex (fun a -> a = "--print") with
        | None -> None
        | Some i ->
            if i + 1 >= args.Length || args[i + 1].StartsWith "--" then
                Some "--print requires a comma-separated list of top-level binding names (e.g. run prog.blade --print total)"
            else
                System.Environment.SetEnvironmentVariable("BLADE_PRINT", args[i + 1])
                None
    let args =
        match args |> Array.tryFindIndex (fun a -> a = "--print") with
        | Some i when i + 1 < args.Length && not (args[i + 1].StartsWith "--") ->
            Array.append args[.. i - 1] args[i + 2 ..]
        | _ -> args
    // `--print-form test|display` (P3-26, Blade.PrintForm): WHICH spelling the
    // program's prints use. A MODE like `--print`: pinned as BLADE_PRINT_FORM
    // for the process (codegen, the LLVM lane and the interpreter read it at
    // their own sites) and stripped as a pair from argv. `blade test` refuses
    // it (dispatchTest): the suite pins the test form.
    let printFormFlagIdx = args |> Array.tryFindIndex (fun a -> a = "--print-form")
    let printFormFlagErr =
        match printFormFlagIdx with
        | None -> None
        | Some i ->
            if i + 1 >= args.Length || args[i + 1].StartsWith "--" then
                Some "--print-form requires test or display (e.g. run prog.blade --print-form test)"
            else
                match Blade.PrintForm.parse args[i + 1] with
                | Some form ->
                    System.Environment.SetEnvironmentVariable(Blade.PrintForm.envVar, Blade.PrintForm.name form)
                    None
                | None -> Some $"--print-form: '{args[i + 1]}' is not a print form (expected test or display)"
    let args =
        match printFormFlagIdx with
        | Some i when i + 1 < args.Length && not (args[i + 1].StartsWith "--") && args[0] <> "test" ->
            Array.append args[.. i - 1] args[i + 2 ..]
        | _ -> args
    // `--omp-min-length <n>` (G430): the shortest loop, in plain cells, that an
    // `omp` licence opens a thread team for. A MODE like `--print`: pinned as
    // BLADE_OMP_MIN_LENGTH for the process and stripped as a pair from argv.
    let ompMinFlagIdx = args |> Array.tryFindIndex (fun a -> a = "--omp-min-length")
    let ompMinFlagErr =
        match ompMinFlagIdx with
        | None -> None
        | Some i ->
            match (if i + 1 < args.Length then Blade.Knobs.Parse.int64OrMore 0L args[i + 1] else None) with
            | Some n ->
                System.Environment.SetEnvironmentVariable(Blade.Knobs.ompMinLength.Name, string n)
                None
            | None -> Some $"--omp-min-length requires a whole number of cells, 0 or more (default {Blade.Knobs.ompMinLengthDefault}; 0 threads every licensed loop)"
    let args =
        match ompMinFlagIdx with
        | Some i when ompMinFlagErr.IsNone && args[0] <> "test" -> Array.append args[.. i - 1] args[i + 2 ..]
        | _ -> args
    // `--blas-prefer auto|native|library`: who serves a contraction both a
    // native tile and the BLAS library can. A MODE like `--print`: pinned as
    // BLADE_BLAS_PREFER for the process (so it outranks blade.toolchain.json)
    // and stripped as a pair from argv. The variable reads a stray spelling as
    // `auto`; the flag refuses one. It chooses between the two and does not
    // turn the library on, so asking for a library that is off is said aloud.
    let blasPreferFlagIdx = args |> Array.tryFindIndex (fun a -> a = "--blas-prefer")
    let blasPreferFlagErr =
        match blasPreferFlagIdx with
        | None -> None
        | Some i ->
            match (if i + 1 < args.Length then args[i + 1].Trim().ToLowerInvariant() else "") with
            | "auto" | "native" | "library" as side ->
                System.Environment.SetEnvironmentVariable(Blade.Knobs.blasPrefer.Name, side)
                if side = "library" && not (Blade.LinAlgPatterns.blasAvailable ()) then
                    eprintfn "Warning: --blas-prefer library has no effect: no BLAS library is on (set OPENBLAS_DIR or BLADE_BLAS=1; see `blade doctor`)"
                None
            | _ -> Some "--blas-prefer requires auto, native or library (e.g. run prog.blade --blas-prefer library)"
    let args =
        match blasPreferFlagIdx with
        | Some i when blasPreferFlagErr.IsNone && args[0] <> "test" -> Array.append args[.. i - 1] args[i + 2 ..]
        | _ -> args
    match printFlagErr |> Option.orElse printFormFlagErr |> Option.orElse ompMinFlagErr |> Option.orElse blasPreferFlagErr with
    | Some msg -> eprintfn "Error: %s" msg; 1
    | None ->
    match args with
    // No command: the usage text. (This used to START THE FULL TEST SUITE in
    // the current directory -- a bare `blade` typed to see what the tool does
    // spent twenty minutes compiling the corpus into ./generated_cpp_tests.
    // The suite is `blade test`; `--full` keeps its old spelling.)
    | [||] -> printUsage (); 0
    | [| "--help" |] | [| "-h" |] | [| "help" |] -> printUsage (); 0
    | [| "--full" |] -> runFullSuite defaultFullSuiteOptions

    // The five file verbs share ONE flag parser (parseVerbArgs): flags in any
    // order around the file, each verb accepting exactly the flags it has a
    // meaning for, and an unknown flag named as such -- where it used to fall
    // through to "unrecognized command" for every verb but `run`.
    | _ when args.Length >= 1 && (args[0] = "run" || args[0] = "compile" || args[0] = "emit"
                                  || args[0] = "check" || args[0] = "plan") ->
        let verb = args[0]
        // The print form of the human-facing verbs: the flag or the
        // environment, else the toolchain file, else Blade.PrintForm.cliDefault
        // -- the one place the default lives. `check` prints nothing.
        let formErr =
            if verb = "check" then None
            else
                match Blade.PrintForm.applyCliDefault printFormFlagIdx.IsSome with
                | Ok _ -> None
                | Error why -> Some why
        match formErr with
        | Some why -> usageFailure why
        | None ->
        match parseVerbArgs verb (args[1..] |> Array.toList) with
        | Error msg -> usageFailure msg
        | Ok o ->
            // Build.fs's executable cache reports `[cache] hit/store <hash8>`
            // on stderr under this pin (it has no verbose parameter of its
            // own; see exeCacheVerbose).
            if o.Verbose && (verb = "run" || verb = "compile") then
                System.Environment.SetEnvironmentVariable("BLADE_EXE_CACHE_VERBOSE", "1")
            // Flip device-kernel emission for `where cuda` licences -- the
            // same gate the CUDA test harness sets (setCudaEmitMode).
            // Downstream is untouched: emitted __global__ kernels make the
            // backend inference pick .cu + the nvcc split-compile path. Off by
            // default so a licence alone never changes the compile toolchain
            // out from under a plain `blade run`.
            if o.Cuda then CodeGen.setCudaEmitMode true
            // A process-level pin rather than a parameter: CodeGen (the
            // blade_memcheck.hpp include), Build (the Debug+ASan compile
            // profile and the longer run timeout) all read BLADE_MEMCHECK at
            // their own sites, and exporting the variable directly is the
            // equivalent harness spelling.
            if o.Memcheck then System.Environment.SetEnvironmentVariable("BLADE_MEMCHECK", "1")
            // The executable writes its run record (input manifest + observed
            // identities + status) to this path at exit. A process-level pin,
            // as --memcheck is: the child inherits the environment. Made
            // absolute here because the program runs in the SOURCE file's
            // directory, not necessarily the caller's.
            o.RunRecord |> Option.iter (fun p ->
                System.Environment.SetEnvironmentVariable("BLADE_RUN_RECORD", System.IO.Path.GetFullPath p))
            // A relative provider store path resolves against the SOURCE
            // file's directory at compile time, as it does at run time (the
            // program runs there): see ProviderRegistry.SourceBase.
            let inSourceDir (f: string) (body: unit -> int) : int =
                let dir =
                    try Blade.Nullness.directoryOf (System.IO.Path.GetFullPath f)
                    with _ -> None
                // ...and these five whole-program verbs are the ones that share
                // one hidden raw read among a module's masked reads of one
                // variable (ProviderDesugar.withRawReadSharing; every other
                // entry point -- sessions, IDE, tests -- keeps one per binding).
                Blade.ProviderRegistry.SourceBase.within dir (fun () -> Blade.ProviderDesugar.withRawReadSharing body)
            // The private-spool GRANT (BLADE_PRIVATE_SPOOL, env-only, read
            // per call): parsed HERE, by the verbs that emit, and threaded as
            // explicit options -- no other caller of the C++ back end sees it.
            // A value that does not parse is a hard failure, never a silent
            // resident run. `check` emits nothing and ignores it.
            let withGrant (body: Blade.CodeGenState.ProgramEmissionOptions -> int) : int =
                match Blade.CodeGenPrivateSpool.knobPolicy () with
                | Error why -> reportFailure $"BLADE_PRIVATE_SPOOL: {why} (expected root=<absolute local-drive dir>,mem=<size>,disk=<size>[,resident=<size>]; unset or off = no grant)"
                | Ok policy -> body { Blade.CodeGenState.defaultProgramEmissionOptions with PrivateSpool = policy }
            let mode =
                if o.VerifyBackend then ProofObligations.RequireBackend
                elif o.VerifyLean = Some true || o.VerifyTransposes then ProofObligations.On
                else ProofObligations.Off
            match verb, o.File with
            | _, None -> usageFailure $"{verb} needs a source file (e.g. {verb} prog.blade)"
            | "run", Some f -> withGrant (fun opts -> inSourceDir f (fun () -> runFile mode opts f o.Verbose o.Mpi strictPins))
            | "compile", Some f ->
                withGrant (fun opts ->
                inSourceDir f (fun () ->
                    match compileToExeWith mode opts f o.Output o.Verbose strictPins with
                    | Ok path -> printfn "%s" path; 0
                    | Error e -> reportFailure e.Text))
            | "emit", Some f -> withGrant (fun opts -> inSourceDir f (fun () -> emitFile mode opts f o.Output o.Verbose strictPins))
            | "check", Some f -> inSourceDir f (fun () -> checkFileWith mode f strictPins)
            | _, Some f -> withGrant (fun opts -> inSourceDir f (fun () -> planFile mode opts f o.Json o.VerifyTransposes))

    | _ when args.Length >= 1 && args[0] = "build-lib" ->
        match parseVerbArgs "build-lib" (args[1..] |> Array.toList) with
        | Error msg -> usageFailure msg
        | Ok { File = None } -> usageFailure "build-lib needs a source file (e.g. build-lib prog.blade)"
        | Ok ({ File = Some f } as o) ->
            let dir = try Blade.Nullness.directoryOf (System.IO.Path.GetFullPath f) with _ -> None
            Blade.ProviderRegistry.SourceBase.within dir (fun () ->
                buildLibrary f o.Output o.Manifest o.Export o.Append (not o.NoCompile) o.Verbose)

    // Native-toolchain health report (docs/plans/plan-toolchain-packaging.md).
    | [| "doctor" |] -> Blade.Doctor.runDoctor false
    | [| "doctor"; "--json" |] -> Blade.Doctor.runDoctor true

    // Environment bootstrap: verify-then-persist configuration modes.
    | _ when args.Length >= 1 && args[0] = "setup" ->
        Blade.Setup.runSetup (args[1..] |> Array.toList)

    | [| "repl" |] -> replLoop ()

    // Editor tooling (JSON on stdout; see Ide.fs). `--json` is accepted in any
    // position for compatibility (the payload is always JSON).
    | _ when args.Length >= 2 && args[0] = "ide" && args[1] = "check" ->
        match parseVerbArgs "ide check" (args[2..] |> Array.toList) with
        | Error msg -> usageFailure msg
        | Ok { File = None } -> usageFailure "ide check needs a source file (e.g. ide check --json prog.blade)"
        | Ok { File = Some f } -> Blade.Ide.ideCheck f

    // The same payload, served: one long-lived process, NDJSON both ways.
    | [| "ide"; "serve" |] -> Blade.IdeServe.serve compilerVersion

    // The language surface as data -- what protocol/surface.json is generated
    // from. Redirect it with a tool that writes LF and no BOM (PowerShell `>`
    // writes both); `blade test surface` pins the committed copy against a
    // live render.
    | [| "ide"; "surface" |] -> printfn "%s" (Blade.Ide.renderSurface compilerVersion); 0

    | _ when args.Length >= 1 && args[0] = "test" ->
        dispatchTest (args[1..] |> Array.toList)

    | _ -> usageFailure ($"""unrecognized command: {(String.Join(" ", args))}""")

/// The source a diagnostic that escapes a verb by exception (a BL7006 from any phase, a code generator's
/// refusal) is rendered against: the span's own file when it names one, else the file a file verb was given,
/// so the report carries its snippet. None without a span, and when no source can be read.
let private escapedSourceMap (args: string[]) (d: Blade.Diagnostics.Diagnostic) : Blade.Diagnostics.SourceMap option =
    let fileArg =
        match args with
        | a when a.Length >= 2 && (a[0] = "run" || a[0] = "compile" || a[0] = "emit" || a[0] = "check" || a[0] = "plan") ->
            a[1..] |> Array.tryFind (fun x -> x.EndsWith ".blade" && File.Exists x)
        | _ -> None
    let file = match d.Span.File with Some f when File.Exists f -> Some f | _ -> fileArg
    match file with
    | Some f when d.Span.StartLine > 0 ->
        (sourceMapOfFile f)
    | _ -> None

/// Top-level error boundary: turns any escaping exception into a rendered
/// diagnostic on stderr (exit 1) instead of a raw .NET stack trace. A typed
/// BladeDiagnosticException renders as itself; any other exception becomes a
/// BL9001 internal compiler error (.NET stack shown only under --verbose).
/// Existing eprintfn error paths inside dispatchInner are untouched.
let dispatch (args: string[]) : int =
    // Accept the same switch before the verb and among its file options.
    let args =
        if args.Length >= 2 && isLeanFlag args[0] && supportsLean args[1] then
            Array.append [| args[1]; args[0] |] args[2..]
        else args
    let verbose = args |> Array.contains "--verbose"
    try
        dispatchInner args
    with
    | Blade.Diagnostics.BladeDiagnosticException d ->
        let useColor = not System.Console.IsErrorRedirected
        eprintfn "%s" (Blade.Diagnostics.Render.render useColor (escapedSourceMap args d) d)
        1
    | ex ->
        // An exception is allowed to carry an empty Message (a bare `raise
        // (Exception())`, some interop failures); falling back to the type name
        // keeps the ICE from reading as "internal compiler error: " with
        // nothing after the colon.
        let detail =
            if System.String.IsNullOrWhiteSpace ex.Message then (match ex.GetType().FullName with null -> ex.GetType().Name | n -> n)
            else ex.Message
        let d = Blade.Diagnostics.Codes.ice detail
        let useColor = not System.Console.IsErrorRedirected
        eprintfn "%s" (Blade.Diagnostics.Render.render useColor None d)
        if verbose then eprintfn "%s" (ex.ToString())
        1
