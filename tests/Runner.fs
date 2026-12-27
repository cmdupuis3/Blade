// Generic test-running machinery: the full IR -> C++ -> compile -> run ->
// value-check pipeline for a single test, plus the category runners the
// suite and the CLI share. Extracted verbatim from Main.fs (audit §2.3).
module Blade.Tests.Runner

open System
open Blade
open System.IO
open Blade.IR
open Blade.IRLoopStructure
open Blade.IRStorage
open Blade.IRLift
open Blade.IRMono
open Blade.IRPrint
open Blade.IRValidate
open Blade.Types
open Blade.Lowering
open Blade.CodeGen
open Blade.Build
open Blade.Tests.TestHarness
open Blade.Tests.Expect

/// The runner's OWN stage notes (K17): a stage's Error here is a string category of the runner -- "IR failed",
/// "Compile failed", "Generation failed", "Skipped", "Skipped: no GPU" -- or a build failure's sentence, put there
/// at the Build boundary, where a build failure is a skip by its TYPE (BuildFailure.isSkip; its sentence is then
/// "Skipped: <why>"). This reads those notes; it never classifies a build failure by its text.
let isSkipNote (note: string) = note = "Skipped" || note.StartsWith "Skipped:"

// ============================================================================
// Test Runner
// ============================================================================

/// Which back end the corpus runner drives a test through.
///
/// The corpus is a back-end-independent asset: its `// EXPECT:` pins are
/// statements about what a Blade program PRINTS, and nothing about them is
/// C++. Running them on a second back end is therefore a real test of that
/// back end rather than a re-run of the front end -- the front-end half is
/// shared and would only be asserting the same thing twice.
///
/// RUN-WIDE, not per test: `blade test --llvm-backend` selects it once and
/// every corpus test in that run goes through it. Behind functions rather than
/// an exposed mutable, so reads are calls (the rule the environment gates
/// already follow) and the dispatcher is the only writer.
type CorpusBackend =
    | CppBackend
    | LlvmBackend

let mutable private corpusBackend = CppBackend

/// Select the back end for subsequent corpus runs. Called by `dispatchTest`
/// before the suite starts; nothing else should write it.
let setCorpusBackend (backend: CorpusBackend) = corpusBackend <- backend

/// The back end in force. CppBackend unless a caller said otherwise, so every
/// existing entry point behaves exactly as it did.
let currentCorpusBackend () = corpusBackend

/// Result of a full test run (IR + back-end artifact + compilation + execution)
type FullTestResult = {
    TestName: string
    IRResult: Result<IRProgram, string>
    CppGenerated: bool
    CppFile: string option
    CompileResult: Result<string, string>  // Ok(exePath) or Error(message)
    RunResult: Result<int * string, string>  // Ok(exitCode, stdout) or Error(message)
    ValueCheckResult: Result<unit, string list>  // Ok() or Error(list of mismatches)
    HasExpectedValues: bool  // Whether the test had EXPECT comments
    AbortExpectation: string list  // "(aborts)" probes: expected output substrings from // ABORT: (all must match)
    /// "(rejects)" probes: the stage that MUST do the rejecting (// REJECT-AT:).
    /// Meaningless for non-probes; defaults to RejectAtLower there.
    RejectStage: RejectStage
    /// `// EXPECT:` lines that did not parse into a pin and are not excused as
    /// prose. Non-empty means the test asserts something the harness cannot
    /// check, which is a failure in its own right (see classifyWithDetail).
    MalformedExpectLines: string list
    /// Did the generated C++ actually contain an emitted `#error` guard?
    /// Captured at generation time (the source text is already in hand there)
    /// so a codegen-stage reject-probe can be verified without re-reading the
    /// file later, when it may have been overwritten by a re-run.
    EmittedErrorGuard: bool
    /// Only native compiler errors that name an emitted directive.
    GuardDiagnostics: string list
    /// `// ERROR: BLxxxx [@ span]` pins from the source (Expect.parseDiagPins).
    /// A reject-probe carrying these asserts WHY it is refused, not merely that
    /// it is; see classifyWithDetailAs.
    DiagPins: DiagPin list
    /// `// ERROR-CONTAINS: <substring>` pins from the source. Each must be found
    /// in some produced diagnostic message (or in the raw refusal text).
    DiagContains: string list
    /// The CODED diagnostics the front end produced, when the program was
    /// refused AND the source carries pins. `lower` formats its error as a bare
    /// string with the BLxxxx code stripped out, so the codes have to come from
    /// a `lowerDiag` pass; that pass is paid only where a verdict depends on it
    /// (see runFsharpPipelineLocked's wantDiags). Empty otherwise — which is
    /// indistinguishable from "no pins to check", and that is fine: the pin
    /// checker returns "satisfied" for an unpinned source either way.
    ProducedDiags: Blade.Diagnostics.Diagnostic list
    /// `// WARN: BLxxxx` pins: the checker-warning CODES this test is expected
    /// to emit (Expect.parseWarnPins). Enforced in BOTH directions, so this is
    /// the only licence under which a warning may fire at all.
    WarnPins: string list
    /// `// WARN-CODEGEN: <substring>` pins: the codegen warnings this test is
    /// expected to emit, matched by message substring.
    WarnCodegenPins: string list
    /// The checker warnings the front end actually produced — CAPTURED by
    /// `Lowering.lowerCaptured` rather than printed. Empty after a parse error
    /// (the checker never ran); possibly NON-empty after a typecheck error,
    /// because the warning channels survive the checker's error path, which is
    /// why a "(rejects)" probe is held to its warnings too.
    CapturedWarnings: Blade.Diagnostics.Diagnostic list
    /// The codegen warnings `genSelfContainedProgramFromIR` returned. Empty
    /// unless C++ was actually generated.
    ProducedCodegenWarnings: string list
    /// The optimizer's plan tables of THIS lowering, read in the flow that
    /// lowered (they live in an AsyncLocal, and the pipeline runs on its own
    /// large-stack thread). A consumer in another flow -- the interpreter
    /// differential runs the interpreter in a Task -- installs them first
    /// (`OptimizePlans.updatePlans`), so it reads this program's plans (the
    /// private memo, lead ruling L24), never an empty or foreign table.
    LoweredPlans: Blade.OptimizePlans.OptimizerPlans
}

/// Match the diagnostic line itself to a directive from this translation unit.
/// GCC prints #error before the quoted message, clang prints the message alone.
/// Source excerpts, command lines and timeout messages are never evidence.
let internal errorGuards (source: string) =
    if not (source.Contains "#error") then []
    else
        source.Split('\n')
        |> Array.choose (fun line ->
            let t = line.Trim()
            if t.StartsWith "#error " then Some (t.Substring(7).Trim()) else None)
        |> Array.toList

let internal guardDiagnostics (source: string) (failure: BuildFailure) =
    match failure with
    | CompileFailed (_, code, output, _) when code <> 0 ->
        let guards = errorGuards source
        output.Split('\n')
        |> Array.choose (fun line ->
            let pos = line.IndexOf("error: ", StringComparison.Ordinal)
            if pos < 0 then None
            else
                let diagnostic = line.Substring(pos + 7).Trim()
                guards |> List.tryFind (fun guard -> diagnostic = guard || diagnostic = "#error " + guard))
        |> Array.toList
    | _ -> []

/// The IR-only dump lane (`blade test --ir-only`). Uses `lowerCaptured` so the
/// checker's warnings are not sprayed by `lower` from inside the pipeline;
/// this lane then prints them ATTRIBUTED, under the test's own header, because
/// it is an explicit inspection lane whose whole output is a dump. It is not
/// part of the default `blade test` run, so this cannot reintroduce the leak.
let testLower source =
    let (result, warnings) = lowerCaptured source
    match result with
    | Ok ir ->
        printfn "Lower: OK"
        for w in warnings do
            printfn "  [warn %s] %s" w.Code (w.Message.Replace("\r\n", " ").Replace("\n", " "))
        for m in ir.Modules do
            printfn "  Module: %s" m.Name
            printfn "  Functions: %d" m.Functions.Length
            printfn "  Bindings: %d" m.Bindings.Length
            
            // Build name context from all bindings
            let mutable names = Map.empty
            for f in m.Functions do
                printfn "    function %s" f.Name
                names <- Map.add f.Id f.Name names
            for b in m.Bindings do
                names <- Map.add b.Id b.Name names
            
            // Print bindings with name context
            for b in m.Bindings do
                printfn "    let %s = %s" b.Name (ppIRExprWithNames names 0 b.Value)
        Ok ir
    | Error e ->
        printfn "Lower: ERROR - %s" e
        Error e

/// Lock serializing the F# pipeline (lower → IR → genCpp) per test.
///
/// The race this lock was originally written for NO LONGER EXISTS. Both caches
/// its old justification named are gone: IR.fs's `structFieldsCache` is now an
/// `AsyncLocal` per-flow cell (`structFieldsCacheStorage`, IR.fs:5532, with a
/// fresh Dictionary per `setStructFieldsCache`), and there is no
/// `codegenStructFieldsCache` at all — `setCodegenStructFieldsCache`
/// (CodeGen.fs:1150) forwards straight into that same AsyncLocal registry, so
/// the two population points fill one cache rather than two racing ones.
///
/// What the lock guards TODAY is a conservative assumption, not a known bug:
/// the pipeline carries per-run state in roughly fifty `AsyncLocal`
/// side-channels (CodeGen.fs alone declares ~25 — decl collectors, emission-mode
/// flags, alloc scopes, hoisted-name maps; plus TypeCheck/DeduceRep/TypeEnv/IR
/// warning and deduction sinks). Per-execution-context is the right scope for
/// one pipeline run per flow. The UNPROVEN part is the interaction with
/// other pipelines running at the same moment. (One test no longer inherits
/// what an earlier one left in an `AsyncLocal`: `mapInFlight` gives each test a
/// thread of its own, and `runOnLargeStack` gives its pipeline another.)
///
/// So removing the lock is an experiment, not a cleanup, and it is gated:
/// `BLADE_TEST_FSHARP_PARALLEL=1` runs the pipeline unlocked. The DEFAULT stays
/// locked until the unlocked mode has ≥10 consecutive clean full-suite runs
/// (docs/plan-compile-speed.md §4, Stage 4.2; ceiling −11% suite wall).
///
/// C++ compile and run (external subprocesses) are outside the lock either way,
/// so the expensive parallelism is already preserved in the default mode.
let private fsharpPipelineLock = obj()

/// Stage 4.2 experiment gate: run the F# pipeline WITHOUT `fsharpPipelineLock`.
///
///   BLADE_TEST_FSHARP_PARALLEL=1|on  -> unlocked (experiment)
///   unset / 0 / anything else        -> locked (the default)
///
/// Read per call rather than cached in a module-level `let`, matching the
/// discipline of the Build.fs/CodeGen.fs environment gates: a test may pin and
/// restore it mid-process.
let private fsharpParallelEnabled () : bool =
    match Blade.Knobs.raw Blade.Knobs.testFsharpParallel with
    | "1" | "on" -> true
    | _ -> false

/// The one place the pipeline lock is taken. Every use of `fsharpPipelineLock`
/// must go through here, or the experiment gate measures half a change.
let private withFsharpPipelineLock (body: unit -> 'T) : 'T =
    // Timed INSIDE the lock, so the figure is the pass itself and not the wait
    // for the lock (Timings: reporting only).
    let timed () : 'T =
        let sw = System.Diagnostics.Stopwatch.StartNew ()
        try body ()
        finally Blade.Tests.TestHarness.Timings.recordFrontEnd sw.Elapsed
    if fsharpParallelEnabled () then timed ()
    else lock fsharpPipelineLock timed

/// The same lock, for F#-side work that is NOT a front-end pass but runs while
/// `runFullTest` workers are in flight: the interpreter differential's walks and
/// its multi-file lowering (tests/InterpDiff.fs). Holding it keeps that work
/// from overlapping another test's front-end pass, which is the arrangement the
/// differential had when it ran one test at a time. Same experiment gate; not
/// counted as a front-end pass in the Timings table.
let underPipelineLock (body: unit -> 'T) : 'T =
    if fsharpParallelEnabled () then body ()
    else lock fsharpPipelineLock body

/// Run `body` with `plans` -- the optimizer plan tables of the lowering that
/// produced the program `body` consumes (`FullTestResult.LoweredPlans`, or
/// `Blade.OptimizePlans.plans ()` read in the lowering's own flow) -- installed
/// as this flow's tables, and the prior tables restored after. The tables live
/// in an AsyncLocal and the pipeline lowers on its own large-stack thread, so a
/// consumer in another flow (the interpreter, an emitter run outside the
/// lowering's thread) otherwise reads an empty or a FOREIGN table: the private
/// memo's (lead ruling L24) and every other plan. A Task or a large-stack thread
/// started inside `body` inherits them.
let withLoweredPlans (plans: Blade.OptimizePlans.OptimizerPlans) (body: unit -> 'T) : 'T =
    let prior = Blade.OptimizePlans.plans ()
    Blade.OptimizePlans.updatePlans (fun _ -> plans)
    try body ()
    finally Blade.OptimizePlans.updatePlans (fun _ -> prior)

/// THE TRANSPORT CHECK (lead ruling L27): the interpreter IGNORES a plan table
/// that is not the program's (memo off for that run; it records the first
/// foreign plan's map, `Run.InterpResult.IgnoredPlanTable`), so a harness that
/// forgot `withLoweredPlans` would silently test the memo-off interpreter. Every
/// harness that runs the interpreter asserts the record is empty: this is the
/// failure text, with the map's name.
let planTransportProblem (r: Blade.Interp.Run.InterpResult) : string option =
    r.IgnoredPlanTable
    |> Option.map (fun m ->
        $"plan transport: the interpreter ignored a private-memo plan table that is not this program's (map {m}); the lowering's plans did not reach the interpreter's flow (Runner.withLoweredPlans)")

/// Raised by `requirePlanTransport`; a harness catches it into a failed test.
exception PlanTransportMissing of string

/// `planTransportProblem` as an assertion: raises PlanTransportMissing.
let requirePlanTransport (r: Blade.Interp.Run.InterpResult) : unit =
    match planTransportProblem r with
    | Some problem -> raise (PlanTransportMissing problem)
    | None -> ()
/// Encapsulates the result of the F# pipeline phase (parse → IR → C++
/// source generation), so the caller can run compile/run outside the lock.
type private FsPipelineOutcome =
    /// The formatted refusal text, plus the CODED diagnostics behind it when the
    /// caller asked for them (wantDiags). The two are the same rejection seen
    /// through two renderers, never two different rejections.
    | FpIRError of string * Blade.Diagnostics.Diagnostic list
    | FpIRValidationError of string list
    | FpIROnly of IRProgram          // compileAndRun = false, no .cpp generated
    /// ir, srcFile, warnings, backend, emitted-#error-guard, codegen refusal
    /// diagnostics, generated source. The guard flag is read off the generated
    /// source HERE, while it is in memory, because a codegen-stage
    /// reject-probe's verdict depends on it. The diagnostics are the coded
    /// (BL7001) half of the same refusal -- drained from codegen's
    /// unhandled-node channel, spanned at the declaration -- so a
    /// `// ERROR: BL7001` pin on a codegen-stage probe is checked against a
    /// real diagnostic rather than scraped out of g++'s echo of the `#error`
    /// text. The source itself rides along for the same reason the guard does:
    /// the compile step's backend sniffs would otherwise read back off disk the
    /// file this pipeline just wrote.
    | FpCppGenerated of IRProgram * string * string list * BackendReq * bool * Blade.Diagnostics.Diagnostic list * string
    | FpGenError of IRProgram * string * Blade.Diagnostics.Diagnostic list  // ir was valid but codegen threw; the coded refusal it raised, if one
    /// The LLVM lane emitted: ir, the written .ll path. None of the C++ arm's
    /// companions come with it and that is not an omission -- there is no
    /// `#error` guard (the lane refuses whole-program instead of emitting a
    /// poisoned translation unit), no codegen warning channel, and no backend
    /// requirement to infer, because a program needing CUDA or MPI is one the
    /// lane declines outright.
    | FpLlvmGenerated of IRProgram * string
    /// The selected back end declined this program, with its reason.
    ///
    /// NOT a failure. The lane is whole-program-or-nothing by design, so a
    /// refusal is it working; the house rule that a missing capability skips
    /// rather than fails is the same rule. What must not happen is falling back
    /// to C++ the way `blade run` does -- that would silently re-test the C++
    /// lane and report it as LLVM coverage.
    | FpBackendRefused of IRProgram * string

/// `wantDiags`: also recover the CODED diagnostics for a refused program.
/// `lower` returns a formatted string with the BLxxxx code discarded
/// (TypeEnv.formatCompileError renders location + message only), so a test that
/// pins `// ERROR: BLxxxx` needs a second front-end pass through `lowerDiag`.
/// That pass runs HERE — inside the same lock (when it is taken at all; see
/// `withFsharpPipelineLock`), on the same large stack, so it inherits whatever
/// serialization the rest of the pipeline has — and only for a source that
/// actually carries pins, so the unpinned majority of the corpus pays nothing
/// for it.
///
/// Warnings are CAPTURED here, not printed: `lowerCaptured` hands them back so
/// the verdict can hold them against the source's `// WARN:` pins. They come
/// from the FIRST front-end pass only — the `lowerDiag` pass below re-runs the
/// checker and therefore re-fills the same (AsyncLocal, reset-per-`typeCheck`)
/// warning channels, so draining after it would count every warning twice on
/// exactly the pinned reject-probes that can least afford it.
let private runFsharpPipelineLocked (source: string) (testName: string) (outputDir: string) (compileAndRun: bool) (wantDiags: bool) : FsPipelineOutcome * Blade.Diagnostics.Diagnostic list =
    withFsharpPipelineLock (fun () ->
      let ((outcome, warnings), internalLines) = Blade.Tests.TestHarness.InternalLines.during (fun () ->
        let (irResult, capturedWarnings) = lowerCaptured source
        // The coded EMITTER warnings (BL7005) the generating lane raised join the
        // captured channel, so `// WARN:` pins read them under the same rule.
        let mutable emitterWarnings : Blade.Diagnostics.Diagnostic list = []
        let outcome =
            match irResult with
            | Error e ->
                let diags =
                    if not wantDiags then []
                    else
                        // Same front end, same source, structured renderer. Both
                        // entry points refuse on the same three grounds (parse,
                        // typecheck, a throwing provider load), so this cannot
                        // report a rejection that `lower` did not also see.
                        // Resolving entry (lowerFileDiag, synthetic cwd-anchored
                        // path), matching lowerCaptured: a pinned probe that
                        // imports a STDLIB module (`import plot`) must be
                        // diagnosed against the same resolved program the first
                        // pass refused, or the pin compares against an
                        // unresolved-name artifact instead of the real error.
                        let entryPath =
                            System.IO.Path.Combine(System.IO.Directory.GetCurrentDirectory(),
                                                   "__corpus_entry__.blade")
                        match fst (Lowering.lowerFileDiag entryPath source) with
                        | Error ds -> ds
                        | Ok _ -> []
                FpIRError (e, diags)
            | Ok ir ->
                match IRValidate.validateIR ir with
                | Error validationErrors -> FpIRValidationError validationErrors
                | Ok ir ->
                    if not compileAndRun then FpIROnly ir
                    elif currentCorpusBackend () = LlvmBackend then
                        // ONE front-end pass either way: the lane is handed the
                        // same validated IRProgram the C++ emitter would have
                        // consumed, which is exactly the arrangement
                        // `CliCommands.compileArtifact` makes for `blade run`.
                        // The difference here is what a refusal means -- there
                        // it falls back to C++, and a suite that did that would
                        // report C++ coverage as LLVM coverage.
                        let safeName = sanitizeFileName testName
                        match Blade.EmitLlvm.tryEmitProgramNamed testName ir with
                        | Error reason -> FpBackendRefused (ir, reason)
                        | Ok llText ->
                            emitterWarnings <- Blade.Diagnostics.EmitterWarnings.drain ()
                            let llFile = Path.Combine(outputDir, safeName + ".ll")
                            File.WriteAllText(llFile, llText)
                            FpLlvmGenerated (ir, llFile)
                    else
                        let safeName = sanitizeFileName testName
                        try
                            let (cppCode, codegenWarnings) = CodeGen.genSelfContainedProgramFromIR ir testName
                            emitterWarnings <- Blade.Diagnostics.EmitterWarnings.drain ()
                            // Backend requirement is inferred from the settled
                            // codegen output. CUDA codegen emits device kernels
                            // (.cu, compiled by nvcc); CPU codegen does not
                            // (.cpp, g++). The extension matches so the host
                            // toolchain recognizes device syntax.
                            let backendReq = inferBackendReq cppCode
                            let ext = match backendReq with RequiresCuda -> ".cu" | RequiresMpi | CpuOnly -> ".cpp"
                            let srcFile = Path.Combine(outputDir, safeName + ext)
                            File.WriteAllText(srcFile, cppCode)
                            // Codegen emits `#error "Blade codegen: ..."` when it
                            // deliberately refuses to render a construct. That
                            // directive — not the mere fact that g++ returned
                            // nonzero — is what a REJECT-AT: codegen probe pins.
                            let emittedErrorGuard = not (errorGuards cppCode).IsEmpty
                            // Drained here, in the same breath as the generation
                            // that produced them: the channel is reset at each
                            // genSelfContainedProgramFromIR entry, so leaving
                            // them would attribute this test's back-end hole to
                            // whichever test generated next on this flow.
                            let refusalDiags = CodeGen.takeUnhandledIRNodeDiagnostics ()
                            FpCppGenerated (ir, srcFile, codegenWarnings, backendReq, emittedErrorGuard, refusalDiags, cppCode)
                        with
                        | Blade.Diagnostics.BladeDiagnosticException d when Blade.Diagnostics.Codes.kindOf d = Blade.Diagnostics.UserFailure ->
                            FpGenError (ir, $"Generation failed: {d.Message}", [ d ])
                        | ex ->
                            FpGenError (ir, $"Generation failed: {ex.Message}", [])
        outcome, capturedWarnings @ emitterWarnings)
      // An `internal:` line on stderr fails the test, as a warning nobody pinned does.
      outcome, warnings @ (internalLines |> List.map (Blade.Diagnostics.mkWarning "BL9001" Blade.Diagnostics.PhBackend Blade.Ast.noSpan))
    )

/// Run a full test: IR lowering + C++ generation + compilation + execution
let runFullTest (testName: string) (source: string) (outputDir: string) (compileAndRun: bool) : FullTestResult =
    // Parse expected values from source comments
    let expectedValues = parseExpectedValues source
    let abortExpectation = parseAbortExpectations source
    let rejectStage = parseRejectStage source

    // Reject-REASON pins. Present on a "(rejects)" probe, they turn "the
    // compiler refused this" into "the compiler refused this FOR THIS REASON",
    // which is the difference between a probe that guards a checker and a probe
    // that a stray parse error can keep green. Parsed for every test (the parse
    // is a line scan) so the summary can count which probes still lack them.
    let (diagPins, diagContains) = parseDiagPins source
    let wantDiags = not (diagPins.IsEmpty && diagContains.IsEmpty)

    // Warning pins. Same line scan, same "parsed for every test" rule as the
    // reject-reason pins above — but unlike them these are enforced in BOTH
    // directions (see warningPinMisses), because a warning nobody pinned is
    // exactly the thing that used to leak into the console un-attributed.
    let (warnPins, warnCodegenPins) = parseWarnPins source

    // Malformed-pin policy. Expect.parseMalformedExpectLines reports EVERY
    // `// EXPECT:` line it could not turn into a pin, including lines with no
    // `=` at all — it has no way to know which tests are allowed to write
    // prose there. The test NAME supplies that: a "(rejects)" probe never
    // reaches the value-checking stage, so many of them use `// EXPECT:` as
    // documentation of WHY the program is refused ("typecheck failure —
    // ragged operands support only ..."). Those lines carry no `=` and are
    // deliberate, so they are excused. Everything else stands: an `=`-bearing
    // line that failed to parse is a broken assertion anywhere, and a no-`=`
    // line on a NORMAL test is an assertion the author believed was being
    // checked but which had been silently dropped.
    //
    // On a probe, an `=`-bearing `// EXPECT:` is an error EVEN WHEN IT PARSES:
    // a refused program never reaches the value check, so the line reads as a
    // pin that is never checked (tuples/005's prose `requires N >= 2` parsed
    // as the pin `... N > = 2`). Pin the refusal with `// ERROR:` instead.
    //
    // The list also carries the other pin-hygiene failures, all of which make
    // a test assert less than its source says (see Expect):
    //   * an `// ERROR:` line whose code or `@ l:c` span does not parse (it
    //     used to degrade silently to a code-only pin);
    //   * a VALUE test that pins nothing -- no EXPECT and no WARN pin -- and
    //     does not say so with `// NOPINS: <reason>` (it passed on "compiled
    //     and exited 0" alone); and a NOPINS marker that is empty or stale.
    let isProbe = testName.EndsWith "(rejects)" || testName.EndsWith "(aborts)"
    let malformedExpectLines =
        let reported = parseMalformedExpectLines source
        let expectProblems =
            if testName.EndsWith "(rejects)" then
                expectLinesVerbatim source
                |> List.filter (fun line -> line.Contains "=")
                |> List.map (fun line -> $"{line}  <- an EXPECT on a reject-probe is never checked; pin the refusal with // ERROR:")
            else reported
        let diagProblems =
            parseMalformedDiagPinLines source
            |> List.map (fun line -> $"{line}  <- malformed ERROR pin (code BLnnnn, span l:c or l:c-l:c)")
        let noPinsProblems =
            match parseNoPinsReason source with
            | Some "" -> [ "// NOPINS: needs a reason" ]
            | Some _ when not expectedValues.IsEmpty -> [ "// NOPINS: marker on a test that HAS EXPECT pins -- remove it" ]
            | Some _ -> []
            | None when not isProbe && expectedValues.IsEmpty && reported.IsEmpty
                        && warnPins.IsEmpty && warnCodegenPins.IsEmpty ->
                [ "the test pins nothing (no // EXPECT: or // WARN:) and would pass on 'exited 0' alone -- add pins, or `// NOPINS: <reason>`" ]
            | None -> []
        expectProblems @ diagProblems @ noPinsProblems

    // F# pipeline (lower + codegen) runs under a lock by default — a
    // conservative guard over the pipeline's AsyncLocal side-channels, opt-out
    // via BLADE_TEST_FSHARP_PARALLEL; see `fsharpPipelineLock`. C++ compile and
    // run (below) stay outside the lock either way, so they parallelize freely
    // across tests.
    //
    // mapInFlight runs each test on a thread with the default stack, which
    // the deep AST/IR recursion (e.g. ppl jet elaboration) can overflow — so
    // the pipeline runs on a large-stack thread. In the default (locked) mode
    // at most one such thread does the deep work at a time. See Runtime.fs.
    let (pipelineOutcome, capturedWarnings, loweredPlans) =
        Blade.Runtime.runOnLargeStack (fun () ->
            let (outcome, warnings) = runFsharpPipelineLocked source testName outputDir compileAndRun wantDiags
            // the plans of this lowering, read in its own flow (LoweredPlans)
            (outcome, warnings, Blade.OptimizePlans.plans ()))

    // Hoisted so every result-record branch below can record it uniformly:
    // only the generated-source branch can have seen a `#error` guard, and
    // "no C++ was produced" must read as "no guard", never as unknown.
    let emittedErrorGuard =
        match pipelineOutcome with
        | FpCppGenerated (_, _, _, _, guard, _, _) -> guard
        | _ -> false

    // Likewise hoisted: the front-end-rejection branch carries the checker's
    // coded diagnostics, and the generated-source branch carries codegen's own
    // (a back-end hole reported as BL7001). Every other branch must read as
    // "none produced".
    let producedDiags =
        match pipelineOutcome with
        | FpIRError (_, ds) -> ds
        | FpCppGenerated (_, _, _, _, _, ds, _) -> ds
        | FpGenError (_, _, ds) -> ds
        | _ -> []

    // Hoisted for the same reason: only the generated-source branch can carry
    // codegen warnings, and every other branch must read as "none produced"
    // rather than as unknown — a `// WARN-CODEGEN:` pin on a test that never
    // reached codegen must fail, not pass vacuously.
    let producedCodegenWarnings =
        match pipelineOutcome with
        | FpCppGenerated (_, _, ws, _, _, _, _) -> ws
        | _ -> []

    match pipelineOutcome with
    | FpIRError (e, _) ->
        { TestName = testName; IRResult = Error e; CppGenerated = false;
          CppFile = None; CompileResult = Error "IR failed"; RunResult = Error "IR failed";
          ValueCheckResult = Error ["IR failed"]; HasExpectedValues = not expectedValues.IsEmpty; AbortExpectation = abortExpectation
          RejectStage = rejectStage; MalformedExpectLines = malformedExpectLines
          EmittedErrorGuard = emittedErrorGuard; GuardDiagnostics = []
          DiagPins = diagPins; DiagContains = diagContains; ProducedDiags = producedDiags
          WarnPins = warnPins; WarnCodegenPins = warnCodegenPins
          CapturedWarnings = capturedWarnings; ProducedCodegenWarnings = producedCodegenWarnings; LoweredPlans = loweredPlans }
    | FpIRValidationError validationErrors ->
        for e in validationErrors do printfn "  %s" e
        { TestName = testName; IRResult = Error (validationErrors |> String.concat "; "); CppGenerated = false;
          CppFile = None; CompileResult = Error "IR validation failed"; RunResult = Error "IR validation failed";
          ValueCheckResult = Error ["IR validation failed"]; HasExpectedValues = not expectedValues.IsEmpty; AbortExpectation = abortExpectation
          RejectStage = rejectStage; MalformedExpectLines = malformedExpectLines
          EmittedErrorGuard = emittedErrorGuard; GuardDiagnostics = []
          DiagPins = diagPins; DiagContains = diagContains; ProducedDiags = producedDiags
          WarnPins = warnPins; WarnCodegenPins = warnCodegenPins
          CapturedWarnings = capturedWarnings; ProducedCodegenWarnings = producedCodegenWarnings; LoweredPlans = loweredPlans }
    | FpIROnly ir ->
        { TestName = testName; IRResult = Ok ir; CppGenerated = false;
          CppFile = None; CompileResult = Error "Skipped"; RunResult = Error "Skipped";
          ValueCheckResult = Error ["Skipped"]; HasExpectedValues = not expectedValues.IsEmpty; AbortExpectation = abortExpectation
          RejectStage = rejectStage; MalformedExpectLines = malformedExpectLines
          EmittedErrorGuard = emittedErrorGuard; GuardDiagnostics = []
          DiagPins = diagPins; DiagContains = diagContains; ProducedDiags = producedDiags
          WarnPins = warnPins; WarnCodegenPins = warnCodegenPins
          CapturedWarnings = capturedWarnings; ProducedCodegenWarnings = producedCodegenWarnings; LoweredPlans = loweredPlans }
    | FpGenError (ir, msg, _) ->
        { TestName = testName; IRResult = Ok ir; CppGenerated = false;
          CppFile = None; CompileResult = Error msg;
          RunResult = Error "Generation failed"; ValueCheckResult = Error ["Generation failed"];
          HasExpectedValues = not expectedValues.IsEmpty; AbortExpectation = abortExpectation
          RejectStage = rejectStage; MalformedExpectLines = malformedExpectLines
          EmittedErrorGuard = emittedErrorGuard; GuardDiagnostics = []
          DiagPins = diagPins; DiagContains = diagContains; ProducedDiags = producedDiags
          WarnPins = warnPins; WarnCodegenPins = warnCodegenPins
          CapturedWarnings = capturedWarnings; ProducedCodegenWarnings = producedCodegenWarnings; LoweredPlans = loweredPlans }
    | FpBackendRefused (ir, reason) ->
        // A refusal reads as a SKIP, and needs no new machinery to do it:
        // `isSkipNote` keys on the "Skipped:" prefix and `stageStatuses`
        // already counts such a stage as skipped. CppGenerated stays false
        // because no artifact exists -- which is also what makes a
        // `REJECT-AT: codegen` probe skip here instead of failing for the
        // absence of a `#error` guard this back end cannot emit.
        let msg = $"Skipped: llvm lane refused: {reason}"
        { TestName = testName; IRResult = Ok ir; CppGenerated = false;
          CppFile = None; CompileResult = Error msg; RunResult = Error msg;
          ValueCheckResult = Error [msg]; HasExpectedValues = not expectedValues.IsEmpty; AbortExpectation = abortExpectation
          RejectStage = rejectStage; MalformedExpectLines = malformedExpectLines
          EmittedErrorGuard = emittedErrorGuard; GuardDiagnostics = []
          DiagPins = diagPins; DiagContains = diagContains; ProducedDiags = producedDiags
          WarnPins = warnPins; WarnCodegenPins = warnCodegenPins
          CapturedWarnings = capturedWarnings; ProducedCodegenWarnings = producedCodegenWarnings; LoweredPlans = loweredPlans }
    | FpLlvmGenerated (ir, llFile) ->
        // The C shim every .ll links against, beside the artifact. Idempotent,
        // and `compileLlvmProgram` rebuilds the object only when the source is
        // newer, so the per-test cost is one link input.
        Blade.EmitLlvm.deployShim outputDir
        match compileLlvmProgram llFile outputDir with
        | Error failure ->
            // Same split the C++ arm makes: a Skipped build failure is a missing
            // capability, anything else is a real compile failure.
            let e = BuildFailure.text failure
            let runErr = if BuildFailure.isSkip failure then e else "Compile failed"
            { TestName = testName; IRResult = Ok ir; CppGenerated = true;
              CppFile = Some llFile; CompileResult = Error e; RunResult = Error runErr;
              ValueCheckResult = Error [runErr]; HasExpectedValues = not expectedValues.IsEmpty; AbortExpectation = abortExpectation
              RejectStage = rejectStage; MalformedExpectLines = malformedExpectLines
              EmittedErrorGuard = emittedErrorGuard; GuardDiagnostics = []
              DiagPins = diagPins; DiagContains = diagContains; ProducedDiags = producedDiags
              WarnPins = warnPins; WarnCodegenPins = warnCodegenPins
              CapturedWarnings = capturedWarnings; ProducedCodegenWarnings = producedCodegenWarnings; LoweredPlans = loweredPlans }
        | Ok exeFile ->
            // From here the test is judged exactly as the C++ lane's are: the
            // `// EXPECT:` pins are statements about what the PROGRAM prints,
            // and which back end printed it is not their business.
            let runResult = runExecutable exeFile |> Result.mapError BuildFailure.text
            let valueCheckResult =
                match runResult with
                | Ok (0, output) ->
                    if expectedValues.IsEmpty then Ok ()
                    else checkExpectedValues expectedValues output
                | Ok (code, _) -> Error [$"Exit code {code}"]
                | Error e -> Error [e]
            { TestName = testName; IRResult = Ok ir; CppGenerated = true;
              CppFile = Some llFile; CompileResult = Ok exeFile; RunResult = runResult;
              ValueCheckResult = valueCheckResult; HasExpectedValues = not expectedValues.IsEmpty; AbortExpectation = abortExpectation
              RejectStage = rejectStage; MalformedExpectLines = malformedExpectLines
              EmittedErrorGuard = emittedErrorGuard; GuardDiagnostics = []
              DiagPins = diagPins; DiagContains = diagContains; ProducedDiags = producedDiags
              WarnPins = warnPins; WarnCodegenPins = warnCodegenPins
              CapturedWarnings = capturedWarnings; ProducedCodegenWarnings = producedCodegenWarnings; LoweredPlans = loweredPlans }
    | FpCppGenerated (ir, srcFile, _codegenWarnings, backendReq, _, _, generatedSrc) ->
        // Codegen warnings are NOT printed here. They rode into
        // `producedCodegenWarnings` above and are judged against the source's
        // `// WARN-CODEGEN:` pins by the verdict; an expected one is silent and
        // an unexpected one surfaces in the failing test's detail line. Printing
        // them unconditionally put un-attributed text into a run whose tests all
        // passed, which is the leak this discipline removes.
        let caps = capabilities.Value

        // Step 3: Compile (outside lock — separate subprocess). The
        // toolchain is resolved from the inferred backend requirement
        // against the environment's capabilities; an unsatisfiable
        // requirement comes back as Error "Skipped: <reason>".
        let compileResult = compileForBackendSource (Some generatedSrc) caps backendReq srcFile outputDir

        match compileResult with
        | Error failure ->
            // Both genuine compile failures and skips flow here; the skip is
            // decided by the failure's type, downstream reads the note (isSkipNote).
            let e = BuildFailure.text failure
            let runErr = if BuildFailure.isSkip failure then e else "Compile failed"
            { TestName = testName; IRResult = Ok ir; CppGenerated = true;
              CppFile = Some srcFile; CompileResult = Error e; RunResult = Error runErr;
              ValueCheckResult = Error [runErr]; HasExpectedValues = not expectedValues.IsEmpty; AbortExpectation = abortExpectation
              RejectStage = rejectStage; MalformedExpectLines = malformedExpectLines
              EmittedErrorGuard = emittedErrorGuard; GuardDiagnostics = guardDiagnostics generatedSrc failure
              DiagPins = diagPins; DiagContains = diagContains; ProducedDiags = producedDiags
              WarnPins = warnPins; WarnCodegenPins = warnCodegenPins
              CapturedWarnings = capturedWarnings; ProducedCodegenWarnings = producedCodegenWarnings; LoweredPlans = loweredPlans }
        | Ok exeFile ->
            // Step 4: Run — but a CUDA-requiring test on a GPU-less box can
            // compile yet not execute. Validate the compile, skip the run.
            if backendReq = RequiresCuda && not caps.HasGpu then
                { TestName = testName; IRResult = Ok ir; CppGenerated = true;
                  CppFile = Some srcFile; CompileResult = Ok exeFile;
                  RunResult = Error "Skipped: no GPU";
                  ValueCheckResult = Error ["Skipped: no GPU"];
                  HasExpectedValues = not expectedValues.IsEmpty; AbortExpectation = abortExpectation
                  RejectStage = rejectStage; MalformedExpectLines = malformedExpectLines
                  EmittedErrorGuard = emittedErrorGuard; GuardDiagnostics = []
                  DiagPins = diagPins; DiagContains = diagContains; ProducedDiags = producedDiags
                  WarnPins = warnPins; WarnCodegenPins = warnCodegenPins
                  CapturedWarnings = capturedWarnings; ProducedCodegenWarnings = producedCodegenWarnings; LoweredPlans = loweredPlans }
            else
                let runResult = runExecutable exeFile |> Result.mapError BuildFailure.text

                // Step 5: Check values if run succeeded
                let valueCheckResult =
                    match runResult with
                    | Ok (0, output) ->
                        if expectedValues.IsEmpty then Ok ()
                        else checkExpectedValues expectedValues output
                    | Ok (code, _) -> Error [$"Exit code {code}"]
                    | Error e -> Error [e]

                { TestName = testName; IRResult = Ok ir; CppGenerated = true;
                  CppFile = Some srcFile; CompileResult = Ok exeFile; RunResult = runResult;
                  ValueCheckResult = valueCheckResult; HasExpectedValues = not expectedValues.IsEmpty; AbortExpectation = abortExpectation
                  RejectStage = rejectStage; MalformedExpectLines = malformedExpectLines
                  EmittedErrorGuard = emittedErrorGuard; GuardDiagnostics = []
                  DiagPins = diagPins; DiagContains = diagContains; ProducedDiags = producedDiags
                  WarnPins = warnPins; WarnCodegenPins = warnCodegenPins
                  CapturedWarnings = capturedWarnings; ProducedCodegenWarnings = producedCodegenWarnings; LoweredPlans = loweredPlans }

/// A test whose name ends in "(aborts)" is a runtime-abort probe: the CORRECT
/// outcome is that it compiles cleanly and then exits nonzero at runtime (a
/// constraint guard firing std::abort()). When the source pins a message via
/// `// ABORT: <substring>`, the merged stdout+stderr must contain it (a pin
/// `A || B` holds when it contains A or B: Expect.abortPinHolds). Exit
/// codes are deliberately not pinned — abort() maps to different codes across
/// runtimes (MinGW: 3; MSVC: 0xC0000409). An IR or compile failure is a
/// genuine failure: the probe exercises the runtime guard, not the checker.
let isAbortProbe (result: FullTestResult) =
    result.TestName.EndsWith "(aborts)"

/// Did an abort-probe behave correctly? Compiled, ran, exited nonzero, and
/// printed the required abort message.
let isExpectedAbort (result: FullTestResult) =
    match result.IRResult, result.CompileResult, result.RunResult with
    | Ok _, Ok _, Ok (code, output) -> expectedAbort result.AbortExpectation code output
    | _ -> false

/// Determine if a test result is a full pass
let isFullPass (result: FullTestResult) =
    match result.IRResult, result.CompileResult, result.RunResult with
    | Ok _, Ok _, Ok (0, _) -> true
    | _ -> false

/// Determine if IR passed (regardless of C++)
let isIRPass (result: FullTestResult) =
    result.IRResult.IsOk

/// A test whose name ends in "(rejects)" is an intentional reject-probe: the
/// CORRECT outcome is that the compiler REFUSES it, at the stage pinned by
/// `// REJECT-AT:` (see Expect.RejectStage). Such a probe counts as PASSING
/// when it is refused there, and as FAILING when it slips through — which
/// keeps the grand-total "failed tests" list honest.
let isRejectProbe (result: FullTestResult) =
    result.TestName.EndsWith "(rejects)"

/// Does this reject-probe pin the REASON it must be refused for?
let hasRejectReasonPins (result: FullTestResult) =
    not (result.DiagPins.IsEmpty && result.DiagContains.IsEmpty)

/// Same pin/diagnostic relation Test_DiagCorpus uses: code must be equal, and a
/// pinned start/end position must be equal too when the pin gives one.
let private matchesDiagPin (p: DiagPin) (d: Blade.Diagnostics.Diagnostic) =
    d.Code = p.PinCode
    && (match p.PinStart with
        | Some (l, c) -> d.Span.StartLine = l && d.Span.StartCol = c
        | None -> true)
    && (match p.PinEnd with
        | Some (l, c) -> d.Span.EndLine = l && d.Span.EndCol = c
        | None -> true)

let private renderPin (p: DiagPin) =
    sprintf "%s%s" p.PinCode
        (match p.PinStart with Some (l, c) -> $" @ {l}:{c}" | None -> "")

let private renderDiag (d: Blade.Diagnostics.Diagnostic) =
    $"{d.Code} @ {d.Span.StartLine}:{d.Span.StartCol}"

let private clip (n: int) (s: string) =
    let one = s.Replace("\r\n", " ").Replace("\n", " ").Trim()
    if one.Length <= n then one else one.Substring(0, n) + "..."

/// The refusal EVIDENCE behind a reject-probe's verdict: the coded diagnostics
/// the front end produced (empty unless it was the front end that refused, and
/// unless the source carries pins) plus the raw text of whatever stage did the
/// refusing. The compile output is part of the text because that is where a
/// REJECT-AT: codegen probe's evidence lives — g++ echoes the emitted
/// `#error "Blade codegen: ..."` message, and that message IS the deliberate
/// refusal the probe pins. Skip messages are excluded: "no toolchain" is not a
/// rejection reason, and letting it match a pin would be the same vacuity in a
/// new place.
let private rejectEvidence (result: FullTestResult) : Blade.Diagnostics.Diagnostic list * string =
    if result.EmittedErrorGuard then result.ProducedDiags, String.concat "\n" result.GuardDiagnostics
    else result.ProducedDiags, (match result.IRResult with Error e -> e | Ok _ -> "")

/// Which of the source's reject-REASON pins the actual rejection does NOT
/// satisfy, each rendered as expected-vs-actual. Empty means satisfied — which
/// is also what an UNPINNED source returns, so every probe that carries no pins
/// keeps exactly its previous verdict.
///
/// One-directional on purpose. Test_DiagCorpus is strict in BOTH directions
/// (every produced diagnostic must be claimed by a pin) because the diagnostics
/// corpus exists to pin the diagnostic SET exactly. A value-corpus reject-probe
/// makes a narrower claim — this program is refused, and for this reason — so an
/// extra cascade diagnostic alongside the pinned one is not a failure here.
/// Pins are matched greedily 1:1 against the diagnostics, so two pins of the
/// same code require two such diagnostics.
///
/// Evidence channels, in order of strength:
///   * coded diagnostics (parse / typecheck / provider-load) — the only channel
///     carrying BLxxxx codes and spans, so this is where a code pin is really
///     checked;
///   * the raw refusal text — IR-validation messages and the emitted codegen
///     `#error` guard, neither of which carries a code today. A code pin can
///     only be satisfied from text if the code literally appears there; when it
///     does not, the pin is reported as unmatched rather than waved through,
///     because "the pinned code is unverifiable on this path" is exactly the
///     kind of silence this whole change exists to remove.
let private rejectReasonMisses (result: FullTestResult) : string list =
    if not (hasRejectReasonPins result) then []
    else
        let (diags, text) = rejectEvidence result
        let actual =
            if diags.IsEmpty then
                $"no coded diagnostics were produced; refusal text: {(clip 200 text)}"
            else $"""produced {(diags |> List.map renderDiag |> String.concat ", ")}"""
        let mutable remaining = diags
        let codeMisses = ResizeArray<string>()
        for p in result.DiagPins do
            match remaining |> List.tryFindIndex (matchesDiagPin p) with
            | Some i ->
                remaining <- remaining |> List.indexed |> List.filter (fun (j, _) -> j <> i) |> List.map snd
            | None ->
                if not (text.Contains p.PinCode) then
                    codeMisses.Add ($"expected // ERROR: {(renderPin p)} but {actual}")
        let containsMisses =
            result.DiagContains
            |> List.filter (fun s ->
                not (diags |> List.exists (fun d -> d.Message.Contains s)) && not (text.Contains s))
            |> List.map (fun s ->
                $"expected the rejection to mention '{s}' but {actual}")
        (List.ofSeq codeMisses) @ containsMisses

/// The first line of a possibly multi-line message, for a one-line detail.
let private firstLineOf (s: string) =
    let one = s.Replace("\r\n", "\n")
    match one.IndexOf '\n' with
    | -1 -> one.Trim()
    | i -> one.Substring(0, i).Trim()

/// THE warning-pin rule, and the ONLY place it is decided. Both the corpus
/// verdict (classifyWithDetailAs) and the multi-file runner call this, so the
/// two cannot drift into different notions of "this warning was expected".
///
/// Strict in BOTH directions, for both warning channels:
///
///   * every warning that FIRED must be covered by a pin. A warning nobody
///     pinned used to be printed straight to stderr from inside `lower` —
///     un-attributed (no file name, just `--> line:col`) and interleaved with
///     the progress lines of whatever else was running in parallel — which
///     made ~754 of them per run indistinguishable from noise. Requiring a pin
///     is what turns "the suite emits warnings" into "these named tests emit
///     these named warnings, on purpose".
///   * every pin must have FIRED. Without this half, a pin outlives the rule
///     that motivated it: delete the check that emits BL4010 and every
///     `// WARN: BL4010` in the corpus silently becomes a comment. This is the
///     same both-directions discipline Test_DiagCorpus applies to `// ERROR:`.
///
/// Count-insensitive: one pin licenses every warning of that code. See
/// Expect.parseWarnPins for why multiplicity is deliberately not pinned.
///
/// Note this returns MISSES, so an unpinned source with no warnings and a
/// pinned source whose pins all fired both come back empty — the overwhelming
/// majority of the corpus pays nothing and reads no differently than before.
let warningPinMisses (warnPins: string list) (codegenPins: string list)
                     (warnings: Blade.Diagnostics.Diagnostic list)
                     (codegenWarnings: string list) : string list =
    let pinnedCodes = Set.ofList warnPins
    let firedCodes = warnings |> List.map (_.Code) |> Set.ofList
    let unpinned =
        warnings
        |> List.filter (fun d -> not (pinnedCodes.Contains d.Code))
        |> List.map (fun d -> $"unpinned warning[{d.Code}]: {(firstLineOf d.Message)}")
        |> List.distinct
    let unfired =
        warnPins
        |> List.distinct
        |> List.filter (fun c -> not (firedCodes.Contains c))
        |> List.map (sprintf "expected // WARN: %s but no such warning fired")
    let unpinnedCodegen =
        codegenWarnings
        |> List.filter (fun w -> not (codegenPins |> List.exists (fun p -> w.Contains p)))
        |> List.map (fun w -> $"unpinned codegen warning: {(firstLineOf w)}")
        |> List.distinct
    let unfiredCodegen =
        codegenPins
        |> List.distinct
        |> List.filter (fun p -> not (codegenWarnings |> List.exists (fun w -> w.Contains p)))
        |> List.map (sprintf "expected // WARN-CODEGEN: '%s' but no codegen warning matched")
    unpinned @ unfired @ unpinnedCodegen @ unfiredCodegen

/// The warning-pin misses for a full-pipeline test result.
///
/// The CODEGEN half goes vacuous when no C++ was generated, because there the
/// stage that produces those warnings never ran: on a toolchain-less box
/// `runFullTest` is called with compileAndRun = false and stops at FpIROnly, and
/// a `// WARN-CODEGEN:` pin would otherwise report "no codegen warning matched"
/// as a FAILURE on every such box. That is the same "the stage did not run, so
/// it did not fail" rule the codegen-stage reject-probe already follows (it
/// Skips rather than Fails when there is no source). The CHECKER half is
/// unconditional: the front end always runs, so its warnings are always earned.
let private resultWarningPinMisses (result: FullTestResult) : string list =
    // `// WARN-CODEGEN:` pins assert what the C++ EMITTER printed, so they are
    // only answerable when that emitter ran. Dropping them on another back end
    // is not leniency: these pins are strict in BOTH directions, so one that
    // cannot fire would fail the test for the back end's existence rather than
    // for anything about the program. `// WARN:` pins stay in force either way
    // -- those come from the front end, and the front end is shared.
    if result.CppGenerated && currentCorpusBackend () = CppBackend then
        warningPinMisses result.WarnPins result.WarnCodegenPins
                         result.CapturedWarnings result.ProducedCodegenWarnings
    else
        warningPinMisses result.WarnPins [] result.CapturedWarnings []

/// Per-stage status strings, in pipeline order. "OK" / "FAIL" / "SKIP", plus
/// "EXIT(n)" for a nonzero run. The value stage is present only when the test
/// carries pins. Both the verdict and the printed detail read this one list.
let private stageStatuses (result: FullTestResult) : (string * string) list =
    let irStatus = match result.IRResult with Ok _ -> "OK" | Error _ -> "FAIL"
    let cppStatus = if result.CppGenerated then "OK" else "SKIP"
    let compileStatus = match result.CompileResult with Ok _ -> "OK" | Error e when isSkipNote e -> "SKIP" | Error _ -> "FAIL"
    let runStatus =
        match result.RunResult with
        | Ok (0, _) -> "OK"
        | Ok (code, _) -> $"EXIT({code})"
        | Error e when isSkipNote e -> "SKIP"
        | Error _ -> "FAIL"
    let valueStatus =
        if not result.HasExpectedValues then ""
        else match result.ValueCheckResult with
             | Ok () -> "OK"
             | Error errs when errs |> List.exists isSkipNote -> "SKIP"
             | Error _ -> "FAIL"
    [ "IR", irStatus
      "Gen", cppStatus
      "Compile", compileStatus
      "Run", runStatus ]
    @ (if valueStatus = "" then [] else [ ("Val", valueStatus) ])

/// THE verdict. This is the ONLY place a test's outcome is decided: the
/// per-test `[PASS]/[FAIL]/[SKIP]` line and the block roll-up both call it,
/// so the line and the totals cannot drift apart. (They did: a skipped
/// reject-probe printed [FAIL] while the roll-up counted it as a pass,
/// because the printer folded stage statuses and the roll-up ran a separate
/// `isCorrectOutcome` predicate.) Returns the outcome plus the human-readable
/// detail that explains it, so the explanation is derived from the same
/// decision rather than recomputed alongside it.
///
/// Rules, in priority order:
///
///  1. A malformed `// EXPECT:` line fails the test outright, whatever else
///     happened. The test asserts something the harness cannot evaluate; the
///     old behaviour (drop the pin) turned a broken assertion into no
///     assertion, and the test then passed on "compiled and exited 0" alone.
///
///  2. A SKIP is never a pass — for probes as much as for normal tests. This
///     is what closes the reject-probe hole: the old rule credited a probe
///     that failed for ANY reason, so on a box where the toolchain was down
///     every one of the 150 probes reported green while `Compiled: 0 / 921`.
///
///  3. A reject-probe is judged at the stage it pins, not on "did anything go
///     wrong". REJECT-AT: lower must be refused by parse/typecheck/lowering.
///     REJECT-AT: codegen must lower cleanly, emit a `#error` guard into the
///     generated source, and then fail the C++ compile — verifying the guard
///     is the whole point, since it is what distinguishes "our deliberate
///     refusal fired" from "we emitted garbage C++" and from "g++ is broken".
///
///  3b. ...and, when its source pins the REASON via `// ERROR: BLxxxx` /
///     `// ERROR-CONTAINS:`, the rejection that happened must be THAT rejection.
///     Pinning only the STAGE left a hole: ANY lowering `Error` credited a
///     RejectAtLower probe, so a typo that turned the probe into a parse error —
///     or a renamed intrinsic, or an unrelated checker tightening upstream of
///     the rule under test — kept the probe green while the checker it was
///     written to guard went completely untested. That is not hypothetical; it
///     was reproduced. A pinned probe now asserts a SPECIFIC diagnostic, and a
///     mismatch reports expected vs actual. Probes with no pins keep exactly
///     their old verdict, and the summary counts how many those are.
///
///  4. An abort-probe must compile, run, and exit nonzero with its pinned
///     `// ABORT:` message (isExpectedAbort).
///
///  5. A normal test must be a full pass and, when it carries pins, must pass
///     the value check. Compiles-clean-but-prints-the-wrong-numbers is a
///     failure; that class is the entire reason EXPECT checks exist.
///
///  `forceRejectProbe` applies rule 3 to a test whose NAME carries no
///  "(rejects)" marker, for the benefit of a corpus that is entirely negative
///  (InterpDiff.rejectOnlyCategories). It exists so that gate can reuse THIS
///  classifier instead of writing its own weaker rule, which is precisely how
///  the interp gate came to credit a reject-probe on any non-full-pass.
let classifyWithDetailAs (forceRejectProbe: bool) (result: FullTestResult) : Blade.Tests.TestHarness.Outcome * string =
    let stages = stageStatuses result
    let anyFail = stages |> List.exists (fun (_, s) -> s = "FAIL" || s.StartsWith "EXIT")
    let anySkip = stages |> List.exists (fun (_, s) -> s = "SKIP")
    let compileSkipped =
        match result.CompileResult with Error e when isSkipNote e -> true | _ -> false
    let pinNote = if hasRejectReasonPins result then " (pinned reason matched)" else ""

    if not result.MalformedExpectLines.IsEmpty then
        Blade.Tests.TestHarness.Fail,
        $"""pin problem(s): {(result.MalformedExpectLines |> String.concat " | ")}"""

    elif not (resultWarningPinMisses result).IsEmpty then
        // Rule 1b, and deliberately AHEAD of the probe branches. A "(rejects)"
        // probe that is refused for its pinned reason is a Pass and returns
        // immediately, so a warning check placed after that branch would never
        // run on the very files most likely to warn — the checker's warning
        // channels survive its error path, so a refused program has still
        // EARNED whatever it emitted before the refusal. Checking here holds
        // every test to the same rule, whatever kind of test it is.
        Blade.Tests.TestHarness.Fail,
        String.concat " ; " (resultWarningPinMisses result)

    elif isRejectProbe result || forceRejectProbe then
        match result.RejectStage with
        | RejectAtLower ->
            match result.IRResult with
            | Error _ ->
                match rejectReasonMisses result with
                | [] ->
                    Blade.Tests.TestHarness.Pass,
                    $"correctly rejected during lowering{pinNote}"
                | misses ->
                    Blade.Tests.TestHarness.Fail,
                    $"""rejected during lowering, but NOT for the pinned reason: {(String.concat " ; " misses)}"""
            | Ok _ ->
                Blade.Tests.TestHarness.Fail,
                "expected rejection during lowering, but the program lowered"
        | RejectAtCodegen when currentCorpusBackend () <> CppBackend ->
            // This probe pins an emitted `#error` guard, which is a C++-emitter
            // artifact. Another back end refuses whole-program instead -- a
            // different mechanism, not a weaker one -- so the probe has nothing
            // to assert here. Skipping says that; letting it run would fail it
            // for the absence of a guard no one claimed would be emitted.
            Blade.Tests.TestHarness.Skip,
            "codegen-stage probe: pins the C++ emitter's #error guard"
        | RejectAtCodegen ->
            match result.IRResult with
            | Error _ ->
                // Mis-pinned corpus entry (or a checker improvement that moved
                // the rejection earlier). Either way the pin no longer
                // describes reality, so say so instead of quietly passing.
                Blade.Tests.TestHarness.Fail,
                "pinned REJECT-AT: codegen but lowering rejected it -- re-pin as 'lower'"
            | Ok _ ->
                if not result.CppGenerated then
                    // No source at all: either the pipeline was run IR-only
                    // (no toolchain) or codegen threw. The first is a skip,
                    // the second a failure — a codegen CRASH is not the
                    // deliberate `#error` guard this probe pins.
                    if compileSkipped then
                        Blade.Tests.TestHarness.Skip, "codegen-stage probe: no C++ generated (toolchain unavailable)"
                    elif not result.ProducedDiags.IsEmpty && hasRejectReasonPins result then
                        // the back end refused the whole program with a CODED user
                        // diagnostic (Failure.unsupported, BL7001): deliberate, and
                        // pinned by its code and text. An unpinned one stays a failure.
                        match rejectReasonMisses result with
                        | [] -> Blade.Tests.TestHarness.Pass, $"correctly refused by the C++ back end{pinNote}"
                        | misses ->
                            Blade.Tests.TestHarness.Fail,
                            "refused by the C++ back end, but NOT for the pinned reason: " + String.concat " ; " misses
                    else
                        Blade.Tests.TestHarness.Fail, "expected an emitted #error guard, but codegen produced no source"
                elif not result.EmittedErrorGuard then
                    Blade.Tests.TestHarness.Fail,
                    "expected an emitted #error guard, but the generated C++ contains none"
                else
                    match result.CompileResult with
                    | Error e when isSkipNote e ->
                        Blade.Tests.TestHarness.Skip, "#error guard emitted but not compiled (toolchain unavailable)"
                    | Error e when result.GuardDiagnostics.IsEmpty ->
                        Blade.Tests.TestHarness.Fail, $"the compiler did not diagnose the emitted #error guard: {clip 240 e}"
                    | Error _ ->
                        match rejectReasonMisses result with
                        | [] ->
                            Blade.Tests.TestHarness.Pass,
                            $"correctly rejected by the emitted #error guard{pinNote}"
                        | misses ->
                            Blade.Tests.TestHarness.Fail,
                            $"""the #error guard fired, but NOT for the pinned reason: {(String.concat " ; " misses)}"""
                    | Ok _ ->
                        Blade.Tests.TestHarness.Fail,
                        "#error guard emitted but the C++ compiled anyway"

    elif isAbortProbe result then
        // Without a pin even a crash would satisfy an exit-code-only check.
        if result.AbortExpectation.IsEmpty then
            Blade.Tests.TestHarness.Fail,
            "abort-probe has no // ABORT: pin -- any nonzero exit would satisfy it, so it asserts nothing"
        elif isExpectedAbort result then
            let code = match result.RunResult with Ok (c, _) -> c | _ -> 0
            Blade.Tests.TestHarness.Pass, $"aborted as expected (exit {code})"
        else
            let detail =
                match result.RunResult with
                | Ok (code, output) when code <> 0 ->
                    match result.AbortExpectation |> List.tryFind (fun sub -> not (abortPinHolds output sub)) with
                    | Some sub -> $"aborted (exit {code}) but output lacks '{sub}'"
                    | None -> $"aborted as expected (exit {code})"
                | Ok (0, _) -> "expected runtime abort but exited 0"
                | _ ->
                    match stages |> List.tryFind (fun (_, s) -> s = "FAIL" || s = "SKIP") with
                    | Some (stg, "SKIP") -> $"{stg} skipped"
                    | Some (stg, _) -> $"expected runtime abort but {stg} failed"
                    | None -> "expected runtime abort"
            if anySkip && not anyFail then Blade.Tests.TestHarness.Skip, detail
            else Blade.Tests.TestHarness.Fail, detail

    elif anyFail then
        let (stg, st) = stages |> List.find (fun (_, s) -> s = "FAIL" || s.StartsWith "EXIT")
        let detail = if st.StartsWith "EXIT" then $"{stg} {st}" else $"{stg} failed"
        Blade.Tests.TestHarness.Fail, detail
    elif anySkip then
        let (stg, _) = stages |> List.find (fun (_, s) -> s = "SKIP")
        Blade.Tests.TestHarness.Skip, $"{stg} skipped"
    elif (match result.RunResult with Ok (_, out) -> (rawPointerLine out).IsSome | _ -> false) then
        // A printer that streams an ADDRESS instead of a value: the pins
        // cannot see it (they read only the names they list), and it prints
        // differently on every run. See Expect.rawPointerLine.
        let line = match result.RunResult with Ok (_, out) -> defaultArg (rawPointerLine out) "" | _ -> ""
        Blade.Tests.TestHarness.Fail, $"output prints a raw pointer: {line}"
    else
        // One-liner for passes (#3): the stages that ran, as the detail.
        Blade.Tests.TestHarness.Pass,
        $"""({(stages |> List.map fst |> String.concat ",")})"""

/// THE verdict for a test classified by its own name (see classifyWithDetailAs
/// for the forced-reject-probe variant the interp gate needs).
let classifyWithDetail (result: FullTestResult) : Blade.Tests.TestHarness.Outcome * string =
    classifyWithDetailAs false result

/// The verdict alone. Everything that needs to bucket a result — the roll-up,
/// the summary counters — goes through here, never through an ad-hoc predicate.
let classify (result: FullTestResult) : Blade.Tests.TestHarness.Outcome =
    fst (classifyWithDetail result)

/// Print a full test result
let printFullTestResult (result: FullTestResult) (verbose: bool) (showFullError: bool) =
    let (outcome, detail) = classifyWithDetail result
    Blade.Tests.TestHarness.resultLine outcome result.TestName detail

    if verbose then
        match result.IRResult with
        | Error e -> printfn "    IR Error: %s" e
        | Ok _ -> ()
        
        match result.CompileResult with
        | Error e when not (isSkipNote e) && e <> "IR failed" -> 
            printfn "    Compile Error:\n%s" e
            match result.CppFile with
            | Some f -> printfn "    Generated: %s" f
            | None -> ()
        | _ -> ()
        
        match result.RunResult with
        | Ok (code, output) when code <> 0 -> 
            printfn "    Run exited with code %d" code
            if not (String.IsNullOrWhiteSpace output) then
                if showFullError then
                    printfn "    Output:\n%s" output
                else
                    printfn "    Output: %s" (output.Split('\n')[0])
        | Error e when not (isSkipNote e) && e <> "IR failed" && e <> "Compile failed" -> 
            printfn "    Run Error: %s" e
        | _ -> ()
        
        // Show value check errors
        match result.ValueCheckResult with
        | Error errors when not (errors |> List.exists isSkipNote) && 
                           not (List.contains "IR failed" errors) &&
                           not (List.contains "Compile failed" errors) &&
                           not (List.contains "Generation failed" errors) ->
            for err in errors do
                printfn "    Value Error: %s" err
        | _ -> ()

/// Did the test behave correctly? A thin alias over `classify` so there is
/// exactly one definition of "correct" in the harness. Note a SKIP is not
/// correct and not incorrect — callers that care must ask `classify` directly
/// rather than reading `not (isCorrectOutcome r)` as "failed".
let isCorrectOutcome (result: FullTestResult) =
    classify result = Blade.Tests.TestHarness.Pass

/// Run test category with IR only
let runTestCategory name tests =
    printHeader ($"Blade-DSL: {name} Tests")
    printfn "Running %d tests...\n" (List.length tests)
    
    let mutable passed = 0
    let mutable failed = 0
    
    for (testName, source) in tests do
        printSubHeader testName
        match testLower source with
        | Ok _ ->
            printfn "PASSED"
            passed <- passed + 1
        | Error _ ->
            printfn "FAILED"
            failed <- failed + 1
    
    printHeader "Test Summary"
    printfn "Passed: %d" passed
    printfn "Failed: %d" failed
    printfn "Total:  %d" (passed + failed)
    
    if failed > 0 then
        printfn "\nSome tests failed."
        1
    else
        printfn "\nAll tests passed!"
        0

/// Run multi-file module tests (IR-only)
let runMultiFileTests (name: string) (tests: (string * (string * string) list) list) =
    printHeader ($"Blade-DSL: {name} Tests (Multi-File)")
    printfn "Running %d tests...\n" (List.length tests)
    
    let mutable passed = 0
    let mutable failed = 0
    
    for (testName, sources) in tests do
        printSubHeader testName
        // Captured, then printed attributed under this test's header — same
        // reasoning as testLower: an inspection lane, not part of the suite.
        let (lowered, warnings) = lowerMultiSourceCaptured sources
        match lowered with
        // A "(rejects)" probe inverts the verdict (the full-pipeline runner
        // below also checks its ERROR pins).
        | Error e when testName.EndsWith "(rejects)" ->
            printfn "Rejected (as expected): %s" e
            passed <- passed + 1
        | Ok _ when testName.EndsWith "(rejects)" ->
            printfn "FAILED: reject-probe compiled"
            failed <- failed + 1
        | Ok ir ->
            printfn "Lower: OK (%d modules)" ir.Modules.Length
            for w in warnings do
                printfn "  [warn %s] %s" w.Code (w.Message.Replace("\r\n", " ").Replace("\n", " "))
            for m in ir.Modules do
                printfn "  Module: %s — %d functions, %d bindings" m.Name m.Functions.Length m.Bindings.Length
            passed <- passed + 1
        | Error e ->
            printfn "FAILED: %s" e
            failed <- failed + 1
    
    printHeader "Test Summary"
    printfn "Passed: %d" passed
    printfn "Failed: %d" failed
    printfn "Total:  %d" (passed + failed)
    if failed > 0 then 1 else 0

/// Run multi-file module tests with full C++ pipeline
let runMultiFileTestsWith
        (afterLowering: string -> ExpectedValue list -> string list -> IRProgram -> unit)
        (name: string) (tests: (string * (string * string) list) list) (outputDir: string) =
    printHeader ($"Blade-DSL: {name} Tests (Multi-File, Full C++ Pipeline)")

    // THIS BLOCK IS C++-ONLY, and says so rather than pretending otherwise.
    //
    // It drives codegen inline -- its own generate/compile/run/check sequence
    // with its own counters -- instead of going through `runFullTest`, so the
    // corpus back-end selector does not reach it. Under any other back end the
    // honest report is a skip: running these on the C++ emitter during an LLVM
    // run would count C++ coverage toward the LLVM lane, which is the one thing
    // a second back end must never be allowed to do.
    //
    // The fix is to give this runner the same fork the single-file one has.
    // The summary names the gap and counts the skipped groups.
    if currentCorpusBackend () <> CppBackend then
        printfn "SKIPPED: this block drives the C++ emitter directly, so it cannot report on another back end."
        printfn "         %d multi-file test(s) not run.\n" (List.length tests)
        printFooter name [ "0 passed"; "0 failed"; $"{(List.length tests)} skipped" ]
        { Block = name; Passed = 0; Failed = 0; Skipped = List.length tests; FailedNames = [] }
    else

    let gppAvailable = checkGppAvailable ()
    if not gppAvailable then
        printfn "WARNING: g++ not available.\n"
    
    if not (Directory.Exists outputDir) then
        Directory.CreateDirectory outputDir |> ignore
    
    // Write runtime header file once
    CodeGen.deployRuntimeHeaders outputDir
    
    let mutable passed = 0
    let mutable failed = 0
    let mutable skipped = 0
    let mutable failedNames = []

    for (testName, sources) in tests do
        // Warning pins are the UNION over the member sources. A cross-module
        // program is typechecked as one program, so the warning it earns cannot
        // be attributed to one file, and the pin that licenses it is equally at
        // home in whichever member motivated it.
        let (warnPins, warnCodegenPins) =
            let pairs = sources |> List.map (snd >> parseWarnPins)
            (pairs |> List.collect fst, pairs |> List.collect snd)
        let ((lowered, capturedWarnings), internalLines) =
            Blade.Tests.TestHarness.InternalLines.during (fun () -> lowerMultiSourceCaptured sources)
        // Pin hygiene, the single-file runner's rules over the UNION of the
        // member files (see runFullTest's malformed-pin policy): malformed
        // ERROR pins, EXPECT lines that cannot be checked, and a value test
        // that pins nothing without saying so.
        let isRejects = testName.EndsWith "(rejects)"
        // An "(aborts)" probe, the single-file runner's rule (isExpectedAbort):
        // it compiles, runs, exits nonzero, and the merged output carries every
        // `// ABORT:` pin of any member (round 4 wave 10, lane a: the failure-order
        // witnesses multifile/083, 085, 086 -- the runner had no such probe).
        let isAborts = testName.EndsWith "(aborts)"
        let texts = sources |> List.map snd
        let abortPins = texts |> List.collect parseAbortExpectations
        let unionExpected = texts |> List.collect parseExpectedValues
        let pinProblems =
            (internalLines |> List.map (fun l -> $"the compiler printed on stderr: {l}"))
            @ (texts |> List.collect parseMalformedDiagPinLines |> List.map (fun l -> $"{l}  <- malformed ERROR pin"))
            @ (if isRejects then
                   texts |> List.collect expectLinesVerbatim |> List.filter (fun l -> l.Contains "=")
                   |> List.map (fun l -> $"{l}  <- an EXPECT on a reject-probe is never checked")
               else texts |> List.collect parseMalformedExpectLines)
            @ (match texts |> List.tryPick parseNoPinsReason with
               | Some "" -> [ "// NOPINS: needs a reason" ]
               | Some _ when not unionExpected.IsEmpty -> [ "// NOPINS: marker on a test that HAS EXPECT pins" ]
               | Some _ -> []
               | None when isAborts && abortPins.IsEmpty -> [ "an (aborts) probe pins no // ABORT: message" ]
               | None when not isRejects && not isAborts && unionExpected.IsEmpty && warnPins.IsEmpty && warnCodegenPins.IsEmpty ->
                   [ "the test pins nothing -- add // EXPECT: pins, or `// NOPINS: <reason>`" ]
               | None -> [])
        if not pinProblems.IsEmpty then
            Blade.Tests.TestHarness.resultLine Blade.Tests.TestHarness.Fail testName
                ($"""problem(s): {(String.concat " | " pinProblems)}""")
            failed <- failed + 1
            failedNames <- failedNames @ [testName]
        else
        // A "(rejects)" probe, the single-file runner's rule on multi-file
        // terms: the PROGRAM must be refused, and the refusal must carry every
        // `// ERROR: BLxxxx` code and `// ERROR-CONTAINS:` substring pinned in
        // any member (pins union across members, like warning pins). Codes are
        // read from the checker's diagnostics; spans are not compared here.
        if isRejects then
            let (codePins, containsPins) =
                let ps = sources |> List.map (snd >> parseDiagPins)
                (ps |> List.collect fst |> List.map (_.PinCode), ps |> List.collect snd)
            let refusal : (string list * string) option =
                match Blade.Parser.parseMultiSource sources with
                | Error e -> Some ([], e.Message)
                | Ok program ->
                    match Blade.ModuleResolve.unansweredImports program with
                    | _ :: _ as ds -> Some (ds |> List.map (_.Code), ds |> List.map (_.Message) |> String.concat "\n")
                    | [] ->
                    match Blade.TypeCheck.typeCheck program with
                    | Error errors ->
                        let ds = errors |> List.map Blade.TypeEnv.diagnosticOfCompileError
                        Some (ds |> List.map (_.Code), ds |> List.map (_.Message) |> String.concat "\n")
                    | Ok _ ->
                        match lowered with
                        | Error e -> Some ([], e)
                        | Ok _ -> None
            match refusal with
            | None ->
                Blade.Tests.TestHarness.resultLine Blade.Tests.TestHarness.Fail testName
                    "reject-probe compiled: the program was expected to be refused"
                failed <- failed + 1
                failedNames <- failedNames @ [testName]
            | Some (codes, text) ->
                let missing =
                    (codePins |> List.filter (fun c -> not (List.contains c codes))
                              |> List.map (fun c -> $"""expected {c}, got [{String.concat ", " codes}]"""))
                    @ (containsPins |> List.filter (fun s -> not (text.Contains s))
                                    |> List.map (fun s -> $"message lacks '{s}'"))
                if missing.IsEmpty then
                    Blade.Tests.TestHarness.resultLine Blade.Tests.TestHarness.Pass testName "rejected"
                    passed <- passed + 1
                else
                    Blade.Tests.TestHarness.resultLine Blade.Tests.TestHarness.Fail testName
                        (String.concat " ; " missing)
                    failed <- failed + 1
                    failedNames <- failedNames @ [testName]
        else
        match lowered with
        | Error e ->
            Blade.Tests.TestHarness.resultLine Blade.Tests.TestHarness.Fail testName ($"lower: {e}")
            failed <- failed + 1
            failedNames <- failedNames @ [testName]
        | Ok ir ->
            match IRValidate.validateIR ir with
            | Error validationErrors ->
                let joined = String.concat "; " validationErrors
                Blade.Tests.TestHarness.resultLine Blade.Tests.TestHarness.Fail testName ($"IR validation: {joined}")
                failed <- failed + 1
                failedNames <- failedNames @ [testName]
            | Ok ir ->
            if not unionExpected.IsEmpty || isAborts then
                afterLowering testName unionExpected abortPins ir
            let safeName = sanitizeFileName testName
            try
                let ((cppCode, codegenWarnings), internalLines) =
                    Blade.Tests.TestHarness.InternalLines.during (fun () -> CodeGen.genSelfContainedProgramFromIR ir testName)
                // Same backend inference as the single-file pipeline:
                // .cu + nvcc when device kernels are emitted, else .cpp + g++.
                let backendReq = inferBackendReq cppCode
                let ext = match backendReq with RequiresCuda -> ".cu" | RequiresMpi | CpuOnly -> ".cpp"
                let cppFile = Path.Combine(outputDir, safeName + ext)
                File.WriteAllText(cppFile, cppCode)

                // Same warning-pin rule as the single-file verdict, from the
                // same function, so the two lanes cannot disagree about what
                // counts as an expected warning. Checked before the compile
                // because an unpinned warning fails the test either way and
                // saying so costs nothing.
                let warnMisses =
                    (internalLines |> List.map (fun l -> $"the compiler printed on stderr: {l}"))
                    @ warningPinMisses warnPins warnCodegenPins capturedWarnings codegenWarnings
                if not warnMisses.IsEmpty then
                    Blade.Tests.TestHarness.resultLine Blade.Tests.TestHarness.Fail testName
                        (String.concat " ; " warnMisses)
                    failed <- failed + 1
                    failedNames <- failedNames @ [testName]
                elif gppAvailable then
                    match compileForBackendSource (Some cppCode) capabilities.Value backendReq cppFile outputDir with
                    | Error e when BuildFailure.isSkip e ->
                        Blade.Tests.TestHarness.resultLine Blade.Tests.TestHarness.Skip testName (BuildFailure.text e)
                        skipped <- skipped + 1
                    | Error e ->
                        Blade.Tests.TestHarness.resultLine Blade.Tests.TestHarness.Fail testName ($"compile: {e}")
                        failed <- failed + 1
                        failedNames <- failedNames @ [testName]
                    | Ok exeFile ->
                        match runExecutable exeFile with
                        | Ok (code, output) when isAborts ->
                            let missing = abortPins |> List.filter (fun sub -> not (abortPinHolds output sub))
                            if code = 0 then
                                Blade.Tests.TestHarness.resultLine Blade.Tests.TestHarness.Fail testName "abort-probe exited 0: the program was expected to abort"
                                failed <- failed + 1
                                failedNames <- failedNames @ [testName]
                            elif not missing.IsEmpty then
                                Blade.Tests.TestHarness.resultLine Blade.Tests.TestHarness.Fail testName ($"""abort output lacks '{String.concat "', '" missing}': {output}""")
                                failed <- failed + 1
                                failedNames <- failedNames @ [testName]
                            else
                                Blade.Tests.TestHarness.resultLine Blade.Tests.TestHarness.Pass testName "aborted with the pinned message"
                                passed <- passed + 1
                        | Ok (0, output) ->
                            // EXPECT pins are the UNION over the member files
                            // (they used to be read from the LAST file only, so
                            // a pin in any other member was dead). Malformed
                            // pins were refused above, before anything ran.
                            let expectedValues = unionExpected
                            if (rawPointerLine output).IsSome then
                                Blade.Tests.TestHarness.resultLine Blade.Tests.TestHarness.Fail testName
                                    ($"output prints a raw pointer: {(rawPointerLine output).Value}")
                                failed <- failed + 1
                                failedNames <- failedNames @ [testName]
                            elif expectedValues.IsEmpty then
                                // Only a `// NOPINS:` test reaches here.
                                Blade.Tests.TestHarness.resultLine Blade.Tests.TestHarness.Pass testName "NOPINS"
                                passed <- passed + 1
                            else
                                match checkExpectedValues expectedValues output with
                                | Ok () ->
                                    Blade.Tests.TestHarness.resultLine Blade.Tests.TestHarness.Pass testName ""
                                    passed <- passed + 1
                                | Error msgs ->
                                    Blade.Tests.TestHarness.resultLine Blade.Tests.TestHarness.Fail testName ($"""values: {(String.concat "; " msgs)}""")
                                    failed <- failed + 1
                                    failedNames <- failedNames @ [testName]
                        | Ok (code, output) ->
                            Blade.Tests.TestHarness.resultLine Blade.Tests.TestHarness.Fail testName ($"exit {code}: {output}")
                            failed <- failed + 1
                            failedNames <- failedNames @ [testName]
                        | Error e ->
                            Blade.Tests.TestHarness.resultLine Blade.Tests.TestHarness.Fail testName ($"run: {e}")
                            failed <- failed + 1
                            failedNames <- failedNames @ [testName]
                else
                    Blade.Tests.TestHarness.resultLine Blade.Tests.TestHarness.Skip testName "no g++"
                    skipped <- skipped + 1
            with ex ->
                Blade.Tests.TestHarness.resultLine Blade.Tests.TestHarness.Fail testName ($"gen: {ex.Message}")
                failed <- failed + 1
                failedNames <- failedNames @ [testName]

    Blade.Tests.TestHarness.printFooter name [$"{passed} passed"; $"{failed} failed"; $"{skipped} skipped"]
    { Block = name; Passed = passed; Failed = failed; Skipped = skipped; FailedNames = failedNames }

let runMultiFileTestsFull name tests outputDir =
    runMultiFileTestsWith (fun _ _ _ _ -> ()) name tests outputDir

let internal canCompile backend hasGpp hasClang =
    match backend with
    | CppBackend -> hasGpp ()
    | LlvmBackend -> hasClang ()

let internal missingNativeRun backend eligible executed =
    backend = LlvmBackend && eligible > 0 && executed = 0

/// Run a test category with the selected back end.
/// `afterTest` sees each source and its result on the worker that produced it, outside the
/// pipeline lock (InterpDiff.PinWalks).
let runTestCategoryWith (afterTest: string -> FullTestResult -> unit) (name: string) (tests: (string * string) list) (outputDir: string) =
    let backend = currentCorpusBackend ()
    let label, tool = match backend with CppBackend -> "C++", "g++" | LlvmBackend -> "LLVM", "clang"
    printHeader ($"Blade-DSL: {name} Tests (Full {label} Pipeline)")
    let available = canCompile backend checkGppAvailable (fun () -> (resolveClang ()).IsSome)
    if available then printfn "%s found. Will compile and run generated %s.\n" tool label
    else printfn "WARNING: %s unavailable. Stopping at IR.\n" tool

    // Ensure output directory exists
    if not (Directory.Exists outputDir) then
        Directory.CreateDirectory outputDir |> ignore
    
    // Write runtime header file once
    CodeGen.deployRuntimeHeaders outputDir
    
    printfn "Running %d tests...\n" (List.length tests)
    
    let testArray = tests |> Array.ofList
    let total = testArray.Length
    
    let results = 
        // Ordered output buffer: collect results and print in original order
        let resultBuffer = System.Collections.Concurrent.ConcurrentDictionary<int, string>()
        let mutable nextToPrint = 0
        let printLock = obj()
        
        testArray
        |> Blade.Tests.TestHarness.mapInFlight (fun idx (testName, source) ->
            let testWatch = System.Diagnostics.Stopwatch.StartNew ()
            let result = runFullTest testName source outputDir available
            Blade.Tests.TestHarness.Timings.recordTest testName testWatch.Elapsed.TotalSeconds
            afterTest source result
            let status =
                match result.CompileResult with
                | Ok _ -> "ok"
                | Error e when e = "IR failed" -> "IR fail"
                | Error e when isSkipNote e -> "skip"
                | Error _ -> "compile fail"
            let line = $"[{(idx + 1)}/{total}] {testName}... {status}"
            
            // Buffer this result and flush any sequential completions
            resultBuffer[idx] <- line
            lock printLock (fun () ->
                while resultBuffer.ContainsKey(nextToPrint) do
                    let msg = resultBuffer[nextToPrint]
                    resultBuffer.TryRemove(nextToPrint) |> ignore
                    eprintfn "%s" msg
                    nextToPrint <- nextToPrint + 1)
            
            result)
        |> Array.toList
    
    // Find first compile failure to show full error (skips are not failures).
    // Reject-probes (name ends in "(rejects)") are EXPECTED to fail compilation
    // and are already counted as passes, so they must not be surfaced here — this
    // diagnostic is for UNEXPECTED compile failures only.
    let firstCompileFailure = 
        results |> List.tryFind (fun r -> 
            not (r.TestName.EndsWith "(rejects)") &&
            (match r.CompileResult with 
             | Error e when not (isSkipNote e) && e <> "IR failed" -> true 
             | _ -> false))
    
    // Print results (brief for most, full for first failure)
    printfn ""
    let mutable shownFullError = false
    for result in results do
        let showFull = 
            not shownFullError && 
            // the same record (reference): FullTestResult carries the plan tables,
            // which have no structural equality
            (match firstCompileFailure with Some f -> obj.ReferenceEquals (f, result) | None -> false)
        if showFull then shownFullError <- true
        printFullTestResult result true showFull
    
    // If there was a compile failure, show the full error output
    match firstCompileFailure with
    | Some failure ->
        printfn "\n========== First Compile Failure: %s ==========" failure.TestName
        match failure.CompileResult with
        | Error e ->
            printfn "\nFull compiler output:"
            printfn "%s" e
        | _ -> ()
        match failure.CppFile with
        | Some cppFile -> printfn "\nGenerated file: %s" cppFile
        | None -> ()
    | None -> ()
    
    // Summary.
    //
    // Every count below is derived from ONE classification pass, so no line of
    // this block can contradict another or contradict the grand total. The
    // summary used to print "IR Lowering: 775 passed, 146 failed" for a run
    // whose grand total said "0 failed", with nothing to explain that the 146
    // were deliberate rejections — two true numbers that could not be
    // reconciled by a reader. The probe population is now stated outright and
    // the IR line says which rejections were expected.
    let verdicts = results |> List.map (fun r -> r, classify r)
    let countWhere pred = verdicts |> List.filter (snd >> pred) |> List.length
    let passed  = countWhere (fun v -> v = Blade.Tests.TestHarness.Pass)
    let eligible = results |> List.filter (isRejectProbe >> not) |> List.length
    let executed = results |> List.filter _.RunResult.IsOk |> List.length
    let incomplete = missingNativeRun backend eligible executed
    let failed = countWhere (fun v -> v = Blade.Tests.TestHarness.Fail) + (if incomplete then 1 else 0)
    let skipped = countWhere (fun v -> v = Blade.Tests.TestHarness.Skip)
    let failedResults = verdicts |> List.filter (fun (_, v) -> v = Blade.Tests.TestHarness.Fail) |> List.map fst
    let isSkippedVerdict (r: FullTestResult) = classify r = Blade.Tests.TestHarness.Skip

    let irPassed = results |> List.filter isIRPass |> List.length
    let irFailed = results.Length - irPassed
    let fullPassed = results |> List.filter isFullPass |> List.length
    let compiled = results |> List.filter (_.CompileResult.IsOk) |> List.length
    let generated = results |> List.filter (_.CppGenerated) |> List.length

    // Probe population. A reject-probe that lowers is NOT counted as an
    // expected rejection here — only one that actually got refused at the
    // stage it pins, which is exactly the classifier's Pass condition for a
    // RejectAtLower probe.
    let rejectProbes = results |> List.filter isRejectProbe
    let abortProbes = results |> List.filter isAbortProbe
    let rejectAtLower = rejectProbes |> List.filter (fun r -> r.RejectStage = RejectAtLower)
    let rejectAtCodegen = rejectProbes |> List.filter (fun r -> r.RejectStage = RejectAtCodegen)
    let expectedIrRejections =
        rejectAtLower |> List.filter (fun r -> not (isIRPass r)) |> List.length
    let unexpectedIrFailures = irFailed - expectedIrRejections

    // Reject-probes that pin only the STAGE, not the REASON. Such a probe passes
    // on "the compiler refused this", a condition an UNRELATED refusal satisfies
    // just as well as the rule the probe was written to guard — so it can sit
    // green over a checker that no longer runs. That is a real, reproduced
    // failure mode, not a theoretical one, and it is invisible in a pass/fail
    // tally, so the remaining exposure is stated as a number until every probe
    // carries a `// ERROR:` pin.
    let unpinnedRejectProbes =
        rejectProbes |> List.filter (fun r -> not (hasRejectReasonPins r)) |> List.length

    // Tests carrying an EXPECT line the harness could not parse. Reported so
    // a corpus authoring error is visible as such rather than as a mysterious
    // failure in an unrelated stage.
    let malformedPinTests = results |> List.filter (fun r -> not r.MalformedExpectLines.IsEmpty) |> List.length

    // Tests whose codegen inferred the CUDA backend (emitted device
    // kernels → .cu source). Reported separately so the CPU/CUDA split
    // is visible at a glance.
    let cudaTests =
        results |> List.filter (fun r ->
            match r.CppFile with Some f -> f.EndsWith(".cu") | None -> false) |> List.length

    // Count value check results (only for tests that have expected values
    // AND weren't skipped — a skipped test has no output to check).
    let testsWithExpected = results |> List.filter (fun r -> r.HasExpectedValues && not (isSkippedVerdict r))
    let valuesPassed = testsWithExpected |> List.filter (fun r ->
        match r.ValueCheckResult with Ok () -> true | _ -> false) |> List.length

    let caps = capabilities.Value
    let platformStr = match caps.Platform with PWindows -> "Windows" | PLinux -> "Linux" | PMacOS -> "macOS"

    printHeader "Test Summary"
    printfn "Environment:  %s | g++:%b nvcc:%b cl:%b gpu:%b"
        platformStr caps.HasGpp caps.HasNvcc caps.HasCl caps.HasGpu
    printfn "IR Lowering:  %d lowered, %d rejected (%d expected, %d unexpected)"
        irPassed irFailed expectedIrRejections unexpectedIrFailures
    if not rejectProbes.IsEmpty || not abortProbes.IsEmpty then
        printfn "Probes:       %d reject (%d lower, %d codegen), %d abort"
            rejectProbes.Length rejectAtLower.Length rejectAtCodegen.Length abortProbes.Length
    if unpinnedRejectProbes > 0 then
        printfn "Unpinned:     %d reject-probe(s) lack // ERROR: pins -- they assert THAT the compiler refused them, not WHY"
            unpinnedRejectProbes
    printfn "%s Generated: %d / %d  (CUDA backend: %d)" label generated results.Length cudaTests
    printfn "Native runs:  %d / %d eligible" executed eligible
    if incomplete then
        resultLine Fail name "Incomplete LLVM category: no eligible program executed natively."
    if available then
        printfn "Compiled:     %d / %d" compiled results.Length
        printfn "Full Pass:    %d / %d (IR + Compile + Run)" fullPassed results.Length
        if testsWithExpected.Length > 0 then
            printfn "Value Check:  %d / %d" valuesPassed testsWithExpected.Length
    else
        printfn "Generated files in: %s" (Path.GetFullPath outputDir)
    if malformedPinTests > 0 then
        printfn "Bad EXPECT:   %d test(s) with an unparseable pin (counted as failures)" malformedPinTests
    // The block's own verdict line — the same three numbers this block
    // contributes to the grand total, so the two are checkable by eye.
    printfn "Verdict:      %d passed, %d failed, %d skipped" passed failed skipped
    printfn "Total Tests:  %d" results.Length

    // The BlockResult IS the verdict tally: same classifier, same numbers as
    // the "Verdict:" line above and as every per-test [PASS]/[FAIL]/[SKIP].
    { Block = name; Passed = passed; Failed = failed;
      Skipped = skipped
      FailedNames = [ if incomplete then yield $"{name}: no native LLVM execution"
                      for r in failedResults do yield r.TestName ] }

/// `runTestCategoryWith` and nothing after a test.
let runTestCategoryFull (name: string) (tests: (string * string) list) (outputDir: string) = runTestCategoryWith (fun _ _ -> ()) name tests outputDir

/// Run tests with C++ generation only (no compilation)
let runTestCategoryGenOnly (name: string) (tests: (string * string) list) (outputDir: string) =
    printHeader ($"Blade-DSL: {name} Tests (Generate C++ Only)")
    
    // Ensure output directory exists
    if not (Directory.Exists outputDir) then
        Directory.CreateDirectory outputDir |> ignore
    
    // Write runtime header file once
    CodeGen.deployRuntimeHeaders outputDir
    
    printfn "Generating C++ for %d tests to %s...\n" (List.length tests) (Path.GetFullPath outputDir)
    
    let mutable irPassed = 0
    let mutable irFailed = 0
    let mutable generated = 0
    
    for (testName, source) in tests do
        // Captured rather than sprayed from inside `lower`; this lane prints
        // them attributed below, next to the test they belong to. Like
        // --ir-only this is an explicit inspection lane, not part of the
        // default `blade test` run.
        let (lowered, warnings) = lowerCaptured source
        match lowered with
        | Error e ->
            printfn "  [IR:FAIL] %s" testName
            printfn "    Error: %s" e
            for w in warnings do
                printfn "    [warn %s] %s" w.Code (w.Message.Replace("\r\n", " ").Replace("\n", " "))
            irFailed <- irFailed + 1
        | Ok ir ->
            match IRValidate.validateIR ir with
            | Error validationErrors ->
                printfn "  [IR:FAIL] %s (validation)" testName
                for e in validationErrors do
                    printfn "    %s" e
                irFailed <- irFailed + 1
            | Ok ir ->
            irPassed <- irPassed + 1
            for w in warnings do
                printfn "    [warn %s] %s" w.Code (w.Message.Replace("\r\n", " ").Replace("\n", " "))
            let safeName = sanitizeFileName testName
            let cppFile = Path.Combine(outputDir, safeName + ".cpp")
            try
                let (cppCode, codegenWarnings) = CodeGen.genSelfContainedProgramFromIR ir testName
                // Kept: this is the generate-and-inspect lane (`blade test
                // --gen`), whose entire output is per-test detail, and it is
                // not part of the default `blade test` run. The suite lanes'
                // copies of this print are gone in favour of `// WARN-CODEGEN:`.
                for w in codegenWarnings do
                    printfn "  [CodeGen Warning] %s" w
                File.WriteAllText(cppFile, cppCode)
                printfn "  [IR:OK] [Gen:OK] %s -> %s" testName (Path.GetFileName cppFile)
                generated <- generated + 1
            with ex ->
                printfn "  [IR:OK] [Gen:FAIL] %s" testName
                printfn "    Error: %s" ex.Message
    
    printHeader "Test Summary"
    printfn "IR Lowering:   %d passed, %d failed" irPassed irFailed
    printfn "C++ Generated: %d / %d" generated (irPassed + irFailed)
    printfn "Output folder: %s" (Path.GetFullPath outputDir)
    
    if irFailed > 0 then 1 else 0
