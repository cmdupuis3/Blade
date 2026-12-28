// Interpreter differential gate — Milestone M0.
//
// The twin of DiffOracle.fs: where that harness diffs two COMPILER binaries,
// this one diffs the tree-walking INTERPRETER (Blade.Interp.Run.runProgram)
// against the compiled C++ binary, value by value, over the corpus. The
// compiled side is the ground truth the interpreter must reproduce byte-for-
// byte (after timing/pointer normalization), which is the whole reason the
// interpreter exists — a second, independent evaluator to pin the language's
// runtime semantics.
//
// One locked, large-stack F# pipeline pass per test (reusing Runner.runFullTest)
// yields BOTH the validated IRProgram (the interpreter's input) and the
// compiled-side compile+run result, so the expensive front-end runs once.
//
// The compiled side of up to BLADE_INTERP_JOBS tests is prepared AHEAD of the
// test being judged (`runAhead`), so g++ and the compiled runs overlap; the
// interpreter walks and every verdict stay on one thread, in corpus order, and
// each walk holds the harness's pipeline lock (docs/plans/plan-test-tiers.md,
// P2).
module Blade.Tests.InterpDiff

open System
open System.IO
open System.Text.RegularExpressions
open System.Threading.Tasks
open Blade
open Blade.IR
open Blade.IRLoopStructure
open Blade.IRStorage
open Blade.IRLift
open Blade.IRMono
open Blade.IRPrint
open Blade.IRValidate
open Blade.Build
open Blade.CodeGen
open Blade.Interp
open Blade.Tests.TestHarness
open Blade.Tests.Corpus
open Blade.Tests.Expect
open Blade.Tests.Runner

/// Categories the interpreter differential deliberately does NOT walk, each
/// with its reason. The ONLY exclusions: every other corpus directory on disk
/// is in `currentSlice`, and the corpus-wiring block (CliSelfTests) fails the
/// default suite if an entry here stops naming a real directory.
///
/// The slice used to be a hand-grown list of milestone slices (M0 scalars ...
/// M5 domain layers), and it silently lagged the corpus: casts, segments, sgs,
/// trees, tuples, display-errors, diagnostics and multifile were never walked,
/// so a drift between the twins there could not turn anything red.
let interpExcluded : (string * string) list =
    [ ("memfree-stress",
      "the allocation-churn MEMORY gate (~30k iterations x a 2 MiB temp): ~8e9 element ops blow the interp "
      + "timeout ceiling and, per runInterpTimed's caveat, an abandoned walk contaminates every later timing") ]

/// The tests the interpreter is EXPECTED to report as unsupported (exit 125,
/// "interp-unsupported: <feature>"), by `// TEST:` name, each with the prefix
/// its feature line must start with. Strict BOTH ways, like a WARN pin:
///   * any OTHER test that reports unsupported FAILS. SKIP-UNSUPPORTED folds
///     into the Skipped bucket and CI never fails on skips, so a program that
///     regressed from "interpreted" to "unsupported" used to turn a nightly
///     pass into a silent skip;
///   * a listed test the interpreter now EVALUATES fails too, so the entry
///     cannot outlive the gap it records.
/// The corpus-wiring block checks that every entry still names a corpus test.
let interpExpectedUnsupported : (string * string) list =
    [ "Fill Random Symmetric", "fill_random(mod)"        // C rand() % mod is nondeterministic
      "Fill Random Antisymmetric", "fill_random(mod)"
      // G141 (lane G item G2): the interpreter binds a WHOLE-operand kernel
      // parameter (`prep(whole: T^1, v)` under `method_for(a, a)`) to a cell, so
      // a reduce over it is unsupported there; the C++ lane passes it whole (the
      // LLVM lane refuses the program and falls back to C++).
      "A map whose kernel takes its first operand WHOLE inside a function body", "reduce over a non-array value"
      "A top-level map whose kernel takes one operand WHOLE, in either position", "reduce over a non-array value"
      // a map over a STORED keyed array; a map over its domain and keyed reads are interpreted
      "A map over a keyed array shares its key table and may outlive it", "apply over ragged/grouped/compound input"
      // G736: an array past the interpreter's cell limit is no failure of the program: it has no room for it and says so
      // (ArrayOps.cellCount), and a session runs the program compiled. The compiled lanes stop at the allocation, BL8005.
      "Run-time lengths that multiply past a 64-bit count (aborts)", "error[BL7001]: the interpreter holds at most" ]
      // (The G199 entry loops/690, "A Reynolds-wrapped fold map kernel reads a deferred map, then a write under the borrow", left this
      // list in the borrow round, 2026-11-23: loops/690 is a (rejects) probe now -- it wrote x while d
      // was still used -- so the interpreter differential never evaluates it.)

/// The slice the `test interp` arm (and `blade test --interp`) runs: EVERY
/// corpus category on disk -- single-file and multi-file, DISCOVERED -- minus
/// `interpExcluded`. A function, not a value: discovery reads the corpus root.
let currentSlice () : string list =
    let excluded = interpExcluded |> List.map fst |> Set.ofList
    (singleFileCategories () @ multiFileCategories ())
    |> List.filter (fun c -> not (excluded.Contains c))

/// Output-line normalizer, shared in spirit with DiffOracle.normalize
/// (DiffOracle.fs:79-85), widened for the split-timing wrapper:
///   * drop the "<name> completed in <t>s" compute-timing line AND the
///     "<name> input allocation took <t>s" setup-timing line
///     (CodeGen.genMainWrapper / genMainWrapperSplit) — both vary per run;
///   * CRLF -> LF; trim trailing whitespace per line and the whole text.
/// Heap pointers are NOT masked any more. The mask (`0x...` -> `0xPTR`) was
/// there because the struct printer streamed an array-typed field as its raw
/// address, and it hid exactly that bug; the gates now fail on a pointer in
/// output instead (Expect.rawPointerLine).
/// Public: the optimizer differential (tests/OptDiff.fs) compares compiled
/// outputs through this same normalizer.
let normalize (s: string) : string =
    s.Replace("\r\n", "\n").Split('\n')
    |> Array.filter (fun l ->
        not (l.Contains "completed in") && not (l.Contains "input allocation took"))
    |> Array.map _.TrimEnd()
    |> String.concat "\n"
    |> fun t -> t.Trim()

/// First line of a (possibly multi-line) string, for compact failure details.
let private firstLine (s: string) =
    s.Replace("\r\n", "\n").Split('\n') |> Array.tryHead |> Option.defaultValue ""

/// Recover the feature name from an "interp-unsupported: <feature>" stderr.
let private unsupportedFeature (r: Run.InterpResult) =
    let s = r.Stderr.Trim()
    let prefix = "interp-unsupported: "
    if s.StartsWith prefix then s.Substring(prefix.Length).Trim() else s

/// Wall-clock ceiling for one interpreter walk, in milliseconds.
///
/// 300s, NOT the historical 120s. The ceiling has to clear the slowest walk in
/// the slice under a DEBUG build, because `dotnet run -- test interp` (the
/// documented workflow) is Debug. Measured on this machine, idle, ml-e2e in
/// isolation:
///
///     ML E2E Ops Elaboration Training     Release  25.41s   Debug  146.97s
///     ML E2E Invariant Regression Training Release  <5s     Debug   11.36s
///
/// i.e. the tree-walker pays ~5.8x in Debug on an allocation-heavy grad()-
/// expanded training loop. At 120s that ONE test failed the gate under Debug
/// and passed under Release — a build-config artifact that reads exactly like a
/// code regression and cost a session to chase (the m5Slice comment below records
/// only the Release figures, which is what made 120s look safe). 300s keeps ~2x
/// headroom over the worst Debug walk while staying a real runaway backstop, and
/// matches the precedent set by Build.fs's compile/run timeouts.
///
/// Override with BLADE_INTERP_TIMEOUT_MS to let a DIAGNOSTIC run record a slow
/// test's TRUE wall time instead of the value clipped at the ceiling. (Knowing
/// whether a test takes 130s or 800s is the difference between "this build is
/// just slow" and "something is superlinear".)
let private defaultInterpTimeoutMs = 300000

let private interpTimeoutMs : int =
    match Blade.Knobs.raw Blade.Knobs.interpTimeoutMs with
    | null | "" -> defaultInterpTimeoutMs
    | s ->
        // A malformed value falls back to the SAME default as an unset one — a
        // typo must never silently install a different (shorter) ceiling.
        match Int32.TryParse s with
        | true, v when v > 0 -> v
        | _ -> defaultInterpTimeoutMs

/// Run the interpreter under the wall-clock ceiling above. runProgram already
/// recurses on the large stack and its InterpLimits bound the step/cell budget;
/// this Task guard is the outer backstop so a pathological non-terminating walk
/// cannot hang the whole gate.
///
/// CAVEAT on timeout: `Task.Wait` returning false only ABANDONS the wait — the
/// interpreter's 64 MB worker thread (Runtime.runOnLargeStack) keeps running,
/// burning a core and holding its heap for the REST of the gate. There is no
/// safe way to kill it from here (cooperative cancellation would need a check
/// in the InterpLimits step counter). So every timing recorded AFTER the first
/// timeout — including the SLOW INTERP table below — is contended and must not
/// be read as a clean measurement. The warning is printed so that is never
/// silently forgotten.
let private runInterpTimed (plans: Blade.OptimizePlans.OptimizerPlans) (program: IRProgram) (name: string) : Result<Run.InterpResult, string> =
    // the program's own plan tables in the interpreter's flow (withLoweredPlans)
    let task = Task.Run(fun () -> withLoweredPlans plans (fun () -> Run.runProgram program name Blade.Interp.Value.defaultLimits))
    if task.Wait(interpTimeoutMs) then
        // the transport check (Runner.planTransportProblem, lead ruling L27)
        match planTransportProblem task.Result with
        | Some problem -> Error problem
        | None -> Ok task.Result
    else
        printfn "    WARNING: interpreter thread ABANDONED (still running); later timings in this run are contended"
        Error (sprintf "interp timed out (>%gs)" (float interpTimeoutMs / 1000.0))

/// The wholly-negative categories (every source must be refused, names carry
/// no "(rejects)" marker): Corpus.rejectOnlyCategories, the ONE definition the
/// default suite and the standalone keys share. The interpreter shares the
/// front end, so on these the gate's question is the main suite's -- refused,
/// at the pinned stage, for the pinned reason (code and message) -- asked
/// through the main suite's classifier.
let private rejectOnlyCategories = Blade.Tests.Corpus.rejectOnlyCategories

/// Differential gate over the given corpus categories. Verdicts:
///   * reject-probe ("(rejects)", OR any test in a rejectOnlyCategory): judged by
///     Runner.classifyWithDetailAs — THE main-suite classifier, not a local rule.
///     It used to be a local rule ("correct iff NOT a full pass"), which is
///     verbatim the vacuity Runner.classifyWithDetail's own header documents as
///     closed: it credited a probe for failing at ANY stage, so a dead toolchain
///     or a broken codegen made every probe green. Deferring to the classifier
///     means the stage discipline (REJECT-AT:), the reason pins (// ERROR:), and
///     the never-credit-a-SKIP rule all apply here by construction, and the two
///     gates cannot drift apart again.
///   * abort-probe ("(aborts)"): both sides must exit nonzero AND the
///     interpreter's stderr must contain every pinned // ABORT: substring. Each
///     // ABORT: pin is an INDEPENDENT substring matched over the whole (multi-
///     line) stderr, so the coded panic line, the "--> file:line" line, and the
///     shadow-stack frames ("at inner"/"at outer") each match wherever they
///     land — line boundaries are irrelevant. A pin `A || B` holds when
///     either alternative is present (Expect.abortPinHolds): a statement with
///     more than one admissible failure (decision 6) pins every one it may
///     report, and each side is judged against the pins, never against the
///     other side's failure.
///   * normal test: byte-equal NORMALIZED stdout + matching exit-code class,
///     then a second gate — Expect.checkExpectedValues over the interp output.
///   * interp reports ExitUnsupported (125): [SKIP-UNSUPPORTED], counted apart,
///     for a test in `interpExpectedUnsupported`; a FAIL for any other test.
///   * compiled FRONT-END rejected a test that is NOT marked "(rejects)" and is
///     not in a rejectOnlyCategory: FAIL, exactly as the main suite scores it.
///     This branch used to PASS such a test ("compile-reject (unmarked, no
///     EXPECT): interp trivially agrees") whenever it carried no EXPECT pins,
///     which made "the compiler refuses this program" a way to earn a green tick
///     in a gate whose entire purpose is comparing two evaluators' OUTPUT — a
///     regression that broke a whole category's front end would show up as more
///     passes. An unmarked reject is either a test that regressed or a negative
///     test missing its name marker; both are for a human to resolve, and
///     neither is something a differential gate can verify.
/// This gate requires the interpreter's stdout to be BYTE-IDENTICAL to the
/// compiled binary's, and src/Interp/Numerics.fs is bit-pinned to non-FMA
/// scalar semantics — so the compiled side must be built with contraction
/// off even though the user-facing default is `fast` (Build.fs). The pin is
/// scoped to this block and restored on exit.
///
/// The same scope ALSO pins `BLADE_FP_REPRO=1` (2026-10-17,
/// docs/plans/plan-fp-default-fastest.md): the default build now spends every
/// fold's reorder licence (K lanes, `omp simd reduction`, Path A/B teams), and
/// the interpreter folds in ascending serial order, so byte identity needs the
/// REPRO build on the compiled side. This is test policy (b): the twins stay
/// byte-honest with no pin loosened, while the default suite runs -- and
/// checks its pins against -- the fast default.
let private pinFpContractOff () =
    let pins = [ "BLADE_FP_CONTRACT", "off"; "BLADE_FP_REPRO", "1" ]
    let prior = pins |> List.map (fun (k, _) -> (k, System.Environment.GetEnvironmentVariable k))
    for (k, v) in pins do System.Environment.SetEnvironmentVariable(k, v)
    { new System.IDisposable with
        member _.Dispose() =
            for (k, v) in prior do System.Environment.SetEnvironmentVariable(k, v) }

/// Categories whose differential runs with `BLADE_PRINT_BITS=1` in BOTH lanes
/// (the compiled binary reads it at run time, the interpreter's CppFormat per
/// call): every printed float carries its raw IEEE bits, so the comparison is
/// bit-exact. Needed where the TEXT hides bits: a Float32 prints 6
/// significant digits (round 6 rule 8), so `0.1f + 0.2f` computed in float
/// and in double-then-rounded print the same `0.3`. The EXPECT check strips
/// the ` #<hex>` suffixes first (the pins spell the decimal text).
let printBitsCategories : string list = [ "numeric-widths" ]

/// The bits of a NaN are not compared: which NaN an operation gives is the processor's and the C library's choice
/// (`a % 0.0`, a folded `0.0 / 0.0`: gaps G847, G1045), and no program can see it but through this channel.
let private nanBits = System.Text.RegularExpressions.Regex("\\bnan #[0-9a-f]{8}(?:[0-9a-f]{8})?\\b")

let private bitsSuffix = System.Text.RegularExpressions.Regex(" #[0-9a-f]{8}(?:[0-9a-f]{8})?\\b")

/// How many tests' compiled side may be in flight ahead of the test being
/// judged. BLADE_INTERP_JOBS: unset (or malformed) = the processor count; `1` =
/// one test at a time, the order this gate had before 2026-11-15 (the A/B arm).
/// A harness knob: no emission reads it. Read once per gate run.
let private interpJobs () : int = jobsOf Blade.Knobs.interpJobs

/// Run `work` over `items` with a bounded number in flight, and hand each result
/// back by index. The caller asks for the indices in ASCENDING order: asking for
/// index i starts every item below i + jobs that has not started, then waits for
/// item i. Nothing starts further ahead than that, so the results held at any
/// moment (each carries an IRProgram) are bounded by the window, and a category's
/// environment (BLADE_PRINT_BITS) is never read by a later category's work.
/// Each item runs on its own thread (LongRunning): the work blocks on g++ and on
/// the pipeline lock, which would starve the shared pool. The LLVM differential
/// (tests/LlvmTests.fs) runs its cases through it too.
let runAhead (items: 'A[]) (work: 'A -> 'B) : int -> 'B =
    let jobs = interpJobs ()
    let tasks : Task<'B>[] = Array.zeroCreate items.Length
    let mutable started = 0
    fun (i: int) ->
        while started < items.Length && started < i + jobs do
            let item = items[started]
            tasks[started] <-
                Task.Factory.StartNew<'B>(Func<'B>(fun () -> work item), TaskCreationOptions.LongRunning)
            started <- started + 1
        let task = tasks[i]
        tasks[i] <- Unchecked.defaultof<Task<'B>>
        task.GetAwaiter().GetResult()

/// The compiled side of one multi-file test, prepared ahead of its verdict.
type private MultiFileSide =
    /// A "(rejects)" probe: was the program refused?
    | MfProbe of bool
    /// A value test the front end refused (lowering or validation).
    | MfRefused of string
    /// The lowered program and the compiled binary's (exit, stdout), or why
    /// there is none.
    | MfReady of IRProgram * Blade.OptimizePlans.OptimizerPlans * Result<int * string, string>
    /// The toolchain is missing: the build was not attempted (BuildFailure.isSkip), with its sentence.
    | MfSkipped of string

let runInterpDiffTestsOver (slice: Slice) (categories: string list) : BlockResult =
    printHeader "Interpreter Differential (M0)"
    let blockName = "Interp Diff"
    use _fpPin = pinFpContractOff ()
    if not capabilities.Value.HasGpp then
        printfn "Skipped: requires g++ (the compiled binary is the differential reference)."
        { Block = blockName; Passed = 0; Failed = 0; Skipped = 1; FailedNames = [] }
    else
        // Per PROCESS: a fixed name let two concurrent differentials (two
        // worktrees, two binaries) delete and redeploy each other's runtime
        // headers mid-run, so one side compiled against the other's headers.
        let tmpRoot = Path.Combine(Path.GetTempPath(), $"blade_interp_diff_{System.Diagnostics.Process.GetCurrentProcess().Id}")
        (try Directory.Delete(tmpRoot, true) with _ -> ())
        Directory.CreateDirectory(tmpRoot) |> ignore
        // runFullTest generates the .cpp here but does NOT ship the runtime
        // headers; deploy them once so g++ resolves #include "blade_runtime.hpp".
        CodeGen.deployRuntimeHeaders tmpRoot

        let mutable passed = 0
        let mutable failed = 0
        let mutable skipped = 0
        let mutable unsupported = 0
        let mutable failedNames : string list = []
        // Reject-probes judged on stage alone because their source pins no
        // `// ERROR:` reason. Reported for the same purpose as the main suite's
        // "Unpinned:" line: a probe that passes on "the compiler refused it" can
        // be refused for a reason unrelated to the rule it guards, and that
        // exposure is invisible in a pass/fail tally.
        let mutable unpinnedRejects = 0

        // Per-test interpreter wall-time. Only tests that ACTUALLY run the
        // interpreter are timed (reject-probes short-circuit before it). M2's
        // array/loop interpretation can be slow, and M5 adds heavy categories;
        // this surfaces any test whose interp walk exceeds 5s so the cost is
        // visible per checkpoint rather than discovered as a gate-wide slowdown.
        // Alongside the wall time we record the MANAGED-HEAP context of each walk:
        // the live heap on ENTRY and the gen2 collections the walk itself
        // triggered. A gate this long (~900 tests in one process) accumulates a
        // large, fragmented gen2, and an allocation-heavy walk late in the slice
        // can cost far more than the SAME walk run in isolation. Without these two
        // numbers a slow test looks like a code regression when it is really
        // process-lifetime heap pressure — exactly the confusion this
        // instrumentation exists to settle.
        let interpTimes = System.Collections.Generic.List<string * float * float * int>()
        //
        // The walk holds the pipeline lock: other tests' compiled sides are in
        // flight (runAhead), and their front-end passes must not overlap it.
        // Their g++ and compiled runs DO overlap it, so a walk's time is no
        // longer an idle-box figure; BLADE_INTERP_JOBS=1 gives that. Timed
        // inside the lock, so the wait for it is not counted.
        let runInterpTimedRec (plans: Blade.OptimizePlans.OptimizerPlans) (program: IRProgram) (name: string) : Result<Run.InterpResult, string> =
            underPipelineLock (fun () ->
                let heapMbBefore = float (GC.GetTotalMemory false) / 1048576.0
                let gen2Before = GC.CollectionCount 2
                let sw = System.Diagnostics.Stopwatch.StartNew()
                let r = runInterpTimed plans program name
                sw.Stop()
                interpTimes.Add(name, sw.Elapsed.TotalSeconds, heapMbBefore, GC.CollectionCount 2 - gen2Before)
                r)

        let expectedUnsupported = Map.ofList interpExpectedUnsupported
        let fail name detail =
            failed <- failed + 1
            failedNames <- failedNames @ [ name ]
            resultLine Fail name detail
        let pass name detail =
            if expectedUnsupported.ContainsKey name then
                fail name "the interpreter now evaluates this test: remove its InterpDiff.interpExpectedUnsupported entry"
            else
                passed <- passed + 1
                resultLine Pass name detail
        let skip name detail =
            skipped <- skipped + 1
            resultLine Skip name detail
        let skipUnsupported name (feature: string) =
            match expectedUnsupported.TryFind name with
            | Some prefix when feature.StartsWith prefix ->
                unsupported <- unsupported + 1
                resultLine Skip name ($"SKIP-UNSUPPORTED: {feature}")
            | Some prefix ->
                fail name ($"interp-unsupported for a different feature than InterpDiff.interpExpectedUnsupported expects ('{prefix}'): {feature}")
            | None ->
                fail name ($"interp-unsupported, and not in InterpDiff.interpExpectedUnsupported (a regression from interpreted to unsupported): {feature}")

        // The value verdict both arms share: exit classes first, then
        // byte-identical NORMALIZED stdout, then the EXPECT pins against the
        // interpreter's output.
        let judgeRun (name: string) (expected: ExpectedValue list) (compiledExit: int) (compiledOut: string) (interp: Run.InterpResult) =
            if interp.ExitCode = Run.ExitUnsupported then
                skipUnsupported name (unsupportedFeature interp)
            elif interp.ExitCode = Run.ExitInterpBug then
                fail name ($"interp bug: {(firstLine interp.Stderr)}")
            elif compiledExit <> 0 then
                fail name ($"compiled binary exited {compiledExit} (non-abort test)")
            elif interp.ExitCode <> 0 then
                fail name ($"interp exited {interp.ExitCode}, compiled exited 0: {(firstLine interp.Stderr)}")
            elif (rawPointerLine compiledOut).IsSome then
                fail name ($"compiled output prints a raw pointer: {(rawPointerLine compiledOut).Value}")
            elif (rawPointerLine interp.Stdout).IsSome then
                fail name ($"interp output prints a raw pointer: {(rawPointerLine interp.Stdout).Value}")
            else
                let compared (out: string) =
                    let out = normalize out
                    if Blade.Interp.CppFormat.printBitsRequested () then nanBits.Replace(out, "nan") else out
                let mine = compared interp.Stdout
                let theirs = compared compiledOut
                if mine <> theirs then
                    fail name "stdout diverges from compiled binary"
                    // From the first line that differs.
                    let ours, others = mine.Split('\n'), theirs.Split('\n')
                    let same = Seq.zip ours others |> Seq.takeWhile (fun (a, b) -> a = b) |> Seq.length
                    let excerpt (lines: string[]) = lines |> Array.skip (min same lines.Length) |> Array.truncate 3 |> String.concat " | "
                    printfn "    interp:   (line %d) %s" (same + 1) (excerpt ours)
                    printfn "    compiled: (line %d) %s" (same + 1) (excerpt others)
                else
                    // Second gate: EXPECT values vs interp output (the bits
                    // channel's suffixes stripped: the pins spell the text).
                    let shown =
                        if Blade.Interp.CppFormat.printBitsRequested () then bitsSuffix.Replace(interp.Stdout, "")
                        else interp.Stdout
                    match checkExpectedValues expected shown with
                    | Ok () -> pass name "values identical"
                    | Error msgs -> fail name ($"""interp value-check: {(String.concat "; " msgs)}""")

        // A MULTI-FILE test (tests/corpus/multifile/<test>/*.blade): lowered as
        // ONE program -- the only lane that reaches lowerMultiSource, and so
        // the only one that can see a cross-module specialization drift --
        // then compiled + run AND interpreted, judged like a single-file value
        // test. EXPECT pins are the UNION over the member files.
        //
        // Split in two so the compiled side can be prepared ahead (runAhead):
        // prepareMultiFile lowers and emits under the pipeline lock (the two
        // passes on their own large-stack threads, as before), then compiles
        // and runs outside it and touches no counter; judgeMultiFile runs the
        // interpreter and gives the verdict, in corpus order.
        let prepareMultiFile ((name, files): string * (string * string) list) : MultiFileSide =
            let stem = "mf_" + sanitizeFileName name
            let front =
                underPipelineLock (fun () ->
                    // the plans read in the lowering's own flow (withLoweredPlans)
                    let (lowered, plans) = Blade.Runtime.runOnLargeStack (fun () -> (fst (Blade.Lowering.lowerMultiSourceCaptured files), Blade.OptimizePlans.plans ()))
                    if name.EndsWith "(rejects)" then
                        Choice1Of3 (match lowered with Error _ -> true | Ok _ -> false)
                    else
                        match lowered |> Result.bind (fun ir -> validateIR ir |> Result.mapError (String.concat "; ")) with
                        | Error e -> Choice2Of3 e
                        | Ok ir ->
                            let cpp =
                                try
                                    let (cpp, _) =
                                        Blade.Runtime.runOnLargeStack (fun () ->
                                          withLoweredPlans plans (fun () ->
                                            let r = CodeGen.genSelfContainedProgramFromIR ir stem
                                            CodeGen.takeUnhandledIRNodeDiagnostics () |> ignore
                                            r))
                                    Ok cpp
                                with ex -> Error ($"codegen raised: {ex.Message}")
                            Choice3Of3 (ir, plans, cpp))
            match front with
            | Choice1Of3 refused -> MfProbe refused
            | Choice2Of3 e -> MfRefused e
            | Choice3Of3 (ir, plans, Error e) -> MfReady (ir, plans, Error e)
            | Choice3Of3 (ir, plans, Ok cpp) ->
                try
                    let cppFile = Path.Combine(tmpRoot, stem + ".cpp")
                    File.WriteAllText(cppFile, cpp)
                    match compileCpp cppFile tmpRoot with
                    | Error e when BuildFailure.isSkip e -> MfSkipped (BuildFailure.text e)
                    | Error e -> MfReady (ir, plans, Error (BuildFailure.text e))
                    | Ok exe -> MfReady (ir, plans, runExecutable exe |> Result.mapError BuildFailure.text)
                with ex -> MfReady (ir, plans, Error ($"codegen raised: {ex.Message}"))

        let judgeMultiFile (name: string) (files: (string * string) list) (side: MultiFileSide) =
            match side with
            // The interpreter consumes the SAME lowered program, so the
            // refusal is shared by construction; WHICH codes it carries is
            // the Multi-File Modules block's verdict (it reads the checker's
            // diagnostics). Here the question is only "refused?".
            | MfProbe true -> pass name "refused by the shared front end"
            | MfProbe false -> fail name "reject-probe lowered: the program was expected to be refused"
            | MfRefused e -> fail name ($"front end rejected (unexpected): {(firstLine e)}")
            | MfSkipped e -> skip name e
            | MfReady (_, _, Error e) -> fail name ($"compiled side failed: {(firstLine e)}")
            | MfReady (ir, plans, Ok (compiledExit, compiledOut)) ->
                match runInterpTimedRec plans ir name with
                | Error e -> fail name e
                | Ok interp when name.EndsWith "(aborts)" ->
                    // the single-file abort-probe rule on multi-file terms: both
                    // sides exit nonzero with every `// ABORT:` pin of any member
                    // (round 4 wave 10, lane a: multifile/083, 085, 086)
                    let pins = files |> List.collect (snd >> parseAbortExpectations)
                    if interp.ExitCode = Run.ExitUnsupported then
                        skipUnsupported name (unsupportedFeature interp)
                    else
                        let compiledAborted = compiledExit <> 0 && abortPinsHold compiledOut pins
                        let interpAborted = interp.ExitCode <> 0 && abortPinsHold interp.Stderr pins
                        if compiledAborted && interpAborted then pass name "both abort with pinned message"
                        elif not compiledAborted then fail name "compiled side did not abort as expected"
                        else
                            fail name (sprintf "interp did not abort with pinned message (exit %d): %s"
                                           interp.ExitCode (firstLine interp.Stderr))
                | Ok interp ->
                    let expected = files |> List.collect (snd >> parseExpectedValues)
                    judgeRun name expected compiledExit compiledOut interp

        // THE TRANSPORT CHECKS (lead ruling L27), once per run of this block.
        // (1) A deliberately FOREIGN table: program B run under program A's
        //     plans must fail the transport check, naming A's map.
        // (2) A session cell evaluated after another program was lowered in
        //     the same flow gives its values and no error: the foreign table
        //     is ignored (the memo is off for that run), never refused.
        let foreignSrc = "type I = Idx<4>\nlet r1: Array<Int64 like I> = [1, 2, 3, 4]\nlet gforeign = method_for(r1) <@> lambda(v) -> v * 3\nfunction f(i: Nat<I>) -> Int64 = gforeign(i)\nlet a = f(1)\n"
        let ownSrc = "type I = Idx<4>\nlet r1: Array<Int64 like I> = [5, 6, 7, 8]\nlet gown = method_for(r1) <@> lambda(v) -> v * 2\nfunction f(i: Nat<I>) -> Int64 = gown(i)\nlet b = f(2)\n"
        (let name = "plan transport: a deliberately foreign plan table fails the transport check"
         let lowerWithPlans (src: string) = Blade.Runtime.runOnLargeStack (fun () -> (Blade.Lowering.lower src, Blade.OptimizePlans.plans ()))
         match lowerWithPlans foreignSrc, lowerWithPlans ownSrc with
         | (Ok _, foreignPlans), (Ok own, _) ->
             (match runInterpTimed foreignPlans own name with
              | Error problem when problem.Contains "gforeign" -> pass name problem
              | Error other -> fail name ("the check fired without naming the foreign map: " + other)
              | Ok r -> fail name ("the interpreter ran under a foreign plan table and the check did not fire: " + firstLine r.Stdout))
         | _ -> fail name "the two probe programs did not lower")
        (let name = "plan transport: a session cell evaluated after another program's lowering gives its values"
         let cell = "type I = Idx<4>\nlet r1: Array<Int64 like I> = [5, 6, 7, 8]\nlet gs = method_for(r1) <@> lambda(v) -> v * 2\nfunction f(i: Nat<I>) -> Int64 = gs(i)\nlet b = f(2)\n"
         Blade.Runtime.runOnLargeStack (fun () ->
             match Blade.Interp.Repl.lowerSession None false cell with
             | Error e -> fail name ("the cell did not lower: " + e)
             | Ok lowered ->
                 // another program lowered in the SAME flow: its plans replace the cell's
                 Blade.Lowering.lower foreignSrc |> ignore
                 match Blade.Interp.Repl.evalSession lowered "session" with
                 | Blade.Interp.Repl.InterpDone r when r.ExitCode = 0 && r.Stdout.Contains "b = 14" && r.IgnoredPlanTable.IsSome ->
                     pass name $"b = 14; the foreign table was ignored ({r.IgnoredPlanTable.Value})"
                 | Blade.Interp.Repl.InterpDone r ->
                     let ignored = defaultArg r.IgnoredPlanTable "none"
                     fail name $"exit {r.ExitCode}, ignored table {ignored}: {firstLine (r.Stdout + r.Stderr)}"
                 | Blade.Interp.Repl.InterpFellShort why -> fail name why))
        let multiCats = Set.ofList (multiFileCategories ())
        let bitsPrior = System.Environment.GetEnvironmentVariable "BLADE_PRINT_BITS"
        for cat in categories do
            printSubHeader ($"category: {cat}")
            System.Environment.SetEnvironmentVariable("BLADE_PRINT_BITS", ((if List.contains cat printBitsCategories then "1" else bitsPrior): string | null))
            if multiCats.Contains cat then
                let tests = multiFileCategory cat |> Array.ofList
                let compiledSide = runAhead tests prepareMultiFile
                for idx in 0 .. tests.Length - 1 do
                    let (name, files) = tests[idx]
                    judgeMultiFile name files (compiledSide idx)
            else
            // Every test in a reject-only category is a compile-reject probe,
            // even without the "(rejects)" name marker (see rejectOnlyCategories).
            let catRejectOnly = rejectOnlyCategories.Contains cat
            let tests =
                let ts = sliceTests slice cat
                (if catRejectOnly then asRejectProbes ts else ts) |> Array.ofList
            // ONE locked, large-stack pipeline pass -> IRProgram + compiled run,
            // prepared up to interpJobs () tests ahead of the one being judged.
            let compiledSide =
                runAhead tests (fun (name, source) ->
                    let watch = System.Diagnostics.Stopwatch.StartNew ()
                    let r = runFullTest name source tmpRoot true
                    Timings.recordTest name watch.Elapsed.TotalSeconds
                    r)
            for idx in 0 .. tests.Length - 1 do
                let (name, source) = tests[idx]
                let result = compiledSide idx

                if isRejectProbe result || catRejectOnly then
                    // Compile-reject probe. The verdict is the MAIN SUITE's, via
                    // Runner.classifyWithDetailAs, so this gate cannot be more
                    // permissive than the suite that owns the rule: the probe has
                    // to be refused at the stage it pins (// REJECT-AT:), for the
                    // reason it pins (// ERROR:), and a SKIP is not a pass.
                    // `catRejectOnly` forces the reject arm on for the two
                    // negative corpora whose names carry no "(rejects)" marker.
                    // The interpreter genuinely has nothing to run on a refused
                    // program, so agreement is trivial and there is nothing else
                    // for this branch to check — but "was it refused, and why"
                    // still has to be checked, and by one definition only.
                    if not (hasRejectReasonPins result) then
                        unpinnedRejects <- unpinnedRejects + 1
                    match classifyWithDetailAs catRejectOnly result with
                    | (Pass, detail) -> pass name detail
                    | (Skip, detail) -> skip name detail
                    | (Fail, detail) -> fail name detail

                elif isAbortProbe result then
                    match result.IRResult with
                    | Error e -> fail name ($"abort probe failed front-end: {e}")
                    | Ok program ->
                        match runInterpTimedRec result.LoweredPlans program name with
                        | Error e -> fail name e
                        | Ok interp ->
                            if interp.ExitCode = Run.ExitUnsupported then
                                skipUnsupported name (unsupportedFeature interp)
                            else
                                let compiledAborted = isExpectedAbort result
                                let interpAborted =
                                    interp.ExitCode <> 0
                                    && abortPinsHold interp.Stderr result.AbortExpectation
                                if compiledAborted && interpAborted then
                                    pass name "both abort with pinned message"
                                elif not compiledAborted then
                                    fail name "compiled side did not abort as expected"
                                else
                                    fail name (sprintf "interp did not abort with pinned message (exit %d): %s"
                                                   interp.ExitCode (firstLine interp.Stderr))

                else
                    // Normal value test.
                    match result.RunResult with
                    | Error e when Blade.Tests.Runner.isSkipNote e -> skip name e            // toolchain/GPU unavailable
                    | Error e ->
                        // No compiled reference, so nothing can be diffed. Both
                        // reasons are FAILURES, and for the same reason the main
                        // suite fails them: this test is not marked "(rejects)"
                        // and is not in a rejectOnlyCategory, so the compiler
                        // accepting it is part of what it asserts.
                        match result.IRResult with
                        | Error _ ->
                            // Per-TEST unmarked reject. The compiled FRONT-END
                            // refused a test whose name carries no "(rejects)"
                            // marker (the M4 audit flagged ~13 such index-types/
                            // sql negatives; they have since been re-marked and
                            // are caught by the branch above).
                            //
                            // This used to be scored PASS whenever the test
                            // carried no EXPECT pins — "the interpreter never got
                            // input, so it trivially agrees with the rejection".
                            // The premise is true and the conclusion is still
                            // wrong: a differential gate that awards a pass for a
                            // program neither side ran is reporting agreement it
                            // never observed, and it turns a front-end regression
                            // into a HIGHER pass count. (The variant with EXPECT
                            // pins was a distinct skip, which had the strictness
                            // backwards: the test asserting MORE got the softer
                            // verdict.) Both are failures now, matching
                            // Runner.classifyWithDetail, whose non-probe path
                            // fails any test with IRResult = Error.
                            //
                            // The two legitimate resolutions are both a human's
                            // to make: mark the test "(rejects)" (and pin the
                            // reason) if the refusal is correct, or fix whatever
                            // regressed. Neither is something this gate can infer.
                            fail name
                                ($"compiled front-end rejected an UNMARKED test -- mark it '(rejects)' or fix it: {(firstLine e)}")
                        | Ok _ -> fail name ($"compiled side failed: {e}")
                    | Ok (compiledExit, compiledOut) ->
                        match result.IRResult with
                        | Error e -> fail name ($"front-end rejected (unexpected): {e}")
                        | Ok program ->
                            match runInterpTimedRec result.LoweredPlans program name with
                            | Error e -> fail name e
                            | Ok interp -> judgeRun name (parseExpectedValues source) compiledExit compiledOut interp
        System.Environment.SetEnvironmentVariable("BLADE_PRINT_BITS", bitsPrior)

        // ------------------------------------------------------------------
        // Provider-read wiring verification (M6). There are NO netcdf/zarr CORPUS
        // categories (Corpus.category has none — the provider tests live in the
        // separate runNetcdfTests / runZarrTests blocks with in-process .blade
        // sources), so the category loop above can never reach a provider read.
        // This hermetic block drives Run.fs's materializeProviderRead end to end
        // and byte-diffs it against the compiled binary: it writes a Zarr store
        // (pure std C++17 — no external lib) holding a dense f64 (rank-2) + f32 +
        // i64 variable and reads+prints all three, exercising the three store
        // arms (SFloat from f64, SFloat from widened f32, SInt from i64) and the
        // Print narrow-back-to-declared-width coercion.
        //
        // An ABSOLUTE store path is baked into the source so both the compiled
        // binary (cwd = exe dir) and the interpreter (cwd = compiler process)
        // resolve the SAME file — proving the read itself free of the cwd
        // asymmetry. The RELATIVE two-copy scheme a corpus test would need staged
        // (compiler-cwd copy for the interpreter + exe-dir copy for the binary)
        // is documented in Run.fs's materializeProviderRead header; wiring a
        // provider corpus category into this gate is a Corpus.fs + fixture-staging
        // follow-up, out of scope for this verification-first wave.
        (let provName = "provider-reads: zarr dense f64/f32/i64 (M6 wiring)"
         printSubHeader "category: provider-reads (zarr hermetic, M6)"
         try
            Blade.ProviderStatics.install ()   // idempotent; ensure the registry is populated
            let provDir = Path.Combine(tmpRoot, "prov")
            Directory.CreateDirectory provDir |> ignore
            CodeGen.deployRuntimeHeaders provDir
            let storePath = Path.Combine(provDir, "store").Replace("\\", "/")
            (try Directory.Delete(storePath, true) with _ -> ())
            let aData = [| for i in 1 .. 12 -> float i * 0.5 |]
            let vars : Blade.ZarrProvider.ZarrWrite.WriteVar list =
                [ { Name = "A"; DimNames = Some ["x"; "y"]; Shape = [3L; 4L]; Chunks = [2L; 2L]
                    FillValue = Blade.ZarrProvider.FillFloat 0.0
                    Data = Blade.ZarrProvider.ZarrWrite.WF64 aData; OmitChunks = []; Blade = None }
                  { Name = "F"; DimNames = Some ["x"]; Shape = [3L]; Chunks = [3L]
                    FillValue = Blade.ZarrProvider.FillFloat 0.0
                    Data = Blade.ZarrProvider.ZarrWrite.WF32 [| 1.5f; 2.5f; 3.5f |]; OmitChunks = []; Blade = None }
                  { Name = "N"; DimNames = Some ["x"]; Shape = [3L]; Chunks = [3L]
                    FillValue = Blade.ZarrProvider.FillInt 0L
                    Data = Blade.ZarrProvider.ZarrWrite.WI64 [| 10L; 20L; 30L |]; OmitChunks = []; Blade = None } ]
            Blade.ZarrProvider.ZarrWrite.writeStoreV2 storePath vars
            let src =
                $"import zarr as z\nlet sample = z.load(\"{storePath}\")\nlet A = sample.vars.A |> z.read\nlet F = sample.vars.F |> z.read\nlet N = sample.vars.N |> z.read\n"
            match Blade.Lowering.lower src with
            | Error e -> fail provName ($"lower failed: {e}")
            | Ok ir ->
                // lowered in THIS flow: its plans are the current ones
                let provPlans = Blade.OptimizePlans.plans ()
                let (cpp, _) = CodeGen.genSelfContainedProgramFromIR ir "interp_prov_verify"
                let cppFile = Path.Combine(provDir, "interp_prov_verify.cpp")
                File.WriteAllText(cppFile, cpp)
                match compileCpp cppFile provDir with
                | Error e when BuildFailure.isSkip e -> skip provName ($"compile skipped: {e}")
                | Error e -> fail provName ($"compile failed: {e}")
                | Ok exe ->
                    match runExecutable exe with
                    | Error e -> fail provName ($"compiled run failed: {e}")
                    | Ok (code, compiledOut) when code <> 0 ->
                        fail provName ($"compiled binary exited {code}: {(firstLine compiledOut)}")
                    | Ok (_, compiledOut) ->
                        match runInterpTimed provPlans ir "interp_prov_verify" with
                        | Error e -> fail provName e
                        | Ok interp when interp.ExitCode <> 0 ->
                            fail provName ($"interp exited {interp.ExitCode} (compiled 0): {(firstLine interp.Stderr)}")
                        | Ok interp ->
                            let mine = normalize interp.Stdout
                            let theirs = normalize compiledOut
                            if mine = theirs && mine.Contains "A = [" && mine.Contains "F = [" && mine.Contains "N = [" then
                                pass provName "interp read == compiled read (byte-identical: f64 rank-2 + f32 + i64)"
                            else
                                fail provName "stdout diverges from compiled binary"
                                printfn "    interp:   %s" (mine.Split('\n') |> Array.truncate 4 |> String.concat " | ")
                                printfn "    compiled: %s" (theirs.Split('\n') |> Array.truncate 4 |> String.concat " | ")
         with ex -> fail provName ($"exception: {ex.Message}"))

        if unsupported > 0 then
            printfn ""
            printfn "  SKIP-UNSUPPORTED: %d test(s) not yet evaluated/printed by the interpreter" unsupported
        if unpinnedRejects > 0 then
            printfn "  UNPINNED REJECTS: %d reject-probe(s) lack // ERROR: pins -- refused, but the REASON is unverified"
                unpinnedRejects

        // Interp-cost visibility: report any test whose interpreter walk took
        // over 5s (count + the worst 5), so a slow M2/M5 category is surfaced
        // before it becomes a gate-wide bottleneck. Silent when nothing is slow.
        let slowThreshold = 5.0
        let slow =
            interpTimes
            |> Seq.filter (fun (_, t, _, _) -> t > slowThreshold)
            |> Seq.sortByDescending (fun (_, t, _, _) -> t)
            |> Seq.toList
        if not (List.isEmpty slow) then
            printfn ""
            printfn "  SLOW INTERP (>%.0fs): %d test(s)   [heap = live managed heap ON ENTRY; gen2 = full GCs during the walk]" slowThreshold (List.length slow)
            slow
            |> List.truncate 5
            |> List.iter (fun (n, t, heapMb, gen2) ->
                printfn "    %7.2fs  heap %6.0f MB  gen2 %3d  %s" t heapMb gen2 n)
        printFooter blockName
            [ $"{passed} passed"
              $"{failed} failed"
              $"{unsupported} skip-unsupported"
              $"{skipped} skipped" ]
        // The per-process scratch root would otherwise pile up, one per run.
        (try Directory.Delete(tmpRoot, true) with _ -> ())
        // SKIP-UNSUPPORTED folds into the roll-up's Skipped bucket (it is not a
        // failure) but is surfaced distinctly in the footer/summary lines above.
        { Block = blockName
          Passed = passed
          Failed = failed
          Skipped = skipped + unsupported
          FailedNames = failedNames }

/// The gate over whole directories (`blade test interp`).
let runInterpDiffTests (categories: string list) : BlockResult =
    runInterpDiffTestsOver EveryFile categories

/// The gate over the smoke sample (`blade test integration`): the single-file
/// directories of the slice.
let runInterpDiffSample () : BlockResult =
    let multi = Set.ofList (multiFileCategories ())
    runInterpDiffTestsOver SmokeFiles (currentSlice () |> List.filter (multi.Contains >> not))

/// The step budget of one `PinWalks` walk. A program that needs more is left to
/// `blade test interp`, and counted.
let private pinWalkSteps = 2_000_000L

/// The corpus run's programs, interpreted in the same pass and held to their own
/// `// EXPECT:` / `// ABORT:` pins (`blade test integration`). `Walk` is the
/// corpus run's per-test hook (Runner.runTestCategoryWith): it takes the program
/// that run lowered, so the whole corpus reaches the interpreter for the price
/// of the walks alone, which run on the corpus run's own workers. It cannot see
/// what the byte comparison of `blade test interp` can: a difference the pins do
/// not spell (an unpinned binding, a digit past the pins' 1e-9). A program the
/// corpus run fails is that run's failure and is not judged again here.
type PinWalks () =
    let expectedUnsupported = Map.ofList interpExpectedUnsupported
    let excluded = lazy (interpExcluded |> List.collect (fst >> category) |> List.map fst |> Set.ofList)
    // (the test, the seconds of its walk, its verdict: the failure, or was it judged)
    let walks = System.Collections.Concurrent.ConcurrentBag<struct (string * float * Result<string, string>)>()
    let judge (name: string) pins abortPins plans (program: IRProgram) : Result<string, string> =
        let limits = { Blade.Interp.Value.defaultLimits with MaxSteps = pinWalkSteps }
        let r = withLoweredPlans plans (fun () -> Run.runProgram program name limits)
        match planTransportProblem r with
        | Some problem -> Error problem
        | None when r.StepBudgetExceeded -> Ok "over budget"
        | None when r.ExitCode = Run.ExitUnsupported ->
            let feature = unsupportedFeature r
            (match expectedUnsupported.TryFind name with
             | Some prefix when feature.StartsWith prefix -> Ok "unsupported"
             | _ -> Error ($"interp-unsupported: {feature}"))
        | None when name.EndsWith "(aborts)" ->
            if expectedAbort abortPins r.ExitCode r.Stderr then Ok "held"
            else Error (sprintf "interp did not abort with pinned message (exit %d): %s" r.ExitCode (firstLine r.Stderr))
        | None when r.ExitCode <> 0 -> Error ($"interp exited {r.ExitCode}: {firstLine r.Stderr}")
        | None ->
            checkExpectedValues pins r.Stdout
            |> Result.map (fun () -> "held")
            |> Result.mapError (String.concat "; ")
    let walk name pins abortPins plans program =
        let watch = System.Diagnostics.Stopwatch.StartNew ()
        let verdict =
            try Blade.Runtime.runOnLargeStack (fun () -> judge name pins abortPins plans program)
            with ex when not (Blade.Failure.mustSurface ex) -> Error ($"the walk raised: {ex.Message}")
        walks.Add (struct (name, watch.Elapsed.TotalSeconds, verdict))
    member _.Walk (source: string) (result: FullTestResult) : unit =
        match result.IRResult with
        | Ok program when not (isRejectProbe result || excluded.Value.Contains result.TestName) && classify result <> Fail ->
            walk result.TestName (parseExpectedValues source) result.AbortExpectation result.LoweredPlans program
        | _ -> ()
    /// Called in the flow in which the multi-file runner lowered the whole program.
    member _.WalkModule name pins abortPins program =
        walk name pins abortPins (Blade.OptimizePlans.plans ()) program
    member internal _.Verdicts = walks.ToArray () |> Array.map (fun (struct (_, _, r)) -> r)
    /// The block of every walk made so far.
    member private _.Summary blockName (eligible: string list option) : BlockResult =
        printHeader blockName
        let executed = walks.ToArray ()
        let missing =
            match eligible with
            | None -> [||]
            | Some names ->
                let seen = executed |> Array.map (fun (struct (name, _, _)) -> name) |> Set.ofArray
                [| for name in names do
                       if not (seen.Contains name) then yield struct (name, 0.0, Error "no interpreter walk for this pinned group") |]
        let all = Array.append executed missing |> Array.sortBy (fun (struct (name, _, _)) -> name)
        let count (v: string) = all |> Array.sumBy (fun (struct (_, _, r)) -> if r = Ok v then 1 else 0)
        let failures = all |> Array.choose (fun (struct (name, _, r)) -> match r with Error e -> Some (name, e) | Ok _ -> None)
        for (name, e) in failures do resultLine Fail name e
        let seconds = all |> Array.sumBy (fun (struct (_, t, _)) -> t)
        printfn "  %d walk(s), %.1f s summed; %d over the %d-step budget (left to `blade test interp`)" all.Length seconds (count "over budget") pinWalkSteps
        let skipped = count "over budget" + count "unsupported"
        let held = count "held"
        match eligible with
        | Some names ->
            printfn "  %d eligible, %d executed, %d declined, %d failed" names.Length executed.Length skipped failures.Length
        | None -> ()
        printFooter blockName [ $"{held} passed"; $"{failures.Length} failed"; $"{skipped} skipped" ]
        { Block = blockName; Passed = held; Failed = failures.Length; Skipped = skipped; FailedNames = failures |> Array.map fst |> List.ofArray }
    member this.Report () = this.Summary "Interp Pins" None
    member this.ReportModules names = this.Summary "Interp Module Pins" (Some names)
