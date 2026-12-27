module Blade.Tests.TestHarness

// ============================================================================
// Shared test-harness output helpers.
//
// Centralizes the banner/divider formatting that every test block prints, so
// the suite has ONE header style and ONE footer style. Previously each block
// hand-rolled its own dividers (70-char rules, stray 41-char rules, bare
// `=== Title ===` lines) and its own footer phrasing (`Tests:` vs `TESTS:`
// vs `COVERAGE:` vs `TYPE:`), which made the combined run output look like it
// came from several different tools.
//
// Design: format is uniform; the METRIC each block reports is not forced into
// one mold. A block hands `printFooter` its already-formatted metric parts
// (e.g. ["32/32 passed"] or ["0 failure(s)"] or ["PASS"]); the helper supplies
// the consistent label, divider, and spacing around them. This preserves each
// block's native accounting (failures-only for the C++ blocks, passed/failed
// for the F# unit blocks, a verdict for differential) while unifying the look.
//
// This module is compiled before the Test_*.fs modules and Main.fs, so both
// the standalone `blade test <name>` paths and the full-suite runner share it.
// ============================================================================

/// Width of the major divider rule. One constant so headers and footers agree.
let ruleWidth = 70

/// A job-count knob's value: n >= 1 as written, the processor count when it is
/// unset or malformed.
let jobsOf (knob: Blade.Knobs.Knob) : int =
    match Blade.Knobs.raw knob with
    | null -> max 1 System.Environment.ProcessorCount
    | s ->
        match System.Int32.TryParse s with
        | true, n when n >= 1 -> n
        | _ -> max 1 System.Environment.ProcessorCount

/// `Array.mapi` with at most BLADE_TEST_JOBS items in flight, started in index
/// order. For work that waits on g++ or on the program it built: under
/// `Array.Parallel` the thread pool reads such a wait as a stalled thread and
/// adds another, without limit, so a long block reached 128 compilers on 4
/// cores and ran out of memory. Each item has a thread of its own (LongRunning),
/// so no item inherits what another left in the execution context.
let mapInFlight (work: int -> 'T -> 'U) (items: 'T[]) : 'U[] =
    use slots = new System.Threading.SemaphoreSlim(jobsOf Blade.Knobs.testJobs)
    let started =
        items
        |> Array.mapi (fun i item ->
            slots.Wait ()
            System.Threading.Tasks.Task.Factory.StartNew<'U>(
                System.Func<'U>(fun () -> try work i item finally slots.Release () |> ignore),
                System.Threading.Tasks.TaskCreationOptions.LongRunning))
    System.Threading.Tasks.Task.WhenAll(started).GetAwaiter().GetResult()

/// Version string is injected by Main at startup (the test modules don't own
/// it). Defaults to empty; Main sets it once before any block runs.
let mutable version : string = ""

// ============================================================================
// Timings (docs/plans/plan-test-tiers.md, P0)
// ============================================================================
//
// The harness printed no wall time, so where a run spent its time had to be
// reverse-engineered from an outer script's timestamps. This records it:
//
//   - SECTIONS. Every `printHeader` call marks the start of a section; a
//     section ends where the next one starts. Blocks run in sequence, so the
//     sections partition the run. No block had to change to be timed.
//   - TESTS. A block may record a test's own wall time (the corpus runner
//     does). Those run in parallel, so they sum to more than the section.
//   - PHASES. Seconds summed over every front-end pass a block reports, plus
//     Build.CompileStats' g++ / executable-cache / program-run counters.
//
// `report` prints the table after the run and, given a path, writes all of it
// as JSON (`blade test ... --timings <path>`). Reporting only: nothing here
// feeds a verdict.
module Timings =
    let private clock = System.Diagnostics.Stopwatch.StartNew ()
    let private gate = obj ()
    let private sections = System.Collections.Generic.List<string * System.TimeSpan> ()
    let private tests = System.Collections.Generic.List<string * string * float> ()
    let mutable private frontEndPasses = 0
    let mutable private frontEndTicks = 0L

    let markSection (title: string) : unit =
        lock gate (fun () -> sections.Add((title, clock.Elapsed)))

    /// One test's wall time, filed under the section open when it finished.
    let recordTest (name: string) (seconds: float) : unit =
        lock gate (fun () ->
            let section = if sections.Count = 0 then "" else fst (sections[sections.Count - 1])
            tests.Add((section, name, seconds)))

    /// One front-end pass (parse through C++ generation) took `elapsed`.
    let recordFrontEnd (elapsed: System.TimeSpan) : unit =
        lock gate (fun () ->
            frontEndPasses <- frontEndPasses + 1
            frontEndTicks <- frontEndTicks + elapsed.Ticks)

    let private inv = System.Globalization.CultureInfo.InvariantCulture

    let private jsonString (s: string) : string =
        let sb = System.Text.StringBuilder()
        sb.Append('"') |> ignore
        for c in s do
            match c with
            | '"' -> sb.Append("\\\"") |> ignore
            | '\\' -> sb.Append("\\\\") |> ignore
            | c when c < ' ' -> sb.Append("\\u").Append((int c).ToString("x4")) |> ignore
            | c -> sb.Append(c) |> ignore
        sb.Append('"').ToString()

    let private num (x: float) : string = x.ToString("0.000", inv)

    /// Print the timing table; write the JSON record when `jsonPath` is given.
    /// Sections shorter than a second are folded into one line of the table
    /// (the JSON lists every one).
    let report (jsonPath: string option) : unit =
        let total = clock.Elapsed
        let (marks, testRows, fePasses, feSeconds) =
            lock gate (fun () ->
                (sections.ToArray(), tests.ToArray(), frontEndPasses,
                 System.TimeSpan.FromTicks(frontEndTicks).TotalSeconds))
        let spans =
            marks
            |> Array.mapi (fun i (title, start) ->
                let stop = if i + 1 < marks.Length then snd (marks[i + 1]) else total
                (title, start.TotalSeconds, (stop - start).TotalSeconds))
        let (hits, gppRuns, gppSeconds, runs, runSeconds) = Blade.Build.CompileStats.snapshot ()
        let rule = String.replicate ruleWidth "="
        printfn "\n%s" rule
        printfn "  Timings (wall seconds)"
        printfn "%s\n" rule
        let shown = spans |> Array.filter (fun (_, _, d) -> d >= 1.0)
        let width = if shown.Length = 0 then 0 else shown |> Array.map (fun (t, _, _) -> t.Length) |> Array.max
        for (title, _, d) in shown do
            printfn "  %s  %9s" (title.PadRight width) (num d)
        let small = spans |> Array.filter (fun (_, _, d) -> d < 1.0)
        if small.Length > 0 then
            printfn "  (%d section(s) under one second: %s in all)" small.Length (num (small |> Array.sumBy (fun (_, _, d) -> d)))
        printfn "%s" (String.replicate ruleWidth "-")
        printfn "  Run: %s s" (num total.TotalSeconds)
        if gppRuns + hits + runs + fePasses > 0 then
            printfn "  g++: %d compile(s), %s s summed; executable cache: %d hit(s)" gppRuns (num gppSeconds) hits
            printfn "  Programs run: %d, %s s summed; front-end passes: %d, %s s summed" runs (num runSeconds) fePasses (num feSeconds)
        let (pchUses, pchBuilds, pchBuildSeconds, pchRetries) = Blade.Build.CompileStats.pchSnapshot ()
        if pchUses + pchBuilds + pchRetries > 0 then
            printfn "  Precompiled prelude: used by %d compile(s); %d built, %s s; %d compile(s) re-run without it"
                pchUses pchBuilds (num pchBuildSeconds) pchRetries
        match jsonPath with
        | None -> ()
        | Some path ->
            try
                let sb = System.Text.StringBuilder()
                sb.Append("{\n  \"version\": 1,\n") |> ignore
                sb.Append("  \"total_seconds\": ").Append(num total.TotalSeconds).Append(",\n") |> ignore
                sb.Append("  \"compile\": { \"gpp_runs\": ").Append(gppRuns)
                  .Append(", \"gpp_seconds\": ").Append(num gppSeconds)
                  .Append(", \"cache_hits\": ").Append(hits)
                  .Append(", \"program_runs\": ").Append(runs)
                  .Append(", \"program_seconds\": ").Append(num runSeconds)
                  .Append(", \"front_end_passes\": ").Append(fePasses)
                  .Append(", \"front_end_seconds\": ").Append(num feSeconds)
                  .Append(", \"pch_uses\": ").Append(pchUses)
                  .Append(", \"pch_builds\": ").Append(pchBuilds)
                  .Append(", \"pch_build_seconds\": ").Append(num pchBuildSeconds)
                  .Append(", \"pch_retries\": ").Append(pchRetries).Append(" },\n") |> ignore
                sb.Append("  \"sections\": [") |> ignore
                spans |> Array.iteri (fun i (title, start, d) ->
                    sb.Append(if i = 0 then "\n" else ",\n")
                      .Append("    { \"title\": ").Append(jsonString title)
                      .Append(", \"start\": ").Append(num start)
                      .Append(", \"seconds\": ").Append(num d).Append(" }") |> ignore)
                sb.Append("\n  ],\n  \"tests\": [") |> ignore
                testRows |> Array.iteri (fun i (section, name, d) ->
                    sb.Append(if i = 0 then "\n" else ",\n")
                      .Append("    { \"section\": ").Append(jsonString section)
                      .Append(", \"name\": ").Append(jsonString name)
                      .Append(", \"seconds\": ").Append(num d).Append(" }") |> ignore)
                sb.Append("\n  ]\n}\n") |> ignore
                System.IO.File.WriteAllText(path, sb.ToString())
                printfn "  Timings written to %s" path
            with ex ->
                eprintfn "test: could not write the timings file %s: %s" path ex.Message

/// The skips of a block that reports each one as a printed line instead of a
/// case of its own (the provider blocks, whose cases are inline code): `skipf`
/// prints the line and counts it, `take` reads the count and starts the next
/// block's at zero. A skip printed and not counted made a run without its
/// toolchain read as a full pass.
module SkipLines =
    let private count = ref 0
    let skipf (format: Printf.StringFormat<'a, unit>) : 'a =
        Printf.kprintf (fun line ->
            System.Threading.Interlocked.Increment count |> ignore
            printfn "%s" line) format
    let take () : int = System.Threading.Interlocked.Exchange(count, 0)

/// Major section header: blank line, full rule, indented title (+ version if
/// set), full rule, blank line. This is the canonical block header.
let printHeader (title: string) =
    Timings.markSection title
    let rule = String.replicate ruleWidth "="
    printfn "\n%s" rule
    if version <> "" then printfn "  %s (v%s)" title version
    else printfn "  %s" title
    printfn "%s\n" rule

/// Minor sub-header used within a block for an individual named case.
let printSubHeader (title: string) =
    printfn "\n--- %s ---\n" title

/// Locate `name = [...]` in a program's stdout and parse its values as a
/// FLAT float array, accepting BOTH printer shapes: the flat run
/// (`x = [1, 2, 3, 4]` -- rank 1, rank 3, wreath pools) and the nested
/// rank-2 form (`x = [[1, 2], [3, 4]]` -- genPrintNested2, every rank-2
/// array since 7ac4d3a, packed groups included). Interior brackets carry
/// only row boundaries, so dropping them yields the row-major / canonical-
/// pool-order value sequence either way, which is exactly what the e2e
/// blocks compare against their oracles.
///
/// This exists because the provider gates used to inline
/// `inner.Split(',') |> Array.map Double.Parse` at each site: correct for a
/// flat line, but against a nested one the first token is `[0`, so the
/// whole test died in Double.Parse ("The input string '[0' was not in a
/// correct format") without comparing a single value. Six zarr e2e tests
/// rotted that way when the rank-2 printer went nested. One shared parser,
/// shape-tolerant like the corpus validator's ExpectedArray2D, so a future
/// printer-shape change cannot take the gates down again.
///
/// Returns None when no such line exists or any token fails to parse --
/// callers report both as the check's failure detail.
let tryParsePrintedFloats (name: string) (stdout: string) : float[] option =
    let prefix = name + " = ["
    stdout.Split('\n')
    |> Array.tryPick (fun l ->
        let l = l.Trim()
        if l.StartsWith prefix && l.EndsWith "]" then
            let inner = l.Substring(prefix.Length, l.Length - prefix.Length - 1)
            let toks =
                inner.Replace("[", "").Replace("]", "").Split(',')
                |> Array.map (_.Trim())
                |> Array.filter (fun s -> s <> "")
            let parsed =
                toks |> Array.map (fun s ->
                    match System.Double.TryParse(s, System.Globalization.NumberStyles.Float,
                                                 System.Globalization.CultureInfo.InvariantCulture) with
                    | true, v -> Some v
                    | _ -> None)
            if parsed |> Array.forall Option.isSome
            then Some (parsed |> Array.map Option.get)
            else None
        else None)

/// Standardized block footer. `label` names the block; `parts` are the block's
/// own pre-formatted metric strings, joined with ", ". Renders as:
///
///     <rule>
///     <label>: <part1>, <part2>
///
/// Examples:
///   printFooter "Alloc Layout"    ["32/32 passed"]
///   printFooter "CUDA Kernel"     ["0 failure(s)"]
///   printFooter "OpenMP Coverage" ["0 error(s)"; "0 warning(s)"]
///   printFooter "Differential Symmetry" ["PASS"]
let printFooter (label: string) (parts: string list) =
    let rule = String.replicate ruleWidth "-"
    printfn "%s" rule
    printfn "%s: %s" label (String.concat ", " parts)

/// The summary of a block that is a whole `blade test <key>` of its own: the
/// footer, then the TOTAL line every other run ends with.
let printStandaloneFooter (blockName: string) (passed: int) (failed: int) (skipped: int) =
    printFooter blockName [ $"{passed} passed"; $"{failed} failed"; $"{skipped} skipped" ]
    let skipNote = if skipped > 0 then $", {skipped} skipped" else ""
    printfn "  TOTAL: %d passed, %d failed%s" passed failed skipNote

// ============================================================================
// Per-test result lines
// ============================================================================
//
// Every per-test line, in every block, has the same shape:
//
//     [PASS]: <name>
//     [PASS]: <name> -- <detail>
//     [FAIL]: <name> -- <detail>
//     [SKIP]: <name> -- <detail>
//
// The detail is block-dependent (a stage list, a cardinality, an error
// message); it is omitted entirely when empty, so a plain pass is just
// "[PASS]: name". Passing and skipped lines are one-liners (#3), and
// `resultLine` is what makes them so (`lineDetail`): a block may hand it a
// child program's whole output as the detail, which a FAILURE prints in full
// and a pass cuts to the head of one line.

/// Outcome of a single test. Skip is distinct from pass/fail so the grand
/// total can report it separately (toolchain/GPU unavailable, etc.).
type Outcome =
    | Pass
    | Fail
    | Skip

/// The most characters of a detail a passing or skipped line shows.
let passDetailWidth = 200

/// The detail as its result line prints it. A failure keeps every character:
/// it is the evidence. A pass or a skip keeps one line of at most
/// `passDetailWidth` characters -- line breaks become " | " -- and says how
/// much it left out. Details that are a program's stdout, a `plan` report or
/// emitted C++ used to go out whole, which buried a run's verdicts under
/// megabytes of array dumps (one passing line was 380 KB).
let lineDetail (outcome: Outcome) (detail: string) : string =
    match outcome with
    | Fail -> detail
    | Pass | Skip ->
        let flat =
            detail.Split([| '\r'; '\n' |], System.StringSplitOptions.RemoveEmptyEntries)
            |> Array.map (_.Trim())
            |> Array.filter (fun l -> l <> "")
            |> String.concat " | "
        if flat.Length <= passDetailWidth then flat
        else $"{flat.Substring(0, passDetailWidth)} ... ({flat.Length - passDetailWidth} more characters)"

/// A fresh directory for the binaries a block builds from a deployed test
/// source, removed on disposal. Built beside the source, two runs of one
/// compiler build overwrote each other's binary: "Permission denied", or a raw
/// error that ended the whole run without a total.
type BinaryDir() =
    let dir = System.IO.Directory.CreateTempSubdirectory("blade-test-bin-").FullName
    member _.File(name: string) : string = System.IO.Path.Combine(dir, name)
    interface System.IDisposable with
        member _.Dispose() =
            try System.IO.Directory.Delete(dir, true)
            with :? System.IO.IOException | :? System.UnauthorizedAccessException -> ()

/// Render a single per-test line. `detail` "" means no trailing detail.
/// Uses " -- " (ASCII) as the separator to avoid any console-encoding risk
/// with an em-dash on Windows code pages.
let resultLine (outcome: Outcome) (name: string) (detail: string) =
    let detail = lineDetail outcome detail
    let tag = match outcome with Pass -> "PASS" | Fail -> "FAIL" | Skip -> "SKIP"
    if detail = "" then printfn "  [%s]: %s" tag name
    else printfn "  [%s]: %s -- %s" tag name detail

// ============================================================================
// Block results + grand-total report
// ============================================================================
//
// Each block returns a BlockResult instead of a bare int/bool. Main collects
// them into one list and prints a single roll-up at the very end: one line per
// block, a grand total, and the names of any failed tests. Returning structure
// (rather than mutating a shared collector) keeps this race-free under the
// parallel test runner.

type BlockResult =
    { Block: string
      Passed: int
      Failed: int
      Skipped: int
      FailedNames: string list }

// ============================================================================
// What the compiler prints about itself
// ============================================================================
//
// A line `internal: ...` on the compiler's stderr says that two of its phases
// disagree. The program may still run and print the right values, so every pin
// holds, and one such line was printed 18 times in a run that passed. The line
// is a failure here: of the test whose compile printed it (`during`, the corpus
// runners), or of the run (`strays`: any other block, an emission worker).
module InternalLines =
    let private marker = "internal:"
    let private gate = obj ()
    /// The lines of the test this flow runs; a thread the test starts inherits it.
    let private ofTest = System.Threading.AsyncLocal<ResizeArray<string> option>()
    let private strayLines = ResizeArray<string>()
    let mutable private anyStray = false

    /// stderr, line by line: an `internal:` line goes to its test, which prints it
    /// in its verdict, or to the strays; every other line passes.
    type private Watch(inner: System.IO.TextWriter) =
        inherit System.IO.TextWriter()
        // the unfinished line of each thread, so that two writers never mix
        let partial = System.Collections.Concurrent.ConcurrentDictionary<int, System.Text.StringBuilder>()
        let lineOf () = partial.GetOrAdd(System.Environment.CurrentManagedThreadId, fun _ -> System.Text.StringBuilder())
        let finish (line: string) =
            if line.StartsWith(marker, System.StringComparison.Ordinal) then
                lock gate (fun () ->
                    match ofTest.Value with
                    | Some lines -> lines.Add line
                    | None -> strayLines.Add line)
            else inner.WriteLine line
        override _.Encoding = inner.Encoding
        override _.Write(c: char) =
            let line = lineOf ()
            if c = '\n' then
                let text = line.ToString().TrimEnd '\r'
                line.Clear() |> ignore
                finish text
            else line.Append c |> ignore
        override _.Flush() =
            let line = lineOf ()
            if line.Length > 0 && not (line.ToString().StartsWith marker) then
                inner.Write(line.ToString())
                line.Clear() |> ignore
            inner.Flush()

    /// Run `f` with stderr watched.
    let watching (f: unit -> 'a) : 'a =
        let prior = System.Console.Error
        use watch = new Watch(prior)
        System.Console.SetError watch
        try f ()
        finally
            System.Console.Error.Flush()
            System.Console.SetError prior

    /// Run a test's compile: its result, and the `internal:` lines it printed.
    let during (f: unit -> 'a) : 'a * string list =
        let prior = ofTest.Value
        let lines = ResizeArray<string>()
        ofTest.Value <- Some lines
        try
            let r = f ()
            (r, lock gate (fun () -> List.ofSeq lines |> List.distinct))
        finally ofTest.Value <- prior

    /// The lines no test took, and forget them.
    let strays () : string list =
        lock gate (fun () ->
            let found = List.ofSeq strayLines
            strayLines.Clear()
            anyStray <- anyStray || not found.IsEmpty
            found)

    /// Has `strays` found any in this process? A run's exit code is 1 then.
    let reportedStrays () : bool = anyStray

/// How many failed-test names the grand-total roll-up lists before summarizing
/// the rest as a count. One constant so the cap is tunable in one place.
let failedRollUpCap = 40

/// The `internal:` lines that belong to no test, as a block of their own: one
/// failure for each distinct line. None when there are none.
let internalLinesBlock () : BlockResult option =
    match InternalLines.strays () |> List.countBy id with
    | [] -> None
    | lines ->
        let block = "Compiler stderr"
        printHeader "Compiler stderr (an `internal:` line is a failure)"
        for (line, times) in lines do
            resultLine Fail line (if times = 1 then "printed once" else $"printed {times} times")
        printFooter block [ $"{lines.Length} failed" ]
        Some { Block = block; Passed = 0; Failed = lines.Length; Skipped = 0; FailedNames = lines |> List.map fst }

/// Print the final grand-total report across all blocks.
let printGrandTotal (blocks: BlockResult list) =
    let blocks = blocks @ Option.toList (internalLinesBlock ())
    let rule = String.replicate ruleWidth "="
    printfn "\n%s" rule
    if version <> "" then printfn "  Grand Total (v%s)" version
    else printfn "  Grand Total"
    printfn "%s\n" rule
    // Per-block lines, aligned on the block name.
    let nameWidth =
        blocks |> List.map (_.Block.Length) |> (fun ls -> if ls.IsEmpty then 0 else List.max ls)
    for b in blocks do
        let skipNote = if b.Skipped > 0 then $", {b.Skipped} skipped" else ""
        printfn "  %s  %d passed, %d failed%s" (b.Block.PadRight nameWidth) b.Passed b.Failed skipNote
    let totalPassed  = blocks |> List.sumBy (_.Passed)
    let totalFailed  = blocks |> List.sumBy (_.Failed)
    let totalSkipped = blocks |> List.sumBy (_.Skipped)
    printfn "%s" (String.replicate ruleWidth "-")
    let skipTotal = if totalSkipped > 0 then $", {totalSkipped} skipped" else ""
    printfn "  TOTAL: %d passed, %d failed%s" totalPassed totalFailed skipTotal
    // Failed-test roll-up. Capped: this is an INDEX into the per-block output
    // above (every failure already printed its own "[FAIL]: ..." line with the
    // detail), not the report of record. A broad regression can fail hundreds
    // of corpus tests at once, and an unbounded list scrolls the TOTAL line —
    // the one line a reader checks — off the screen, which is exactly how a red
    // run gets misread as green. Show the first `failedRollUpCap` and say how
    // many more there are.
    let allFailed = blocks |> List.collect (fun b -> b.FailedNames |> List.map (fun n -> b.Block, n))
    if not allFailed.IsEmpty then
        printfn "\n  Failed tests:"
        for (blk, nm) in allFailed |> List.truncate failedRollUpCap do
            printfn "    [%s] %s" blk nm
        let hidden = allFailed.Length - failedRollUpCap
        if hidden > 0 then
            printfn "    ... and %d more (see the per-block [FAIL] lines above)" hidden

// ----------------------------------------------------------------------------
// OpenMP construct pins.
//
// Generated programs spell every OpenMP loop construct through the
// blade_portability.hpp macros (`BLADE_OMP_PARALLEL_FOR_COLLAPSE(2)`, ...):
// the header picks the pragma, the emitter never does. Emission-shape pins
// keep the CANONICAL construct text (`#pragma omp parallel for collapse(2)`)
// because that is what they mean; `ompConstructView` renders the emitted
// macro invocations back to it, and `hasOmpPin` is `Contains` over the raw
// text OR that view -- so a positive pin matches either spelling and a
// negative one ("must not contain `#pragma omp`") still sees every construct.
// The Path-B folds' explicit team, `BLADE_OMP_PARALLEL_NUM_THREADS(n)`,
// renders as `#pragma omp parallel num_threads(n)` the same way.
// The fp-reassoc `BLADE_OMP_SIMD_REDUCTION(spec)` accumulation form is left
// as it is: it was a macro before the routing and its pins name the macro.
// ----------------------------------------------------------------------------

let private ompMacroRx =
    System.Text.RegularExpressions.Regex(
        @"\bBLADE_OMP_(?:PARALLEL_NUM_THREADS\((?<nt>[^)]*)\)|PARALLEL_FOR_SIMD_REDUCTION\((?<red>[^)]*)\)|PARALLEL_FOR_COLLAPSE\((?<n>\d+)\)|PARALLEL_FOR_DYNAMIC_ROWS\((?<rows>[^)]*)\)|(?<wk>PARALLEL_FOR_SIMD|PARALLEL_FOR|SIMD)_WIDE\((?<w>\d+)\)|(?<k>PARALLEL_FOR_DYNAMIC|PARALLEL_FOR_SIMD|PARALLEL_FOR|SIMD)\b)")

/// The emitted text with each BLADE_OMP_* loop-construct macro replaced by
/// the `#pragma omp ...` line it expands to under OpenMP 4.0+.
let ompConstructView (cpp: string) : string =
    ompMacroRx.Replace(cpp, fun (m: System.Text.RegularExpressions.Match) ->
        let red = m.Groups["red"]
        let n = m.Groups["n"]
        let nt = m.Groups["nt"]
        if nt.Success then $"#pragma omp parallel num_threads({nt.Value})"
        elif red.Success then $"#pragma omp parallel for simd reduction({red.Value})"
        elif n.Success then $"#pragma omp parallel for collapse({n.Value})"
        // the 512-bit forms (blade_portability.hpp), as an AVX512-BF16 target expands them
        elif m.Groups["wk"].Success then
            (if m.Groups["wk"].Value = "SIMD" then "#pragma omp simd" else "#pragma omp parallel for simd") + " simdlen(" + m.Groups["w"].Value + ")"
        // (the run of rows a claim takes is a header function of the row count)
        elif m.Groups["rows"].Success then "#pragma omp parallel for schedule(dynamic)"
        else
            match m.Groups["k"].Value with
            | "PARALLEL_FOR_DYNAMIC" -> "#pragma omp parallel for schedule(dynamic)"
            | "PARALLEL_FOR_SIMD" -> "#pragma omp parallel for simd"
            | "PARALLEL_FOR" -> "#pragma omp parallel for"
            | _ -> "#pragma omp simd")

/// Emit with every function of the program WRITTEN, the uncalled ones included
/// (CodeGenState.setKeepUncalled). For a block that reads the text of a
/// function: the generic copy its calls left for a specialization, the lifted
/// kernel its nest inlined. Without it the assembler leaves those out
/// (CodeGen.settleCallables; its own checks are Test_Functions').
let withUncalled (emit: unit -> 'a) : 'a =
    Blade.CodeGen.setKeepUncalled true
    try emit () finally Blade.CodeGen.setKeepUncalled false

/// `cpp` carries `pin`, in its own spelling or in the construct view.
let hasOmpPin (cpp: string) (pin: string) : bool =
    cpp.Contains pin || (ompConstructView cpp).Contains pin
