// The OPTIMIZER DIFFERENTIAL: every corpus program with every gate of the
// semantic-equivalence layer OFF (src/Optimize.fs `optimizerGates`) against
// the same program with every gate ON, printed output compared.
//
// Why a lane of its own. The optimizer runs in Lowering, BEFORE the split
// into the C++ emitter and the interpreter (charter rule 2, "twin-safe"), so
// both evaluators consume one optimized tree: a pass that changes a value
// makes both lanes print the same wrong answer, and `test interp` /
// `diff-oracle` stay green. The only reference that can see such a bug is
// the program with the pass switched off -- which is what the gates exist
// for (charter rule 3). Two CSE miscompiles (a merge across a call that
// mutates the array, and a `%A` identity key that merged `b * 0.1` with
// `b * 0.10000000001`) shipped exactly this way.
//
// Why this design is cheap. An optimization that does not fire leaves the
// emitted C++ byte-identical, and the same C++ compiled by the same g++ with
// the same flags prints the same thing. The lane EMITS each program twice
// in-process (no toolchain), compares the text, and compiles + runs only the
// pairs whose C++ differs, plus mandatory aborts even for identical C++.
// An abort must be observed on both lanes. Both compiles go through the exe
// cache. What is left is the emission itself -- each program once with the gates on, once
// off and once per knob-off mirror, about eighteen times in all -- which was
// 93 % of the lane's 75 minutes while one process did it. The gates are
// process environment, so it is split over worker PROCESSES (below,
// BLADE_OPT_DIFF_JOBS); the verdicts are unchanged and stay in this one.
// (The alternative -- feeding the interpreter pre-optimization IR -- would
// retire the interpreter's role as the codegen twin and cannot see
// codegen-only plans such as pool reuse at all.)
//
// Legitimately different outputs: none by construction. Both sides are
// built with FP contraction OFF (a fused chain may otherwise contract an
// fma a materialized one cannot -- a last-ULP difference, not a bug), the
// timing lines are dropped by the interpreter differential's normalizer, and
// the exit code must match exactly. A raw heap pointer in either output is a
// FAIL of its own (Expect.rawPointerLine): nothing is masked.
//
// Verdicts per program:
//   PASS  identical C++ ("optimizer inert", except aborts), or identical
//         normalized output + exit code; for an `(aborts)` test whose
//         `// ABORT:` pin is an alternation (`A || B`, decision 6: the
//         statement has more than one admissible failure), both sides fail,
//         each satisfies the pins, and the output before the error agrees;
//   FAIL  outputs differ, exit codes differ, exactly one side compiled, or
//         exactly one side was refused by the front end / codegen. A FAIL
//         names the gates whose single switch-off changes the emission.
//   SKIP  both sides refused (a reject probe), or the toolchain is missing
//         for the program's back end.
//
// Standalone only (not in `blade test`, like interp / diff-oracle):
//   blade test opt-diff               every corpus category (single + multi-file)
//   blade test opt-diff <category>    one tests/corpus/<category> (literal name)
module Blade.Tests.OptDiff

open System
open System.IO
open Blade
open Blade.Build
open Blade.Lowering
open Blade.Tests.TestHarness
open Blade.Tests.Corpus

/// Set each variable (None = unset), run `f`, restore what was there. The
/// optimizer gates are read per call by design, which is what makes this
/// work.
let private withEnv (pins: (string * string option) list) (f: unit -> 'a) : 'a =
    let prior = pins |> List.map (fun (k, _) -> (k, Environment.GetEnvironmentVariable k))
    for (k, v) in pins do Environment.SetEnvironmentVariable(k, Option.toObj v)
    try f ()
    finally for (k, v) in prior do Environment.SetEnvironmentVariable(k, v)

let private gatesOff (gates: string list) = gates |> List.map (fun g -> (g, Some "0"))
let private gatesDefault = Optimize.optimizerGates |> List.map (fun g -> (g, None))

type private Emission =
    | Emitted of string
    | Refused of string

type private Program =
    | Single of string
    | Multi of (string * string) list

/// Lower + validate + emit under the CURRENT environment (warnings captured,
/// not printed), on the large stack the corpus pipeline uses.
let private emit (name: string) (program: Program) : Emission =
    Blade.Runtime.runOnLargeStack (fun () ->
        try
            let lowered =
                match program with
                | Single src -> fst (lowerCaptured src)
                | Multi files -> fst (lowerMultiSourceCaptured files)
            match lowered with
            | Error e -> Refused ("lower: " + e)
            | Ok ir ->
                match IRValidate.validateIR ir with
                | Error es -> Refused ("IR validation: " + String.concat "; " es)
                | Ok ir ->
                    let (cpp, _) = CodeGen.genSelfContainedProgramFromIR ir name
                    // drained per generation, as the corpus pipeline does
                    CodeGen.takeUnhandledIRNodeDiagnostics () |> ignore
                    Emitted cpp
        with ex -> Refused ("codegen raised: " + ex.Message))

let private firstLine (s: string) =
    s.Replace("\r\n", "\n").Split('\n') |> Array.tryHead |> Option.defaultValue ""

/// The queue ordinal distinguishes repeated or sanitized mirror labels too.
let internal mirrorStem (ordinal: int) (mirror: int) (gate: string) (value: string) =
    $"{ordinal:D4}_mirror{mirror:D2}_{sanitizeFileName gate}_{sanitizeFileName value}"

/// Compile `cpp` as `<dir>/<stem>.<ext>` and run it: Ok (exit, normalized
/// output) | Error message ("Skipped: ..." for a missing toolchain).
let private compileAndRun (dir: string) (stem: string) (cpp: string) : Result<int * string, BuildFailure> =
    let req = inferBackendReq cpp
    let ext = match req with RequiresCuda -> ".cu" | RequiresMpi | CpuOnly -> ".cpp"
    let file = Path.Combine(dir, stem + ext)
    File.WriteAllText(file, cpp)
    match compileForBackendSource (Some cpp) capabilities.Value req file dir with
    | Error e -> Error e
    | Ok exe ->
        if req = RequiresCuda && not capabilities.Value.HasGpu then Error (BuildFailure.Skipped "no GPU")
        else
            match runExecutable exe with
            | Ok (code, out) -> Ok (code, Blade.Tests.InterpDiff.normalize out)
            | Error e -> Error e

/// Everything the emission phase learns about ONE program: the emission with
/// every gate at its default, with every gate off, and of each knob-off mirror
/// (`Optimize.optimizerGateMirrors`) whose outcome is not the default's text.
/// A program refused with the gates at their defaults has no mirror rows.
type private Variants =
    { On: Emission
      Off: Emission
      Mirrors: (string * string * Emission) list }

/// Emit one program every way the lane compares. Reads and sets the gates, so
/// one call at a time per PROCESS.
let private emitVariants (name: string) (program: Program) : Variants =
    let on = withEnv gatesDefault (fun () -> emit name program)
    let off = withEnv (gatesOff Optimize.optimizerGates) (fun () -> emit name program)
    let mirrors =
        match on with
        | Refused _ -> []
        | Emitted a ->
            [ for (gate, value) in Optimize.optimizerGateMirrors do
                match withEnv (gatesDefault @ [ (gate, Some value) ]) (fun () -> emit name program) with
                // A mirror that leaves the C++ unchanged adds nothing to run.
                | Emitted m when m = a -> ()
                | outcome -> yield (gate, value, outcome) ]
    { On = on; Off = off; Mirrors = mirrors }

/// The programs of a run, in corpus order. The parent and its workers build
/// this list from the same arguments, so an index names one program in both.
let private programsOf (slice: Slice) (categories: string list) (includeMultiFile: bool) : (string * string * Program)[] =
    [| for cat in categories do
        for (name, src) in sliceTests slice cat do
            yield (cat, name, Single src)
       if includeMultiFile then
        for (name, files) in multiFileCategory "multifile" do
            yield ("multifile", name, Multi files) |]

/// The floating-point policy of an arm: the whole block runs under it.
let private fpPinsOf (licensed: bool) : (string * string option) list =
    if licensed then [ ("BLADE_FP_CONTRACT", None); ("BLADE_FP_REPRO", None) ]
    else [ ("BLADE_FP_CONTRACT", Some "off"); ("BLADE_FP_REPRO", Some "1") ]

// ---------------------------------------------------------------------------
// THE EMISSION WORKERS. The gates are process environment, so emitting cannot
// be spread over threads; it is spread over PROCESSES: copies of this binary
// (`blade test --opt-diff-worker ...`, not a verb anyone types) that emit the
// programs whose index the parent writes to their stdin, one at a time, and
// leave each result in a file. Every verdict, every g++ compile and every
// printed line stays in the parent, in corpus order, so a run reads the same
// whatever the number of workers.
//
// Fail closed: a worker that dies fails the program it was emitting, by name,
// and is replaced; a worker that cannot start stops its lane; a program no
// worker answered for is a FAIL, never a silent gap. A worker ends when its
// stdin closes, so none outlives a killed parent by more than one program.
// ---------------------------------------------------------------------------

let private replyMark = "@@opt-diff "
let private noAnswer = "no emission worker answered for this program"

let private resultPath (dir: string) (index: int) = Path.Combine(dir, $"{index}.emission")

let private writeResult (path: string) (name: string) (v: Variants) : unit =
    use w = new BinaryWriter(File.Create path)
    let emission (e: Emission) =
        match e with
        | Emitted text -> w.Write true; w.Write text
        | Refused why -> w.Write false; w.Write why
    w.Write name
    emission v.On
    emission v.Off
    w.Write v.Mirrors.Length
    for (gate, value, e) in v.Mirrors do
        w.Write gate
        w.Write value
        emission e

let private readResult (path: string) : string * Variants =
    use r = new BinaryReader(File.OpenRead path)
    let emission () = if r.ReadBoolean() then Emitted (r.ReadString()) else Refused (r.ReadString())
    let name = r.ReadString()
    let on = emission ()
    let off = emission ()
    let count = r.ReadInt32()
    let mirrors =
        [ for _ in 1 .. count do
            let gate = r.ReadString()
            let value = r.ReadString()
            yield (gate, value, emission ()) ]
    name, { On = on; Off = off; Mirrors = mirrors }

/// The worker's side: `--opt-diff-worker <arm> <slice> <multi> <dir> <category>...`.
let runOptDiffWorker (args: string list) : int =
    match args with
    | arm :: slice :: multi :: dir :: categories ->
        let reply (text: string) =
            Console.Out.WriteLine(replyMark + text)
            Console.Out.Flush()
        withEnv (fpPinsOf (arm = "licensed")) (fun () ->
            let programs = programsOf (if slice = "smoke" then SmokeFiles else EveryFile) categories (multi = "multi")
            reply $"ready {programs.Length}"
            let mutable go = true
            while go do
                match Console.In.ReadLine() with
                | null | "" -> go <- false
                | line ->
                    let index = int line
                    let (_, name, program) = programs[index]
                    writeResult (resultPath dir index) name (emitVariants name program)
                    reply $"done {index}"
            0)
    | _ ->
        eprintfn "test --opt-diff-worker: internal to `blade test opt-diff`"
        2

/// Memory a worker is given room for when the default count is chosen, and
/// what is left to the rest of the machine (MiB). Measured 2026-12-22: 55 to
/// 100 MB private and at most 173 MB of working set, the heaviest folders
/// (ml-e2e, spectra) included.
let private workerMiB = 256L
let private reserveMiB = 1024L

/// How many processes emit. BLADE_OPT_DIFF_JOBS: `1` = this process alone, one
/// program at a time (the order before 2026-12-22; the A/B arm); `n` = that
/// many workers; unset or malformed = one per two logical processors, fewer
/// when the memory free at the start would not hold them. Never more than one
/// per eight programs: a worker costs about a second to start.
let private emissionJobs (programs: int) : int =
    let dflt () =
        GC.Collect()
        let info = GC.GetGCMemoryInfo()
        let freeMiB = (info.TotalAvailableMemoryBytes - info.MemoryLoadBytes) / 1048576L
        let byMemory = int (max 1L ((freeMiB - reserveMiB) / workerMiB))
        min (max 1 (Environment.ProcessorCount / 2)) byMemory
    let asked =
        match Blade.Knobs.raw Blade.Knobs.optDiffJobs with
        | null | "" -> dflt ()
        | s ->
            match Int32.TryParse s with
            | true, v when v >= 1 -> v
            | _ -> dflt ()
    min asked (max 1 ((programs + 7) / 8))

let private startWorker (licensed: bool) (slice: Slice) (categories: string list) (includeMultiFile: bool) (dir: string) : System.Diagnostics.Process =
    let exe =
        match Environment.ProcessPath with
        | null -> Blade.Failure.unreachable "opt-diff" "the test process has no executable path"
        | p -> p
    let psi = System.Diagnostics.ProcessStartInfo(exe)
    // `dotnet Blade.dll test ...`: the host is not the program.
    if (Blade.Nullness.fileStem exe).Equals("dotnet", StringComparison.OrdinalIgnoreCase) then
        psi.ArgumentList.Add(typeof<Variants>.Assembly.Location)
    for a in [ "test"; "--opt-diff-worker"; (if licensed then "licensed" else "repro"); (if slice = SmokeFiles then "smoke" else "every"); (if includeMultiFile then "multi" else "single"); dir ] @ categories do
        psi.ArgumentList.Add a
    psi.RedirectStandardInput <- true
    psi.RedirectStandardOutput <- true
    // through this process's stderr, which is watched for `internal:` lines
    psi.RedirectStandardError <- true
    psi.UseShellExecute <- false
    psi.CreateNoWindow <- true
    let w = Blade.Nullness.startProcess psi
    w.ErrorDataReceived.Add(fun e -> match e.Data with null -> () | line -> eprintfn "%s" line)
    w.BeginErrorReadLine()
    w

/// Phase 1 over `jobs` workers: per program, its variants, or why there are none.
let private emitInWorkers (licensed: bool) (slice: Slice) (categories: string list) (includeMultiFile: bool)
                          (programs: (string * string * Program)[]) (jobs: int) (outDir: string)
                          : Result<Variants, string>[] =
    let dir = Path.GetFullPath(Path.Combine(outDir, $"emissions_{Environment.ProcessId}"))
    Directory.CreateDirectory dir |> ignore
    let results : Result<Variants, string>[] =
        Array.create programs.Length (Error noAnswer)
    let gate = obj ()
    let next = ref 0
    let startFailure : string option ref = ref None
    let remaining = programs |> Array.countBy (fun (cat, _, _) -> cat) |> dict |> System.Collections.Generic.Dictionary
    /// The next program's index, or none left.
    let claim () : int option =
        lock gate (fun () ->
            if next.Value >= programs.Length then None
            else
                next.Value <- next.Value + 1
                Some (next.Value - 1))
    let finish (index: int) (r: Result<Variants, string>) =
        lock gate (fun () ->
            results[index] <- r
            let (cat, _, _) = programs[index]
            remaining[cat] <- remaining[cat] - 1
            if remaining[cat] = 0 then printfn "  (%s emitted)" cat)
    /// The worker's next reply; anything else it prints is passed on. None =
    /// its output ended: it exited.
    let rec readReply (w: System.Diagnostics.Process) : string option =
        match w.StandardOutput.ReadLine() with
        | null -> None
        | line when line.StartsWith(replyMark, StringComparison.Ordinal) -> Some (line.Substring replyMark.Length)
        | line ->
            printfn "%s" line
            readReply w
    /// Drive one worker until the programs run out (true) or it dies (false).
    let drive (w: System.Diagnostics.Process) : bool =
        let mutable alive = true
        let mutable more = true
        while alive && more do
            match claim () with
            | None -> more <- false
            | Some index ->
                let (_, name, _) = programs[index]
                let answer =
                    try
                        w.StandardInput.WriteLine index
                        w.StandardInput.Flush()
                        readReply w
                    with :? IOException -> None
                if answer = Some $"done {index}" then
                    let path = resultPath dir index
                    let (emittedName, variants) = readResult path
                    File.Delete path
                    finish index (if emittedName = name then Ok variants
                                  else Error $"the emission worker answered for another program ('{emittedName}')")
                else
                    alive <- false
                    let how =
                        match answer with
                        | Some other -> $"answered '{other}'"
                        | None -> if w.WaitForExit 10000 then $"exited with code {w.ExitCode}" else "closed its output"
                    finish index (Error $"the emission worker {how} on this program")
        alive
    let lane () =
        let mutable go = true
        while go do
            use w = startWorker licensed slice categories includeMultiFile dir
            match readReply w with
            | Some ready when ready = $"ready {programs.Length}" ->
                if drive w then go <- false
            | other ->
                go <- false
                let why =
                    match other with
                    | Some text -> $"an emission worker listed other programs than this process ({text}, expected {programs.Length})"
                    | None -> "an emission worker exited before it was ready"
                lock gate (fun () -> startFailure.Value <- Some why)
            (try w.StandardInput.Close() with :? IOException -> ())
            if not (w.WaitForExit 10000) then (try w.Kill true with _ -> ())
            else w.WaitForExit()   // and its stderr read to the end
    let threads =
        [ for _ in 1 .. jobs do
            let t = System.Threading.Thread(lane)
            t.Start()
            yield t ]
    for t in threads do t.Join()
    (try Directory.Delete(dir, true) with _ -> ())
    match startFailure.Value with
    | None -> results
    | Some why ->
        printfn "  WARNING: %s" why
        results |> Array.map (function
            | Error e when e = noAnswer -> Error why
            | r -> r)

/// `Ref` names the reference side: "OFF" (every gate off) or a KNOB-OFF
/// MIRROR (`Optimize.optimizerGateMirrors`: the defaults with one gate at
/// the value that keeps its pass's previous version, e.g.
/// BLADE_COMPACTION_FUSION=b4), so a new version is compared against its
/// predecessor as well as against no optimizer at all.
type private Pending = { Name: string; Stem: string; Program: Program; On: string; Off: string; Ref: string; Culprits: string list option }

/// THE LICENSED ARM (`blade test opt-diff-licensed [<dir>]`, floor round F7):
/// the same structure under the DEFAULT floating-point policy -- licensed folds
/// reassociated, contraction on (`BLADE_FP_REPRO` / `BLADE_FP_CONTRACT`
/// unset), the arithmetic users run -- so a plan that fires only in the
/// licensed build is compared gates-off against gates-on too. Byte identity is
/// not the contract there (a fused chain may contract or reassociate what the
/// unfused one rounds), so two runs agree under `blade test llvm`'s token rule
/// (LlvmTests.compareRunsLabeled: every non-numeric token exact, a finite
/// number within 1e-9 relative, 1e-12 absolute below 1e-9, the int / float
/// spelling and signed zero exact). The exit code must still match exactly. A
/// disagreement is a FINDING of the arm (a licensed association change whose
/// value moves past the rule, or a bug), not a tolerance to widen.
let runOptDiffTestsOver (slice: Slice) (licensed: bool) (categories: string list) (includeMultiFile: bool) : BlockResult =
    printHeader (if licensed then "Optimizer Differential, licensed FP (all gates OFF vs ON, 1e-9 token rule)" else "Optimizer Differential (all gates OFF vs ON)")
    let blockName = if licensed then "Opt Diff Licensed" else "Opt Diff"
    let outDir = Path.Combine("generated_cpp_tests", (if licensed then "opt_diff_licensed" else "opt_diff"))
    Directory.CreateDirectory outDir |> ignore
    CodeGen.deployRuntimeHeaders outDir
    printfn "gates: %s" (String.concat ", " Optimize.optimizerGates)
    printfn "knob-off mirrors (each also compared against the default): %s" (Optimize.optimizerGateMirrors |> List.map (fun (g, v) -> $"{g}={v}") |> String.concat ", ")
    let passed = ref 0
    let failed = ref 0
    let skipped = ref 0
    let inert = ref 0
    let failedNames : string list ref = ref []
    let pass name detail = passed.Value <- passed.Value + 1; resultLine Pass name detail
    let fail name detail = failed.Value <- failed.Value + 1; failedNames.Value <- failedNames.Value @ [ name ]; resultLine Fail name detail
    let skip name detail = skipped.Value <- skipped.Value + 1; resultLine Skip name detail
    let sw = System.Diagnostics.Stopwatch.StartNew()
    // The whole block runs with contraction off (see the header) and with
    // the gates at their defaults on the ON side, whatever the shell carries.
    // The licensed arm runs the DEFAULT policy instead: both FP knobs unset.
    withEnv (fpPinsOf licensed) (fun () ->
        let programs = programsOf slice categories includeMultiFile
        // PHASE 1: emit every program every way (in this process, or in worker
        // processes: the gates are process environment), then judge the
        // emissions here in corpus order, keeping only the pairs whose C++
        // differs.
        let jobs = emissionJobs programs.Length
        let emitted =
            if jobs <= 1 then None
            else
                printfn "emitting in %d worker processes (BLADE_OPT_DIFF_JOBS)" jobs
                Some (emitInWorkers licensed slice categories includeMultiFile programs jobs outDir)
        let pending = ResizeArray<Pending>()
        let mutable lastCat = ""
        let mutable ordinal = 0
        for (cat, name, program) in programs do
            if emitted.IsNone && cat <> lastCat then
                if lastCat <> "" then printfn "  (%s emitted)" lastCat
                lastCat <- cat
            ordinal <- ordinal + 1
            let variants =
                match emitted with
                | None -> Ok (emitVariants name program)
                | Some results -> results[ordinal - 1]
            match variants with
            | Error why -> fail name why
            | Ok { On = on; Off = off; Mirrors = mirrors } ->
                match on, off with
                | Refused _, Refused _ ->
                    // a reject probe (or a program both lanes refuse alike):
                    // nothing to compare, and the main suite owns the verdict
                    skipped.Value <- skipped.Value + 1
                | Emitted a, Emitted b when a = b && not (name.EndsWith "(aborts)") ->
                    inert.Value <- inert.Value + 1
                    passed.Value <- passed.Value + 1
                | Emitted a, Emitted b ->
                    pending.Add { Name = name; Stem = $"{ordinal:D4}_{sanitizeFileName name}"; Program = program; On = a; Off = b; Ref = "OFF"; Culprits = None }
                | Refused e, Emitted _ ->
                    fail name $"refused with the optimizer ON only: {firstLine e}"
                | Emitted _, Refused e ->
                    fail name $"refused with the optimizer OFF only: {firstLine e}"
                // The knob-off MIRRORS: each against the default emission.
                match on with
                | Emitted a ->
                    for (mirror, (gate, value, outcome)) in List.indexed mirrors do
                        let label = $"{gate}={value}"
                        match outcome with
                        | Emitted m ->
                            let stem = mirrorStem ordinal mirror gate value
                            pending.Add { Name = name; Stem = stem; Program = program; On = a; Off = m; Ref = label; Culprits = Some [ label ] }
                        | Refused e -> fail name $"refused under the mirror {label} only: {firstLine e}"
                | Refused _ -> ()
        if lastCat <> "" then printfn "  (%s emitted)" lastCat
        printfn "emitted %d programs in %.1fs: %d with identical C++ (optimizer inert), %d to compile and run both ways"
            programs.Length sw.Elapsed.TotalSeconds inert.Value pending.Count
        // Which gates move a program's emission, by switching each off
        // alone. LAZY: only a FAILURE is attributed. Every gate is one more
        // sequential emission, so the eager form (51 gates x ~1000 pending
        // programs over the whole corpus) ran for over an hour on one core
        // before the first compile; a pass or skip names no gate (a mirror
        // keeps its known label). Called from the sequential result loop below,
        // after phase 2, where `withEnv` is safe.
        let culpritsOf (p: Pending) =
            match p.Culprits with
            | Some known -> known
            | None ->
            Optimize.optimizerGates
            |> List.filter (fun g ->
                match withEnv (gatesDefault @ gatesOff [ g ]) (fun () -> emit p.Name p.Program) with
                | Emitted c -> c <> p.On
                | Refused _ -> true)
        if not capabilities.Value.HasGpp then
            for p in pending do
                skip p.Name "requires g++ to compare outputs"
        else
            // PHASE 2, parallel: nothing here reads an optimizer gate.
            let results =
                pending.ToArray()
                |> mapInFlight (fun _ p -> (p, compileAndRun outDir (p.Stem + "_on") p.On, compileAndRun outDir (p.Stem + "_off") p.Off))
            for (p, on, off) in results do
                // the culprits are computed only when a failure prints them
                let who () = culpritsOf p |> String.concat "+"
                let emission = if p.On = p.Off then "C++ identical" else "C++ differs"
                let known =
                    match p.Culprits with
                    | Some k -> " (" + String.concat "+" k + ")"
                    | None -> ""
                let pointerIn (r: Result<int * string, BuildFailure>) =
                    match r with
                    | Ok (_, out) -> Blade.Tests.Expect.rawPointerLine out
                    | Error _ -> None
                // An `(aborts)` test whose `// ABORT:` pin is an alternation
                // (`A || B`): its failing statement has more than one
                // admissible failure (decision 6), so an optimizer plan may
                // change WHICH one is reported. Judged by the pins (lead ruling
                // L5): both sides fail, each satisfies every pin, and the
                // output before the first `error[` line agrees (byte identity,
                // or the token rule in the licensed arm). Any other test keeps
                // the whole-output comparison below.
                let pins =
                    if not (p.Name.EndsWith "(aborts)") then []
                    else
                        match p.Program with
                        | Single src -> Blade.Tests.Expect.parseAbortExpectations src
                        | Multi files -> files |> List.collect (snd >> Blade.Tests.Expect.parseAbortExpectations)
                let byPins = Blade.Tests.Expect.hasAbortAlternation pins
                let abortProblem =
                    match on, off with
                    | Ok (ca, oa), Ok (cb, ob) when p.Name.EndsWith "(aborts)" ->
                        Blade.Tests.Expect.abortProblem pins ("ON", ca, oa) (p.Ref, cb, ob)
                    | _ -> None
                match on, off with
                | _ when (pointerIn on).IsSome || (pointerIn off).IsSome ->
                    let line = defaultArg (pointerIn on) (defaultArg (pointerIn off) "")
                    fail p.Name $"output prints a raw pointer ({who ()}): {line}"
                | _ when abortProblem.IsSome -> fail p.Name $"{abortProblem.Value} ({who ()})"
                | Ok (ca, oa), Ok (cb, ob) when ca = cb && oa = ob ->
                    pass p.Name $"{emission}{known}, output identical"
                | Ok (_, oa), Ok (_, ob) when byPins ->
                    let before = Blade.Tests.Expect.textBeforeAbort
                    if before oa = before ob then
                        pass p.Name $"{emission}{known}, both fail satisfying the pins (an alternation), output before the error identical"
                    elif licensed then
                        (match Blade.Tests.LlvmTests.compareRunsLabeled "ON" p.Ref 3 (before oa) (before ob) with
                         | Ok () -> pass p.Name $"{emission}{known}, both fail satisfying the pins (an alternation), output before the error within the 1e-9 token rule"
                         | Error diffs ->
                             let shown = String.concat "; " diffs
                             fail p.Name $"OUTPUT BEFORE THE ERROR DIVERGES past the 1e-9 token rule ({who ()}): {shown}")
                    else
                        fail p.Name $"OUTPUT BEFORE THE ERROR DIVERGES ({who ()}): both fail satisfying the pins"
                | Ok (ca, oa), Ok (cb, ob) when licensed && ca = cb ->
                    (match Blade.Tests.LlvmTests.compareRunsLabeled "ON" p.Ref 3 oa ob with
                     | Ok () -> pass p.Name $"{emission}{known}, output within the 1e-9 token rule"
                     | Error diffs ->
                         let shown = String.concat "; " diffs
                         fail p.Name $"OUTPUT DIVERGES past the 1e-9 token rule ({who ()}): {shown}")
                | Ok (ca, oa), Ok (cb, ob) ->
                    fail p.Name $"OUTPUT DIVERGES ({who ()}): exit {ca} ON vs {cb} {p.Ref}"
                    let la = oa.Split('\n')
                    let lb = ob.Split('\n')
                    let firstDiff =
                        Seq.zip la lb |> Seq.tryFindIndex (fun (x, y) -> x <> y)
                        |> Option.defaultValue (min la.Length lb.Length)
                    let at (ls: string[]) = if firstDiff < ls.Length then ls[firstDiff] else "<end of output>"
                    printfn "    ON : %s" (at la)
                    printfn "    %s: %s" p.Ref (at lb)
                | Error e, _ when BuildFailure.isSkip e -> skip p.Name (BuildFailure.text e)
                | _, Error e when BuildFailure.isSkip e -> skip p.Name (BuildFailure.text e)
                | Error ea, Error eb when p.Name.EndsWith "(rejects)"
                                          && not (Blade.Tests.Runner.guardDiagnostics p.On ea).IsEmpty
                                          && not (Blade.Tests.Runner.guardDiagnostics p.Off eb).IsEmpty ->
                    // both refused by a codegen `#error` guard (a codegen-
                    // stage probe): the lanes agree on the refusal
                    pass p.Name $"{emission}{known}; both refused by a codegen #error ({firstLine (BuildFailure.text ea)})"
                | Error ea, Error _ ->
                    // both failed to compile for some other reason (a
                    // missing header, a toolchain gap): nothing was observed
                    skip p.Name $"{emission}{known}; neither side compiled ({firstLine (BuildFailure.text ea)})"
                | Error e, Ok _ -> fail p.Name $"only the {p.Ref} side compiled ({who ()}): {firstLine (BuildFailure.text e)}"
                | Ok _, Error e -> fail p.Name $"only the ON side compiled ({who ()}): {firstLine (BuildFailure.text e)}")
    printFooter blockName
        [ $"{passed.Value} passed ({inert.Value} optimizer-inert)"; $"{failed.Value} failed"; $"{skipped.Value} skipped"
          $"{sw.Elapsed.TotalSeconds:F0}s" ]
    { Block = blockName; Passed = passed.Value; Failed = failed.Value; Skipped = skipped.Value; FailedNames = failedNames.Value }

/// Either arm over whole directories.
let runOptDiffTestsWith (licensed: bool) (categories: string list) (includeMultiFile: bool) : BlockResult =
    runOptDiffTestsOver EveryFile licensed categories includeMultiFile

/// The reproducible-build arm over the smoke sample (`blade test integration`).
let runOptDiffSample () : BlockResult =
    runOptDiffTestsOver SmokeFiles false (singleFileCategories ()) false

/// The reproducible-build arm (`blade test opt-diff`): byte identity.
let runOptDiffTests (categories: string list) (includeMultiFile: bool) : BlockResult =
    runOptDiffTestsWith false categories includeMultiFile
