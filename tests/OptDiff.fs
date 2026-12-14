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
// the same flags prints the same thing -- so for the programs the optimizer
// does not touch there is nothing to run. The lane EMITS each program twice
// in-process (no toolchain), compares the text, and compiles + runs only the
// pairs whose C++ differs. Its cost is proportional to how much the
// optimizer actually rewrites, not to the corpus. Both compiles go through
// the exe cache, so a rerun over unchanged programs is nearly free.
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
//   PASS  identical C++ ("optimizer inert"), or different C++ and identical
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

/// Compile `cpp` as `<dir>/<stem>.<ext>` and run it: Ok (exit, normalized
/// output) | Error message ("Skipped: ..." for a missing toolchain).
let private compileAndRun (dir: string) (stem: string) (cpp: string) : Result<int * string, string> =
    let req = inferBackendReq cpp
    let ext = match req with RequiresCuda -> ".cu" | RequiresMpi | CpuOnly -> ".cpp"
    let file = Path.Combine(dir, stem + ext)
    File.WriteAllText(file, cpp)
    match compileForBackendSource (Some cpp) capabilities.Value req file dir with
    | Error e -> Error (Blade.Build.BuildFailure.text e)
    | Ok exe ->
        if req = RequiresCuda && not capabilities.Value.HasGpu then Error "Skipped: no GPU"
        else
            match runExecutable exe with
            | Ok (code, out) -> Ok (code, Blade.Tests.InterpDiff.normalize out)
            | Error e -> Error (Blade.Build.BuildFailure.text e)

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
let runOptDiffTestsWith (licensed: bool) (categories: string list) (includeMultiFile: bool) : BlockResult =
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
    let fpPins =
        if licensed then [ ("BLADE_FP_CONTRACT", None); ("BLADE_FP_REPRO", None) ]
        else [ ("BLADE_FP_CONTRACT", Some "off"); ("BLADE_FP_REPRO", Some "1") ]
    withEnv fpPins (fun () ->
        let programs =
            [ for cat in categories do
                for (name, src) in category cat do
                    yield (cat, name, Single src)
              if includeMultiFile then
                for (name, files) in multiFileCategory "multifile" do
                    yield ("multifile", name, Multi files) ]
        // PHASE 1, sequential (the gates are process environment): emit
        // every program both ways; keep only the pairs whose C++ differs.
        let pending = ResizeArray<Pending>()
        let mutable lastCat = ""
        let mutable ordinal = 0
        for (cat, name, program) in programs do
            if cat <> lastCat then
                if lastCat <> "" then printfn "  (%s emitted)" lastCat
                lastCat <- cat
            ordinal <- ordinal + 1
            let on = withEnv gatesDefault (fun () -> emit name program)
            let off = withEnv (gatesOff Optimize.optimizerGates) (fun () -> emit name program)
            match on, off with
            | Refused _, Refused _ ->
                // a reject probe (or a program both lanes refuse alike):
                // nothing to compare, and the main suite owns the verdict
                skipped.Value <- skipped.Value + 1
            | Emitted a, Emitted b when a = b ->
                inert.Value <- inert.Value + 1
                passed.Value <- passed.Value + 1
            | Emitted a, Emitted b ->
                pending.Add { Name = name; Stem = $"{ordinal:D4}_{sanitizeFileName name}"; Program = program; On = a; Off = b; Ref = "OFF"; Culprits = None }
            | Refused e, Emitted _ ->
                fail name $"refused with the optimizer ON only: {firstLine e}"
            | Emitted _, Refused e ->
                fail name $"refused with the optimizer OFF only: {firstLine e}"
            // The knob-off MIRRORS: each against the default emission. A
            // mirror that leaves the C++ unchanged adds nothing to run.
            match on with
            | Emitted a ->
                for (gate, value) in Optimize.optimizerGateMirrors do
                    let label = $"{gate}={value}"
                    match withEnv (gatesDefault @ [ (gate, Some value) ]) (fun () -> emit name program) with
                    | Emitted m when m = a -> ()
                    | Emitted m ->
                        let stem = $"{ordinal:D4}_{sanitizeFileName name}_" + sanitizeFileName value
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
                skip p.Name "C++ differs; requires g++ to compare outputs"
        else
            // PHASE 2, parallel: nothing here reads an optimizer gate.
            let results =
                pending.ToArray()
                |> Array.Parallel.map (fun p -> (p, compileAndRun outDir (p.Stem + "_on") p.On, compileAndRun outDir (p.Stem + "_off") p.Off))
            for (p, on, off) in results do
                // the culprits are computed only when a failure prints them
                let who () = culpritsOf p |> String.concat "+"
                let known =
                    match p.Culprits with
                    | Some k -> " (" + String.concat "+" k + ")"
                    | None -> ""
                let pointerIn (r: Result<int * string, string>) =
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
                match on, off with
                | _ when (pointerIn on).IsSome || (pointerIn off).IsSome ->
                    let line = defaultArg (pointerIn on) (defaultArg (pointerIn off) "")
                    fail p.Name $"output prints a raw pointer ({who ()}): {line}"
                | Ok (ca, oa), Ok (cb, ob) when ca = cb && oa = ob ->
                    pass p.Name $"C++ differs{known}, output identical"
                | Ok (ca, oa), Ok (cb, ob) when byPins && ca <> 0 && cb <> 0 ->
                    let holds = Blade.Tests.Expect.abortPinsHold
                    let before = Blade.Tests.Expect.textBeforeAbort
                    if not (holds oa pins) then
                        fail p.Name $"""the ON side misses a pin of {String.concat " ; " pins} ({who ()}): {firstLine (oa.Substring(oa.IndexOf "error[" |> max 0))}"""
                    elif not (holds ob pins) then
                        fail p.Name $"""the {p.Ref} side misses a pin of {String.concat " ; " pins} ({who ()}): {firstLine (ob.Substring(ob.IndexOf "error[" |> max 0))}"""
                    elif before oa = before ob then
                        pass p.Name $"C++ differs{known}, both fail satisfying the pins (an alternation), output before the error identical"
                    elif licensed then
                        (match Blade.Tests.LlvmTests.compareRunsLabeled "ON" p.Ref 3 (before oa) (before ob) with
                         | Ok () -> pass p.Name $"C++ differs{known}, both fail satisfying the pins (an alternation), output before the error within the 1e-9 token rule"
                         | Error diffs ->
                             let shown = String.concat "; " diffs
                             fail p.Name $"OUTPUT BEFORE THE ERROR DIVERGES past the 1e-9 token rule ({who ()}): {shown}")
                    else
                        fail p.Name $"OUTPUT BEFORE THE ERROR DIVERGES ({who ()}): both fail satisfying the pins"
                | Ok (ca, oa), Ok (cb, ob) when licensed && ca = cb ->
                    (match Blade.Tests.LlvmTests.compareRunsLabeled "ON" p.Ref 3 oa ob with
                     | Ok () -> pass p.Name $"C++ differs{known}, output within the 1e-9 token rule"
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
                | Error e, _ when Blade.Tests.Runner.isSkipNote e -> skip p.Name e
                | _, Error e when Blade.Tests.Runner.isSkipNote e -> skip p.Name e
                | Error ea, Error _ when p.On.Contains "#error" && p.Off.Contains "#error" ->
                    // both refused by a codegen `#error` guard (a codegen-
                    // stage probe): the lanes agree on the refusal
                    pass p.Name $"C++ differs{known}; both refused by a codegen #error ({firstLine ea})"
                | Error ea, Error _ ->
                    // both failed to compile for some other reason (a
                    // missing header, a toolchain gap): nothing was observed
                    skip p.Name $"C++ differs{known}; neither side compiled ({firstLine ea})"
                | Error e, Ok _ -> fail p.Name $"only the {p.Ref} side compiled ({who ()}): {firstLine e}"
                | Ok _, Error e -> fail p.Name $"only the ON side compiled ({who ()}): {firstLine e}")
    printFooter blockName
        [ $"{passed.Value} passed ({inert.Value} optimizer-inert)"; $"{failed.Value} failed"; $"{skipped.Value} skipped"
          $"{sw.Elapsed.TotalSeconds:F0}s" ]
    { Block = blockName; Passed = passed.Value; Failed = failed.Value; Skipped = skipped.Value; FailedNames = failedNames.Value }

/// The reproducible-build arm (`blade test opt-diff`): byte identity.
let runOptDiffTests (categories: string list) (includeMultiFile: bool) : BlockResult =
    runOptDiffTestsWith false categories includeMultiFile
