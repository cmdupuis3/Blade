// `blade test stack-guard` (TAILCALLS-OFF, the decisions round of 2026-11-30, K23 condition (b)).
//
// The compiler is built with F# tail calls off, and every recursion over user-sized structure asks
// src/StackGuard.fs at its head whether a safe margin of stack is left. This block proves the floor
// holds -- a program far too deep for the compiler is a CODED DIAGNOSTIC (BL7006) at its span, never a
// process dying with 0xC00000FD -- in every phase the guard sits in and at every driver entry, and
// that the program's OWN runaway recursion is the run-time panic BL8017 in the interpreter and the
// coded report of a compiled program's stack-overflow exit.
//
// Three kinds of check:
//   (a) PHASE GUARDS on a SMALL stack. Each phase's entry runs on a 1 MB thread over an input a few
//       thousand levels deep, so the guard of THAT phase is the one that answers, in milliseconds,
//       without needing the 256 MB worth of nesting a real program would take. A missing guard here
//       is a dead test process: loud on purpose.
//   (b) DRIVER ENTRIES on the ordinary 256 MB stack, with generated programs far over the limit: the
//       front end the CLI, the harness and the IDE share, the REPL session (which must survive), and
//       the interpreter.
//   (c) THE CLI VERBS as subprocesses of this binary: check / emit / plan / run report BL7006 with a
//       snippet and exit 1; a compiled program that overflows its stack is reported as BL8017 by
//       `blade run` (C++ lane, and the LLVM lane when BLADE_LLVM=1 takes it). These need g++ for `run`.
//
// The just-under side (programs as deep as the base build compiled, which must keep compiling) is
// tests/corpus/deep-nesting, which the default suite and every lane walk like any corpus directory.
module Blade.Tests.StackGuardTests

open System
open System.IO
open System.Text
open System.Threading
open Blade
open Blade.IR
open Blade.Tests.TestHarness

// ---------------------------------------------------------------------------------------------------
// Program generators (the step-1 measurement's shapes, scratch gen.py's twins)
// ---------------------------------------------------------------------------------------------------

let private head = "let a: Int64 = 1\n"

/// `let x = ((((a))))`, n parentheses deep.
let parens (n: int) = head + "let x = " + String.replicate n "(" + "a" + String.replicate n ")" + "\n"

/// `let x = a + (a + (a + ... a))`, n operands deep.
let rightNest (n: int) = head + "let x = " + String.replicate n "a + (" + "a" + String.replicate n ")" + "\n"

/// `let x = { { { a } } }`, n blocks deep.
let blocks (n: int) = head + "let x = " + String.replicate n "{ " + "a" + String.replicate n " }" + "\n"

/// `let x = f(f(f(... f(a))))`, n calls deep.
let calls (n: int) =
    head + "function f(x: Int64) -> Int64 = x + 1\nlet x = " + String.replicate n "f(" + "a" + String.replicate n ")" + "\n"

/// `let t = (a, (a, (a, ... a)))`, n pairs deep.
let tuples (n: int) = head + "let t = " + String.replicate n "(a, " + "a" + String.replicate n ")" + "\n"

/// `let x = a + a + ... + a`: a left-associative chain the parser builds by a loop, n + 1 operands.
let leftChain (n: int) = head + "let x = " + String.Join(" + ", Array.create (n + 1) "a") + "\n"

/// `let m = a |> f |> f ...`, n stages.
let pipeline (n: int) =
    head + "function f(x: Int64) -> Int64 = x + 1\nlet m = a" + String.replicate n " |> f" + "\n"

/// A function body of n let statements, each reading the previous.
let letChain (n: int) =
    let sb = StringBuilder("function h(a0: Int64) -> Int64 = {\n")
    for i in 0 .. n - 1 do
        sb.Append(if i = 0 then "    let v0 = a0 + 1\n" else $"    let v{i} = v{i - 1} + 1\n") |> ignore
    sb.Append($"    v{n - 1}\n}}\nlet x = h(1)\n").ToString()

/// n top-level declarations, each reading the previous.
let topChain (n: int) =
    let sb = StringBuilder("let v0: Int64 = 1\n")
    for i in 1 .. n - 1 do sb.Append($"let v{i} = v{i - 1} + 1\n") |> ignore
    sb.ToString()

/// An array literal of n elements.
let arrayLit (n: int) = "let w = [" + String.Join(", ", Array.create n "1") + "]\nlet s = reduce(w, (+))\n"

/// A match of n arms.
let matchArms (n: int) =
    let sb = StringBuilder(head + "let g = match a with\n")
    for i in 0 .. n - 1 do sb.Append($"    | {i} -> a\n") |> ignore
    sb.Append("    | _ -> a\n").ToString()

/// A function whose recursion runs out of stack (non-tail, so no back end turns it into a loop; its `/` by a variable can panic, so the C++ and LLVM lanes keep its shadow frame).
let runawayRecursion =
    "function f(n: Int64) -> Int64 = if n == 0 then 0 else f(n - 1) / n + 1\nlet x = f(100000000)\n"

// ---------------------------------------------------------------------------------------------------
// Helpers
// ---------------------------------------------------------------------------------------------------

/// Run `work` on a thread with a stack of `bytes`, returning its value or its exception.
let private onStack (bytes: int) (work: unit -> 'T) : Result<'T, exn> =
    let mutable r : Result<'T, exn> = Error (Exception "did not run")
    let t = Thread((fun () -> r <- (try Ok (work ()) with ex -> Error ex)), bytes)
    t.Start()
    t.Join()
    r

/// `onStack` with a SMALL stack (1 MB).
let private onSmallStack (work: unit -> 'T) : Result<'T, exn> = onStack (1024 * 1024) work

/// The BL7006 diagnostic an outcome carries, if any.
let private tooDeepOf (r: Result<'T, exn>) : Blade.Diagnostics.Diagnostic option =
    match r with
    | Error (Blade.Diagnostics.BladeDiagnosticException d) when d.Code = StackGuard.Code -> Some d
    | _ -> None

let private describe (r: Result<'T, exn>) : string =
    match r with
    | Ok _ -> "completed without the guard answering"
    | Error (Blade.Diagnostics.BladeDiagnosticException d) -> $"{d.Code}: {d.Message} at {d.Span.StartLine}:{d.Span.StartCol}"
    | Error ex -> $"{ex.GetType().Name}: {ex.Message}"

/// `IRUnaryOp (IRNeg, ...)` n deep around an integer literal: an IR value no front end has to build.
let private deepNeg (n: int) : IRExpr =
    let mutable e = IRLit (IRLitInt 1L)
    for _ in 1 .. n do e <- IRUnaryOp (IRNeg, e)
    e

/// Run this binary as a subprocess: (exit code, stdout, stderr).
let private runSelf (args: string list) (env: (string * string) list) (cwd: string) : int * string * string =
    let psi = System.Diagnostics.ProcessStartInfo(match Environment.ProcessPath with null -> Blade.Failure.unreachable "stack-guard tests" "the test process has no executable path" | p -> p)
    for a in args do psi.ArgumentList.Add a
    psi.WorkingDirectory <- cwd
    psi.UseShellExecute <- false
    psi.RedirectStandardOutput <- true
    psi.RedirectStandardError <- true
    psi.Environment["BLADE_PRINT_FORM"] <- "test"
    for (k, v) in env do psi.Environment[k] <- v
    use p = Blade.Nullness.startProcess psi
    let o = Runtime.readToEndOffPool p.StandardOutput
    let e = Runtime.readToEndOffPool p.StandardError
    if not (p.WaitForExit 300000) then
        (try p.Kill true with _ -> ())
        (-1, o.Result, "timed out")
    else (p.ExitCode, o.Result, e.Result)

let private gppOnPath () =
    (match Environment.GetEnvironmentVariable "PATH" with null -> "" | p -> p).Split(Path.PathSeparator)
    |> Array.exists (fun d -> try File.Exists(Path.Combine(d, "g++.exe")) || File.Exists(Path.Combine(d, "g++")) with _ -> false)

let private stackOverflowExit = if OperatingSystem.IsWindows() then int 0xC00000FDu else 139

// ---------------------------------------------------------------------------------------------------
// The block
// ---------------------------------------------------------------------------------------------------

let runStackGuardTests () : BlockResult =
    let blockName = "Stack Guard"
    printHeader "Stack guard: BL7006 for a program too deep for the compiler, BL8017 for a program's own runaway recursion (TAILCALLS-OFF)"
    let mutable passed = 0
    let mutable failed = 0
    let mutable skipped = 0
    let mutable names = []
    let record (ok: bool) (name: string) (detail: string) =
        if ok then passed <- passed + 1; resultLine Pass name detail
        else failed <- failed + 1; names <- names @ [ name ]; resultLine Fail name detail
    let skip (name: string) (why: string) = skipped <- skipped + 1; resultLine Skip name why
    let tooDeepIn (phase: string) (r: Result<'T, exn>) =
        match tooDeepOf r with
        | Some d -> d.Message.Contains $"({phase})"
        | None -> false

    // (a) PHASE GUARDS on a 1 MB stack.
    let parseR = onSmallStack (fun () -> Parser.parseProgram (parens 20000))
    record (tooDeepIn "parsing" parseR && (tooDeepOf parseR).Value.Span.StartLine = 2)
        "parser: nested parentheses on a small stack are BL7006 (parsing) at line 2" (describe parseR)

    let parsedOnBig (src: string) =
        Runtime.runOnLargeStack (fun () ->
            match Parser.parseProgram src with
            | Ok p -> p
            | Error e -> failwith e.Message)
    // The WHOLE front end (parse, type check, lowering) on a 2 MB stack: the real configuration scaled
    // down. The first phase to run short answers; a walker lighter per level than the phase before it
    // fits by construction, and one heavier must carry its own guard -- which is what this checks, per
    // shape, in seconds instead of the minutes 256 MB worth of nesting would take to type-check.
    for (shape, src) in [ ("parentheses", parens 50000); ("blocks", blocks 50000); ("calls", calls 50000)
                          ("right-nested sum", rightNest 50000); ("tuples", tuples 50000) ] do
        let r = onStack (2 * 1024 * 1024) (fun () -> fst (Lowering.lowerDiag (Some "deep.blade") src))
        let ok, detail =
            match r with
            | Ok (Error [ d ]) when d.Code = StackGuard.Code -> d.Span.StartLine >= 2, $"{d.Message} at {d.Span.StartLine}:{d.Span.StartCol}"
            | Ok (Error ds) -> false, (ds |> List.map (fun d -> $"{d.Code} {d.Message}") |> String.concat "; ")
            | Ok (Ok _) -> false, "lowered"
            | Error ex -> false, describe (Error ex : Result<unit, exn>)
        record ok $"front end on a 2 MB stack: 50,000 nested {shape} are one BL7006 at their line" detail
    // A left-associative chain is parsed by a LOOP, so no parser recursion bounds its depth: the first
    // walker of the tree is the first to answer.
    for (shape, src) in [ ("left-associative sum", leftChain 50000); ("pipeline stages", pipeline 50000) ] do
        let r = onStack (2 * 1024 * 1024) (fun () -> fst (Lowering.lowerDiag (Some "deep.blade") src))
        let ok, detail =
            match r with
            | Ok (Error [ d ]) when d.Code = StackGuard.Code -> d.Span.StartLine >= 2, $"{d.Message} at {d.Span.StartLine}:{d.Span.StartCol}"
            | Ok (Error ds) -> false, (ds |> List.map (fun d -> $"{d.Code} {d.Message}") |> String.concat "; ")
            | Ok (Ok _) -> false, "lowered"
            | Error ex -> false, describe (Error ex : Result<unit, exn>)
        record ok $"front end on a 2 MB stack: a chain of 50,000 {shape} is one BL7006" detail
    // LONG LISTS (statements, declarations, elements, arms) are not nesting in the source, but a block's
    // lets nest in the IR: on a small stack each either compiles or is one BL7006, never anything else.
    for (shape, src) in [ ("let statements in a function body", letChain 20000); ("top-level declarations", topChain 2000)
                          ("array elements", arrayLit 5000); ("match arms", matchArms 20000) ] do
        let r = onStack (2 * 1024 * 1024) (fun () -> fst (Lowering.lowerDiag (Some "long.blade") src))
        let ok, detail =
            match r with
            | Ok (Ok _) -> true, "lowered"
            | Ok (Error [ d ]) when d.Code = StackGuard.Code -> true, $"{d.Message} at {d.Span.StartLine}:{d.Span.StartCol}"
            | Ok (Error ds) -> false, (ds |> List.map (fun d -> $"{d.Code} {d.Message}") |> String.concat "; ")
            | Error ex -> false, describe (Error ex : Result<unit, exn>)
        record ok $"front end on a 2 MB stack: {shape} compile or are one BL7006" detail
    let deep = deepNeg 200000
    let walkR = onSmallStack (fun () -> existsIRExpr (fun _ -> false) deep)
    record (tooDeepIn "IR traversal" walkR) "IR walkers: existsIRExpr over 200,000 levels is BL7006 (IR traversal)" (describe walkR)
    let rewriteR = onSmallStack (fun () -> rewriteTopDown (fun _ -> ValueNone) deep)
    record (tooDeepIn "IR traversal" rewriteR) "IR walkers: rewriteTopDown over 200,000 levels is BL7006 (IR traversal)" (describe rewriteR)
    let mapR = onSmallStack (fun () -> mapIRExpr id deep)
    record (tooDeepIn "IR traversal" mapR) "IR walkers: mapIRExpr over 200,000 levels is BL7006 (IR traversal)" (describe mapR)
    // The cache-key printer (K17): a key of a tree too deep is BL7006 (Failure.checkStack), not an untyped
    // InsufficientExecutionStackException, which the lowering funnel would call an internal error.
    let keyR = onSmallStack (fun () -> Blade.StableKey.text (box deep))
    record (tooDeepIn "stable key" keyR) "key printer: StableKey.text of a 200,000-level IR tree is BL7006 (stable key)" (describe keyR)

    // typeOf's memo warmed on the large stack first, so the generator's own guard is the one that answers
    // (typeOf's reconstruction is guarded too, as "IR traversal").
    Runtime.runOnLargeStack (fun () -> typeOf deep |> ignore)
    let cppR = onSmallStack (fun () -> CodeGenExpr.exprToCpp Map.empty deep)
    record (tooDeepIn "C++ generation" cppR) "C++ generator: exprToCpp over 200,000 levels is BL7006 (C++ generation)" (describe cppR)

    // The whole pipeline THROUGH THE BACK ENDS on a 2 MB stack, as `blade emit` runs it (scaled down): front
    // end, validation, then the C++ generator or the LLVM lane. Whatever phase runs short first answers with
    // BL7006 (the LLVM lane, which reports a refusal as a reason and falls back to C++, may also carry it in
    // that reason); none may take the process down. Sizes either side of where the front end answers.
    for n in [ 300; 600; 1200; 4000 ] do
        let emitBoth () =
            match fst (Lowering.lowerCaptured (rightNest n)) with
            | Error e -> Error e
            | Ok ir ->
                match IRValidate.validateIR ir with
                | Error errs -> Error (String.concat "; " errs)
                | Ok ir ->
                    let cpp = (try CodeGen.genSelfContainedProgramFromIR ir "deep" |> ignore; "C++ emitted"
                               with ex when StackGuard.isTooDeep ex -> "C++ BL7006")
                    let ll = (try (match EmitLlvm.tryEmitProgramNamed "deep" ir with
                                   | Ok _ -> "LLVM emitted"
                                   | Error reason -> "LLVM declined: " + reason)
                              with ex when StackGuard.isTooDeep ex -> "LLVM BL7006")
                    Ok (cpp + "; " + ll)
        let r = onStack (2 * 1024 * 1024) emitBoth
        let ok, detail =
            match r with
            | Ok (Ok s) -> true, s
            | Ok (Error e) -> e.StartsWith StackGuard.Code || e.Contains "nests too deeply for the compiler", e
            | Error ex -> false, describe (Error ex : Result<unit, exn>)
        record ok $"front end and back ends on a 2 MB stack: a {n}-deep sum emits or is BL7006" detail

    // THE TRIP LEDGER (StackGuard.compileUnit, the class closure for a SWALLOWED BL7006). A walker trip caught by
    // a catch-all that answers a fallback must still end the compile unit in BL7006; a listed abstention
    // (abstainWhenTooDeep, the LLVM lane declining) must not.
    let swallowed =
        StackGuard.compileUnit
            (fun () ->
                match onSmallStack (fun () -> try existsIRExpr (fun _ -> false) deep with _ -> false) with
                | Ok false -> "success with the fallback fact"
                | other -> describe other)
            (fun d -> $"refused: {d.Code} {d.Message}")
    record (swallowed.StartsWith "refused: BL7006")
        "trip ledger: a walker trip swallowed by `with _ -> fallback` ends the compile unit in BL7006" swallowed
    let abstained =
        StackGuard.compileUnit
            (fun () ->
                match onSmallStack (fun () -> StackGuard.abstainWhenTooDeep (fun () -> existsIRExpr (fun _ -> false) deep) (fun () -> false)) with
                | Ok false -> "success with the abstention"
                | other -> describe other)
            (fun d -> $"refused: {d.Code} {d.Message}")
    record (abstained = "success with the abstention")
        "trip ledger: a listed abstention (abstainWhenTooDeep) does not refuse the compile unit" abstained
    // Only the LLVM lane runs on the small stack, over a program several times too deep for it: the front end
    // and the C++ lane have the full one, so no phase sits at its limit (how much stack a level costs changes
    // once the JIT has optimized the walkers).
    let llvmFallback =
        StackGuard.compileUnit
            (fun () ->
                Runtime.runOnLargeStack (fun () ->
                    match fst (Lowering.lowerCaptured (rightNest 3000)) with
                    | Error e -> e
                    | Ok ir ->
                        match onSmallStack (fun () -> EmitLlvm.tryEmitProgramNamed "deep" ir) with
                        | Ok (Error reason) when reason.StartsWith StackGuard.Code ->
                            CodeGen.genSelfContainedProgramFromIR ir "deep" |> ignore
                            "C++ emitted after the LLVM lane declined"
                        | Ok (Error reason) -> $"the LLVM lane declined for another reason: {reason}"
                        | Ok (Ok _) -> "the LLVM lane emitted (no abstention to test)"
                        | Error ex -> describe (Error ex : Result<unit, exn>)))
            (fun d -> $"refused: {d.Code} {d.Message}")
    record (llvmFallback = "C++ emitted after the LLVM lane declined")
        "trip ledger: the LLVM lane declining a too-deep program (a listed abstention) leaves the C++ lane's success standing" llvmFallback

    // StaticEval's own depth budget (4,096 levels) is sized for the 256 MB stack; on a small one the
    // guard is the floor under it.
    let staticSrc = "static function down(n: Int64) -> Int64 = if n == 0 then 0 else down(n - 1) + 1\nlet static s = down(3000)\n"
    let staticR = onSmallStack (fun () -> TypeCheck.typeCheck (parsedOnBig staticSrc))
    record (tooDeepIn "static evaluation" staticR || tooDeepIn "type checking" staticR)
        "static evaluator: a 3,000-deep static recursion on a small stack is BL7006, not a dead process" (describe staticR)

    // (b) DRIVER ENTRIES on the 256 MB stack, far over the limit.
    let frontR =
        Runtime.runOnLargeStack (fun () -> fst (Lowering.lowerDiag (Some "deep.blade") (parens 400000)))
    record (match frontR with
            | Error [ d ] -> d.Code = StackGuard.Code && d.Span.StartLine = 2 && d.Notes.Length = 1
            | _ -> false)
        "front end (CLI / IDE / harness lane): 400,000 parentheses are one BL7006 at line 2 with its advice note"
        (match frontR with Error ds -> ds |> List.map (fun d -> $"{d.Code} {d.Message}") |> String.concat "; " | Ok _ -> "lowered")
    let harnessR = Runtime.runOnLargeStack (fun () -> fst (Lowering.lowerCaptured (blocks 200000)))
    record (match harnessR with Error s -> s.StartsWith "BL7006" | Ok _ -> false)
        "harness lane (lowerCaptured): 200,000 nested blocks are BL7006" (match harnessR with Error s -> s | Ok _ -> "lowered")

    // AT THE BASE BUILD'S OWN LIMITS (the tail-calling build of 7f6de724 died just past these on its 64 MB
    // stack): the front end must keep accepting them. Front end only -- calls and the pipeline spend about
    // 20 s each in a type check that is quadratic in their nesting on both builds, which is why they are
    // here and not in tests/corpus/deep-nesting (whose witnesses are the cheap sizes).
    for (shape, src) in [ ("17,000 nested parentheses", parens 17000); ("8,500 nested blocks", blocks 8500)
                          ("10,000 nested calls", calls 10000); ("a 10,000-stage pipeline", pipeline 10000) ] do
        let r = Runtime.runOnLargeStack (fun () -> fst (Lowering.lowerDiag (Some "limit.blade") src))
        record (match r with Ok _ -> true | Error _ -> false)
            $"front end at the base build's limit: {shape} still compile"
            (match r with Ok _ -> "lowered" | Error ds -> ds |> List.map (fun d -> $"{d.Code} {d.Message}") |> String.concat "; ")

    let ideJson, ideExit =
        Runtime.runOnLargeStack (fun () -> Ide.ideCheckSourceWith Ide.noEnvelope None "deep.blade" (tuples 200000))
    record (ideExit = 1 && ideJson.Contains "BL7006")
        "ide check / ide serve: 200,000 nested tuples are a BL7006 payload" (if ideJson.Length > 200 then ideJson.Substring(0, 200) else ideJson)

    let replDir = Path.Combine(Path.GetTempPath(), $"blade-stackguard-{Environment.ProcessId}")
    Directory.CreateDirectory replDir |> ignore
    (try
        let session = Blade.ReplSession.ReplSession(replDir)
        try
            let r1 = Runtime.runOnLargeStack (fun () -> session.EvalOnce (parens 400000))
            let r2 = Runtime.runOnLargeStack (fun () -> session.EvalOnce "let y: Int64 = 41 + 1\ny")
            record (not r1.Kept && (r1.Diagnostics |> List.exists (fun d -> d.Code = StackGuard.Code)))
                "REPL: a cell too deep for the compiler is rejected with BL7006"
                (r1.Diagnostics |> List.map (fun d -> $"{d.Code} {d.Message}") |> String.concat "; ")
            record (r2.Kept && (r2.Bindings |> List.exists (fun b -> b.Value.Contains "42")))
                "REPL: the session survives and evaluates the next cell" (r2.Stdout + r2.Stderr)
        finally
            session.Cleanup()
     with ex -> record false "REPL session" ex.Message)
    (try Directory.Delete(replDir, true) with _ -> ())

    let interpR =
        // the plans read in the lowering's own flow, installed where the interpreter runs
        match Runtime.runOnLargeStack (fun () -> (fst (Lowering.lowerCaptured runawayRecursion), Blade.OptimizePlans.plans ())) with
        | (Ok ir, plans) ->
            let r = Blade.Tests.Runner.withLoweredPlans plans (fun () -> Interp.Run.runProgram ir "runaway" Interp.Value.defaultLimits)
            // the transport check (lead ruling L27)
            Blade.Tests.Runner.requirePlanTransport r
            Some r
        | (Error _, _) -> None
    record (match interpR with
            | Some r -> r.ExitCode = Interp.Run.ExitPanic && r.Stderr.Contains "BL8017" && r.Stderr.Contains "overflowed its stack"
            | None -> false)
        "interpreter: a runaway user recursion is the run-time panic BL8017, not a dead process"
        (match interpR with Some r -> (r.Stderr.Split('\n') |> Array.truncate 3 |> String.concat " / ") | None -> "did not lower")

    // (c) THE CLI VERBS, as subprocesses.
    let dir = Path.Combine(Path.GetTempPath(), $"blade-stackguard-cli-{Environment.ProcessId}")
    Directory.CreateDirectory dir |> ignore
    (try
        let deepFile = Path.Combine(dir, "deep.blade")
        File.WriteAllText(deepFile, parens 400000)
        for verb in [ "check"; "emit"; "plan"; "run" ] do
            let (code, _, err) = runSelf [ verb; deepFile ] [] dir
            record (code = 1 && err.Contains "error[BL7006]" && err.Contains "--> " && err.Contains " | ")
                $"blade {verb}: a program too deep for the compiler is BL7006 with its snippet, exit 1"
                ($"exit {code}; " + (err.Split('\n') |> Array.truncate 2 |> String.concat " / "))
        let runaway = Path.Combine(dir, "runaway.blade")
        File.WriteAllText(runaway, runawayRecursion)
        if not (gppOnPath ()) then
            skip "blade run: a compiled program's stack overflow is BL8017" "g++ is not on PATH"
        else
            for (lane, env) in [ ("C++", []); ("LLVM", [ ("BLADE_LLVM", "1") ]) ] do
                let (code, out, err) = runSelf [ "run"; runaway; "--no-cache" ] env dir
                let all = out + err
                let sentence = "error[BL8017]: the program overflowed its stack: unbounded or very deep recursion"
                let count (s: string) = (all.Split([| s |], StringSplitOptions.None)).Length - 1
                // the program's own report names the recursing function (its frame is kept: `/ n` can panic);
                // `blade run` adds the note without printing the sentence a second time
                record (code = stackOverflowExit && count sentence = 1 && all.Contains "in `f`, still recursing"
                        && all.Contains "(the declaration of `f`)" && all.Contains "runaway.blade:" && all.Contains "= note:")
                    $"blade run ({lane} lane): a compiled program's stack overflow is BL8017, once, naming `f` and its declaration"
                    ($"exit {code}; " + (all.Replace("\r", "").Split('\n') |> Array.filter (fun l -> l.Contains "BL8017" || l.Contains "`f`" || l.Contains "note:") |> String.concat " / "))
            // The interpreter's report and the compiled one open with the SAME line.
            match interpR with
            | Some r ->
                let first (s: string) = s.Replace("\r", "").Split('\n') |> Array.tryFind (fun l -> l.StartsWith "error[BL8017]") |> Option.defaultValue ""
                let (_, out, err) = runSelf [ "run"; runaway ] [] dir
                let compiled = first ((out + err).Replace("[stderr]: ", "\n"))
                record (compiled <> "" && first r.Stderr = compiled)
                    "BL8017 reads alike: the interpreter's panic line and the compiled program's are the same line"
                    $"interp: {first r.Stderr} | compiled: {compiled}"
            | None -> ()
            // A recursion whose own frame is resolved away (Int64 `+` cannot panic): the report names what it can.
            let elided = Path.Combine(dir, "elided.blade")
            File.WriteAllText(elided, "function f(n: Int64) -> Int64 = f(n + 1) + f(n + 2)\nlet x = f(1)\n")
            let (code, out, err) = runSelf [ "run"; elided; "--no-cache" ] [] dir
            let all = out + err
            record (code = stackOverflowExit && all.Contains "error[BL8017]" && not (all.Contains "in `f`, still recursing"))
                "blade run: a recursion with no kept frame is BL8017 and does not claim a function it cannot see"
                ($"exit {code}; " + (all.Replace("\r", "").Split('\n') |> Array.filter (fun l -> l.Contains "BL8017" || l.Contains "`") |> String.concat " / "))
     finally
        (try Directory.Delete(dir, true) with _ -> ()))

    printFooter blockName [ $"{passed} passed"; $"{failed} failed"; $"{skipped} skipped" ]
    { Block = blockName; Passed = passed; Failed = failed; Skipped = skipped; FailedNames = names }
