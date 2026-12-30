// The NaN rule (decision G848, BLADE_NAN_POISON, off by default; docs/plans/plan-nan-poison.md).
//
// `blade test nan-poison`. The programs are tests/nan-poison/*.blade, in the corpus's own pin grammar: one for each row of the
// plan's tables of stores (2.1) and of decisions (2.2), and one for each thing that is NOT a store. They stand
// outside tests/corpus because the rule is off there. When the default turns on they move in.
//
//   * Each runs with the rule on in the interpreter and in the C++ lane, against its pins.
//   * With the rule off no program's C++ holds a test.
//   * A loop whose only stop is the test has no branch out of it, and a test that a later one covers is gone.
//
// The compiled half needs g++.
module Blade.Tests.NanPoisonTests

open System
open System.IO
open Blade
open Blade.Lowering
open Blade.Tests.TestHarness

let private withEnv (var: string) (value: string | null) (f: unit -> 'a) : 'a =
    let prior = Environment.GetEnvironmentVariable var
    Environment.SetEnvironmentVariable(var, value)
    try f () finally Environment.SetEnvironmentVariable(var, prior)

let private pinsOf (keyword: string) (source: string) =
    source.Replace("\r\n", "\n").Split '\n'
    |> Array.choose (fun l -> if l.StartsWith $"// {keyword}: " then Some (l.Substring(keyword.Length + 5).Trim()) else None)
    |> List.ofArray

/// The first pin the interpreter's run does not hold, or None.
let private interpMiss (source: string) (r: Blade.Interp.Run.InterpResult) : string option =
    let aborts = pinsOf "ABORT" source
    let lines = r.Stdout.Replace("\r\n", "\n").Split '\n'
    if r.ExitCode = Blade.Interp.Run.ExitUnsupported then Some $"the interpreter declines the program: {r.Stderr.Trim()}"
    elif not aborts.IsEmpty && r.ExitCode = 0 then Some "ran to its end"
    elif aborts.IsEmpty && r.ExitCode <> 0 then Some $"stopped: {r.Stderr.Trim()}"
    else
        (aborts |> List.tryFind (fun p -> not (r.Stderr.Contains p)))
        |> Option.orElse (pinsOf "EXPECT" source |> List.tryFind (fun p -> not (lines |> Array.contains p)))
        |> Option.map (fun p -> $"wanted `{p}`; stdout: {r.Stdout.Trim()}; stderr: {r.Stderr.Trim()}")

/// A program whose loops are the kinds a test must not slow: a map, a nest, a sum, a maximum, a chain of maps.
let private loops = """let static n = 1003
let a: Array<Float64 like Idx<n>> = Float64(0..n)
let b = 1.5 * a
let d = method_for(zip(a, b)) <@> lambda(x, y) -> x - y |> compute
type R = Idx<31>
type C = Idx<103>
let m = method_for(range<R, C>) <@> lambda(i, j) -> a(i) - b(j) |> compute
let s = reduce(a - b, (+))
let mx = reduce(a - b, lambda(p, q) -> if p > q then p else q, 0.0)
function f(x: Array<Float64 like Idx<n>>, y: Array<Float64 like Idx<n>>) -> Array<Float64 like Idx<n>> = {
    let q = method_for(zip(x, y)) <@> lambda(u, v) -> u - v |> compute
    let r = method_for(q) <@> lambda(u) -> u - 2.0 * u |> compute
    r
}
let c = f(a, b)
"""

let private emitCpp (source: string) : Result<string, string> =
    match lower source with
    | Error e -> Error $"lower: {e}"
    | Ok ir ->
        let (cpp, _) = CodeGen.genSelfContainedProgramFromIR ir "nan_poison"
        CodeGen.takeUnhandledIRNodeDiagnostics () |> ignore
        Ok cpp

/// The lines of `cpp` that stop on a NaN inside a loop that is not a second run (`if (BLADE_UNLIKELY(..`): the
/// slow copy of a replayed block or fold holds them, no other loop may.
let private stopsInLoops (cpp: string) : string list =
    let mutable depth = 0
    let mutable loopsAt : int list = []
    let mutable slowAt : int option = None
    [ for l in cpp.Replace("\r\n", "\n").Split '\n' do
        let t = l.Trim()
        if slowAt.IsNone && not loopsAt.IsEmpty && t.Contains "blade_rt::nan_test(" && not (t.StartsWith "//") then yield t
        if slowAt.IsNone && t.StartsWith "if (BLADE_UNLIKELY(" && t.Contains "{" then slowAt <- Some depth
        if t.StartsWith "for (" then loopsAt <- depth :: loopsAt
        for ch in t do
            if ch = '{' then depth <- depth + 1
            elif ch = '}' then
                depth <- depth - 1
                loopsAt <- loopsAt |> List.filter (fun d -> d < depth)
                (match slowAt with Some d when depth <= d -> slowAt <- None | _ -> ()) ]

let runNanPoisonTests () : BlockResult =
    let blockName = "The NaN rule (BLADE_NAN_POISON)"
    printHeader blockName
    let mutable passed, failed = 0, 0
    let mutable names : string list = []
    let check (name: string) (problem: string option) =
        match problem with
        | None -> passed <- passed + 1
        | Some why ->
            failed <- failed + 1
            names <- names @ [ name ]
            printfn "  FAIL %s\n       %s" name why
    let dir = Path.Combine("tests", "nan-poison")
    let programs =
        if not (Directory.Exists dir) then []
        else Directory.GetFiles(dir, "*.blade") |> Array.sort |> Array.map (fun f -> ((Blade.Nullness.fileName f).Replace (".blade", ""), File.ReadAllText f)) |> List.ofArray
    check "the programs of tests/nan-poison are found (run from the repo root)" (if programs.Length >= 60 then None else Some $"{programs.Length} programs")
    // ---- on: the interpreter
    withEnv "BLADE_NAN_POISON" "on" (fun () ->
        for (name, source) in programs do
            if (pinsOf "ERROR" source).IsEmpty then
                match lower source with
                | Error e -> check $"interpreter: {name}" (Some $"lower: {e}")
                | Ok ir ->
                    let r = Blade.Interp.Run.runProgram ir name Blade.Interp.Value.defaultLimits
                    check $"interpreter: {name}" (interpMiss source r)
        // the LLVM lane, where it takes the program: its module holds the stop and the vector copy of the loop
        check "the LLVM lane tests a map's cells, in a loop with one exit first"
            (match lower "let a: Array<Float64 like Idx<1000>> = Float64(0..1000)\nlet d = method_for(a) <@> lambda(x) -> x / (x + 1.0) - x |> compute\n" with
             | Error e -> Some e
             | Ok ir ->
                match Blade.EmitLlvm.tryEmitProgram ir with
                | Error why -> Some $"declined: {why}"
                | Ok text when not (text.Contains "a NaN would be stored in 'd'") -> Some "the module holds no test"
                | Ok text -> if text.Contains "note1.loop.cond" then None else Some "the loop has no copy that only notes a NaN")
        check "the LLVM lane stores an outer product before it prints it"
            (match lower "let a: Array<Float64 like Idx<3>> = [1.0, 2.0, 3.0]\nlet c = a [*] a\n" with
             | Error e -> Some e
             | Ok ir ->
                match Blade.EmitLlvm.tryEmitProgram ir with
                | Error why -> Some $"declined: {why}"
                | Ok text ->
                    let lastTest, firstPrint = text.LastIndexOf " = fcmp uno ", text.IndexOf "call void @blade_print"
                    if lastTest < 0 then Some "the module holds no test"
                    elif firstPrint < lastTest then Some "a cell is tested while the array is printed"
                    else None)
        check "no loop of a map, a nest, a sum, a maximum or a chain stops inside itself"
            (match emitCpp loops with
             | Error e -> Some e
             | Ok cpp when not (cpp.Contains "nan_test(") -> Some "the program holds no test at all"
             | Ok cpp -> (match stopsInLoops cpp with [] -> None | ls -> Some (String.concat " | " ls)))
        check "a test that a later one covers is dropped, and the later one names both stores"
            (match emitCpp loops with
             | Error e -> Some e
             | Ok cpp -> if cpp.Contains "a NaN would be stored in 'q' or" then None else Some "no test names `q` and the array made of it")
        withEnv "BLADE_NAN_PROVE" "0" (fun () ->
            check "BLADE_NAN_PROVE=0 keeps every test"
                (match emitCpp loops with
                 | Error e -> Some e
                 | Ok cpp -> if cpp.Contains "a NaN would be stored in 'q' or" then Some "a covered test was dropped" else None)))
    // ---- trace: the operation that made the NaN, in both lanes; and the NaNs a program threw away
    withEnv "BLADE_NAN_POISON" "trace" (fun () ->
        for (what, source, wanted) in
            [ ("a quotient", "let z: Float64 = 0.0\nlet y = z / z\n", "(made by 0.0 / 0.0")
              ("a root in a kernel", "let a: Array<Float64 like Idx<2>> = [1.0, 2.0]\nlet r = method_for(a) <@> lambda(x) -> sqrt(1.5 - x) |> compute\n", "(made by sqrt(-0.5)")
              ("an infinity, spelled as Blade prints it", "let z: Float64 = 0.0\nlet i = 1.0 / z\nlet y = i - i\n", "(made by inf - inf")
              ("a decision in a kernel", "let a: Array<Float64 like Idx<2>> = [0.0, 2.0]\nlet r = method_for(a) <@> lambda(x) -> (if x / x > 0.5 then 1.0 else 2.0) |> compute\n", "(made by 0.0 / 0.0")
              ("one thrown away", "let z: Float64 = 0.0\nfunction f(x: Float64) -> Float64 = {\n    let r = x / x\n    if x == 0.0 then 1.0 else r\n}\nlet y = f(z)\n", "nan-poison: 1 NaNs were made and thrown away") ] do
            check $"trace, interpreter: {what}"
                (match lower source with
                 | Error e -> Some e
                 | Ok ir ->
                    let r = Blade.Interp.Run.runProgram ir "trace" Blade.Interp.Value.defaultLimits
                    if r.Stderr.Contains wanted then None else Some $"wanted `{wanted}`: {r.Stderr.Trim()}")
            check $"trace, C++ text: {what}"
                (match emitCpp source with
                 | Error e -> Some e
                 | Ok cpp -> if cpp.Contains "blade_rt::nan_traced(" then None else Some "no operation is looked at"))
    // `x != x` is the test, and these flags delete it
    check "no build flag lets the C++ compiler assume that there is no NaN"
        (let flags = Blade.Build.optFlags () + " " + Blade.Build.llvmOptFlags ()
         [ "-ffast-math"; "-ffinite-math-only"; "-Ofast" ] |> List.tryFind flags.Contains)
    // ---- off: nothing of the rule is in the text
    withEnv "BLADE_NAN_POISON" null (fun () ->
        for (name, source) in programs do
            if (pinsOf "ERROR" source).IsEmpty then
                check $"off: {name} holds no test"
                    (match emitCpp source with
                     | Error _ -> None
                     | Ok cpp -> if cpp.Contains "nan_test(" || cpp.Contains "is_nan(" || cpp.Contains "BL8018" then Some "its C++ holds a test" else None))
    // ---- on: compiled, against the same pins, with the interpreter's sentence
    let compiled =
        withEnv "BLADE_NAN_POISON" "on" (fun () ->
            let titled = programs |> List.map (fun (name, source) -> (pinsOf "TEST" source |> List.tryHead |> Option.defaultValue name, source))
            Blade.Tests.Runner.runTestCategoryFull "The NaN rule, compiled" titled (Path.Combine("generated_cpp_tests", "nan_poison")))
    printFooter blockName [ $"{passed} passed"; $"{failed} failed" ]
    { Block = blockName; Passed = passed + compiled.Passed; Failed = failed + compiled.Failed; Skipped = compiled.Skipped
      FailedNames = names @ compiled.FailedNames }
