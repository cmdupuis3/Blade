// Test sources live on disk in tests/corpus (audit §2.3 / Phase 0.1: the
// corpus doubles as the differential oracle for the rewrite). This module
// only names the categories; edit the .blade files to change tests.
module Blade.Tests.Functions

open System
open Blade.Tests.Corpus
open Blade.Tests.TestHarness

/// Functions and captures
let functionTests = category "functions"

// ============================================================================
// Factory flat emission (pure codegen string checks; no toolchain, always run)
// ============================================================================
//
// The chained factory sugar (`plot(x)(20 : levels)(3 : cmap)`) and by-nominal
// argument routing elaborate at the SURFACE level, before typing — so after
// elaboration there must be EXACTLY one call node: no intermediate partial
// applications in the IR, no std::function residue in the emitted C++, and a
// chain must emit byte-identically to the flat spelling it is sugar for.
// Corpus tests verify the VALUES; these pin the EMISSION SHAPE, which a
// value check cannot see (a materialized-then-invoked partial application
// computes the same numbers).

/// Count non-overlapping occurrences of `needle` in `hay`.
let private countOccurrences (hay: string) (needle: string) : int =
    let mutable i = hay.IndexOf needle
    let mutable n = 0
    while i >= 0 do
        n <- n + 1
        i <- hay.IndexOf(needle, i + needle.Length)
    n

/// Source -> generated C++ (same lower+codegen path OmpTests pins pragmas
/// through). The captured-diagnostics form so a stray warning cannot leak
/// unattributed into the suite output.
///
/// Shared (not private) so other emission-shape blocks compiled after this one
/// -- Test_Sqlish's gather-elision pins -- reach the same path rather than
/// re-deriving it. Every function is WRITTEN (withUncalled): these blocks read
/// how a body is emitted, whether or not the program ends up calling it.
let cppOf (name: string) (src: string) : Result<string, string> =
    try
        match fst (Blade.Lowering.lowerCaptured src) with
        | Error e -> Error ($"lower: {e}")
        | Ok ir -> Ok (withUncalled (fun () -> fst (Blade.CodeGen.genSelfContainedProgramFromIR ir name)))
    with ex -> Error ($"codegen raised: {ex.Message}")

/// The same, exactly as a build gets it: the functions nothing names left out.
let private cppWritten (name: string) (src: string) : Result<string, string> =
    try
        match fst (Blade.Lowering.lowerCaptured src) with
        | Error e -> Error ($"lower: {e}")
        | Ok ir -> Ok (fst (Blade.CodeGen.genSelfContainedProgramFromIR ir name))
    with ex -> Error ($"codegen raised: {ex.Message}")

let runFactoryFlattenTests () : BlockResult =
    printHeader "Factory Flat Emission"
    let mutable passed = 0
    let mutable failed = 0
    let mutable failedNames : string list = []
    let ok name detail =
        passed <- passed + 1
        resultLine Pass name detail
    let fail name detail =
        failed <- failed + 1
        failedNames <- failedNames @ [name]
        resultLine Fail name detail
    let check name cond detail =
        if cond then ok name detail else fail name detail
    let header =
        "Unit levels: 1\n\
         Unit cmap: 1\n\
         function plot(x: Float64, n: Float64<levels> = 10.0, c: Float64<cmap> = 0.0) -> Float64 = x + n * 100.0 + c * 7.0\n"
    let flat    = header + "let d = plot(1.0, 2.0: levels, 3.0: cmap)\n"
    let chained = header + "let d = plot(1.0)(2.0: levels)(3.0: cmap)\n"
    let swapped = header + "let d = plot(1.0)(3.0: cmap)(2.0: levels)\n"
    // One program name for all three so the generated text can be compared
    // byte for byte.
    match cppOf "factory_flat" flat, cppOf "factory_flat" chained, cppOf "factory_flat" swapped with
    | Ok cf, Ok cc, Ok cs ->
        check "chained call emits byte-identical C++ to the flat call" (cc = cf) ""
        check "swapped-order chain emits byte-identical C++ too" (cs = cf) ""
        // Exactly one CALL: "plot(" appears three times — prototype,
        // definition, the single call in main. A materialized partial
        // application would add call sites (or std::function wrappers).
        check "exactly one plot(...) call in the emitted C++"
            (countOccurrences cf "plot(" = 3)
            ($"""{(countOccurrences cf "plot(")} occurrences (prototype + definition + 1 call = 3)""")
        check "no std::function residue (no materialized partial application)"
            (not (cc.Contains "std::function"))
            ""
        check "no eta-expansion residue (__pa wrapper params)"
            (not (cc.Contains "__pa"))
            ""
    | a, b, c ->
        let describe = function Ok _ -> "ok" | Error e -> e
        fail "factory emission sources lower + generate"
            ($"flat: {(describe a)}; chained: {(describe b)}; swapped: {(describe c)}")
    { Block = "Factory Flat Emission"
      Passed = passed
      Failed = failed
      Skipped = 0
      FailedNames = failedNames }

// ============================================================================
// Closure capture emission (pure codegen string checks; no toolchain)
// ============================================================================
//
// A closure VALUE copies its captures (`[=] ... mutable`) so it can outlive
// the frame that made it; a consumer-local kernel wrapper keeps `[&]`; a
// closure sharing a REBOUND local keeps `[&]` (the type checker keeps it from
// escaping); one sharing a REBOUND module binding references that binding and
// copies the rest (gap G778). The corpus pins the values (functions/330-340,
// 1616-1618); only the emitted
// text shows which capture each site chose -- a `[&]` closure over a live
// frame prints the same numbers as a `[=]` one.
//
// CALLABLES (CodeGen.settleCallables). A closure the program only ever CALLS is a
// plain C++ lambda (`auto`), whose call g++ inlines; one used as a value, one
// that names itself and one of a `where repro` function keep their declared
// std::function type. Handing one by name to a function that only calls it is a
// call: the parameter's type is a template's (functions/1935, gap G1152). A function nothing names is not written, and a written
// file-scope one is `static`. The corpus pins the values (functions/1341-1347,
// multifile/254, structs/070); both spellings print the same numbers.
let private callableEmissionChecks (check: string -> bool -> string -> unit) : unit =
    let linesOf (cpp: string) = cpp.Replace("\r\n", "\n").Split '\n' |> Array.map _.Trim()
    /// The line that defines the closure `name` (its declarator before ` = [`).
    let closureLine (name: string) (lines: string[]) =
        lines |> Array.tryFind (fun l -> l.Contains $" {name} = [") |> Option.defaultValue "<no such line>"
    let expect (program: string) (src: string) (checks: string[] -> (string * bool * string) list) =
        match cppWritten program src with
        | Error e -> check $"{program}: lowers + generates" false e
        | Ok cpp -> for (name, ok, detail) in checks (linesOf cpp) do check name ok detail
    let data = "let xs: Array<Float64 like Idx<3>> = [1.0, 2.0, 4.0]\nlet k: Float64 = 2.0\n"
    expect "callable_called"
        (data
         + "function scaled(x: Float64) -> Float64 = x * k\n"
         + "let ys = method_for(xs) <@> lambda(x) -> scaled(x) + 1.0 |> compute\n")
        (fun lines ->
            [ "a capturing function only called is a plain lambda",
              (closureLine "scaled" lines).StartsWith "auto scaled = [&](double x) -> double {", closureLine "scaled" lines
              "a program of plain calls has no std::function",
              not (lines |> Array.exists (fun l -> l.Contains "std::function")), "" ])
    let hasLine (start: string) (lines: string[]) = lines |> Array.exists (fun l -> l.StartsWith start)
    expect "callable_handed"
        (data
         + "function shifted(x: Float64) -> Float64 = x + k\n"
         + "function ap(f: Float64 -> Float64, x: Float64) -> Float64 = f(x) * 2.0\n"
         + "function through(f: Float64 -> Float64, x: Float64) -> Float64 = ap(f, x) + 1.0\n"
         + "let r = through(shifted, 1.0) + ap(shifted, 2.0)\n")
        (fun lines ->
            [ "a capturing function handed to functions that only call it is a plain lambda",
              (closureLine "shifted" lines).StartsWith "auto shifted = [&](double x) -> double {", closureLine "shifted" lines
              "the functions it is handed to take its own type",
              hasLine "template <class __Fn0> static double ap(__Fn0 f, double x) {" lines
              && hasLine "template <class __Fn0> static double through(__Fn0 f, double x) {" lines
              && not (lines |> Array.exists (fun l -> l.Contains "std::function")),
              lines |> Array.filter (fun l -> l.Contains " ap(" || l.Contains " through(") |> String.concat " | " ])
    expect "callable_step"
        (System.IO.File.ReadAllText (System.IO.Path.Combine("tests", "corpus", "functions", "1935_closures_handed_to_functions_are_called_directly.blade")))
        (fun lines ->
            let steps = lines |> Array.filter (fun l -> l.Contains "__lambda_" && l.Contains "& side" && l.EndsWith "{")
            [ "a recursion's step takes the block's closure under its own type",
              steps.Length > 0 && steps |> Array.forall (fun l -> l.StartsWith "template <class __Fn"), String.concat " | " steps
              "a function also handed a declared function, or that picks between two, keeps std::function",
              hasLine "static double mixed(std::function<double(double)> f, double x) {" lines
              && hasLine "static double chosen(std::function<double(double)> f, double x) {" lines,
              lines |> Array.filter (fun l -> l.Contains " mixed(" || l.Contains " chosen(") |> String.concat " | " ])
    expect "callable_value"
        (data
         + "function shifted(x: Float64) -> Float64 = x + k\n"
         + "function ap(f: Float64 -> Float64, x: Float64) -> Float64 = {\n    let g = if x > 0.0 then f else f\n    g(x) * 2.0\n}\n"
         + "let ys = method_for(xs) <@> lambda(x) -> shifted(x) * 3.0 |> compute\n"
         + "let r = ap(shifted, 1.0)\n")
        (fun lines ->
            [ ("a capturing function also passed as a value keeps std::function",
              (closureLine "shifted" lines).StartsWith "std::function<double(double)> shifted = [&](double x) -> double {", closureLine "shifted" lines) ])
    expect "callable_recursive"
        "let base: Int64 = 3\n\
         function climb(n: Int64) -> Int64 = if n <= 0 then base else n + climb(n - 1)\n\
         function twice(n: Int64) -> Int64 = climb(n) * 2 + base\n\
         let r = twice(4)\n"
        (fun lines ->
            [ "a self-recursive capturing function keeps std::function",
              (closureLine "climb" lines).StartsWith "std::function<int64_t(int64_t)> climb = [&](int64_t n) -> int64_t {", closureLine "climb" lines
              "its caller is a plain lambda",
              (closureLine "twice" lines).StartsWith "auto twice = [&](int64_t n) -> int64_t {", closureLine "twice" lines ])
    expect "callable_repro"
        (data
         + "function kept(x: Float64) where repro -> Float64 = x * k\n"
         + "let ys = method_for(xs) <@> lambda(x) -> kept(x) + 1.0 |> compute\n")
        (fun lines ->
            [ ("a `where repro` capturing function keeps std::function",
              (closureLine "kept" lines).StartsWith "std::function<double(double)> kept = [&](double x) -> double {", closureLine "kept" lines) ])
    expect "callable_let_lambda"
        (data
         + "function neg(x: Float64) -> Float64 = -x\n"
         + "function ap(f: Float64 -> Float64, x: Float64) -> Float64 = f(x)\n"
         + "let called = lambda(x: Float64) -> x * k\n"
         + "let handed = lambda(x: Float64) -> x - k\n"
         + "let r = called(3.0) + handed(1.0) + ap(handed, 5.0) + ap(neg, 1.0)\n")
        (fun lines ->
            [ "a let-bound lambda only called is a plain lambda copying its captures",
              (closureLine "called" lines).StartsWith "auto called = [=](double x) mutable {", closureLine "called" lines
              "a let-bound lambda also passed keeps std::function",
              (closureLine "handed" lines).StartsWith "std::function<double(double)> handed = [=](double x) mutable {", closureLine "handed" lines ])
    expect "callable_uncalled"
        (data
         + "function used(x: Float64) -> Float64 = x * x + 1.0\n"
         + "function uncalled_helper(x: Float64) -> Float64 = x - 7.5\n"
         + "function uncalled_fn(x: Float64) -> Float64 = uncalled_helper(x) * 3.0\n"
         + "function uncalled_capturing(x: Float64) -> Float64 = uncalled_fn(x) * k\n"
         + "let r = used(xs(1))\n")
        (fun lines ->
            let naming (name: string) =
                lines |> Array.filter (fun l -> Text.RegularExpressions.Regex.IsMatch(l, @"\b" + name + @"\b"))
            [ "a called file-scope function has internal linkage",
              lines |> Array.contains "static double used(double x);" && lines |> Array.contains "static double used(double x) {",
              String.concat " | " (naming "used")
              "functions nothing names are not written, with the functions only they name",
              [ "uncalled_fn"; "uncalled_capturing"; "uncalled_helper" ] |> List.forall (naming >> Array.isEmpty),
              [ "uncalled_fn"; "uncalled_capturing"; "uncalled_helper" ] |> List.map (naming >> String.concat " | ") |> String.concat " | " ])
    expect "struct_literal"
        "struct P {\n    a: Float64,\n    b: Float64\n}\nlet p = P { b = 2.0, a = 1.0 }\n"
        (fun lines ->
            [ ("a struct literal is positional, in declaration order",
              lines |> Array.contains "P p = P { 1.0, 2.0 };",
              (lines |> Array.tryFind (fun l -> l.StartsWith "P p") |> Option.defaultValue "<no such line>")) ])
    // The census of a function that is not written: every `[omp]` line of the
    // whole emission is still in the text, and the function is not.
    let prior = Environment.GetEnvironmentVariable "BLADE_OMP_THREADS"
    Environment.SetEnvironmentVariable("BLADE_OMP_THREADS", "1")
    try
        let src =
            data
            + "function never(v: Array<Float64 like Idx<3>>) -> Array<Float64 like Idx<3>> =\n"
            + "    method_for(v) <@> lambda(x) where omp -> x * 2.0 |> compute\n"
        let census (cpp: string) = linesOf cpp |> Array.filter (fun l -> l.Contains "[omp] requested but emitted serial") |> Array.length
        match cppOf "callable_census" src, cppWritten "callable_census" src with
        | Ok all, Ok written ->
            check "a function that is not written leaves its [omp] census lines"
                (census all > 0 && census written = census all && not (written.Contains " never("))
                $"{census all} line(s) in the whole emission, {census written} written"
        | Error e, _ | _, Error e -> check "a function that is not written leaves its [omp] census lines" false e
    finally Environment.SetEnvironmentVariable("BLADE_OMP_THREADS", prior)

let runClosureCaptureEmissionTests () : BlockResult =
    printHeader "Closure Capture Emission"
    let mutable passed = 0
    let mutable failed = 0
    let mutable failedNames : string list = []
    let check name cond detail =
        if cond then
            passed <- passed + 1
            resultLine Pass name detail
        else
            failed <- failed + 1
            failedNames <- failedNames @ [name]
            resultLine Fail name detail
    let src =
        "function mk(i: Int64) = lambda(j: Int64) -> Float64(i * 10 + j)\n"
        + "function relay(i: Int64) = {\n"
        + "    let f = lambda(j: Int64) -> i + j\n"
        + "    f\n"
        + "}\n"
        + "function weighted(v: Array<Float64 like Idx<4>>, s: Float64) = reduce(v, lambda(a, b) -> a + b * s)\n"
        + "function tally(x: Float64) = {\n"
        + "    let mut seen: Float64 = 0.0\n"
        + "    let bump = lambda(d: Float64) -> {\n"
        + "        seen = seen + d\n"
        + "        seen\n"
        + "    }\n"
        + "    bump(x) + bump(x)\n"
        + "}\n"
        + "let r = mk(2)(3)\n"
        + "let r2 = relay(4)(5)\n"
        + "let r3 = weighted([1.0, 2.0, 3.0, 4.0], 0.5)\n"
        + "let r4 = tally(Float64(1.5))\n"
    match cppOf "closure_capture" src with
    | Ok cpp ->
        let lines = cpp.Split('\n') |> Array.map _.Trim()
        let lineWith (needle: string) = lines |> Array.tryFind (fun l -> l.Contains needle)
        let show = function Some (l: string) -> l | None -> "<no such line>"
        // The returned closure: its own copy of `i`.
        let ret = lineWith "return __lambda_" |> Option.filter (fun l -> l.StartsWith "return [")
        check "a returned closure copies its captures ([=] ... mutable)"
            (match ret with Some l -> l.StartsWith "return [=](int64_t j) mutable {" | None -> false)
            (show ret)
        // The let-bound closure that is then returned: same rule.
        let letBound = lines |> Array.tryFind (fun l -> l.Contains "= [" && l.Contains "(int64_t j)" && not (l.StartsWith "return"))
        check "a let-bound closure value copies its captures"
            (match letBound with Some l -> l.Contains "= [=](int64_t j) mutable {" | None -> false)
            (show letBound)
        // The reduce kernel: consumer-local, by reference.
        let wrap = lineWith "auto __wrap_" |> Option.filter (fun l -> l.Contains ", s)")
        check "a non-escaping kernel wrapper keeps [&]"
            (match wrap with Some l -> l.Contains "= [&](double a, double b) { return __lambda_" | None -> false)
            (show (lineWith "auto __wrap_"))
        // The closure sharing the reassigned `seen`: by reference.
        let shared = lines |> Array.tryFind (fun l -> l.Contains "(double d)" && l.Contains "= [")
        check "a closure over a reassigned binding keeps [&]"
            (match shared with Some l -> l.Contains "= [&](double d) {" | None -> false)
            (show shared)
        check "no closure value captures by reference except the shared one"
            (lines |> Array.filter (fun l -> l.Contains "[&](" && l.Contains "return __lambda_" && not (l.Contains "__wrap_"))
                   |> Array.length = 1)
            ""
    | Error e ->
        check "closure capture source lowers + generates" false e
    // Gap G778: a reassigned MODULE binding is shared, the maker's parameter copied.
    let shared =
        "let mut base: Int64 = 1\n"
        + "base = 2\n"
        + "function mk(k: Int64) = lambda(x: Int64) -> x * k + base\n"
        + "let plus = lambda(x: Int64) -> x + base\n"
        + "let r = mk(4)(1) + plus(1)\n"
    match cppOf "closure_capture_module" shared with
    | Ok cpp ->
        let lines = cpp.Split('\n') |> Array.map _.Trim()
        let ret = lines |> Array.tryFind (fun l -> l.StartsWith "return [" && l.Contains "return __lambda_") |> Option.defaultValue "<no such line>"
        check "a returned closure references a reassigned module binding and copies the rest"
            (ret.StartsWith "return [=, &base = base](int64_t x) mutable {") ret
        let plus = lines |> Array.tryFind (fun l -> l.Contains " plus = [") |> Option.defaultValue "<no such line>"
        check "a closure over nothing but a reassigned module binding keeps [&]"
            (plus.Contains " plus = [&](int64_t x) {") plus
    | Error e ->
        check "module-binding closure capture source lowers + generates" false e
    callableEmissionChecks check
    { Block = "Closure Capture Emission"
      Passed = passed
      Failed = failed
      Skipped = 0
      FailedNames = failedNames }
