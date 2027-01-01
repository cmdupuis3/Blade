// Gap G92, the OWNED MOVE: a whole-array reassignment `a = <fresh>` of an
// owned array binding frees the previous pool before the binding takes the
// fresh one (`CodeGenLoopNest.computeOwnedMoveAssigns` / `renderOwnedMove`,
// `blade plan` rule `owned-move`, BLADE_OWNED_MOVE).
//
// For the corpus witnesses memfree/050-052: the plan record (applied, or the
// decline's reason), the C++ text (the free right before the move), the
// printed values, and -- under BLADE_MEMCHECK=1 (ASan, the pool cache off)
// -- that the OUTSTANDING BLOCKS do not grow with the trip count (40 vs 4
// steps / rows), while BLADE_OWNED_MOVE=0 (the pointer move) leaks one block
// per trip. `blade test owned-move`; part of the default suite. Needs g++
// (Skipped without it); the ASan arms need the memcheck toolchain.
module Blade.Tests.OwnedMoveTests

open System
open System.IO
open System.Diagnostics
open Blade
open Blade.Lowering
open Blade.Tests.TestHarness

let private pinEnv (name: string) (value: string | null) =
    let prior = Environment.GetEnvironmentVariable(name)
    Environment.SetEnvironmentVariable(name, value)
    { new IDisposable with
        member _.Dispose() = Environment.SetEnvironmentVariable(name, prior) }

let private runProc (exe: string) (timeoutMs: int) =
    let psi = ProcessStartInfo(exe, "")
    psi.RedirectStandardOutput <- true
    psi.RedirectStandardError <- true
    psi.UseShellExecute <- false
    psi.CreateNoWindow <- true
    use proc = Blade.Nullness.startProcess psi
    let o = Blade.Runtime.readToEndOffPool proc.StandardOutput
    let e = Blade.Runtime.readToEndOffPool proc.StandardError
    if proc.WaitForExit(timeoutMs) then Ok (proc.ExitCode, o.Result, e.Result)
    else
        (try proc.Kill(true) with _ -> ())
        Error "timed out"

// ---- G54: every return shape against every use of a captured array ----------
// `computeScopeEscapes` (CodeGenLoopNest.fs) spares the arrays a function's result
// may still name and frees the others. The rule is argued there; this block runs it
// over the product of the ways a function can use a local array `w` and the ways it
// can return, each function called a few times under ASan: an early free is an ASan
// report, a leak is a block count that grows with the calls. The leaks that remain
// are pinned as counts, so a new one, or one that is gone, shows.
module private ReturnShapes =
    let prelude (trips: int) =
        $"""type I = Idx<4>
type One = Idx<1>
type Two = Idx<2>
type A = Array<Float64 like I>
type F = Float64 -> Float64
type T = Idx<{trips}>
struct Box {{ v: A, s: Float64 }}
struct Pt {{ x: Float64, y: Float64 }}
struct Cl {{ g: F }}
let a: A = [1.0, 2.0, 3.0, 4.0]
let b: A = [0.5, 0.25, 4.0, 1.0]
let mut out: Array<F like One> = [lambda(z: Float64) -> z]
function id_(u: A) -> A = u
function fresh(u: A) -> A = u + 1.0
function app(f: F, z: Float64) -> Float64 = f(z) + 1.0
function keep(f: F) -> F = f
function maps(f: F, u: A) -> A = method_for(u) <@> f |> compute
function stash(o: mut Array<F like One>, f: F) -> Float64 = {{
    o(0) = f
    0.0
}}
"""
    /// (name, statements before the return, the number E that reads `w`)
    let uses =
        [
          "read", "", "w(1)"
          "fold", "", "reduce(w, (+))"
          "capfold", "", "reduce(u, lambda(p, q) -> p + q * w(0), 0.0)"
          "mapfold", "", "reduce(method_for(range<I>) <@> lambda(i) -> w(i) * 2.0, (+))"
          "iife", "", "(lambda(z: Float64) -> z * w(1))(3.0)"
          "local", "    let k = lambda(z: Float64) -> z * w(1)\n", "k(3.0)"
          "localfn", "    function k(z: Float64) -> Float64 = z * w(1)\n", "k(3.0)"
          "arg", "    let k = lambda(z: Float64) -> z * w(1)\n", "app(k, 2.0)"
          "argil", "", "app(lambda(z: Float64) -> z * w(1), 2.0)"
          "kept", "    let k = keep(lambda(z: Float64) -> z * w(1))\n", "k(2.0)"
          "stash", "", "(stash(out, lambda(z: Float64) -> z * w(1)) + w(2))"
          "nested", "    let k = lambda(z: Float64) -> z * w(1)\n    let j = lambda(z: Float64) -> k(z) + 1.0\n", "j(3.0)"
          "nestfold", "    let k = lambda(z: Float64) -> z * w(1)\n", "reduce(method_for(u) <@> lambda(z) -> k(z) + 1.0, (+))"
          "two", "    let k = lambda(z: Float64) -> z * w(1)\n", "(reduce(method_for(u) <@> k, (+)) + reduce(method_for(b) <@> k, (+)))"
          "defer", "    let m = method_for(u) <@> lambda(z) -> z * w(1)\n", "reduce(m, (+))"
          "view", "    let g = [w, u + 0.0] |> compute\n", "reduce(g(0), (+))"
          "alias", "    let v = w\n", "v(2)"
          "comp", "    let k = (lambda(z: Float64) -> z * w(1)) >> (lambda(z: Float64) -> z + 1.0)\n", "k(2.0)" ]
    /// (name, return type, returned expression over E, the caller's number out of `r`)
    let shapes =
        [
          "scalar", "Float64", "E + 1.0", "r"
          "let", "Float64", "LETS", "r"
          "if", "Float64", "if c > 0.0 then E else 0.5", "r"
          "ifcond", "Float64", "if E > 0.0 then 1.0 else 0.5", "r"
          "match", "Float64", "match c > 0.0 with | true -> E | false -> 0.5", "r"
          "bool", "Bool", "E > 1.0", "(if r then Float64(1.0) else Float64(0.0))"
          "fma", "Float64", "fma(E, 2.0, 1.0)", "r"
          "cast", "Int64", "Int64(floor(E))", "Float64(r)"
          "tuple", "(Float64, Float64)", "(E, 2.0)", "(r[0] + r[1])"
          "tuple2", "(Float64, Float64)", "(E, E)", "(r[0] + r[1])"
          "nesttuple", "((Float64, Float64), Float64)", "((E, 1.0), 2.0)", "(r[0][0] + r[1])"
          "pt", "Pt", "Pt { x = E, y = 1.0 }", "(r.x + r.y)"
          "tuparr", "(A, Float64)", "(w, E)", "(reduce(r[0], (+)) + r[1])"
          "tuparrf", "(A, Float64)", "(fresh(u), E)", "(reduce(r[0], (+)) + r[1])"
          "box", "Box", "Box { v = w, s = E }", "(reduce(r.v, (+)) + r.s)"
          "boxu", "Box", "Box { v = u, s = E }", "(reduce(r.v, (+)) + r.s)"
          "lit", "A", "[E, 1.0, 2.0, 3.0]", "reduce(r, (+))"
          "map", "A", "method_for(u) <@> lambda(z) -> z + w(0) |> compute", "reduce(r, (+))"
          "mapE", "A", "u * E", "reduce(r, (+))"
          "w", "A", "w", "reduce(r, (+))"
          "idw", "A", "id_(w)", "reduce(r, (+))"
          "freshw", "A", "fresh(w)", "reduce(r, (+))"
          "mapsarg", "A", "maps(lambda(z: Float64) -> z * w(1), u)", "reduce(r, (+))"
          "choice", "A", "if c > 0.0 then w else u", "reduce(r, (+))"
          "closure", "F", "lambda(z: Float64) -> z + w(1)", "r(2.0)"
          "closureE", "F", "lambda(z: Float64) -> z + E", "r(2.0)"
          "keepcl", "F", "keep(lambda(z: Float64) -> z + w(1))", "r(2.0)"
          "compcl", "F", "(lambda(z: Float64) -> z + w(1)) >> (lambda(z: Float64) -> z * 2.0)", "r(2.0)"
          "clstruct", "Cl", "Cl { g = lambda(z: Float64) -> z + w(1) }", "(r.g)(2.0)"
          "cltuple", "(F, Float64)", "(lambda(z: Float64) -> z + w(1), E)", "((r[0])(2.0) + r[1])"
          "clarr", "Array<F like Two>", "[lambda(z: Float64) -> z + w(1), lambda(z: Float64) -> z * w(2)]", "(r(0)(2.0) + r(1)(3.0))"
          "sort", "A", "sort(w, lambda(z: Float64) -> 0.0 - z * w(0))", "reduce(r, (+))"
          "stack", "Array<Float64 like Two, I>", "stack(w, u)", "reduce(r(0), (+))"
          "stashret", "Float64", "stash(out, lambda(z: Float64) -> z * w(1)) + E", "r" ]
    /// Forms the C++ lane refuses today, by BL7004: a `match` arm that folds a
    /// map, and a kernel used by two folds inside another kernel's capture.
    let refused = set [ ("mapfold", "match"); ("nestfold", "match"); ("two", "match"); ("two", "mapE"); ("two", "closureE") ]
    /// One function per use for the shapes named, each called `trips` times.
    let program (wanted: string list) (trips: int) : string =
        let sb = Text.StringBuilder(prelude trips)
        let add (line: string) = sb.Append(line).Append('\n') |> ignore
        let mutable n = 0
        for (shape, retTy, ret, sink) in shapes do
            if wanted |> List.contains shape then
                for (useName, before, number) in uses do
                    if not (refused.Contains (useName, shape)) then
                        let withE (t: string) = Text.RegularExpressions.Regex.Replace(t, @"\bE\b", number.Replace("$", "$$"))
                        let (before, ret) = if ret = "LETS" then (before + "    let s = E * 2.0\n" |> withE, "s") else (before, withE ret)
                        add $"// {useName} in {shape}"
                        add $"function f{n}(u: A, c: Float64) -> {retTy} = {{\n    let w = u * 0.5 + c |> compute\n{before}    {ret}\n}}"
                        add $"function visit{n}(k: Int64) -> Float64 = {{\n    let r = f{n}(a, Float64(k %% 3))\n    let z = a * 3.0 |> compute\n    {sink} + z(0)\n}}"
                        add $"let t{n} = reduce(method_for(range<T>) <@> lambda(k) -> visit{n}(Int64(k)), (+))\nlet l{n} = out(0)(2.0)"
                        n <- n + 1
        sb.ToString()
    /// Shapes compiled together, and the blocks one call of each function leaves.
    /// What leaks, one or two arrays a call: `stash` in most shapes, whose closure over
    /// `w` a callee stored; `stashret`, and all of the closures, where a closure over `w`
    /// outlives the call (gap G641).
    /// (Counted on the tree with frame_pools, gap G705, 2026-12-25: 31, 14 and 2 where it
    /// was 39, 23 and 45; the closures did not change. 11 where it was 14 since G964,
    /// 2026-12-25: `comp`, a composition over `w` that is only called in the function, beside
    /// a returned array the call made, in `tuparr`, `tuparrf` and `box`.
    /// The closures: 21 where it was 128 since G641, 2026-12-28. A returned closure owns the arrays it reads, and the
    /// last copy frees them. Left are the 18 of `clarr`, one a use, whose closures lie in the cells of an array, two of
    /// `closureE` and one of `cltuple`; `stash` keeps its closure in the program's `out`.)
    let groups =
        [ "numbers", [ "scalar"; "let"; "if"; "ifcond"; "match"; "bool"; "fma"; "cast"; "stashret" ], 31L
          "numbers in a literal", [ "tuple"; "tuple2"; "nesttuple"; "pt"; "tuparr"; "tuparrf"; "box"; "boxu"; "lit" ], 11L
          "arrays", [ "map"; "mapE"; "w"; "idw"; "freshw"; "mapsarg"; "choice"; "sort"; "stack" ], 2L
          "closures", [ "closure"; "closureE"; "keepcl"; "compcl"; "clstruct"; "cltuple"; "clarr" ], 21L ]

let runOwnedMoveTests () : BlockResult =
    let blockName = "Owned Move"
    printHeader "Owned move (gap G92): a reassigned array frees its previous pool"
    let caps = Build.capabilities.Value
    if not caps.HasGpp then
        printfn "Skipped: g++ not found (cannot compile the owned-move programs)."
        { Block = blockName; Passed = 0; Failed = 0; Skipped = 1; FailedNames = [] }
    else
    let work = Path.Combine(Path.GetTempPath(), "blade-owned-move-" + Guid.NewGuid().ToString("N"))
    Directory.CreateDirectory(work) |> ignore
    CodeGen.deployRuntimeHeaders work
    let mutable passed = 0
    let mutable failed = 0
    let mutable skipped = 0
    let mutable names = []
    let fail (n: string) (detail: string) =
        failed <- failed + 1
        names <- names @ [ n ]
        resultLine Fail n detail
    let pass (n: string) (detail: string) =
        passed <- passed + 1
        resultLine Pass n detail
    let skip (n: string) (detail: string) =
        skipped <- skipped + 1
        resultLine Skip n detail
    use _blas = pinEnv "BLADE_BLAS" "0"
    use _llvm = pinEnv "BLADE_LLVM" null
    use _om = pinEnv "BLADE_OWNED_MOVE" null
    let corpusSrc (rel: string) =
        [ Path.Combine(Directory.GetCurrentDirectory(), "tests", "corpus", rel)
          Path.Combine(AppContext.BaseDirectory, "tests", "corpus", rel) ]
        |> List.tryFind File.Exists
        |> Option.map (fun p -> let s = File.ReadAllText p in s.Substring(s.IndexOf '\n' + 1))
    let mutable stemN = 0
    /// Emit (decisions captured); `uncalled`: with the functions nothing calls, which a build leaves out.
    let emitWith (uncalled: bool) (src: string) : Result<string * Effects.Decision list, string> =
        try
            Effects.Decisions.start ()
            match lower src with
            | Error e -> ignore (Effects.Decisions.drain ()); Error ("lower: " + e)
            | Ok ir ->
                stemN <- stemN + 1
                let text () = CodeGen.genSelfContainedProgramFromIR ir $"om_{stemN}"
                let (cpp, _) = if uncalled then withUncalled text else text ()
                CodeGen.takeUnhandledIRNodeDiagnostics () |> ignore
                Ok (cpp.Replace("\r\n", "\n"), Effects.Decisions.drain ())
        with ex ->
            ignore (Effects.Decisions.drain ())
            Error ("codegen raised: " + ex.Message)
    let emit = emitWith true
    // A build the block SKIPS (K17: by the failure's TYPE, at the Build boundary; the rules the block applied by
    // text before -- "Skipped", "sanitize", "vcvars", "memcheck"): not attempted, a missing memcheck toolchain, or
    // the SANITIZER toolchain rejecting a memcheck build (its own output names the sanitizer). Any other compile
    // failure of a memcheck build is a rejection of the generated code and fails.
    let unavailableBuild (memcheck: bool) (f: Build.BuildFailure) =
        Build.BuildFailure.isSkip f || (memcheck && (Build.BuildFailure.isSkipOrToolMissing f || Build.BuildFailure.sanitizerUnavailable f))
    let run (src: string) (memcheck: bool) (ownedMove: string) : Result<string, bool * string> =
        use _m = pinEnv "BLADE_MEMCHECK" (if memcheck then "1" else null)
        use _o = pinEnv "BLADE_OWNED_MOVE" ownedMove
        match emit src with
        | Error e -> Error (false, e)
        | Ok (cpp, _) ->
        let file = Path.Combine(work, $"om_run_{stemN}.cpp")
        File.WriteAllText(file, cpp)
        match Build.compileCpp file work with
        | Error f -> Error (unavailableBuild memcheck f, "compile: " + (let e = Build.BuildFailure.text f in if e.Length > 300 then e.Substring(0, 300) else e))
        | Ok exe ->
            match runProc exe 120000 with
            | Ok (0, out, err) -> Ok ((out + "\n" + err).Replace("\r\n", "\n"))
            | Ok (code, out, err) -> Error (false, $"exit {code}: {out} {err}")
            | Error e -> Error (false, e)
    let blocks (t: string) =
        let m = Text.RegularExpressions.Regex.Match(t, @"outstanding_bytes=(\d+) outstanding_blocks=(\d+)")
        if m.Success then Some (int64 (m.Groups[2].Value)) else None
    let unavailable ((skip, _): bool * string) = skip
    // an owned move whose previous pool waits until the body ends (gap G964)
    let keptToTheEnd (d: Effects.Decision) = d.Evidence |> List.exists (fun e -> e.Contains "the previous pool is kept until the function ends")
    let records (ds: Effects.Decision list) = ds |> List.filter (fun d -> d.Rule = "owned-move")
    let outcomeText (d: Effects.Decision) =
        match d.Outcome with
        | Effects.Applied -> "applied"
        | Effects.Declined why -> "declined -- " + why
    // ---- the census: outstanding blocks vs the trip count -------------------
    // With the move off, a function frees the pools at its end where it can (frame_pools,
    // G705), so a control that does not leak is one whose plan has the move only when on.
    let moves (src: string) (knob: string) =
        use _o = pinEnv "BLADE_OWNED_MOVE" knob
        match emit src with
        | Ok (_, ds) -> records ds |> List.exists (fun d -> d.Outcome = Effects.Applied)
        | Error _ -> false
    let census (name: string) (src: string) (big: string) (small: string) (want: string list) =
        let srcSmall = src.Replace(big, small)
        match run src false "" with
        | Error e -> fail name (snd e)
        | Ok plain when want |> List.exists (fun w -> not (plain.Contains w)) -> fail name ($"values: {plain}")
        | Ok _ ->
        match run src true "", run srcSmall true "", run src true "0", run srcSmall true "0" with
        | Error e, _, _, _ | _, Error e, _, _ | _, _, Error e, _ | _, _, _, Error e when unavailable e -> skip name (snd e)
        | Error e, _, _, _ | _, Error e, _, _ | _, _, Error e, _ | _, _, _, Error e -> fail name (snd e)
        | Ok tBig, Ok tSmall, Ok offBig, Ok offSmall ->
            if [ tBig; tSmall; offBig; offSmall ] |> List.exists (fun t -> t.Contains "ERROR: AddressSanitizer") then
                fail name ($"ASan reported: {tBig}")
            else
            match blocks tBig, blocks tSmall, blocks offBig, blocks offSmall with
            | Some b, Some s, Some ob, Some os ->
                if b <> s then fail name ($"outstanding blocks {b} at {big} vs {s} at {small}: a per-trip pool survives")
                elif ob <= os && not (moves src "" && not (moves src "0")) then fail name ($"BLADE_OWNED_MOVE=0 control did not leak ({ob} vs {os} blocks): the witness does not exercise the move")
                elif want |> List.exists (fun w -> not (tBig.Contains w)) then fail name ($"ASan build values: {tBig}")
                else pass name ($"outstanding blocks {b} at {big} = {s} at {small}; the pointer move (BLADE_OWNED_MOVE=0) leaves {ob} vs {os}; ASan clean")
            | _ -> fail name ($"no census line: {tBig}")
    // Fresh carrier members have no owned-move knob: compare trip counts. The member is a
    // small array of fixed shape, so by default it lives in the caller's frame (stack-cells,
    // G1314): no pool is made for it and none is freed. With BLADE_STACK_CELLS=0 it is a pool,
    // and the caller must free it: a value-only test cannot hide a leak.
    let memberFree = Text.RegularExpressions.Regex(
                        @"deallocate<[^;\n]+>\((?:std::get<\d+>\(\w+\)|\w+\.\w+)\.data")
    let bodyOf (cpp: string) (fname: string) =
        let m = Text.RegularExpressions.Regex.Match(cpp.Replace("\r\n", "\n"), @"\nstatic [^\n;]*\b" + fname + @"\([^\n;]*\{\n(?s:.*?)\n\}\n")
        if m.Success then Some m.Value else None
    for (file, maker) in [ ("115_fresh_tuple_member.blade", "two"); ("116_fresh_struct_member.blade", "mk") ] do
      for heap in [ false; true ] do
        let name = "fresh return member (D2)" + (if heap then ", on the heap: " else ", in the caller's frame: ") + file
        use _cells = pinEnv "BLADE_STACK_CELLS" (if heap then "0" else null)
        let fault (cpp: string) =
            if heap then (if memberFree.IsMatch cpp then None else Some "no caller member free")
            else
            match bodyOf cpp "f", bodyOf cpp ("__into_" + maker) with
            | Some caller, Some callee ->
                if not (caller.Contains "blade_fixed_cells<" && caller.Contains ("__into_" + maker + "(")) then Some "the member is not in the caller's frame"
                elif [ caller; callee ] |> List.exists (fun t -> t.Contains "allocate<") then Some "a pool is made or freed for a member that lives in the frame"
                else None
            | _ -> Some $"no definition of `f` and `__into_{maker}`"
        match corpusSrc ("memfree/" + file) with
        | None -> fail name "corpus file not found"
        | Some src ->
            match emit src with
            | Error e -> fail name e
            | Ok (cpp, _) when (fault cpp).IsSome -> fail name (fault cpp).Value
            | Ok _ ->
                let small = src.Replace("type Trips = Idx<40>", "type Trips = Idx<4>")
                match run src true "", run small true "" with
                | Error e, _ | _, Error e when unavailable e -> skip name (snd e)
                | Error e, _ | _, Error e -> fail name (snd e)
                | Ok big, Ok little ->
                    if [ big; little ] |> List.exists (fun t -> t.Contains "ERROR: AddressSanitizer") then fail name big
                    elif not (big.Contains "total = 860.0" && little.Contains "total = 14.0") then fail name (big + little)
                    else
                        let made = if heap then "member free present" else "no pool made or freed for the member"
                        match blocks big, blocks little with
                        | Some b, Some s when b = s -> pass name $"{made}; 40 and 4 calls leave the same {b} blocks; ASan clean"
                        | Some b, Some s -> fail name ($"outstanding blocks {b} at 40 calls vs {s} at 4")
                        | _ -> fail name "no pool census line"
    (match corpusSrc "memfree/117_return_member_declines.blade" with
     | None -> fail "fresh return member declines (D2)" "corpus file not found"
     | Some src ->
         let name = "fresh return member declines (D2)"
         // The functions that free a member, once a free. Two carriers of the file are
         // proved since G963 and no longer unproved ones: a closure that only runs inside
         // the call reads `s` (local_capture), and a struct built over `s` dies with the
         // call (copy_carrier). Nothing they hand on is storage: each evaluates its number
         // first. The two members `shared` returns are one array, `(y, y)`: its caller frees the
         // second only where its pointer is not the first one's (G964), so the array goes once.
         // Every other carrier here is stored, returned, captured by a
         // closure that leaves, or assigned anew, and gets no free.
         let freeing (cpp: string) =
             ((None, []), cpp.Split '\n') ||> Array.fold (fun (inside: string option, found) l ->
                 let head = Text.RegularExpressions.Regex.Match(l, @"^static [^;]*?(\w+)\([^;]*\{\s*$")
                 if head.Success then (Some (head.Groups[1].Value), found)
                 // (a call that knows nothing outlives it holds a carrier's arrays to its end,
                 // G705: no free where the carrier's last name is not proved)
                 elif memberFree.IsMatch l && not (l.Contains "__fr_pools->hold(") then (inside, Option.defaultValue "main" inside :: found)
                 else (inside, found))
             |> snd |> List.sort
         match emit src with
         | Error e -> fail name e
         | Ok (cpp, _) when freeing cpp <> [ "copy_carrier"; "local_capture"; "use_shared"; "use_shared" ] ->
             let found = freeing cpp |> String.concat ", "
             fail name $"member frees in {found}, want one each in copy_carrier and local_capture and two in use_shared: an unproved or escaping carrier got one, or a proved one lost it"
         | Ok (cpp, _) when not (Text.RegularExpressions.Regex.IsMatch(cpp, @"const bool (\w+) = std::get<1>\((\w+)\)\.data != std::get<0>\(\2\)\.data;(?s:.{0,600}?)if \(\1\) \{\s*deallocate<[^;\n]+>\(std::get<1>\(\2\)\.data")) ->
             fail name "use_shared frees its second member without comparing it with the first"
         | Ok _ ->
             match run src true "" with
             | Error e when unavailable e -> skip name (snd e)
             | Error e -> fail name (snd e)
             | Ok output ->
                 let want = [ "borrowed_value = 1.0"; "shared_value = 4.0"; "stored_read = 5.0"
                              "returned_value = 6.0"; "captured_value = 8.0"; "local_captured_value = 7.0"
                              "copied_value = 8.0"; "rebound_value = 10.0"; "retaining_value = 11.0"; "retained_read = 2.0" ]
                 if output.Contains "ERROR: AddressSanitizer" || want |> List.exists (fun w -> not (output.Contains w)) then
                     fail name output
                 else pass name "no member free but at the end of a call; surviving reads preserved; ASan clean")
    // ---- G515: the captures of a let-bound computed map's kernel, and a
    // returned join's extents table. The pool-reuse plan can hand a leaked pool
    // to a later array, so the count is taken with it on and off.
    // G518 / G519: the rows and arrays a kernel gets from the functions it calls.
    // G522: a recursion a function returns. G680: the kernels of any statement.
    for (file, gaps, at40, at4) in
        [ "118_computed_map_kernel_captures_freed.blade", "memfree/118 (G515)", "total = 2540.0", "total = 182.0"
          "120_kernel_rows_and_arrays_made_by_calls_freed.blade", "memfree/120 (G518, G519)", "total = 9670.0", "total = 247.0"
          "122_returned_recursions_freed_by_the_caller.blade", "memfree/122 (G522)", "total = 19040.17578125", "total = 463.947265625"
          "123_join_tables_and_arm_arrays_freed.blade", "memfree/123 (G515, G518, G519)", "total = 2500.0", "total = 156.0"
          "125_returned_nested_recursion_handed_out.blade", "memfree/125 (G523)", "total = 1346125.28549576", "total = 10629.2695808411"
          "127_keyed_arrays_have_one_owner.blade", "memfree/127 (G527)", "total = 1143877", "total = 96520"
          "129_keyed_maps_outlive_their_source.blade", "memfree/129 (G527)", "total = 48860", "total = 4526"
          // (the printed totals have more digits: the pins stop before the last ones)
          "281_step_kernel_captures_freed.blade", "memfree/281 (G675)", "total = 4561.5686035", "total = 384.156860351"
          "283_step_block_call_arguments_freed.blade", "memfree/283 (G676)", "total = 54407.407226", "total = 5368.740722"
          "302_kernels_of_any_statement_free_their_captures.blade", "memfree/302 (G680)", "total = 5530.0", "total = 481.0"
          "303_kernels_of_array_statements_free_their_captures.blade", "memfree/303 (G680)", "total = 3880.0", "total = 316.0"
          "305_returned_joins_under_a_name_and_in_a_tuple.blade", "memfree/305 (G515)", "total = 456.0", "total = 31.5"
          "306_returned_joins_through_an_if_and_controls.blade", "memfree/306 (G515)", "total = 460.0", "total = 40.0"
          "543_returned_sorts_and_masks_are_freed.blade", "memfree/543 (G710, G716)", "total = 4520.0", "total = 308.0"
          "544_returned_shape_tables_are_freed.blade", "memfree/544 (G706)", "total = 2100.0", "total = 210.0"
          "545_chosen_arrays_are_freed.blade", "memfree/545 (G701, G706)", "total = 3752.5", "total = 123.0"
          "546_arrays_in_returned_tuples_are_freed.blade", "memfree/546 (G715)", "total = 23700.0", "total = 462.0"
          "547_rows_and_lengths_of_call_arrays_are_freed.blade", "memfree/547 (G712, G716)", "total = 2510.0", "total = 52.0"
          "552_chosen_ragged_and_keyed_arrays_are_freed.blade", "memfree/552 (G701)", "total = 2860.0", "total = 70.0"
          "554_tables_fixed_at_compile_time_are_nobodys.blade", "memfree/554 (G706)", "total = 1308.0", "total = 120.0"
          "563_call_arguments_in_every_place_are_freed.blade", "memfree/563 (G700)", "total = 8998.5", "total = 133.5"
          "565_captures_under_a_name_are_freed.blade", "memfree/565 (G705)", "total = 172553.0", "total = 689.0"
          "567_rebound_block_arrays_are_freed.blade", "memfree/567 (G710, G711)", "total = 115167.0", "total = 933.0"
          "569_rows_a_kernel_block_made_are_freed.blade", "memfree/569 (G710)", "total = 13431.0", "total = 1317.0"
          "671_returned_tuples_under_a_name_are_freed.blade", "memfree/671 (G963)", "total = 9500.0", "total = 878.0"
          "673_arrays_beside_a_handed_back_parameter_are_freed.blade", "memfree/673 (G964)", "totals = [3780.0, 1610.0, 347.5, 170.0, 6880.0, 20160.0]", "totals = [378.0, 161.0, 34.75, 17.0, 688.0, 2016.0]"
          "675_a_call_result_named_and_then_assigned_is_moved.blade", "memfree/675 (G971)", "total = 4720.0", "total = 184.0"
          "676_cells_read_off_a_call_are_freed.blade", "memfree/676 (G972)", "total = 3230.0", "total = 323.0"
          "677_waiting_members_a_function_computes_are_freed.blade", "memfree/677 (G961, G963)", "total = 5400.0", "total = 252.0"
          "679_arrays_kept_for_another_name_are_freed.blade", "memfree/679 (G964)", "total = 2950.0", "total = 295.0"
          "683_tables_of_run_time_lengths_go_with_their_arrays.blade", "memfree/683 (G1050)", "total = 14695.0", "total = 1469.5"
          "684_members_of_local_tuples_are_freed.blade", "memfree/684 (G245)", "total = 2830.0", "total = 283.0"
          "695_arrays_a_closure_stores_or_hands_back_are_freed.blade", "memfree/695 (G705)", "total = 42220.0", "total = 564.0"
          "696_rebound_arrays_with_other_names_are_freed.blade", "memfree/696 (G710)", "total = 6645125.0", "total = 2567441.0"
          "697_returned_rebound_arrays_are_freed.blade", "memfree/697 (G981)", "total = 129181.0", "total = 706.0"
          "2300_struct_fields_assigned_and_returned_are_freed.blade", "memfree/2300 (G981)", "total = 8612.0", "total = 152.0"
          "9400_closures_share_the_arrays_they_capture.blade", "memfree/9400 (G641)", "total = 27190.0", "total = 352.0"
          "9406_closures_another_function_made_share_the_arrays_too.blade", "memfree/9406 (G641)", "total = 25330.0", "total = 634.0"
          "9408_filtered_arrays_beside_closures_are_freed.blade", "memfree/9408 (G641)", "total = 47640.0", "total = 876.0"
          "9409_arrays_assigned_from_a_choice_are_freed.blade", "memfree/9409 (G1107)", "total = 379691.0", "total = 1280.0"
          "9402_arrays_no_rule_places_are_handed_up.blade", "memfree/9402 (G964, G981, G1107)", "total = 16165.0", "total = 209.0" ] do
        (match corpusSrc ("memfree/" + file) with
         | None -> fail gaps "corpus file not found"
         | Some src ->
            let small = src.Replace("type Trips = Idx<40>", "type Trips = Idx<4>")
            for reuse in [ ""; "0" ] do
                let name = gaps + ": outstanding blocks do not grow with the calls" + (if reuse = "0" then ", BLADE_POOL_REUSE=0" else "")
                use _reuse = pinEnv "BLADE_POOL_REUSE" reuse
                match run src true "", run small true "" with
                | Error e, _ | _, Error e when unavailable e -> skip name (snd e)
                | Error e, _ | _, Error e -> fail name (snd e)
                | Ok big, Ok little ->
                    if [ big; little ] |> List.exists (fun t -> t.Contains "ERROR: AddressSanitizer") then fail name big
                    elif not (big.Contains at40 && little.Contains at4) then fail name (big + little)
                    else
                    match blocks big, blocks little with
                    | Some b, Some s when b = s -> pass name ($"outstanding blocks {b} at 40 and at 4 calls; ASan clean")
                    | Some b, Some s -> fail name ($"outstanding blocks {b} at 40 calls vs {s} at 4: a per-call block survives")
                    | _ -> fail name "no pool census line")
    // G961 with G963: a map of the module a function returns in a tuple is kept by its
    // memo slot and copied from it a call, never computed again (no value shows it).
    (let name = "memfree/677 (G961): a returned map of the module is a copy of its memo slot"
     match corpusSrc "memfree/677_waiting_members_a_function_computes_are_freed.blade" with
     | None -> fail name "corpus file not found"
     | Some src ->
        // (the program as it is built: a function that writes its small arrays into the caller's
        // frame has a second body for it, and the first one, which nothing calls, copies too)
        match emitWith false src with
        | Error e -> fail name e
        | Ok (cpp, _) ->
            // maps, beside, computed, twice and of_module name g or q nine times in all
            let copies = Text.RegularExpressions.Regex.Matches(cpp, "read through a copy of its slot").Count
            if copies = 9 then pass name ($"{copies} copies") else fail name ($"{copies} copies of a slot, want 9"))
    // G706: a choice with a named arm is freed by nobody. Each call may lose the two
    // arrays its two choices made, and no table of lengths with them.
    (match corpusSrc "memfree/555_a_declined_choice_loses_no_table.blade" with
     | None -> fail "memfree/555 (G706)" "corpus file not found"
     | Some src ->
        let name = "memfree/555 (G706): a declined choice loses its array and no table"
        match emit src with
        | Error e -> fail name e
        | Ok (cpp, _) when cpp.Contains "with_own_extents(" -> fail name "a table that is static, or the array's own, was copied"
        | Ok _ ->
            match run src true "", run (src.Replace("type Trips = Idx<40>", "type Trips = Idx<4>")) true "" with
            | Error e, _ | _, Error e when unavailable e -> skip name (snd e)
            | Error e, _ | _, Error e -> fail name (snd e)
            | Ok big, Ok little ->
                if [ big; little ] |> List.exists (fun t -> t.Contains "ERROR: AddressSanitizer") then fail name big
                elif not (big.Contains "total = 980.0" && little.Contains "total = 26.0") then fail name (big + little)
                else
                match blocks big, blocks little with
                | Some b, Some s when b - s <= 36L * 2L -> pass name ($"{b - s} blocks for 36 more calls, two arrays each; ASan clean")
                | Some b, Some s -> fail name ($"outstanding blocks {b} at 40 calls vs {s} at 4: more than the two arrays of each call")
                | _ -> fail name "no pool census line")
    for (file, what, values) in
        [ "119_computed_map_capture_controls.blade", "memfree/119 (G515): captures something else still names stay alive", [ "f2 = 6.5"; "again = 19.0" ]
          "121_kernel_rows_that_are_views_stay.blade", "memfree/121 (G518): rows that may be views are not freed", [ "again = 143.0" ]
          "124_borrowed_sides_and_static_tables_stay.blade", "memfree/124 (G515, G518, G519): borrowed arrays, views and static tables are not freed", [ "handed = 30.0"; "kept = 64.0"; "viewed = 12.0"; "statics = 35.0"; "rows = 45.0"; "twice = 6.0" ]
          "126_returned_recursion_copy_controls.blade", "memfree/126 (G523): a copy a view or a keeper still needs stays a copy", [ "result = 105.0"; "after = 103.0"; "saved_sum = 9.0" ]
          "128_keyed_arrays_moved_or_chosen.blade", "memfree/128 (G527): moved, chosen and tupled keyed arrays are not freed early", [ "m = 369"; "even = 393"; "odd = 405" ]
          "282_step_kernel_capture_controls.blade", "memfree/282 (G675): what a step's kernel read and something later names stays alive", [ "f2 = 5.9375"; "again = 14.453125"; "sum_kept = 9.84375" ]
          "284_step_block_call_argument_controls.blade", "memfree/284 (G676): a call argument handed on, kept or ordered is safe", [ "h = 75.9375"; "k = 8.0625"; "o = 11.958984375"; "sum_saved = 4.0625" ]
          "304_kernel_captures_something_later_names.blade", "memfree/304 (G680): a captured array a closure, a tuple or the result still names stays alive", [ "r2 = 3.0"; "q2 = 1.5"; "again = 26.5" ]
          "489_rebound_and_returned_arrays_something_still_names.blade", "memfree/489 (G980, G981): a rebound, packed or returned array something still names stays alive", [ "h = 26.5"; "p = 30.0"; "v = 9.0" ]
          "548_returned_arrays_somebody_else_holds_stay.blade", "memfree/548 (G706, G710): an array a caller, the module or a closure holds is not freed", [ "second = 55.0"; "still_kept = 8.0"; "still_there = 44.0" ]
          "549_shared_members_and_tables_stay.blade", "memfree/549 (G706, G715): members that share an array and borrowed tables are not freed twice", [ "second = 74.0"; "still_there = 10.0" ]
          "550_chosen_mut_parameter_is_the_callers_array.blade", "memfree/550 (G970): a chosen `mut` parameter stays its caller's", [ "100.0, 100.0, 100.0, 100.0, 4.0, 4.0, 2.0"; "shown_keyed = 1006" ]
          "551_chosen_mut_ragged_parameter_is_the_callers_array.blade", "memfree/551 (G970): the ragged twin", [ "shown = 1009.0" ]
          "553_chosen_arrays_somebody_else_holds_stay.blade", "memfree/553 (G701): a chosen array that a name or an argument still holds stays", [ "second = 47.0"; "still_cells = 7" ]
          "564_call_arguments_that_stay.blade", "memfree/564 (G700): an argument handed back, named or in written order is safe", [ "ordered_sum = 89860.0"; "handed_sum = 760.0"; "named_sum = 67360.0" ]
          "566_captures_under_a_name_that_stay.blade", "memfree/566 (G705): a captured array a function, an alias, a tuple or a deferred map still reads stays alive", [ "closed_sum = 2740.0"; "alias_sum = 3520.0"; "tupled_sum = 5200.0"; "later_sum = 5980.0" ]
          "568_rebound_block_arrays_that_stay.blade", "memfree/568 (G710, G711): a rebound array something else names stays alive", [ "outer_sum = 1325.0"; "field_sum = 546.0"; "inner_sum = 1121.0"; "some_sum = 1117.0"; "hidden_sum = 600.0"; "swapped_sum = 1197.0" ]
          "570_rows_a_kernel_block_names_twice_stay.blade", "memfree/570 (G710): a row that is a second name, a view or one of two arrays is copied whole", [ "second_sum = 780.0"; "assigned_sum = 825.0"; "view_sum = 400.0"; "sides_sum = 39.0" ]
          "672_returned_tuples_somebody_else_holds_stay.blade", "memfree/672 (G963): a member that is a parameter, a second name, kept or assigned over is freed once or not at all", [ "second = 197.0"; "still_there = 10.0" ]
          "680_arrays_another_name_takes_away_stay.blade", "memfree/680 (G964): an array a body returns, stores or closes over under another name is not freed", [ "again = [1.0, 1.5, 6.0, 2.0, 3.0, 2.0, 1.0]" ]
          "2301_struct_fields_somebody_else_holds_stay.blade", "memfree/2301 (G981): an array of a struct's field that the caller, another field or another member holds is freed once or not at all", [ "outer_sum = 2400.0"; "shared_sum = 6780.0"; "still_there = 6.0" ]
          "2304_tables_a_block_hands_on_stay.blade", "memfree/2304 (G1050): lengths of an array that leaves its block are not freed", [ "each = [33.0, 64.0, 34.5, 33.0, 2.5, 65.5]"; "shown = [22.0, 4.0]"; "total = 41530.0" ]
          "674_handed_back_parameters_stay.blade", "memfree/674 (G964): an array a call hands back stays its owner's", [ "held = [106.0, 124.0, 5.0, 17.0, 5.0, 17.0]"; "still_there = 75.0" ] ] do
        (match corpusSrc ("memfree/" + file) with
         | None -> fail what "corpus file not found"
         | Some src ->
            for reuse in [ ""; "0" ] do
                let name = what + (if reuse = "0" then ", BLADE_POOL_REUSE=0" else "")
                use _reuse = pinEnv "BLADE_POOL_REUSE" reuse
                match run src true "" with
                | Error e when unavailable e -> skip name (snd e)
                | Error e -> fail name (snd e)
                | Ok t when t.Contains "ERROR: AddressSanitizer" || values |> List.exists (fun v -> not (t.Contains v)) -> fail name t
                | Ok _ -> pass name "values hold; ASan clean")
    // ---- G54: the return shapes ---------------------------------------------
    for (group, wanted, known) in ReturnShapes.groups do
        let name = $"return shapes (G54), {group}: no array is freed early, and only the known ones leak"
        match run (ReturnShapes.program wanted 8) true "", run (ReturnShapes.program wanted 4) true "" with
        | Error e, _ | _, Error e when unavailable e -> skip name (snd e)
        | Error e, _ | _, Error e -> fail name (snd e)
        | Ok big, Ok little ->
            if [ big; little ] |> List.exists (fun t -> t.Contains "ERROR: AddressSanitizer") then fail name big
            else
            match blocks big, blocks little with
            | Some b, Some s when b - s = 4L * known -> pass name ($"{known} blocks a call of the whole set; ASan clean")
            | Some b, Some s -> fail name ($"{float (b - s) / 4.0} blocks a call of the whole set, pinned {known}")
            | _ -> fail name "no pool census line"
    // ---- G54, G78: the census of whole programs, in both lanes ---------------
    // The LLVM lane's shim counts its pools in a memcheck build (BLADE_POOL_CENSUS)
    // and fills a freed one with a pattern, so an early free shows in the values.
    let runLlvm (src: string) : Result<string, bool * string> =
        use _m = pinEnv "BLADE_MEMCHECK" "1"
        use _l = pinEnv "BLADE_LLVM" "1"
        match lower src with
        | Error e -> Error (false, "lower: " + e)
        | Ok ir ->
            stemN <- stemN + 1
            match (try EmitLlvm.tryEmitProgramNamed $"om_{stemN}" ir with ex -> Error ("raised: " + ex.Message)) with
            | Error why -> Error (false, "the LLVM lane refused it: " + why)
            | Ok ll ->
                EmitLlvm.deployShim work
                let file = Path.Combine(work, $"om_run_{stemN}.ll")
                File.WriteAllText(file, ll)
                match Build.compileLlvmProgram file work with
                | Error f -> Error (Build.BuildFailure.isSkip f || Build.BuildFailure.isSkipOrToolMissing f, "llvm compile: " + Build.BuildFailure.text f)
                | Ok exe ->
                    match runProc exe 120000 with
                    | Ok (0, out, err) -> Ok ((out + "\n" + err).Replace("\r\n", "\n"))
                    | Ok (code, out, err) -> Error (false, $"exit {code}: {out} {err}")
                    | Error e -> Error (false, e)
    for (file, gap, llvmToo, at40, at4) in
        [ "483_repeated_gradient_calls_free_every_pool.blade", "memfree/483 (G78)", true, "total = 135874.375", "total = 176.6875"
          "484_numbers_beside_a_returned_array_free_what_they_read.blade", "memfree/484 (G54)", false, "total = 43600.0", "total = 544.0"
          "486_a_rebound_array_read_by_the_returned_map.blade", "memfree/486 (G78)", true, "total = 925.0", "total = 74.5"
          "424_arrays_of_a_run_time_length_from_a_call_are_freed.blade", "memfree/424 (G1050)", false, "total = 6680.0", "total = 92.0"
          "425_a_copy_of_an_outer_array_a_function_returns_is_freed.blade", "memfree/425 (G1050)", true, "total = 129540.0", "total = 4242.0"
          "487_packed_and_returned_rebound_arrays_are_freed.blade", "memfree/487 (G981)", true, "total = 2812.5", "total = 92.25"
          "488_arrays_in_returned_tuples_read_by_joined_folds.blade", "memfree/488 (G980)", true, "total = 14480.0", "total = 152.0"
          "490_an_operand_of_decompact_is_evaluated_once.blade", "memfree/490 (G985)", true, "total = 15780.0", "total = 498.0"
          "681_local_arrays_a_call_hands_back_are_freed.blade", "memfree/681 (G964)", false, "total = 1470.0", "total = 147.0"
          "682_packed_members_of_returned_tuples_are_freed.blade", "memfree/682 (G980)", false, "total = 18340.0", "total = 1834.0"
          "699_handed_back_arrays_in_both_compiled_lanes.blade", "memfree/699 (G964)", true, "total = 725.0", "total = 72.5"
          "2302_one_array_of_a_returned_tuple_and_old_rows.blade", "memfree/2302 (G981)", true, "total = 19840.0", "total = 256.0"
          "2303_tables_of_arrays_bound_in_a_block_are_freed.blade", "memfree/2303 (G1050)", false, "total = 36885.0", "total = 295.5"
          "2220_choices_between_a_new_array_and_a_named_one_are_freed.blade", "memfree/2220 (G1107)", true, "total = 8710.0", "total = 871.0"
          "2221_chosen_arrays_of_blocks_matches_and_members_are_freed.blade", "memfree/2221 (G1107)", false, "total = 7500.0", "total = 750.0"
          "2260_arrays_beside_a_parameter_in_a_tuple_are_freed.blade", "memfree/2260 (G829, G964)", false, "total = 2440.0", "total = 244.0"
          "2262_arrays_beside_a_parameter_in_both_compiled_lanes.blade", "memfree/2262 (G829, G964)", true, "total = 677.5", "total = 67.75"
          "9403_arrays_handed_up_in_both_compiled_lanes.blade", "memfree/9403 (G964, G1107)", true, "total = 28455.0", "total = 125.0" ] do
        match corpusSrc ("memfree/" + file) with
        | None -> fail gap "corpus file not found"
        | Some src ->
            let small = src.Replace("type Trips = Idx<40>", "type Trips = Idx<4>")
            for (lane, go) in ("C++", fun s -> run s true "") :: (if llvmToo then [ ("LLVM", runLlvm) ] else []) do
                let name = $"{gap}: as many blocks are left after 40 calls as after 4, {lane} lane"
                match go src, go small with
                | Error e, _ | _, Error e when unavailable e -> skip name (snd e)
                | Error e, _ | _, Error e -> fail name (snd e)
                | Ok big, Ok little ->
                    if [ big; little ] |> List.exists (fun t -> t.Contains "ERROR: AddressSanitizer") then fail name big
                    elif not (big.Contains at40 && little.Contains at4) then fail name (big + little)
                    else
                    match blocks big, blocks little with
                    | Some b, Some s when b = s -> pass name $"{b} blocks at both"
                    | Some b, Some s -> fail name $"{b} blocks at 40 calls, {s} at 4"
                    | _ -> fail name "no pool census line"
    // A loop frees what each step was handed (deep review 5): not only is nothing left at the end, no more is alive at
    // one time in 40 trips than in 4. The peak is compared on one thread: on several it depends on how many of them
    // hold an array at once. A run on four threads compares what is left.
    (match corpusSrc "memfree/9404_a_loop_frees_what_each_step_was_handed.blade" with
     | None -> fail "memfree/9404 (G964)" "corpus file not found"
     | Some src ->
        use _cells = pinEnv "BLADE_STACK_CELLS" "0"
        let name = "memfree/9404 (G964): 40 trips leave and hold no more blocks than 4"
        let peak (t: string) =
            let m = Text.RegularExpressions.Regex.Match(t, @"peak_blocks=(\d+)")
            if m.Success then Some (int64 (m.Groups[1].Value)) else None
        let onThreads (threads: string) (text: string) =
            use _t = pinEnv "OMP_NUM_THREADS" threads
            run text true ""
        match onThreads "1" src, onThreads "1" (src.Replace("type Trips = Idx<40>", "type Trips = Idx<4>")), onThreads "4" src with
        | Error e, _, _ | _, Error e, _ | _, _, Error e when unavailable e -> skip name (snd e)
        | Error e, _, _ | _, Error e, _ | _, _, Error e -> fail name (snd e)
        | Ok big, Ok little, Ok wide when [ big; little; wide ] |> List.exists (fun t -> t.Contains "ERROR: AddressSanitizer") -> fail name (big + little + wide)
        | Ok big, Ok little, Ok wide when not (big.Contains "total = 48396.0" && wide.Contains "total = 48396.0" && little.Contains "total = 715.5") -> fail name (big + little + wide)
        | Ok big, Ok little, Ok wide ->
            match blocks big, blocks little, peak big, peak little with
            | Some b, Some s, Some pb, Some ps when b = s && pb = ps && blocks wide = Some b -> pass name $"{b} blocks left and {pb} at the peak, at both"
            | Some b, Some s, Some pb, Some ps -> fail name $"{b} blocks left and {pb} at the peak at 40 trips, {s} and {ps} at 4, {blocks wide |> Option.defaultValue -1L} left on 4 threads"
            | _ -> fail name "no pool census line")
    // A program is compiled to the same thing whatever the process compiled before it (gap G1383). The first program
    // left its functions behind, the second took ids from them that the generator gave out again, and `third` called
    // the arm of `doubled`: r3 was [2.0, 4.0, 6.0].
    (let name = "two programs in one process (G1383): the second one's functions have ids of their own"
     let shared = "type A = Array<Float64 like Idx<3>>\nlet a0: A = [1.0, 2.0, 3.0]\nfunction make(c: Float64) -> A = method_for(0..3) <@> lambda(i) -> c + Float64(i) |> compute\n"
     let choosing (f: string) = $"function {f}(k: Float64, x: A) = {{\n    let r = if k > 9.0 then x else make(k)\n    (r, k)\n}}\n"
     let one = shared + choosing "first" + "let p = first(1.0, a0)[1]\n"
     let two =
         shared + String.concat "" (List.map choosing [ "first"; "second"; "third"; "fourth"; "fifth" ])
         + "function doubled(n: Int64, x: A) -> A = if n <= 0 then x else x * 2.0 |> compute\n"
         + "let r1 = first(10.0, a0)[0]\nlet r3 = third(10.0, a0)[0]\nlet r4 = fourth(10.0, a0)[0]\nlet d = doubled(1, a0)\n"
     let functions (src: string) = lower src |> Result.map (fun ir -> ir.Modules |> List.collect _.Functions |> List.map (fun f -> (f.Id, f.Name)))
     let alone = functions two
     match emit one, functions two, emit one, run two false "" with
     | _, _, _, Error e when unavailable e -> skip name (snd e)
     | Error e, _, _, _ | _, Error e, _, _ | _, _, Error e, _ -> fail name e
     | _, _, _, Error e -> fail name (snd e)
     | Ok _, after, Ok _, Ok text ->
        if alone <> after then fail name $"lowered alone: {alone}; after another program: {after}"
        elif not ([ "r1 = [1.0, 2.0, 3.0]"; "r3 = [1.0, 2.0, 3.0]"; "r4 = [1.0, 2.0, 3.0]"; "d = [2.0, 4.0, 6.0]" ] |> List.forall text.Contains) then fail name text
        else pass name "the same ids after another program, and the values hold")
    // What no holder is known for stays, and is never freed under the closure that reads it.
    (let name = "memfree/9407 (G641): arrays under closures in cells and cases stay alive"
     match corpusSrc "memfree/9407_closures_in_cells_and_cases_keep_what_they_read.blade" with
     | None -> fail name "corpus file not found"
     | Some src ->
        match run src true "" with
        | Error e when unavailable e -> skip name (snd e)
        | Error e -> fail name (snd e)
        | Ok t when t.Contains "ERROR: AddressSanitizer" || not (t.Contains "total = 14160.0") -> fail name t
        | Ok _ -> pass name "values hold; ASan clean")
    (let name = "memfree/485 (G54): what a returned literal hands out stays alive"
     match corpusSrc "memfree/485_a_returned_literal_keeps_what_it_hands_out.blade" with
     | None -> fail name "corpus file not found"
     | Some src ->
        match run src true "" with
        | Error e when unavailable e -> skip name (snd e)
        | Error e -> fail name (snd e)
        | Ok t when t.Contains "ERROR: AddressSanitizer"
                    || [ "hv = 36.0"; "cv = 21.0"; "ov = 40.0"; "sv = 6.5"; "p = [2.0, 4.0, 6.0, 8.0]" ] |> List.exists (t.Contains >> not) -> fail name t
        | Ok _ -> pass name "values hold; ASan clean")
    // ---- memfree/050: a function-body let mut, reassigned twice ---------------
    (match corpusSrc "memfree/050_owned_move_function_reassign.blade" with
     | None -> fail "memfree/050 (G92)" "corpus file not found"
     | Some src ->
        (let name = "memfree/050 (G92): the plan applies, the C++ frees the previous pool before each move"
         match emit src with
         | Error e -> fail name e
         | Ok (cpp, ds) ->
            let applied = records ds |> List.filter (fun d -> d.Outcome = Effects.Applied)
            let moves = Text.RegularExpressions.Regex.Matches(cpp, @"deallocate<typename promote<double, 1>::type, nullptr>\((__v\d+)\.data, \1\.extents\);( delete\[\] \w+;)? \1 = __v\d+;")
            if applied.Length <> 1 then fail name (sprintf "owned-move records: %A" (records ds |> List.map outcomeText))
            elif moves.Count < 2 then fail name ($"{moves.Count} owned moves in the emission (want >= 2)")
            else pass name ($"{moves.Count} owned moves (free, then move); {outcomeText applied.Head}"))
        census "memfree/050 (G92): outstanding blocks do not grow with the steps (ASan)" src "type Steps = Idx<40>" "type Steps = Idx<4>" [ "one = 42.0"; "total = 1680.0" ])
    // ---- G508: both lifted capture moves and ordinary call-result moves ----
    (match corpusSrc "memfree/112_owned_move_serial_capture.blade" with
     | None -> fail "memfree/112 (G508)" "corpus file not found"
     | Some src ->
        (let name = "memfree/112 (G508): serial captures and call results free before replacement"
         match emit src with
         | Error e -> fail name e
         | Ok (cpp, ds) ->
             let applied = records ds |> List.filter (fun d -> d.Outcome = Effects.Applied)
             let moves = Text.RegularExpressions.Regex.Matches(cpp,
                             @"deallocate<typename promote<double, 1>::type, nullptr>\((\w+)\.data, \1\.extents\); \1 = \w+;")
             if applied.Length < 5 then fail name (String.concat " | " (records ds |> List.map outcomeText))
             elif moves.Count < 6 then fail name ($"{moves.Count} emitted moves; want at least six")
             else pass name ($"{applied.Length} admitted targets; {moves.Count} emitted moves"))
        census "memfree/112 (G508): no per-trip pool survives (ASan)" src "type Trips = Idx<40>" "type Trips = Idx<4>"
            [ "conditional = 1980.0"; "swapped = 1980.0"; "body_call = 7.0"; "loop_call = 1760.0"; "repeated = 79200.0" ])
    (match corpusSrc "memfree/113_owned_move_surviving_wrappers.blade" with
     | None -> fail "memfree/113 (G508)" "corpus file not found"
     | Some src ->
         let name = "memfree/113 (G508, G964): what surviving wrappers name is kept until the body ends; old values remain readable"
         match emit src with
         | Error e -> fail name e
         | Ok (_, ds) ->
             let decisions = records ds
             if decisions.Length < 3 || decisions |> List.exists (fun d -> d.Outcome <> Effects.Applied || not (keptToTheEnd d)) then
                 fail name (String.concat " | " (decisions |> List.map outcomeText))
             else
             match run src false "", run src true "" with
             | Error e, _ -> fail name (snd e)
             | _, Error e when unavailable e -> skip name (snd e)
             | _, Error e -> fail name (snd e)
             | Ok plain, Ok asan ->
                 let want = [ "closure_value = 8.0"; "tuple_value = 8.0"; "row_value = 8.0" ]
                 if asan.Contains "ERROR: AddressSanitizer" then fail name asan
                 elif [ plain; asan ] |> List.exists (fun t -> want |> List.exists (fun w -> not (t.Contains w))) then
                     fail name ($"values: {plain} | {asan}")
                 else pass name "all moves declined; values preserved; ASan clean")
    (match corpusSrc "memfree/114_owned_move_copy_exit.blade" with
     | None -> fail "memfree/114 (D1)" "corpus file not found"
     | Some src ->
         census "memfree/114 (D1): the final x and y pools die at function exit" src
             "type Trips = Idx<40>" "type Trips = Idx<4>"
             [ "one = 7.0"; "total = 780.0" ])
    for (file, big, small, want) in
        [ "134_whole_assignment_owns_its_copy.blade", "type Trips = Idx<40>", "type Trips = Idx<4>", [ "total = 2540.0" ]
          "130_keyed_owned_moves.blade", "type Trips = Idx<40>", "type Trips = Idx<4>", [ "calls = 1100"; "capture_total = 1020" ]
          "132_sort_rebinding_owned_snapshot.blade", "type Trips = Idx<40>", "type Trips = Idx<4>", [ "total = 13920" ]
          "133_mask_map_rebinding_owned_snapshot.blade", "type Trips = Idx<40>", "type Trips = Idx<4>", [ "maps = 18000" ] ] do
        match corpusSrc ("memfree/" + file) with
        | None -> fail $"memfree/{file}" "corpus file not found"
        | Some src -> census $"memfree/{file}: outstanding blocks do not grow with the trips (ASan)" src big small want
    // ---- memfree/051: the leading-axis fold's state, top level and function ---
    (match corpusSrc "memfree/051_owned_move_leading_axis_fold.blade" with
     | None -> fail "memfree/051 (G92)" "corpus file not found"
     | Some src ->
        (let name = "memfree/051 (G92): the fold state's move frees at main (ledger) and in a function"
         match emit src with
         | Error e -> fail name e
         | Ok (cpp, ds) ->
            let applied = records ds |> List.filter (fun d -> d.Outcome = Effects.Applied)
            let moves = Text.RegularExpressions.Regex.Matches(cpp, @"deallocate<typename promote<double, 1>::type, nullptr>\((__v\d+)\.data, \1\.extents\);( delete\[\] \w+;)? \1 = __v\d+;")
            if applied.Length < 2 then fail name (sprintf "owned-move records: %A" (records ds |> List.map outcomeText))
            elif moves.Count < 2 then fail name ($"{moves.Count} owned moves in the emission (want >= 2: main and fold_rows)")
            else pass name ($"{moves.Count} owned moves; {applied.Length} applied records"))
        census "memfree/051 (G92): outstanding blocks do not grow with the rows (ASan)" src "type Rows = Idx<40>" "type Rows = Idx<4>" [ "s = [40.0, 60.0, 80.0]"; "f = [40.0, 60.0, 80.0]" ])
    // ---- memfree/052: the declines ------------------------------------------
    (let name = "memfree/052 (G92, G964): a captured target and one with a row view keep the previous pool until the body ends, a copied one frees; values unchanged"
     match corpusSrc "memfree/052_owned_move_declines_capture_and_alias.blade" with
     | None -> fail name "corpus file not found"
     | Some src ->
     match emit src with
     | Error e -> fail name e
     | Ok (_, ds) ->
        let rs = records ds |> List.map outcomeText
        let waits (why: string) = records ds |> List.exists (fun d -> keptToTheEnd d && d.Evidence |> List.exists (fun e -> e.StartsWith ("not freed at once: " + why)))
        if rs.Length <> 3 || rs |> List.exists (fun r -> r <> "applied") then fail name (sprintf "want three applied moves: %A" rs)
        elif not (waits "a captured target needs a literal or a proved stored copy" && waits "it is read where its pool could be aliased")
             || (records ds |> List.filter keptToTheEnd).Length <> 2 then
            fail name (String.concat " | " (records ds |> List.collect (fun d -> d.Evidence)))
        else
        match run src false "" with
        | Error e -> fail name (snd e)
        | Ok t when t.Contains "c = 140.0" && t.Contains "d = 140.0" && t.Contains "e = 161.0" -> pass name (String.concat " | " rs)
        | Ok t -> fail name ($"values: {t}"))
    // ---- memfree/053: a module binding is never the moved value -------------
    (let name = "memfree/053 (G92): a module binding as the moved value declines; every binding prints its cells"
     match corpusSrc "memfree/053_owned_move_declines_module_binding_value.blade" with
     | None -> fail name "corpus file not found"
     | Some src ->
     match emit src with
     | Error e -> fail name e
     | Ok (_, ds) ->
        let rs = records ds |> List.map outcomeText
        if not (rs |> List.exists (fun r -> r.StartsWith "declined -- the value `r1` is a module binding")) then fail name (sprintf "records %A" rs)
        else
        match run src false "" with
        | Error e -> fail name (snd e)
        | Ok t when t.Contains "r1 = [2.0, 3.0, 4.0]" && t.Contains "t = [3.0, 4.0, 5.0]" -> pass name (String.concat " | " rs)
        | Ok t -> fail name ($"values: {t}"))    // ---- memfree/054: a staged value borrowing its input's extents ----------
    (let name = "memfree/054 (G92): a staged pipeline value (borrowed extents table) -- ASan clean, values"
     match corpusSrc "memfree/054_owned_move_staged_value_borrowed_extents.blade" with
     | None -> fail name "corpus file not found"
     | Some src ->
     match run src false "", run src true "" with
     | Error e, _ -> fail name (snd e)
     | _, Error e when unavailable e -> skip name (snd e)
     | _, Error e -> fail name (snd e)
     | Ok plain, Ok asan ->
         if asan.Contains "ERROR: AddressSanitizer" then fail name ($"ASan reported: {asan}")
         elif [ plain; asan ] |> List.exists (fun t -> not (t.Contains "s = 50.0" && t.Contains "s2 = 70.0")) then fail name ($"values: {plain}")
         else pass name "ASan clean; s = 50.0, s2 = 70.0")    // ---- the knob ------------------------------------------------------------
    // ---- memfree/086: a retained target declines (gap G221 m8) --------------
    (let name = "memfree/086 (G221): a target a retaining row kernel names declines the move; ASan clean, values"
     match corpusSrc "memfree/086_retained_pool_declines_the_owned_move.blade" with
     | None -> fail name "corpus file not found"
     | Some src ->
     match emit src with
     | Error e -> fail name e
     | Ok (_, ds) ->
        let rs = records ds |> List.map outcomeText
        if not (rs |> List.exists (fun r -> r.StartsWith "declined -- it is read inside a computed map whose kernel may retain it")) then
            fail name (sprintf "records %A" rs)
        else
        match run src false "", run src true "" with
        | Error e, _ -> fail name (snd e)
        | _, Error e when unavailable e -> skip name (snd e)
        | _, Error e -> fail name (snd e)
        | Ok plain, Ok asan ->
            if asan.Contains "ERROR: AddressSanitizer" then fail name ($"ASan reported: {asan}")
            elif [ plain; asan ] |> List.exists (fun t -> not (t.Contains "result = 119.0" && t.Contains "saved = [8.0, 10.0, 12.0]")) then fail name ($"values: {plain}")
            else pass name (String.concat " | " rs + "; ASan clean"))
    // ---- loops/837-839: a kernel-block let owns its pool (gap G245 (a)) ------
    // The block frees the pool at its end and a rebinding copies the literal in
    // and frees it: the outstanding blocks at 40 trips equal those at 4 (no
    // knob: a leak fix). The values are pinned by the corpus files.
    for (rel, want40, want4) in [ ("loops/837_kernel_local_array_rebinding_frees_per_trip.blade", "total = 1020.0", "total = 30.0")
                                  ("loops/838_kernel_local_rank2_rebinding_frees_per_trip.blade", "total = 760.0", "total = 76.0")
                                  ("loops/839_kernel_local_array_conditional_rebinding_frees.blade", "total = 234.0", "total = 18.0") ] do
        let name = $"""{rel.Substring(0, rel.IndexOf('_'))} (G245): a kernel-block let frees its pools every trip (ASan, 40 vs 4 trips)"""
        match corpusSrc rel with
        | None -> fail name "corpus file not found"
        | Some src ->
        let src4 = src.Replace("type Trips = Idx<40>", "type Trips = Idx<4>")
        match run src true "", run src4 true "" with
        | Error e, _ | _, Error e when unavailable e -> skip name (snd e)
        | Error e, _ | _, Error e -> fail name (snd e)
        | Ok t40, Ok t4 ->
            if t40.Contains "ERROR: AddressSanitizer" || t4.Contains "ERROR: AddressSanitizer" then fail name ($"ASan reported: {t40} {t4}")
            elif not (t40.Contains want40 && t4.Contains want4) then fail name ($"values: {t40} | {t4}")
            else
            match blocks t40, blocks t4 with
            | Some b40, Some b4 when b40 = b4 -> pass name ($"outstanding blocks {b40} at 40 trips = {b4} at 4; ASan clean")
            | Some b40, Some b4 -> fail name ($"outstanding blocks {b40} at 40 trips vs {b4} at 4: a per-trip pool survives")
            | _ -> fail name ($"no census line: {t40}")
    // ---- the plan and the C++ agree (gap G971) -------------------------------
    // Every move the plan calls applied is in the emitted program: the target's pool
    // freed and the value's taken, or the value's cells copied in and its pool freed
    // (a literal of a kernel block, G245). Over every corpus program that assigns a
    // whole name of its own; `memfree/675` is the shape the plan used to claim alone.
    (let name = "G971: every owned move the plan reports is in the emitted C++"
     let assignsAName (src: string) =
         Text.RegularExpressions.Regex.Matches(src, @"let mut (\w+)")
         |> Seq.map (fun m -> m.Groups[1].Value) |> Seq.distinct
         |> Seq.exists (fun x -> Text.RegularExpressions.Regex.IsMatch(src, @"(?m)(^|[;{])\s*" + x + @" = "))
     let corpusRoot =
         [ Path.Combine(Directory.GetCurrentDirectory(), "tests", "corpus"); Path.Combine(AppContext.BaseDirectory, "tests", "corpus") ]
         |> List.tryFind Directory.Exists
     // (a target of literal lengths keeps its own table and takes the cells alone, G1050)
     let taken = Text.RegularExpressions.Regex(@"(?:deallocate\w*<[^;\n]*>|deallocate_sparse)\((\w+)(?:\.data, \1\.extents)?\);(?: delete\[\] \w+;)? \1(?:\.data)? = (\w+)(?:\.data)?;")
     let copiedIn = Text.RegularExpressions.Regex(@"std::copy_n\(pool_base\((\w+)\.data\), \d+, pool_base\((\w+)\.data\)\); (?:deallocate<[^;\n]*>\(|delete\[\] )\1\.data")
     // (lengths only the run knows: the target takes the cells, and the table that differs, G1050)
     let takenOver = Text.RegularExpressions.Regex(@"deallocate\w*<[^;\n]*>\((\w+)\.data, \1\.extents\); \w+__gone\.take\(\1, (\w+), (?:true|false)\)")
     // an array another name may stand for is not moved out: it is kept to the end of the body (G964)
     let kept = Text.RegularExpressions.Regex(@"\w+__gone\.keep\((\w+)\.data, [^\n]*?\}\);(?: \w+__gone\.table\([^;]*\);)? (\w+)(?:\.data)? = (\w+)(?:\.data)?;")
     let planned = Text.RegularExpressions.Regex(@"C\+\+ lane: (\d+) whole-array")
     let plannedKept = Text.RegularExpressions.Regex(@"C\+\+ lane: no move at (\d+) reassignment")
     match corpusRoot with
     | None -> fail name "corpus folder not found"
     | Some root ->
        let mutable programs = 0
        let mutable moves = 0
        let missing = ResizeArray<string>()
        for file in Directory.GetFiles(root, "*.blade", SearchOption.AllDirectories) |> Array.sort do
            let src = File.ReadAllText file
            if not (src.Contains "ERROR:") && assignsAName src then
                match emit (src.Substring(src.IndexOf '\n' + 1)) with
                | Error _ -> ()
                | Ok (cpp, ds) ->
                    let count (plan: Text.RegularExpressions.Regex) =
                        records ds |> List.filter (fun d -> d.Outcome = Effects.Applied)
                        |> List.sumBy (fun d -> d.Evidence |> List.sumBy (fun e -> let m = plan.Match e in if m.Success then int (m.Groups[1].Value) else 0))
                    let want = count planned
                    let wantKept = count plannedKept
                    let madeKept = kept.Matches cpp |> Seq.map (fun m -> m.Groups[2].Value, m.Groups[3].Value) |> Seq.distinct |> Seq.length
                    if madeKept < wantKept then missing.Add ($"{Path.GetFileName file}: {wantKept} kept arrays planned, {madeKept} emitted")
                    if want > 0 then
                        let made =
                            (taken.Matches cpp |> Seq.map (fun m -> m.Groups[1].Value, m.Groups[2].Value) |> List.ofSeq)
                            @ (takenOver.Matches cpp |> Seq.map (fun m -> m.Groups[1].Value, m.Groups[2].Value) |> List.ofSeq)
                            @ (copiedIn.Matches cpp |> Seq.map (fun m -> m.Groups[2].Value, m.Groups[1].Value) |> List.ofSeq)
                            |> List.distinct |> List.length
                        programs <- programs + 1
                        moves <- moves + want
                        if made < want then missing.Add ($"{Path.GetFileName file}: {want} planned, {made} emitted")
        if missing.Count > 0 then fail name (String.concat " | " missing)
        elif programs < 30 then fail name ($"only {programs} programs with an applied move: the check found nothing to compare")
        else pass name ($"{moves} moves of {programs} programs"))
    (let name = "BLADE_OWNED_MOVE=0: every candidate declines, the emission keeps the pointer move"
     match corpusSrc "memfree/050_owned_move_function_reassign.blade" with
     | None -> fail name "corpus file not found"
     | Some src ->
     use _o = pinEnv "BLADE_OWNED_MOVE" "0"
     match emit src with
     | Error e -> fail name e
     | Ok (cpp, ds) ->
        let rs = records ds |> List.map outcomeText
        if rs |> List.forall (fun r -> r = "declined -- disabled by BLADE_OWNED_MOVE") && not rs.IsEmpty
           && not (Text.RegularExpressions.Regex.IsMatch(cpp, @"nullptr>\((__v\d+)\.data, \1\.extents\);( delete\[\] \w+;)? \1 = __v\d+;")) then
            pass name (String.concat " | " rs)
        else fail name (sprintf "records %A" rs))
    (try Directory.Delete(work, true) with _ -> ())
    printFooter blockName [ $"{passed} passed"; $"{failed} failed"; $"{skipped} skipped" ]
    { Block = blockName; Passed = passed; Failed = failed; Skipped = skipped; FailedNames = names }
