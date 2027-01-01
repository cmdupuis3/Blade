/// The NaN rule's deferred flag (decision G848, BLADE_NAN_POISON), over the finished
/// text of a module's functions.
///
/// A test that stops the program leaves its loop, and a loop with such an exit is not
/// vectorized. So a loop whose only stops are NaN tests runs first with their quiet
/// twins (blade_runtime.hpp, `blade_quiet`), which set a flag, and only if the flag is
/// set again as written: that run stops at the first NaN in the loop's own order. It
/// stops in any case: g++ may round a cell of the second run another way, or the cells
/// may lie in storage the first run wrote over.
///
/// The emitters write a map's flat loop so themselves (CodeGenLoopNest.replayedLoop), and
/// a fold (CodeGenBinding.nanDeferredFold). This pass finds the loops that many other
/// places write: the innermost loop of a nest, a block that a fold rides on, a row
/// of a recursion. It takes a loop only when it can read all of it:
///   * an innermost counted loop over cells the emitter claims independent
///     (`BLADE_IVDEP`, `BLADE_OMP_SIMD`), whose last statement stores one cell of an
///     array that nothing else in the loop names;
///   * no other operation that can stop, and no call of a function of the program that
///     `callable` does not vouch for (it writes nothing, and only a NaN can stop it).
/// Any other loop keeps the stop inside.
module Blade.CodeGenNanLoops

open System.Text.RegularExpressions

let private test = "blade_rt::nan_test("
let private header = Regex @"^\s*for \(size_t (\w+) = .+; \1 < .+; \1\+\+\)( \{)?$"
let private pragma = Regex @"^\s*BLADE_(?:IVDEP|OMP_SIMD)(?:_WIDE\((\d+)\))?$"
let private store = Regex @"^\s*(\w+)(?:\[[^\[\]]*\])+ = .*;$"
/// A call by a plain name (not `blade_x::f(`, not a method).
let private plainCall = Regex @"(?<![\w:.>])([A-Za-z_]\w*)\s*\("
let private casts = set [ "int64_t"; "int32_t"; "uint32_t"; "uint64_t"; "size_t"; "double"; "float"; "sizeof"; "return" ]
/// Does this line close every brace it opens (a lambda written and called in it)?
let private balanced (line: string) : bool =
    let mutable depth, low = 0, 0
    for ch in line do
        if ch = '{' then depth <- depth + 1
        elif ch = '}' then
            depth <- depth - 1
            low <- min low depth
    depth = 0 && low = 0
/// Why the loop of `body` has to keep its stops; None when it need not.
let private refusal (callable: string -> bool) (body: string list) : string option =
    let text = String.concat "\n" body
    let last = body |> List.filter (fun l -> l.Trim() <> "") |> List.tryLast |> Option.defaultValue ""
    let stored = store.Match last
    if text.Replace(test, "").Contains "blade_rt::" then Some "another operation in the loop can stop"
    elif not stored.Success then Some "the loop does not end in the store of one cell"
    elif Regex.Matches(text, @"\b" + Regex.Escape stored.Groups[1].Value + @"\b").Count <> 1 then Some "the loop reads the array it writes"
    elif plainCall.Matches text |> Seq.exists (fun m -> not (casts.Contains m.Groups[1].Value || callable m.Groups[1].Value)) then Some "the loop calls a function that may write or stop"
    else None

/// The lines of one emitted item with its loops settled. `report`: the outcome of each
/// loop that holds a test (None: deferred, Some why: kept).
let settle (callable: string -> bool) (report: string option -> unit) (lines: string list) : string list =
    if not (lines |> List.exists (fun l -> l.Contains test)) then lines
    else
        let a = lines |> List.collect (fun l -> l.Split '\n' |> List.ofArray) |> Array.ofList
        let out = ResizeArray<string>()
        let mutable i = 0
        while i < a.Length do
            let h = header.Match a[i]
            // an innermost loop: each line of its body closes what it opens, or the body is one statement
            let endAt =
                if not h.Success || i + 1 >= a.Length then None
                elif h.Groups[2].Success then
                    let mutable j = i + 1
                    while j < a.Length && balanced a[j] && not (a[j].TrimStart().StartsWith "for ") do j <- j + 1
                    if j < a.Length && a[j].Trim() = "}" then Some j else None
                else (if a[i + 1].TrimEnd().EndsWith ";" then Some (i + 1) else None)
            match endAt with
            | Some stop when a[i .. stop] |> Array.exists (fun l -> l.Contains test) ->
                let loop = List.ofArray a[i .. stop]
                let body = if h.Groups[2].Success then List.ofArray a[i + 1 .. stop - 1] else [ a[stop] ]
                let claimed = if out.Count = 0 then Match.Empty else pragma.Match out[out.Count - 1]
                // (the second run of a loop that is settled already: it is meant to stop)
                let settled = out.Count > 0 && out[out.Count - 1].Contains "if (BLADE_UNLIKELY("
                if settled then out.AddRange loop
                else
                    match (if claimed.Success then refusal callable body else Some "its cells are not claimed independent") with
                    | Some why ->
                        report (Some why)
                        out.AddRange loop
                    | None ->
                        report None
                        let ind = a[i].Substring(0, a[i].Length - a[i].TrimStart().Length)
                        out.RemoveAt (out.Count - 1)
                        out.Add (ind + "{ // NaN tests as a flag; the loop runs again as written if it is set")
                        out.Add (ind + "int64_t __bad = 0;")
                        out.Add (ind + (if claimed.Groups[1].Success then $"BLADE_OMP_SIMD_QUIET_WIDE({claimed.Groups[1].Value})" else "BLADE_OMP_SIMD_QUIET"))
                        out.AddRange (loop |> List.map (fun l -> l.Replace (test, "blade_quiet::nan_test(__bad, ")))
                        out.Add (ind + "if (BLADE_UNLIKELY(__bad != 0)) {")
                        out.AddRange loop
                        out.Add (ind + (Blade.CodeGenLoopNest.nanStopOf (String.concat "\n" body) |> Option.defaultValue ""))
                        out.Add (ind + "}")
                        out.Add (ind + "}")
                i <- stop + 1
            | _ ->
                out.Add a[i]
                i <- i + 1
        List.ofSeq out
