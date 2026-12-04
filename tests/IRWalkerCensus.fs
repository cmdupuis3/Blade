// The IR walker census (cleanup K10): every hand-written recursive walker over
// IRExpr declares how it treats the cases it does not list.
//
// IR.(|ExprShape|) is the one exhaustive statement of every IRExpr case's
// children, and the generic walkers fold over it. A HAND-WRITTEN walker -- a
// `let rec` that matches some IRExpr cases, recurses into their children by
// hand and ends in `| _ -> <default>` -- silently skips every case it does not
// list, including a case added later. This block finds every such function in
// src/ by reading the source and requires each to be in one of three states:
//
//   1. CONVERTED: it is no longer one (a generic walker does the descent), so
//      the scanner does not see it any more (docs/reference/ir-walkers.md keeps
//      the history by hand, below the generated table);
//   2. EXHAUSTIVE BY CONSTRUCTION, read from the code, never declared: every
//      outermost IR match that recurses has no unguarded default arm (the
//      compiler then checks it lists every case), or descends in its default
//      (`| ExprShape ..`, childrenOf / rebuildWith / a generic walker), or hands
//      the node to the walker again; or the match is a generic walker's
//      callback; or the generic descent stands outside every arm;
//   3. DELIBERATELY SHALLOW: a marker in the comment block directly above its
//      head (or on the line after it),
//        // WALKER: <spine|whitelist|evaluator|rule|channel> -- <reason>
//      whose reason says what the default answers and why that is the SAFE
//      answer for a node the walker has never heard of. A default that answers
//      "nothing here" for a question about the whole tree is never markable:
//      such a walker is converted or made exhaustive, or it is an open FINDING
//      listed in `knownFindings` below (with its review-page row).
//
// THE RECOGNITION RULE. A recursive definition (`let rec f`, or an `and f`
// member of a function rec group, at any depth) whose OWN body (lines not
// owned by a nested recursive definition) has a match arm headed by an IRExpr
// constructor or one of IR.fs's IRExpr views, and that recurses -- calls a
// member of its rec group or a local alias of one (`let go = walk a`) -- from
// such an arm (the arm's bar line plus the lines indented past the bar), or
// whose own body names ExprShape / childrenOf / rebuildWith / BinderShape and
// calls a member. A recursion over types or over a rec chain that only
// dispatches is not a walker.
//
// The checks (src/ only):
//   * the scanner on fixed shapes (F1's old shape is open; its generic and its
//     marked spellings are not);
//   * every walker is in state 2, carries a well-formed marker, or is a known
//     finding; a marker on a state-2 walker or on no walker, and a known
//     finding that no longer names an open walker, are STALE and fail;
//   * standalone only (`blade test ir-traversal`): docs/reference/ir-walkers.md
//     is the census's rendering (`blade test ir-traversal --write`).
module Blade.Tests.IRWalkerCensus

open System
open System.IO
open System.Text.RegularExpressions
open Microsoft.FSharp.Reflection
open Blade.Tests.TestHarness

/// Open walkers whose fail-open default is a recorded finding, not a marker:
/// (file, function, review-page row). Each leaves this list when it is fixed.
let private knownFindings : (string * string * string) list =
    [ "src/IRMono.fs", "refuseEnumKeyArithModule/typeOf", "K10-F4"
      "src/Lowering.fs", "writeRulesExprHoldsStorageF", "K10-F6"
      "src/Interp/Loops.fs", "materializeApply", "K10-F9"
      "src/Interp/Loops.fs", "evalArrayNode", "K10-F10" ]

/// The same for the optimizer and the generators (round K, wave 2, lane k10b).
let private knownFindingsK10b : (string * string * string) list =
    [ "src/CodeGenBinding.fs", "collectReduceDeferredCaptureIds/isMap", "K10b-F2"
      "src/OptimizeSiblingFolds.fs", "sfProcessRegion/structural", "K10b-F3"
      "src/OptimizeSiblingFolds.fs", "shareSiblingFoldsModule/sfTotal", "K10b-F4"
      "src/OptimizeCompaction.fs", "fuseSelectedTerminalModule/total", "K10b-F4"
      "src/OptimizeSliceWrites.fs", "fuseSliceWritesModule/isDeferredForm", "K10b-F5"
      "src/OptimizeSort.fs", "planSortForms/valueDeferred", "K10b-F6"
      "src/EmitLlvm.fs", "setSpine/isWrapper", "K10b-F7"
      "src/EmitLlvm.fs", "callArgsNeedOrder/isWrapper", "K10b-F7"
      "src/EmitLlvm.fs", "bindNamed", "K10b-F8"
      "src/EmitLlvm.fs", "emitArr/isDeferredFrom", "K10b-F9"
      "src/EmitLlvm.fs", "forceCopyInputs", "K10b-F10"
      "src/EmitLlvm.fs", "forceCopyInputs/membersOf", "K10b-F10"
      "src/EmitLlvm.fs", "emitTupleParts/leavesOf", "K10b-F10"
      "src/EmitLlvm.fs", "forcePrivatePrereqs", "K10b-F11"
      "src/EmitLlvm.fs", "applyToArr", "K10b-F11"
      "src/EmitLlvm.fs", "forcePrivateOperandInputs/isMapCapture", "K10b-F12"
      "src/EmitLlvm.fs", "forceComputeOperandsAtTop/resolve", "K10b-F14"
      "src/EmitLlvm.fs", "deferredBindingIds/deferredValue", "K10b-F15" ]

let private allKnownFindings = knownFindings @ knownFindingsK10b

let private categories = [ "spine"; "whitelist"; "evaluator"; "rule"; "channel" ]
let private categoryList = String.concat "|" categories

// ---------------------------------------------------------------------------
// The scanner
// ---------------------------------------------------------------------------

/// IRExpr's case names, by reflection, plus IR.fs's IRExpr views.
let private heads : Set<string> =
    let cases = FSharpType.GetUnionCases(typeof<Blade.IR.IRExpr>) |> Array.map _.Name |> Set.ofArray
    Set.union cases
        (Set.ofList [ "IRApp"; "CallOfNamed"; "IndexOfNamed"; "ReduceOfNamed"; "ProjOfNamed"; "NegIntLit"
                      "ExprShape"; "BinderShape"; "CarriedType"; "TypeVia"; "IntValued" ])

let private armRe = Regex(@"^(\s*)\|\s*(?:\(\s*)*(?:ValueSome\s*\(?\s*|Some\s*\(?\s*)?([A-Z]\w*)\b", RegexOptions.Compiled)
let private wildRe = Regex(@"^(\s*)\|\s*_\s*(when\b|->)", RegexOptions.Compiled)
let private varArmRe = Regex(@"^\s*\|\s*[a-z_]\w*\s*(->|when\b|as\b)", RegexOptions.Compiled)
let private guardedRe = Regex(@"^\s*\|\s*\S+\s+when\b", RegexOptions.Compiled)
let private barRe = Regex(@"^\s*\|", RegexOptions.Compiled)
let private defRe = Regex(@"^(\s*)(let\s+rec|and)\s+(?:inline\s+|private\s+|internal\s+)*(\(\|[^)]*\|\)|[A-Za-z_][\w']*)", RegexOptions.Compiled)
let private anyLetRe = Regex(@"^(\s*)(?:let|and)\s+(?:rec\s+|inline\s+|private\s+|internal\s+|mutable\s+)*([A-Za-z_][\w']*)", RegexOptions.Compiled)
let private openRe = Regex(@"^(\s*)(type|let|module|exception|open|\[<)\b", RegexOptions.Compiled)
let private aliasRe = Regex(@"^\s*let\s+(?:rec\s+|inline\s+)*([a-z_][\w']*)\b(.*?)=(.*)$", RegexOptions.Compiled)
let private genericDescentRe = Regex(@"\b(ExprShape|childrenOf|rebuildWith|BinderShape)\b", RegexOptions.Compiled)
let private genericWalkRe = Regex(@"\b(mapIRExpr|iterIRExpr|existsIRExpr|visitTopDown|rewriteTopDown|collectVarRefsIR)\b", RegexOptions.Compiled)
let private callbackRe = Regex(@"\b(mapIRExpr|iterIRExpr|existsIRExpr|visitTopDown|rewriteTopDown)\b[^\n]*\b(fun|function)\b", RegexOptions.Compiled)
let private markerRe = Regex(@"^\s*//\s*WALKER:\s*(.*)$", RegexOptions.Compiled)
let private markerGrammarRe = Regex(@"^(\w+) -- (\S.*\S)$", RegexOptions.Compiled)

let private indentOf (s: string) = s.Length - s.TrimStart(' ').Length

/// A line without its trailing `//` comment (outside a string literal).
let private stripComment (s: string) : string =
    let mutable inString = false
    let mutable cut = -1
    let mutable i = 0
    while cut < 0 && i < s.Length - 1 do
        let c = s[i]
        if c = '"' && (i = 0 || s[i - 1] <> '\\') then inString <- not inString
        elif not inString && c = '/' && s[i + 1] = '/' then cut <- i
        i <- i + 1
    if cut >= 0 then s.Substring(0, cut) else s

/// The code view of a file: comment lines blank, trailing comments cut.
let private codeLines (raw: string[]) : string[] =
    let mutable inBlock = false
    raw |> Array.map (fun ln ->
        let st = ln.Trim()
        if inBlock then
            (if st.Contains "*)" then inBlock <- false)
            ""
        elif st.StartsWith "(*" && not (st.StartsWith "(*)") then
            (if not (st.Contains "*)") then inBlock <- true)
            ""
        elif st.StartsWith "//" then ""
        else (stripComment ln).TrimEnd())

type WalkerState =
    | Exhaustive
    | Generic
    | Marked of category: string * reason: string
    | Open of defaultLine: int

type Walker =
    { File: string
      Name: string          // qualified: `top/inner`, `#n` when a name repeats
      Head: int             // 1-based line of the head
      Lines: int
      State: WalkerState
      /// The state read from the code alone (a marker on a state-2 walker is stale).
      Structural: WalkerState
      MarkerLine: int option
      MarkerText: string option }

type private Def = { Name: string; Indent: int; Start: int; mutable End: int; Group: int }

/// The end of a definition starting at `s` with indentation `k`: the last
/// non-blank line before the first non-blank line indented at most `k`.
let private spanEnd (code: string[]) (s: int) (k: int) : int =
    let n = code.Length
    let mutable e = n - 1
    let mutable j = s + 1
    let mutable found = false
    while not found && j < n do
        if code[j].Trim() <> "" && indentOf code[j] <= k then
            e <- j - 1
            found <- true
        j <- j + 1
    while e > s && code[e].Trim() = "" do e <- e - 1
    e

/// The arm at bar line `j`: its line and every following line indented past the bar.
let private armEnd (code: string[]) (j: int) (e: int) : int =
    let col = indentOf code[j]
    let mutable nx = j + 1
    while nx <= e && (code[nx].Trim() = "" || indentOf code[nx] > col) do nx <- nx + 1
    nx

let private wordRe (names: string list) : Regex =
    Regex(names |> List.map (fun x -> @"(?<![\w.'])" + Regex.Escape x + @"(?![\w'])") |> String.concat "|")

/// The marker attached to the head at `s` (0-based): in the contiguous block of
/// comment / attribute lines directly above it, or on the line after it.
let private markerAt (raw: string[]) (s: int) : (int * string) option =
    let mutable j = s - 1
    let mutable found = None
    while found.IsNone && j >= 0 && (raw[j].TrimStart().StartsWith "//" || raw[j].TrimStart().StartsWith "[<") do
        let m = markerRe.Match raw[j]
        if m.Success then found <- Some (j, m.Groups[1].Value.Trim())
        j <- j - 1
    match found with
    | Some _ -> found
    | None when s + 1 < raw.Length && (markerRe.Match raw[s + 1]).Success -> Some (s + 1, (markerRe.Match raw[s + 1]).Groups[1].Value.Trim())
    | None -> None

/// Every walker of one file (`rel` is its repo-relative path), and the 1-based
/// lines of every `// WALKER:` marker in it.
let scanFile (rel: string) (raw: string[]) : Walker list * int list =
    let code = codeLines raw
    let n = code.Length
    // the recursive definitions, with their rec groups
    let defs = Collections.Generic.List<Def>()
    let kindAt = Collections.Generic.Dictionary<int, string>()
    let groupAt = Collections.Generic.Dictionary<int, int>()
    let mutable gid = 0
    for i in 0 .. n - 1 do
        let ln = code[i]
        if ln.Trim() <> "" then
            let k = indentOf ln
            let m = defRe.Match ln
            let o = openRe.Match ln
            if m.Success && m.Groups[2].Value.StartsWith "let" then
                gid <- gid + 1
                groupAt[k] <- gid
                kindAt[k] <- "fun"
                defs.Add { Name = m.Groups[3].Value; Indent = k; Start = i; End = i; Group = gid }
            elif m.Success && m.Groups[2].Value = "and" then
                if kindAt.ContainsKey k && kindAt[k] = "fun" then
                    defs.Add { Name = m.Groups[3].Value; Indent = k; Start = i; End = i; Group = groupAt[k] }
            elif o.Success then
                kindAt[k] <- (if o.Groups[2].Value = "type" then "type" else "other")
    for d in defs do d.End <- spanEnd code d.Start d.Indent
    // every line belongs to the innermost recursive definition holding it
    let owner = Array.create n -1
    defs
    |> Seq.mapi (fun i d -> i, d)
    |> Seq.sortByDescending (fun (_, d) -> d.End - d.Start)
    |> Seq.iter (fun (i, d) -> for j in d.Start .. d.End do owner[j] <- i)
    // every definition (recursive or not), for qualified names
    let allLets =
        [ for i in 0 .. n - 1 do
            let m = anyLetRe.Match code[i]
            if m.Success then yield (m.Groups[2].Value, indentOf code[i], i, spanEnd code i (indentOf code[i])) ]
    let qualify (d: Def) =
        let outer =
            allLets |> List.filter (fun (_, k, s, e) -> k < d.Indent && s < d.Start && e >= d.End)
            |> List.sortBy (fun (_, k, _, _) -> k)
        match outer with
        | (top, _, _, _) :: _ -> $"{top}/{d.Name}"
        | [] -> d.Name
    let walkers = Collections.Generic.List<Walker>()
    for di in 0 .. defs.Count - 1 do
        let d = defs[di]
        let s, e = d.Start, d.End
        let own = [ for j in s .. e do if owner[j] = di then yield j ]
        let isIrArm (j: int) =
            let m = armRe.Match code[j]
            m.Success && heads.Contains m.Groups[2].Value
        let arms = own |> List.filter isIrArm
        let members = defs |> Seq.filter (fun x -> x.Group = d.Group && not (x.Name.StartsWith "(|")) |> Seq.map _.Name |> List.ofSeq
        if not arms.IsEmpty && not members.IsEmpty then
            let head = code[s]
            let afterName = head.Substring(min head.Length (head.IndexOf d.Name + d.Name.Length))
            let body = afterName + "\n" + String.Join("\n", code[s + 1 .. e])
            if (wordRe members).IsMatch body then
                // local aliases of a member, to a fixpoint
                let mutable names = members
                let mutable changed = true
                while changed do
                    changed <- false
                    let re = wordRe names
                    for j in s + 1 .. e do
                        let am = aliasRe.Match code[j]
                        if am.Success && not (List.contains am.Groups[1].Value names) && re.IsMatch am.Groups[3].Value then
                            names <- names @ [ am.Groups[1].Value ]
                            changed <- true
                let callRe = wordRe names
                let armCols = arms |> List.map (fun j -> indentOf code[j]) |> Set.ofList
                let isDefault (j: int) = wildRe.IsMatch code[j] || varArmRe.IsMatch code[j]
                let segment (j: int) = String.Join("\n", code[j .. armEnd code j e - 1])
                // recursion from an IR arm, and the lines those arms cover
                let mutable fromIr = false
                let covered = Collections.Generic.HashSet<int>()
                for j in own do
                    if barRe.IsMatch code[j] && armCols.Contains (indentOf code[j]) then
                        let ir = isIrArm j
                        if ir || isDefault j then
                            for x in j .. armEnd code j e - 1 do covered.Add x |> ignore
                            if ir && callRe.IsMatch (segment j) then fromIr <- true
                let ownText = String.Join("\n", own |> List.map (fun j -> code[j]))
                if not fromIr && genericDescentRe.IsMatch ownText then fromIr <- true
                if fromIr then
                    // the matches of the own body (offside rule)
                    let matches = Collections.Generic.List<Collections.Generic.List<int>>()
                    let openAt = Collections.Generic.Dictionary<int, int>()
                    for j in own do
                        let ln = code[j]
                        if ln.Trim() <> "" && j <> s then
                            let k = indentOf ln
                            if barRe.IsMatch ln then
                                for c in List.ofSeq openAt.Keys do if c > k then openAt.Remove c |> ignore
                                if not (openAt.ContainsKey k) then
                                    openAt[k] <- matches.Count
                                    matches.Add(Collections.Generic.List<int>())
                                matches[openAt[k]].Add j
                            else
                                for c in List.ofSeq openAt.Keys do if c >= k then openAt.Remove c |> ignore
                    let irSpans =
                        [ for mt in matches do
                            if mt |> Seq.exists isIrArm then
                                for j in mt do yield (j, armEnd code j e) ]
                    let enclosing =
                        defs |> Seq.filter (fun x -> not (obj.ReferenceEquals(x, d)) && x.Start < s && x.End >= e)
                        |> Seq.sortByDescending _.Start |> Seq.tryHead
                    let ps, pe = match enclosing with Some x -> x.Start, x.End | None -> s, e
                    let calledBack =
                        Regex(@"\b(mapIRExpr|iterIRExpr|existsIRExpr|visitTopDown|rewriteTopDown)\s+(\([^)]*\)\s+)?" + Regex.Escape d.Name + @"\b")
                            .IsMatch (String.Join("\n", code[ps .. pe]))
                    let openDefaults =
                        [ for mt in matches do
                            let first = mt[0]
                            let nested = irSpans |> List.exists (fun (a, b) -> a < first && first < b)
                            let arms =
                                [ for j in mt ->
                                    let m = armRe.Match code[j]
                                    let h = if m.Success then m.Groups[2].Value else ""
                                    let seg = segment j
                                    let afterArrow = match seg.IndexOf "->" with -1 -> seg | p -> seg.Substring(p + 2)
                                    {| Line = j; Head = h; Default = isDefault j; Guarded = guardedRe.IsMatch code[j]
                                       Rec = callRe.IsMatch seg
                                       Gen = genericDescentRe.IsMatch afterArrow || genericWalkRe.IsMatch afterArrow
                                             || h = "ExprShape" || h = "BinderShape" |} ]
                            let descends = arms |> List.exists _.Rec
                            let defaults = arms |> List.filter (fun a -> a.Default && not a.Guarded)
                            let ir = arms |> List.exists (fun a -> heads.Contains a.Head)
                            if not nested && ir && descends && not defaults.IsEmpty
                               && not (arms |> List.exists (fun a -> a.Head = "ExprShape"))
                               && not (defaults |> List.forall (fun a -> a.Gen || a.Rec))
                               && not (callbackRe.IsMatch (String.Join("\n", code[max s (first - 6) .. first - 1])))
                               && not calledBack then
                                yield defaults.Head.Line + 1 ]
                    let generic = genericDescentRe.IsMatch ownText || genericWalkRe.IsMatch ownText
                    let outside = String.Join("\n", own |> List.filter (fun j -> not (covered.Contains j)) |> List.map (fun j -> code[j]))
                    let marker = markerAt raw s
                    let structural =
                        if openDefaults.IsEmpty then (if generic then Generic else Exhaustive)
                        elif genericDescentRe.IsMatch outside then Generic
                        else Open openDefaults.Head
                    let state =
                        match marker with
                        | Some (_, text) ->
                            let g = markerGrammarRe.Match text
                            if g.Success then Marked (g.Groups[1].Value, g.Groups[2].Value) else Marked ("", text)
                        | None -> structural
                    walkers.Add
                        { File = rel; Name = qualify d; Head = s + 1; Lines = e - s + 1; State = state; Structural = structural
                          MarkerLine = marker |> Option.map (fun (j, _) -> j + 1)
                          MarkerText = marker |> Option.map snd }
    // a name repeated in a file gets its ordinal
    let named =
        walkers
        |> Seq.groupBy _.Name
        |> Seq.collect (fun (_, ws) ->
            let ws = List.ofSeq ws
            if ws.Length = 1 then ws else ws |> List.mapi (fun i w -> { w with Name = $"{w.Name}#{i + 1}" }))
        |> Seq.sortBy _.Head |> List.ofSeq
    let markers = [ for i in 0 .. raw.Length - 1 do if (markerRe.Match raw[i]).Success then yield i + 1 ]
    named, markers

/// The src/ files the census reads, repo-relative, in a stable order.
let private sourceFiles (root: string) : string list =
    Directory.GetFiles(Path.Combine(root, "src"), "*.fs", SearchOption.AllDirectories)
    |> Array.map (fun p -> Path.GetRelativePath(root, p).Replace('\\', '/'))
    |> Array.sortWith (fun a b -> String.CompareOrdinal(a, b))
    |> List.ofArray

/// The census of the tree at `root`: every walker, and every marker line.
let census (root: string) : Walker list * (string * int) list =
    let results = sourceFiles root |> List.map (fun rel -> rel, scanFile rel (File.ReadAllLines(Path.Combine(root, rel))))
    (results |> List.collect (fun (_, (ws, _)) -> ws)),
    (results |> List.collect (fun (rel, (_, ms)) -> ms |> List.map (fun l -> rel, l)))

// ---------------------------------------------------------------------------
// The judgment
// ---------------------------------------------------------------------------

let private findingOf (w: Walker) =
    allKnownFindings |> List.tryFind (fun (f, n, _) -> f = w.File && n = w.Name) |> Option.map (fun (_, _, id) -> id)

/// Why a walker fails the census, or None.
let private problemOf (w: Walker) : string option =
    match w.State, findingOf w with
    | (Exhaustive | Generic), Some id -> Some $"{w.File}:{w.Head} {w.Name} is listed as finding {id} but is in state 2: remove it from knownFindings"
    | (Exhaustive | Generic), None -> None
    | Marked _, Some id -> Some $"{w.File}:{w.Head} {w.Name} is listed as finding {id} and carries a marker: a fail-open default is never markable"
    | Marked _, None when (match w.Structural with Open _ -> false | _ -> true) ->
        Some $"{w.File}:{w.MarkerLine.Value} the marker of {w.Name} is stale: the walker is already in state 2 (its code is exhaustive or descends generically) -- remove the marker"
    | Marked (cat, reason), None ->
        if not (List.contains cat categories) then
            Some $"{w.File}:{w.MarkerLine.Value} the marker of {w.Name} is not `// WALKER: <{categoryList}> -- <reason>`"
        elif (reason.Split([| ' ' |], StringSplitOptions.RemoveEmptyEntries)).Length < 4 then
            Some $"{w.File}:{w.MarkerLine.Value} the marker of {w.Name} has no reason (what the default answers and why that is safe)"
        else None
    | Open _, Some _ -> None
    | Open line, None ->
        Some $"{w.File}:{w.Head} {w.Name}: a hand-written IR walker whose default (line {line}) stops the descent -- hand the default to the generic descent (`| _ -> childrenOf e |> ...` / rebuildWith), list every case, or, when the default is the SAFE answer for an unknown node, say so in a `// WALKER: <category> -- <reason>` comment above it (tests/IRWalkerCensus.fs)"

/// A marker on a state-2 walker or on no walker at all.
let private staleMarkers (walkers: Walker list) (markers: (string * int) list) : string list =
    let attached =
        walkers |> List.choose (fun w -> w.MarkerLine |> Option.map (fun l -> (w.File, l), w)) |> Map.ofList
    [ for (rel, line) in markers do
        match Map.tryFind (rel, line) attached with
        | None -> yield $"{rel}:{line}: a `// WALKER:` marker on no hand-written IR walker (converted? remove it)"
        | Some _ -> () ]

let private staleFindings (walkers: Walker list) : string list =
    [ for (f, n, id) in allKnownFindings do
        if not (walkers |> List.exists (fun w -> w.File = f && w.Name = n)) then
            yield $"knownFindings {id} names {f} {n}, which is no hand-written IR walker any more: remove it" ]

// ---------------------------------------------------------------------------
// The page
// ---------------------------------------------------------------------------

let private beginMark = "<!-- BEGIN GENERATED: blade test ir-traversal --write -->"
let private endMark = "<!-- END GENERATED -->"

let private stateText (w: Walker) : string * string =
    match w.State, findingOf w with
    | Exhaustive, _ -> "2", "exhaustive (no default arm)"
    | Generic, _ -> "2", "generic descent"
    | Marked (cat, reason), _ -> "3", $"{cat} -- {reason}"
    | Open _, Some id -> "finding", id
    | Open line, None -> "open", $"default at line {line}"

let private cell (s: string) = s.Replace("|", "\\|")

/// The generated part of docs/reference/ir-walkers.md.
let renderTable (walkers: Walker list) : string =
    let count st = walkers |> List.filter (fun w -> fst (stateText w) = st) |> List.length
    let n2, n3, nf, no = count "2", count "3", count "finding", count "open"
    let lines =
        [ yield beginMark
          yield ""
          yield $"{walkers.Length} hand-written IR walkers in src/: {n2} in state 2, {n3} in state 3, {nf} open findings, {no} unclassified."
          yield ""
          yield "| file | function | lines | state | how it treats an unlisted case |"
          yield "|---|---|---|---|---|"
          for w in walkers do
              let st, note = stateText w
              yield $"| {w.File} | `{cell w.Name}` | {w.Lines} | {st} | {cell note} |"
          yield ""
          yield endMark ]
    String.concat "\n" lines + "\n"

let private pagePath (root: string) = Path.Combine(root, "docs", "reference", "ir-walkers.md")

/// The page with its generated part replaced (the hand-written text around it kept).
let private renderPage (existing: string) (walkers: Walker list) : string =
    let table = renderTable walkers
    let text = existing.Replace("\r\n", "\n")
    let b = text.IndexOf beginMark
    let e = text.IndexOf endMark
    if b >= 0 && e > b then text.Substring(0, b) + table + text.Substring(e + endMark.Length).TrimStart('\n').Insert(0, "\n")
    else text + (if text.EndsWith "\n" || text = "" then "" else "\n") + "\n" + table

let private generatedPart (page: string) : string =
    let text = page.Replace("\r\n", "\n")
    let b = text.IndexOf beginMark
    let e = text.IndexOf endMark
    if b >= 0 && e > b then text.Substring(b, e - b + endMark.Length) + "\n" else ""

// ---------------------------------------------------------------------------
// The scanner's own fixtures
// ---------------------------------------------------------------------------

/// F1's old shape (IR.betaReduceFunctorWrapper's subst before K10): a default
/// that returns the node UNCHANGED stops the descent -- open, never state 2.
let private fixtureF1 =
    [| "let betaReduce (paramId: int) (body: IRExpr) (start: IRExpr) ="
       "    let rec subst (expr: IRExpr) ="
       "        match expr with"
       "        | IRVar (id, _) when id = paramId -> body"
       "        | IRBinOp (m, op, l, r, loc) -> IRBinOp (m, op, subst l, subst r, loc)"
       "        | IRLet (id, v, b) -> IRLet (id, subst v, subst b)"
       "        | _ -> expr  // For complex nodes, leave as-is"
       "    subst start" |]

let private fixtures : (string * string[] * (WalkerState -> bool)) list =
    [ "F1's old shape (`| _ -> expr`) is open", fixtureF1, (function Open _ -> true | _ -> false)
      "the same walker with `| ExprShape` descent is state 2",
      Array.append fixtureF1[0 .. 5] [| "        | ExprShape (cs, rebuild) -> rebuild (List.map subst cs)"; "    subst start" |],
      (function Generic -> true | _ -> false)
      "the same walker with no default arm is state 2",
      Array.append fixtureF1[0 .. 5] [| "    subst start" |],
      (function Exhaustive -> true | _ -> false)
      "the same walker with a marker is state 3",
      Array.concat [ fixtureF1[0 .. 0]; [| "    // WALKER: spine -- default expr = the node itself, safe because the caller only reads the result's head" |]; fixtureF1[1 ..] ],
      (function Marked ("spine", _) -> true | _ -> false)
      "a default that hands a CHILD to the walker is state 2",
      Array.append fixtureF1[0 .. 5] [| "        | e -> e |> childrenOf |> List.iter (subst >> ignore); e"; "    subst start" |],
      (function Generic -> true | _ -> false) ]

// ---------------------------------------------------------------------------
// The block
// ---------------------------------------------------------------------------

/// `standalone`: also the page check (and `write`: regenerate the page first).
let private runBlock (standalone: bool) (write: bool) : BlockResult =
    let blockName = "IR Walker Census"
    printHeader "IR walker census: every hand-written IR walker is exhaustive, generic, or declares its default (K10)"
    let mutable passed = 0
    let mutable failed = 0
    let mutable names = []
    let record (ok: bool) (name: string) (detail: string) =
        if ok then passed <- passed + 1; resultLine Pass name detail
        else failed <- failed + 1; names <- names @ [ name ]; resultLine Fail name detail
    // 1. the scanner on its fixtures
    let fixtureFailures =
        [ for (label, src, expected) in fixtures do
            match fst (scanFile "fixture.fs" src) with
            | [ w ] when expected w.State -> ()
            | [ w ] -> yield $"{label}: got {w.State}"
            | ws -> yield $"{label}: {ws.Length} walkers recognized, expected 1" ]
    record fixtureFailures.IsEmpty "the scanner on its fixtures"
        (if fixtureFailures.IsEmpty then $"{fixtures.Length} shapes" else String.concat "; " fixtureFailures)
    match DocTests.tryDocRoot () with
    | None ->
        resultLine Skip "the census of src/" "no repository root (docs/formalism.md + CLAUDE.md) above the working directory or the binary"
    | Some root ->
        let walkers, markers = census root
        // 2. every walker in a state
        let problems = walkers |> List.choose problemOf
        let st x = walkers |> List.filter (fun w -> fst (stateText w) = x) |> List.length
        let n2, n3, nf = st "2", st "3", st "finding"
        record problems.IsEmpty "every hand-written IR walker is in state 2, declares its default, or is a known finding"
            (if problems.IsEmpty then $"{walkers.Length} walkers: {n2} state 2, {n3} state 3, {nf} findings"
             else String.concat "; " (List.truncate 8 problems) + (if problems.Length > 8 then $"; ... {problems.Length} in all" else ""))
        // 3. nothing stale
        let stale = staleMarkers walkers markers @ staleFindings walkers
        record stale.IsEmpty "no stale `// WALKER:` marker or known finding" (String.concat "; " (List.truncate 8 stale))
        // 4. the page (standalone only: other lanes' edits must not fail the default suite)
        if standalone then
            let path = pagePath root
            let existing = if File.Exists path then File.ReadAllText path else ""
            if write then
                File.WriteAllText(path, renderPage existing walkers, Text.UTF8Encoding(false))
                printfn "  wrote %s" path
            let onDisk = if File.Exists path then generatedPart (File.ReadAllText path) else ""
            let ok = onDisk = renderTable walkers
            record ok "docs/reference/ir-walkers.md is the census's rendering"
                (if ok then "" else "the page is stale or missing: run `blade test ir-traversal --write` and commit docs/reference/ir-walkers.md")
    printFooter blockName [ $"{passed} passed"; $"{failed} failed" ]
    { Block = blockName; Passed = passed; Failed = failed; Skipped = 0; FailedNames = names }

/// The default suite's part: fixtures, states, stale markers.
let runIrWalkerCensusFastTests () : BlockResult = runBlock false false

/// `blade test ir-traversal`: also the page.
let runIrWalkerCensusTests () : BlockResult = runBlock true false

/// `blade test ir-traversal --write`: regenerate the page, then check.
let runIrWalkerCensusWrite () : BlockResult = runBlock true true
