/// SMALL STORAGE, the C++ lane's half (BLADE_STACK_CELLS, plan rule `stack-cells v2`,
/// card RV8, gaps G685, G686, G1314; decision G685 design). A small array of fixed
/// shape that dies with its block needs no heap: its cells and its row tables are
/// automatic storage of the block that declares it. A call whose result dies in the
/// caller's block writes it into cells of the CALLER, through a second body
/// `__into_<f>` that takes the destination; `<f>` itself stays as it is. A tuple or a
/// struct of small arrays goes the same way, each member into cells of the caller.
///
/// WHO DECIDES. Which arrays may live in the frame is decided on the IR
/// (OptimizeSmallStorage), for each let and for what a statement makes on the way.
/// Who frees an array is decided by the emitter (allocation frames, owned moves,
/// scratch reuse, early releases), and where it frees one plainly, at the end of the
/// array's own block, it marks that free (CodeGenState.plainFreeMark). This file joins
/// the two when the module's text is assembled: every declaration of the array must
/// have its marked free, and the IR must allow it. Then the declaration gets its cells
/// and the frees go. An array taken over by an emitter this file has not heard of has
/// no marked free, and stays on the heap. `strayUse` looks at what else the text does
/// with the array and keeps it on the heap when that is more than reading, writing or
/// lending its cells.
///
/// WHAT IS DECLINED BESIDES: more than `maxCells` cells, a shape only the run knows,
/// cells that are not plain numbers, a body whose cells would pass
/// `maxBodyBytes`, and every function a recursion reaches (its frames would
/// grow, and the depth a program can recurse to would shrink).
module Blade.CodeGenSmallStorage

open System.Collections.Generic
open System.Text.RegularExpressions
open Blade.OptimizeSmallStorage

/// The shadow-frame markers around an emitted function body: `<begin> <C++
/// name> <flag> BLADE_FRAME("<source name>", ..);` and the end marker
/// (CodeGen.resolveShadowFrames settles them, after this pass).
let frameMarkBegin = "//__BLADE_FRAME__"
let frameMarkEnd = "//__BLADE_FRAME_END__"

/// The first words of the note a `where repro` closure of main carries.
let reproClosureNote = "// [repro] main-local emission"

/// Visit every identifier an emitted C++ text SPELLS -- outside comments and
/// string and character literals -- in order: its start and its text. What the
/// C++ compiler can bind to a definition is exactly this set, so a reader of it
/// sees every way the emitters name a callable (a call, a value, a capture
/// argument, a wrapper, an extent, a print statement) without a list of them.
let internal visitCppIdentifiers (text: string) (visit: int -> string -> unit) : unit =
    let n = text.Length
    let isPart (c: char) = System.Char.IsLetterOrDigit c || c = '_'
    // past the literal the quote `q` opened: its closing quote, or the line's
    // end (an `#error` line may hold a lone apostrophe)
    let rec literalEnd (q: char) (i: int) : int =
        if i >= n then n
        elif text[i] = '\n' then i
        elif text[i] = '\\' then literalEnd q (i + 2)
        elif text[i] = q then i + 1
        else literalEnd q (i + 1)
    let mutable i = 0
    while i < n do
        let c = text[i]
        if System.Char.IsDigit c then
            // a number with its suffix or exponent
            while i < n && (isPart (text[i]) || text[i] = '.') do i <- i + 1
        elif isPart c then
            let start = i
            while i < n && isPart (text[i]) do i <- i + 1
            visit start (text.Substring(start, i - start))
        elif c = '"' || c = '\'' then i <- literalEnd c (i + 1)
        elif c = '/' && i + 1 < n && text[i + 1] = '/' then
            while i < n && text[i] <> '\n' do i <- i + 1
        elif c = '/' && i + 1 < n && text[i + 1] = '*' then
            let close = text.IndexOf("*/", i + 2, System.StringComparison.Ordinal)
            i <- (if close < 0 then n else close + 2)
        else i <- i + 1

/// `text` with every comment and the inside of every string and character
/// literal turned to spaces, position for position (line ends stay): what is
/// left is the code, lexed as visitCppIdentifiers lexes it.
let internal blankCppLiterals (text: string) : string =
    let n = text.Length
    let out = System.Text.StringBuilder(text)
    let isPart (c: char) = System.Char.IsLetterOrDigit c || c = '_'
    let blank (a: int) (b: int) =
        for k in a .. (min b n) - 1 do
            if out[k] <> '\n' && out[k] <> '\r' then out[k] <- ' '
    let rec literalEnd (q: char) (i: int) : int =
        if i >= n then n
        elif text[i] = '\n' then i
        elif text[i] = '\\' then literalEnd q (i + 2)
        elif text[i] = q then i + 1
        else literalEnd q (i + 1)
    let mutable i = 0
    while i < n do
        let c = text[i]
        if System.Char.IsDigit c then
            while i < n && (isPart (text[i]) || text[i] = '.') do i <- i + 1
        elif isPart c then
            while i < n && isPart (text[i]) do i <- i + 1
        elif c = '"' || c = '\'' then
            let stop = literalEnd c (i + 1)
            // the quotes stay: the literal is still one token of the code
            blank (i + 1) (if stop <= n && stop > i + 1 && text[stop - 1] = c then stop - 1 else stop)
            i <- stop
        elif c = '/' && i + 1 < n && text[i + 1] = '/' then
            let start = i
            while i < n && text[i] <> '\n' do i <- i + 1
            blank start i
        elif c = '/' && i + 1 < n && text[i + 1] = '*' then
            let close = text.IndexOf("*/", i + 2, System.StringComparison.Ordinal)
            let stop = if close < 0 then n else close + 2
            blank i stop
            i <- stop
        else i <- i + 1
    out.ToString()

/// The top-level pieces of an argument or parameter list, `at` just past its
/// opening parenthesis: each piece's start and trimmed text. None when the list
/// does not close. A `<` that touches a name opens a template's list (the
/// emitters write a comparison with spaces).
let internal listPieces (text: string) (at: int) : (int * string) list option =
    let pieces = ResizeArray<int * string>()
    let opens = Stack<char>()
    let isPart (c: char) = System.Char.IsLetterOrDigit c || c = '_'
    let add (start: int) (stop: int) =
        let raw = text.Substring(start, stop - start)
        pieces.Add (start + raw.Length - raw.TrimStart().Length, raw.Trim())
    let rec literalEnd (q: char) (i: int) : int =
        if i >= text.Length then i
        elif text[i] = '\\' then literalEnd q (i + 2)
        elif text[i] = q then i + 1
        else literalEnd q (i + 1)
    let mutable start = at
    let mutable i = at
    let mutable closed = false
    while not closed && i < text.Length do
        let c = text[i]
        if c = '"' || (c = '\'' && not (isPart (text[i - 1]))) then i <- literalEnd c (i + 1)
        elif c = '/' && i + 1 < text.Length && text[i + 1] = '*' then
            let close = text.IndexOf("*/", i + 2, System.StringComparison.Ordinal)
            i <- (if close < 0 then text.Length else close + 2)
        elif c = '/' && i + 1 < text.Length && text[i + 1] = '/' then
            let close = text.IndexOf('\n', i)
            i <- (if close < 0 then text.Length else close)
        else
            (match c with
             | '(' | '[' | '{' -> opens.Push c
             | '<' when isPart (text[i - 1]) && i + 1 < text.Length && (isPart (text[i + 1]) || text[i + 1] = '>') -> opens.Push c
             | '>' when opens.Count > 0 && opens.Peek() = '<' && text[i - 1] <> '-' -> opens.Pop() |> ignore
             | ')' when opens.Count = 0 ->
                (if pieces.Count > 0 || text.Substring(start, i - start).Trim() <> "" then add start i)
                closed <- true
             | ')' | ']' | '}' -> if opens.Count > 0 then opens.Pop() |> ignore
             | ',' when opens.Count = 0 ->
                add start i
                start <- i + 1
             | _ -> ())
            i <- i + 1
    if closed then Some (List.ofSeq pieces) else None

let private spelledIn (text: string) : HashSet<string> =
    let names = HashSet<string>(System.StringComparer.Ordinal)
    visitCppIdentifiers text (fun _ name -> names.Add name |> ignore)
    names

// ---------------------------------------------------------------------------
// Shapes, and what they cost
// ---------------------------------------------------------------------------

type private Shape = { Elem: string; Cells: int64 list }

let private rankOf (s: Shape) = s.Cells.Length
let private shapeText (s: Shape) = s.Cells |> List.map string |> String.concat " x "

/// The cell types kept: numbers, with their size.
let private cellBytes (elem: string) : int64 option =
    match elem with
    | "double" | "int64_t" | "uint64_t" | "std::complex<float>" -> Some 8L
    | "float" | "int32_t" | "uint32_t" -> Some 4L
    | "bool" -> Some 1L
    | "std::complex<double>" -> Some 16L
    | _ -> None

/// The entries of the row tables, and the heap blocks an array of this shape is
/// made of (its cells, and one table for each interior row).
let private tablesOf (cells: int64 list) : int64 * int64 =
    match cells with
    | [] | [ _ ] -> (0L, 1L)
    | _ ->
        cells |> List.take (cells.Length - 1)
        |> List.fold (fun (entries, blocks, rows) n -> (entries + rows * n, blocks + rows, rows * n)) (0L, 1L, 1L)
        |> fun (entries, blocks, _) -> (entries, blocks)

/// Bytes of the frame this shape takes, or why it stays on the heap.
let private smallShape (s: Shape) : Result<int64, string> =
    let total = s.Cells |> List.fold (fun acc n -> if acc > maxCells then acc else acc * n) 1L
    match cellBytes s.Elem with
    | None -> Error $"cells of type `{s.Elem}` are not plain numbers"
    | Some _ when s.Cells |> List.exists (fun n -> n < 1L) -> Error "an axis without a cell"
    | Some _ when total > maxCells -> Error $"{shapeText s} cells are more than the {maxCells} a frame keeps"
    | Some bytes -> Ok (total * bytes + 8L * fst (tablesOf s.Cells))

let private isSmall (s: Shape) = match smallShape s with Ok _ -> true | Error _ -> false

// ---------------------------------------------------------------------------
// The C++ lane
// ---------------------------------------------------------------------------

/// One item of a module's C++: a callable's definition (a file-scope function or
/// a closure of main) or a top-level binding's statements.
type CppItem =
    { /// The C++ name of the callable the item defines.
      Name: string option
      /// A file-scope function's forward declaration; "" for any other item.
      Forward: string
      Lines: string list }

/// The second body of `f`, and the cells a caller declares for its result.
let private intoName (name: string) = $"__into_{name}"
let private cellsName (name: string) = $"__cells_{name}"
let private intoPrefix = intoName ""
/// A member of a returned tuple or struct, as C++ selects it.
type private Member =
    | TupleMember of int
    | StructMember of string
let private memberOf (m: Member) (carrier: string) : string =
    match m with
    | TupleMember k -> $"std::get<{k}>({carrier})"
    | StructMember f -> $"{carrier}.{f}"
/// The destination parameter of a second body: the row table, or the cells of a
/// rank-1 result.
let private intoParam = "__into"
/// The call of `f`'s second body, writing into `rows`.
let private intoCall (f: string) (args: string) (rows: string) =
    let args = if args.Trim() = "" then "" else args + ", "
    $"{intoName f}({args}{rows})"

let private arrayOf (s: Shape) = Blade.CodeGenState.denseType s.Elem (rankOf s)
let private promoted (s: Shape) = Blade.CodeGenState.denseRowsType s.Elem (rankOf s)
let private freeText (s: Shape) (n: string) = Blade.CodeGenState.denseFree s.Elem (rankOf s) n + ";"

/// A line with its dense arrays spelled as arrays with a table (EmitCpp.denseTypeAs), for the patterns below.
let private withTables (line: string) : string =
    if not (Blade.CodeGenState.flatRows ()) then line
    else Regex.Replace(line.Replace("DenseArray<", "Array<"), @"\ballocate_flat<([^;(){}]*), (\d+)>\(", "allocate<typename promote<$1, $2>::type, nullptr>(")

let private allocRe =
    Regex(@"^(\s*)Array<(.+), (\d+)> (\w+) = \{ allocate<typename promote<(.+), (\d+)>::type, nullptr>\((\w+)\), (\w+) \};\s*(?://.*)?$", RegexOptions.Compiled)
/// A returned array that takes a dead local's pool (scratch reuse, rewritePoolAlias).
let private aliasRe =
    Regex(@"^(\s*)Array<(.+), (\d+)> (\w+) = \{ (\w+)\.data, (\w+) \}; /\* pool reuse: .*\*/\s*$", RegexOptions.Compiled)
let private callRe =
    Regex(@"^(\s*)(?:auto|(?:Dense)?Array<.+, \d+>) (\w+) = (\w+)\((.*)\);\s*$", RegexOptions.Compiled)
let private returnTupleRe = Regex(@"^\s*return std::make_tuple\((.*)\);\s*$", RegexOptions.Compiled)
let private returnStructRe = Regex(@"^\s*return (\w+) \{ (.*) \};\s*$", RegexOptions.Compiled)
let private returnNameRe = Regex(@"^\s*return (\w+);\s*$", RegexOptions.Compiled)
/// A table of fixed lengths: `{ 3, 3 }`, or `{3, 3}` as an array literal's is written.
let private tableRe =
    Regex(@"\bstatic constexpr const size_t (\w+)\[\d+\] = \{ ?(\d+(?:, \d+)*) ?\};", RegexOptions.Compiled)
let private headerRe = Regex(@"^(\s*)((?:BLADE_REPRO_FN )?)(\S.*?) (\w+)\((.*)\) \{$", RegexOptions.Compiled)
let private closureRe = Regex(@"^(\s*)std::function<.*> (\w+) = \[&\]\((.*)\) -> (.+?) \{$", RegexOptions.Compiled)
let private bindsNewNameRe = Regex(@"(?:^|[;{(]\s*|\s)(?:auto|auto&&|auto&|const auto|const auto&|(?:Dense)?Array<[^;={}]*>)\s+\w+\s*=$", RegexOptions.Compiled)

/// Do the parentheses of `args`, the text between a call's own pair, close in it?
let private closesItself (args: string) : bool =
    let mutable depth = 0
    let mutable ok = true
    let mutable quoted = false
    for i in 0 .. args.Length - 1 do
        match args[i] with
        | '"' when i = 0 || args[i - 1] <> '\\' -> quoted <- not quoted
        | '(' when not quoted -> depth <- depth + 1
        | ')' when not quoted ->
            depth <- depth - 1
            if depth < 0 then ok <- false
        | _ -> ()
    ok && depth = 0 && not quoted

/// Where a line stands: the open braces ahead of it, the fewest while it is
/// read, and how many of the open ones are a lambda's.
[<Struct>]
type private Place = { Depth: int; Fewest: int; Lambdas: int }

/// Does the brace at `at` open a lambda's body?
let private opensLambda (line: string) (at: int) : bool =
    let start = max (line.LastIndexOf("[&", at)) (max (line.LastIndexOf("[=", at)) (line.LastIndexOf("[]", at)))
    start >= 0
    && (let head = line.Substring(start, at - start)
        let close = head.IndexOf ']'
        close > 0 && head.Substring(close + 1).TrimStart().StartsWith '('
        && not (head.Contains ';') && not (head.Contains '{')
        && (head |> Seq.filter (fun c -> c = '(') |> Seq.length) = (head |> Seq.filter (fun c -> c = ')') |> Seq.length))

/// The places of a text's lines; None when its braces do not balance or it holds
/// what this scanner does not read (conditional compilation, raw strings).
let private placesOf (lines: string[]) : Place[] option =
    let opens = Stack<bool>()
    let mutable lambdas = 0
    let mutable comment = false
    let mutable readable = true
    let places =
        lines |> Array.map (fun line ->
            let depth = opens.Count
            let lams = lambdas
            let mutable fewest = depth
            let t = line.TrimStart()
            if t.StartsWith "#if" || t.StartsWith "#el" || t.StartsWith "#endif" || line.Contains "R\"" then readable <- false
            let mutable i = 0
            while i < line.Length do
                let c = line[i]
                if comment then
                    let close = line.IndexOf("*/", i, System.StringComparison.Ordinal)
                    if close < 0 then i <- line.Length
                    else
                        comment <- false
                        i <- close + 2
                elif c = '/' && i + 1 < line.Length && line[i + 1] = '/' then i <- line.Length
                elif c = '/' && i + 1 < line.Length && line[i + 1] = '*' then
                    comment <- true
                    i <- i + 2
                elif c = '"' || (c = '\'' && not (i > 0 && System.Char.IsLetterOrDigit (line[i - 1]))) then
                    i <- i + 1
                    while i < line.Length && line[i] <> c do i <- (if line[i] = '\\' then i + 2 else i + 1)
                    i <- i + 1
                else
                    (if c = '{' then
                        let lam = opensLambda line i
                        if lam then lambdas <- lambdas + 1
                        opens.Push lam
                     elif c = '}' then
                        if opens.Count = 0 then readable <- false
                        else
                            if opens.Pop() then lambdas <- lambdas - 1
                            fewest <- min fewest opens.Count)
                    i <- i + 1
            { Depth = depth; Fewest = fewest; Lambdas = lams })
    if readable && not comment && opens.Count = 0 then Some places else None

/// What a line does with the array `n`, when that is more than reading or writing its
/// cells or lending it to a call. A use this lane's emitters may yet come to write
/// counts as one of those only if it is spelled like one.
let private strayUse (n: string) (line: string) : string option =
    if not (line.Contains(n, System.StringComparison.Ordinal)) then None else
    let mutable why : string option = None
    let bad (reason: string) = if why.IsNone then why <- Some reason
    let mutable spelled = false
    visitCppIdentifiers line (fun start name ->
        if name = n then
            spelled <- true
            let before = line.Substring(0, start).TrimEnd()
            let after = line.Substring(start + n.Length)
            let assigned (rest: string) =
                let r = rest.TrimStart()
                r.StartsWith '=' && not (r.StartsWith "==")
            if after.StartsWith '[' then ()
            elif after.StartsWith '.' then
                let field = after.Substring 1
                let word = Regex.Match(field, @"^\w+").Value
                if word <> "data" && word <> "extents" then bad "a member of the array beside its cells and lengths is used"
                elif assigned (field.Substring word.Length) then bad "the name is given other storage"
            elif assigned after then bad "the name is given other storage"
            elif before.EndsWith '&' && not (before.EndsWith "&&") then bad "its address is taken"
            elif before.EndsWith "return" then bad "it is returned"
            elif before.EndsWith '=' && not (bindsNewNameRe.IsMatch before) then bad "another name takes its storage")
    if spelled && why.IsNone && (line.Contains "deallocate" || line.Contains "delete" || line.Contains "swap(" || line.Contains "std::move(") then
        bad "it is freed or handed on inside an expression"
    why

/// `strayUse` for a tuple or a struct that holds arrays. Its members are read, or
/// given names of their own (`auto a = t.p;`), and the whole may be lent to a call.
let private strayCarrierUse (t: string) (line: string) : string option =
    if not (line.Contains(t, System.StringComparison.Ordinal)) then None else
    let mutable why : string option = None
    let bad (reason: string) = if why.IsNone then why <- Some reason
    let assigned (rest: string) =
        let r = rest.TrimStart()
        r.StartsWith '=' && not (r.StartsWith "==")
    let memberUse (before: string) (after: string) =
        if assigned after || Regex.IsMatch(after, @"^\.(data|extents)\s*=[^=]") then bad "a member is given other storage"
        elif before.EndsWith '&' && not (before.EndsWith "&&") then bad "the address of a member is taken"
        elif after.StartsWith '[' || after.StartsWith '.' then ()
        elif before.EndsWith '=' then
            if not (Regex.IsMatch(line, @"^\s*[\w:<>, ]+[ >](\w+) = [^=;]*;\s*$")) then bad "a member is named inside an expression"
        elif before.EndsWith "return" then bad "a member is returned"
    let mutable spelled = false
    visitCppIdentifiers line (fun start name ->
        if name = t then
            spelled <- true
            let before = line.Substring(0, start)
            let after = line.Substring(start + t.Length)
            let get = Regex.Match(before, @"std::get<\d+>\($")
            let field = Regex.Match(after, @"^\.\w+")
            if get.Success && after.StartsWith ')' then memberUse (before.Substring(0, get.Index).TrimEnd()) (after.Substring 1)
            elif field.Success then memberUse (before.TrimEnd()) (after.Substring field.Length)
            else
                let b = before.TrimEnd()
                if not ((b.EndsWith '(' || b.EndsWith ',') && (after.StartsWith ')' || after.StartsWith ',')) || b.Contains "make_tuple(" || b.Contains '{' then
                    bad "the whole is handed on")
    if spelled && why.IsNone && (line.Contains "deallocate" || line.Contains "delete" || line.Contains "swap(" || line.Contains "std::move(") then
        bad "it is freed or handed on inside an expression"
    why

/// ROW DESTINATION (Blade.OptimizeRowDest) of a step function named elsewhere too:
/// the statement `name = f(args)` becomes the call of `f`'s second body, writing
/// into `rows`. The flag says whether the statement was found.
let callInto (name: string) (elem: string) (cells: int64 list) (rows: string) (lines: string list) : string list * bool =
    let shape = { Elem = elem; Cells = cells }
    let calls (l: string) =
        let m = callRe.Match l
        m.Success && m.Groups[2].Value = name && closesItself (m.Groups[4].Value)
    match lines |> List.filter calls with
    | [ _ ] ->
        (lines |> List.map (fun l ->
            if not (calls l) then l
            else
                let m = callRe.Match l
                $"{m.Groups[1].Value}{arrayOf shape} {name} = {intoCall (m.Groups[3].Value) (m.Groups[4].Value) rows}; /* row-dest: the caller's row */"),
         true)
    | _ -> (lines, false)

/// A second body, once made: its text, the shape of the result, and the function
/// it belongs to.
type private Into = { Item: CppItem; Result: Shape }

/// The second body of a function that returns a tuple or a struct (gap G1314):
/// the members it writes into storage of the caller, in the order of its
/// destination parameters, each by the way a reader of the result spells it
/// (`std::get<0>(t)`, `t.p`). A member not listed is as it was: the callee's
/// pool, which the caller frees.
type private IntoMembers = { Body: CppItem; Members: (Member * Shape) list }

/// What the pass did to one body.
type private Settled =
    { Lines: string list
      /// The arrays kept in the frame, and those of them a call writes (by callee).
      Kept: Shape list
      Written: string list
      /// The small-storage candidates left on the heap, each with its reason.
      Left: (Shape * string) list
      /// The callees that write a row of a map's output in place.
      Rows: string list }

/// Fixed row lengths declared in a text, by the table's name; a name declared
/// with two contents is dropped.
let private fixedTables (lines: string[]) : Dictionary<string, int64 list> =
    let tables = Dictionary<string, int64 list>()
    let twice = HashSet<string>()
    for l in lines do
        for m in tableRe.Matches l do
            let name = m.Groups[1].Value
            let cells = m.Groups[2].Value.Split ", " |> Array.map int64 |> List.ofArray
            match tables.TryGetValue name with
            | true, c when c <> cells -> twice.Add name |> ignore
            | _ -> tables[name] <- cells
    for t in twice do tables.Remove t |> ignore
    tables

/// The shape of a dense allocation's declaration, with its name and its table.
let private allocatedShape (tables: Dictionary<string, int64 list>) (line: string) : (string * string * Shape) option =
    let m = allocRe.Match (withTables line)
    if not m.Success || m.Groups[2].Value <> m.Groups[5].Value || m.Groups[3].Value <> m.Groups[6].Value || m.Groups[7].Value <> m.Groups[8].Value then None
    else
        match tables.TryGetValue (m.Groups[7].Value) with
        | true, cells when string cells.Length = m.Groups[3].Value -> Some (m.Groups[4].Value, m.Groups[7].Value, { Elem = m.Groups[2].Value; Cells = cells })
        | _ -> None

let private rowCountRe = Regex(@"^\s*const size_t __rowc = \(size_t\)\((\w+)\[(\d+)\]\);$", RegexOptions.Compiled)
let private rowBaseRe = Regex(@"^\s*(.+)\* __rowd = nested_array_utilities::pool_base\((\w+)\.data\) \+ \(.*\);$", RegexOptions.Compiled)

/// THE ROW OF A MAP, WRITTEN IN PLACE (BLADE_ROW_DEST, the census of maps, G1242). A map whose
/// kernel returns a computed row calls it, copies the row into the output pool and frees it
/// (CodeGenLoopNest.nestRowWriteLines). When the kernel has a second body, that body writes the
/// output's row: no array, no copy. Taken for a row of fixed length into a pool this body made with
/// `allocate` and has handed to nobody, which the call's arguments do not name: so the kernel can
/// read no cell of the row it writes. Any length: nothing is kept in the frame.
/// Answers the text and the callees written through.
let private rowsInPlace (intoOf: string -> Into option) (text: string[]) : string[] * string list =
    let holds (i: int) = i + 5 < text.Length && text[i + 4].Contains "__rowd[__rk] = __rows[__rk];"
    if not (Blade.OptimizeGates.gateOn Blade.Knobs.rowDest) || not (seq { 0 .. text.Length - 1 } |> Seq.exists holds) then (text, []) else
    let tables = fixedTables text
    let out = ResizeArray<string>()
    let written = ResizeArray<string>()
    let mutable i = 0
    while i < text.Length do
        let call = if holds i then callRe.Match (text[i]) else Match.Empty
        let inPlace =
            if not call.Success || not (closesItself (call.Groups[4].Value)) then None else
            let row, f, args = call.Groups[2].Value, call.Groups[3].Value, call.Groups[4].Value
            let count, target = rowCountRe.Match (text[i + 2]), rowBaseRe.Match (text[i + 3])
            if not (count.Success && target.Success) then None else
            let elem, output = target.Groups[1].Value, target.Groups[2].Value
            let made = seq { i - 1 .. -1 .. 0 } |> Seq.tryFind (fun j -> (allocRe.Match (withTables text[j])).Groups[4].Value = output)
            match tables.TryGetValue (count.Groups[1].Value), made with
            | (true, dims), Some j when count.Groups[1].Value = (allocRe.Match (withTables text[j])).Groups[7].Value
                                        && int (count.Groups[2].Value) = dims.Length - 1
                                        && text[i + 1].Trim() = $"const {elem}* __rows = nested_array_utilities::pool_base({row}.data);"
                                        && text[i + 4].Trim() = "for (size_t __rk = 0; __rk < __rowc; __rk++) __rowd[__rk] = __rows[__rk];"
                                        && not ((spelledIn args).Contains output)
                                        && seq { j + 1 .. i - 1 } |> Seq.forall (fun k -> (strayUse output (text[k])).IsNone) ->
                let shape = { Elem = elem; Cells = [ List.last dims ] }
                if Blade.CodeGenState.withoutFreeMarks (text[i + 5].Trim()) <> freeText shape row then None else
                match intoOf f with
                | Some into when into.Result = shape -> Some (f, args)
                | _ -> None
            | _ -> None
        match inPlace with
        | Some (f, args) ->
            let ind = call.Groups[1].Value
            out.Add (text[i + 2])
            out.Add (text[i + 3])
            let write = intoCall f args "__rowd"
            out.Add $"{ind}{write}; /* row-dest: the output's row */"
            written.Add f
            i <- i + 6
        | None ->
            out.Add (text[i])
            i <- i + 1
    (out.ToArray (), List.ofSeq written)

/// The IR lets the array into the frame and the emitter does not say that it may go there. Such an array stays on the
/// heap, and the plan names it: `blade test small-storage` counts them over the corpus, so that a hole in the IR's
/// answer shows as a count that moved. (`irLetsIt` is what that test looks for.)
let internal irLetsIt = "the IR lets it into the frame"
let private otherHolderReason (name: string) = $"{irLetsIt}, but the holder that frees `{name}` may outlive the call"
let private notFreedReason (name: string) = $"{irLetsIt}, but the C++ emitter does not free `{name}` plainly at the end of its block"

/// What the module's IR and its emission say of the arrays of the text.
type Decisions =
    { /// May the array of this C++ name, in the body of this callable, live in the frame (or,
      /// for a name of a tuple or a struct, each array in it)?
      Array: string option -> string -> Verdict
      /// Is the array the function returns made by the call and nobody else's, and does the
      /// name in the text that holds it keep it to the end? (the function's name, the array's)
      Result: string -> string -> bool }

/// A marked free (CodeGenState.plainFreeMark): what kind, and whose.
let private markRe = Regex(@"/\*@(free|early|held|kept) ([^*]*)\*/", RegexOptions.Compiled)
/// ... with the statement that it marks.
let private markedFreeRe = Regex(@"(?:deallocate(?:_flat)?<[^;]*;|__fr_pools->hold\([^;]*;[^;]*\}\);)/\*@\w+ [^*]*\*/", RegexOptions.Compiled)
/// The variable a marked name is read off: `t` of `std::get<0>(t)` and of `t.p`.
let private rootOf (name: string) : string =
    let m = Regex.Match(name, @"^std::get<\d+>\((\w+)\)$")
    if m.Success then m.Groups[1].Value else (name.Split '.')[0]
let private declaredAsRe = Regex(@"(?:auto|(?:Dense)?Array<([^;={}()]*), (\d+)>) $", RegexOptions.Compiled)
let private allocHereRe =
    Regex(@"\G\{ (?:allocate<typename promote<(?<elem>[^;{}()]*), (?<rank>\d+)>::type, nullptr>|allocate_flat<(?<elem>[^;{}()]*), (?<rank>\d+)>)\((?<table>\w+)\), (?<lengths>\w+) \};", RegexOptions.Compiled)
let private callHereRe = Regex(@"\G(\w+)\(", RegexOptions.Compiled)

/// Where a declaration of an array stands in its line, and how the array comes.
type private Declared =
    { Line: int
      From: int
      Until: int
      How: Choice<string * Shape, string * string> option }   // (its table, its shape); (a callee, the arguments)

/// The declarations of `name` on line `j`, a plain `auto` or `Array<..>` one each.
let private declarationsOf (tables: Dictionary<string, int64 list>) (name: string) (j: int) (line: string) : Declared list =
    let found = ResizeArray<Declared>()
    visitCppIdentifiers line (fun start n ->
        let value = start + n.Length + 3
        if n = name && value < line.Length && line.Substring(start + n.Length, 3) = " = " then
            let d = declaredAsRe.Match (line.Substring(0, start))
            if d.Success then
                let how, until =
                    let a = allocHereRe.Match(line, value)
                    let c = callHereRe.Match(line, value)
                    if a.Success then
                        let table = a.Groups["table"].Value
                        match tables.TryGetValue table with
                        | true, cells when table = a.Groups["lengths"].Value && string cells.Length = a.Groups["rank"].Value ->
                            Some (Choice1Of2 (table, { Elem = a.Groups["elem"].Value; Cells = cells })), a.Index + a.Length
                        | _ -> None, value
                    elif c.Success then
                        let args = c.Index + c.Length
                        // the parenthesis that closes the call, and the statement's end behind it
                        let mutable depth = 1
                        let mutable quoted = false
                        let mutable i = args
                        while depth > 0 && i < line.Length do
                            (match line[i] with
                             | '"' when line[i - 1] <> '\\' -> quoted <- not quoted
                             | '(' when not quoted -> depth <- depth + 1
                             | ')' when not quoted -> depth <- depth - 1
                             | _ -> ())
                            i <- i + 1
                        if depth = 0 && i < line.Length && line[i] = ';' then
                            Some (Choice2Of2 (c.Groups[1].Value, line.Substring(args, i - 1 - args))), i + 1
                        else None, value
                    else None, value
                found.Add { Line = j; From = d.Index; Until = until; How = how })
    List.ofSeq found

/// Give the small arrays of one body their cells. `intoOf` and `membersOf` answer for a
/// callee whose result can be written into storage of the caller.
let private settleBody (decisions: Decisions) (intoOf: string -> Into option) (membersOf: string -> IntoMembers option) (refused: string option) (self: string option) (text: string[]) : Settled =
    let inFunction = self.IsSome
    let (lines, rows) = rowsInPlace intoOf text
    let marks = ResizeArray<struct (int * string * string)>()
    lines |> Array.iteri (fun j l -> if l.Contains "/*@" then for m in markRe.Matches l do marks.Add (struct (j, m.Groups[1].Value, m.Groups[2].Value)))
    // an array the IR lets into the frame and no emitter frees plainly: its owner is not known here
    let unfreed () =
        let tables = lazy (fixedTables lines)
        [ for j in 0 .. lines.Length - 1 do
            let made =
                if lines[j].Contains "= { allocate" then allocatedShape tables.Value lines[j] |> Option.map (fun (name, _, shape) -> (name, shape))
                else
                    // (a call that could write its result into the frame)
                    let m = callRe.Match lines[j]
                    if m.Success then intoOf m.Groups[3].Value |> Option.map (fun into -> (m.Groups[2].Value, into.Result)) else None
            match made with
            | Some (name, shape) when not (marks |> Seq.exists (fun (struct (_, _, n)) -> n = name))
                                      && isSmall shape && allows (decisions.Array self name) ->
                yield (shape, notFreedReason name)
            | _ -> () ]
    if marks.Count = 0 then { Lines = List.ofArray lines; Kept = []; Written = []; Left = (if refused.IsNone && inFunction then unfreed () else []); Rows = rows } else
    let tables = fixedTables lines
    let roots = HashSet<string>(marks |> Seq.map (fun (struct (_, _, name)) -> rootOf name))
    // the lines each of the marked arrays is named on
    let named = Dictionary<string, ResizeArray<int>>()
    lines |> Array.iteri (fun j l ->
        visitCppIdentifiers l (fun _ n ->
            if roots.Contains n then
                match named.TryGetValue n with
                | true, at -> if at[at.Count - 1] <> j then at.Add j
                | _ -> named[n] <- ResizeArray [ j ]))
    let edits = Dictionary<int, ResizeArray<struct (int * int * string)>>()
    let edit (j: int) (from: int) (until: int) (now: string) =
        match edits.TryGetValue j with
        | true, es -> es.Add (struct (from, until, now))
        | _ -> edits[j] <- ResizeArray [ struct (from, until, now) ]
    let kept = ResizeArray<Shape>()
    let written = ResizeArray<string>()
    let left = ResizeArray<Shape * string>()
    let mutable used = 0L
    let declare (name: string) (shape: Shape) =
        let dims = shape.Cells |> List.map string |> String.concat ", "
        (let cells = if Blade.CodeGenState.flatRows () then "blade_flat_cells" else "blade_fixed_cells" in $"nested_array_utilities::{cells}<{shape.Elem}, {dims}> {name};")
    // the frees of the array the text calls `name`: each one's place, None when a mark stands behind something else
    let freesOf (shape: Shape) (name: string) =
        let free = freeText shape name
        [ for (struct (j, kind, n)) in marks do
            if n = name then
                let l = lines[j]
                let mark = $"/*@{kind} {name}*/"
                let mutable at = l.IndexOf(mark, System.StringComparison.Ordinal)
                while at >= 0 do
                    let until = at + mark.Length
                    let from =
                        if kind = "held" then l.LastIndexOf($"__fr_pools->hold({name},", at, System.StringComparison.Ordinal)
                        elif at >= free.Length && System.String.CompareOrdinal(l, at - free.Length, free, 0, free.Length) = 0 then at - free.Length
                        else -1
                    yield (kind, j, from, until)
                    at <- l.IndexOf(mark, until, System.StringComparison.Ordinal) ]
        |> List.distinct
    // a name declared over the array itself (`let b = a` where a is not read again, whose copy the emitter leaves
    // out) stands for it: it must be allowed too
    let secondName (root: string) (line: string) =
        Regex.Matches(line, $@"(?:\bauto|>) (\w+) = {root}(?![\w.\[(])") |> Seq.tryPick (fun m ->
            match decisions.Array self m.Groups[1].Value with
            | Ok () -> None
            | Error why -> Some $"a second name stands for it: {why}")
    // what else the text does with it
    let stray (use': string -> string option) (root: string) (at: Declared list) =
        named[root] |> Seq.tryPick (fun j ->
            let l = lines[j]
            let without =
                at |> List.filter (fun d -> d.Line = j) |> List.sortByDescending _.From
                |> List.fold (fun (t: string) d -> t.Remove(d.From, d.Until - d.From)) l
            let rest = markedFreeRe.Replace (without, "")
            use' rest |> Option.orElse (secondName root rest))
    // a holder that is not the call's own keeps it (keptFreeMark)
    let keptElsewhere (name: string) = marks |> Seq.exists (fun (struct (_, kind, n)) -> kind = "kept" && n = name)
    // every declaration with its own plain free, and the shape they share
    let placed (name: string) (shape: Shape) (at: Declared list) =
        let frees = freesOf shape name
        let plain = frees |> List.filter (fun (kind, _, _, _) -> kind <> "early")
        if keptElsewhere name then None
        elif frees |> List.forall (fun (_, _, from, _) -> from >= 0) && plain.Length = at.Length then Some frees else None
    let judge (name: string) (bytes: int64) (strayUse: unit -> string option) : Verdict =
        match refused, decisions.Array self name with
        | Some why, _ | _, Error why -> Error why
        | None, Ok () when used + bytes > maxBodyBytes ->
            Error $"the small arrays of this body already take {used} bytes of its frame (at most {maxBodyBytes})"
        | None, Ok () -> (match strayUse () with Some why -> Error why | None -> Ok ())
    let bytesOf (shape: Shape) = match smallShape shape with Ok b -> b | Error _ -> 0L
    let free frees = for (_, j, from, until) in List.distinct (List.map (fun (_, j, a, b) -> ("", j, a, b)) frees) do edit j from until ""
    let candidates =
        [ for KeyValue(root, at) in named do
            let ds = [ for j in at do yield! declarationsOf tables root j lines[j] ]
            if not ds.IsEmpty then yield (root, ds) ]
        |> List.sortBy (fun (_, ds) -> (ds.Head.Line, ds.Head.From))
    for (root, at) in candidates do
        let shapes =
            at |> List.map (fun d ->
                match d.How with
                | Some (Choice1Of2 (_, shape)) -> Some shape
                | Some (Choice2Of2 (f, _)) -> intoOf f |> Option.map _.Result
                | None -> None)
            |> List.distinct
        let members =
            match at |> List.map (fun d -> match d.How with Some (Choice2Of2 (f, _)) -> membersOf f |> Option.map (fun into -> (f, into.Members)) | _ -> None) |> List.distinct with
            | [ Some m ] -> Some m
            | _ -> None
        match shapes, members with
        | [ Some shape ], _ ->
            (match placed root shape at with
             | None ->
                if refused.IsNone && inFunction && isSmall shape then
                    match decisions.Array self root with
                    | Ok () -> left.Add (shape, (if keptElsewhere root then otherHolderReason root else notFreedReason root))
                    | Error why when keptElsewhere root -> left.Add (shape, why)
                    | Error _ -> ()
             | Some frees ->
                match smallShape shape |> Result.bind (fun bytes -> judge root bytes (fun () -> stray (strayUse root) root at)) with
                | Error why -> left.Add (shape, why)
                | Ok () ->
                    used <- used + bytesOf shape
                    for d in at do
                        kept.Add shape
                        let from =
                            match d.How with
                            | Some (Choice2Of2 (f, args)) ->
                                written.Add f
                                intoCall f args $"{cellsName root}.rows()"
                            | Some (Choice1Of2 (table, _)) -> $"{{ {cellsName root}.rows(), {table} }}"
                            | None -> ""
                        edit d.Line d.From d.Until $"{declare (cellsName root) shape} {arrayOf shape} {root} = {from};"
                    free frees)
        // a call whose result is a tuple or a struct of small arrays
        | _, Some (f, ms) ->
            (match ms |> List.map (fun (m, shape) -> placed (memberOf m root) shape at) with
             | frees when frees |> List.forall Option.isSome ->
                (match judge root (ms |> List.sumBy (snd >> bytesOf)) (fun () -> stray (strayCarrierUse root) root at) with
                 | Error why -> for (_, s) in ms do left.Add (s, why)
                 | Ok () ->
                    used <- used + (ms |> List.sumBy (snd >> bytesOf))
                    let cells = ms |> List.mapi (fun k (_, s) -> (cellsName $"{root}_{k}", s))
                    let decls = cells |> List.map (fun (n, s) -> declare n s) |> String.concat " "
                    let rows = cells |> List.map (fun (n, _) -> n + ".rows()") |> String.concat ", "
                    for d in at do
                        written.Add f
                        for (_, s) in ms do kept.Add s
                        match d.How with
                        | Some (Choice2Of2 (_, args)) -> edit d.Line d.From d.Until $"{decls} auto {root} = {intoCall f args rows};"
                        | _ -> ()
                    for fs in frees do free fs.Value)
             | _ -> ())
        | _ -> ()
    let out =
        [ for j in 0 .. lines.Length - 1 do
            match edits.TryGetValue j with
            | true, es ->
                let l = es |> Seq.sortByDescending (fun (struct (from, _, _)) -> from) |> Seq.fold (fun (t: string) (struct (from, until, now)) -> t.Remove(from, until - from).Insert(from, now)) lines[j]
                if l.Trim() <> "" then yield l
            | _ -> yield lines[j] ]
    { Lines = out; Kept = List.ofSeq kept; Written = List.ofSeq written; Left = List.ofSeq left @ (if refused.IsNone && inFunction then unfreed () else []); Rows = rows }

/// The parameter names of a declared parameter list, in order.
let private parameterNames (ps: string) : string list =
    let parts = ResizeArray<string>()
    let mutable depth = 0
    let mutable start = 0
    for i in 0 .. ps.Length - 1 do
        match ps[i] with
        | '<' | '(' | '[' -> depth <- depth + 1
        | '>' | ')' | ']' -> depth <- depth - 1
        | ',' when depth = 0 ->
            parts.Add (ps.Substring(start, i - start))
            start <- i + 1
        | _ -> ()
    if ps.Trim() <> "" then parts.Add (ps.Substring start)
    parts |> Seq.map (fun p -> Regex.Match(p, @"(\w+)\s*$").Groups[1].Value) |> List.ofSeq

/// The names of the second body in place of the first's: the header, the forward
/// declaration, and the body's shadow-frame marker.
let private renamedHeader (f: string) (dest: string) (header: string) : string option =
    let withDest (ps: string) = if ps.Trim() = "" then dest else ps + ", " + dest
    let m = closureRe.Match header
    if m.Success && m.Groups[2].Value = f then
        Some $"{m.Groups[1].Value}auto {intoName f} = [&]({withDest (m.Groups[3].Value)}) -> {m.Groups[4].Value} {{"
    else
        let m = headerRe.Match header
        if m.Success && m.Groups[4].Value = f then
            Some $"{m.Groups[1].Value}{m.Groups[2].Value}{m.Groups[3].Value} {intoName f}({withDest (m.Groups[5].Value)}) {{"
        else None

let private renamedForward (f: string) (dest: string) (forward: string) : string =
    if forward = "" then "" else
    let at = forward.IndexOf($" {f}(", System.StringComparison.Ordinal)
    let ps = forward.Substring(at + f.Length + 2)
    let ps = ps.Substring(0, ps.LastIndexOf ')')
    let ps = if ps.Trim() = "" then dest else ps + ", " + dest
    $"{forward.Substring(0, at)} {intoName f}({ps});"

let private renamedMarker (f: string) (line: string) : string =
    let mark = $"{frameMarkBegin} {f} "
    if line.TrimStart().StartsWith(mark, System.StringComparison.Ordinal) then line.Replace(mark, $"{frameMarkBegin} {intoName f} ") else line

/// Where the parenthesis or brace opened at `at` closes; -1 when it does not.
let private closes (text: string) (at: int) : int =
    let mutable depth = 0
    let mutable i = at
    let mutable close = -1
    while close < 0 && i < text.Length do
        (match text[i] with
         | '"' ->
            i <- i + 1
            while i < text.Length && text[i] <> '"' do i <- (if text[i] = '\\' then i + 2 else i + 1)
         | '(' | '{' | '[' -> depth <- depth + 1
         | ')' | '}' | ']' ->
            depth <- depth - 1
            if depth = 0 then close <- i
         | _ -> ())
        i <- i + 1
    close

/// The places of ` ? ` and of its ` : ` in the conditional expression `text`, outside every bracket.
let private armsAt (text: string) : (int * int) option =
    let mutable depth = 0
    let mutable quoted = false
    let mutable asked = 0
    let mutable question = -1
    let mutable colon = -1
    for i in 0 .. text.Length - 1 do
        match text[i] with
        | '"' when i = 0 || text[i - 1] <> '\\' -> quoted <- not quoted
        | _ when quoted -> ()
        | '(' | '{' | '[' -> depth <- depth + 1
        | ')' | '}' | ']' -> depth <- depth - 1
        | '?' when depth = 0 ->
            asked <- asked + 1
            if question < 0 then question <- i
        | ':' when depth = 0 && i > 0 && text[i - 1] = ' ' && i + 1 < text.Length && text[i + 1] = ' ' ->
            asked <- asked - 1
            if asked = 0 && colon < 0 then colon <- i
        | _ -> ()
    if question > 0 && colon > question then Some (question, colon) else None

/// The value `text` of a function with every array it may be written into the caller's storage: a call whose
/// callee has a second body, a block that makes an array and returns it, and the arms of an `if` between such
/// (gap G1314). None for anything else.
let rec private intoValue (intoOf: string -> Into option) (tables: Dictionary<string, int64 list>) (text: string) : (string * Shape) option =
    StackGuard.check "small storage" Blade.Ast.noSpan
    let text = text.Trim()
    if text.StartsWith '(' && closes text 0 = text.Length - 1 then
        intoValue intoOf tables (text.Substring(1, text.Length - 2)) |> Option.map (fun (t, s) -> ($"({t})", s))
    else
    match armsAt text with
    | Some (question, colon) ->
        (match intoValue intoOf tables (text.Substring(question + 1, colon - question - 1)), intoValue intoOf tables (text.Substring (colon + 1)) with
         | Some (a, shape), Some (b, other) when shape = other -> Some ($"{text.Substring(0, question)}? {a} : {b}", shape)
         | _ -> None)
    | None ->
    let call = callHereRe.Match(text, 0)
    if call.Success && closes text (call.Length - 1) = text.Length - 1 then
        let f = call.Groups[1].Value
        intoOf f |> Option.map (fun into -> (intoCall f (text.Substring(call.Length, text.Length - call.Length - 1)) intoParam, into.Result))
    elif text.StartsWith "[&]() {" && text.EndsWith "}()" && closes text 6 = text.Length - 3 then
        // the block's own last statement is its one return
        let body = text.Substring(7, text.Length - 10).TrimEnd()
        let last = body.LastIndexOf(" return ", System.StringComparison.Ordinal)
        if last < 0 || not (body.EndsWith ';') then None else
        let value = body.Substring(last + 8, body.Length - last - 9)
        let ahead = body.Substring(0, last)
        if not (ahead.Trim() = "" || ahead.TrimEnd().EndsWith ';' || ahead.TrimEnd().EndsWith '}') || closes ("{" + ahead + "}") 0 <> ahead.Length + 1 || Regex.IsMatch(blankCppLiterals ahead, @"\breturn\b(?![^{}]*\})") then None
        elif not (Regex.IsMatch(value, @"^\w+$")) then
            intoValue intoOf tables value |> Option.map (fun (v, shape) -> ($"[&]() {{{ahead} return {v}; }}()", shape))
        else
            let inner = Dictionary<string, int64 list>(tables)
            for m in tableRe.Matches ahead do
                inner[m.Groups[1].Value] <- m.Groups[2].Value.Split ", " |> Array.map int64 |> List.ofArray
            match declarationsOf inner value 0 ahead with
            | [ d ] ->
                let made =
                    match d.How with
                    | Some (Choice1Of2 (table, shape)) -> Some (shape, $"{{ {intoParam}, {table} }}")
                    | Some (Choice2Of2 (f, args)) -> intoOf f |> Option.map (fun into -> (into.Result, intoCall f args intoParam))
                    | None -> None
                let rest = ahead.Remove(d.From, d.Until - d.From)
                (match made with
                 | Some (shape, from) when (strayUse value (markedFreeRe.Replace (rest, ""))).IsNone ->
                    Some ($"[&]() {{{ahead.Substring(0, d.From)}{arrayOf shape} {value} = {from};{ahead.Substring d.Until} return {value}; }}()", shape)
                 | _ -> None)
            | _ -> None
    else None

/// A line without the plain frees of other arrays than `x`. (An arm that copies the cells of a call's array into `x`
/// frees that array on the same line.)
let private withoutFreesBeside (x: string) (line: string) : string =
    markedFreeRe.Replace (line, MatchEvaluator (fun m -> if m.Value.EndsWith $" {x}*/" then m.Value else ""))

/// `f` with its result written into the caller's storage: the body's one return
/// names an array the body allocated (or that took a dead local's pool), or is a
/// call this holds for. None for any other body, and for a `where repro` closure of
/// main: only the call through its erased type keeps its body out of a caller that
/// may contract.
let private deriveInto (decisions: Decisions) (intoOf: string -> Into option) (f: string) (item: CppItem) : Into option =
    let lines = item.Lines |> Array.ofList
    let bodyEnd =
        if lines |> Array.exists (fun l -> l.Contains reproClosureNote) then None
        else lines |> Array.tryFindIndex (fun l -> l.TrimStart().StartsWith frameMarkEnd)
    match placesOf lines, bodyEnd with
    | Some places, Some endAt when endAt > 1 ->
        let level = places[1].Lambdas
        let returns = [ for j in 1 .. endAt - 1 do if places[j].Lambdas = level && Regex.IsMatch(lines[j], @"^\s*return\b") then yield j ]
        let tables = fixedTables lines
        let finish (shape: Shape) (body: string[]) : Into option =
            renamedHeader f $"{promoted shape} {intoParam}" (lines[0])
            |> Option.map (fun header ->
                { Item = { Name = Some (intoName f); Forward = renamedForward f $"{promoted shape} {intoParam}" item.Forward
                           Lines = header :: (body |> List.ofArray |> List.tail |> List.map (renamedMarker f)) }
                  Result = shape })
        let edit (changes: (int * string) list) = lines |> Array.mapi (fun j l -> changes |> List.tryFind (fun (k, _) -> k = j) |> Option.map snd |> Option.defaultValue l)
        (match returns with
         | [ r ] when places[r].Depth = 1 && seq { r + 1 .. endAt - 1 } |> Seq.forall (fun j -> lines[j].Trim() = "") ->
            let named = returnNameRe.Match (lines[r])
            let value = lines[r].Trim()
            let indent (l: string) = l.Substring(0, l.Length - l.TrimStart().Length)
            if not named.Success then
                if not (decisions.Result f "") || not (value.EndsWith ';') then None
                else
                    intoValue intoOf tables (value.Substring(7, value.Length - 8))
                    |> Option.bind (fun (v, shape) -> finish shape (edit [ (r, $"{indent lines[r]}return {v};") ]))
            else
                let x = named.Groups[1].Value
                let declares (j: int) =
                    let ind = lines[j].Substring(0, lines[j].Length - lines[j].TrimStart().Length)
                    let alias = aliasRe.Match (withTables lines[j])
                    let made = callRe.Match (lines[j])
                    match allocatedShape tables (lines[j]) with
                    | Some (n, table, shape) when n = x ->
                        Some (shape, [ (j, $"{ind}{arrayOf shape} {x} = {{ {intoParam}, {table} }};") ])
                    | _ when alias.Success && alias.Groups[4].Value = x ->
                        // the donor's pool stays the body's, and is freed there
                        let donor = alias.Groups[5].Value
                        (match tables.TryGetValue (alias.Groups[6].Value), seq { 1 .. j - 1 } |> Seq.tryPick (fun k -> if places[k].Depth = 1 then allocatedShape tables (lines[k]) |> Option.filter (fun (n, _, _) -> n = donor) else None) with
                         | (true, cells), Some (_, _, held) when held.Elem = alias.Groups[2].Value && held.Cells.Length = cells.Length ->
                            let shape = { held with Cells = cells }
                            Some (shape, [ (j, $"{ind}{arrayOf shape} {x} = {{ {intoParam}, {alias.Groups[6].Value} }};")
                                           (r, $"{ind}{freeText held donor}{Blade.CodeGenState.plainFreeMark donor}\n{lines[r]}") ])
                         | _ -> None)
                    | _ when made.Success && made.Groups[2].Value = x && closesItself (made.Groups[4].Value) ->
                        intoOf (made.Groups[3].Value) |> Option.map (fun g ->
                            (g.Result, [ (j, $"{ind}{arrayOf g.Result} {x} = {intoCall (made.Groups[3].Value) (made.Groups[4].Value) intoParam};") ]))
                    | _ when lines[j].Contains $" {x} = (" && (declarationsOf tables x j lines[j]).Length = 1 && lines[j].TrimEnd().EndsWith ';' ->
                        // the arms of an `if`
                        let from = lines[j].IndexOf($" {x} = (", System.StringComparison.Ordinal) + x.Length + 4
                        intoValue intoOf tables (lines[j].Substring(from, lines[j].TrimEnd().Length - 1 - from))
                        |> Option.map (fun (v, shape) -> (shape, [ (j, $"{ind}{arrayOf shape} {x} = {v};") ]))
                    | _ -> None
                (match [ for j in 1 .. r - 1 do if places[j].Depth = 1 then match declares j with Some d -> yield (j, d) | None -> () ] with
                 | [ (j, (shape, changes)) ] when decisions.Result f x && seq { 1 .. r - 1 } |> Seq.forall (fun k -> k = j || (strayUse x (withoutFreesBeside x lines[k])).IsNone) ->
                    finish shape (edit changes |> Array.collect (fun l -> l.Split '\n'))
                 | _ -> None)
         | _ -> None)
    | _ -> None

/// The parts of a text between the commas of its own level.
let private partsOf (text: string) : string list =
    let parts = ResizeArray<string>()
    let mutable depth = 0
    let mutable quoted = false
    let mutable start = 0
    for i in 0 .. text.Length - 1 do
        match text[i] with
        | '"' when i = 0 || text[i - 1] <> '\\' -> quoted <- not quoted
        | _ when quoted -> ()
        | '(' | '[' | '{' -> depth <- depth + 1
        | ')' | ']' | '}' -> depth <- depth - 1
        | ',' when depth = 0 ->
            parts.Add (text.Substring(start, i - start).Trim())
            start <- i + 1
        | _ -> ()
    parts.Add (text.Substring(start).Trim())
    List.ofSeq parts

/// `deriveInto` for a returned tuple or struct literal (gap G1314): each member that
/// is a name for a small array the body allocated, or that a call writes, is written
/// into storage of the caller. The other members are returned as they were.
let private deriveMembers (decisions: Decisions) (structs: Map<string, string list>) (intoOf: string -> Into option) (f: string) (item: CppItem) : IntoMembers option =
    let lines = item.Lines |> Array.ofList
    let bodyEnd =
        if lines |> Array.exists (fun l -> l.Contains reproClosureNote) then None
        else lines |> Array.tryFindIndex (fun l -> l.TrimStart().StartsWith frameMarkEnd)
    match placesOf lines, bodyEnd with
    | Some places, Some endAt when endAt > 1 ->
        let level = places[1].Lambdas
        let returns = [ for j in 1 .. endAt - 1 do if places[j].Lambdas = level && Regex.IsMatch(lines[j], @"^\s*return\b") then yield j ]
        (match returns with
         | [ r ] when places[r].Depth = 1 && seq { r + 1 .. endAt - 1 } |> Seq.forall (fun j -> lines[j].Trim() = "") ->
            let tuple = returnTupleRe.Match (lines[r])
            let literal = returnStructRe.Match (lines[r])
            let members =
                if tuple.Success then partsOf (tuple.Groups[1].Value) |> List.mapi (fun k v -> (TupleMember k, v))
                elif literal.Success then
                    let values = partsOf (literal.Groups[2].Value)
                    match Map.tryFind (literal.Groups[1].Value) structs with
                    | Some fields when fields.Length = values.Length -> List.map2 (fun n v -> (StructMember n, v)) fields values
                    | _ -> []
                else []
            let tables = fixedTables lines
            let small (s: Shape) = match smallShape s with Ok _ -> true | Error _ -> false
            let places' = [ for j in 1 .. r - 1 do if places[j].Depth = 1 then yield j ]
            // where the member's array is made, and what the line becomes for a destination
            let madeAt (x: string) =
                match [ for j in places' do
                          let ind = lines[j].Substring(0, lines[j].Length - lines[j].TrimStart().Length)
                          let call = callRe.Match (lines[j])
                          match allocatedShape tables (lines[j]) with
                          | Some (n, table, shape) when n = x -> yield (j, shape, fun (dest: string) -> $"{ind}{arrayOf shape} {x} = {{ {dest}, {table} }};")
                          | _ when call.Success && call.Groups[2].Value = x && closesItself (call.Groups[4].Value) ->
                            match intoOf (call.Groups[3].Value) with
                            | Some g -> yield (j, g.Result, fun dest -> $"{ind}{arrayOf g.Result} {x} = {intoCall (call.Groups[3].Value) (call.Groups[4].Value) dest};")
                            | None -> ()
                          | _ -> () ] with
                | [ (j, shape, text) ] when small shape && decisions.Result f x && seq { 1 .. r - 1 } |> Seq.forall (fun k -> k = j || (strayUse x (withoutFreesBeside x lines[k])).IsNone) -> Some (j, shape, text)
                | _ -> None
            let turned =
                members |> List.choose (fun (m, v) ->
                    if Regex.IsMatch(v, @"^[A-Za-z_]\w*$") && (members |> List.filter (fun (_, w) -> Regex.IsMatch(w, $@"\b{v}\b"))).Length = 1 then
                        madeAt v |> Option.map (fun at -> (m, at))
                    else None)
            if turned.IsEmpty then None else
            let dest = turned |> List.mapi (fun k (_, (_, shape, _)) -> $"{promoted shape} {intoParam}{k}") |> String.concat ", "
            let changes = turned |> List.mapi (fun k (_, (j, _, text)) -> (j, text $"{intoParam}{k}")) |> Map.ofList
            renamedHeader f dest (lines[0]) |> Option.map (fun header ->
                let body = lines |> Array.mapi (fun j l -> Map.tryFind j changes |> Option.defaultValue l)
                { Body = { Name = Some (intoName f); Forward = renamedForward f dest item.Forward
                           Lines = header :: (body |> List.ofArray |> List.tail |> List.map (renamedMarker f)) }
                  Members = turned |> List.map (fun (m, (_, shape, _)) -> (m, shape)) })
         | _ -> None)
    | _ -> None

/// The second body of a function whose own text could not be turned: its result
/// is copied into the caller's row. (OptimizeRowDest asked for it by name.)
let private copyingInto (f: string) (item: CppItem) : CppItem option =
    let header = item.Lines.Head
    let ps, ret =
        let c = closureRe.Match header
        if c.Success then c.Groups[3].Value, c.Groups[4].Value
        else
            let h = headerRe.Match header
            h.Groups[5].Value, h.Groups[3].Value
    let m = Regex.Match(ret, @"^(?:static )?(?:Dense)?Array<(.+), (\d+)>$")
    if not m.Success then None else
    let shape = { Elem = m.Groups[1].Value; Cells = List.replicate (int (m.Groups[2].Value)) 1L }
    let dest = $"{promoted shape} {intoParam}"
    let pool = "nested_array_utilities::pool_base"
    let arguments = parameterNames ps |> String.concat ", "
    renamedHeader f dest header |> Option.map (fun head ->
        { Name = Some (intoName f); Forward = renamedForward f dest item.Forward
          Lines =
            [ head
              $"    {frameMarkBegin} {intoName f} N ;"
              $"    {arrayOf shape} __r = {f}({arguments});"
              $"    std::copy_n({pool}(__r.data), count_leaves<{promoted shape}, nullptr>(__r.extents), {pool}({intoParam}));"
              "    " + freeText shape "__r"
              $"    return {{ {intoParam}, __r.extents }};"
              $"    {frameMarkEnd}"
              (if closureRe.IsMatch header then "};" else "}")
              "" ] })

/// A chain of functions each returning the next one's result nests this pass.
let private guardPhase = "small storage"

let private recordStackCells (subject: string) (kept: Shape list) (written: string list) (left: (Shape * string) list) : unit =
    if not (Blade.Effects.Decisions.active ()) then () else
    let shapes (xs: Shape list) = xs |> List.countBy shapeText |> List.map (fun (t, n) -> if n = 1 then t else $"{t} ({n} times)") |> String.concat ", "
    let stays = left |> List.map (fun (s, why) -> $"left on the heap: {shapeText s} -- {why}") |> List.distinct
    let record outcome evidence =
        Blade.Effects.Decisions.record
            { Blade.Effects.Rule = "stack-cells"; Version = 2; Span = Blade.IR.declSpanOf subject
              Subject = subject; Outcome = outcome; Evidence = evidence }
    if not kept.IsEmpty then
        let blocks = kept |> List.sumBy (fun s -> snd (tablesOf s.Cells))
        let bytes = kept |> List.sumBy (fun s -> match smallShape s with Ok b -> b | Error _ -> 0L)
        record Blade.Effects.Applied
            ([ $"{kept.Length} array(s) of fixed shape live in the frame: {shapes kept}; {blocks} heap block(s) fewer each time the code runs, {bytes} bytes of frame" ]
             @ (if written.IsEmpty then [] else
                let fs = written |> List.distinct |> List.map (fun f -> $"`{f}`") |> String.concat ", "
                [ $"{written.Length} of them hold the result of a call ({fs}), which writes it in place" ])
             @ stays)
    else
        match left with
        | (_, why) :: _ -> record (Blade.Effects.Declined why) (if stays.Length = 1 then [ $"{left.Length} array(s) of fixed shape stay on the heap" ] else stays)
        | [] -> ()

/// What a `row-dest` record of a map's rows says (the recursion's records say other things).
let internal mapRowEvidence = "is written into the output's row"

let private recordRows (subject: string) (rows: string list) : unit =
    if not rows.IsEmpty && Blade.Effects.Decisions.active () then
        let fs = rows |> List.distinct |> List.map (fun f -> $"`{f}`") |> String.concat ", "
        Blade.Effects.Decisions.record
            { Blade.Effects.Rule = "row-dest"; Version = 1; Span = Blade.IR.declSpanOf subject
              Subject = subject; Outcome = Blade.Effects.Applied
              Evidence = [ $"the row a map's kernel returns ({fs}) {mapRowEvidence}: no array and no copy for each row" ] }

/// The source name in a body's shadow-frame marker, else the C++ name.
let private subjectOf (item: CppItem) : string =
    match item.Lines |> List.tryFind (fun l -> l.TrimStart().StartsWith(frameMarkBegin + " ")) with
    | Some l ->
        let m = Regex.Match(l, "BLADE_FRAME\\(\"(.*?)\",")
        if m.Success then m.Groups[1].Value else defaultArg item.Name "main"
    | None -> defaultArg item.Name "main"

/// Settle a module's items: small arrays into the frame, and the second bodies
/// that write results in place, each right behind the function it belongs to
/// (and under its tag, the section of the module it stands in).
let settleCpp (decisions: Decisions) (structs: Map<string, string list>) (tagged: ('tag * CppItem) list) : ('tag * CppItem) list =
    let items = tagged |> List.map (fun (_, it) -> { it with Lines = it.Lines |> List.collect (fun l -> l.Split '\n' |> List.ofArray) })
    let enabled = stackCellsEnabled ()
    let raw = Dictionary<string, CppItem>()
    let twice = HashSet<string>()
    for it in items do
        match it.Name with
        | Some n when it.Lines.Length > 1 -> if not (raw.TryAdd(n, it)) then twice.Add n |> ignore
        | _ -> ()
    for n in twice do raw.Remove n |> ignore
    let edges = Dictionary<string, HashSet<string>>()
    for KeyValue(n, it) in raw do
        let names = spelledIn (String.concat "\n" it.Lines.Tail)
        names.IntersectWith raw.Keys
        edges[n] <- names
    let recursive = reachedByRecursion edges
    // the second bodies, made when first asked for
    let intos = Dictionary<string, Into option>()
    let rec intoOf (f: string) : Into option =
        match intos.TryGetValue f with
        | true, known -> known
        | _ ->
            StackGuard.check guardPhase Blade.Ast.noSpan
            intos[f] <- None   // (a recursion has none)
            let made =
                match raw.TryGetValue f with
                | true, it when not (recursive.Contains f) && not (it.Lines |> List.exists (fun l -> l.Contains "[omp]")) -> deriveInto decisions intoOf f it
                | _ -> None
            intos[f] <- made
            made
    let carriers = Dictionary<string, IntoMembers option>()
    let membersOf (f: string) : IntoMembers option =
        match carriers.TryGetValue f with
        | true, known -> known
        | _ ->
            let made =
                match raw.TryGetValue f with
                | true, it when not (recursive.Contains f) && not (it.Lines |> List.exists (fun l -> l.Contains "[omp]")) -> deriveMembers decisions structs intoOf f it
                | _ -> None
            carriers[f] <- made
            made
    let refusedFor (name: string option) =
        match name with
        | _ when not enabled -> Some "disabled by BLADE_STACK_CELLS"
        | Some n when twice.Contains n -> Some "two functions of the program share its C++ name"
        | Some n when recursive.Contains n -> Some recursionReason
        | _ -> None
    let settled = items |> List.map (fun it -> (it, settleBody decisions intoOf membersOf (refusedFor it.Name) it.Name (Array.ofList it.Lines)))
    for (it, s) in settled do
        recordRows (subjectOf it) s.Rows
        if it.Name.IsSome then recordStackCells (subjectOf it) s.Kept s.Written s.Left
    let ofMain = settled |> List.filter (fun (it, _) -> it.Name.IsNone) |> List.map snd
    recordStackCells "main" (ofMain |> List.collect _.Kept) (ofMain |> List.collect _.Written) (ofMain |> List.collect _.Left)
    // the second bodies something names: by a call settled above, or by a row
    // destination the time loop's emitter wrote
    let demanded = Dictionary<string, CppItem>()
    let rec demand (lines: string list) : unit =
        StackGuard.check guardPhase Blade.Ast.noSpan
        for l in lines do
            if l.Contains intoPrefix then
                visitCppIdentifiers l (fun _ name ->
                    if name.StartsWith intoPrefix then
                        let f = name.Substring intoPrefix.Length
                        if not (raw.ContainsKey f) then Blade.Failure.internalError "C++ generator (small storage)" $"no body for `{f}`"
                        if not (demanded.ContainsKey f) then
                            let derived = match intoOf f with Some i -> Some i.Item | None -> match membersOf f with Some i -> Some i.Body | None -> match deriveInto decisions intoOf f (raw[f]) with Some i -> Some i.Item | None -> copyingInto f (raw[f])
                            match derived with
                            | Some item ->
                                let body = settleBody decisions intoOf membersOf (refusedFor (Some f)) (Some f) (Array.ofList item.Lines)
                                demanded[f] <- { item with Lines = body.Lines }
                                demand body.Lines
                            | None -> Blade.Failure.internalError "C++ generator (small storage)" $"no second body for `{f}`")
    for (_, s) in settled do demand s.Lines
    let unmarked (it: CppItem) = { it with Lines = it.Lines |> List.map Blade.CodeGenState.withoutFreeMarks }
    List.map2 (fun (tag, _) (it: CppItem, s: Settled) ->
        let own = (tag, unmarked { it with Lines = s.Lines })
        match it.Name with
        | Some n when demanded.ContainsKey n -> [ own; (tag, unmarked demanded[n]) ]
        | _ -> [ own ]) tagged settled
    |> List.concat

// ---------------------------------------------------------------------------
// The LLVM lane
// ---------------------------------------------------------------------------

let private llAllocRe = Regex(@"^\s*(%[\w.]+) = call ptr @blade_alloc_cells\(i64 (\d+), i64 (\d+)\)", RegexOptions.Compiled)
let private llCallRe = Regex(@"^(\s*)(%[\w.]+) = call ptr @(\w+)\((.*)\)\s*$", RegexOptions.Compiled)
let private llSlotStoreRe = Regex(@"^\s*store ptr (%[\w.]+), ptr (%[\w.]+)$", RegexOptions.Compiled)
let private llLoadRe = Regex(@"^\s*(%[\w.]+) = load ptr, ptr (%[\w.]+)$", RegexOptions.Compiled)
let private llRegRe = Regex(@"%[\w.]+", RegexOptions.Compiled)
let private llLabelRe = Regex(@"^([\w.]+):", RegexOptions.Compiled)
let private llTargetRe = Regex(@"\blabel %([\w.]+)", RegexOptions.Compiled)
let private llDirectCallRe = Regex(@"^\s*(?:%[\w.]+ = )?call [\w ]+ @(\w+)\(.*\)\s*$", RegexOptions.Compiled)
let private llDefRe = Regex(@"^\s*(%[\w.]+) = ", RegexOptions.Compiled)
let private llGepRe = Regex(@" = getelementptr [^%]*ptr (%[\w.]+),", RegexOptions.Compiled)
let private llFloatStoreRe = Regex(@"^\s*store (?:double|float) (%[\w.]+), ptr (%[\w.]+)", RegexOptions.Compiled)
let private llFloatLoadRe = Regex(@" = load (?:double|float), ptr (%[\w.]+)", RegexOptions.Compiled)
let private llScalarSlotRe = Regex(@" = alloca (?:double|float)$", RegexOptions.Compiled)
let private llSymRe = Regex(@"@([\w$.\-]+)", RegexOptions.Compiled)

let private llNameOf (body: string list) : string =
    match body with
    | def :: _ -> (llSymRe.Match def).Groups[1].Value
    | [] -> ""

/// A PRODUCT STORED IN A CELL IS ROUNDED THERE. On the heap that needed no word:
/// the store is a second use of the product, and clang fuses only a product with
/// one. A frame cell is promoted to a register, the store goes, and the product
/// would be fused with the sum that reads the cell. So a multiplication whose
/// value reaches a cell of `roots` (through scalar slots or not) drops its
/// `contract` flag: the function computes the bits it computed on the heap, and
/// those of the C++ lane's folds, which round each cell they read.
/// (functions/168: `mul3(x, y) == reduce(x * y, (+))` at Float32.)
let private storedProductsRounded (roots: string seq) (lines: string list) : string list =
    let lines = Array.ofList lines
    let cells = HashSet<string>(roots)
    let defs = Dictionary<string, int>()
    let stores = Dictionary<string, ResizeArray<string>>()
    lines |> Array.iteri (fun j l ->
        let d = llDefRe.Match l
        if d.Success then
            defs[d.Groups[1].Value] <- j
            let g = llGepRe.Match l
            if g.Success && cells.Contains g.Groups[1].Value then cells.Add d.Groups[1].Value |> ignore
        let s = llFloatStoreRe.Match l
        if s.Success then
            match stores.TryGetValue s.Groups[2].Value with
            | true, vs -> vs.Add s.Groups[1].Value
            | _ -> stores[s.Groups[2].Value] <- ResizeArray<string>([ s.Groups[1].Value ]))
    let seen = HashSet<string>()
    let pending = Stack<string>()
    let reach (v: string) = if seen.Add v then pending.Push v
    for KeyValue (target, values) in stores do
        if cells.Contains target then for v in values do reach v
    while pending.Count > 0 do
        match defs.TryGetValue (pending.Pop()) with
        | true, j ->
            let load = llFloatLoadRe.Match lines[j]
            if lines[j].Contains " = fmul " then lines[j] <- lines[j].Replace(" contract ", " ")
            elif load.Success then
                // a scalar's own slot: what was stored there is what is read
                match defs.TryGetValue load.Groups[1].Value, stores.TryGetValue load.Groups[1].Value with
                | (true, a), (true, values) when llScalarSlotRe.IsMatch lines[a] -> for v in values do reach v
                | _ -> ()
        | _ -> ()
    List.ofArray lines

/// `main`'s calls, outside its loops, of a function that lost a pool are marked
/// `noinline`. The allocator calls kept such a function out of `main`; without
/// them clang inlines it there, folds its products over literal arguments, each
/// rounded by itself, and no product is left to contract with its sum: the lane
/// then prints other low bits than the C++ lane, where g++ does not inline into
/// `main`'s straight-line code. (ad-jvp-comb/101: one unit of `loss`, seen
/// through a difference quotient.) Such a call runs once, so it costs nothing.
let private callsKeptOutOfMain (lost: string -> bool) (lines: string list) : string list =
    let lines = Array.ofList lines
    let labels = Dictionary<string, int>()
    lines |> Array.iteri (fun j l ->
        let m = llLabelRe.Match l
        if m.Success then labels[m.Groups[1].Value] <- j)
    // a branch back to a label closes a loop
    let loops =
        [ for j in 0 .. lines.Length - 1 do
            for m in llTargetRe.Matches lines[j] do
                match labels.TryGetValue m.Groups[1].Value with
                | true, top when top <= j -> yield (top, j)
                | _ -> () ]
    lines
    |> Array.mapi (fun j l ->
        let m = llDirectCallRe.Match l
        if m.Success && lost m.Groups[1].Value && not (loops |> List.exists (fun (a, b) -> a <= j && j <= b)) then l.TrimEnd() + " noinline" else l)
    |> List.ofArray

/// Settle the LLVM lane's functions as settleCpp does: a pool of a literal size
/// whose cleanup slot holds nothing else, and is only ever freed, is an entry
/// block `alloca`; a call whose result dies that way hands the callee the cells.
/// `subjects`: the source name of each symbol, for the plan.
/// `decide`: may the pool in this register live in the frame, as the IR has it?
let settleLlvm (decide: string -> Verdict) (subjects: string -> string) (bodies: string list list) : string list list =
    let enabled = stackCellsEnabled ()
    let raw = Dictionary<string, string list>()
    for b in bodies do raw[llNameOf b] <- b
    let edges = Dictionary<string, HashSet<string>>()
    for KeyValue(n, b) in raw do
        let names = HashSet<string>()
        for l in b.Tail do for m in llSymRe.Matches l do names.Add m.Groups[1].Value |> ignore
        names.IntersectWith raw.Keys
        edges[n] <- names
    let recursive = reachedByRecursion edges
    // the lines each register is written on
    let usesOf (lines: string[]) : Dictionary<string, ResizeArray<int>> =
        let uses = Dictionary<string, ResizeArray<int>>()
        lines |> Array.iteri (fun j l ->
            for m in llRegRe.Matches l do
                match uses.TryGetValue m.Value with
                | true, at -> if at[at.Count - 1] <> j then at.Add j
                | _ -> uses[m.Value] <- ResizeArray<int>([ j ]))
        uses
    let handsPointerOn (p: string) (line: string) =
        let t = line.TrimStart()
        t.StartsWith "ret " || t.Contains " = phi " || t.Contains " = select " || t.StartsWith $"store ptr {p}," || t.Contains "@blade_free("
    // Does the pointer `p` leave the function's frame, itself or as what is read off it: a view, a choice between
    // pointers, a pointer kept in a slot of the frame that only pointers are stored to and loaded from? `skip`:
    // the lines already accounted for.
    let leaves (lines: string[]) (uses: Dictionary<string, ResizeArray<int>>) (skip: int -> bool) (p: string) =
        let seen = HashSet<string>([ p ])
        let pending = Stack<string>([ p ])
        let mutable out = false
        let follow (r: string) = if seen.Add r then pending.Push r
        let slotOnly (slot: string) =
            uses[slot] |> Seq.forall (fun j ->
                let t = lines[j].Trim()
                t = $"{slot} = alloca ptr" || t = $"store ptr null, ptr {slot}"
                || (let s = llSlotStoreRe.Match lines[j] in s.Success && s.Groups[2].Value = slot)
                || (let l = llLoadRe.Match lines[j] in l.Success && l.Groups[2].Value = slot))
        while not out && pending.Count > 0 do
            let r = pending.Pop()
            for j in uses[r] do
                if not (skip j) then
                    let l = lines[j]
                    let d = llDefRe.Match l
                    let s = llSlotStoreRe.Match l
                    if d.Success && d.Groups[1].Value = r then ()
                    elif s.Success && s.Groups[1].Value = r then
                        if uses.ContainsKey s.Groups[2].Value && slotOnly s.Groups[2].Value then follow s.Groups[2].Value else out <- true
                    elif s.Success then ()   // (r is the slot stored to)
                    elif d.Success && (l.Contains " = getelementptr " || l.Contains " = select " || l.Contains " = phi " || (llLoadRe.Match l).Success) then follow d.Groups[1].Value
                    elif handsPointerOn r l then out <- true
        out
    // `f` writing its result into `%into`: the pool its one `ret` names is the caller's
    let intos = Dictionary<string, (string list * (int64 * int64)) option>()
    let rec intoOf (f: string) : (string list * (int64 * int64)) option =
        match intos.TryGetValue f with
        | true, known -> known
        | _ ->
            StackGuard.check guardPhase Blade.Ast.noSpan
            intos[f] <- None
            let made =
                match raw.TryGetValue f with
                | true, body when not (recursive.Contains f) && f <> "main" ->
                    let lines = Array.ofList body
                    let rets = [ for j in 0 .. lines.Length - 1 do if lines[j].TrimStart().StartsWith "ret " then yield j ]
                    (match rets with
                     | [ r ] when lines[r].Trim().StartsWith "ret ptr %" ->
                        let x = lines[r].Trim().Substring 8
                        let uses = usesOf lines
                        let header = lines[0]
                        let withDest =
                            let close = header.LastIndexOf ')'
                            let ps = header.Substring(0, close)
                            let sep = if ps.EndsWith '(' then "" else ", "
                            ps.Replace($"@{f}(", $"@{intoName f}(") + sep + "ptr noalias noundef returned %into" + header.Substring close
                        let defs =
                            [ for j in uses[x] do
                                let a = llAllocRe.Match (lines[j])
                                let c = llCallRe.Match (lines[j])
                                if a.Success && a.Groups[1].Value = x then yield (j, None, (int64 (a.Groups[2].Value), int64 (a.Groups[3].Value)))
                                elif c.Success && c.Groups[2].Value = x then
                                    match intoOf (c.Groups[3].Value) with
                                    | Some (_, size) -> yield (j, Some (c.Groups[1].Value, c.Groups[3].Value, c.Groups[4].Value), size)
                                    | None -> () ]
                        (match defs with
                         | [ (d, source, size) ] ->
                            // (its own cleanup slot is written and never read: the result is spared)
                            let slotStores =
                                [ for j in uses[x] do
                                    let s = llSlotStoreRe.Match (lines[j])
                                    if s.Success && s.Groups[1].Value = x then yield (j, s.Groups[2].Value) ]
                            let idle (slot: string) =
                                uses[slot] |> Seq.forall (fun j ->
                                    let t = lines[j].Trim()
                                    t = $"{slot} = alloca ptr" || t = $"store ptr null, ptr {slot}" || t = $"store ptr {x}, ptr {slot}")
                            let clean =
                                slotStores |> List.forall (snd >> idle)
                                && uses[x] |> Seq.forall (fun j ->
                                    j = d || j = r || (slotStores |> List.exists (fun (k, _) -> k = j)) || not (handsPointerOn x (lines[j])))
                                && not (body |> List.exists (fun l -> l.Contains "%into"))
                            if not clean then None
                            else
                                let line (j: int) (l: string) : string option =
                                    if j = 0 then Some withDest
                                    elif slotStores |> List.exists (fun (k, _) -> k = j) then None
                                    elif j = d then
                                        source |> Option.map (fun (ind, g, args) ->
                                            let args = if args.Trim() = "" then "" else args + ", "
                                            $"{ind}{x} = call ptr @{intoName g}({args}ptr %%into)")
                                    elif source.IsNone then Some (llRegRe.Replace(l, MatchEvaluator(fun m -> if m.Value = x then "%into" else m.Value)))
                                    else Some l
                                Some (lines |> Array.mapi line |> Array.choose id |> List.ofArray |> storedProductsRounded [ "%into" ], size)
                         | _ -> None)
                     | _ -> None)
                | _ -> None
            intos[f] <- made
            made
    let settleOne (name: string) (body: string list) : string list * (int64 * int64) list * string list * ((int64 * int64) * string) list =
        let refused =
            if not enabled then Some "disabled by BLADE_STACK_CELLS"
            elif recursive.Contains name then Some recursionReason
            else None
        let lines = Array.ofList body
        if not (body |> List.exists (fun l -> l.Contains "@blade_free(")) then (body, [], [], []) else
        let uses = usesOf lines
        let out = lines |> Array.map Some
        let allocas = ResizeArray<string>()
        let frames = ResizeArray<string>()
        let kept = ResizeArray<int64 * int64>()
        let written = ResizeArray<string>()
        let left = ResizeArray<(int64 * int64) * string>()
        let mutable used = 0L
        for i in 0 .. lines.Length - 1 do
            let a = llAllocRe.Match (lines[i])
            let c = if a.Success then a else llCallRe.Match (lines[i])
            let made =
                if a.Success then Some (a.Groups[1].Value, (int64 (a.Groups[2].Value), int64 (a.Groups[3].Value)), None)
                elif c.Success then
                    intoOf (c.Groups[3].Value) |> Option.map (fun (_, size) -> (c.Groups[2].Value, size, Some (c.Groups[1].Value, c.Groups[3].Value, c.Groups[4].Value)))
                else None
            match made with
            | None -> ()
            | Some (p, ((cells, width) as size), source) ->
                let stores =
                    [ for j in uses[p] do
                        let s = llSlotStoreRe.Match (lines[j])
                        if s.Success && s.Groups[1].Value = p then yield (j, s.Groups[2].Value) ]
                // the pool's cleanup slot: made, set to null, given this pool, loaded to be freed -- and nothing else
                let cleanup (stored: int, slot: string) =
                    let mutable clean = true
                    let gone = ResizeArray<int>([ stored ])
                    let mutable frees = 0
                    for j in uses[slot] do
                        let t = lines[j].Trim()
                        let l = llLoadRe.Match (lines[j])
                        if j = stored then ()
                        elif t = $"{slot} = alloca ptr" || t = $"store ptr null, ptr {slot}" then gone.Add j
                        elif l.Success && l.Groups[2].Value = slot && uses[l.Groups[1].Value].Count = 2 then
                            let f = uses[l.Groups[1].Value][1]
                            if lines[f].Trim() = $"call void @blade_free(ptr {l.Groups[1].Value})" then
                                gone.Add j
                                gone.Add f
                                frees <- frees + 1
                            else clean <- false
                        else clean <- false
                    (stored, gone, frees, clean)
                // (another slot it stands in holds a choice between arrays: `leaves` follows it)
                let slots = stores |> List.map cleanup
                match slots |> List.tryFind (fun (_, _, frees, clean) -> clean && frees > 0) |> Option.orElse (List.tryHead slots) with
                | Some (stored, gone, frees, clean) ->
                    if frees > 0 then
                        let bytes = if cells > maxCells then 0L else cells * width
                        let problem =
                            if cells > maxCells then Some $"{cells} cells are more than the {maxCells} a frame keeps"
                            elif cells < 1L then Some "an array without a cell"
                            elif refused.IsSome then refused
                            elif used + bytes > maxBodyBytes then Some $"the small arrays of this body already take {used} bytes of its frame (at most {maxBodyBytes})"
                            elif not (allows (decide p)) then (match decide p with Error why -> Some why | Ok () -> None)
                            elif not clean then Some "its cleanup slot is given other storage"
                            elif leaves lines uses (fun j -> j = i || j = stored) p then Some "the storage is handed on"
                            else None
                        match problem with
                        | Some why -> left.Add (size, why)
                        | None ->
                            used <- used + bytes
                            kept.Add size
                            frames.Add p
                            for j in gone do out[j] <- None
                            match source with
                            | None ->
                                allocas.Add $"  {p} = alloca [{bytes} x i8], align 64"
                                out[i] <- None
                            | Some (ind, f, args) ->
                                written.Add f
                                let cellsReg = $"{p}.cells"
                                allocas.Add $"  {cellsReg} = alloca [{bytes} x i8], align 64"
                                let args = if args.Trim() = "" then "" else args + ", "
                                out[i] <- Some $"{ind}{p} = call ptr @{intoName f}({args}ptr {cellsReg})"
                | None -> ()
        if kept.Count = 0 then (body, [], [], List.ofSeq left)
        else
            // (line 0 is the `define`, line 1 the entry label)
            let rest = out |> Array.skip 2 |> Array.choose id |> List.ofArray
            (storedProductsRounded frames (lines[0] :: lines[1] :: List.ofSeq allocas @ rest), List.ofSeq kept, List.ofSeq written, List.ofSeq left)
    let settled = bodies |> List.map (fun b -> (llNameOf b, settleOne (llNameOf b) b))
    let shape ((cells, width): int64 * int64) = { Elem = $"{width}-byte cells"; Cells = [ cells ] }
    if Blade.Effects.Decisions.active () then
        for (name, (_, kept, written, left)) in settled do
            let subject = subjects name
            let record outcome evidence =
                Blade.Effects.Decisions.record
                    { Blade.Effects.Rule = "stack-cells-llvm"; Version = 2; Span = Blade.IR.declSpanOf subject
                      Subject = subject; Outcome = outcome; Evidence = evidence }
            let stays = left |> List.map (fun (s, why) -> $"left on the heap: {(shape s).Cells.Head} cells -- {why}") |> List.distinct
            match kept, left with
            | _ :: _, _ ->
                let sizes = kept |> List.map (fst >> string) |> String.concat ", "
                record Blade.Effects.Applied
                    ([ $"{kept.Length} array(s) of fixed shape live in the frame ({sizes} cells), a heap block fewer for each" ]
                     @ (if written.IsEmpty then [] else [ $"{written.Length} of them hold the result of a call, which writes it in place" ])
                     @ stays)
            | [], (_, why) :: _ -> record (Blade.Effects.Declined why) (if stays.Length = 1 then [ $"{left.Length} array(s) of fixed shape stay on the heap" ] else stays)
            | [], [] -> ()
    let demanded = Dictionary<string, string list>()
    let rec demand (lines: string list) : unit =
        StackGuard.check guardPhase Blade.Ast.noSpan
        for l in lines do
            for m in Regex.Matches(l, "@" + intoPrefix + @"(\w+)\(") do
                let f = m.Groups[1].Value
                if not (l.StartsWith "define ") && not (demanded.ContainsKey f) then
                    match intoOf f with
                    | Some (body, _) ->
                        let (body, _, _, _) = settleOne f body
                        demanded[f] <- body
                        demand body
                    | None -> Blade.Failure.internalError "LLVM lane (small storage)" $"no second body for `{f}`"
    for (_, (lines, _, _, _)) in settled do demand lines
    // a function only its second body is left of is not written
    let framed = settled |> List.filter (fun (_, (_, kept, _, _)) -> not kept.IsEmpty) |> List.map fst |> Set.ofList
    let lostAPool (f: string) = framed.Contains f || f.StartsWith intoPrefix
    let final =
        settled |> List.map (fun (name, (lines, _, _, _)) ->
            (name, (if name = "main" then callsKeptOutOfMain lostAPool lines else lines)))
    let live = HashSet<string>()
    let rec keep (lines: string list) : unit =
        StackGuard.check guardPhase Blade.Ast.noSpan
        for l in lines do
            for m in llSymRe.Matches l do
                let f = m.Groups[1].Value
                if raw.ContainsKey f && live.Add f then keep (final |> List.find (fun (n, _) -> n = f) |> snd)
    for (name, lines) in final do if name = "main" then keep lines
    for into in demanded.Values do keep into
    final |> List.collect (fun (name, lines) ->
        [ if demanded.Count = 0 || live.Contains name then yield lines
          match demanded.TryGetValue name with
          | true, into -> yield into
          | _ -> () ])
