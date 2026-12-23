/// A Blade program emitted as a SHARED LIBRARY (`blade build-lib`; docs/plans/plan-python-interop.md section 6).
/// Two halves, both used only when `ProgramEmissionOptions.Library` is set, so an ordinary build's text is untouched:
///   - `captureWorkerFailures`: a failure in a library is a C++ exception (blade_library.hpp), and an exception may
///     not leave an OpenMP worker. Every parallel construct whose body may fail catches in the worker and rethrows
///     after the join.
///   - `planExports` / `entryPoints` / `manifest`: which functions can be called from outside, their C entry points
///     with the checks a Blade call site would have made, and the JSON description the caller reads.
module Blade.CodeGenLibrary

open System
open System.Text
open System.Text.RegularExpressions
open Blade.Types
open Blade.IR
open Blade.CodeGenState

// ---- Failures in parallel constructs -------------------------------------------------------------------------
//
// One pass over the finished text rather than a change at each of the emitter's parallel sites (about twenty, in
// five files): a new site is covered without knowing about this one -- the reason `resolveShadowFrames` reads
// emitted text too. Everything here reads `mask text`, in which comments and literals are blank.

/// `text` with every comment, string and character literal replaced by spaces: same length, same line breaks.
let private mask (text: string) : string =
    let out = text.ToCharArray()
    let n = text.Length
    let blank (a: int) (b: int) =
        for i in a .. (min b n) - 1 do
            if out[i] <> '\n' && out[i] <> '\r' then out[i] <- ' '
    let mutable i = 0
    while i < n do
        let c = text[i]
        if c = '/' && i + 1 < n && text[i + 1] = '/' then
            let e = match text.IndexOf('\n', i) with | -1 -> n | k -> k
            blank i e
            i <- e
        elif c = '/' && i + 1 < n && text[i + 1] = '*' then
            let e = match text.IndexOf("*/", i + 2, StringComparison.Ordinal) with | -1 -> n | k -> k + 2
            blank i e
            i <- e
        elif c = '"' || (c = '\'' && not (i > 0 && Char.IsLetterOrDigit text[i - 1])) then
            let mutable j = i + 1
            while j < n && text[j] <> c && text[j] <> '\n' do
                j <- if text[j] = '\\' then j + 2 else j + 1
            blank i (j + 1)
            i <- j + 1
        else i <- i + 1
    String out

/// The index just past the bracket that closes the one at `start` (`text[start]` opens it), or None.
let private closing (masked: string) (opens: char) (closes: char) (start: int) : int option =
    let mutable depth = 0
    let mutable i = start
    let mutable found = None
    while found.IsNone && i < masked.Length do
        if masked[i] = opens then depth <- depth + 1
        elif masked[i] = closes then
            depth <- depth - 1
            if depth = 0 then found <- Some (i + 1)
        i <- i + 1
    found

let private skipSpace (masked: string) (start: int) : int =
    let mutable i = start
    while i < masked.Length && Char.IsWhiteSpace masked[i] do i <- i + 1
    i

/// What makes a body able to fail by its own text: the runtime's failing entry points, and anything that allocates
/// (`std::bad_alloc` in a worker ends the process like any other exception).
let private failingRx =
    Regex(@"\bblade_rt::(?!Scope\b)|\bnew\b|\bthrow\b|\bblade_(pool|linalg|lapack|pgemm)::|\b\w*allocate\w*\s*[<(]|\bstd::(vector|string|function|unordered_\w+|map|set|make_unique|unique_ptr|ostringstream|to_string|stable_sort|sort)\b|\.\s*(at|push_back|resize|reserve|insert|emplace\w*)\s*\(",
          RegexOptions.Compiled)

let private callRx = Regex(@"(?<qual>(?:[A-Za-z_]\w*::)+)?(?<id>[A-Za-z_]\w*)\s*\(|(?<ind>[>)\]]\s*\()", RegexOptions.Compiled)
let private castRx = Regex(@"\b(?:static_cast|reinterpret_cast|const_cast)\s*<[^;(){}]*?>\s*\(", RegexOptions.Compiled)
let private lambdaHeadRx = Regex(@"\[[&=]?[^\[\]]*\]\s*\(", RegexOptions.Compiled)
let private lambdaNameRx = Regex(@"(?<id>[A-Za-z_]\w*)\s*=\s*\[[^\[\]]*\]\s*\(", RegexOptions.Compiled)

/// Names followed by `(` that call nothing able to fail: keywords, casts by type name, the OpenMP queries, the
/// portability macros.
let private harmlessCalls =
    Set.ofList [ "if"; "for"; "while"; "switch"; "return"; "sizeof"; "alignof"; "decltype"; "catch"; "delete"; "case"; "else"; "do"
                 "size_t"; "int64_t"; "int32_t"; "int"; "long"; "double"; "float"; "bool"; "char"; "ptrdiff_t"
                 "blade_omp_get_num_threads"; "blade_omp_get_thread_num"; "blade_omp_get_max_threads"
                 "omp_get_num_threads"; "omp_get_thread_num"; "omp_get_max_threads" ]

let private harmlessNamespaces =
    [ "std::"; "nested_array_utilities::"; "orbit_wreath_utilities::"; "blade_fold::"; "blade_arith::"; "blade_libm::"
      "blade_rand::"; "linearized_storage::"; "symmetric::"; "antisymmetric::"; "blade_scatter::" ]

/// (may fail by itself, the callables it names). A name nothing here defines counts as able to fail.
let private bodyFacts (defined: Set<string>) (body: string) : bool * Set<string> =
    if failingRx.IsMatch body then (true, Set.empty)
    else
        // A cast calls nothing, and a lambda header defines rather than calls: its body is part of this text.
        let body = lambdaHeadRx.Replace(castRx.Replace(body, "("), "(")
        let mutable fails = false
        let mutable callees = Set.empty
        for m in callRx.Matches body do
            let id = m.Groups["id"].Value
            if m.Groups["ind"].Success then fails <- true
            elif m.Groups["qual"].Success && m.Groups["qual"].Value <> "" then
                if not (harmlessNamespaces |> List.exists (m.Groups["qual"].Value.StartsWith)) then fails <- true
            // (g++'s own `builtin_` functions carry two leading underscores)
            elif harmlessCalls.Contains id || id.StartsWith "BLADE_" || id.TrimStart('_').StartsWith "builtin_" then ()
            elif defined.Contains id then callees <- callees.Add id
            else fails <- true
        (fails, callees)

/// The bodies the text defines, by name: free functions at brace depth 0 and named lambdas anywhere.
let private definedBodies (masked: string) : (string * string) list =
    let bodies = ResizeArray<string * string>()
    let mutable depth = 0
    let mutable i = 0
    while i < masked.Length do
        (match masked[i] with
         | '{' ->
             if depth = 0 then
                 // `<type> name(<params>) {`: the identifier before the parameter list
                 let mutable j = i - 1
                 while j >= 0 && Char.IsWhiteSpace masked[j] do j <- j - 1
                 if j >= 0 && masked[j] = ')' then
                     let mutable level = 0
                     let mutable k = j
                     let mutable go = true
                     while go && k >= 0 do
                         if masked[k] = ')' then level <- level + 1
                         elif masked[k] = '(' then
                             level <- level - 1
                             if level = 0 then go <- false
                         if go then k <- k - 1
                     let mutable e = k - 1
                     while e >= 0 && Char.IsWhiteSpace masked[e] do e <- e - 1
                     let mutable s = e
                     while s >= 0 && (Char.IsLetterOrDigit masked[s] || masked[s] = '_') do s <- s - 1
                     match closing masked '{' '}' i with
                     | Some stop when e > s && k > 0 -> bodies.Add((masked.Substring(s + 1, e - s), masked.Substring(i, stop - i)))
                     | _ -> ()
             depth <- depth + 1
         | '}' -> depth <- depth - 1
         | _ -> ())
        i <- i + 1
    for m in lambdaNameRx.Matches masked do
        match closing masked '(' ')' (m.Index + m.Length - 1) with
        | Some afterParams ->
            (match masked.IndexOf('{', afterParams) with
             | -1 -> ()
             | brace ->
                 match closing masked '{' '}' brace with
                 | Some stop -> bodies.Add((m.Groups["id"].Value, masked.Substring(brace, stop - brace)))
                 | None -> ())
        | None -> ()
    List.ofSeq bodies

/// A test for "this body may fail", closed over the bodies the text defines (least fixpoint; two definitions of one
/// name are read together, since a call might reach either).
let private failureTest (masked: string) : string -> bool =
    let bodies = definedBodies masked
    let defined = bodies |> List.map fst |> Set.ofList
    let facts =
        bodies
        |> List.map (fun (n, b) -> (n, bodyFacts defined b))
        |> List.groupBy fst
        |> List.map (fun (n, fs) -> (n, (fs |> List.exists (fun (_, (f, _)) -> f), fs |> List.map (fun (_, (_, c)) -> c) |> Set.unionMany)))
    let rec grow (failing: Set<string>) =
        let next =
            facts |> List.choose (fun (n, (direct, callees)) -> if direct || not (Set.intersect callees failing).IsEmpty then Some n else None) |> Set.ofList
        if next.Count = failing.Count then failing else grow next
    let failing = grow Set.empty
    fun body ->
        let (direct, callees) = bodyFacts defined body
        direct || not (Set.intersect callees failing).IsEmpty

let private parallelRx = Regex(@"\bBLADE_OMP_PARALLEL\w*|#[ \t]*pragma[ \t]+omp[ \t]+parallel\b[^\n]*", RegexOptions.Compiled)

/// One replacement of `Length` characters at `At`.
type private TextEdit = { At: int; Length: int; Text: string }

/// Every parallel construct whose body may fail: `try` around the body in the worker, the first failure stored,
/// rethrown after the join, and later iterations skipped. The rest keep their text (a `try` or the skip test in an
/// inner loop would cost its vectorization). Two shapes that cannot be wrapped run on one thread instead, which every
/// licence permits: a body the shape test does not recognise, and a team with a barrier inside, which a failed worker
/// would never reach.
let captureWorkerFailures (text: string) : string =
    let masked = mask text
    if not (parallelRx.IsMatch masked) then text
    else
    let mayFail = failureTest masked
    let edits = ResizeArray<TextEdit>()
    for m in parallelRx.Matches masked do
        let isMacro = masked[m.Index] = 'B'
        // the construct's own text, its argument list included
        let headEnd =
            let e = m.Index + m.Length
            if isMacro && e < masked.Length && masked[e] = '(' then defaultArg (closing masked '(' ')' e) e else e
        let isRegion =
            if isMacro then m.Value = "BLADE_OMP_PARALLEL_NUM_THREADS"
            else not (Regex.IsMatch(m.Value, @"\bparallel[ \t]+for\b"))
        let serialize () =
            if isRegion && isMacro then edits.Add { At = m.Index; Length = headEnd - m.Index; Text = "BLADE_OMP_PARALLEL_NUM_THREADS(1)" }
            else edits.Add { At = m.Index; Length = headEnd - m.Index; Text = if isMacro then "" else "// (serial in a library build)" }
        let flag = $"__blade_tf{m.Index}"
        /// Wrap [bodyStart, bodyStop) (inside its braces) and close the holder after `stop`.
        let wrap (bodyStart: int) (bodyStop: int) (stop: int) =
            edits.Add { At = m.Index; Length = 0; Text = $"{{ blade_lib::TeamFailure {flag};\n" }
            edits.Add { At = bodyStart; Length = 0; Text = $" if (!{flag}.failed()) {{ try {{" }
            edits.Add { At = bodyStop; Length = 0; Text = $"}} catch (...) {{ {flag}.capture(); }} }} " }
            edits.Add { At = stop; Length = 0; Text = $"\n{flag}.rethrow(); }}" }
        if isRegion then
            let brace = skipSpace masked headEnd
            match (if brace < masked.Length && masked[brace] = '{' then closing masked '{' '}' brace else None) with
            | None -> serialize ()
            | Some stop ->
                let body = masked.Substring(brace, stop - brace)
                if mayFail body then
                    if Regex.IsMatch(body, @"#[ \t]*pragma[ \t]+omp[ \t]+(barrier|single|for|critical)\b") then serialize ()
                    else wrap (brace + 1) (stop - 1) stop
        else
            // The nest: `for (...) {`, one level per collapsed loop. What may stand between the construct and its
            // loop is another loop hint.
            let depth =
                let c = Regex.Match(masked.Substring(m.Index, headEnd - m.Index), @"COLLAPSE\((\d+)\)|collapse\((\d+)\)")
                if not c.Success then 1 else int (if c.Groups[1].Success then c.Groups[1].Value else c.Groups[2].Value)
            let rec innermost (level: int) (at: int) : (int * int) option =
                let at = skipSpace masked at
                let at =
                    let hint = Regex.Match(masked.Substring(at, min 200 (masked.Length - at)), @"^(BLADE_IVDEP|BLADE_\w*UNROLL\w*(\([^)]*\))?)\s*")
                    if hint.Success then at + hint.Length else at
                if not (String.CompareOrdinal(masked, at, "for", 0, 3) = 0) then None
                else
                    let paren = skipSpace masked (at + 3)
                    match (if paren < masked.Length && masked[paren] = '(' then closing masked '(' ')' paren else None) with
                    | None -> None
                    | Some afterHead ->
                        let brace = skipSpace masked afterHead
                        if brace >= masked.Length || masked[brace] <> '{' then None
                        elif level = 1 then closing masked '{' '}' brace |> Option.map (fun stop -> (brace, stop))
                        else innermost (level - 1) (brace + 1)
            match innermost 1 headEnd, innermost depth headEnd with
            | Some (_, outerStop), Some (brace, stop) ->
                if mayFail (masked.Substring(brace, stop - brace)) then
                    // No exception may be raised in a `simd` region, caught or not: the vector half goes.
                    if isMacro && m.Value.Contains "_SIMD" then
                        let spec = Regex.Match(text.Substring(m.Index, headEnd - m.Index), @"\((.*)\)$", RegexOptions.Singleline)
                        let plain = if spec.Success then $"#pragma omp parallel for reduction({spec.Groups[1].Value})\n" else "BLADE_OMP_PARALLEL_FOR"
                        edits.Add { At = m.Index; Length = headEnd - m.Index; Text = plain }
                    wrap (brace + 1) (stop - 1) outerStop
            | _ ->
                // Not the shape above: serial, unless the statement plainly cannot fail.
                let stop = match masked.IndexOf(';', headEnd) with | -1 -> masked.Length | k -> k
                if masked.IndexOf('{', headEnd, stop - headEnd) >= 0 || mayFail (masked.Substring(headEnd, stop - headEnd)) then serialize ()
    if edits.Count = 0 then text
    else
        // In text order; edits at one place keep the order they were made in, an insertion before a replacement.
        let sb = StringBuilder(text.Length + edits.Count * 64)
        let mutable at = 0
        for e in edits |> Seq.sortBy (fun e -> (e.At, e.Length)) do
            sb.Append(text, at, e.At - at).Append(e.Text) |> ignore
            at <- e.At + e.Length
        sb.Append(text, at, text.Length - at).ToString()

// ---- Exports ---------------------------------------------------------------------------------------------------

/// One axis of an array at the boundary. `Name`: the index type's name, else the extent's (None: neither).
type LibAxis = { Name: string option; Extent: int64 option; Symbol: string option }

/// A group of an array's axes: '.' one dense axis, 's' / 'a' / 'h' a compact class over `Rank` axes.
type LibGroup = { Rank: int; Kind: char; Axis: LibAxis }

type LibParam =
    { Name: string
      Elem: ElemType
      Cpp: string
      /// None: a scalar. One per dimension: a packed group's axis stands `Rank` times.
      Axes: LibAxis list option
      /// The groups those dimensions form ([] for a scalar); all '.' for a dense array.
      Groups: LibGroup list
      IsMut: bool
      /// An index value (or an array of them): the axis it points into.
      IndexOf: LibAxis option }

type LibResult =
    | LibUnit
    | LibScalar of ElemType
    | LibArray of ElemType * LibGroup list
    | LibTuple of LibResult list

type LibExport = { Function: IRFuncDef; Symbol: string; Params: LibParam list; Result: LibResult }

/// What an axis can say at the boundary: its nominal name, a literal extent, or a symbolic one with a name. Any other
/// extent (`Idx<n + 1>`) is a relation between arguments the entry point could not check: refused.
let private axisOf (ix: IRIndexType) : Result<LibAxis, string> =
    let tag = match ix.Tag with Some t when not (t.StartsWith "__") -> Some t | _ -> None
    match ix.Extent with
    | IRLit (IRLitInt n) -> Ok { Name = tag; Extent = Some n; Symbol = None }
    | IRParam (n, _, _) when n <> "?" && not (n.StartsWith "__") -> Ok { Name = (match tag with Some _ -> tag | None -> Some n); Extent = None; Symbol = Some n }
    | _ -> Error "an axis whose extent is neither a number nor one name (`Idx<n + 1>`)"

let private sequence (xs: Result<'a, string> list) : Result<'a list, string> =
    List.foldBack (fun x acc -> match x, acc with | Ok v, Ok vs -> Ok (v :: vs) | Error e, _ -> Error e | _, Error e -> Error e) xs (Ok [])

/// A scalar element type under its units and index tag.
let rec private elemOf (ty: IRType) : Result<ElemType * IdxRef option, string> =
    Blade.StackGuard.check "library exports" Blade.Ast.noSpan
    match ty with
    | IRTScalar (ETInt32 | ETInt64 | ETFloat32 | ETFloat64 | ETComplex64 | ETComplex128 | ETBool as et) -> Ok (et, None)
    | IRTUnitAnnotated (inner, _) -> elemOf inner
    | IRTIdxTagged (inner, IRefAny) -> elemOf inner
    | IRTIdxTagged (inner, tag) -> elemOf inner |> Result.map (fun (et, _) -> (et, Some tag))
    | other -> Error $"the type {Blade.IRPrint.ppIRType other}"

/// The class of one index type of an array at the boundary (`LibGroup.Kind`); None: a layout that does not cross.
let private kindOf (ix: IRIndexType) : char option =
    match ix.IxKind, ix.Symmetry with
    | IxKPlain, SymNone when ix.Rank = 1 -> Some '.'
    | IxKPlain, SymSymmetric -> Some 's'
    | IxKPlain, SymAntisymmetric -> Some 'a'
    | IxKPlain, SymHermitian when ix.Rank = 2 -> Some 'h'
    | _ -> None

let private isPacked (groups: LibGroup list) = groups |> List.exists (fun g -> g.Kind <> '.')

let private paramOf (types: IRTypeDef list) (allAxes: LibAxis list) (isMut: bool) (p: IRParam) : Result<LibParam, string> =
    let elem, groups =
        match p.Type with
        | ArrayElem arr ->
            let groups =
                if arr.IsVirtual then Error "a virtual array (a range)"
                elif (arr.IndexTypes |> List.sumBy _.Rank) > 16 then Error "an array of more than 16 axes"
                else
                    arr.IndexTypes |> List.map (fun ix ->
                        match kindOf ix with
                        | None -> Error $"the array type {Blade.IRPrint.ppIRType p.Type}: only dense, symmetric, antisymmetric and Hermitian axes cross the boundary today"
                        | Some kind -> axisOf ix |> Result.map (fun axis -> { Rank = ix.Rank; Kind = kind; Axis = axis }))
                    |> sequence
            (arr.ElemType, groups |> Result.map Some)
        | t -> (t, Ok None)
    match elemOf elem, groups with
    | Error e, _ | _, Error e -> Error $"parameter `{p.Name}`: {e}"
    | Ok (et, tag), Ok groups ->
        let axes = groups |> Option.map (List.collect (fun g -> List.replicate g.Rank g.Axis))
        let index =
            match tag with
            | None -> Ok None
            | Some (IRefAnon (_, IRLit (IRLitInt n))) -> Ok (Some { Name = None; Extent = Some n; Symbol = None })
            | Some (IRefNamed name) ->
                let declared =
                    types |> List.tryPick (function
                        | IRTDIndexType (n, ix) when n = name -> (match axisOf ix with Ok a when a.Extent.IsSome -> Some { a with Name = Some name } | _ -> None)
                        | _ -> None)
                (match declared, allAxes |> List.tryFind (fun a -> a.Name = Some name) with
                 | Some a, _ | None, Some a -> Ok (Some a)
                 | None, None -> Error $"parameter `{p.Name}` indexes `{name}`, and no array argument carries that axis, so its range cannot be checked")
            | Some _ -> Error $"parameter `{p.Name}` indexes an axis whose extent is not known here"
        index |> Result.map (fun index -> { Name = p.Name; Elem = et; Cpp = elemTypeToCpp elem; Axes = axes; Groups = defaultArg groups []; IsMut = isMut; IndexOf = index })

let rec private resultOf (ty: IRType) : Result<LibResult, string> =
    Blade.StackGuard.check "library exports" Blade.Ast.noSpan
    match ty with
    | IRTUnit -> Ok LibUnit
    | IRTComputation inner -> resultOf inner
    | IRTTuple parts -> parts |> List.map resultOf |> sequence |> Result.map LibTuple
    | ArrayElem arr ->
        if arr.IsVirtual then Error "a virtual array (a range); use `|> compute`"
        else
            let group (ix: IRIndexType) = match kindOf ix with Some k -> Ok k | None -> Error $"the array type {Blade.IRPrint.ppIRType ty}"
            match elemOf arr.ElemType, arr.IndexTypes |> List.map group |> sequence with
            | Error e, _ | _, Error e -> Error e
            | Ok (et, _), Ok kinds ->
                let groups =
                    List.map2 (fun (ix: IRIndexType) k ->
                        // a result's extents are read off the array, so an unnamed one is no reason to refuse
                        { Rank = ix.Rank; Kind = k; Axis = (match axisOf ix with Ok a -> a | Error _ -> { Name = None; Extent = None; Symbol = None }) })
                        arr.IndexTypes kinds
                if (groups |> List.sumBy _.Rank) > 16 then Error "an array of more than 16 axes" else Ok (LibArray (et, groups))
    | t -> elemOf t |> Result.map (fun (et, _) -> LibScalar et)

/// The names of the module values `f` reads, itself or through anything it calls: a library runs no module code, so
/// such a value would never be computed.
let private moduleValuesRead (modul: IRModule) : IRFuncDef -> string list =
    let functions = modul.Functions |> List.map (fun f -> (f.Id, f)) |> Map.ofList
    let bindings = modul.Bindings |> List.map (fun b -> (b.Id, b.Name)) |> Map.ofList
    let refs (f: IRFuncDef) =
        Set.unionMany (collectVarRefsIR f.Body
                       :: (f.Captures |> List.map _.Id |> Set.ofList)
                       :: (Blade.Optimize.embeddedExtentExprs f.Body |> List.map collectVarRefsIR))
    fun f ->
        let rec go (seen: Set<IRId>) (todo: IRId list) (read: Set<string>) =
            match todo with
            | [] -> Set.toList read
            | id :: rest when seen.Contains id -> go seen rest read
            | id :: rest ->
                let read = match bindings.TryFind id with Some n -> read.Add n | None -> read
                let next = match functions.TryFind id with Some g -> Set.toList (refs g) | None -> []
                go (seen.Add id) (next @ rest) read
        go Set.empty [ f.Id ] Set.empty

/// The declared functions of the entry module: not a lifted lambda, not a specialization of a generic one. Asked
/// BEFORE the C++ name table is installed: that one moves the `Name` of a function called `plus` or `apply`.
let private declared (entryFunctions: Set<IRId>) (modul: IRModule) : IRFuncDef list =
    modul.Functions |> List.filter (fun f -> entryFunctions.Contains f.Id && f.Name = f.SourceName && not (f.Name.StartsWith "__"))

/// Before a library is emitted: an exported function keeps the signature it declares. The one plan that changes a
/// function to suit the calls in the file is the row destination (OptimizeRowDest.fs: a recursion's step function
/// takes the row to write as an extra parameter); it goes for the exports and stays for the rest. Returns the
/// declared functions, for `planExports`.
let keepDeclaredSignatures (request: LibraryRequest) (entryFunctions: Set<IRId>) (modul: IRModule) : Set<IRId> =
    let exported = declared entryFunctions modul |> List.filter (fun f -> match request.Exports with Some names -> List.contains f.SourceName names | None -> true) |> List.map _.Id |> Set.ofList
    Blade.OptimizePlans.updatePlans (fun plans -> { plans with RowDest = plans.RowDest |> Map.filter (fun callee _ -> not (exported.Contains callee)) })
    declared entryFunctions modul |> List.map _.Id |> Set.ofList

/// The functions of the entry module that can be called from outside, and the ones that cannot, each with why.
/// A name asked for by `--export` must be exportable (BL7001). `own`: the declared functions (`keepDeclaredSignatures`).
let planExports (request: LibraryRequest) (entryFunctions: Set<IRId>) (own: Set<IRId>) (modul: IRModule) : LibExport list * (string * string) list =
    let valuesRead = moduleValuesRead modul
    // One function per declared name: not a lifted lambda, not a specialization of a generic one.
    // `x: T^2` is generic in its axes (an extent of the compiler's own naming) even where the body settles its element
    // type: neither exported nor skipped, since the caller builds a concrete version.
    let anyAxes (f: IRFuncDef) =
        let own (ix: IRIndexType) = match ix.Extent with IRParam (n, _, _) -> n = "?" || n.StartsWith "__" | _ -> false
        f.Params |> List.exists (fun p -> match p.Type with ArrayElem arr -> List.exists own arr.IndexTypes | _ -> false)
    let candidates =
        modul.Functions |> List.filter (fun f -> entryFunctions.Contains f.Id && f.Captures.IsEmpty && f.HoistFrame.IsNone && not (f.Name.StartsWith "__") && not (anyAxes f))
    let judge (f: IRFuncDef) : Result<LibExport, string> =
        match valuesRead f with
        | v :: _ -> Error $"it reads the module value `{v}`, and a library runs no module-level code; pass it as an argument, or declare it `let static`"
        | [] ->
        let muts = MutParamTable.positions f.Id |> Set.ofList
        let axes =
            f.Params |> List.collect (fun p -> match p.Type with ArrayElem arr -> arr.IndexTypes |> List.choose (fun ix -> match axisOf ix with Ok a -> Some a | Error _ -> None) | _ -> [])
        let result = match f.RetType with IRTInfer _ -> inferExprType f.Body | t -> t
        match f.Params |> List.mapi (fun i p -> paramOf modul.Types axes (muts.Contains i) p) |> sequence, resultOf result with
        | Error e, _ -> Error e
        | _, Error e -> Error $"the result: {e}"
        | Ok ps, Ok _ when ps.Length > 64 -> Error "more than 64 parameters"
        | Ok ps, Ok r -> Ok { Function = f; Symbol = $"blade_fn_{f.SourceName}"; Params = ps; Result = r }
    let judged = candidates |> List.map (fun f -> (f.SourceName, f, judge f))
    match request.Exports with
    | Some names ->
        let exports =
            names |> List.distinct |> List.map (fun name ->
                match judged |> List.filter (fun (n, f, _) -> n = name && own.Contains f.Id) with
                | (_, _, Ok e) :: _ -> e
                | (_, _, Error why) :: _ -> Blade.Failure.unsupported $"`{name}` cannot be exported: {why}"
                | [] when judged |> List.exists (fun (n, _, _) -> n = name) ->
                    Blade.Failure.unsupported $"`{name}` cannot be exported: its parameter types are generic; export a function with concrete types that calls it"
                | [] -> Blade.Failure.unsupported $"`{name}` cannot be exported: this file declares no function of that name with concrete parameter types")
        (exports, [])
    | None ->
        let own = judged |> List.filter (fun (_, f, _) -> own.Contains f.Id)
        let exports = own |> List.choose (fun (_, _, j) -> match j with Ok e -> Some e | Error _ -> None)
        let skipped = own |> List.choose (fun (n, _, j) -> match j with Error why -> Some (n, why) | Ok _ -> None)
        if exports.IsEmpty && not request.AllowNone then
            let why = match skipped with | (n, w) :: _ -> $" (`{n}`: {w})" | [] -> ""
            Blade.Failure.unsupported $"this file has no function a library can export: it needs concrete parameter types{why}"
        (exports, skipped)

let private cppString (s: string) = "\"" + s.Replace("\\", "\\\\").Replace("\"", "\\\"") + "\""

let private axisLabel (a: LibAxis) = defaultArg a.Name (match a.Extent with Some n -> $"Idx<{n}>" | None -> "unnamed")

/// The number of `out` slots a result fills.
let rec private resultSlots (r: LibResult) : int =
    Blade.StackGuard.check "library exports" Blade.Ast.noSpan
    match r with
    | LibUnit -> 0
    | LibScalar _ | LibArray _ -> 1
    | LibTuple parts -> parts |> List.sumBy resultSlots

/// The C entry point of one export: check the arguments, call, hand the results over.
let private entryPoint (e: LibExport) : string list =
    let ps = e.Params |> List.indexed
    /// `{ first axis, rank, 'class' }` of each group: blade_lib::Group.
    let groupTable (groups: LibGroup list) =
        let firsts = groups |> List.scan (fun at g -> at + g.Rank) 0
        List.zip (List.take groups.Length firsts) groups |> List.map (fun (f, g) -> $"{{ {f}, {g.Rank}, '{g.Kind}' }}") |> String.concat ", "
    let packedTables =
        ps |> List.choose (fun (i, p) ->
            if isPacked p.Groups then Some $"static constexpr blade_lib::Group {e.Symbol}_a{i}[] = {{ {groupTable p.Groups} }};" else None)
    let args =
        ps |> List.map (fun (i, p) ->
            match p.Axes with
            | Some axes when isPacked p.Groups -> $"        blade_lib::Packed<{p.Cpp}, {axes.Length}, {e.Symbol}_a{i}, {p.Groups.Length}> a{i}(in[{i}], {cppString p.Name});"
            | Some axes -> $"        blade_lib::Arg<{p.Cpp}, {axes.Length}> a{i}(in[{i}], {cppString p.Name});"
            | None -> $"        const {p.Cpp} a{i} = blade_lib::scalar<{p.Cpp}>(in[{i}], {cppString p.Name});")
    let axes = ps |> List.collect (fun (i, p) -> defaultArg p.Axes [] |> List.mapi (fun d a -> (i, p, d, a)))
    let compiledExtents =
        axes |> List.choose (fun (i, p, d, a) ->
            a.Extent |> Option.map (fun n -> $"        blade_lib::require_extent(in[{i}], {cppString p.Name}, {d}, {n}LL, {cppString (axisLabel a)});"))
    // One extent per name: axes that share the index type's name, and axes that share the extent's.
    let sameExtents =
        [ for key in [ (fun (a: LibAxis) -> a.Name); (fun a -> a.Symbol) ] do
            for (_, group) in axes |> List.filter (fun (_, _, _, a) -> (key a).IsSome) |> List.groupBy (fun (_, _, _, a) -> key a) do
                let (i0, p0, d0, a0) = List.head group
                for (i, p, d, _) in List.tail group do
                    yield $"        blade_lib::require_same(in[{i0}], {cppString p0.Name}, {d0}, in[{i}], {cppString p.Name}, {d}, {cppString (axisLabel a0)});" ]
        |> List.distinct
    let indices =
        ps |> List.choose (fun (i, p) ->
            p.IndexOf |> Option.map (fun ix ->
                let extent =
                    match ix.Extent with
                    | Some n -> $"{n}LL"
                    | None ->
                        match axes |> List.tryFind (fun (_, _, _, a) -> a.Name = ix.Name) with
                        | Some (k, _, d, _) -> $"in[{k}].extents[{d}]"
                        | None -> Blade.Failure.unreachable "library exports" $"the axis `{axisLabel ix}` left the parameter list"
                $"        blade_lib::require_index<{p.Cpp}>(in[{i}], {cppString p.Name}, {extent});"))
    let apart =
        [ for (i, p) in ps do
            if p.IsMut then
                for (j, q) in ps do
                    if q.Axes.IsSome && i <> j && (not q.IsMut || i < j) then
                        yield $"        blade_lib::require_apart(in[{i}], {cppString p.Name}, in[{j}], {cppString q.Name});" ]
    let actuals = ps |> List.map (fun (i, p) -> if p.Axes.IsSome then $"a{i}.array" else $"a{i}") |> String.concat ", "
    // `::`: a function named like one of the entry point's own locals (`r`, `a0`) is still the function.
    let call = $"::{sanitizeCppName e.Function.Name}({actuals})"
    let mutMask = ps |> List.sumBy (fun (i, p) -> if p.IsMut then 1UL <<< i else 0UL)
    /// B8: an axis of the result over an argument's index type has that argument's extent; a literal one, its own. An
    /// anonymous `Idx<n>` says less than it seems: a callee's own `n` can stand in the deduced type.
    let nominal (a: LibAxis) = if a.Name = a.Symbol then None else a.Name
    let resultExtents (value: string) (groups: LibGroup list) =
        List.collect (fun g -> List.replicate g.Rank g.Axis) groups |> List.indexed |> List.choose (fun (d, a) ->
            let want =
                match a.Extent, nominal a with
                | Some n, _ -> Some $"{n}LL"
                | None, None -> None
                | None, name -> axes |> List.tryPick (fun (i, _, k, b) -> if nominal b = name then Some $"in[{i}].extents[{k}]" else None)
            want |> Option.map (fun want -> $"        blade_lib::require_result({value}.extents[{d}], {want}, {d}, {cppString (axisLabel a)});"))
    let mutable slot = 0
    let rec put (value: string) (r: LibResult) : string list =
        Blade.StackGuard.check "library exports" Blade.Ast.noSpan
        let next () = let k = slot in slot <- slot + 1; k
        match r with
        | LibUnit -> []
        | LibScalar _ -> [ $"        results.put_scalar(out[{next ()}], {value});" ]
        | LibArray (_, groups) ->
            let k = next ()
            resultExtents value groups
            @ [ $"        {{ static const blade_lib::Group groups[] = {{ {groupTable groups} }}; results.put(out[{k}], {value}, groups, {groups.Length}); }}" ]
        | LibTuple parts -> parts |> List.mapi (fun i p -> put $"std::get<{i}>({value})" p) |> List.concat
    let puts = put "r" e.Result
    packedTables @
    [ $"// {e.Function.SourceName}"
      $"BLADE_EXPORT int32_t {e.Symbol}(const blade_array* in, blade_array* out) {{"
      "    (void)in; (void)out;"
      "    return blade_lib::call([&]() {" ]
    @ args @ compiledExtents @ sameExtents @ indices @ apart
    @ (if puts.IsEmpty then [ $"        {call};" ]
       else [ $"        blade_lib::Results results(in, {ps.Length}, {mutMask}ULL);"; $"        auto r = {call};" ] @ puts)
    @ [ "    });"; "}"; "" ]

let entryPoints (exports: LibExport list) : string list = "" :: (exports |> List.collect entryPoint)

// ---- The manifest ------------------------------------------------------------------------------------------------

let private dtypeName (et: ElemType) : string =
    match et with
    | ETInt32 -> "int32" | ETInt64 -> "int64" | ETFloat32 -> "float32" | ETFloat64 -> "float64"
    | ETComplex64 -> "complex64" | ETComplex128 -> "complex128" | ETBool -> "bool"
    | ETUnit | ETString -> Blade.Failure.unreachable "library manifest" "an element type `elemOf` refuses"

let private json (s: string) = Blade.Effects.Decisions.jsonString s
let private jsonList (xs: string list) = "[" + String.concat ", " xs + "]"
let private jsonAxis (a: LibAxis) =
    let name = match a.Name with Some n -> json n | None -> "null"
    let extent = match a.Extent with Some n -> string n | None -> "null"
    $"{{\"name\": {name}, \"extent\": {extent}}}"

let private jsonGroups (groups: LibGroup list) =
    let cls (k: char) = match k with 's' -> "symmetric" | 'a' -> "antisymmetric" | 'h' -> "hermitian" | _ -> "dense"
    groups |> List.map (fun g -> $"{{\"rank\": {g.Rank}, \"class\": {json (cls g.Kind)}, \"axis\": {jsonAxis g.Axis}}}") |> jsonList

let rec private jsonResult (r: LibResult) : string =
    Blade.StackGuard.check "library manifest" Blade.Ast.noSpan
    match r with
    | LibUnit -> "{\"kind\": \"none\"}"
    | LibScalar et -> $"{{\"kind\": \"scalar\", \"dtype\": {json (dtypeName et)}}}"
    | LibArray (et, groups) ->
        $"{{\"kind\": \"array\", \"dtype\": {json (dtypeName et)}, \"rank\": {groups |> List.sumBy _.Rank}, \"groups\": {jsonGroups groups}}}"
    | LibTuple parts -> $"{{\"kind\": \"tuple\", \"items\": {jsonList (parts |> List.map jsonResult)}}}"

/// The library's description for its caller, one JSON object.
let manifest (exports: LibExport list) (skipped: (string * string) list) : string =
    let param (p: LibParam) =
        let axes = match p.Axes with Some axes -> jsonList (axes |> List.map jsonAxis) | None -> "null"
        let mutText = if p.IsMut then "true" else "false"
        let index = match p.IndexOf with Some a -> jsonAxis a | None -> "null"
        $"{{\"name\": {json p.Name}, \"dtype\": {json (dtypeName p.Elem)}, \"axes\": {axes}, \"groups\": {jsonGroups p.Groups}, \"mut\": {mutText}, \"index\": {index}}}"
    let fn (e: LibExport) =
        $"    {{\"name\": {json e.Function.SourceName}, \"symbol\": {json e.Symbol},\n     \"params\": {jsonList (e.Params |> List.map param)},\n     \"slots\": {resultSlots e.Result}, \"result\": {jsonResult e.Result}}}"
    let skip (n, why) = $"    {{\"name\": {json n}, \"reason\": {json why}}}"
    String.concat "\n"
        [ "{"
          "  \"abi\": 2,"
          $"  \"blade\": {json Blade.RunRecord.bladeVersion},"
          "  \"exports\": [" + (if exports.IsEmpty then "" else "\n" + String.concat ",\n" (exports |> List.map fn)) + "],"
          "  \"skipped\": [" + (if skipped.IsEmpty then "" else "\n" + String.concat ",\n" (skipped |> List.map skip)) + "]"
          "}" ]
