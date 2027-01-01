/// A Blade program emitted as a SHARED LIBRARY (`blade build-lib`; docs/plans/plan-python-interop.md section 6).
/// Three parts, all used only when `ProgramEmissionOptions.Library` is set, so an ordinary build's text is untouched:
///   - `captureWorkerFailures`: a failure in a library is a C++ exception (blade_library.hpp), and an exception may
///     not leave an OpenMP worker. Every parallel construct whose body may fail catches in the worker and rethrows
///     after the join.
///   - `moduleInit`: the module's own statements as one function that runs before the first call, for a library whose
///     exports read module values.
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
    [ "std::"; "nested_array_utilities::"; "orbit_wreath_utilities::"; "blade_fold::"; "blade_arith::"; "blade_libm::"; "blade_own::"; "blade_quiet::"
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

/// A vectorized loop of one thread, in each of its spellings (blade_portability.hpp): plain, with a reduction, with a
/// width, with the flag of the quiet checks. `BLADE_IVDEP_WIDE` is one too. An exception may not leave it either.
let private simdRx = Regex(@"\bBLADE_OMP_SIMD\w*|\bBLADE_IVDEP_WIDE\b", RegexOptions.Compiled)

/// A call of one of the runtime's folds over terms (blade_fold_lanes.hpp; `__jrows` is the row fold's alias), up to
/// the parenthesis that opens its arguments. Those folds evaluate their term functor inside vectorized loops.
let private termFoldRx = Regex(@"\b(?:blade_fold|__jrows)::[\w:<>, ]*\(", RegexOptions.Compiled)
let private termFunctorRx = Regex(@"\[&\]\s*\(", RegexOptions.Compiled)

/// One replacement of `Length` characters at `At`.
type private TextEdit = { At: int; Length: int; Text: string }

/// `text` with every edit made. Edits at one place keep the order they were made in, an insertion before a replacement.
let private applyEdits (text: string) (edits: ResizeArray<TextEdit>) : string =
    if edits.Count = 0 then text
    else
        let sb = StringBuilder(text.Length + edits.Count * 64)
        let mutable at = 0
        for e in edits |> Seq.sortBy (fun e -> (e.At, e.Length)) do
            sb.Append(text, at, e.At - at).Append(e.Text) |> ignore
            at <- e.At + e.Length
        sb.Append(text, at, text.Length - at).ToString()

/// Every parallel construct whose body may fail: `try` around the body in the worker, the first failure stored,
/// rethrown after the join, and later iterations skipped. The rest keep their text (a `try` or the skip test in an
/// inner loop would cost its vectorization). Two shapes that cannot be wrapped run on one thread instead, which every
/// licence permits: a body the shape test does not recognise, and a team with a barrier inside, which a failed worker
/// would never reach. An exception may not leave a team of one either, so that one is wrapped too, and its barriers go.
/// (The one critical section the emitter writes, a memo slot's fill, holds its own failure: CodeGenState.memoGuarded.)
let captureWorkerFailures (text: string) : string =
    let masked = mask text
    if not (parallelRx.IsMatch masked || simdRx.IsMatch masked || termFoldRx.IsMatch masked) then text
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
            // (a region stays one: its body asks for its thread number, and may run inside another team)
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
                    let shared = Regex.Matches(body, @"#[ \t]*pragma[ \t]+omp[ \t]+(barrier|single|for)\b[^\n]*")
                    wrap (brace + 1) (stop - 1) stop
                    if shared.Count > 0 then
                        serialize ()
                        for s in shared do edits.Add { At = brace + s.Index; Length = s.Length; Text = "" }
        else
            // The nest: `for (...) {`, one level per collapsed loop. What may stand between the construct and its
            // loop is another loop hint.
            let depth =
                let c = Regex.Match(masked.Substring(m.Index, headEnd - m.Index), @"COLLAPSE\((\d+)\)|collapse\((\d+)\)")
                if not c.Success then 1 else int (if c.Groups[1].Success then c.Groups[1].Value else c.Groups[2].Value)
            let rec innermost (level: int) (at: int) : (int * int) option =
                let at = skipSpace masked at
                let at =
                    let hint = Regex.Match(masked.Substring(at, min 200 (masked.Length - at)), @"^(BLADE_IVDEP(_WIDE\([^)]*\))?|BLADE_\w*UNROLL\w*(\([^)]*\))?)\s*")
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
                    // (`BLADE_OMP_PARALLEL_FOR_WIDE(n)` is `parallel for simd` at a width)
                    if isMacro && (m.Value.Contains "_SIMD" || m.Value.EndsWith "_WIDE") then
                        let spec = Regex.Match(text.Substring(m.Index, headEnd - m.Index), @"\((.*)\)$", RegexOptions.Singleline)
                        let plain =
                            if m.Value.EndsWith "_REDUCTION" && spec.Success then $"#pragma omp parallel for reduction({spec.Groups[1].Value})\n"
                            else "BLADE_OMP_PARALLEL_FOR"
                        edits.Add { At = m.Index; Length = headEnd - m.Index; Text = plain }
                    wrap (brace + 1) (stop - 1) outerStop
            | _ ->
                // Not the shape above: serial, unless the statement plainly cannot fail.
                let stop = match masked.IndexOf(';', headEnd) with | -1 -> masked.Length | k -> k
                if masked.IndexOf('{', headEnd, stop - headEnd) >= 0 || mayFail (masked.Substring(headEnd, stop - headEnd)) then serialize ()
    // A `simd` loop whose body may fail is an ordinary loop (its licence permits the serial order too).
    for m in simdRx.Matches masked do
        let headEnd =
            let e = m.Index + m.Length
            if e < masked.Length && masked[e] = '(' then defaultArg (closing masked '(' ')' e) e else e
        let loop = skipSpace masked headEnd
        let stop =
            if String.CompareOrdinal(masked, loop, "for", 0, 3) <> 0 then None
            else
                closing masked '(' ')' (skipSpace masked (loop + 3))
                |> Option.bind (fun afterHead ->
                    let body = skipSpace masked afterHead
                    if body < masked.Length && masked[body] = '{' then closing masked '{' '}' body
                    else match masked.IndexOf(';', afterHead) with | -1 -> None | k -> Some k)
        let safe = match stop with Some stop -> not (mayFail (masked.Substring(loop, stop - loop))) | None -> false
        // (`GCC ivdep` is a promise about the loop's reads and writes, and an exception may leave such a loop)
        if not safe then edits.Add { At = m.Index; Length = headEnd - m.Index; Text = (if m.Value = "BLADE_IVDEP_WIDE" then "BLADE_IVDEP" else "") }
    // The runtime's folds over terms run their functor inside `omp simd` loops of their own. A functor that may fail
    // is handed over as `blade_fold::throwing(...)`, and the fold then takes the same chains without the pragma.
    for m in termFoldRx.Matches masked do
        let opens = m.Index + m.Length - 1
        match closing masked '(' ')' opens with
        | None -> ()
        | Some argsStop ->
            let mutable from = opens
            for f in termFunctorRx.Matches(masked.Substring(opens, argsStop - opens)) do
                let at = opens + f.Index
                // (a lambda inside a functor's body is part of that body)
                if at >= from then
                    match closing masked '(' ')' (at + f.Length - 1) with
                    | Some afterParams ->
                        (match masked.IndexOf('{', afterParams) with
                         | brace when brace >= 0 && brace < argsStop ->
                             (match closing masked '{' '}' brace with
                              | Some stop ->
                                  from <- stop
                                  if mayFail (masked.Substring(brace, stop - brace)) then
                                      edits.Add { At = at; Length = 0; Text = "blade_fold::throwing(" }
                                      edits.Add { At = stop; Length = 0; Text = ")" }
                              | None -> ())
                         | _ -> ())
                    | None -> ()
    applyEdits text edits

// ---- The module's own values -----------------------------------------------------------------------------------
//
// In a program a module value is a local of `main`, and a function that reads one is a closure in `main`. A library
// keeps that text: the module's statements become the body of one function, run before the first call. Its locals get
// `static` storage, so they and the closures over them outlive it, and the closures the entry points call are copied
// to namespace scope at its end.

type private Declaration =
    | NoDeclaration
    /// A local whose storage must be made permanent.
    | Local
    /// `static` already, or a type's own definition.
    | Permanent
    | UnknownForm

let private statementWords =
    Set.ofList [ "return"; "delete"; "throw"; "goto"; "new"; "else"; "case"; "default"; "break"; "continue"; "if"; "for"; "while"
                 "do"; "switch"; "try"; "catch"; "sizeof" ]

/// What the statement at `start` declares, read off its first tokens: a type, then a name, then `= ; [ { ( ,`.
let private declarationAt (masked: string) (start: int) : Declaration =
    let isWord (c: char) = Char.IsLetterOrDigit c || c = '_'
    let wordAt (i: int) =
        let mutable e = i
        while e < masked.Length && isWord masked[e] do e <- e + 1
        masked.Substring(i, e - i)
    let charAt (i: int) = if i < masked.Length then masked[i] else ';'
    /// Past `<...>`, brackets inside it included.
    let afterAngles (i: int) =
        if charAt i <> '<' then i
        else
            let mutable depth = 0
            let mutable j = i
            let mutable go = true
            while go && j < masked.Length do
                (match masked[j] with
                 | '<' -> depth <- depth + 1
                 | '>' -> depth <- depth - 1
                 | '(' -> j <- (match closing masked '(' ')' j with Some e -> e - 1 | None -> masked.Length)
                 | _ -> ())
                j <- j + 1
                if depth = 0 then go <- false
            j
    /// Past the qualified name (`std::map<K, V>::iterator`) that starts at `i`.
    let rec afterName (i: int) =
        let j = afterAngles (i + (wordAt i).Length)
        if charAt j = ':' && charAt (j + 1) = ':' && isWord (charAt (j + 2)) then afterName (j + 2) else j
    /// The declared name, past the pointer and reference marks of the type that ends at `i`.
    let rec declarator (isAuto: bool) (i: int) =
        let i = skipSpace masked i
        match charAt i with
        | '*' | '&' -> declarator isAuto (i + 1)
        | '[' when isAuto -> UnknownForm      // `auto [a, b] = ..`: no `static` form in C++17
        | c when isWord c && not (Char.IsDigit c) ->
            (match wordAt i with
             | "const" | "BLADE_RESTRICT" -> declarator isAuto (i + wordAt(i).Length)
             | w when statementWords.Contains w -> UnknownForm
             | w -> if "=;[{(,".Contains(charAt (skipSpace masked (i + w.Length))) then Local else UnknownForm)
        | _ -> NoDeclaration
    let rec typeAt (i: int) =
        let i = skipSpace masked i
        match wordAt i with
        | "" -> if charAt i = '[' && charAt (i + 1) = '[' then (match closing masked '[' ']' i with Some e -> typeAt e | None -> UnknownForm) else NoDeclaration
        | "static" | "using" | "typedef" | "extern" -> Permanent
        | "const" | "constexpr" | "volatile" | "typename" as w -> typeAt (i + w.Length)
        | "alignas" | "decltype" as w ->
            (match closing masked '(' ')' (skipSpace masked (i + w.Length)) with
             | Some e -> if w = "alignas" then typeAt e else declarator false e
             | None -> UnknownForm)
        | "struct" | "union" | "enum" as w ->
            let j = skipSpace masked (i + w.Length)
            let j = skipSpace masked (j + (wordAt j).Length)
            if charAt j <> '{' then declarator false j
            else
                match closing masked '{' '}' j with
                | Some e -> if charAt (skipSpace masked e) = ';' then Permanent else declarator false e
                | None -> UnknownForm
        | "unsigned" | "signed" | "long" | "short" as w ->
            let mutable j = i + w.Length
            while (match wordAt (skipSpace masked j) with "int" | "long" | "char" | "short" | "unsigned" -> true | _ -> false) do
                j <- skipSpace masked j
                j <- j + (wordAt j).Length
            declarator false j
        | w when statementWords.Contains w || Char.IsDigit w[0] -> NoDeclaration
        | w -> declarator (w = "auto") (afterName i)
    typeAt start

/// `text` (the statements of a function body) with the storage of every local declared at its top level made `static`.
/// A closure there names its variables instead of capturing them, so g++ rejects one that reads a local this missed.
/// Error: a statement whose form is not known (fail closed: a pointer to a dead local would be read by a later call).
let private withPermanentLocals (text: string) : Result<string, string> =
    let masked = mask text
    let edits = ResizeArray<TextEdit>()
    let mutable unknown : string option = None
    let wordRx = Regex(@"\G[A-Za-z_]\w*", RegexOptions.CultureInvariant)
    let past (closer: int option) = defaultArg closer masked.Length
    /// Past the statement at `i`; `top`: it stands at the body's own level.
    let rec statement (top: bool) (i: int) : int =
        Blade.StackGuard.check "library module values" Blade.Ast.noSpan
        let i = skipSpace masked i
        if i >= masked.Length then i
        else
        match masked[i] with
        | ';' -> i + 1
        | '{' -> past (closing masked '{' '}' i)
        | '#' ->
            let mutable e = i
            let lineEnd (from: int) = match masked.IndexOf('\n', from) with | -1 -> masked.Length | k -> k
            e <- lineEnd e
            while e < masked.Length && masked.Substring(i, e - i).TrimEnd().EndsWith '\\' do e <- lineEnd (e + 1)
            e
        | _ ->
        let word = wordRx.Match(masked, i).Value
        let after = i + word.Length
        let afterParens () = past (closing masked '(' ')' (skipSpace masked after))
        match word with
        | "if" | "for" | "while" | "switch" | "catch" -> statement false (afterParens ())
        | "else" | "do" | "try" -> statement false after
        | w when w.StartsWith "BLADE_" && not (";=".Contains(masked[min (masked.Length - 1) (skipSpace masked (if after < masked.Length && masked[after] = '(' then afterParens () else after))])) ->
            // a loop hint or a parallel construct in front of its loop
            if after < masked.Length && masked[after] = '(' then afterParens () else after
        | _ ->
            let mutable e = i
            while e < masked.Length && masked[e] <> ';' do
                e <- (match masked[e] with
                      | '(' -> past (closing masked '(' ')' e)
                      | '[' -> past (closing masked '[' ']' e)
                      | '{' -> past (closing masked '{' '}' e)
                      | _ -> e + 1)
            if top then
                (match declarationAt masked i with
                 | NoDeclaration | Permanent -> ()
                 | Local -> edits.Add { At = i; Length = 0; Text = "static " }
                 | UnknownForm -> if unknown.IsNone then unknown <- Some (text.Substring(i, min 60 (e - i)).Split('\n')[0]))
                let mutable k = i
                while k < e do
                    if masked[k] = '{' then k <- past (closing masked '{' '}' k)
                    else
                        if String.CompareOrdinal(masked, k, "[&]", 0, 3) = 0 then edits.Add { At = k; Length = 3; Text = "[]" }
                        k <- k + 1
            min masked.Length (e + 1)
    let mutable at = 0
    while at < masked.Length do at <- statement true at
    match unknown with
    | Some what -> Error what
    | None -> Ok (applyEdits text edits)

/// Can these module statements be kept by a library? None, or why not.
let moduleProblem (modul: IRModule) (tilesUsed: bool) (statements: string list) : string option =
    if not modul.ProviderReads.IsEmpty || not modul.ProviderWrites.IsEmpty then
        Some "this file's module-level code reads or writes a data store at run time, which a library does not do; read it in Python and pass it as an argument"
    elif tilesUsed then Some "BLADE_TILE_CACHE is set, and a library keeps no tile cache; unset it"
    else
        match withPermanentLocals (String.concat "\n" statements) with
        | Ok _ -> None
        | Error what -> Some $"a library cannot keep a module value declared as `{what}`; pass it as an argument"

/// The function that computes the module's values, and the namespace-scope names of the closures (`closures`: C++ name,
/// declared type) the entry points call.
let moduleInit (closures: (string * string) list) (statements: string list) : string list =
    let body =
        match withPermanentLocals (String.concat "\n" statements) with
        | Ok text -> text
        | Error what -> Blade.Failure.unreachable "library module values" $"`{what}` passed the check of all the module's statements"
    (closures |> List.map (fun (name, ty) -> $"static {ty} {name};"))
    @ [ "// The module's own statements, run once before the first call (blade_library_entry.hpp, ready_module)."
        "static void __blade_module_run() {"
        body ]
    // (called, not named: a closure the module's own code only calls stays one g++ can inline, CodeGen.settleCallables)
    @ (closures |> List.map (fun (name, _) -> $"    ::{name} = [](auto... args) {{ return {name}(args...); }};"))
    @ [ "}"
        "[[maybe_unused]] static const bool __blade_module_set = (blade_lib::module_statements = &__blade_module_run, true);" ]

/// A library prints nothing: every stream its text writes to is the silent one.
let silenced (text: string) : string =
    text.Replace("using std::cout;", "[[maybe_unused]] static std::ostream& cout = blade_lib::silent();").Replace("std::cout", "blade_lib::silent()")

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
      IndexOf: LibAxis option
      /// The unit of its values, as `unitOf` spells it.
      Unit: string option }

type LibResult =
    | LibUnit
    | LibScalar of ElemType * unit: string option
    | LibArray of ElemType * LibGroup list * unit: string option
    | LibTuple of LibResult list

type LibExport =
    { Function: IRFuncDef
      Symbol: string
      Params: LibParam list
      Result: LibResult
      /// The module values it reads, itself or through what it calls.
      ModuleValues: string list }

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

/// The unit a type carries, as text `Float64<...>` takes back: the checker's own rendering, and `1` for a value whose
/// units cancelled. None: the type says nothing about a unit, which is not a claim that the value has none.
let rec private unitOf (ty: IRType) : string option =
    Blade.StackGuard.check "library exports" Blade.Ast.noSpan
    match ty with
    | IRTUnitAnnotated (_, u) ->
        let n = unitNormalize u
        if u.Nominal.IsNone && Map.isEmpty n.Dims && scaleIsOne n.Scale then Some "1" else Some (ppUnitSigType u)
    | IRTIdxTagged (inner, _) -> unitOf inner
    | _ -> None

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
        index |> Result.map (fun index -> { Name = p.Name; Elem = et; Cpp = elemTypeToCpp elem; Axes = axes; Groups = defaultArg groups []; IsMut = isMut; IndexOf = index; Unit = unitOf elem })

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
                if (groups |> List.sumBy _.Rank) > 16 then Error "an array of more than 16 axes" else Ok (LibArray (et, groups, unitOf arr.ElemType))
    | t -> elemOf t |> Result.map (fun (et, _) -> LibScalar (et, unitOf t))

/// `r` with an axis that carries only its extent's name given the index type's: `gram(x, x)` over `type S = Idx<n>` is
/// `SymIdx<2, n>`, and when S is the one parameter axis of extent `n`, that is S.
let rec private withIndexTypeNames (parameterAxes: LibAxis list) (r: LibResult) : LibResult =
    Blade.StackGuard.check "library exports" Blade.Ast.noSpan
    let named (a: LibAxis) =
        if a.Symbol.IsNone || a.Name <> a.Symbol then a
        else
            match parameterAxes |> List.filter (fun p -> p.Symbol = a.Symbol) |> List.map _.Name |> List.distinct with
            | [ name ] -> { a with Name = name }
            | _ -> a
    match r with
    | LibUnit | LibScalar _ -> r
    | LibArray (et, groups, unit) -> LibArray (et, groups |> List.map (fun g -> { g with Axis = named g.Axis }), unit)
    | LibTuple parts -> LibTuple (parts |> List.map (withIndexTypeNames parameterAxes))

/// The module values `f` names, itself or through anything it calls, and every function that reaches (`f` first). One
/// export that names one makes the library run the module's statements.
let private moduleReach (modul: IRModule) : IRFuncDef -> Set<IRId> * IRFuncDef list =
    let functions = modul.Functions |> List.map (fun f -> (f.Id, f)) |> Map.ofList
    let bindings = modul.Bindings |> List.map _.Id |> Set.ofList
    let refs (f: IRFuncDef) =
        Set.unionMany (collectVarRefsIR f.Body
                       :: (f.Captures |> List.map _.Id |> Set.ofList)
                       :: (Blade.Optimize.embeddedExtentExprs f.Body |> List.map collectVarRefsIR))
    fun f ->
        let rec go (seen: Set<IRId>) (todo: IRId list) (values: Set<IRId>) (reached: IRFuncDef list) =
            match todo with
            | [] -> (values, List.rev reached)
            | id :: rest when seen.Contains id -> go seen rest values reached
            | id :: rest ->
                let values = if bindings.Contains id then values.Add id else values
                match functions.TryFind id with
                | Some g -> go (seen.Add id) (Set.toList (refs g) @ rest) values (g :: reached)
                | None -> go (seen.Add id) rest values reached
        go Set.empty [ f.Id ] Set.empty []

/// Why an export that reads module values cannot be one, or None. A library computes them once and every call reads
/// that one copy, so an export may only read them; and it runs after the module's last statement.
let private moduleValueRefusal (modul: IRModule) (problem: string option) : IRFuncDef -> Set<IRId> * IRFuncDef list -> string option =
    // THE shared write analysis (OptimizeAnalysis), callbacks joined; the storage it cannot prove the function's own
    // counts as the module's.
    let facts = lazy (Blade.OptimizeAnalysis.scheduleFactsWith true [] modul)
    let bindings = modul.Bindings |> List.map (fun b -> (b.Id, b)) |> Map.ofList
    let nameOf (id: IRId) = bindings[id].Name
    let nodes (f: IRFuncDef) (visit: IRExpr -> unit) =
        for r in f.Body :: Blade.Optimize.embeddedExtentExprs f.Body do iterIRExpr visit r
    /// Could a write outside the function reach the module at all? Yes when it names a value that holds storage or
    /// code, or assigns a module name; a function that only reads the module's scalars writes them no other way.
    let mayReach (values: Set<IRId>) (reached: IRFuncDef list) : bool =
        values |> Set.exists (fun id -> not (Blade.Optimize.holdsNoStorage bindings[id].Type))
        || reached |> List.exists (fun g ->
            let mutable assigned = false
            nodes g (fun n -> match n with IRAssign (t, _) when not (Set.intersect (collectVarRefsIR t) values).IsEmpty -> assigned <- true | _ -> ())
            assigned)
    /// The module value a write in `reached` lands on, for the message: the root name of a written place, or of an
    /// argument handed to a parameter the callee writes, through the lets that lead to it.
    // WALKER: channel -- every node of a function, through iterIRExpr, and the functions it reaches by a module value's name; default () = "this node writes nothing", safe because it only words a refusal already decided
    let rec writtenIn (seen: Set<IRId>) (g: IRFuncDef) : string option =
        Blade.StackGuard.check "library exports" Blade.Ast.noSpan
        let lets = System.Collections.Generic.Dictionary<IRId, IRExpr>()
        nodes g (fun n -> match n with IRLet (id, v, _) -> lets[id] <- v | _ -> ())
        // WALKER: spine -- the root name of a place, through its subscripts, views and lets; default None = "no name to report", safe because it only words a refusal already decided
        let rec root (fuel: int) (e: IRExpr) =
            match e with
            | IRVar (id, _) when bindings.ContainsKey id -> Some (nameOf id)
            | IRVar (id, _) when fuel > 0 && lets.ContainsKey id -> root (fuel - 1) (lets[id])
            | IRIndex (b, _, _) | IRFieldAccess (b, _) | IRTupleProj (b, _, _) -> root fuel b
            | _ -> None
        let mutable hit = None
        nodes g (fun n ->
            let note (e: IRExpr) = if hit.IsNone then hit <- root 32 e
            match n with
            | IRAssign (target, _) -> note target
            | IRVar (id, _) when bindings.ContainsKey id ->
                // a module value that is a function (`let f = lambda ..`): what it writes
                (match facts.Value.Resolve n with
                 | Some c when hit.IsNone && not (seen.Contains c.Id) -> hit <- writtenIn (seen.Add c.Id) c
                 | _ -> ())
            | IRApp (h, args, _) ->
                (match facts.Value.Resolve h with
                 | Some c ->
                     for k in (Blade.Optimize.callableWriteSummaryWith facts.Value c).Params do
                         if k < args.Length then note args[k]
                 | None -> ())
            | _ -> ())
        hit
    let writtenValue (reached: IRFuncDef list) : string option = reached |> List.tryPick (fun g -> writtenIn (Set.singleton g.Id) g)
    fun f (values, reached) ->
        match Set.toList values, problem with
        | [], _ -> None
        | v :: _, Some why -> Some $"it reads the module value `{nameOf v}`, and {why}"
        | v :: _, None ->
            let stale =
                match (Blade.OptimizePlans.plans ()).BorrowFacts with
                | Some b when b.Judged ->
                    if not (b.Callables.Contains f.Id) then Some v
                    else Set.intersect b.StaleAtEnd (Map.tryFind f.Id b.Mentions |> Option.defaultValue Set.empty) |> Set.toList |> List.tryHead
                | _ -> None
            match stale with
            | Some d ->
                let d = match bindings.TryFind d with Some b -> b.Name | None -> nameOf v
                Some $"it reads the uncomputed module map `{d}`, and storage that `{d}` reads is written after its binding; bind it with `|> compute`"
            | None ->
                if not ((Blade.Optimize.callableWriteSummaryWith facts.Value f).External && mayReach values reached) then None
                else
                    match writtenValue reached with
                    | Some w -> Some $"it may write the module value `{w}`, and a library's module values are read-only once computed; take a copy (`let mut c = {w}`), or return the new value"
                    | None -> Some $"it reads the module value `{nameOf v}` and may write storage that is not proved its own, which could be the module's; write only arrays the function makes itself"

/// The declared functions of the entry module: not a lifted lambda, not a specialization of a generic one. Asked
/// BEFORE the C++ name table is installed: that one moves the `Name` of a function called `plus` or `apply`.
let private declared (entryFunctions: Set<IRId>) (modul: IRModule) : IRFuncDef list =
    modul.Functions |> List.filter (fun f -> entryFunctions.Contains f.Id && f.Name = f.SourceName && not (f.Name.StartsWith "__"))

/// Before a library is emitted: an exported function keeps the signature it declares. The one plan that changes a
/// function to suit the calls in the file is the row destination (OptimizeRowDest.fs: a recursion's step function
/// takes the row to write as an extra parameter). An export is a second place that names the function, and the plan
/// has a form for that: the function stays as declared, and the recursion calls a second body made for it
/// (`RowDestPlan.Second`). Returns the declared functions, for `planExports`.
let keepDeclaredSignatures (request: LibraryRequest) (entryFunctions: Set<IRId>) (modul: IRModule) : Set<IRId> =
    let exported = declared entryFunctions modul |> List.filter (fun f -> match request.Exports with Some names -> List.contains f.SourceName names | None -> true) |> List.map _.Id |> Set.ofList
    Blade.OptimizePlans.updatePlans (fun plans ->
        { plans with RowDest = plans.RowDest |> Map.map (fun _ p -> if exported.Contains p.Callee then { p with Second = true } else p) })
    declared entryFunctions modul |> List.map _.Id |> Set.ofList

/// The functions of the entry module that can be called from outside, and the ones that cannot, each with why.
/// A name asked for by `--export` must be exportable (BL7001). `own`: the declared functions (`keepDeclaredSignatures`).
/// `problem`: why the module's statements cannot run in a
/// library, if they cannot (moduleProblem).
let planExports (request: LibraryRequest) (entryFunctions: Set<IRId>) (own: Set<IRId>) (problem: string option) (modul: IRModule) : LibExport list * (string * string) list =
    let reachOf = moduleReach modul
    let nameOf = let names = modul.Bindings |> List.map (fun b -> (b.Id, b.Name)) |> Map.ofList in fun id -> names[id]
    let valueRefusal = moduleValueRefusal modul problem
    // One function per declared name: not a lifted lambda, not a specialization of a generic one.
    // `x: T^2` is generic in its axes (an extent of the compiler's own naming) even where the body settles its element
    // type: neither exported nor skipped, since the caller builds a concrete version.
    let anyAxes (f: IRFuncDef) =
        let own (ix: IRIndexType) = match ix.Extent with IRParam (n, _, _) -> n = "?" || n.StartsWith "__" | _ -> false
        f.Params |> List.exists (fun p -> match p.Type with ArrayElem arr -> List.exists own arr.IndexTypes | _ -> false)
    let candidates =
        modul.Functions |> List.filter (fun f -> entryFunctions.Contains f.Id && f.Captures.IsEmpty && f.HoistFrame.IsNone && not (f.Name.StartsWith "__") && not (anyAxes f))
    let judge (f: IRFuncDef) : Result<LibExport, string> =
        let reach = reachOf f
        match valueRefusal f reach with
        | Some why -> Error why
        | None ->
        let muts = MutParamTable.positions f.Id |> Set.ofList
        let axes =
            f.Params |> List.collect (fun p -> match p.Type with ArrayElem arr -> arr.IndexTypes |> List.choose (fun ix -> match axisOf ix with Ok a -> Some a | Error _ -> None) | _ -> [])
        let result = match f.RetType with IRTInfer _ -> inferExprType f.Body | t -> t
        match f.Params |> List.mapi (fun i p -> paramOf modul.Types axes (muts.Contains i) p) |> sequence, resultOf result with
        | Error e, _ -> Error e
        | _, Error e -> Error $"the result: {e}"
        | Ok ps, Ok _ when ps.Length > 64 -> Error "more than 64 parameters"
        | Ok ps, Ok r -> Ok { Function = f; Symbol = $"blade_fn_{f.SourceName}"; Params = ps; Result = withIndexTypeNames axes r; ModuleValues = fst reach |> Set.toList |> List.map nameOf |> List.sort }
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
    // A function that cannot say by a rule whose array it returns (Facts.HandsUp) gives the ones it made to a holder of its
    // caller's, a hidden last argument. The holder here frees what no result names; `leave` takes the results out of it once
    // `put` has them, and the ledger sweeps the lengths they were read with.
    let handsUp = not (Blade.CodeGenExprSupport.handUpParams e.Function.Id).IsEmpty
    let actuals =
        (ps |> List.map (fun (i, p) -> if p.Axes.IsSome then $"a{i}.array" else $"a{i}")) @ (if handsUp then [ "&holder" ] else [])
        |> String.concat ", "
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
        | LibArray (_, groups, _) ->
            let k = next ()
            resultExtents value groups
            @ [ $"        {{ static const blade_lib::Group groups[] = {{ {groupTable groups} }}; results.put(out[{k}], {value}, groups, {groups.Length}); }}" ]
        | LibTuple parts -> parts |> List.mapi (fun i p -> put $"std::get<{i}>({value})" p) |> List.concat
    let puts = put "r" e.Result
    let rec leaves (value: string) (r: LibResult) : string list =
        Blade.StackGuard.check "library exports" Blade.Ast.noSpan
        match r with
        | LibUnit | LibScalar _ -> []
        | LibArray _ -> [ $"        holder.leave({value});" ]
        | LibTuple parts -> parts |> List.mapi (fun i p -> leaves $"std::get<{i}>({value})" p) |> List.concat
    packedTables @
    [ $"// {e.Function.SourceName}"
      $"BLADE_EXPORT int32_t {e.Symbol}(const blade_array* in, blade_array* out) {{"
      "    (void)in; (void)out;"
      "    return blade_lib::call([&]() {" ]
    @ args @ compiledExtents @ sameExtents @ indices @ apart
    @ (if handsUp then [ "        nested_array_utilities::frame_pools holder;" ] else [])
    @ (if puts.IsEmpty then [ $"        {call};" ]
       else [ $"        blade_lib::Results results(in, {ps.Length}, {mutMask}ULL);"; $"        auto r = {call};" ] @ puts @ (if handsUp then leaves "r" e.Result else []))
    @ [ "    });"; "}"; "" ]

let entryPoints (exports: LibExport list) : string list = "" :: (exports |> List.collect entryPoint)

// ---- The manifest ------------------------------------------------------------------------------------------------

let private dtypeName (et: ElemType) : string =
    match et with
    | ETInt32 -> "int32" | ETInt64 -> "int64" | ETFloat32 -> "float32" | ETFloat64 -> "float64"
    | ETComplex64 -> "complex64" | ETComplex128 -> "complex128" | ETBool -> "bool"
    | ETUnit | ETString | ETNat32 | ETNat64 -> Blade.Failure.unreachable "library manifest" "an element type `elemOf` refuses"

let private json (s: string) = Blade.Effects.Decisions.jsonString s
let private jsonList (xs: string list) = "[" + String.concat ", " xs + "]"
let private jsonAxis (a: LibAxis) =
    let name = match a.Name with Some n -> json n | None -> "null"
    let extent = match a.Extent with Some n -> string n | None -> "null"
    $"{{\"name\": {name}, \"extent\": {extent}}}"

let private jsonUnit (u: string option) = match u with Some u -> json u | None -> "null"
let private jsonGroups (groups: LibGroup list) =
    let cls (k: char) = match k with 's' -> "symmetric" | 'a' -> "antisymmetric" | 'h' -> "hermitian" | _ -> "dense"
    groups |> List.map (fun g -> $"{{\"rank\": {g.Rank}, \"class\": {json (cls g.Kind)}, \"axis\": {jsonAxis g.Axis}}}") |> jsonList

let rec private jsonResult (r: LibResult) : string =
    Blade.StackGuard.check "library manifest" Blade.Ast.noSpan
    match r with
    | LibUnit -> "{\"kind\": \"none\"}"
    | LibScalar (et, unit) -> $"{{\"kind\": \"scalar\", \"dtype\": {json (dtypeName et)}, \"unit\": {jsonUnit unit}}}"
    | LibArray (et, groups, unit) ->
        $"{{\"kind\": \"array\", \"dtype\": {json (dtypeName et)}, \"rank\": {groups |> List.sumBy _.Rank}, \"groups\": {jsonGroups groups}, \"unit\": {jsonUnit unit}}}"
    | LibTuple parts -> $"{{\"kind\": \"tuple\", \"items\": {jsonList (parts |> List.map jsonResult)}}}"

/// The library's description for its caller, one JSON object.
let manifest (exports: LibExport list) (skipped: (string * string) list) : string =
    let param (p: LibParam) =
        let axes = match p.Axes with Some axes -> jsonList (axes |> List.map jsonAxis) | None -> "null"
        let mutText = if p.IsMut then "true" else "false"
        let index = match p.IndexOf with Some a -> jsonAxis a | None -> "null"
        $"{{\"name\": {json p.Name}, \"dtype\": {json (dtypeName p.Elem)}, \"axes\": {axes}, \"groups\": {jsonGroups p.Groups}, \"mut\": {mutText}, \"index\": {index}, \"unit\": {jsonUnit p.Unit}}}"
    let fn (e: LibExport) =
        $"    {{\"name\": {json e.Function.SourceName}, \"symbol\": {json e.Symbol},\n     \"params\": {jsonList (e.Params |> List.map param)},\n     \"slots\": {resultSlots e.Result}, \"result\": {jsonResult e.Result},\n     \"module_values\": {jsonList (e.ModuleValues |> List.map json)}}}"
    let skip (n, why) = $"    {{\"name\": {json n}, \"reason\": {json why}}}"
    String.concat "\n"
        [ "{"
          "  \"abi\": 2,"
          $"  \"blade\": {json Blade.RunRecord.bladeVersion},"
          "  \"exports\": [" + (if exports.IsEmpty then "" else "\n" + String.concat ",\n" (exports |> List.map fn)) + "],"
          "  \"skipped\": [" + (if skipped.IsEmpty then "" else "\n" + String.concat ",\n" (skipped |> List.map skip)) + "]"
          "}" ]
