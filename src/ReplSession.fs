// ReplSession.fs: the REPL's eval-once engine, lifted out of `Cli.replLoop` so
// two front ends can drive the SAME session semantics -- the interactive REPL
// (prompts, typed echoes, `[snippet not kept]` on stderr) and `ide serve`'s
// notebook `eval` command (structured results over NDJSON).
//
// A session is a list of raw source snippets plus the top-level name each one
// defines. Every submission builds a CANDIDATE list: a declaration REPLACES
// the earlier definition of the same name in place (so later snippets see the
// rebind), a reassignment and a bare expression each append a hidden wrapper.
// The candidate is written to a temp `session.blade`, lowered ONCE
// (Interp.Repl.lowerSessionDiag) and run under the tree-walking interpreter,
// falling back to a g++ compile+run only where the interpreter falls short.
// A candidate the front end REJECTS is discarded and the session is untouched;
// the session is only replaced once its candidate ran to exit 0. That is the
// whole of "snippet not kept".
//
// The engine NEVER prints. Rejections come back as coded, spanned Diagnostics
// beside the SourceMap that renders them; runs come back as the raw streams
// plus the matched echo LINE, so every caller-visible string -- the prompts,
// the `[snippet not kept]` marker, the type-annotated echo -- stays in the
// front end that owns it. The one exception is a caller-supplied `notice`
// sink, which exists so the interactive REPL can still print "falling back to
// compiled evaluation" BEFORE the multi-second g++ build rather than after it.
//
// Compiles after Interp/Repl.fs (its lowering seam) and before IdeServe.fs
// (its second front end). Cli.fs, far later, installs the g++ lane by hand:
// `compileToExe` sits on top of Build.fs and cannot be reached from here.
module Blade.ReplSession

open System
open System.IO
open System.Text.RegularExpressions

// REPL display: type-annotated echoes. The compiled session prints raw `name
// = value` lines; the REPL joins those with an in-process parse+typecheck of
// the SAME source to display types:
//   - primitives inline:                  a = Int64: 5
//   - other types (arrays, tuples, functions) on the next line, tabbed:
//         v = [1, 2, 3]
//             Array<Int64, Idx<3>>
//   - functions echo their signature; abstract (type-variable) positions
//     render with source names (`T`, `T^2`), inference-bound positions render
//     the concrete type substituted in.
module ReplTypes =
    open Blade.Ast
    open Blade.Types
    open Blade.IR
    open Blade.IRPrint
    open Blade.TypedAst

    /// What the REPL knows about one top-level name.
    type Info =
        | RVal of IRType
        | RFunc of signature: string

    /// Render a function signature: `(Int64, T) -> T`. Concrete positions
    /// print concretely; abstract positions print their source type-variable
    /// names (fresh letters for inference-invented ones); recovery/naming
    /// live in Blade.Ide, shared with `ide check`'s hover types.
    let funcSig (src: FunctionDecl option) (tf: TypedFunctionDecl) : string =
        let seed =
            match src with
            | Some f when f.Params.Length = tf.Params.Length ->
                [ for (p, tp) in List.zip f.Params tf.Params do
                    match p.Type with
                    | Some ann -> yield! Blade.Ide.collectVarNames ann tp.Type
                    | None -> ()
                  match f.ReturnType with
                  | Some ann -> yield! Blade.Ide.collectVarNames ann tf.ReturnType
                  | None -> () ]
            | _ -> []
        let pp = Blade.Ide.abstractRenderer seed
        let ps = tf.Params |> List.map (fun p -> pp p.Type)
        $"""({(String.concat ", " ps)}) -> {(pp tf.ReturnType)}"""

    /// Build the top-level name -> display info map from an ALREADY-lowered
    /// session (the same front-end pass the interpreter runs, so it never
    /// lowers twice). Value bindings prefer the LOWERED types: HM calls
    /// monomorphize during lowering, so the typed AST can still carry T?n
    /// inference vars where the IR is concrete.
    let sessionInfoOf (lowered: Blade.Interp.Repl.LoweredSession) : Map<string, Info> =
        let prog = lowered.Prog
        let tp = lowered.Typed
        let srcFuncs =
            [ for m in prog.Modules do
                for ld in m.Decls do
                    match ld.Value with
                    | DeclFunction f -> yield (f.Name, f)
                    | _ -> () ]
            |> Map.ofList
        let irTypes =
            Map.ofList
                [ for m in lowered.Ir.Modules do
                    for b in m.Bindings do
                        yield (b.Name, b.Type) ]
        let valTy (name: string) (fallback: IRType) =
            match Map.tryFind name irTypes with
            | Some t -> t
            | None -> fallback
        let mutable acc = Map.empty
        for m in tp.Modules do
            for d in m.Decls do
                match d with
                | TDeclLet b | TDeclStatic b ->
                    // An inert deferred former lowers to a unit binding;
                    // its real (loop) type rides ErasedType.
                    let ty =
                        match b.ErasedType with
                        | Some t -> t
                        | None -> valTy b.Name b.Type
                    acc <- Map.add b.Name (RVal ty) acc
                    for (n, _, t) in b.SubBindings do
                        acc <- Map.add n (RVal (valTy n t)) acc
                // An arrow parameter's array instance (`walk__arrow1`) is its
                // origin's declaration, not a session name of its own.
                | TDeclFunction f when isArrayInstance f -> ()
                | TDeclFunction f ->
                    acc <- Map.add f.Name
                               (RFunc (funcSig (Map.tryFind f.Name srcFuncs) f)) acc
                | _ -> ()
        acc

    /// Parse + typecheck + lower session source (one pass) and return
    /// top-level name -> display info. Failures yield an empty map (values
    /// still print, just unannotated). Used for the bare-identifier "is this
    /// a session function?" probe; the candidate path reuses the
    /// interpreter's own LoweredSession via sessionInfoOf instead, so it never lowers twice.
    let sessionInfo (source: string) : Map<string, Info> =
        try
            match Blade.Interp.Repl.lowerSession None false source with
            | Error _ -> Map.empty
            | Ok lowered -> sessionInfoOf lowered
        with _ -> Map.empty

    /// Primitive = annotate inline ("Int64: 5"); everything else goes on the
    /// next line, tabbed.
    [<TailCall>]
    let rec isPrimitive (t: IRType) : bool =
        match t with
        | IRTScalar _ | IRTNat _ -> true
        | Tagged inner -> isPrimitive inner
        | _ -> false

    let private eqLineRe = Regex(@"^([A-Za-z_][A-Za-z0-9_]*) = (.*)$", RegexOptions.Compiled)

    /// Split a bracketed body at the commas sitting at nesting depth zero, so a
    /// row (`[1, 2]`), a complex or tuple cell (`(1, 0)`) or a struct cell
    /// (`P { a = 1, b = 2 }`) stays ONE part. Depth counts `[`, `(` and `{`
    /// alike; commas inside quotes are literal.
    let private splitTopLevelCommas (inner: string) : string list =
        let parts = ResizeArray<string>()
        let cur = System.Text.StringBuilder()
        let mutable depth = 0
        let mutable inQuotes = false
        for c in inner do
            if c = '"' then
                inQuotes <- not inQuotes
                cur.Append(c) |> ignore
            elif inQuotes then cur.Append(c) |> ignore
            else
                match c with
                | '[' | '(' | '{' -> depth <- depth + 1; cur.Append(c) |> ignore
                | ']' | ')' | '}' -> depth <- depth - 1; cur.Append(c) |> ignore
                | ',' when depth = 0 ->
                    parts.Add(cur.ToString())
                    cur.Clear() |> ignore
                | _ -> cur.Append(c) |> ignore
        if cur.Length > 0 then parts.Add(cur.ToString())
        parts |> List.ofSeq

    /// How many entries the REPL shows per bracket level before eliding.
    let private elideAfter = 5

    /// The REPL's display cap: at EVERY bracket level, show the first
    /// `elideAfter` entries and truncate the rest to `...`. DISPLAY ONLY --
    /// the program's own stdout is untouched (`blade run` prints every cell,
    /// which is what the corpus pins read). Text-level on purpose: works for
    /// any printed shape without re-deriving the value. Public because the
    /// notebook lane caps its `bindings[]` values by the same rule the
    /// interactive echo does -- one display policy, not two.
    let rec elideValue (s: string) : string =
        let t = s.Trim()
        if not (t.Length >= 2 && t.StartsWith "[" && t.EndsWith "]") then t
        else
            let inner = t.Substring(1, t.Length - 2).Trim()
            if inner = "" then "[]"
            else
                let parts = splitTopLevelCommas inner
                let kept = parts |> List.truncate elideAfter |> List.map elideValue
                let shown = if parts.Length > elideAfter then kept @ [ "..." ] else kept
                "[" + String.concat ", " shown + "]"

    /// Rewrite one raw output line for display. `transient` is the synthetic
    /// binding a bare REPL expression was wrapped in; its name is stripped so the value echoes alone.
    let annotate (info: Map<string, Info>) (transient: string option) (line: string) : string =
        let m = eqLineRe.Match line
        if not m.Success then line
        else
            let name = m.Groups[1].Value
            let value = elideValue m.Groups[2].Value
            let isTransient = (transient = Some name)
            match Map.tryFind name info with
            | Some (RVal t) ->
                let tyStr = Blade.Ide.abstractRenderer [] t
                if isPrimitive t then
                    if isTransient then $"{tyStr}: {value}"
                    else $"{name} = {tyStr}: {value}"
                else
                    if isTransient then $"{value}\n\t{tyStr}"
                    else $"{name} = {value}\n\t{tyStr}"
            | Some (RFunc _) -> line
            | None -> if isTransient then value else line

// Submission classification. These regexes decide the SHAPE of a submission
// (declaration / reassignment / bare expression) and name the binding it
// echoes. They live here rather than in either front end because both drive
// the same three candidate builders below, and a classification that drifted
// between the REPL and the notebook would be two languages, not one.

/// Top-level name a snippet (re)defines, for rebind replacement.
///
/// `Unit` is capitalised because the KEYWORD is (see Lexer.keywords) -- it is
/// the one declaration keyword that is not lower-case, and both this pattern
/// and `declRe` have to spell it the way the lexer does.
///
/// `rec` is a `let` modifier like `mut` and `static`: without it here a
/// recursive array bound its name as the literal string "rec", which is not a
/// name any rebind can match and not a binding any run output carries -- the
/// notebook echoed `rec` with an empty type and value.
///
/// `struct` (also `static struct`) and `interface` name what they declare the
/// same way `type` does. They were missing, so re-running a struct cell found
/// no name to supersede and APPENDED a second `struct P` -- which the checker
/// now refuses (BL2009) and which used to silently let the later one win.
let private bindingNameRe =
    Regex(@"^\s*(?:let\s+(?:mut\s+|static\s+|rec\s+)?|static\s+function\s+|function\s+|type\s+|Unit\s+|(?:static\s+)?struct\s+|interface\s+)([A-Za-z_][A-Za-z0-9_]*)")

/// `impl I for T { ... }` declares no name of its own; its rebind key is the
/// (interface, type) pair, spelled `impl I for T`, so re-running the cell
/// replaces the earlier implementation instead of adding a second one.
let private implKeyRe =
    Regex(@"^\s*impl\s+([A-Za-z_][A-Za-z0-9_]*)\s+for\s+([A-Za-z_][A-Za-z0-9_<>, ]*?)\s*\{")

/// A destructuring declaration: `let (a, b) = ...`, `let mut (x, _) = ...`,
/// nested parens allowed. Group 1 is the pattern text between the outer parens.
let private destructureNameRe =
    Regex(@"^\s*let\s+(?:mut\s+)?\(((?:[^()]|\([^()]*\))*)\)\s*=")

/// The first line that is neither blank nor a `//` comment: the line a
/// snippet's SHAPE is read from. Every textual probe in this module has to
/// look past a leading comment, because a declaration routinely sits under
/// one -- a `///` doc comment in a file, a prose banner in a notebook cell.
/// `classifyTarget` (below) is the same question asked for classification.
let firstSignificantLine (s: string) =
    s.Replace("\r\n", "\n").Split('\n')
    |> Array.tryFind (fun l ->
        let t = l.TrimStart()
        t <> "" && not (t.StartsWith "//"))
    |> Option.defaultValue ""

/// The name a snippet declares, read from its first significant line.
///
/// Reading it from the RAW snippet was a silent-wrong-answer bug: the regex is
/// anchored `^\s*`, and `\s` spans newlines, so a BLANK-led declaration matched
/// but a COMMENT-led one returned None. `spliceDeclaration` takes None to mean
/// "no name to supersede" and APPENDS -- so re-running a commented declaration
/// left the old binding standing and added the new one after any consumer that
/// had spliced in place, which then read the stale value. Nothing failed; the
/// answer was just wrong.
let bindingName (snippet: string) : string option =
    let line = firstSignificantLine snippet
    let m = bindingNameRe.Match line
    if m.Success then Some m.Groups[1].Value
    else
    let im = implKeyRe.Match line
    if im.Success then Some $"impl {im.Groups[1].Value} for {im.Groups[2].Value}"
    else
        // A destructuring `let (a, b) = ...` declares its LEAVES; its rebind
        // key is the leaf list, `(a,b)`, so re-running the cell supersedes the
        // earlier one in place like any other declaration -- and the key is
        // spelled exactly as TypeCheck names the binding, so the memo
        // invalidation below (`topLevelBindingNames`) drops it. Without this the
        // regex above found no name, the splice APPENDED a second binding of
        // the same leaves, and the interpreter's name-keyed session memo then
        // adopted the FIRST tuple's cached value for the new one -- the rebind
        // was silently a no-op (measured: `let (a, b) = pair(7.0)` echoed the
        // pair(1.5) values). Wildcards are dropped from the key; a nested
        // tuple pattern flattens, which is also how TypeCheck names the
        // binding (`_(a,b)`, see checkDecl).
        let d = destructureNameRe.Match line
        if d.Success then
            let leaves =
                d.Groups[1].Value.Split([| ','; '('; ')' |], System.StringSplitOptions.RemoveEmptyEntries)
                |> Array.map (_.Trim())
                |> Array.filter (fun x -> x <> "" && x <> "_")
            if leaves.Length = 0 then None else Some ("_(" + String.concat "," leaves + ")")
        else None

/// The names a MULTI-LINE submission declares at top level.
///
/// `bindingName` is anchored `^\s*`, so it happily matches an INDENTED `let` --
/// which is right for a `:paste` block of top-level declarations and wrong for
/// a function body. Running it over every line of
/// `function f(x) = { let n = ...; let m = ... }` harvested `n` and `m` as if
/// the submission had bound them: they rode out to the REPL echo and the
/// notebook's `bindings[]` as scoped names the user never bound, each with an
/// empty type and value (nothing top-level carries that name to read one from),
/// and the LAST of them became the echo target instead of the function.
///
/// Only a line that STARTS at nesting depth 0 can declare a top-level name.
/// Depth counts (), [] and {} outside double-quoted strings and `//` comments --
/// the same best-effort textual stance as the rest of this block (a brace in a
/// comment can still fool it; the cost is a missed echo, never a wrong binding).
let topLevelBindingNames (source: string) : string list =
    let advance (depth: int) (line: string) : int =
        let mutable d = depth
        let mutable inQuotes = false
        let mutable i = 0
        while i < line.Length do
            let c = line[i]
            if inQuotes then
                if c = '\\' then i <- i + 1
                elif c = '"' then inQuotes <- false
            elif c = '"' then inQuotes <- true
            elif c = '/' && i + 1 < line.Length && line[i + 1] = '/' then i <- line.Length
            elif c = '(' || c = '[' || c = '{' then d <- d + 1
            elif c = ')' || c = ']' || c = '}' then d <- d - 1
            i <- i + 1
        d
    let acc = ResizeArray<string>()
    let mutable depth = 0
    for line in source.Replace("\r\n", "\n").Split('\n') do
        if depth <= 0 then
            match bindingName line with
            | Some n ->
                acc.Add n
                // A destructuring line binds its LEAVES too, each a memo key
                // of its own (the interpreter publishes `a` and `b` beside
                // the parent `_(a,b)`); a rebind must drop all three.
                if n.StartsWith "_(" then
                    for leaf in n.Substring(2, n.Length - 3).Split(',') do acc.Add leaf
            | None -> ()
        depth <- advance depth line
    List.ofSeq acc

/// The generated main prints a "<name> completed in Xs" timing line whose
/// value changes every run -- exclude it from the output diff.
let isTimingLine (l: string) =
    Regex.IsMatch(l, @"completed in [0-9.eE+~-]+m?s\s*$")

/// A snippet is a declaration iff it opens with a declaration keyword;
/// anything else is a bare expression to evaluate and echo.
///
/// The alternation is CASE-SENSITIVE and must list each keyword exactly as
/// Lexer.keywords spells it: `Unit` is capitalised, and while it was spelled
/// `unit` here it never matched, so a `Unit d = ...` cell fell through to the
/// bare-expression lane and was wrapped in `let __cellN = `.
let declRe =
    Regex(@"^\s*(let|static|function|type|struct|interface|impl|Unit|import|from|module)\b")

let identRe = Regex(@"^[A-Za-z_][A-Za-z0-9_]*$")

/// Drop `//`-to-end-of-line and `/* ... */` comments, keeping everything else
/// (including line structure) so the result still lines up statement for
/// statement. Quote-aware, so a `//` inside a string literal survives.
let private stripComments (s: string) : string =
    let sb = System.Text.StringBuilder()
    let mutable i = 0
    let mutable inQuotes = false
    let mutable inBlock = false
    while i < s.Length do
        let c = s[i]
        if inBlock then
            if c = '*' && i + 1 < s.Length && s[i + 1] = '/' then
                inBlock <- false
                i <- i + 1
            elif c = '\n' then sb.Append c |> ignore
        elif inQuotes then
            sb.Append c |> ignore
            if c = '\\' && i + 1 < s.Length then
                sb.Append s[i + 1] |> ignore
                i <- i + 1
            elif c = '"' then inQuotes <- false
        elif c = '"' then
            inQuotes <- true
            sb.Append c |> ignore
        elif c = '/' && i + 1 < s.Length && s[i + 1] = '/' then
            while i < s.Length && s[i] <> '\n' do i <- i + 1
            if i < s.Length then sb.Append '\n' |> ignore
        elif c = '/' && i + 1 < s.Length && s[i + 1] = '*' then
            inBlock <- true
            i <- i + 1
        else sb.Append c |> ignore
        i <- i + 1
    sb.ToString()

/// The single identifier a submission (or one statement of one) consists of,
/// once comments and whitespace are set aside.
///
/// It matters because a bare identifier naming a session FUNCTION is echoed
/// from the declaration -- its name and the checker's rendering of its
/// signature, `(T^1, T^1) -> T^1` -- while everything else is wrapped in a
/// transient binding and reported anonymously. Matching `identRe` against the
/// RAW text answered "no" for `covariance // : Array<...>`, which is exactly
/// how the notebook writes it (quickstart-1 section 10), so the same function
/// rendered two different ways depending on whether a comment trailed it: the
/// commented spelling fell through to the wrapper and reported the WRAPPER's
/// raw IR type under no name at all (`{"name":"", "type":"Arrow<T, T -> T>"}`).
let bareIdentifier (s: string) : string option =
    let t = (stripComments s).Trim()
    if identRe.IsMatch t then Some t else None

/// Prepend `prefix` to the first SIGNIFICANT line of `text` -- the same line
/// `classifyTarget` classified on -- and report which row took it.
///
/// The row matters twice: a hidden wrapper on a comment line does not parse
/// (`let it = // note` swallows the expression on the line below, BL1999), and
/// the column shift a diagnostic needs to undo applies to that row alone.
/// Blank or comment-only text has no significant line and takes the prefix on
/// row 0, which is what the callers' own "nothing to wrap" guards expect.
let wrapAtSignificantLine (prefix: string) (text: string) : string * int =
    let lines = text.Replace("\r\n", "\n").Split('\n')
    let row =
        lines
        |> Array.tryFindIndex (fun l ->
            let t = l.TrimStart()
            t <> "" && not (t.StartsWith "//"))
        |> Option.defaultValue 0
    let wrapped = Array.copy lines
    wrapped[row] <- prefix + wrapped[row]
    (String.concat "\n" wrapped, row)

/// The variable a REASSIGNMENT writes: `x` of `x = e`, `x(i) = e`,
/// `x((0, 1)) = e`, `x.f = e`, `x += e`; None when `text` is no assignment.
/// Asked after `declRe`, so `let ...` stays a declaration.
///
/// The PARSER answers, on the text the hidden wrapper will make of it. A
/// pattern over the text missed the lvalues it did not list, and a missed one
/// runs as a bare expression, whose write leaves with it: `W((0, 1)) = 5` on a
/// sparse array was lost for every later cell that did not reuse the run
/// (G892), as was an index that is itself a call, `x(f(0)) = 5`.
let assignedRoot (text: string) : string option =
    let rec rootOf (e: Blade.Ast.Expr) =
        match e.Kind with
        | Blade.Ast.ExprKind.ExprVar n -> Some n
        | Blade.Ast.ExprKind.ExprQualified (n :: _) -> Some n
        | Blade.Ast.ExprKind.ExprApp (b, _) | Blade.Ast.ExprKind.ExprTupleIndex (b, _)
        | Blade.Ast.ExprKind.ExprField (b, _) | Blade.Ast.ExprKind.ExprTyped (b, _) -> rootOf b
        | _ -> None
    if not (text.Contains '=') then None
    else
        match Blade.Parser.parseProgram (fst (wrapAtSignificantLine "let __assign = " text)) with
        | Ok { Modules = [ { Decls = [ { Value = Blade.Ast.DeclLet b } ] } ] } ->
            (match b.Value.Kind with
             | Blade.Ast.ExprKind.ExprAssign (target, _) -> rootOf target
             | _ -> None)
        | _ -> None

/// A raw run-output line is `name = value`; grab the leading name so we can
/// single out just the one binding we mean to echo.
let outNameRe = Regex(@"^([A-Za-z_][A-Za-z0-9_]*) = ", RegexOptions.Compiled)

/// Every identifier-shaped token in a snippet -- the best-effort dependency
/// probe rebind placement uses (same textual stance as bindingName/declRe: a
/// name inside a comment or string can fool it; a false positive only ever
/// moves a rebind later than strictly necessary, never changes which names
/// it sees).
let private identTokensRe = Regex(@"[A-Za-z_][A-Za-z0-9_]*", RegexOptions.Compiled)

let private referencedNames (snippet: string) : Set<string> =
    identTokensRe.Matches snippet |> Seq.map _.Value |> Set.ofSeq

/// Classification looks at the first non-comment, non-blank line so a
/// doc-commented declaration isn't mistaken for a bare expression -- the same
/// line `bindingName` reads the declared name from, so the two can never
/// disagree about which line a snippet's shape lives on.
let classifyTarget (s: string) = firstSignificantLine s

// Splitting a submission into its top-level statements.
//
// `classifyTarget` above reads the FIRST significant line and gives the whole
// submission one shape. That is right for the interactive REPL, where a
// submission is a line (or a `:paste` block of declarations), and wrong for a
// notebook cell, where prose-driven cells routinely mix the two:
//
//     let t = b, c
//     t[0] + t[1]
//
// Classified as a declaration, that cell passes through whole and a
// declarations-only top-level grammar rejects its second line (BL1999
// "Expected declaration"); classified as an expression it would be wrapped and
// its first line would be the thing that failed. Neither shape fits, because
// the cell has TWO statements -- and the split is what lets each of them be a
// binding this cell can name, echo and later supersede on its own, which stays
// true however permissive the top-level grammar becomes. So the notebook lane
// splits first and classifies each piece.
//
// The split is the LEXER's, not a regex's: `tokenizeWithNewlines` already
// answers "is this newline a statement terminator" -- it drops newlines inside
// (), [] and {} and keeps the ones at depth 0 -- so brace, paren, string and
// comment nesting are handled by the same code the parser trusts. What the
// token filter cannot know is the handful of places the PARSER goes on to skip
// a depth-0 newline anyway: after a trailing `=`, `with` or `->`, and before a
// continuation line opening with `|`, `where`, `==`, `then`, `else`. Those are
// the two predicates below, and both are deliberately biased AGAINST splitting:
// merging two statements reproduces today's behaviour (the parse error the user
// already sees), while splitting one statement in half would invent a new one.
module private Segments =
    open Blade.Lexer

    /// Can this token be the LAST one of a top-level statement? A trailing
    /// operator, `=`, comma, `with` or `->` means the parser is mid-production
    /// and the newline after it is not a terminator.
    let canEnd (k: TokenKind) =
        match k with
        | TokInt _ | TokWideInt _ | TokFloat _ | TokString _ | TokChar _ | TokBool _ | TokIdent _ -> true
        | TokRParen | TokRBracket | TokRBrace | TokUnderscore -> true
        // `>` closes a type application (`Idx<4>`), and a nested one closes
        // with the `>>` the lexer produces for `Idx<Array<...>>`.
        | TokOp op when op.Length > 0 && op |> Seq.forall (fun c -> c = '>') -> true
        | TokKeyword (KwTrue | KwFalse | KwCompute | KwZero | KwVoid) -> true
        | _ -> false

    /// Can this token OPEN a top-level statement? Anything that only ever
    /// continues an expression -- an infix operator, a `|` match arm, a `where`
    /// clause on its own line -- says the previous line has not finished.
    let canStart (k: TokenKind) =
        match k with
        // `!` is prefix-only, so it CAN open a statement -- the parser's
        // continuation rule (ParserCore.isInfixContinuationOp) excludes it too.
        | TokOp "!" -> true
        | TokOp _ | TokNamedInfix _ -> false
        | TokComma | TokSemi | TokColon | TokColonColon | TokDot | TokDotDot -> false
        | TokPipe | TokAt | TokHash | TokQuestion -> false
        | TokRParen | TokRBracket | TokRBrace -> false
        | TokNewline | TokEOF | TokError _ -> false
        | TokKeyword (KwWhere | KwWith | KwThen | KwElse | KwAnd | KwIn | KwAs | KwLike) -> false
        | TokKeyword (KwRec | KwMut | KwComm | KwAntisymm | KwOmp | KwCuda | KwMpi | KwReynolds) -> false
        | _ -> true

    /// Does this text carry any CODE, or is it blank/comments only? Token-level
    /// so a `/* ... */` block counts as empty exactly as a `//` line does.
    let hasCode (text: string) =
        try
            Blade.Lexer.tokenize text
            |> List.exists (fun t ->
                match t.Kind with
                | TokNewline | TokEOF | TokError _ -> false
                | _ -> true)
        with _ -> text.Trim() <> ""

/// Split a submission into its top-level statements: `(1-based start line
/// within `source`, text)` per statement, in order, with blank lines trimmed
/// off each end and blank/comment-only pieces dropped. A leading `//` comment
/// stays attached to the statement BELOW it, the way a doc comment reads.
///
/// A lexer failure yields the whole submission as one statement, which is
/// exactly what the caller did before this existed: an unlexable cell has to
/// reach the compiler and earn its own diagnostic, not be mangled here.
let splitTopLevelStatements (source: string) : (int * string) list =
    let src = source.Replace("\r\n", "\n")
    let lines = src.Split('\n')
    let breaks =
        try
            let toks = Blade.Lexer.tokenizeWithNewlines src |> Array.ofList
            let acc = ResizeArray<int>()
            let mutable prev : Blade.Lexer.TokenKind option = None
            for i in 0 .. toks.Length - 1 do
                match toks[i].Kind with
                | Blade.Lexer.TokNewline ->
                    let next = if i + 1 < toks.Length then Some toks[i + 1].Kind else None
                    match prev, next with
                    | Some p, Some n when Segments.canEnd p && Segments.canStart n ->
                        // The newline token sits ON the line it terminates.
                        acc.Add toks[i].Line
                    | _ -> ()
                | Blade.Lexer.TokEOF -> ()
                | k -> prev <- Some k
            Set.ofSeq acc
        with _ -> Set.empty
    let raw = ResizeArray<int * string>()
    let cur = ResizeArray<string>()
    let mutable startLine = 1
    for i in 0 .. lines.Length - 1 do
        cur.Add lines[i]
        if Set.contains (i + 1) breaks then
            raw.Add (startLine, String.concat "\n" cur)
            cur.Clear()
            startLine <- i + 2
    if cur.Count > 0 then raw.Add (startLine, String.concat "\n" cur)
    [ for (sl, text) in raw do
        let ls = text.Split('\n')
        match ls |> Array.tryFindIndex (fun l -> l.Trim() <> "") with
        | None -> ()
        | Some first ->
            let last = ls |> Array.findIndexBack (fun l -> l.Trim() <> "")
            let body = ls[first .. last] |> String.concat "\n"
            if Segments.hasCode body then yield (sl + first, body) ]

// The evaluation lanes and their results.

/// Which evaluator produced a run's output.
type Lane =
    /// The tree-walking interpreter -- the common path, <100 ms.
    | LaneInterp
    /// A g++ compile+run of this ONE input, entered only when the interpreter
    /// cannot evaluate some node yet (125) or hit its own bug (70).
    | LaneGpp

/// Everything one candidate evaluation produced, with nothing rendered.
type CandidateRun =
    { ExitCode: int
      /// The session this candidate leaves when it ran to exit 0: its snippets
      /// without the bare expressions that only computed. A bare expression
      /// that WROTE to the session stays, as the reassignment it amounts to
      /// (formalism 10.2, "In a session").
      Committed: ResizeArray<string>
      Lane: Lane
      /// Wall time across lowering AND evaluation -- the number a notebook cell
      /// badge means by "how long did this take".
      ElapsedMs: int
      Stdout: string
      Stderr: string
      /// stdout split on newlines with the generated main's timing line dropped.
      Lines: string[]
      /// The RAW `name = value` line for the echo target, if the run printed
      /// one. Annotation is the caller's (ReplTypes.annotate).
      Echo: string option
      Info: Map<string, ReplTypes.Info>
      /// Typecheck warnings, drained structurally -- INTERP lane only. On the
      /// g++ lane the compile driver re-runs the front end and prints them
      /// itself, exactly as it always has, so surfacing them here too would
      /// double them.
      Warnings: Blade.Diagnostics.Diagnostic list
      /// For each display frame line in `Lines`, in order, the top-level
      /// binding that emitted it -- INTERP lane only, where the run brackets
      /// every binding (Blade.Display.Frame.bufferedOwners). None on the g++
      /// lane: a compiled program's frames reach stdout with nothing to say
      /// which statement wrote them.
      FrameOwners: string list option }

/// The verdict on one candidate. `CandidateRan` covers a NON-ZERO exit too: a
/// runtime panic is a real answer, and whether such a candidate is kept is the
/// caller's call, not the engine's.
type CandidateOutcome =
    /// A rejection of the program, structured plus the SourceMap that
    /// renders it rustc-style. `lane` is the one that refused: the front end
    /// counts as the interpreter's, a code generator's refusal is the compiled
    /// lane's (gap G994).
    | CandidateRejected of lane: Lane * Blade.Diagnostics.Diagnostic list * Blade.Diagnostics.SourceMap
    /// The g++ lane could not produce a result, for a reason that is not about
    /// the program: the message is already composed exactly as the REPL has
    /// always printed it.
    | CandidateFailed of string
    | CandidateRan of CandidateRun

// The structured result the notebook lane speaks.

/// One displayed value, with its concrete type and its ELIDED display value.
/// The notebook lane reports at most ONE entry: the cell's final statement,
/// when that statement is a bare expression -- under `Name = ""` (the
/// transient wrapper's name, stripped exactly as the interactive echo strips
/// it), or under the declaration's own name when the expression is a bare
/// identifier naming a session function (the signature echo). Declarations
/// and reassignments display nothing.
type Binding =
    { Name: string
      Type: string
      Value: string }

/// One top-level statement of a MIXED cell, once placed in a candidate: where
/// it landed, what hidden wrapper (if any) it carries, which line of the
/// submission it came from, the bindings it contributes to the cell's result,
/// and whether it survives the commit.
type MixedSlot =
    { Index: int
      Prefix: int
      PrefixRow: int
      SubLine: int
      /// (name to REPORT, name the session actually bound it under). They
      /// differ only for a bare expression, whose transient wrapper reports
      /// as "" exactly as the single-expression lane's does.
      Names: (string * string) list
      /// The identifier this statement consists of, when it is nothing but
      /// one (`bareIdentifier`). Carried so the report can prefer the
      /// DECLARATION's binding when that identifier turns out to name a
      /// function: only the run's own type map knows whether it does, and
      /// that map does not exist until after the run. `None` for every other
      /// statement shape.
      NamedIdent: string option
      /// A transient expression wrapper: run and echoed, never committed.
      Transient: bool }

/// A place a diagnostic refers to in ANOTHER cell of the session than the one
/// being evaluated (the diagnostic's `Related` parts, D14): what it is, which
/// submission holds it -- its 1-based ordinal among this session's submissions
/// since the last reset, and the label its eval request carried, if any -- and
/// where, in THAT submission's cell-local 1-based coordinates.
type EvalRelated =
    { Message: string
      Input: int
      Cell: string option
      Line: int
      Col: int
      EndLine: int
      EndCol: int }

/// A diagnostic in CELL-LOCAL 1-based coordinates (see `EvalResult`).
type EvalDiagnostic =
    { Severity: string
      Line: int
      Col: int
      EndLine: int
      EndCol: int
      Message: string
      /// BLxxxx code; "" = none.
      Code: string
      /// The parts of the diagnostic that lie in other cells (empty when it
      /// has none, which is every diagnostic but a cross-cell one).
      Related: EvalRelated list }

/// One submission's outcome, in the coordinate space of the SUBMISSION rather
/// than of the assembled session file.
type EvalResult =
    { /// The submission was ACCEPTED (parsed, typechecked, lowered and ran to
      /// exit 0). False is the wire form of "[snippet not kept]": the session
      /// is unchanged. Note that a bare expression is accepted without joining
      /// the session -- acceptance and membership are different questions.
      Kept: bool
      ExitCode: int
      Lane: Lane
      ElapsedMs: int
      /// What the PROGRAM wrote: the run's stdout minus the generated main's
      /// timing line and minus every `name = value` binding echo. The session
      /// re-prints all of its bindings on every input, so leaving them here
      /// would make each cell replay the whole notebook; the ones that matter
      /// are in `Bindings`.
      Stdout: string
      Stderr: string
      Bindings: Binding list
      Diagnostics: EvalDiagnostic list
      /// Display frames this submission produced, in emission order: the raw
      /// JSON text of each, exactly as it travelled on stdout
      /// (Blade.Display.Frame). `ide serve` writes them as the eval response's
      /// `display` array (docs/display-frames.md section 2); they are LIFTED OUT of
      /// `Stdout` above, so a client showing both never sees a frame twice.
      ///
      /// A session re-runs every accumulated snippet on each submission, so an
      /// earlier cell's frames reappear here. That is deliberate and is the
      /// contract in the spec's section 10: their generated `meta.id`s are stable
      /// across re-runs, so the panel merges equal ids into the plot it already
      /// has, and the notebook lane skips an already-seen id for cell outputs.
      Display: string list
      /// For each entry of `Display`, whether THIS submission's own statements
      /// emitted it (true) or an earlier cell's, run again as part of the
      /// session (false). It is what tells a client which plots belong under
      /// the cell it just ran without comparing ids or payloads: an id says
      /// which plot a frame is, not who drew it this time, and a generated id
      /// is an ordinal that two cells can share (a bare `plot.line(..)` cell
      /// never joins the session, so the next one takes the same number).
      ///
      /// None when the evaluator cannot attribute frames: the g++ lane, and
      /// any result with no frames. A client then falls back to what it did
      /// before this field existed.
      DisplayOwn: bool list option }

/// The compiled fallback lane: session source path -> working directory ->
/// (exit code, stdout, stderr), or why there is none. It never throws: an
/// exception out of the back end is a diagnostic of its failure.
/// Injected because `compileToExe` lives in Cli.fs on top of Build.fs, both of
/// which compile long after this file.
type CompiledLane = string -> string -> Result<int * string * string, Blade.Diagnostics.DriverFailure>

let mutable private compiledLane : CompiledLane option = None

/// Cli.fs calls this once at dispatch time. Until it does, a submission the
/// interpreter cannot evaluate reports the lane as unavailable rather than
/// pretending the snippet failed.
let installCompiledLane (f: CompiledLane) = compiledLane <- Some f

// Diagnostic remapping: session-file coordinates -> submission coordinates.

/// Where one piece of a submission sits inside the assembled session file --
/// everything the remap needs. `Prefix` is the characters a hidden wrapper
/// prepended (`let it = `), `PrefixRow` the row WITHIN the snippet that carries
/// them (0 except when a leading comment pushed the wrapper down), and
/// `SubLine` the 1-based line of the SUBMISSION this snippet's text starts on
/// -- 1 for a whole-submission placement whose `Trim()` ate nothing, and the
/// statement's own line for each piece of a split (mixed) cell.
///
/// Public because a front end that builds its own candidates (the interactive
/// REPL) hands its placements to `EvalCandidate`, which is how the session knows
/// which snippets are the CURRENT submission's.
type Placement =
    { Index: int
      Prefix: int
      PrefixRow: int
      SubLine: int }

/// Where a COMMITTED snippet came from (D14): which submission -- its 1-based
/// ordinal since the session's last reset, and the label its eval request
/// carried, if any -- and its placement inside that submission (`SubLine`,
/// `Prefix`, `PrefixRow`, as in `Placement`). It is what lets a diagnostic about
/// an EARLIER cell say which cell, and where in it.
type SnippetOrigin =
    { Input: int
      Cell: string option
      SubLine: int
      Prefix: int
      PrefixRow: int }

let private lineCount (s: string) =
    (s.Replace("\r\n", "\n").Split('\n')).Length

/// Snippets are assembled with `String.concat "\n\n"`, so each one costs its
/// own line count plus the single blank line separating it from the next.
let private startLineOf (candidate: ResizeArray<string>) (idx: int) =
    let mutable line = 1
    for j in 0 .. idx - 1 do
        line <- line + lineCount candidate[j] + 1
    line

let private severityText (s: Blade.Diagnostics.Severity) =
    match s with
    | Blade.Diagnostics.SevError -> "error"
    | Blade.Diagnostics.SevWarning -> "warning"
    | Blade.Diagnostics.SevNote -> "note"

/// Rebase one session-file diagnostic onto the submission.
///
/// A submission owns one placement per top-level statement it contributed (one
/// for all of it, until a mixed cell split it), and a diagnostic belongs to
/// whichever of them its line falls inside.
///
/// A rebind splices MID-session, so the compiler can perfectly well report
/// against a LATER snippet that the rebind just broke -- a position with no
/// meaning in this cell at all. Those clamp to 1:1 and say so in the message,
/// which is honest and keeps the client from squiggling an unrelated line. A
/// diagnostic with no span (a provider load that failed at lowering time)
/// clamps to 1:1 as well, but earns no prefix: it is not elsewhere, it is
/// nowhere.
/// Is this span in the assembled session file `file` (and not in a module the
/// session imports)? A span that names no file is the session's.
let private inSessionFile (file: string) (sp: Blade.Ast.Span) =
    match sp.File with
    | None -> true
    | Some f ->
        try String.Equals(Path.GetFullPath f, Path.GetFullPath file, StringComparison.OrdinalIgnoreCase)
        with _ -> f = file

/// The candidate index whose snippet holds session line `sl`, if any.
let private snippetAt (candidate: ResizeArray<string>) (sl: int) : int option =
    if sl <= 0 then None
    else
        let mutable start = 1
        let mutable found = None
        let mutable i = 0
        while found.IsNone && i < candidate.Count do
            let n = lineCount candidate[i]
            if sl >= start && sl <= start + n - 1 then found <- Some i
            start <- start + n + 1
            i <- i + 1
        found

/// A session-file span in the coordinates of the submission that holds it:
/// `start` is the snippet's first session line, and `prefix` / `prefixRow` /
/// `subLine` its placement inside that submission (Placement, SnippetOrigin).
let private localSpan (start: int) (prefix: int) (prefixRow: int) (subLine: int) (sp: Blade.Ast.Span) =
    // The wrapper's prefix sits on exactly one line of the snippet.
    let prefixLine = start + prefixRow
    let mapCol (l: int) (c: int) = if l = prefixLine then max 1 (c - prefix) else max 1 c
    let shift = start - subLine
    let line = max 1 (sp.StartLine - shift)
    let col = mapCol sp.StartLine sp.StartCol
    let endLine = max line (sp.EndLine - shift)
    let endCol = if sp.EndCol >= 1 then mapCol sp.EndLine sp.EndCol else col
    (line, col, endLine, max 1 endCol)

/// What a `Related` part says on the wire, by its role (Lowering.borrowRefusal's
/// roles; an unknown role says its subject).
let private relatedText (r: Blade.Diagnostics.Related) =
    match r.Role with
    | "borrower" -> $"`{r.Subject}` is bound here, uncomputed"
    | "write" -> $"{r.Subject} is written here"
    | "use" -> $"`{r.Subject}` is used here"
    | _ -> r.Subject

let private remapDiagnostic (candidate: ResizeArray<string>) (ps: Placement list)
                            (sessionFile: string) (originOf: int -> SnippetOrigin option)
                            (d: Blade.Diagnostics.Diagnostic) : EvalDiagnostic =
    let sev = severityText d.Severity
    let sl = d.Span.StartLine
    let owner =
        if sl <= 0 then None
        else
            ps |> List.tryFind (fun p ->
                p.Index >= 0 && p.Index < candidate.Count &&
                let start = startLineOf candidate p.Index
                sl >= start && sl <= start + lineCount candidate[p.Index] - 1)
    // The parts that lie in an EARLIER submission's snippet, in that
    // submission's own coordinates. A part in this submission is where the
    // diagnostic itself points (or beside it), so it needs no link.
    let related =
        d.Related |> List.choose (fun r ->
            match (if inSessionFile sessionFile r.Span then snippetAt candidate r.Span.StartLine else None) with
            | Some i when not (ps |> List.exists (fun p -> p.Index = i)) ->
                originOf i |> Option.map (fun o ->
                    let (line, col, endLine, endCol) =
                        localSpan (startLineOf candidate i) o.Prefix o.PrefixRow o.SubLine r.Span
                    { Message = relatedText r; Input = o.Input; Cell = o.Cell
                      Line = line; Col = col; EndLine = endLine; EndCol = endCol })
            | _ -> None)
    match owner with
    | None when sl <= 0 ->
        { Severity = sev; Line = 1; Col = 1; EndLine = 1; EndCol = 1
          Message = d.Message; Code = d.Code; Related = related }
    | None ->
        { Severity = sev; Line = 1; Col = 1; EndLine = 1; EndCol = 1
          Message = "elsewhere in session: " + d.Message; Code = d.Code; Related = related }
    | Some p ->
        let (line, col, endLine, endCol) =
            localSpan (startLineOf candidate p.Index) p.Prefix p.PrefixRow p.SubLine d.Span
        { Severity = sev; Line = line; Col = col
          EndLine = endLine; EndCol = endCol
          Message = d.Message; Code = d.Code; Related = related }

/// THE BORROW REFUSAL IN SESSION TERMS (D14, the owner's decision of
/// 2026-11-30: keep the refusal, with a session message). A session is judged
/// as one program -- exactly the file's rule, nothing about which sessions are
/// accepted changes here -- so a write to storage that an uncomputed value
/// still reads is refused even when the write, the binding and the later use
/// are in three different cells. The file wording then points at a line in a
/// cell the user is not looking at (gap G311), and its "after it" means a
/// position in a file the user never wrote.
///
/// When the refusal's parts (Lowering.borrowRefusal's `Related`: "borrower",
/// "write", "use") do NOT all lie in the current submission but at least one
/// does, the diagnostic is re-reported at the part the user can see -- the
/// write if it is here, else the use (an earlier cell wrote, this one reads:
/// G311's case), else the binding -- and worded by
/// Lowering.borrowSessionMessage, naming each other part's cell (its label and
/// line, or, with no label, its line's text). All in this submission (a write
/// and its borrower in one cell): the file wording, untouched. None in it (a
/// rebind elsewhere broke an older pair): untouched too, "elsewhere in session".
let private sessionBorrowForm (candidate: ResizeArray<string>) (current: Placement list)
                              (sessionFile: string) (originOf: int -> SnippetOrigin option) (noun: string)
                              (d: Blade.Diagnostics.Diagnostic) : Blade.Diagnostics.Diagnostic =
    let part role = d.Related |> List.tryFind (fun r -> r.Role = role)
    match d.Code, part "borrower", part "write", part "use" with
    | "BL4005", Some borrower, Some write, Some useR ->
        let placementOf i = current |> List.tryFind (fun p -> p.Index = i)
        let at (sp: Blade.Ast.Span) = if inSessionFile sessionFile sp then snippetAt candidate sp.StartLine else None
        let here (i: int option) = i |> Option.exists (fun i -> (placementOf i).IsSome)
        let (wI, bI, uI) = (at write.Span, at borrower.Span, at useR.Span)
        let useAtEnd = useR.Span.StartLine <= 0
        let allHere = here wI && here bI && (useAtEnd || here uI)
        let anyHere = here wI || here bI || here uI
        if allHere || not anyHere || bI.IsNone || wI.IsNone then d
        else
            let lines = (String.concat "\n\n" candidate).Replace("\r\n", "\n").Split('\n')
            // where an EARLIER snippet's span is, in its own cell
            let elsewhere (i: int) (sp: Blade.Ast.Span) =
                let start = startLineOf candidate i
                let o = originOf i
                let (prefix, prefixRow, subLine) =
                    match o with
                    | Some o -> (o.Prefix, o.PrefixRow, o.SubLine)
                    | None -> (0, 0, 1)
                let (line, _, _, _) = localSpan start prefix prefixRow subLine sp
                match o |> Option.bind _.Cell with
                | Some label -> $"in {noun} {label} (line {line})"
                | None ->
                    let text =
                        let raw = if sp.StartLine - 1 < lines.Length then lines[sp.StartLine - 1] else ""
                        let raw = if sp.StartLine = start + prefixRow && raw.Length >= prefix then raw.Substring prefix else raw
                        let t = raw.Trim()
                        if t.Length > 60 then t.Substring(0, 57) + "..." else t
                    $"in an earlier {noun} (line {line}: `{text}`)"
            let place (i: int option) (sp: Blade.Ast.Span) =
                match i with
                | Some i when (placementOf i).IsSome -> $"in this {noun}"
                | Some i -> elsewhere i sp
                | None -> $"in an earlier {noun}"
            let useText =
                if useAtEnd then
                    let article = if "aeiou".Contains(noun.Substring(0, 1)) then "an" else "a"
                    $"{article} {noun} of this session reads it at top level, so it stays in use to the session's end"
                elif here uI then $"this {noun} reads it"
                else $"it is read {place uI useR.Span}"
            let computeIn =
                if here bI then $"in this {noun}"
                else
                    match bI |> Option.bind originOf |> Option.bind _.Cell with
                    | Some label -> $"in {noun} {label}; run that {noun} again, then this one"
                    | None -> $"in that {noun}; run it again, then this one"
            let places : Blade.Lowering.BorrowSessionPlaces =
                { Write = place wI write.Span
                  Binding = place bI borrower.Span
                  Use = useText
                  ComputeIn = computeIn }
            let primary =
                if here wI then write.Span
                elif here uI then useR.Span
                else borrower.Span
            { d with
                Span = primary
                Message = Blade.Lowering.borrowSessionMessage write.Subject borrower.Subject places }
    | _ -> d

/// A failure with nothing to point at still has to SAY something. A front-end
/// rejection arrives as spanned diagnostics, but a runtime guard panic and a
/// toolchain failure arrive on stderr with no position at all -- and a client
/// that builds its error card from `Diagnostics.[0]` would show "rejected"
/// with no reason. Those become ONE error diagnostic; the text stays on
/// `Stderr` as well, for a client that shows both.
///
/// A RUNTIME PANIC is not positionless, though: both lanes print it as
/// `error[BLxxxx]: <message>` followed, when the guard carries a span, by
/// `  --> <file>:<line>` (blade_runtime.hpp's panic and the interpreter's
/// formatPanic, byte-identical). That is parsed: the diagnostic gets the CODE,
/// the bare message (it used to repeat the `error[BLxxxx]:` prefix inside a
/// card that already says "error"), and the session line remapped onto the
/// submission like any front-end diagnostic -- a panic raised while re-running
/// an EARLIER cell says "elsewhere in session". Anything else (a toolchain
/// failure) keeps the old 1:1, code-less, verbatim diagnostic.
let private panicHeadRe = System.Text.RegularExpressions.Regex(@"^\s*error\[(BL\d{4})\]:\s*(.*)$")
let private panicLocRe = System.Text.RegularExpressions.Regex(@"^\s*-->\s*.*:(\d+)\s*$")

let private ensureFailureDiagnostic (remap: Blade.Diagnostics.Diagnostic -> EvalDiagnostic) (r: EvalResult) : EvalResult =
    if r.Kept || r.Stderr.Trim() = "" then r
    elif r.Diagnostics |> List.exists (fun d -> d.Severity = "error") then r
    else
        let lines = r.Stderr.Replace("\r\n", "\n").Split('\n')
        let head =
            lines |> Array.tryPick (fun l ->
                let m = panicHeadRe.Match l
                if m.Success then Some (m.Groups[1].Value, m.Groups[2].Value.Trim()) else None)
        match head with
        | Some (code, msg) ->
            let line =
                lines |> Array.tryPick (fun l ->
                    let m = panicLocRe.Match l
                    match m.Success, System.Int32.TryParse m.Groups[1].Value with
                    | true, (true, n) when n > 0 -> Some n
                    | _ -> None)
            let span =
                match line with
                | Some n -> ({ StartLine = n; StartCol = 1; EndLine = n; EndCol = 0; File = None } : Blade.Ast.Span)
                | None -> Blade.Ast.noSpan
            let d : Blade.Diagnostics.Diagnostic =
                { Code = code; Severity = Blade.Diagnostics.SevError; Phase = Blade.Diagnostics.PhBackend
                  Span = span; Message = msg; Notes = []; Context = []; Related = [] }
            let mapped = remap d
            // The location line names the ASSEMBLED SESSION FILE: a temp path
            // the user never wrote, and a line counted from the top of every
            // cell the session holds. Say where it is in THEIR terms -- the
            // same remap the diagnostic just went through -- so the text and
            // the diagnostic cannot disagree, and no internal path leaks.
            let stderr =
                match line with
                | None -> r.Stderr
                | Some _ ->
                    let here =
                        if mapped.Message.StartsWith "elsewhere in session: "
                        then "  --> elsewhere in session (an earlier cell, re-run by this one)"
                        else $"  --> line {mapped.Line}"
                    lines
                    |> Array.map (fun l -> if panicLocRe.IsMatch l then here else l)
                    |> String.concat "\n"
            { r with Stderr = stderr; Diagnostics = mapped :: r.Diagnostics }
        | None ->
            { r with
                Diagnostics =
                    { Severity = "error"; Line = 1; Col = 1; EndLine = 1; EndCol = 1
                      Message = r.Stderr.Trim(); Code = ""; Related = [] } :: r.Diagnostics }

// The engine.

/// Splice a DECLARATION snippet into a candidate list: rebinding replaces the
/// earlier definition IN PLACE so later snippets referencing the name see the
/// update (duplicate lets are a C++ redeclaration error) -- except when the new
/// text references a name bound LATER in the session, where the rebind moves
/// just past its last dependency instead.
///
/// A rebind may reference a binding added AFTER it (split one cell into two,
/// then rebind the first: `let pairs = xloop <@> ...` where `xloop` joined the
/// session after `pairs` did). In place, that reference sits above its
/// definition in the flat session file and the candidate is rejected as
/// unbound -- so place the new text just after the LAST later snippet it
/// references. Only safe when no snippet in between references THIS name; if
/// one does, the dependency is genuinely circular in a flat file and in-place
/// (with its honest unbound/type error) stands.
///
/// Returns the index the snippet landed at AND how the operation moved the
/// indices that were already valid: a mixed cell places several statements one
/// after another and each splice can shift the ones before it.
let private spliceDeclaration (candidate: ResizeArray<string>) (text: string) : int * (int -> int) =
    match bindingName text with
    | Some name ->
        let idx = candidate.FindIndex(fun s -> bindingName s = Some name)
        if idx >= 0 then
            let refs = referencedNames text
            let lastDep =
                [ idx + 1 .. candidate.Count - 1 ]
                |> List.filter (fun j ->
                    match bindingName candidate[j] with
                    | Some n -> Set.contains n refs
                    | None -> false)
                |> List.tryLast
            match lastDep with
            | Some j when [ idx + 1 .. j ] |> List.forall (fun k ->
                              not (Set.contains name (referencedNames candidate[k]))) ->
                candidate.RemoveAt idx
                // The removal shifted everything after `idx` down one, so
                // inserting AT `j` lands immediately after the dependency.
                candidate.Insert(j, text)
                let fix k = if k = idx then j elif k > idx && k <= j then k - 1 else k
                (j, fix)
            | _ ->
                candidate[idx] <- text
                (idx, id)
        else
            candidate.Add text
            (candidate.Count - 1, id)
    | None ->
        candidate.Add text
        (candidate.Count - 1, id)

// Session directories and the processes that own them.
//
// A session's temp directory is removed by `Cleanup`, which only a process
// that EXITS CLEANLY gets to call. A killed one -- an editor that hard-stops a
// stuck eval, a host that dies -- leaves its directories behind for good, and
// they used to accumulate without bound (hundreds, on a machine that had only
// ever run notebooks). So each directory names its owner, and a starting
// `ide serve` removes the ones whose owner is gone.

/// Every session directory is `<temp>/blade-repl-<8 hex>`.
let sessionDirPrefix = "blade-repl-"

/// The marker a session directory carries: the id of the process that made it.
let ownerMarkerName = "owner.pid"

/// How old an UNMARKED directory must be before the sweep takes it. Those are
/// from binaries that predate the marker; nothing says whether their owner is
/// alive, so only age can -- and a day is longer than any eval.
let unmarkedMaxAge = TimeSpan.FromHours 24.0

/// Is a process with this id running? A recycled id answers yes for a
/// stranger, which errs on the side of keeping a directory.
let processIsAlive (pid: int) : bool =
    try
        use p = System.Diagnostics.Process.GetProcessById pid
        not p.HasExited
    with _ -> false

/// Remove the session directories under `root` that no live process owns:
/// marked ones whose owner is dead, and unmarked ones older than
/// `unmarkedMaxAge`. Returns how many were removed. Never throws -- a
/// directory that will not delete (a file still open) is simply left for the
/// next sweep. `isAlive` and `now` are parameters so the rule can be tested
/// without killing anything or waiting a day.
let sweepStaleSessionDirs (root: string) (isAlive: int -> bool) (now: DateTime) : int =
    let dirs =
        try Directory.GetDirectories(root, sessionDirPrefix + "*") with _ -> [||]
    let mutable removed = 0
    for dir in dirs do
        try
            let marker = Path.Combine(dir, ownerMarkerName)
            let stale =
                if File.Exists marker then
                    match Int32.TryParse((File.ReadAllText marker).Trim()) with
                    | true, pid -> not (isAlive pid)
                    // An unreadable marker says nothing; fall back to age.
                    | _ -> now - Directory.GetLastWriteTimeUtc dir > unmarkedMaxAge
                else
                    now - Directory.GetLastWriteTimeUtc dir > unmarkedMaxAge
            if stale then
                Directory.Delete(dir, true)
                removed <- removed + 1
        with _ -> ()
    removed

/// One accumulating REPL session: the snippet list, the temp directory its
/// assembled program is written to, and eval-once. Independent instances share
/// nothing, which is what lets `ide serve` hold one per notebook.
type ReplSession(runCwd: string) =
    let sessionDir =
        Path.Combine(Path.GetTempPath(), sessionDirPrefix + Guid.NewGuid().ToString("N").Substring(0, 8))
    do Directory.CreateDirectory sessionDir |> ignore
    // Name the owner, so a later sweep can tell this directory from a dead
    // process's (see sweepStaleSessionDirs). Best-effort: a session without
    // its marker still works, it is merely swept by age instead.
    do
        try File.WriteAllText(Path.Combine(sessionDir, ownerMarkerName), string Environment.ProcessId)
        with _ -> ()
    let srcPath = Path.Combine(sessionDir, "session.blade")
    let snippets = ResizeArray<string>()

    /// The snippet list of the last CLEANLY-INTERPRETED candidate, paired with
    /// the values that run left behind. This is the whole of the session cache:
    /// the next candidate may adopt those values only if its own snippet list
    /// STARTS WITH exactly this one (the prefix test in `EvalCandidate`), which
    /// is what makes the cached values the true end state of the new
    /// candidate's prefix.
    ///
    /// Keyed on the CANDIDATE that ran, which is the only list these values
    /// describe. A bare-expression or mixed cell drops its transient wrappers
    /// from the commit, so the NEXT candidate is not an extension of this list
    /// and recomputes -- one cold cell per such cell. That is deliberate: the
    /// alternative, trusting a prefix of the cached run, would mean adopting
    /// values that the dropped snippets could have mutated in place after the
    /// fact, and there is nothing here that could tell whether they did.
    let mutable memoSnippets : string[] = [||]
    let mutable memo = Blade.Interp.Run.emptyMemo
    /// Which positions of `memoSnippets` were TRANSIENT wrappers -- a bare
    /// expression's or a mixed cell's, run and never committed. The prefix
    /// test skips them: a mixed cell `[a; expr; b]` commits `[a; b]`, so the
    /// next candidate never lines up with the run's own list, and without
    /// this every binding after the mid-cell expression was dropped from the
    /// memo and recomputed (measured: a 25 s training cell re-ran under the
    /// plot cell after it).
    let mutable memoTransients : Set<int> = Set.empty
    /// The committed snippets of a session the interpreter did not finish
    /// within its step budget, and that the compiled lane then ran: while a
    /// candidate still opens with exactly these, it goes straight to the
    /// compiled lane. The interpreter would have to redo the same work from a
    /// cold start (a compiled run leaves no memo), spend the whole budget
    /// again and then be abandoned again, on every cell after the heavy one.
    /// Empty when no committed cell has been found heavy; dropped as soon as
    /// one of them is redefined, which is how a session comes back.
    let mutable heavySnippets : string[] = [||]
    /// Where each COMMITTED snippet came from (keyed by its text, which is
    /// unique within a session: declarations by name, wrappers by their fresh
    /// hidden names), the number of submissions since the last reset, the
    /// label the current one carries, and the current one's pieces as the
    /// last `EvalCandidate` placed them -- what `Commit` records.
    let origins = Collections.Generic.Dictionary<string, SnippetOrigin>()
    let mutable submissions = 0
    let mutable currentCell : string option = None
    let mutable lastCurrent : (string * Placement) list = []
    /// The origin of a candidate's snippet, when it is a committed one.
    let originOf (candidate: ResizeArray<string>) (i: int) : SnippetOrigin option =
        if i < 0 || i >= candidate.Count then None
        else
            match origins.TryGetValue candidate[i] with
            | true, o -> Some o
            | _ -> None
    /// Set by the caller immediately before `EvalCandidate`: the transient
    /// positions of the candidate about to run. Consumed (reset) by it.
    member val NextTransients : Set<int> = Set.empty with get, set

    /// Where a COMPILED session executable runs. The interpreter lane ignores
    /// it; the g++ lane needs it so relative data paths resolve where the user
    /// is, not in the session temp dir.
    member val RunCwd = runCwd with get, set

    member _.SessionDir = sessionDir
    member _.SourcePath = srcPath

    /// The accumulated snippets, in session order. Read-only by convention:
    /// the front ends use it for `:show` and the engine replaces it wholesale
    /// through `Commit`.
    member _.Snippets = snippets

    /// How a diagnostic about another submission names one: "cell" (the
    /// notebook's word, the default) or "input" (the interactive REPL's).
    member val Noun = "cell" with get, set

    /// Start a submission: every front end calls this once per thing the user
    /// submits, before building its candidate. `cell` is the label the front
    /// end shows for it (a notebook cell's, from the eval request), if any; a
    /// later diagnostic that points into this submission names it by that
    /// label, or else quotes the line.
    member _.BeginSubmission(cell: string option) =
        submissions <- submissions + 1
        currentCell <- cell
        lastCurrent <- []

    member _.Reset() =
        snippets.Clear()
        // The cache describes a session that no longer exists.
        memoSnippets <- [||]
        memoTransients <- Set.empty
        memo <- Blade.Interp.Run.emptyMemo
        heavySnippets <- [||]
        origins.Clear()
        submissions <- 0
        currentCell <- None
        lastCurrent <- []

    /// Adopt a candidate as the new session. Only ever called for a candidate
    /// that ran to exit 0. A snippet the current submission placed takes its
    /// origin; every other one keeps the origin it had.
    member _.Commit(candidate: ResizeArray<string>) =
        snippets.Clear()
        snippets.AddRange candidate
        let fresh = Collections.Generic.Dictionary<string, SnippetOrigin>()
        for text in candidate do
            if not (fresh.ContainsKey text) then
                match lastCurrent |> List.tryFind (fun (t, _) -> t = text) with
                | Some (_, p) ->
                    fresh[text] <- { Input = submissions; Cell = currentCell; SubLine = p.SubLine
                                     Prefix = p.Prefix; PrefixRow = p.PrefixRow }
                | None ->
                    match origins.TryGetValue text with
                    | true, o -> fresh[text] <- o
                    | _ ->
                        fresh[text] <- { Input = submissions; Cell = currentCell; SubLine = 1
                                         Prefix = 0; PrefixRow = 0 }
        origins.Clear()
        for KeyValue (k, v) in fresh do origins[k] <- v

    member _.Cleanup() =
        try Directory.Delete(sessionDir, true) with _ -> ()

    /// The candidate a DECLARATION produces (see `spliceDeclaration` for the
    /// rebind rule). Returns the list and the index the snippet landed at.
    member _.DeclarationCandidate(trimmed: string) : ResizeArray<string> * int =
        let candidate = ResizeArray(snippets)
        let (idx, _) = spliceDeclaration candidate trimmed
        (candidate, idx)

    /// The candidate a MIXED cell produces: one snippet per TOP-LEVEL
    /// STATEMENT, placed in cell order.
    ///
    /// Splitting is what makes the rebind granularity right, not just what
    /// makes the cell parse. A cell holding `let a = 1` through `let tail =
    /// ...` is not one binding called `a`: a later cell's `let mut a = 2`
    /// would otherwise supersede the WHOLE cell (`bindingName` reads a
    /// snippet's first name) and take `b`, `c` and the rest down with it.
    ///
    /// Each statement is classified exactly as a whole submission would be:
    /// declarations splice by name, reassignments and bare expressions ride a
    /// hidden binding. The wrapper is what makes them parse under a grammar
    /// that admits only declarations at top level, but it is NOT only that:
    /// the name is the handle this engine reads the value back under (run
    /// output is `name = value` lines) and the handle a rebind matches on. A
    /// grammar that auto-names a bare expression names it per MODULE, counting
    /// across the whole assembled session, which is not a name a cell can
    /// predict -- so the wrapper stays either way.
    /// The expression wrappers are TRANSIENT -- run and echoed, dropped from the commit --
    /// which is the single-expression lane's rule and is also what keeps
    /// re-running a cell from stacking a second copy of its expressions.
    /// Statements still run in cell order, so a call-for-effect earlier in the
    /// cell is visible to a value read later in the same cell.
    member _.MixedCandidate(segments: (int * string) list) : ResizeArray<string> * MixedSlot list =
        let candidate = ResizeArray(snippets)
        let slots = ResizeArray<MixedSlot>()
        let freshName (stem: string) =
            let inUse = candidate |> Seq.choose bindingName |> Set.ofSeq
            Seq.initInfinite (fun i -> if i = 0 then stem else $"{stem}{i}")
            |> Seq.find (fun n -> not (Set.contains n inUse))
        for (subLine, text) in segments do
            let head = classifyTarget text
            if declRe.IsMatch head then
                let (idx, fix) = spliceDeclaration candidate text
                // A splice that MOVED a snippet renumbers the statements this
                // cell already placed; without this their diagnostics would
                // rebase against someone else's text.
                for k in 0 .. slots.Count - 1 do
                    slots[k] <- { slots[k] with Index = fix slots[k].Index }
                slots.Add { Index = idx; Prefix = 0; PrefixRow = 0; SubLine = subLine
                            Names = topLevelBindingNames text |> List.map (fun n -> (n, n))
                            NamedIdent = None
                            Transient = false }
            else
                // The wrapper goes on the first SIGNIFICANT line -- the same
                // line `classifyTarget` classified on -- so a statement that
                // opens with a comment still gets a parseable binding.
                let assigned = assignedRoot text
                let isAssign = assigned.IsSome
                let hidden = freshName (if isAssign then "__assign" else "it")
                let prefix = $"let {hidden} = "
                let (wrapped, row) = wrapAtSignificantLine prefix text
                candidate.Add wrapped
                slots.Add
                    { Index = candidate.Count - 1; Prefix = prefix.Length; PrefixRow = row
                      SubLine = subLine
                      Names =
                        // A reassignment echoes the variable it mutated; a bare
                        // expression echoes its value under the stripped name.
                        (match assigned with
                         | Some root -> [ (root, root) ]
                         | None -> [ ("", hidden) ])
                      NamedIdent = (if isAssign then None else bareIdentifier text)
                      Transient = not isAssign }
        (candidate, List.ofSeq slots)

    /// The candidate a REASSIGNMENT produces. Wrapping it in a hidden binding
    /// is what carries it under a declarations-only top-level grammar, and the
    /// wrapper's value IS the ExprAssign, which mutates the target's existing cell.
    /// Unlike bare expressions the wrapper is KEPT so the mutation persists;
    /// successive assignments append under fresh __assignN names, so
    /// `b = b + 1` twice accumulates 1->2->3. Returns the list, the index, the
    /// hidden name, and the ROW of the submission the wrapper landed on (see
    /// `wrapAtSignificantLine`: a comment above the statement pushes it down).
    member _.AssignmentCandidate(trimmed: string) : ResizeArray<string> * int * string * int =
        let candidate = ResizeArray(snippets)
        let hidden =
            let inUse = candidate |> Seq.choose bindingName |> Set.ofSeq
            Seq.initInfinite (fun i -> if i = 0 then "__assign" else $"__assign{i}")
            |> Seq.find (fun n -> not (Set.contains n inUse))
        let (text, row) = wrapAtSignificantLine $"let {hidden} = " trimmed
        candidate.Add text
        (candidate, candidate.Count - 1, hidden, row)

    /// The candidate a BARE EXPRESSION produces: `blade run` semantics only
    /// print top-level BINDINGS, so the expression is wrapped in a transient
    /// one that is run, echoed, and NOT kept -- re-entering the same expression
    /// echoes again rather than diffing to silence. Returns the list, the
    /// index, the transient name, and the ROW of the submission the wrapper
    /// landed on -- `// note` above the expression pushes it down, and putting
    /// it on row 0 regardless made `let it = // note` swallow the line below
    /// (BL1999 "Unexpected token: end of line") for a cell that reads fine.
    member _.ExpressionCandidate(trimmed: string) : ResizeArray<string> * int * string * int =
        let transient =
            let inUse = snippets |> Seq.choose bindingName |> Set.ofSeq
            Seq.initInfinite (fun i -> if i = 0 then "it" else $"it{i}")
            |> Seq.find (fun n -> not (Set.contains n inUse))
        let candidate = ResizeArray(snippets)
        let (text, row) = wrapAtSignificantLine $"let {transient} = " trimmed
        candidate.Add text
        (candidate, candidate.Count - 1, transient, row)

    /// Which of a candidate's transient wrappers stay in the session, given the
    /// names whose evaluation writes: the candidate with those renamed to a
    /// reassignment's hidden name, the positions still transient, and old name
    /// -> new name. The current submission's placements follow the new text.
    member private _.KeepWriting(candidate: ResizeArray<string>, transients: Set<int>, writers: Set<string>)
        : string[] * Set<int> * Map<string, string> =
        let texts = candidate.ToArray()
        let mutable renamed = Map.empty
        let mutable still = transients
        for i in transients do
            match (if i < texts.Length then bindingName texts[i] else None) with
            | Some name when writers.Contains name ->
                let inUse = texts |> Seq.choose bindingName |> Set.ofSeq
                let fresh =
                    Seq.initInfinite (fun k -> if k = 0 then "__assign" else $"__assign{k}")
                    |> Seq.find (inUse.Contains >> not)
                let before = $"let {name} = "
                let at = texts[i].IndexOf before
                let text = texts[i].Substring(0, at) + $"let {fresh} = " + texts[i].Substring(at + before.Length)
                lastCurrent <-
                    lastCurrent |> List.map (fun (t, p) ->
                        if p.Index = i then (text, { p with Prefix = $"let {fresh} = ".Length }) else (t, p))
                texts[i] <- text
                renamed <- Map.add name fresh renamed
                still <- Set.remove i still
            | _ -> ()
        (texts, still, renamed)

    /// Evaluate one candidate. INTERP-FIRST: the candidate lowers ONCE
    /// (shared with the type-annotation map), then runs under the tree-walking
    /// interpreter. On a supported exit its output is authoritative and no g++
    /// is invoked -- a typical turn drops from ~1-5s to <100ms. If the
    /// interpreter can't yet evaluate some node (125) or hits its own bug (70)
    /// it falls back to a g++ compile+run for this one input.
    ///
    /// `target` is the binding whose output line to hand back as the echo;
    /// `notice` receives the one-line fallback announcement BEFORE the g++
    /// build starts, so an interactive caller can show it while waiting.
    /// `printOnly`: the top-level names whose `name = value` output lines this
    /// caller will actually read (Some) -- the run formats only those, which on
    /// a data-heavy session is most of the eval -- or None for the full
    /// compiled-parity print. Must be a SUPERSET of every name the caller
    /// resolves against the output; the g++ fallback lane ignores it (that
    /// lane always prints everything, a harmless superset).
    ///
    /// `current` is where the CURRENT submission's pieces landed in `candidate`
    /// (one placement per piece); a caller that omits it has every snippet the
    /// session has not committed taken as the current submission's. A
    /// rejection is reworded in session terms when it is about another cell
    /// (sessionBorrowForm), for every front end alike.
    ///
    /// An exception out of any phase is a rejection too, under the diagnostic
    /// it carries (an internal failure is BL9001): a session outlives it, and
    /// the front end has a code and a place to show (gap G994).
    member this.EvalCandidate(candidate: ResizeArray<string>, target: string option,
                              printOnly: Set<string> option,
                              notice: string -> unit, ?current: Placement list) : CandidateOutcome =
        try this.EvalCandidateCore(candidate, target, printOnly, notice, current)
        with ex ->
            // the run stopped somewhere: its values describe no session
            this.DropMemo ()
            CandidateRejected (LaneInterp, [ Blade.Lowering.funnelDiagnosticIn "session" "BL2011" ex ],
                               Blade.Diagnostics.SourceMap.ofSources [ (srcPath, String.concat "\n\n" candidate + "\n") ])

    /// Forget the last run's values: the next candidate starts cold.
    member private _.DropMemo() =
        memoSnippets <- [||]
        memoTransients <- Set.empty
        memo <- Blade.Interp.Run.emptyMemo

    member private this.EvalCandidateCore(candidate: ResizeArray<string>, target: string option,
                                          printOnly: Set<string> option,
                                          notice: string -> unit, current: Placement list option) : CandidateOutcome =
        let src = String.concat "\n\n" candidate + "\n"
        File.WriteAllText(srcPath, src)
        let current =
            match current with
            | Some ps -> ps
            | None ->
                [ for i in 0 .. candidate.Count - 1 do
                    if not (origins.ContainsKey candidate[i]) then
                        yield { Index = i; Prefix = 0; PrefixRow = 0; SubLine = 1 } ]
        lastCurrent <-
            current |> List.choose (fun p ->
                if p.Index >= 0 && p.Index < candidate.Count then Some (candidate[p.Index], p) else None)
        // THE PREFIX TEST. The cached values may be adopted only when every
        // snippet that produced them is still present, unchanged, at the same
        // position -- then they are exactly the state this candidate's prefix
        // would have reached, and the snippets that remain are the only ones
        // with work to do. Any edit, reorder, or rebind lands a differing
        // snippet inside the cached range and drops the whole memo, which is
        // the conservative answer and the correct one: a redefinition splices
        // in place, so it is visible here as a changed element.
        let transientsNow = this.NextTransients
        this.NextTransients <- Set.empty
        let memoIn =
            // The cached run's COMMITTED snippets, in order: its transient
            // wrappers never reach the session, so the next candidate cannot
            // contain them and the comparison skips them (memoTransients).
            let kept = [| for i in 0 .. memoSnippets.Length - 1 do
                            if not (Set.contains i memoTransients) then memoSnippets[i] |]
            let transients = [ for i in Set.toList memoTransients do
                                 if i < memoSnippets.Length then memoSnippets[i] ]
            let shared =
                let n = min kept.Length candidate.Count
                let mutable k = 0
                while k < n && kept[k] = candidate[k] do k <- k + 1
                k
            if shared = memoSnippets.Length then
                // The cached run is a whole prefix of this one: adopt it all.
                memo
            elif shared = 0 then Blade.Interp.Run.emptyMemo
            else
                // The cached run has snippets this candidate does not. In the
                // common case they are the TRANSIENT WRAPPERS a bare-expression
                // or mixed cell runs and never commits -- every `plot.*` cell is
                // one -- and without this arm each plot would cost the whole
                // session again, which is most of a plotting notebook.
                //
                // Two things must hold to keep the first `shared` values. Their
                // own bindings must go, so the dropped snippets have to NAME
                // themselves; and, because they ran AFTER the ones being kept,
                // they must not have written to those: none of their names is
                // among the run's `Writers`. A transient that ran BETWEEN two
                // kept snippets is dropped on the same terms.
                let dropped = [ for i in shared .. kept.Length - 1 -> kept[i] ] @ transients
                let names = dropped |> List.map topLevelBindingNames
                let allNamed = names |> List.forall (List.isEmpty >> not)
                let wrote = names |> List.concat |> List.exists memo.Writers.Contains
                if allNamed && not wrote then
                    let gone = names |> List.concat |> Set.ofList
                    // Frames travel with their value: a name whose value is
                    // dropped must not keep a cached picture behind, or the
                    // map outlives every session that could replay from it.
                    { memo with
                        Values = memo.Values |> Map.filter (fun nm _ -> not (Set.contains nm gone))
                        Ran = Set.difference memo.Ran gone
                        Frames = memo.Frames |> Map.filter (fun nm _ -> not (Set.contains nm gone)) }
                else Blade.Interp.Run.emptyMemo
        let watch = System.Diagnostics.Stopwatch.StartNew()
        // The session supplies its own print demand AFTER lowering (an
        // explicit printOnly wins over BLADE_PRINT at the run): the lowering
        // must not let an ambient selection license a plan to drop a binding
        // that demand then prints (gap G200).
        let lowerIt () = Blade.Interp.Repl.lowerSessionDiag (Some srcPath) src
        match (if printOnly.IsSome then Blade.PrintSelection.withoutSelection lowerIt else lowerIt ()) with
        | Error (ds, sm) ->
            watch.Stop()
            CandidateRejected (LaneInterp, ds |> List.map (sessionBorrowForm candidate current srcPath (originOf candidate) this.Noun), sm)
        | Ok lowered ->
            let info = ReplTypes.sessionInfoOf lowered
            // Drained HERE, where `lower` would have printed: the channels are
            // AsyncLocal and reset per typeCheck, and nothing between this
            // point and the run touches them.
            let warnings = Blade.Lowering.typeCheckWarningDiagnostics false
            let writers = Blade.Interp.Run.writingBindings lowered.Ir
            // Bare expressions that write are statements of the session, as
            // `x = e` is: they stay, under a reassignment's name, so that a
            // later `let it = ...` of the user's cannot replace one.
            let (ranList, transientsNow, renamed) = this.KeepWriting(candidate, transientsNow, writers)
            /// The candidate's snippets that a clean run commits.
            let committedOf () =
                [| for i in 0 .. ranList.Length - 1 do
                     if not (Set.contains i transientsNow) then ranList[i] |]
            // An internal failure of the compiled lane on an input the
            // interpreter then finished: reported with the answer.
            let mutable laneFailures : Blade.Diagnostics.Diagnostic list = []
            let finish (lane: Lane) (code: int) (stdout: string) (stderr: string) =
                watch.Stop()
                let lines =
                    stdout.Replace("\r\n", "\n").Split('\n')
                    |> Array.filter (fun l -> not (isTimingLine l))
                let echo =
                    target
                    |> Option.bind (fun tgt ->
                        lines
                        |> Array.tryFind (fun l ->
                            let m = outNameRe.Match l
                            m.Success && m.Groups[1].Value = tgt))
                CandidateRan
                    { ExitCode = code; Committed = ResizeArray(committedOf ()); Lane = lane; ElapsedMs = int watch.ElapsedMilliseconds
                      Stdout = stdout; Stderr = stderr; Lines = lines; Echo = echo
                      Info = info
                      Warnings = (if lane = LaneInterp then warnings else []) @ laneFailures
                      // Read here, straight after the run that filled it: the
                      // next run of anything clears it.
                      FrameOwners =
                        (if lane = LaneInterp then Some (Blade.Display.Frame.bufferedOwners ()) else None) }
            let dropMemo () = this.DropMemo ()
            /// The compiled lane, or why it produced nothing.
            let runCompiled () : Result<int * string * string, Blade.Diagnostics.DriverFailure> =
                match compiledLane with
                | None -> Error (Blade.Diagnostics.DriverFailure.ofText "compiled evaluation is unavailable in this process")
                | Some run ->
                    // the compiled lane lowers and emits again: under the same
                    // suppression, so the ambient selection neither licenses a
                    // plan nor filters the print the echo is read from (G200)
                    let runIt () = run srcPath this.RunCwd
                    if printOnly.IsSome then Blade.PrintSelection.withoutSelection runIt else runIt ()
            /// An interpreter run that came back with an answer.
            let interpDone (r: Blade.Interp.Run.InterpResult) (memoOut: Blade.Interp.Run.SessionMemo) =
                // Interpreter is authoritative (exit 0 or guard panic 1).
                // Publish the memo only for a CLEAN run: a guard panic (exit 1)
                // stopped partway, so the bindings after it never ran and the
                // values it did produce are not a whole prefix's end state.
                if r.ExitCode = Blade.Interp.Run.ExitOk then
                    memoSnippets <- ranList
                    memoTransients <- transientsNow
                    let nameNow (n: string) = Map.tryFind n renamed |> Option.defaultValue n
                    memo <-
                        { Values = memoOut.Values |> Map.toSeq |> Seq.map (fun (n, v) -> (nameNow n, v)) |> Map.ofSeq
                          Ran = Set.map nameNow memoOut.Ran
                          Writers = Set.map nameNow writers
                          FrameEmitters = Set.map nameNow memoOut.FrameEmitters
                          Frames = memoOut.Frames |> Map.toSeq |> Seq.map (fun (n, v) -> (nameNow n, v)) |> Map.ofSeq }
                else dropMemo ()
                finish LaneInterp r.ExitCode r.Stdout r.Stderr
            /// The interpreter cannot evaluate this input at all: the compiled
            /// lane is the only one left.
            let fellShort () =
                // The g++ lane runs its own process; nothing it computes is
                // visible here, so the cache cannot describe the session state
                // after it and must be dropped.
                dropMemo ()
                notice "-- falling back to compiled evaluation for this input --"
                match runCompiled () with
                | Error failure ->
                    watch.Stop()
                    if failure.Diagnostics.IsEmpty then CandidateFailed failure.Text
                    else CandidateRejected (LaneGpp, failure.Diagnostics, Blade.Diagnostics.SourceMap.ofSources [ (srcPath, src) ])
                | Ok (code, stdout, stderr) -> finish LaneGpp code stdout stderr
            /// The interpreter to its own ceiling, from a cold start: what is
            /// left when an input ran out of budget and the compiled lane could
            /// not take it (no g++ on this machine, a build that failed). Cold
            /// because the abandoned run adopted the memo's arrays and may have
            /// written to them before it stopped.
            let interpToCeiling () =
                dropMemo ()
                match Blade.Interp.Repl.evalSessionMemoWithin Blade.Interp.Value.defaultLimits lowered "session"
                                                              Blade.Interp.Run.emptyMemo printOnly with
                | (Blade.Interp.Repl.InterpDone r, memoOut) -> interpDone r memoOut
                | (Blade.Interp.Repl.InterpFellShort _, _) -> fellShort ()
            // THE STEP BUDGET. The interpreter answers a typical input in
            // milliseconds and keeps its values for the next one, which is why
            // it goes first; but it walks a tree, and a cell that iterates a
            // few hundred million times is minutes there and a fraction of a
            // second compiled. So an input gets a budget of steps
            // (BLADE_SESSION_INTERP_STEPS; unset, the interpreter's own
            // ceiling), and one that uses it up is compiled instead. Before
            // this, the ceiling was a dead end: the cell stopped with BL8005
            // "interpreter step budget exceeded", a fault the program does not
            // have.
            let ceiling = Blade.Interp.Value.defaultLimits
            let limits =
                match Blade.Knobs.sessionInterpStepsValue () with
                | Some n when n < ceiling.MaxSteps -> { ceiling with MaxSteps = n }
                | _ -> ceiling
            let opensWithHeavy =
                heavySnippets.Length > 0
                && heavySnippets.Length <= candidate.Count
                && (heavySnippets |> Array.mapi (fun i h -> candidate[i] = h) |> Array.forall id)
            if heavySnippets.Length > 0 && not opensWithHeavy then heavySnippets <- [||]
            /// Compile an input the interpreter gave up on. `stopped` is the run
            /// that gave up, when this call follows one, with the top-level
            /// binding it was evaluating when the budget ran out.
            let compileHeavy (stopped: (Blade.Interp.Run.InterpResult * string) option) =
                dropMemo ()
                match runCompiled () with
                | Ok (code, stdout, stderr) ->
                    // Remember the session as heavy only when the work is in a
                    // cell that STAYS: the binding the interpreter stopped in is
                    // one this run commits, and the run was clean. A heavy bare
                    // expression is gone after this input, and the cells after it
                    // are the interpreter's again.
                    (match stopped with
                     | Some (_, name) when code = 0 ->
                         let transientNames =
                             [ for i in Set.toList transientsNow do
                                 if i < candidate.Count then yield! topLevelBindingNames candidate[i] ]
                         if not (List.contains name transientNames) then heavySnippets <- committedOf ()
                     | _ -> ())
                    finish LaneGpp code stdout stderr
                | Error failure ->
                    heavySnippets <- [||]
                    laneFailures <-
                        failure.Diagnostics
                        |> List.filter (fun d -> Blade.Diagnostics.Codes.kindOf d = Blade.Diagnostics.InternalFailure)
                        |> List.map (fun d -> { d with Severity = Blade.Diagnostics.SevWarning })
                    match stopped with
                    // The budget WAS the ceiling: the interpreter has nothing
                    // more to give, and the run already in hand is the answer
                    // it always was (the BL8005 panic).
                    | Some (r, _) when limits.MaxSteps >= ceiling.MaxSteps ->
                        finish LaneInterp r.ExitCode r.Stdout r.Stderr
                    | _ -> interpToCeiling ()
            if opensWithHeavy then compileHeavy None
            else
            match Blade.Interp.Repl.evalSessionMemoWithin limits lowered "session" memoIn printOnly with
            | (Blade.Interp.Repl.InterpDone r, _) when r.StepBudgetExceeded ->
                // The same opening words as the other fallback's notice: a
                // front end that hides that line (protocol/replProto.js) hides
                // this one too.
                notice "-- falling back to compiled evaluation for this input: the interpreter ran out of steps --"
                compileHeavy (Some (r, Blade.Display.Frame.currentOwner ()))
            | (Blade.Interp.Repl.InterpDone r, memoOut) -> interpDone r memoOut
            | (Blade.Interp.Repl.InterpFellShort _, _) -> fellShort ()

    /// Evaluate one submission with full REPL semantics and hand back
    /// structured data -- the notebook's entry point. Classification,
    /// splicing, evaluation, commit and diagnostic rebasing all happen here;
    /// nothing is printed and nothing is rendered.
    ///
    /// `cell` is the label the front end shows for this submission (the eval
    /// request's optional `cell`): a later diagnostic about this cell names it
    /// by it, and carries it in its related parts.
    member this.EvalOnce(source: string, ?cell: string) : EvalResult =
        this.BeginSubmission cell
        let trimmed = source.Trim()
        let blank =
            { Kept = true; ExitCode = 0; Lane = LaneInterp; ElapsedMs = 0
              Stdout = ""; Stderr = ""; Bindings = []; Diagnostics = []; Display = []; DisplayOwn = None }
        if trimmed = "" then blank else
        // `Trim()` may have eaten leading blank lines; the client's cell
        // coordinates still count them.
        let leadPad =
            let cut = source.Length - source.TrimStart().Length
            source.Substring(0, cut).Replace("\r\n", "\n") |> Seq.filter (fun c -> c = '\n') |> Seq.length
        let head = classifyTarget trimmed
        /// Run a candidate and project it onto the submission. `wanted` pairs
        /// the name to REPORT with the name the session actually bound it
        /// under (they differ only for a bare expression, whose transient
        /// wrapper reports as ""); it is a FUNCTION of the run's type map
        /// because one of those choices -- whether a bare identifier echoes
        /// from the declaration or from its transient wrapper -- turns on
        /// whether the identifier names a function, which only the map knows.
        /// `transients` are the wrappers of bare expressions, which join the
        /// session only when they wrote to it: the run says what it leaves
        /// (`CandidateRun.Committed`).
        let evalWith (candidate: ResizeArray<string>) (placements: Placement list)
                     (target: string option)
                     (reads: string list)
                     (wanted: Map<string, ReplTypes.Info> -> (string * string) list)
                     (transients: Set<int>) =
            // `reads` is the static superset of session names this lane can
            // resolve against the run's output lines; the target rides along.
            let printOnly = Some (Set.ofList (reads @ Option.toList target))
            this.NextTransients <- transients
            // (the origins are read before any commit this run makes: a
            // rejection commits nothing, and a clean run's warnings carry no
            // related parts)
            let remap = remapDiagnostic candidate placements srcPath (originOf candidate)
            ensureFailureDiagnostic remap <|
            match this.EvalCandidate(candidate, target, printOnly, ignore, placements) with
            | CandidateRejected (lane, ds, sm) ->
                // An internal failure's notes (where the generated source was
                // kept) have no field of their own: its text goes with it.
                let internals = ds |> List.filter (fun d -> Blade.Diagnostics.Codes.kindOf d = Blade.Diagnostics.InternalFailure)
                { Kept = false; ExitCode = 1; Lane = lane; ElapsedMs = 0
                  Stdout = ""; Stderr = Blade.Diagnostics.Render.renderAll false (Some sm) internals; Bindings = []
                  Diagnostics = ds |> List.map remap
                  Display = []; DisplayOwn = None }
            | CandidateFailed msg ->
                { Kept = false; ExitCode = 1; Lane = LaneGpp; ElapsedMs = 0
                  Stdout = ""; Stderr = msg; Bindings = []; Diagnostics = []; Display = []; DisplayOwn = None }
            | CandidateRan r ->
                let valueOf (name: string) =
                    r.Lines
                    |> Array.tryPick (fun l ->
                        let m = outNameRe.Match l
                        if m.Success && m.Groups[1].Value = name then
                            Some (ReplTypes.elideValue (l.Substring m.Length))
                        else None)
                    |> Option.defaultValue ""
                let typeOf (name: string) =
                    match Map.tryFind name r.Info with
                    | Some (ReplTypes.RVal t) -> Blade.Ide.abstractRenderer [] t
                    | Some (ReplTypes.RFunc s) -> s
                    | None -> ""
                let kept = (r.ExitCode = 0)
                if kept then this.Commit r.Committed
                // Display frames leave the text stream here, once, for every
                // lane: both the interpreter and the compiled binary put them
                // on stdout (that is what makes the REPL channel work at all),
                // so the serve channel is a pure line filter rather than a
                // second emission path.
                let frames = r.Lines |> Array.choose (fun l ->
                    if l.StartsWith Blade.Display.Frame.Sentinel
                    then Some (l.Substring Blade.Display.Frame.Sentinel.Length)
                    else None)
                // Which of those frames THIS submission's statements emitted.
                // The run says which top-level binding wrote each one; the
                // placements say which snippets are this submission's.
                let own =
                    match r.FrameOwners with
                    | Some owners when frames.Length > 0 && owners.Length = frames.Length ->
                        let mine =
                            placements
                            |> List.collect (fun p ->
                                if p.Index >= 0 && p.Index < candidate.Count
                                then topLevelBindingNames candidate[p.Index] else [])
                            |> Set.ofList
                        Some (owners |> List.map (fun o -> Set.contains o mine))
                    | _ -> None
                { Kept = kept
                  Display = List.ofArray frames
                  DisplayOwn = own
                  ExitCode = r.ExitCode
                  Lane = r.Lane
                  ElapsedMs = r.ElapsedMs
                  Stdout =
                    let userOut =
                        r.Lines
                        |> Array.filter (fun l ->
                            not (outNameRe.IsMatch l) && not (l.StartsWith Blade.Display.Frame.Sentinel))
                    let joined = String.concat "\n" userOut
                    if joined.Trim() = "" then "" else joined
                  Stderr = r.Stderr.Trim()
                  Bindings =
                    if kept then
                        wanted r.Info |> List.map (fun (report, bound) ->
                            { Name = report; Type = typeOf bound; Value = valueOf bound })
                    else []
                  Diagnostics = r.Warnings |> List.map remap }
        // How many TOP-LEVEL STATEMENTS did this submission bring? One is the
        // REPL's world and keeps its three lanes exactly as they were -- including
        // the bare-identifier function probe and the `it`/`__assign` naming a
        // front end may already be showing. Two or more is a notebook cell that
        // mixes shapes, and no single classification fits it.
        let segments = splitTopLevelStatements source
        // Comments only: nothing to run, and nothing to reject either.
        if List.isEmpty segments then blank
        elif not (List.isEmpty (List.tail segments)) then
            let (candidate, slots) = this.MixedCandidate segments
            let drop = slots |> List.filter _.Transient |> List.map _.Index |> Set.ofList
            let placements =
                slots |> List.map (fun s ->
                    { Index = s.Index; Prefix = s.Prefix; PrefixRow = s.PrefixRow; SubLine = s.SubLine })
            // A cell DISPLAYS only its "return value": the final statement,
            // and only when that statement is a bare expression. Declarations
            // and reassignments run silently -- their work shows through later
            // reads, not through an echo -- and a mid-cell expression still
            // runs where it was written (its effects and display frames land)
            // but does not echo either. This is the notebook's display rule
            // alone: the interactive REPL front end drives the candidate API
            // directly and keeps its per-declaration echoes.
            //
            // A final statement that is nothing but an identifier NAMING A
            // FUNCTION echoes from the declaration -- its own name and the
            // checker's rendering of the signature -- exactly as a
            // one-statement cell holding the same text does. Without this the
            // wrapper answered instead, anonymously and in raw IR
            // (`Arrow<T, T -> T>` where the declaring cell had rendered
            // `(T^1, T^1) -> T^1`). An identifier naming a VALUE keeps the
            // anonymous echo: it has a printed value to show, which is the
            // thing being asked for.
            let lastExpr = slots |> List.tryLast |> Option.filter _.Transient
            let report (info: Map<string, ReplTypes.Info>) =
                match lastExpr with
                | Some s ->
                    (match s.NamedIdent with
                     | Some n when (match Map.tryFind n info with
                                    | Some (ReplTypes.RFunc _) -> true
                                    | _ -> false) -> [ (n, n) ]
                     | _ -> s.Names)
                | None -> []
            let reads =
                match lastExpr with
                | Some s -> (s.Names |> List.map snd) @ Option.toList s.NamedIdent
                | None -> []
            evalWith candidate placements None reads report drop
        elif declRe.IsMatch head then
            let (candidate, idx) = this.DeclarationCandidate trimmed
            // Declarations are silent (see the mixed lane's display rule): the
            // cell shows its trailing expression or nothing. With no name to
            // read back, printOnly is empty and the run formats no values --
            // which is what keeps a declaration-heavy cell cheap. The
            // declaration still EVALUATES exactly as before (effects and
            // `|> compute` are program semantics, not display).
            evalWith candidate [ { Index = idx; Prefix = 0; PrefixRow = 0; SubLine = leadPad + 1 } ]
                     None [] (fun _ -> []) Set.empty
        elif (assignedRoot trimmed).IsSome then
            let (candidate, idx, hidden, row) = this.AssignmentCandidate trimmed
            // A reassignment is a statement, not a value ask: silent, like a
            // declaration. The mutation itself persists (the wrapper commits).
            evalWith candidate
                     [ { Index = idx; Prefix = $"let {hidden} = ".Length
                         PrefixRow = row; SubLine = leadPad + 1 } ]
                     None [] (fun _ -> []) Set.empty
        else
            // A bare identifier naming a session FUNCTION can't be let-bound
            // just to echo it; its signature comes straight from the
            // typechecker and nothing runs. `bareIdentifier` rather than
            // `identRe` over the raw text, so the notebook's own spelling --
            // the name with a comment trailing it -- takes this path too.
            let ident = bareIdentifier trimmed
            let asFuncSig =
                ident
                |> Option.bind (fun n ->
                    match Map.tryFind n (ReplTypes.sessionInfo (String.concat "\n\n" snippets + "\n")) with
                    | Some (ReplTypes.RFunc s) -> Some (n, s)
                    | _ -> None)
            match asFuncSig with
            | Some (n, s) ->
                { blank with Bindings = [ { Name = n; Type = s; Value = "" } ] }
            | None ->
                let (candidate, idx, transient, row) = this.ExpressionCandidate trimmed
                // The probe above lowers the session WITHOUT the wrapper and
                // can fail where the candidate itself lowers fine (an import
                // the bare-session lowering rejects, say). The run's own type
                // map is the reliable authority: an identifier that turns out
                // to name a function still echoes from the declaration, not
                // the wrapper -- the same rule the mixed lane applies.
                evalWith candidate
                         [ { Index = idx; Prefix = $"let {transient} = ".Length
                             PrefixRow = row; SubLine = leadPad + 1 } ]
                         (Some transient) [ transient ]
                         (fun info ->
                             match ident with
                             | Some n when (match Map.tryFind n info with
                                            | Some (ReplTypes.RFunc _) -> true
                                            | _ -> false) -> [ (n, n) ]
                             | _ -> [ ("", transient) ])
                         (Set.singleton idx)

// Whole-notebook assembly: many cells in, one source out.
//
// `EvalOnce` above feeds the compiler one cell at a time and lets the session
// accumulate. Typechecking a notebook AS THE USER TYPES cannot afford that --
// it wants one source built from every code cell and one payload back -- but
// every cell has to land exactly where an eval would have put it, or the
// squiggles disagree with the kernel that will later run the same cells. So
// the assembly below reuses the very rules the eval path uses: `classifyTarget`
// and `declRe` to decide a cell's shape, `bindingName` to find the
// definition a rebind supersedes, and `DeclarationCandidate`'s dependency-aware
// placement to decide where the rebind goes. This is the ONLY implementation of
// those rules on the notebook path -- the extension used to keep its own copy of
// them, which is exactly how the two drifted apart.
//
// Nothing here is committed anywhere: no ReplSession, no temp file, no snippet
// list. The only outputs are the assembled text and one window per cell.

/// One cell's contribution to the assembled source: the cell it came from, the
/// text it contributes (empty for a definition a later rebind superseded), and,
/// for every synthetic wrapper prepended, the line index WITHIN this text that
/// carries it plus the prefix's character count. A cell mixing declarations
/// with bare expressions takes ONE wrapper per expression, hence a list.
type private CellSlot =
    { Cell: int
      Text: string
      Wrap: (int * int) list }

/// Wrap every bare-expression STATEMENT of one cell in its own synthetic
/// binding, leaving declarations alone, and report the wrappers.
///
/// Under a grammar that admits only declarations at top level an unwrapped
/// expression does not parse -- and a cell that mixes the two used to poison
/// the check for EVERY other cell, because one parse error is the whole
/// assembled source's answer. Splitting the cell first (`splitTopLevelStatements`)
/// is what lets each statement take the treatment it needs.
///
/// The wrapper is worth keeping even where the grammar stops requiring it: the
/// client filters payload entries by the wrapper's NAME, and a grammar that
/// auto-names a bare expression numbers it per module, across the whole
/// assembled notebook -- a name no single cell can predict, and one the
/// synthetic-name filter would have to re-derive.
///
/// The single-expression cell keeps its historical name `__cellK` -- the client
/// filters synthetic bindings by that shape -- and only a cell with several
/// wrappers numbers them `__cellK_j`.
let private wrapCellExpressions (k: int) (src: string) : string * (int * int) list =
    let lines = src.Split('\n')
    let segments = splitTopLevelStatements src
    let exprRows =
        [ for (subLine, text) in segments do
            if not (declRe.IsMatch (classifyTarget text)) then
                // The wrapper goes on the first SIGNIFICANT line of the
                // statement -- the same line `classifyTarget` classified on --
                // so a statement opening with a comment still gets a parseable
                // binding. `subLine` is 1-based within the cell.
                let rel =
                    text.Split('\n')
                    |> Array.tryFindIndex (fun l ->
                        let t = l.TrimStart()
                        t <> "" && not (t.StartsWith "//"))
                    |> Option.defaultValue 0
                yield subLine - 1 + rel ]
    if List.isEmpty exprRows then (src, [])
    else
        let wrapped = Array.copy lines
        let wraps =
            exprRows
            |> List.mapi (fun j row ->
                let prefix =
                    if exprRows.Length = 1 then $"let __cell{k} = "
                    else $"let __cell{k}_{j} = "
                wrapped[row] <- prefix + wrapped[row]
                (row, prefix.Length))
        (String.concat "\n" wrapped, wraps)

/// Assemble ordered CODE cell sources (the client filters markdown out) into
/// one session source plus one `Blade.Ide.CellWindow` per cell, in input order,
/// naming the 1-based inclusive line range each cell's text occupies. Stateless
/// by construction: call it with the same cells and you get the same answer.
let assembleCells (cells: string list) : string * Blade.Ide.CellWindow list =
    let slots = ResizeArray<CellSlot>()
    cells
    |> List.iteri (fun k raw ->
        // Line counting downstream assumes \n, and the client's cell text may
        // still carry the editor's CRLFs.
        let raw = raw.Replace("\r\n", "\n")
        // Wrapping happens FIRST and for every cell shape: a declaration-first
        // cell can still carry bare expressions after its declarations, and
        // those need the same synthetic bindings an expression-only cell gets.
        let (src, wraps) = wrapCellExpressions k raw
        if declRe.IsMatch (classifyTarget src) then
            match bindingName src with
            // A `// doc` line ahead of the keyword defeats bindingName exactly
            // as it does in the eval path: unnamed means unmatchable, so the
            // cell simply appends.
            | None -> slots.Add { Cell = k; Text = src; Wrap = wraps }
            | Some name ->
                let idx = slots.FindIndex(fun s -> bindingName s.Text = Some name)
                if idx < 0 then slots.Add { Cell = k; Text = src; Wrap = wraps }
                else
                    // A rebind, placed by DeclarationCandidate's rule: in place,
                    // unless the new text leans on a name bound LATER, in which
                    // case it moves just past its last dependency -- and only
                    // when nothing in between still references THIS name, where
                    // the dependency is circular in a flat file and in place
                    // (with its honest error) stands.
                    let refs = referencedNames src
                    let lastDep =
                        [ idx + 1 .. slots.Count - 1 ]
                        |> List.filter (fun j ->
                            match bindingName slots[j].Text with
                            | Some n -> Set.contains n refs
                            | None -> false)
                        |> List.tryLast
                    let displaced = slots[idx].Cell
                    let at =
                        match lastDep with
                        | Some j when [ idx + 1 .. j ] |> List.forall (fun m ->
                                          not (Set.contains name (referencedNames slots[m].Text))) ->
                            slots.RemoveAt idx
                            // The removal shifted everything after `idx` down
                            // one, so inserting AT `j` lands immediately after
                            // the dependency.
                            slots.Insert(j, { Cell = k; Text = src; Wrap = wraps })
                            j
                        | _ ->
                            slots[idx] <- { Cell = k; Text = src; Wrap = wraps }
                            idx
                    // The superseded cell still owes the client a window, and
                    // windows may not overlap: an empty slot directly above the
                    // winner gives it one blank line of its own, which no
                    // payload position can land inside.
                    slots.Insert(at, { Cell = displaced; Text = ""; Wrap = [] })
        else
            // Nothing declaration-shaped opens this cell, so it appends: a
            // reassignment, a bare expression, or several of either -- all of
            // them already wrapped above. Blank or comments only lands here too
            // and wraps nothing, which is right: an unwrapped comment parses.
            //
            // The wrappers are named per cell, so they are unique by
            // construction and need none of the in-use scan `it` and `__assign`
            // require: those are committed to a live session, and this assembly
            // commits nothing.
            slots.Add { Cell = k; Text = src; Wrap = wraps })
    let source = String.concat "\n" (slots |> Seq.map _.Text) + "\n"
    // One walk converts each slot into the absolute range it occupies: the join
    // contributes exactly one newline between neighbours, so the next slot opens
    // on the line after this one closes.
    let byCell = System.Collections.Generic.Dictionary<int, Blade.Ide.CellWindow>()
    let mutable line = 1
    for s in slots do
        // Copied out of the mutable cursor: the wrapper's absolute line is
        // computed inside a closure, which cannot capture a mutable local.
        let startLine = line
        let endLine = startLine + lineCount s.Text - 1
        // `CellWindow` carries ONE wrap pair, so a cell with several wrapped
        // expressions reports its first. The client uses the pair to shift
        // columns back on the wrapped line; a later wrapped line in the same
        // cell therefore reads its columns un-shifted, which is a cosmetic
        // offset -- and strictly better than the alternative this replaced,
        // where the cell did not parse at all and the whole notebook's payload
        // was one BL1999.
        let w : Blade.Ide.CellWindow =
            { StartLine = startLine
              EndLine = endLine
              WrapLine = s.Wrap |> List.tryHead |> Option.map (fun (li, _) -> startLine + li)
              WrapCol = s.Wrap |> List.tryHead |> Option.map snd }
        byCell[s.Cell] <- w
        line <- endLine + 1
    // Back into CELL order, one window each: every cell owns exactly one slot by
    // construction (a superseded one keeps its empty placeholder), so the lookup
    // cannot miss -- and if it ever did, a 1:1 window is a better answer on the
    // wire than an exception.
    let unplaced : Blade.Ide.CellWindow =
        { StartLine = 1; EndLine = 1; WrapLine = None; WrapCol = None }
    let windows =
        cells
        |> List.mapi (fun k _ ->
            match byCell.TryGetValue k with
            | true, w -> w
            | _ -> unplaced)
    (source, windows)
