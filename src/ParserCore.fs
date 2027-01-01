// Parser infrastructure: ParseResult/ParseState, token helpers, span/expr
// builders, the operator active patterns, combinators, and the two forward-
// reference cells (parseExprRef/parseBodyRef) the later parser files wire up
// in Parser.fs -- the seam that keeps the type grammar out of the expression
// rec-chain. Also the shared atoms (literals, rank exprs) both grammars use.
module Blade.ParserCore

open Blade.Ast
open Blade.Lexer

type ParseError = {
    Message: string
    Line: int
    Col: int
    // Exclusive end of the offending span (defaults to a point at Line/Col for
    // legacy call sites). Stable BLxxxx code for classification: BL1001
    // expected-token, BL1002 unexpected-EOF, BL1999 generic parse error.
    EndLine: int
    EndCol: int
    Code: string
    /// Raised after the construct was recognized beyond doubt, so an enclosing
    /// list parser reports it instead of ending its list there
    /// (`isHardParseError`).
    Committed: bool
}

type ParseResult<'T> = Result<'T * Token list, ParseError>

// Parser-wide mutable state (per-parse)
//
// PER-THREAD, not per-process. These fields describe ONE token stream, and
// several parses can be genuinely in flight at once: the corpus harness maps
// tests with `Array.Parallel.mapi`, and under `BLADE_TEST_FSHARP_PARALLEL=1`
// (tests/Runner.fs) the front end runs without the pipeline lock. Sharing them
// was an observed crash, not a hypothesis -- `setEofFrom` publishes the token
// COUNT and the two tables it describes as separate writes, so a concurrent
// `consumedEnd` on another parse could clear the bounds guard against the new
// count and then index the old, shorter `LastMeaning`:
//
//   System.IndexOutOfRangeException: Index was outside the bounds of the array.
//      at Blade.Parser.consumedEnd ... at Blade.Parser.rangeSpan ...
//
// which `Array.Parallel.mapi` wrapped in an AggregateException and Cli.dispatch
// rendered as `error[BL9001]: internal compiler error: One or more errors
// occurred. (Index was outside the bounds of the array.)`, killing the whole
// category run. Reproduced on `blade test loops`, ~1 run in 6. `Span.File`
// (the `File` field) had the same shape with a quieter symptom: one parse could
// stamp another's spans with its filename.
//
// Per-THREAD is exactly per-parse here: a parse runs synchronously from entry
// to return (no async, no nested parallelism inside the parser), and each
// harness test gets its own thread via Runtime.runOnLargeStack.
//
// `[<ThreadStatic>]` rather than the `AsyncLocal` the rest of the compiler uses
// for per-flow channels: those are touched a handful of times per compile,
// while this state is read at EVERY AST node (`rangeSpan` -> `consumedEnd`).
// A thread-static field read is a couple of instructions; an AsyncLocal read is
// a lookup in the execution context's value map, which would hand back the very
// win these O(1) tables exist to deliver (docs/plan-compile-speed.md Stage 3).
[<AllowNullLiteral>]
type internal ParseState() =
    /// The source file currently being parsed. Set by parseMultiSource /
    /// parseProgramWithFile before parsing each file and reset afterwards;
    /// every span the parser constructs stamps this into Span.File.
    member val File : string option = None with get, set
    /// End position (line, col) of the input, used to report EOF errors at the
    /// end of the last token instead of 0:0. Refreshed per file when tokenizing.
    member val LastEnd : int * int = (0, 0) with get, set
    /// Span tables for the token stream currently being parsed, rebuilt per
    /// file by `setEofFrom`. Indexed by `Token.Index` (the LEXER's numbering,
    /// which still counts the newlines `tokenizeWithNewlines` dropped -- absent
    /// tokens simply never appear as "meaningful").
    ///
    ///   EndAt.[i]        end position (line, col) of the token with index i
    ///   LastMeaning.[i]  index of the last non-terminator token with index < i,
    ///                    or -1; length is IndexCount + 1, so entry
    ///                    [IndexCount] answers "everything was consumed".
    ///
    /// They exist to make `consumedEnd` O(1): computing it from list lengths
    /// cost O(tokens remaining) at every AST node, i.e. O(n^2) over a file.
    member val EndAt : struct (int * int)[] = [||] with get, set
    member val LastMeaning : int[] = [||] with get, set
    member val IndexCount : int = 0 with get, set
    /// Bare top-level expression statements are desugared to a let over a
    /// synthesized name (see `parseDecl`); this numbers them so each name is
    /// unique AND predictable enough to pin with `// EXPECT: __expr1 = ...`.
    /// Reset by `setEofFrom`, which every module/file entry point calls exactly
    /// once before consuming a token, so numbering restarts per module rather
    /// than accumulating across the files of a multi-source program. Lives here
    /// rather than in a module-level `let mutable` for the same reason as the
    /// rest of this state: concurrent parses would otherwise interleave their
    /// numbering and hand two files the same `__exprN`.
    member val TopExprCounter : int = 0 with get, set
    /// DepthAt.[i]: how many (, [, { are open before the token with index i
    /// (a closer counts at its opener's depth). Rebuilt by `setEofFrom`.
    member val DepthAt : int[] = [||] with get, set
    /// The delimiter depth of the inline lambda body being parsed, or -1.
    /// An inline body extends through Apply-level operators only; the looser
    /// ones (`|>`, `<&>`, `>>=`, ...) at THIS depth end it even when reached
    /// through a nested if/else, match arm or let inside the body. See
    /// `bodyCapped` and formalism §15.1.
    member val BodyCapDepth : int = -1 with get, set
    /// Column and delimiter depth of the first token of the statement being
    /// parsed (0 / -1 outside any statement loop). An operator-led line at
    /// that depth continues the statement only when indented PAST this column
    /// (`continuationAllowed`, formalism §15.1).
    member val StmtCol : int = 0 with get, set
    member val StmtDepth : int = -1 with get, set

/// This thread's `ParseState`, created on first touch. A thread that never
/// parses never allocates one.
[<AbstractClass; Sealed>]
type internal PS =
    [<System.ThreadStatic; DefaultValue>]
    static val mutable private cur : ParseState
    static member Cur : ParseState =
        if isNull PS.cur then PS.cur <- ParseState()
        PS.cur

let internal setEofFrom (tokens: Token list) =
    let st = PS.Cur
    st.TopExprCounter <- 0
    match List.tryLast tokens with
    | Some t -> st.LastEnd <- (t.EndLine, t.EndCol)
    | None -> st.LastEnd <- (0, 0)
    // Rebuild the span tables for exactly the list the parser will consume.
    let n = match List.tryLast tokens with Some t -> t.Index + 1 | None -> 0
    st.IndexCount <- n
    let ends : struct (int * int)[] = Array.zeroCreate n
    let meaningful : bool[] = Array.zeroCreate n
    for t in tokens do
        if t.Index >= 0 && t.Index < n then
            ends[t.Index] <- struct (t.EndLine, t.EndCol)
            meaningful[t.Index] <- (match t.Kind with TokNewline | TokSemi -> false | _ -> true)
    let last : int[] = Array.zeroCreate (n + 1)
    last[0] <- -1
    for i in 0 .. n - 1 do
        last[i + 1] <- (if meaningful[i] then i else last[i])
    st.EndAt <- ends
    st.LastMeaning <- last
    let depthAt : int[] = Array.zeroCreate n
    let mutable d = 0
    for t in tokens do
        if t.Index >= 0 && t.Index < n then
            match t.Kind with
            | TokLParen | TokLBracket | TokLBrace ->
                depthAt[t.Index] <- d
                d <- d + 1
            | TokRParen | TokRBracket | TokRBrace ->
                d <- max 0 (d - 1)
                depthAt[t.Index] <- d
            | _ -> depthAt[t.Index] <- d
    st.DepthAt <- depthAt
    st.BodyCapDepth <- -1
    st.StmtCol <- 0
    st.StmtDepth <- -1

// Basic Combinators

let success value remaining : ParseResult<'T> = Ok (value, remaining)

/// Generic parse error (BL1999), end defaults to a point at line:col.
let error msg line col : ParseResult<'T> =
    Error { Message = msg; Line = line; Col = col; EndLine = line; EndCol = col; Code = "BL1999"; Committed = false }

/// Coded parse error with a caller-supplied BLxxxx code; point end at line:col.
let errorC code msg line col : ParseResult<'T> =
    Error { Message = msg; Line = line; Col = col; EndLine = line; EndCol = col; Code = code; Committed = false }

/// Coded parse error with an explicit end span.
let errorFull code msg line col endLine endCol : ParseResult<'T> =
    Error { Message = msg; Line = line; Col = col; EndLine = endLine; EndCol = endCol; Code = code; Committed = false }

/// A coded parse error over `span` that no enclosing list parser swallows
/// (`isHardParseError`): the construct was recognized before it went wrong.
let internal errorCommitted code msg (span: Span) : ParseResult<'T> =
    Error { Message = msg; Line = span.StartLine; Col = span.StartCol; EndLine = span.EndLine; EndCol = span.EndCol
            Code = code; Committed = true }

/// ParseError -> unified Diagnostic. The file is supplied by the parse
/// entry point (the error record does not carry it).
let diagnosticOfParseError (file: string option) (e: ParseError) : Blade.Diagnostics.Diagnostic =
    let span : Span =
        { StartLine = e.Line; StartCol = e.Col
          EndLine = e.EndLine; EndCol = e.EndCol; File = file }
    Blade.Diagnostics.mkError e.Code Blade.Diagnostics.PhParse span e.Message

/// Unexpected-EOF error (BL1002) reported at the end of the last token.
let errorEof msg : ParseResult<'T> =
    let (l, c) = PS.Cur.LastEnd
    Error { Message = msg; Line = l; Col = c; EndLine = l; EndCol = c; Code = "BL1002"; Committed = false }

/// Human-readable rendering of a token kind for error messages, e.g.
///   keyword 'let'   '('   identifier 'foo'   integer literal 42   end of file
/// Avoids leaking raw DU constructor names (TokLParen, TokKeyword, etc).
let private keywordText =
    // Reverse of Lexer.keywords (a Map string->Keyword): canonical spelling per keyword.
    keywords |> Map.toList |> List.map (fun (s, k) -> (k, s)) |> Map.ofList
let describeToken (kind: TokenKind) : string =
    match kind with
    | TokInt v -> $"integer literal {v}"
    | TokWideInt v -> $"integer literal {v}"
    | TokFloat (v, _) -> sprintf "float literal %g" v
    | TokString s -> $"string literal \"{s}\""
    | TokChar c -> $"character literal '{c}'"
    | TokBool b -> sprintf "boolean literal %b" b
    | TokIdent n -> $"identifier '{n}'"
    | TokKeyword kw ->
        match Map.tryFind kw keywordText with
        | Some s -> $"keyword '{s}'"
        | None -> $"keyword {Blade.StableKey.text (box kw)}"
    | TokOp s -> $"'{s}'"
    | TokNamedInfix s -> $"operator ':{s}:'"
    | TokLParen -> "'('"
    | TokRParen -> "')'"
    | TokLBracket -> "'['"
    | TokRBracket -> "']'"
    | TokLBrace -> "'{'"
    | TokRBrace -> "'}'"
    | TokComma -> "','"
    | TokSemi -> "';'"
    | TokColon -> "':'"
    | TokColonColon -> "'::'"
    | TokDot -> "'.'"
    | TokDotDot -> "'..'"
    | TokPipe -> "'|'"
    | TokUnderscore -> "'_'"
    | TokAt -> "'@'"
    | TokHash -> "'#'"
    | TokQuestion -> "'?'"
    | TokNewline -> "end of line"
    | TokEOF -> "end of file"
    | TokError s -> $"invalid token ({s})"

/// Is this lexer error message one of `scanNumber`'s? Those are reported as
/// BL0003 (invalid numeric literal) with the lexer's own wording.
let isNumericLexError (msg: string) : bool =
    msg.StartsWith "Invalid numeric literal" || msg.StartsWith "Invalid integer"
    || msg.StartsWith "Invalid float"

let currentPos (tokens: Token list) =
    match tokens with
    | t :: _ -> t.Line, t.Col
    | [] -> PS.Cur.LastEnd

/// ROUND 6 (rules 2-3): the removed spellings, refused with a steer. Only
/// bit-sized numeric type names remain, and booleans are `true` / `false`.
let widthlessTypeMessage (name: string) : string =
    match name with
    | "Int" -> "`Int` has no width: write `Int32` or `Int64`"
    | "Double" -> "`Double` is not a Blade type: write `Float64`"
    | _ -> "`Float` has no width: write `Float32` or `Float64`"

let isWidthlessTypeName (name: string) : bool =
    match name with
    | "Int" | "Float" | "Double" -> true
    | _ -> false

let capitalBoolMessage (name: string) : string =
    let lower = name.ToLowerInvariant()
    $"`{name}` is spelled `{lower}` in Blade: the booleans are `true` and `false`"

/// End position (line, col) of the last meaningful (non-terminator) token
/// consumed advancing from `before` to `after` (`after` must be a suffix of
/// `before`). Newline/semi terminators are excluded so the span stops at the
/// statement's real end rather than overshooting to the next token's start.
/// Falls back to the given start position when nothing was consumed.
///
/// O(1): `before` and `after` are suffixes of one token stream, so the tokens
/// consumed are exactly the index range [before.Head.Index, after.Head.Index)
/// and the answer is a lookup in the tables `setEofFrom` built. The slow
/// list-walking form is kept as a fallback for a token list the tables do not
/// describe (indices out of range -- a caller that parsed without going
/// through an entry point), so the result is identical either way.
let private consumedEndSlow (before: Token list) (after: Token list) (fallbackLine: int) (fallbackCol: int) : int * int =
    let n = List.length before - List.length after
    if n <= 0 then (fallbackLine, fallbackCol)
    else
        let meaningful =
            before
            |> List.truncate n
            |> List.filter (fun t -> match t.Kind with TokNewline | TokSemi -> false | _ -> true)
        match List.tryLast meaningful with
        | Some t -> (t.EndLine, t.EndCol)
        | None -> (fallbackLine, fallbackCol)

let consumedEnd (before: Token list) (after: Token list) (fallbackLine: int) (fallbackCol: int) : int * int =
    match before with
    | [] -> (fallbackLine, fallbackCol)   // nothing to consume: n <= 0
    | b :: _ ->
        let st = PS.Cur
        let bi = b.Index
        // Everything consumed (`after` empty) reads as "one past the last token".
        let ai = match after with a :: _ -> a.Index | [] -> st.IndexCount
        if bi < 0 || bi >= st.IndexCount || ai < 0 || ai > st.IndexCount then
            consumedEndSlow before after fallbackLine fallbackCol
        elif ai <= bi then (fallbackLine, fallbackCol)
        else
            let j = st.LastMeaning[ai]
            if j >= bi then
                let struct (l, c) = st.EndAt[j]
                (l, c)
            else (fallbackLine, fallbackCol)

/// Build a Span from a single token, stamped with the current file.
let spanOfToken (t: Token) : Span =
    { StartLine = t.Line; StartCol = t.Col; EndLine = t.EndLine; EndCol = t.EndCol; File = PS.Cur.File }

/// Span of the head token of `tokens` (single-token productions: ExprVar,
/// ExprLit, PatVar, keyword atoms). noSpan when the list is empty (unreachable
/// for the call sites, which already matched a `Some` head).
let internal headSpan (tokens: Token list) : Span =
    match tokens with
    | t :: _ -> spanOfToken t
    | [] -> noSpan

/// A literal expression built from the head token. A FLOAT literal records,
/// for its span, whether its spelling denotes a value its double does not hold
/// (R19: Ast.DegenerateFloatLiterals, read by every literal-fit judgment).
let internal mkLitExpr (tokens: Token list) (lit: Literal) : Expr =
    let sp = headSpan tokens
    (match tokens with
     | { Kind = TokFloat (_, spelling) } :: _ -> DegenerateFloatLiterals.record sp spelling
     | { Kind = TokWideInt _ } :: _ -> WideIntLiterals.record sp
     | _ -> ())
    mkExpr sp (ExprLit lit)

/// Real span for a multi-token production: from the first token of `startToks`
/// to the last meaningful token consumed reaching `remaining`. The natural
/// range for delimited/keyword-led forms (calls, blocks, formers).
let internal rangeSpan (startToks: Token list) (remaining: Token list) : Span =
    let sL, sC = currentPos startToks
    let eL, eC = consumedEnd startToks remaining sL sC
    { StartLine = sL; StartCol = sC; EndLine = eL; EndCol = eC; File = PS.Cur.File }

/// Build an Expr whose span covers the production from `startToks` to `remaining`.
let internal mkE (startToks: Token list) (remaining: Token list) (kind: ExprKind) : Expr =
    mkExpr (rangeSpan startToks remaining) kind

/// Build a Pattern whose span covers the production from `startToks` to `remaining`.
let internal mkP (startToks: Token list) (remaining: Token list) (kind: PatternKind) : Pattern =
    mkPat (rangeSpan startToks remaining) kind

/// Expected-token error: `expected` is the wanted kind, `tokens` the stream
/// (head = actual token, empty = EOF). Humanized message + BL1001, except
/// "got end of file" which is classified BL1002.
let expectedError (expected: TokenKind) (tokens: Token list) : ParseResult<'T> =
    let msg actual = $"Expected {describeToken expected} but got {describeToken actual}"
    match tokens with
    | t :: _ when t.Kind = TokEOF -> errorFull "BL1002" (msg TokEOF) t.Line t.Col t.EndLine t.EndCol
    | t :: _ -> errorFull "BL1001" (msg t.Kind) t.Line t.Col t.EndLine t.EndCol
    | [] ->
        let (l, c) = PS.Cur.LastEnd
        errorFull "BL1002" (msg TokEOF) l c l c

let peek (tokens: Token list) =
    match tokens with
    | t :: _ -> Some t.Kind
    | [] -> None

/// Peek, skipping any leading newlines
let advance (tokens: Token list) =
    match tokens with
    | _ :: rest -> rest
    | [] -> []

/// Skip all leading newlines
let rec skipNL (tokens: Token list) =
    match tokens with
    | t :: rest when t.Kind = TokNewline -> skipNL rest
    | _ -> tokens

/// Is this token an infix combinator operator that can never start a statement?
/// Used for implicit line continuation: if a line starts with one of these,
/// it's a continuation of the previous expression.
let isCombinatorOp (kind: TokenKind) : bool =
    match kind with
    | TokOp "|>" | TokOp "|@>"
    | TokOp "<@>" | TokOp "<$>"
    | TokOp "<&>" | TokOp "<&!>"
    | TokOp "<|>" | TokOp "<|:>"
    | TokOp ">>=" | TokOp ">>@" | TokOp "@>>" | TokOp ">>"
    | TokOp "<*>" -> true
    | _ -> false

/// Consume `.segment` runs after a leading identifier in TYPE position,
/// joining them into one dotted name. The only qualified type paths today are
/// the type-provider axis types (`store.index.y`), resolved through the
/// ordinary TypeDefs lookup under that joined key (the same trick StaticEval
/// uses to key qualified statics, "Module.name"). `..` lexes as its own
/// TokDotDot, so a range can never be swallowed here.
let rec parseDottedTypeName (name: string) (tokens: Token list) : string * Token list =
    match peek tokens with
    | Some TokDot ->
        let afterDot = advance tokens
        match peek afterDot with
        | Some (TokIdent seg) -> parseDottedTypeName (name + "." + seg) (advance afterDot)
        | _ -> (name, tokens)
    | _ -> (name, tokens)

/// A binary operator of the arithmetic / comparison / logical ladders. Like
/// the combinators, a line that OPENS with one continues the expression on the
/// line above (formalism §15.1). Inside (), [] and {} the lexer drops newlines,
/// so there this was always the reading; this makes top level and braceless
/// bodies agree with it (and with the notebook splitter, which already treats
/// every operator-led line as a continuation). `-` is included: a line that
/// begins `- b` subtracts, so a statement cannot open with a unary minus right
/// after another statement -- write `(-b)`. `!` is prefix-only and excluded.
let private infixContinuationOps =
    set [ "+"; "-"; "*"; "/"; "%"; "^"; "=="; "!="; "<"; "<="; ">"; ">="; "&&"; "||"
          "[+]"; "[-]"; "[*]"; "[/]"; "[%]"; "[^]"
          "[==]"; "[!=]"; "[<]"; "[<=]"; "[>]"; "[>=]"; "[&&]"; "[||]" ]

let isInfixContinuationOp (kind: TokenKind) : bool =
    match kind with
    | TokOp op -> infixContinuationOps.Contains op
    | TokColonColon | TokDotDot -> true
    | _ -> false

/// Is `t` the first token on its source line? Answered from the span tables,
/// because inside (), [] and {} the lexer has dropped the newline tokens.
let startsLine (t: Token) : bool =
    let st = PS.Cur
    if t.Index <= 0 || t.Index >= st.IndexCount then true
    else
        let j = st.LastMeaning[t.Index]
        if j < 0 then true
        else
            let struct (endLine, _) = st.EndAt[j]
            endLine < t.Line

/// May the operator token `t` continue the expression before it? Always,
/// unless it OPENS a line at the depth of the enclosing statement at or left
/// of the statement's first column: `let y = x` over a column-1 `- 3` is not
/// a continuation (and `statementLeadingOperatorError` refuses the line),
/// while an indented `    - 3` is. Inside parentheses/brackets opened within
/// the statement a line break is always just whitespace.
let continuationAllowed (t: Token) : bool =
    let st = PS.Cur
    if st.StmtCol <= 0 || t.Index < 0 || t.Index >= st.DepthAt.Length then true
    elif st.DepthAt[t.Index] <> st.StmtDepth then true
    elif not (startsLine t) then true
    else t.Col > st.StmtCol

let peekContinuation (tokens: Token list) : TokenKind option * Token list =
    let skipped = skipNL tokens
    match skipped with
    | t :: _ when isCombinatorOp t.Kind -> (Some t.Kind, skipped)
    | t :: _ when isInfixContinuationOp t.Kind ->
        if continuationAllowed t then (Some t.Kind, skipped) else (None, tokens)
    | _ -> (peek tokens, tokens)

/// Run `parse` as one statement starting at `tokens`' head: records its column
/// and depth for `continuationAllowed`, restoring the enclosing statement's
/// on the way out (error path included).
let asStatement (tokens: Token list) (parse: unit -> ParseResult<'a>) : ParseResult<'a> =
    let st = PS.Cur
    let savedCol, savedDepth = st.StmtCol, st.StmtDepth
    (match tokens with
     | t :: _ when t.Index >= 0 && t.Index < st.DepthAt.Length ->
         st.StmtCol <- t.Col
         st.StmtDepth <- st.DepthAt[t.Index]
     | _ ->
         st.StmtCol <- 0
         st.StmtDepth <- -1)
    try parse ()
    finally
        st.StmtCol <- savedCol
        st.StmtDepth <- savedDepth

/// A statement that OPENS with a binary operator, after another statement:
/// the line sat at the statement column, so `continuationAllowed` declined to
/// join it to the line above. Refused rather than read as a new statement --
/// for `-` that reading (a printed / discarded negation) is almost never what
/// was meant, and for the other operators there is no reading at all.
let statementLeadingOperatorError (tokens: Token list) : ParseResult<'a> option =
    match tokens with
    | t :: _ when isInfixContinuationOp t.Kind && startsLine t ->
        let op = match t.Kind with TokOp o -> o | TokColonColon -> "::" | _ -> ".."
        let hint =
            if op = "-" then " To start a new statement with a negation, parenthesize it: `(-x)`."
            else ""
        Some (errorFull "BL1001"
                ($"A line starting with `{op}` continues the expression above only when it is indented past the start of that statement; "
                 + $"this one is not, so it would begin a new statement with a binary operator. Indent the line to continue the expression.{hint}")
                t.Line t.Col t.EndLine t.EndCol)
    | _ -> None

/// Does the head token sit at the depth of the inline lambda body being
/// parsed? If so, an operator looser than `<@>` there ENDS the body: it
/// belongs to the expression the lambda is part of (formalism §15.1).
let bodyCapped (tokens: Token list) : bool =
    let st = PS.Cur
    st.BodyCapDepth >= 0
    && (match tokens with
        | t :: _ when t.Index >= 0 && t.Index < st.DepthAt.Length ->
            st.DepthAt[t.Index] = st.BodyCapDepth
        | _ -> false)

/// Parse an inline lambda body under the cap (see `bodyCapped`), restoring
/// the enclosing cap afterwards -- on the error path too.
let withBodyCap (tokens: Token list) (parse: unit -> ParseResult<'a>) : ParseResult<'a> =
    let st = PS.Cur
    let saved = st.BodyCapDepth
    st.BodyCapDepth <-
        (match tokens with
         | t :: _ when t.Index >= 0 && t.Index < st.DepthAt.Length -> st.DepthAt[t.Index]
         | _ -> -1)
    try parse ()
    finally st.BodyCapDepth <- saved

/// Lift the cap for a sub-expression that a KEYWORD bounds -- an `if`'s
/// condition (ends at `then`) and then-branch (ends at `else`), a `match`
/// scrutinee (ends at `with`), a non-final match arm (ends at the next `|`).
/// A loose operator there cannot be the lambda's own.
let withoutBodyCap (parse: unit -> ParseResult<'a>) : ParseResult<'a> =
    let st = PS.Cur
    let saved = st.BodyCapDepth
    st.BodyCapDepth <- -1
    try parse ()
    finally st.BodyCapDepth <- saved

let expect kind (tokens: Token list) : ParseResult<Token> =
    match tokens with
    | t :: rest when t.Kind = kind -> Ok (t, rest)
    | _ -> expectedError kind tokens

/// The comma before the next argument of a keyword builtin (`sort`, `mask`, ...).
/// A `)` there is a missing argument, not a missing comma: `usage` says which
/// argument the builtin takes and how it is written. Same code and span as the
/// plain `expect`, which every other token still reports through.
let internal expectNextArg (usage: string) (tokens: Token list) : ParseResult<Token> =
    match tokens with
    | t :: _ when t.Kind = TokRParen -> errorCommitted "BL1001" usage (spanOfToken t)
    | _ -> expect TokComma tokens

let expectIdent (tokens: Token list) : ParseResult<string> =
    match tokens with
    | t :: rest ->
        match t.Kind with
        | TokIdent name -> Ok (name, rest)
        | TokEOF -> errorFull "BL1002" $"Expected identifier but got {describeToken TokEOF}" t.Line t.Col t.EndLine t.EndCol
        | _ -> errorFull "BL1001" $"Expected identifier but got {describeToken t.Kind}" t.Line t.Col t.EndLine t.EndCol
    | [] -> errorEof "Expected identifier but got end of file"

/// Expect a closing > for type parameters. Handles >> by splitting: consume
/// one > and leave one > (the standard Rust/Java7+/C# resolution of the
/// >> shift-vs-two-type-closes ambiguity).
let expectGt (tokens: Token list) : ParseResult<unit> =
    match tokens with
    | t :: rest when t.Kind = TokOp ">" ->
        Ok ((), rest)
    | t :: rest when t.Kind = TokOp ">>" ->
        // Split >>: consume first >, leave second > with adjusted position
        let remainingGt = { t with Kind = TokOp ">"; Col = t.Col + 1; Length = 1 }
        Ok ((), remainingGt :: rest)
    | t :: _ when t.Kind = TokEOF -> errorFull "BL1002" $"Expected '>' but got {describeToken TokEOF}" t.Line t.Col t.EndLine t.EndCol
    | t :: _ -> errorFull "BL1001" $"Expected '>' but got {describeToken t.Kind}" t.Line t.Col t.EndLine t.EndCol
    | [] -> errorEof "Expected '>' but got end of file"

// Bind operator for chaining parsers.
// TAILCALLS-OFF: INLINE, with the continuation inlined into the call site. Out of line, the parser's
// list loops (`loop acc toks = p toks >>= fun x rest -> loop (x :: acc) rest`: a module's declarations,
// a block's statements, a left-associative operator chain, a pipeline) each went through this operator
// and a closure per element: one tail call reused the frame, and with tail calls off it was two frames
// per element, so a long list overflowed. Inlined, the loop's call to itself is a direct self tail call,
// which F# compiles to a jump whatever the tail-call setting.
let inline (>>=) (result: ParseResult<'a>) ([<InlineIfLambda>] f: 'a -> Token list -> ParseResult<'b>) : ParseResult<'b> =
    match result with
    | Ok (v, rest) -> f v rest
    | Error e -> Error e

// Forward reference for body parser (inline or block)
let parseBodyRef : (Token list -> ParseResult<Expr>) ref = ref (fun _ -> Error { Message = "Not initialized"; Line = 0; Col = 0; EndLine = 0; EndCol = 0; Code = "BL1999"; Committed = false })
let parseBody tokens = parseBodyRef.Value tokens

// Active Patterns for Token Classification (sorted by precedence). The
// (mode, op) pair returned by most of these is (Elementwise | Outer, BinOp).
[<return: Struct>]
let (|LiteralTok|_|) tok =
    match tok with
    | TokInt v -> ValueSome (LitInt v)
    | TokWideInt v -> ValueSome (LitInt (int64 v))
    | TokFloat (v, _) -> ValueSome (LitFloat v)
    | TokBool v -> ValueSome (LitBool v)
    | TokString v -> ValueSome (LitString v)
    | TokChar v -> ValueSome (LitChar v)
    | _ -> ValueNone

let (|PipelineOp|_|) = function
    | TokOp "|>" -> true
    | _ -> false

[<return: Struct>]
let (|ChoiceOp|_|) tok =
    match tok with
    | TokOp "<|>" -> ValueSome OpChoice
    | TokOp "<|:>" -> ValueSome OpFallback
    | _ -> ValueNone

[<return: Struct>]
let (|ParallelOp|_|) tok =
    match tok with
    | TokOp "<&>" -> ValueSome OpParallel
    | TokOp "<&!>" -> ValueSome OpFusion
    | _ -> ValueNone

[<return: Struct>]
let (|BindOp|_|) tok =
    match tok with
    | TokOp ">>=" -> ValueSome OpBind
    | TokOp ">>@" -> ValueSome OpComposeObj
    | TokOp "@>>" -> ValueSome OpComposeMeth
    | _ -> ValueNone

[<return: Struct>]
let (|ApplyOp|_|) tok =
    match tok with
    | TokOp "<@>" -> ValueSome OpApply
    | TokOp "<$>" -> ValueSome OpFunctor
    | _ -> ValueNone

[<return: Struct>]
let (|ArrayProductOp|_|) tok =
    match tok with
    | TokOp "<*>" -> ValueSome OpArrayProd
    | _ -> ValueNone

[<return: Struct>]
let (|OrOp|_|) tok =
    match tok with
    | TokOp "||" -> ValueSome (Elementwise, OpOr)
    | TokOp "[||]" -> ValueSome (Outer, OpOr)
    | _ -> ValueNone

[<return: Struct>]
let (|AndOp|_|) tok =
    match tok with
    | TokOp "&&" -> ValueSome (Elementwise, OpAnd)
    | TokOp "[&&]" -> ValueSome (Outer, OpAnd)
    | _ -> ValueNone

[<return: Struct>]
let (|EqualityOp|_|) tok =
    match tok with
    | TokOp "==" -> ValueSome (Elementwise, OpEq)
    | TokOp "!=" -> ValueSome (Elementwise, OpNeq)
    | TokOp "[==]" -> ValueSome (Outer, OpEq)
    | TokOp "[!=]" -> ValueSome (Outer, OpNeq)
    | _ -> ValueNone

[<return: Struct>]
let (|ComparisonOp|_|) tok =
    match tok with
    | TokOp "<" -> ValueSome (Elementwise, OpLt)
    | TokOp "<=" -> ValueSome (Elementwise, OpLe)
    | TokOp ">" -> ValueSome (Elementwise, OpGt)
    | TokOp ">=" -> ValueSome (Elementwise, OpGe)
    | TokOp "[<]" -> ValueSome (Outer, OpLt)
    | TokOp "[<=]" -> ValueSome (Outer, OpLe)
    | TokOp "[>]" -> ValueSome (Outer, OpGt)
    | TokOp "[>=]" -> ValueSome (Outer, OpGe)
    | _ -> ValueNone

[<return: Struct>]
let (|AdditiveOp|_|) tok =
    match tok with
    | TokOp "+" -> ValueSome (Elementwise, OpAdd)
    | TokOp "-" -> ValueSome (Elementwise, OpSub)
    | TokOp "[+]" -> ValueSome (Outer, OpAdd)
    | TokOp "[-]" -> ValueSome (Outer, OpSub)
    | _ -> ValueNone

[<return: Struct>]
let (|MultiplicativeOp|_|) tok =
    match tok with
    | TokOp "*" -> ValueSome (Elementwise, OpMul)
    | TokOp "/" -> ValueSome (Elementwise, OpDiv)
    | TokOp "%" -> ValueSome (Elementwise, OpMod)
    | TokOp "[*]" -> ValueSome (Outer, OpMul)
    | TokOp "[/]" -> ValueSome (Outer, OpDiv)
    | TokOp "[%]" -> ValueSome (Outer, OpMod)
    | _ -> ValueNone

[<return: Struct>]
let (|PowerOp|_|) tok =
    match tok with
    | TokOp "^" -> ValueSome (Elementwise, OpCaret)
    | TokOp "[^]" -> ValueSome (Outer, OpCaret)
    | _ -> ValueNone

[<return: Struct>]
let (|UnaryOp|_|) tok =
    match tok with
    | TokOp "-" -> ValueSome OpNeg
    | TokOp "!" -> ValueSome OpNot
    | _ -> ValueNone

// Helper Combinators

let optional parser (tokens: Token list) =
    match parser tokens with
    | Ok (v, rest) -> Ok (Some v, rest)
    | Error _ -> Ok (None, tokens)

let many parser (tokens: Token list) =
    let rec loop acc toks =
        match parser toks with
        | Ok (v, rest) -> loop (v :: acc) rest
        | Error _ -> Ok (List.rev acc, toks)
    loop [] tokens

/// Errors that `sepBy` (and the let-annotation slot) must PROPAGATE rather
/// than treat as "the list ends here". A code qualifies only if it can be
/// raised exclusively after the parse has committed -- BL1004 fires only once
/// the two-token lookahead `Tuple <` has matched in TYPE position, so there
/// is no legitimate backtrack it could be cutting off. Without this the
/// precise diagnostic is swallowed and the caller re-reports far away
/// ("Expected ')' but got identifier 't'" at the parameter NAME).
/// BL1003 qualifies for the same reason: every site that raises it is a
/// REMOVED/RELOCATED-CONSTRUCT steer (the imperative `for`, `if` on a
/// recursive-array arm, `while` on an ordinary one), fired only after the
/// distinctive token sequence has already been consumed. There is no
/// production that could still succeed from there, so a swallowed BL1003 is
/// always a curated message traded for a generic one. Any other code qualifies
/// site by site, by being raised through `errorCommitted`.
let isHardParseError (e: ParseError) : bool = e.Committed || e.Code = "BL1004" || e.Code = "BL1003"

let sepBy parser sep (tokens: Token list) =
    match parser tokens with
    | Error e when isHardParseError e -> Error e
    | Error _ -> Ok ([], tokens)
    | Ok (first, rest) ->
        let rec loop acc toks =
            match expect sep toks with
            | Error _ -> Ok (List.rev acc, toks)
            | Ok (_, afterSep) ->
                match parser afterSep with
                | Ok (v, rest') -> loop (v :: acc) rest'
                | Error e when isHardParseError e -> Error e
                | Error _ -> Ok (List.rev acc, toks)
        loop [first] rest

// Forward Reference for Expression Parser

// The only forward reference we need - expressions can be nested
let parseExprRef : (Token list -> ParseResult<Expr>) ref = 
    ref (fun _ -> Blade.Failure.internalError "parser" "parseExpr not initialized")

let parseExpr tokens = parseExprRef.Value tokens

// Simple expression parser for type arguments (stops at > and ,); multiplicative binds tighter than additive.

/// For-in range header context. A `for x in RANGE { body }` statement's range
/// expression is always followed by the loop-body brace, so a bare identifier
/// meeting `{` there is the start of the body, not a struct literal -- without
/// this, `for k in 0..n {` misparses as struct construction `n { ... }`. The
/// flag suppresses struct-literal parsing at the top nesting level of the
/// range expression only; delimited sub-expressions (parens, call arguments,
/// index brackets) restore it, so `for p in f(Point { x = 1 })` stays
/// expressible. AsyncLocal mirrors the compiler's other context cells
/// (parse-parallel safety).
let internal noStructLiteralCtx = new System.Threading.AsyncLocal<bool>()

/// Run a sub-parse with struct literals re-enabled (delimited context).
let internal allowingStructLiterals (parse: unit -> ParseResult<'a>) : ParseResult<'a> =
    let saved = noStructLiteralCtx.Value
    noStructLiteralCtx.Value <- false
    let r = parse ()
    noStructLiteralCtx.Value <- saved
    r

/// Run a sub-parse with struct literals suppressed (for-in range header).
let internal suppressingStructLiterals (parse: unit -> ParseResult<'a>) : ParseResult<'a> =
    let saved = noStructLiteralCtx.Value
    noStructLiteralCtx.Value <- true
    let r = parse ()
    noStructLiteralCtx.Value <- saved
    r

/// A STATIC PAYLOAD: what stands inside `Idx<..>`, `halo<I, ..>`, `IrrepsIdx<..>`. Names, literals, tuples, arrays,
/// arithmetic, and CALLS -- `rank(xs)`, `extents(xs)[1]`, `triangle(n)`, `arity(p)` (decision G864) -- whatever the one
/// static evaluator folds (formalism 5.4). The closing `>` ends it, so a bare comparison is not read here; inside
/// parentheses or brackets nothing can close the `<`, and the whole of `parseSimpleEnclosed` may stand there.
let rec parseSimpleExpr (tokens: Token list) : ParseResult<Expr> =
    parseSimpleAdditive tokens

/// A static payload between parentheses or brackets -- a call's argument, a group, a subscript: also comparisons, `&&`,
/// `||` and `if c then a else b`.
and parseSimpleEnclosed (tokens: Token list) : ParseResult<Expr> =
    let level (op: TokenKind -> BinOp option) (next: Token list -> ParseResult<Expr>) (tokens: Token list) =
        next tokens >>= fun left rest ->
        let rec loop acc toks =
            match peek toks |> Option.bind op with
            | Some o ->
                advance toks |> next >>= fun right remaining ->
                loop (mkExpr (mergeSpan acc.Span right.Span) (ExprBinOp (Elementwise, o, acc, right))) remaining
            | None -> success acc toks
        loop left rest
    match peek tokens with
    | Some (TokKeyword KwIf) ->
        advance tokens |> parseSimpleEnclosed >>= fun cond afterCond ->
        expect (TokKeyword KwThen) afterCond >>= fun _ afterThen ->
        parseSimpleEnclosed afterThen >>= fun yes afterYes ->
        expect (TokKeyword KwElse) afterYes >>= fun _ afterElse ->
        parseSimpleEnclosed afterElse >>= fun no remaining ->
        success (mkE tokens remaining (ExprIf (cond, yes, no))) remaining
    | _ ->
        let comparison = level (function ComparisonOp (Elementwise, o) -> Some o | _ -> None) parseSimpleAdditive
        let equality = level (function EqualityOp (Elementwise, o) -> Some o | _ -> None) comparison
        let conjunction = level (function AndOp (Elementwise, o) -> Some o | _ -> None) equality
        level (function OrOp (Elementwise, o) -> Some o | _ -> None) conjunction tokens

and parseSimpleAdditive (tokens: Token list) : ParseResult<Expr> =
    parseSimpleMultiplicative tokens >>= fun left rest ->
    let rec loop acc toks =
        match peek toks with
        | Some (TokOp "+") ->
            advance toks |> parseSimpleMultiplicative >>= fun right remaining ->
            loop (mkExpr (mergeSpan acc.Span right.Span) (ExprBinOp (Elementwise, OpAdd, acc, right))) remaining
        | Some (TokOp "-") ->
            advance toks |> parseSimpleMultiplicative >>= fun right remaining ->
            loop (mkExpr (mergeSpan acc.Span right.Span) (ExprBinOp (Elementwise, OpSub, acc, right))) remaining
        | _ -> success acc toks
    loop left rest

and parseSimpleMultiplicative (tokens: Token list) : ParseResult<Expr> =
    parseSimplePrimary tokens >>= fun left rest ->
    let rec loop acc toks =
        match peek toks with
        | Some (TokOp "*") ->
            advance toks |> parseSimplePrimary >>= fun right remaining ->
            loop (mkExpr (mergeSpan acc.Span right.Span) (ExprBinOp (Elementwise, OpMul, acc, right))) remaining
        | Some (TokOp "/") ->
            advance toks |> parseSimplePrimary >>= fun right remaining ->
            loop (mkExpr (mergeSpan acc.Span right.Span) (ExprBinOp (Elementwise, OpDiv, acc, right))) remaining
        | Some (TokOp "%") ->
            advance toks |> parseSimplePrimary >>= fun right remaining ->
            loop (mkExpr (mergeSpan acc.Span right.Span) (ExprBinOp (Elementwise, OpMod, acc, right))) remaining
        | _ -> success acc toks
    loop left rest

and parseSimplePrimary (tokens: Token list) : ParseResult<Expr> =
    match peek tokens with
    | Some (TokOp "-") ->
        // Unary minus on a simple operand: needed for signed static payloads
        // such as halo<I, [-1, 0, 1]> (and negative EnumIdx keys). Binds
        // tighter than the additive/multiplicative loops, matching normal
        // unary-minus precedence; folds via StaticEval's OpNeg arm.
        advance tokens |> parseSimplePrimary >>= fun operand remaining ->
        success (negated (mergeSpan (headSpan tokens) operand.Span) operand) remaining
    | _ ->
    // POWER over a static payload (`Idx<N^2>`): the left-hand side of `^`
    // decides what it builds (formalism 4.1) -- a VALUE here, so an
    // arithmetic power. Binds tighter than unary minus and right-associative,
    // as in the full grammar (`-2^2` is -4, `2^3^2` is 2^9); the exponent is
    // itself a prefix operand, so `2^-1` parses (and refuses at the fold).
    parseSimpleAtom tokens >>= parseSimplePostfix >>= fun bse rest ->
    match peek rest with
    | Some (TokOp "^") ->
        advance rest |> parseSimplePrimary >>= fun ex remaining ->
        success (mkExpr (mergeSpan bse.Span ex.Span) (ExprBinOp (Elementwise, OpCaret, bse, ex))) remaining
    | _ -> success bse rest

/// A call `f(..)`, a subscript `offsets(1)`, a member `extents(xs)[1]` or `Lib.n`, of what stands before it.
and parseSimplePostfix (head: Expr) (tokens: Token list) : ParseResult<Expr> =
    let further remaining kind =
        let next = mkExpr (mergeSpan head.Span (rangeSpan tokens remaining)) kind
        (match kind with ExprApp ({ Kind = ExprVar n }, args) -> UserCasts.recordIfCast n args.Length next.Span | _ -> ())
        parseSimplePostfix next remaining
    match peek tokens with
    | Some TokLParen when (match head.Kind with ExprLit _ | ExprTuple _ | ExprArrayLit _ -> false | _ -> true) ->
        advance tokens |> sepBy parseSimpleEnclosed TokComma >>= fun args afterArgs ->
        expect TokRParen afterArgs >>= fun _ remaining ->
        further remaining (ExprApp (head, args))
    | Some TokLBracket when (match head.Kind with ExprLit _ -> false | _ -> true) ->
        advance tokens |> parseSimpleEnclosed >>= fun index afterIndex ->
        expect TokRBracket afterIndex >>= fun _ remaining ->
        further remaining (ExprTupleIndex (head, index))
    | Some TokDot ->
        advance tokens |> expectIdent >>= fun field remaining -> further remaining (ExprField (head, field))
    | _ -> success head tokens

and parseSimpleAtom (tokens: Token list) : ParseResult<Expr> =
    match peek tokens with
    | Some (LiteralTok lit) -> success (mkLitExpr tokens lit) (advance tokens)
    | Some (TokIdent name) -> success (mkExpr (headSpan tokens) (ExprVar name)) (advance tokens)
    // The two reads of a type (formalism 5.4).
    | Some (TokKeyword (KwRank | KwExtents as read)) ->
        advance tokens |> expect TokLParen >>= fun _ afterLParen ->
        parseSimpleEnclosed afterLParen >>= fun array afterArray ->
        expect TokRParen afterArray >>= fun _ remaining ->
        success (mkE tokens remaining (if read = KwRank then ExprRank array else ExprExtents array)) remaining
    | Some (TokKeyword KwArity) ->
        // `arity(p)` in a static payload position, e.g. `Idx<arity(args)>`:
        // the poly-pack former's extent (formalism 7.4). Resolves to a
        // literal at pack monomorphization (Ir.specializeFunction's IRArity rewrite).
        let afterArity = advance tokens
        expect TokLParen afterArity >>= fun _ afterLParen ->
        (match peek afterLParen with
         | Some (TokIdent packName) -> success packName (advance afterLParen)
         | _ ->
            let line, col = currentPos afterLParen
            error "Expected a pack parameter name in arity(...)" line col)
        >>= fun packName afterName ->
        expect TokRParen afterName >>= fun _ remaining ->
        success (mkE tokens remaining (ExprArity packName)) remaining
    | Some TokLParen ->
        // Parenthesized simple expression OR tuple of simple expressions --
        // the tuple form serves static index-type arguments whose payload is
        // tuple-structured (e.g. IrrepsIdx<[(0, 0, 2), (1, 1, 2)]>).
        advance tokens |> sepBy parseSimpleEnclosed TokComma >>= fun exprs afterExprs ->
        expect TokRParen afterExprs >>= fun _ remaining ->
        match exprs with
        | [] ->
            let line, col = currentPos tokens
            error "Expected simple expression inside parentheses" line col
        | [single] -> success single remaining
        | many -> success (mkE tokens remaining (ExprTuple many)) remaining
    | Some TokLBracket ->
        // Array literal inside simple expression context (e.g., EnumIdx<[1, 2, 3]>)
        advance tokens |> sepBy parseSimpleEnclosed TokComma >>= fun elems afterElems ->
        expect TokRBracket afterElems >>= fun _ remaining ->
        success (mkE tokens remaining (ExprArrayLit elems)) remaining
    | Some kind ->
        let line, col = currentPos tokens
        error $"Expected simple expression but got {describeToken kind}" line col
    | None ->
        errorEof "Expected expression but got end of file"

// Literal Parsing

let parseLiteral (tokens: Token list) : ParseResult<Literal> =
    match tokens with
    | t :: rest ->
        match t.Kind with
        | TokInt v -> success (LitInt v) rest
        | TokFloat (v, _) -> success (LitFloat v) rest
        | TokBool v -> success (LitBool v) rest
        | TokString v -> success (LitString v) rest
        | TokChar v -> success (LitChar v) rest
        | _ -> error "Expected literal" t.Line t.Col
    | [] -> errorEof "Expected literal but got end of file"

// Type Expression Parsing

/// Parse a rank expression (for T^r syntax)
/// Can be: integer literal, arity keyword, or simple identifier
let parseRankExpr (tokens: Token list) : ParseResult<Expr> =
    match peek tokens with
    | Some (TokInt n) ->
        success (mkExpr (headSpan tokens) (ExprLit (LitInt n))) (advance tokens)
    | Some (TokKeyword KwArity) ->
        let afterArity = advance tokens
        match peek afterArity with
        | Some TokLParen ->
            advance afterArity |> fun afterLParen ->
            match peek afterLParen with
            | Some (TokIdent paramName) ->
                advance afterLParen |> expect TokRParen >>= fun _ remaining ->
                success (mkE tokens remaining (ExprArity paramName)) remaining
            | _ ->
                let line, col = currentPos afterLParen
                error "Expected parameter name in arity()" line col
        | _ ->
            let line, col = currentPos afterArity
            error "arity requires parameter name: arity(paramName)" line col
    | Some (TokIdent name) ->
        success (mkExpr (headSpan tokens) (ExprVar name)) (advance tokens)
    | Some t ->
        let line, col = currentPos tokens
        error $"Expected rank expression (integer, arity, or identifier), got {describeToken t}" line col
    | None ->
        errorEof "Expected rank expression but got end of file"

/// Two-token lookahead for the tag wildcard `Base<_>`: TokUnderscore
/// immediately followed by `>` or `>>` (expectGt splits the latter). `_`
/// means "any tag" only when it is the sole type argument (same discipline
/// as `RaggedIdx<_>` below), so `_ + 1`, `_, x` etc. go to the ordinary
/// parsers. `tokens` is positioned just after the opening `<`.
let isTagWildcardArg (tokens: Token list) : bool =
    match tokens with
    | t1 :: t2 :: _ when
        t1.Kind = TokUnderscore &&
        (t2.Kind = TokOp ">" || t2.Kind = TokOp ">>") -> true
    | _ -> false

/// One argument of a type application `Base<...>`: an ordinary positional
/// type argument (a unit name, an index-type name, a type), or a named bound
/// argument `min=e` / `max=e` (formalism 2.4's bounded primitives).
type TypeArg =
    | TAPositional of TypeExpr
    | TANamed of name: string * value: Expr

/// Two-token lookahead for a named type argument: an identifier immediately
/// followed by `=`. At HEAD this shape is a hard parse error (the identifier
/// parses as a type name and the `=` then fails the `,`-or-`>` expectation),
/// so recognizing it is a strict widening of the grammar.
let isNamedTypeArg (tokens: Token list) : bool =
    match tokens with
    | t1 :: t2 :: _ ->
        t1.Kind.IsTokIdent && t2.Kind = TokOp "="
    | _ -> false

// Unit-expression grammar (shared by Unit-declaration right-hand sides and
// compound type-argument annotations like `Float<meter/second^2>`). Defined
// HERE, ahead of the parseTypeExpr group, because parseTypeArg routes into
// it; parseUnitDecl (further down) calls it too. A unit expression never
// contains `,` or `>`, so a sub-parse inside a type-argument list always
// stops cleanly before the enclosing constructor's delimiters.

/// Recover the EXACT rational a decimal literal denotes, from its shortest
/// round-trip spelling rather than from the binary double it parsed to:
/// `0.0254` is 254/10000, not the dyadic fraction that literal lands on.
/// "R" round-trips, so the digits recovered are exactly the ones that could
/// have been written. None for a non-finite or zero factor (caller rejects).
let rationalOfFloatLiteral (v: float) : (bigint * bigint) option =
    if System.Double.IsNaN v || System.Double.IsInfinity v || v = 0.0 then None
    else
        let s = v.ToString ("R", System.Globalization.CultureInfo.InvariantCulture)
        // Split off an exponent suffix first ("1.5E-05"), then the point.
        let mantissa, exp10 =
            match s.IndexOfAny [| 'e'; 'E' |] with
            | -1 -> s, 0
            | i -> s.Substring (0, i), int (s.Substring (i + 1))
        let neg = mantissa.StartsWith "-"
        let mantissa = if neg then mantissa.Substring 1 else mantissa
        let intPart, fracPart =
            match mantissa.IndexOf '.' with
            | -1 -> mantissa, ""
            | i -> mantissa.Substring (0, i), mantissa.Substring (i + 1)
        match System.Numerics.BigInteger.TryParse (intPart + fracPart) with
        | false, _ -> None
        | true, digits ->
            let num = if neg then -digits else digits
            // Net power of ten: fraction digits push down, the exponent
            // suffix pushes either way.
            let p = exp10 - fracPart.Length
            if p >= 0 then Some (num * System.Numerics.BigInteger.Pow (bigint 10, p), bigint 1)
            else Some (num, System.Numerics.BigInteger.Pow (bigint 10, -p))

