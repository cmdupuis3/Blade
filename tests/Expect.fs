// EXPECT-comment parsing and expected-vs-actual value comparison for the
// Blade test harness. Extracted verbatim from Main.fs (audit §2.3) so the
// value-checking rules are reviewable in isolation.
module Blade.Tests.Expect

open System
open System.Globalization

// ============================================================================
// Value Checking Infrastructure
// ============================================================================

/// THE float parser for this module — pins AND program output.
///
/// `Double.TryParse s` (the one-argument overload) parses in the CURRENT
/// culture. On any comma-decimal locale (de-DE, fr-FR, pt-BR, ...) that reads
/// `3.5` as 35 and rejects nothing, while the C++ side always prints
/// period-decimals: every differential value gate would then compare the wrong
/// numbers, or fail to parse at all and report "could not parse" for correct
/// output. A test harness's verdicts must not depend on the machine's regional
/// settings, so every parse in this file goes through here.
///
/// `NumberStyles.Float` (leading/trailing white, sign, decimal point, exponent)
/// deliberately EXCLUDES AllowThousands, which the one-argument overload
/// includes: no printed value or hand-written pin uses digit grouping, and
/// admitting it would let `[1,000]` parse as one element instead of failing as
/// the malformed two-element pin it is. Matches Benchmarks.fs's elapsed-time
/// parse, which is the pattern this file was supposed to follow.
/// The explicit Trim is redundant with AllowLeadingWhite/AllowTrailingWhite but
/// kept so every former call site (each of which trimmed first) is visibly
/// unchanged rather than relying on the NumberStyles flags to be equivalent.
///
/// An infinity is spelled `inf` / `-inf`, as every lane prints it. .NET reads
/// `nan` in any case but knows an infinity only as `Infinity`, so a pin
/// `x = -inf` was reported as malformed although the program prints exactly that
/// (isFloatSpelled and floatEquals had always allowed for it).
let internal tryParseInvariant (s: string) : float option =
    match s.Trim() with
    | "inf" | "+inf" -> Some Double.PositiveInfinity
    | "-inf" -> Some Double.NegativeInfinity
    | t ->
        match Double.TryParse(t, NumberStyles.Float, CultureInfo.InvariantCulture) with
        | true, v -> Some v
        | false, _ -> None

/// Where a "(rejects)" probe is required to be rejected.
///
/// A reject-probe asserts that the compiler REFUSES a program. Without a
/// pinned stage, "refused" degenerates into "something, somewhere, went
/// wrong" — a dead toolchain, garbage generated C++, or a runtime crash all
/// look identical to a deliberate rejection, and the probe reports green
/// while nothing was actually verified. Pinning the stage makes the probe
/// assert a specific compiler behaviour instead of mere failure:
///
///   RejectAtLower   — parse / typecheck / IR lowering must reject it.
///   RejectAtCodegen — lowering succeeds and codegen deliberately emits a
///                     `#error` guard, which the C++ compiler then hits.
///
/// Corpus syntax (one line, anywhere in the file):
///   // REJECT-AT: lower
///   // REJECT-AT: codegen
type RejectStage =
    | RejectAtLower
    | RejectAtCodegen

/// Read the `// REJECT-AT:` directive out of a test source.
///
/// The directive is optional: the overwhelming majority of reject-probes are
/// rejected during lowering, so an ABSENT directive means RejectAtLower. An
/// unrecognized value is NOT defaulted — silently reading `// REJECT-AT: lowr`
/// as "lower" would reintroduce exactly the class of bug the directive exists
/// to close, so a bad value is a corpus authoring error and fails loudly.
/// Repeated directives must agree, for the same reason.
let parseRejectStage (source: string) : RejectStage =
    let stages =
        source.Split([|'\n'; '\r'|], StringSplitOptions.RemoveEmptyEntries)
        |> Array.choose (fun line ->
            let trimmed = line.Trim()
            if trimmed.StartsWith("// REJECT-AT:") then
                Some (trimmed.Substring(13).Trim())
            else None)
        |> Array.toList
    match stages |> List.distinct with
    | [] -> RejectAtLower
    | [ one ] ->
        match one.ToLowerInvariant() with
        | "lower" -> RejectAtLower
        | "codegen" -> RejectAtCodegen
        | other ->
            failwith $"// REJECT-AT: '{other}' is not a known reject stage (expected 'lower' or 'codegen')"
    | many ->
        failwith $"""conflicting // REJECT-AT: directives in one test: {(String.concat ", " many)}"""

/// One numeric token of a pin or of program output: its value AND the text it
/// was written as. The text matters because the spelling is part of the value:
/// as in source, the decimal point is what tells a float from an integer
/// (docs/formalism.md 3.9 -- every lane prints a Float64 `2.0`, an Int64 `2`),
/// so a pin is type-faithful only if it is spelled the way its value prints.
type Num = { Value: float; Text: string }

/// Is this numeric token FLOAT-spelled? A decimal point or an exponent (`2.0`,
/// `.5`, `1e+20`), or one of the non-finite words (`nan`, `-nan`, `inf`,
/// `Infinity`) -- the forms a floating value prints as. Anything else (`2`,
/// `-3`) is INT-spelled.
let internal isFloatSpelled (text: string) : bool =
    let t = text.Trim().ToLowerInvariant()
    t.IndexOfAny([| '.'; 'e' |]) >= 0 || t.Contains "nan" || t.Contains "inf"

/// The spelling class of a token, for the failure message.
let private spellingClass (n: Num) : string =
    if isFloatSpelled n.Text then "a float" else "an int"

/// Parse one numeric token, keeping its (trimmed) text.
let internal tryParseNum (s: string) : Num option =
    tryParseInvariant s |> Option.map (fun v -> { Value = v; Text = s.Trim() })

/// Expected value for a variable
type ExpectedValue =
    | ExpectedScalar of string * Num
    | ExpectedBool of string * bool
    | ExpectedArray1D of string * Num list
    | ExpectedArray1DBool of string * bool list
    | ExpectedArray2D of string * Num list list
    | ExpectedComplex of string * Num * Num
    | ExpectedArray1DComplex of string * (Num * Num) list
    | ExpectedString of string * string
    | ExpectedArray1DString of string * string list
    /// A TUPLE or STRUCT print, `(1, 2.0, true)` / `P { a = 1.0, b = 2 }`,
    /// compared as exact text (whitespace-trimmed): the aggregate's literal
    /// spelling already fixes every component's form. A two-number tuple
    /// `(1, 2.0)` reads as a complex pin first, which checks the same values
    /// and spellings.
    | ExpectedAggregate of string * string

/// Split the BODY of a bracketed list at the commas that sit at nesting
/// depth zero, so `[0, 1], [20, 21]` yields the two row texts rather than
/// four element texts. Depth counts `[` and `(` alike, and commas inside a
/// quoted region are ignored, so this is safe for every list flavour the
/// EXPECT grammar admits.
let private splitTopLevelCommas (inner: string) : string list =
    let parts = ResizeArray<string>()
    let cur = System.Text.StringBuilder()
    let mutable depth = 0
    let mutable inQuotes = false
    let mutable escaped = false
    for c in inner do
        if escaped then
            cur.Append(c) |> ignore
            escaped <- false
        elif c = '\\' then
            cur.Append(c) |> ignore
            escaped <- true
        elif c = '"' then
            cur.Append(c) |> ignore
            inQuotes <- not inQuotes
        elif inQuotes then
            cur.Append(c) |> ignore
        else
            match c with
            | '[' | '(' ->
                depth <- depth + 1
                cur.Append(c) |> ignore
            | ']' | ')' ->
                depth <- depth - 1
                cur.Append(c) |> ignore
            | ',' when depth = 0 ->
                parts.Add(cur.ToString())
                cur.Clear() |> ignore
            | _ -> cur.Append(c) |> ignore
    if cur.Length > 0 then parts.Add(cur.ToString())
    parts |> List.ofSeq

/// Parse a bracketed float list `[1.0, 2.0, 3.0]`.
///
/// Returns None — rather than substituting a value — when ANY element fails
/// to parse. The previous version mapped an unparseable element to 0.0, which
/// turned a typo into a silent expectation of zero: `// EXPECT: v = [1, x, 3]`
/// became "the middle element must be 0". A pin either parses in full or is
/// reported as malformed; there is no third, quietly-weakened state.
let private tryParseFloatList (s: string) : Num list option =
    let t = s.Trim()
    if not (t.StartsWith("[") && t.EndsWith("]")) then None
    else
        let inner = t.Substring(1, t.Length - 2).Trim()
        if String.IsNullOrWhiteSpace(inner) then Some []
        else
            let parsed = splitTopLevelCommas inner |> List.map tryParseNum
            if parsed |> List.forall Option.isSome then Some (parsed |> List.map Option.get)
            else None

/// Parse a nested float list `[[a, b], [c, d]]`. Bracket-aware (rows are
/// split on depth-0 commas, not on a literal "], [" spelling) and strict in
/// the same sense as tryParseFloatList: one bad element fails the whole pin.
let internal tryParse2DList (s: string) : Num list list option =
    let t = s.Trim()
    if not (t.StartsWith("[") && t.EndsWith("]")) then None
    else
        let inner = t.Substring(1, t.Length - 2).Trim()
        if String.IsNullOrWhiteSpace(inner) then Some []
        else
            let rows = splitTopLevelCommas inner |> List.map tryParseFloatList
            if rows |> List.forall Option.isSome then Some (rows |> List.map Option.get)
            else None

/// Parse a single complex pair `(re, im)` returning (re, im) on success.
/// Tolerates surrounding whitespace; each component keeps its spelling, so a
/// complex value's pin is written `(1.0, -2.0)`, as it prints.
let private parseComplexPair (s: string) : (Num * Num) option =
    let t = s.Trim()
    if t.StartsWith("(") && t.EndsWith(")") then
        let inner = t.Substring(1, t.Length - 2)
        match inner.Split([|','|], 2) with
        | [| reStr; imStr |] ->
            match tryParseNum reStr, tryParseNum imStr with
            | Some re, Some im -> Some (re, im)
            | _ -> None
        | _ -> None
    else None

/// Parse a complex array literal `[(r1,i1), (r2,i2), ...]`.
///
/// Bracket-aware (splitTopLevelCommas already treats `(` and `[` as depth, so a
/// pair's own comma never splits) and NESTED-TOLERANT: a rank-2 complex array
/// prints its rows bracketed, `[[(1,0), (2,3)], [(4,0)]]`, and rows flatten
/// row-major here. Same rule, and same reason, as tryParse1DBoolArray's
/// flattening and the ExpectedArray2D matcher's flat fallback — whether a
/// printer emits row brackets is not the pin author's choice.
let rec private parseComplexArray (s: string) : (Num * Num) list option =
    let t = s.Trim()
    if t.StartsWith("[") && t.EndsWith("]") then
        let inner = t.Substring(1, t.Length - 2).Trim()
        if String.IsNullOrWhiteSpace(inner) then Some []
        else
            let parsed =
                splitTopLevelCommas inner
                |> List.map (fun x ->
                    let e = x.Trim()
                    if e.StartsWith("[") then parseComplexArray e
                    else parseComplexPair e |> Option.map List.singleton)
            if parsed |> List.forall Option.isSome then
                Some (parsed |> List.collect Option.get)
            else None
    else None

/// Parse a quoted scalar string `"hello"`. Returns the unescaped inner
/// contents on success. Recognizes \\ and \" escapes (and passes other
/// backslash sequences through unchanged — matches escapeStringLit's
/// minimal escape set).
let private tryParseQuotedString (s: string) : string option =
    let t = s.Trim()
    if t.Length >= 2 && t.StartsWith("\"") && t.EndsWith("\"") then
        let inner = t.Substring(1, t.Length - 2)
        let sb = System.Text.StringBuilder()
        let mutable i = 0
        while i < inner.Length do
            let c = inner[i]
            if c = '\\' && i + 1 < inner.Length then
                let n = inner[i + 1]
                match n with
                | '"' -> sb.Append('"') |> ignore; i <- i + 2
                | '\\' -> sb.Append('\\') |> ignore; i <- i + 2
                | 'n' -> sb.Append('\n') |> ignore; i <- i + 2
                | 'r' -> sb.Append('\r') |> ignore; i <- i + 2
                | 't' -> sb.Append('\t') |> ignore; i <- i + 2
                | _ -> sb.Append(c) |> ignore; i <- i + 1
            else
                sb.Append(c) |> ignore
                i <- i + 1
        Some (sb.ToString())
    else None

/// Parse a string-array literal `["a", "b", "c"]`. Walks the inner body
/// splitting on commas only outside quote regions, so embedded commas
/// inside string elements (e.g. `["a, b", "c"]`) parse correctly. Returns
/// None if any element isn't a properly-quoted string.
let private tryParseStringArray (s: string) : string list option =
    let t = s.Trim()
    if t.StartsWith("[") && t.EndsWith("]") then
        let inner = t.Substring(1, t.Length - 2).Trim()
        if String.IsNullOrWhiteSpace(inner) then Some []
        else
            // Walk inner, splitting at commas that are not inside a quoted region.
            let elements = ResizeArray<string>()
            let cur = System.Text.StringBuilder()
            let mutable inQuotes = false
            let mutable escaped = false
            for c in inner do
                if escaped then
                    cur.Append(c) |> ignore
                    escaped <- false
                elif c = '\\' then
                    cur.Append(c) |> ignore
                    escaped <- true
                elif c = '"' then
                    cur.Append(c) |> ignore
                    inQuotes <- not inQuotes
                elif c = ',' && not inQuotes then
                    elements.Add(cur.ToString())
                    cur.Clear() |> ignore
                else
                    cur.Append(c) |> ignore
            if cur.Length > 0 then elements.Add(cur.ToString())
            let parsed = elements |> Seq.map tryParseQuotedString |> Seq.toList
            if parsed |> List.forall Option.isSome then
                Some (parsed |> List.map Option.get)
            else None
    else None

/// Does this value text look like a BOOL array pin (`[true, false, ...]`)?
///
/// Dispatch in tryParseExpectPin is by leading characters, and `[` alone is
/// already claimed by the numeric path. Neither `true` nor `false` can begin a
/// float, a quoted string or a complex pair, so "a `[` whose first element
/// starts with a boolean literal" is an unambiguous discriminator that cannot
/// steal `[1, 2]` (numeric), `["a"]` (string) or `[(1,0)]` (complex) from the
/// branches above it. Deliberately NOT triggered by an empty `[]`: see
/// tryParseBoolListPin.
let private looksLikeBoolArray (value: string) : bool =
    if not (value.StartsWith("[")) then false
    else
        let afterBracket = value.Substring(1).TrimStart().ToLowerInvariant()
        afterBracket.StartsWith("true") || afterBracket.StartsWith("false")

/// Parse a bracketed bool list `[true, false, true]` from the PIN side.
///
/// Only the literal spellings `true`/`false` are accepted here (case-
/// insensitively), exactly as the scalar `ExpectedBool` pin does — a pin is
/// hand-written, so there is no reason to admit the `1`/`0` spelling and every
/// reason to keep one canonical way to write it. The tolerance for `1`/`0`
/// belongs on the ACTUAL side, where the value comes from whatever the
/// generated printer chose to emit (see tryParse1DBoolArray).
///
/// Strict in the same sense as tryParseFloatList: one unparseable element
/// fails the whole pin, which parseMalformedExpectLines then reports and the
/// runner turns into a test failure. There is no element-level fallback.
///
/// Returns None for an empty `[]` rather than Some []. `[]` carries no
/// evidence that it is a bool array, and it has always been parsed as an empty
/// ExpectedArray1D; the two behave identically against an empty printed array
/// (both only check "zero elements"), so re-routing it here would change which
/// DU case an existing pin produces for no gain.
let private tryParseBoolListPin (s: string) : bool list option =
    let t = s.Trim()
    if not (t.Length >= 2 && t.StartsWith("[") && t.EndsWith("]")) then None
    else
        let inner = t.Substring(1, t.Length - 2).Trim()
        if String.IsNullOrWhiteSpace(inner) then None
        else
            let parsed =
                splitTopLevelCommas inner
                |> List.map (fun x ->
                    match x.Trim().ToLowerInvariant() with
                    | "true" -> Some true
                    | "false" -> Some false
                    | _ -> None)
            if parsed |> List.forall Option.isSome then Some (parsed |> List.map Option.get)
            else None

/// Parse a NESTED bool pin `[[true, false], [false, true]]` -- the shape a
/// rank >= 2 Bool array prints (an elementwise comparison of two matrices, a
/// bracketed `a [<] b`) -- into its elements in row-major order.
///
/// Flattened, exactly as the ACTUAL side (tryParse1DBoolArray) and the nested
/// complex pin already are: the rank-2 printers disagree about row brackets,
/// so only the elements and their count are observable, and both lanes (the
/// compiled run and the interpreter differential) then compare the same
/// ExpectedArray1DBool. Strict per row in tryParseBoolListPin's sense: every
/// leaf is a literal `true`/`false`; an empty row, a bare leaf beside a row,
/// or anything else fails the whole pin (reported as malformed, never dropped).
let rec private tryParseNestedBoolPin (s: string) : bool list option =
    let t = s.Trim()
    if not (t.Length >= 2 && t.StartsWith("[") && t.EndsWith("]")) then None
    else
        let inner = t.Substring(1, t.Length - 2).Trim()
        if String.IsNullOrWhiteSpace(inner) then None
        else
            let rows = splitTopLevelCommas inner
            if rows |> List.forall _.Trim().StartsWith("[") then
                let parsed =
                    rows |> List.map (fun r ->
                        match tryParseNestedBoolPin r with
                        | Some bs -> Some bs
                        | None -> tryParseBoolListPin r)
                if parsed |> List.forall Option.isSome then Some (parsed |> List.collect Option.get)
                else None
            else None

/// Every `// EXPECT:` line of a source, as (verbatim trimmed line, payload)
/// where the payload is the text after the marker. Both the pin parser and
/// the malformed-line reporter walk THIS list, so the two can never disagree
/// about which lines are assertions in the first place.
let private expectLines (source: string) : (string * string) list =
    source.Split([|'\n'; '\r'|], StringSplitOptions.RemoveEmptyEntries)
    |> Array.choose (fun line ->
        let trimmed = line.Trim()
        if trimmed.StartsWith("// EXPECT:") then Some (trimmed, trimmed.Substring(10).Trim())
        else None)
    |> Array.toList

/// Parse one `// EXPECT:` payload (`varname = value`) into a pin.
/// None means the line is NOT a usable assertion — either it has no `=` at
/// all, or its value side failed to parse. Callers must treat None as a
/// reportable condition (see parseMalformedExpectLines), never as "no pin
/// here": a dropped pin is an assertion that silently stops being checked.
let private tryParseExpectPin (payload: string) : ExpectedValue option =
    // An array whose cells are tuples or structs, rank 1 or a rank-2 nest:
    // `[(1, "a")]` prints `[(1, a)]`, `[[P { x = 1.0 }], [P { x = 2.0 }]]`.
    // Exact text, like a tuple's or a struct's own pin. Tried where the numeric
    // readings have failed (an array of two-NUMBER tuples reads as complex);
    // unbalanced brackets are not a pin.
    let aggregateArray (name: string) (value: string) =
        let depths =
            (0, value) ||> Seq.scan (fun d c ->
                match c with
                | '[' | '(' | '{' -> d + 1
                | ']' | ')' | '}' -> d - 1
                | _ -> d)
            |> Seq.toList
        let closesAtEnd = List.last depths = 0 && depths |> List.skip 1 |> List.take (value.Length - 1) |> List.forall (fun d -> d > 0)
        if closesAtEnd && System.Text.RegularExpressions.Regex.IsMatch(value, @"^\[\[?(\(.*, .*\)|[A-Za-z_][A-Za-z0-9_]* \{ .* \})\]\]?$")
        then Some (ExpectedAggregate (name, value))
        else None
    match payload.Split([|'='|], 2) with
    | [| name; value |] ->
        let name = name.Trim()
        let value = value.Trim()
        if name = "" then None
        elif value.StartsWith("[[") then
            match tryParse2DList value with
            | Some rows -> Some (ExpectedArray2D (name, rows))
            // A nested COMPLEX pin — `[[(1,0), (2,3)], [(4,0)]]`, the shape a
            // rank-2 complex array prints. tryParse2DList reads floats only, so
            // route its miss to the complex parser (which flattens rows) rather
            // than reporting a malformed pin for a line that is fine.
            | None ->
                match parseComplexArray value with
                | Some pairs -> Some (ExpectedArray1DComplex (name, pairs))
                // A nested BOOL pin -- `[[false, true], [false, false]]`, a
                // rank-2 comparison result -- flattened like the complex one
                // (tryParseNestedBoolPin). Without this arm the pin was
                // reported malformed although the program printed it exactly.
                | None ->
                    tryParseNestedBoolPin value |> Option.map (fun bs -> ExpectedArray1DBool (name, bs))
                    |> Option.orElseWith (fun () -> aggregateArray name value)
        elif System.Text.RegularExpressions.Regex.IsMatch(value, @"^\[[A-Za-z_][A-Za-z0-9_]* \{ .* \}\]$") then
            // An array of structs, each element spelled like its literal:
            // `[P { a = 1.0 }, P { a = 2.0 }]` -- exact text, like a struct pin.
            Some (ExpectedAggregate (name, value))
        elif value.StartsWith("[(") then
            // Complex array: [(r1,i1), (r2,i2), ...]
            match parseComplexArray value with
            | Some pairs -> Some (ExpectedArray1DComplex (name, pairs))
            | None -> aggregateArray name value
        elif value.StartsWith("[\"") then
            // String array: ["a", "b", ...]
            match tryParseStringArray value with
            | Some xs -> Some (ExpectedArray1DString (name, xs))
            | None -> None
        elif looksLikeBoolArray value then
            // Bool array: [true, false, ...]. Must be tested BEFORE the bare
            // `[` numeric branch below, which would otherwise swallow it and
            // fail on Double.TryParse "true". Tested AFTER `[[`, `[(` and `["`
            // because looksLikeBoolArray only fires on a leading boolean
            // literal, which none of those three can produce.
            match tryParseBoolListPin value with
            | Some bs -> Some (ExpectedArray1DBool (name, bs))
            | None -> None
        elif value.StartsWith("[") then
            match tryParseFloatList value with
            | Some xs -> Some (ExpectedArray1D (name, xs))
            | None -> None
        elif value.StartsWith("(") then
            // Complex scalar: (re, im)
            match parseComplexPair value with
            | Some (re, im) -> Some (ExpectedComplex (name, re, im))
            | None ->
                // A tuple: `(a, b, ...)` with at least two top-level parts.
                if value.EndsWith(")") && (splitTopLevelCommas (value.Substring(1, value.Length - 2))).Length >= 2
                then Some (ExpectedAggregate (name, value))
                else None
        elif System.Text.RegularExpressions.Regex.IsMatch(value, @"^[A-Za-z_][A-Za-z0-9_]* \{ .* \}$") then
            // A struct: `P { a = 1.0, b = 2 }`.
            Some (ExpectedAggregate (name, value))
        elif value.StartsWith("\"") then
            // Scalar string: "..."
            match tryParseQuotedString value with
            | Some s -> Some (ExpectedString (name, s))
            | None -> None
        elif value.ToLowerInvariant() = "true" then
            Some (ExpectedBool (name, true))
        elif value.ToLowerInvariant() = "false" then
            Some (ExpectedBool (name, false))
        else
            match tryParseNum value with
            | Some v -> Some (ExpectedScalar (name, v))
            | None -> None
    | _ -> None

/// Parse expected values from test source comments
/// Format: // EXPECT: varname = value
/// Format: // EXPECT: varname = [1.0, 2.0, 3.0]
/// Format: // EXPECT: varname = [[1.0, 2.0], [3.0, 4.0]]
/// Format: // EXPECT: varname = (1.0, 2.0)                        (Complex scalar)
/// Format: // EXPECT: varname = (1, 2.0, true)                    (Tuple -- exact text; a 2-number one reads as complex)
/// Format: // EXPECT: varname = P { a = 1.0, b = 2 }              (Struct -- exact text)
/// Format: // EXPECT: varname = [P { a = 1.0 }, P { a = 2.0 }]  (Array of structs -- exact text)
/// Format: // EXPECT: varname = [(1.0, 0.0), (0.0, 1.0)]          (Complex array, or one of two-number tuples)
/// Format: // EXPECT: varname = [(1, true), (2, false)]           (Array of tuples -- exact text; rank 2 nests)
/// Format: // EXPECT: varname = "hello"                           (String scalar — quotes required)
/// Format: // EXPECT: varname = ["a", "b", "c"]                   (String array — quotes around each element)
/// Format: // EXPECT: varname = [true, false, true]               (Bool array — literal true/false per element)
/// Format: // EXPECT: varname = [[true, false], [false, true]]    (rank-2 Bool array — compared flattened, row-major)
///
/// Numbers are SPELLED as their type prints (formalism 3.9): a float with a
/// decimal point or exponent (`2.0`, `1e+20`, `nan`), an integer bare (`2`).
/// A numeric pin token matches only a printed token of the same spelling class
/// (numVerdict), so `x = 2` fails against a printed `x = 2.0`.
let parseExpectedValues (source: string) : ExpectedValue list =
    expectLines source |> List.choose (snd >> tryParseExpectPin)

/// The `// EXPECT:` lines that parseExpectedValues could NOT turn into a pin,
/// returned verbatim so the runner can FAIL the test instead of ignoring the
/// assertion.
///
/// This is the other half of parseExpectedValues, and it exists because
/// dropping an unparseable pin is silently destructive: a test whose pins ALL
/// fail to parse reports HasExpectedValues = false, the value gate goes
/// vacuous, and the test then passes on "compiled and exited 0" alone — the
/// exact compiles-clean-but-unverified hole EXPECT checks exist to close.
///
/// Note this deliberately also reports lines with no `=` (they cannot be
/// assertions). Some probes use `// EXPECT:` as free prose; deciding which
/// tests are allowed to do that needs the test NAME, which this function does
/// not have, so that policy lives in the runner.
let parseMalformedExpectLines (source: string) : string list =
    expectLines source
    |> List.filter (fun (_, payload) -> (tryParseExpectPin payload).IsNone)
    |> List.map fst

/// Parse the expected-abort message substrings from test source comments.
/// Format: // ABORT: <substring>   (repeatable — ALL pins must hold)
///         // ABORT: <a> || <b>    (one pin, alternatives: holds when the
///                                  output contains <a> or <b>; abortPinHolds)
/// Used by "(aborts)" probes: the test must compile, run, and exit nonzero
/// with every <substring> present in its output (runExecutable merges stderr
/// into the output, so std::cerr abort messages are visible here). Multiple
/// pins let stack-trace probes assert message + frame lines together.
let parseAbortExpectations (source: string) : string list =
    source.Split([|'\n'; '\r'|], StringSplitOptions.RemoveEmptyEntries)
    |> Array.choose (fun line ->
        let trimmed = line.Trim()
        if trimmed.StartsWith("// ABORT:") then
            Some (trimmed.Substring(9).Trim())
        else None)
    |> Array.toList

/// The separator of an `// ABORT:` pin's ALTERNATIVES (decision 6,
/// 2026-12-08: when one statement can fail in more than one admissible way,
/// WHICH failure is reported is unspecified). `// ABORT: BL8006 || BL8013`
/// holds when the output contains BL8006 or BL8013. No runtime message
/// contains the separator, spaces included.
let abortPinSeparator = " || "

/// The alternatives of one `// ABORT:` pin, each trimmed. A plain pin (no
/// separator) is its own single alternative, so it is judged exactly as before.
let abortPinAlternatives (pin: string) : string list =
    let alts =
        pin.Split(abortPinSeparator, StringSplitOptions.None)
        |> Array.map _.Trim()
        |> Array.filter (fun s -> s <> "")
        |> Array.toList
    if alts.IsEmpty then [ pin.Trim() ] else alts

/// Does one `// ABORT:` pin hold on a program's output? A plain pin: the output
/// contains it. An alternation `A || B`: the output contains A or B.
let abortPinHolds (output: string) (pin: string) : bool =
    abortPinAlternatives pin |> List.exists (fun alt -> output.Contains alt)

/// Every pin of a test holds on the output (the pins are a conjunction; each
/// pin may be an alternation).
let abortPinsHold (output: string) (pins: string list) : bool =
    pins |> List.forall (abortPinHolds output)

/// Does any pin carry an alternation? Such a test says its failing statement
/// has more than one admissible failure, and the differentials judge it by
/// the pins rather than by comparing the two lanes' error lines (lead ruling
/// L5 of the decision-6 round): both sides fail, each satisfies the pins, and
/// the output before the error is equal.
let hasAbortAlternation (pins: string list) : bool =
    pins |> List.exists (fun p -> (abortPinAlternatives p).Length > 1)

/// The program output BEFORE its failure: every line up to (not including)
/// the first `error[` line, a `[stderr]: ` prefix tolerated. What the
/// differentials compare for a test whose failure is an alternation.
let textBeforeAbort (output: string) : string =
    let lines = output.Replace("\r\n", "\n").Split('\n')
    let isErr (l: string) =
        let t = l.TrimStart()
        let t = if t.StartsWith "[stderr]: " then t.Substring 10 else t
        t.StartsWith "error["
    match lines |> Array.tryFindIndex isErr with
    | Some i -> String.Join("\n", lines[0 .. i - 1])
    | None -> String.Join("\n", lines)

/// Diagnostics-corpus pins (tests/corpus/diagnostics). Formats:
///   // ERROR: BL2001                     code only
///   // ERROR: BL2001 @ 4:12              code + start position
///   // ERROR: BL2001 @ 4:12-4:20         code + full span
///   // ERROR-CONTAINS: <substring>       message substring (any diagnostic)
/// Line/col are 1-based positions in the source as the corpus loader returns
/// it (the // TEST: line is stripped; pin comment lines themselves count).
type DiagPin = {
    PinCode: string
    PinStart: (int * int) option
    PinEnd: (int * int) option
}

let parseDiagPins (source: string) : DiagPin list * string list =
    let parseLC (s: string) =
        match s.Split(':') with
        | [| l; c |] ->
            match Int32.TryParse l, Int32.TryParse c with
            | (true, l), (true, c) -> Some (l, c)
            | _ -> None
        | _ -> None
    let pins = ResizeArray<DiagPin>()
    let contains = ResizeArray<string>()
    for raw in source.Split('\n') do
        let t = raw.TrimEnd('\r').Trim()
        if t.StartsWith "// ERROR-CONTAINS:" then
            contains.Add (t.Substring(18).Trim())
        elif t.StartsWith "// ERROR:" then
            let spec = t.Substring(9).Trim()
            let parts = spec.Split([|'@'|], 2)
            let pin = { PinCode = parts[0].Trim(); PinStart = None; PinEnd = None }
            let pin =
                if parts.Length = 2 then
                    let ends = parts[1].Trim().Split([|'-'|], 2)
                    let pin = { pin with PinStart = parseLC (ends[0].Trim()) }
                    if ends.Length = 2 then { pin with PinEnd = parseLC (ends[1].Trim()) }
                    else pin
                else pin
            pins.Add pin
    (List.ofSeq pins, List.ofSeq contains)

/// Warning pins — the WARNING-side twin of `parseDiagPins`. Formats:
///   // WARN: BL4003                      a checker-warning CODE (repeatable)
///   // WARN-CODEGEN: <substring>         a codegen-warning message substring
///
/// Deliberately weaker than `// ERROR:`: a code token only, no `@ line:col`
/// span. A warning's span is not what a test is asserting — that this file
/// still earns THIS diagnosis is — and pinning spans would make every warning
/// pin a line-number dependency that any edit above it breaks.
///
/// Matching is count-insensitive in both directions: one `// WARN: BL4003`
/// licenses every BL4003 the file emits. Warning multiplicity is a function of
/// how many sites in the file trip the same rule, which is not the property the
/// pin is there to fix; requiring a pin per occurrence would turn "added
/// another symmetric kernel" into a corpus edit.
///
/// Text after the code token is ignored as prose, so
/// `// WARN: BL4010   (pack comm suggestion)` pins BL4010. This cannot create a
/// false pass: an unrecognised second code on the same line is not pinned, and
/// the runner's unpinned-warning check then fails the test.
let parseWarnPins (source: string) : string list * string list =
    let codes = ResizeArray<string>()
    let codegen = ResizeArray<string>()
    for raw in source.Split('\n') do
        let t = raw.TrimEnd('\r').Trim()
        if t.StartsWith "// WARN-CODEGEN:" then
            let sub = t.Substring(16).Trim()
            if sub <> "" then codegen.Add sub
        elif t.StartsWith "// WARN:" then
            let spec = t.Substring(8).Trim()
            match spec.Split([|' '; '\t'|], StringSplitOptions.RemoveEmptyEntries) with
            | [||] -> ()
            | parts -> codes.Add (parts[0].Trim())
    (List.ofSeq codes, List.ofSeq codegen)

/// Every `name = value` pair of a program's output, IN ORDER and WITH
/// REPETITIONS. `parseActualValues` folds this into a Map (last wins), which is
/// lossy; the value gate needs the unfolded list to notice that it happened.
let private actualValuePairs (output: string) : (string * string) list =
    output.Split([|'\n'; '\r'|], StringSplitOptions.RemoveEmptyEntries)
    |> Array.choose (fun line ->
        let trimmed = line.Trim()
        if trimmed.Contains(" = ") && not (trimmed.Contains("completed in")) then
            match trimmed.Split([|" = "|], 2, StringSplitOptions.None) with
            | [| name; value |] -> Some (name.Trim(), value.Trim())
            | _ -> None
        else None)
    |> Array.toList

/// Parse actual values from program output
/// Looks for lines like "varname = value" or "varname = [...]"
///
/// `Map.ofList` keeps the LAST binding for a repeated name, which is why
/// `collapsedActualNames` exists: a pin compared against a name the program
/// printed twice with DIFFERENT values was silently checking one arbitrary
/// printed value and ignoring the other.
let parseActualValues (output: string) : Map<string, string> =
    actualValuePairs output |> Map.ofList

/// Names the output printed MORE THAN ONCE with more than one distinct value
/// text, as (name, distinct values). These are the names for which
/// `parseActualValues`'s last-wins fold destroyed evidence: one of the printed
/// values is invisible to every pin, so a pin on that name asserts nothing about
/// it. `checkExpectedValues` turns this into a mismatch for any name it has a
/// pin for.
///
/// Deliberately NOT fired by a name repeated with the IDENTICAL value text: the
/// fold discards nothing observable there (whichever line wins carries the same
/// value), so failing on it would be pure noise rather than a defect. The
/// ambiguity that matters is a name whose value DEPENDS on which line the parser
/// happened to keep.
let collapsedActualNames (output: string) : (string * string list) list =
    actualValuePairs output
    |> List.groupBy fst
    |> List.choose (fun (name, pairs) ->
        let distinct = pairs |> List.map snd |> List.distinct
        if List.length distinct > 1 then Some (name, distinct) else None)

/// Compare a float with combined absolute + relative tolerance
let floatEquals (expected: float) (actual: float) (tolerance: float) : bool =
    if Double.IsNaN(expected) && Double.IsNaN(actual) then true
    elif Double.IsInfinity(expected) || Double.IsInfinity(actual) then expected = actual
    else
        let diff = abs(expected - actual)
        // Absolute tolerance for values near zero, relative tolerance otherwise
        let scale = max (abs expected) (abs actual)
        if scale < 1e-12 then diff <= tolerance
        else diff / scale <= tolerance

/// Parse a float from string
let tryParseFloat (s: string) : float option = tryParseInvariant s

/// The verdict on one pinned numeric token against its printed twin.
type private NumVerdict =
    | NumSame
    | NumValueDiffers
    | NumSpellingDiffers

/// A pinned token matches a printed one only if BOTH agree: the numbers within
/// the tolerance, AND the spelling class -- both int-spelled or both
/// float-spelled (isFloatSpelled). The second half is what makes a pin
/// type-faithful: the decimal point is the float/int differentiator in output
/// as in source (formalism 3.9), so `// EXPECT: y = 2` against a printed
/// `y = 2.0` claims an integer the program does not have, and fails. Before,
/// the comparison was numeric only and a pin could not see the spelling at all.
let private numVerdict (tolerance: float) (e: Num) (a: Num) : NumVerdict =
    if not (floatEquals e.Value a.Value tolerance) then NumValueDiffers
    elif isFloatSpelled e.Text <> isFloatSpelled a.Text then NumSpellingDiffers
    else NumSame

/// The self-explaining message for a spelling-only mismatch. `where` is the
/// pin name plus, for an array, the element's position.
let private spellingMessage (where: string) (e: Num) (a: Num) : string =
    $"{where}: spelling: pin writes {spellingClass e}, program printed {spellingClass a} (pin '{e.Text}', printed '{a.Text}' -- spell the pin as the value prints, formalism 3.9)"

/// The first VALUE mismatch over aligned (label, pin, printed) triples, else
/// the first SPELLING mismatch, else None. Value errors win: a wrong number
/// with a right spelling is the more important news.
let private firstNumIssue
        (tolerance: float)
        (valueMessage: string -> Num -> Num -> string)
        (items: (string * Num * Num) list) : string option =
    match items |> List.tryFind (fun (_, e, a) -> numVerdict tolerance e a = NumValueDiffers) with
    | Some (label, e, a) -> Some (valueMessage label e a)
    | None ->
        items |> List.tryPick (fun (label, e, a) ->
            if numVerdict tolerance e a = NumSpellingDiffers then Some (spellingMessage label e a) else None)

/// Parse a 1D array from PROGRAM OUTPUT, e.g. "[1.0, 2.0, 3.0]".
///
/// The brackets are REQUIRED, and that is the whole point. The previous version
/// used `TrimStart('[') |> TrimEnd(']')`, which trims nothing when there is
/// nothing to trim: an actual `x = 5` therefore satisfied the pin
/// `// EXPECT: x = [5]`, so a rank-1 array that had collapsed to a scalar —
/// exactly the codegen regression a rank-1 pin exists to catch — read as a pass.
/// The PIN side (tryParseFloatList) has always required the brackets; this is
/// the actual side agreeing with it.
///
/// Splitting is bracket-aware (splitTopLevelCommas) rather than a bare
/// `Split(',')`, so a NESTED actual like `[[1,2],[3,4]]` fails here as a
/// non-flat array instead of being shredded into unparseable fragments — same
/// verdict, an honest reason. One unparseable element fails the whole parse;
/// there is no element-level fallback (see tryParseFloatList).
let tryParse1DArray (s: string) : Num list option =
    let t = s.Trim()
    if not (t.Length >= 2 && t.StartsWith("[") && t.EndsWith("]")) then None
    else
        let inner = t.Substring(1, t.Length - 2).Trim()
        if String.IsNullOrWhiteSpace(inner) then Some []
        else
            let parsed = splitTopLevelCommas inner |> List.map tryParseNum
            if parsed |> List.forall Option.isSome then Some (parsed |> List.map Option.get)
            else None

/// Parse a 1D bool array out of PROGRAM OUTPUT, e.g. "[true, false, true]".
///
/// Two spellings are accepted per element, `true`/`false` and `1`/`0`, for the
/// same reason the scalar ExpectedBool matcher accepts both: whether a printed
/// Bool reads as a word or a digit depends on whether the generated printer put
/// `std::boolalpha` on that stream, which is a codegen detail the pin author
/// cannot see. Anything else is a parse failure, not a silent `false` — a bool
/// pin that quietly matched garbage would be worse than no pin at all.
///
/// Nested rows are flattened: `[[true, false], [true, false]]` parses as four
/// elements. This mirrors the flat/nested duality already accepted by the
/// ExpectedArray2D matcher, and it exists because the rank-2 array printers
/// disagree about whether they emit row brackets. Every element and the total
/// count are still compared; only the row split is unobservable.
let rec tryParse1DBoolArray (s: string) : bool list option =
    let t = s.Trim()
    if not (t.Length >= 2 && t.StartsWith("[") && t.EndsWith("]")) then None
    else
        let inner = t.Substring(1, t.Length - 2).Trim()
        if String.IsNullOrWhiteSpace(inner) then Some []
        else
            let parsed =
                splitTopLevelCommas inner
                |> List.map (fun x ->
                    let e = x.Trim()
                    if e.StartsWith("[") then tryParse1DBoolArray e
                    else
                        match e.ToLowerInvariant() with
                        | "true" | "1" -> Some [ true ]
                        | "false" | "0" -> Some [ false ]
                        | _ -> None)
            if parsed |> List.forall Option.isSome then Some (parsed |> List.collect Option.get)
            else None

/// The name a pin asserts on, for the collapsed-output cross-check below.
let private pinName (e: ExpectedValue) : string =
    match e with
    | ExpectedScalar (n, _) | ExpectedBool (n, _) | ExpectedArray1D (n, _)
    | ExpectedArray1DBool (n, _) | ExpectedArray2D (n, _) | ExpectedComplex (n, _, _)
    | ExpectedArray1DComplex (n, _) | ExpectedString (n, _) | ExpectedArray1DString (n, _)
    | ExpectedAggregate (n, _) -> n

/// Check if expected values match actual output
let checkExpectedValues (expected: ExpectedValue list) (output: string) : Result<unit, string list> =
    if expected.IsEmpty then Ok ()
    else
        let actual = parseActualValues output
        let tolerance = 1e-9

        // A pin whose name the program printed more than once, with more than one
        // distinct value, is not a check at all: parseActualValues' fold kept one
        // of the printed values and the pin was compared against whichever one
        // that was. Report it as its own mismatch, alongside (not instead of) the
        // value comparison — the comparison result is meaningless either way, and
        // the reason it is meaningless is the thing worth printing.
        let pinnedNames = expected |> List.map pinName |> Set.ofList
        let collapseErrors =
            collapsedActualNames output
            |> List.filter (fun (n, _) -> pinnedNames.Contains n)
            |> List.map (fun (n, vals) ->
                sprintf "%s: output prints '%s' %d times with differing values (%s) -- the pin can only see one of them"
                        n n (List.length vals) (vals |> List.map (sprintf "'%s'") |> String.concat ", "))

        let errors = 
            expected |> List.choose (fun exp ->
                match exp with
                | ExpectedScalar (name, expectedNum) ->
                    let expectedVal = expectedNum.Value
                    match actual.TryFind name with
                    | Some actualStr ->
                        match tryParseNum actualStr with
                        | Some actualNum ->
                            firstNumIssue tolerance
                                (fun _ e a -> sprintf "%s: expected %.17g, got %.17g (diff=%.3e)" name e.Value a.Value (abs (e.Value - a.Value)))
                                [ (name, expectedNum, actualNum) ]
                        | None ->
                            // A Bool printed for a numeric pin: the `1`/`0`
                            // tolerance below is about the BOOL spelling (word or
                            // digit, a printer detail), not the int/float one,
                            // so it is left as it was.
                            // boolalpha: true→1, false→0
                            match actualStr.Trim().ToLowerInvariant() with
                            | "true" when floatEquals expectedVal 1.0 tolerance -> None
                            | "false" when floatEquals expectedVal 0.0 tolerance -> None
                            | "true" -> Some (sprintf "%s: expected %.17g, got true (1)" name expectedVal)
                            | "false" -> Some (sprintf "%s: expected %.17g, got false (0)" name expectedVal)
                            | _ -> Some ($"{name}: could not parse '{actualStr}' as float")
                    | None -> Some ($"{name}: not found in output")
                    
                | ExpectedBool (name, expectedVal) ->
                    match actual.TryFind name with
                    | Some actualStr ->
                        let lower = actualStr.Trim().ToLowerInvariant()
                        let matches =
                            match lower with
                            | "true" -> expectedVal = true
                            | "false" -> expectedVal = false
                            | "1" -> expectedVal = true
                            | "0" -> expectedVal = false
                            | _ -> false
                        if matches then None
                        else Some (sprintf "%s: expected %b, got %s" name expectedVal actualStr)
                    | None -> Some ($"{name}: not found in output")
                    
                | ExpectedArray1D (name, expectedVals) ->
                    // A NESTED actual (`[[1, 2], [3, 4]]`) is compared against
                    // its own row-major flattening — the mirror of the rule
                    // ExpectedArray2D already applies to a FLAT actual, and of
                    // the flattening tryParse1DBoolArray does. It exists for the
                    // same reason both of those do: whether a rank-2 printer
                    // emits row brackets is a codegen detail the pin author does
                    // not choose (rank 2 nests, every other rank prints one
                    // flat row-major run). Every
                    // element and the total count are still compared; only the
                    // row split goes unchecked — a pin that wants it checked is
                    // written nested, which routes to the 2D matcher.
                    //
                    // tryParse1DArray itself stays strict: it is what catches a
                    // rank-1 array that collapsed to a scalar, and the fallback
                    // below only fires for text that parses as a full 2D nest.
                    match actual.TryFind name with
                    | Some actualStr ->
                        let values (ns: Num list) = ns |> List.map _.Value
                        match (match tryParse1DArray actualStr with
                               | Some vs -> Some vs
                               | None -> tryParse2DList actualStr |> Option.map List.concat) with
                        | Some actualVals when actualVals.Length = expectedVals.Length ->
                            List.zip expectedVals actualVals
                            |> List.mapi (fun i (e, a) -> ($"{name}: element {i}", e, a))
                            |> firstNumIssue tolerance
                                (fun _ _ _ -> sprintf "%s: expected %A, got %A" name (values expectedVals) (values actualVals))
                        | Some actualVals -> Some (sprintf "%s: expected %A, got %A" name (values expectedVals) (values actualVals))
                        | None -> Some ($"{name}: could not parse '{actualStr}' as array")
                    | None -> Some ($"{name}: not found in output")

                | ExpectedArray1DBool (name, expectedVals) ->
                    // Bools are exact, so there is no tolerance to apply here:
                    // report the element COUNT first (a length mismatch makes
                    // per-element diffs meaningless) and then the first
                    // differing element with its index, matching the shape of
                    // the numeric-array and complex-array diagnostics.
                    match actual.TryFind name with
                    | Some actualStr ->
                        match tryParse1DBoolArray actualStr with
                        | Some actualVals ->
                            if actualVals.Length <> expectedVals.Length then
                                Some ($"{name}: expected {expectedVals.Length} bool elements, got {actualVals.Length} ('{actualStr}')")
                            else
                                List.zip expectedVals actualVals
                                |> List.mapi (fun i (e, a) -> (i, e, a))
                                |> List.tryPick (fun (i, e, a) ->
                                    if e = a then None
                                    else Some (sprintf "%s: element %d expected %b, got %b" name i e a))
                        | None -> Some ($"{name}: could not parse '{actualStr}' as a bool array")
                    | None -> Some ($"{name}: not found in output")

                | ExpectedArray2D (name, expectedRows) ->
                    // Two actual-side shapes are accepted, because the
                    // generated printers do not all agree:
                    //
                    //   nested — `name = [[0, 1], [20, 21]]`. Shape is
                    //     carried by the output, so rows and per-row lengths
                    //     are compared before elements.
                    //   flat   — `name = [0, 1, 20, 21]`. genPrintArrayFlat /
                    //     genPrintArraySymAware walk a rank-2+ array with
                    //     nested loops but emit ONE comma-separated run, so
                    //     the printed text carries no row boundaries. The pin
                    //     is then compared against its own row-major
                    //     flattening: every element and the total count are
                    //     still checked, only the row split is unobservable.
                    //
                    // Anything else is a hard error. The previous behaviour —
                    // returning None for every 2D pin — meant these
                    // assertions were parsed and then thrown away, so the
                    // tests carrying them counted as value-check passes
                    // without a single element ever being compared.
                    match actual.TryFind name with
                    | Some actualStr ->
                        let compareRows (actualRows: Num list list) =
                            if actualRows.Length <> expectedRows.Length then
                                Some ($"{name}: expected {expectedRows.Length} rows, got {actualRows.Length}")
                            else
                                let pairedRows = List.zip expectedRows actualRows |> List.mapi (fun i (e, a) -> (i, e, a))
                                match pairedRows |> List.tryFind (fun (_, e, a) -> e.Length <> a.Length) with
                                | Some (i, e, a) -> Some ($"{name}: row {i} expected {e.Length} elements, got {a.Length}")
                                | None ->
                                    pairedRows
                                    |> List.collect (fun (i, e, a) ->
                                        List.zip e a |> List.mapi (fun j (ev, av) -> ($"{name}: [{i}][{j}]", ev, av)))
                                    |> firstNumIssue tolerance (fun label ev av ->
                                        sprintf "%s expected %.17g, got %.17g (diff=%.3e)"
                                                label ev.Value av.Value (abs (ev.Value - av.Value)))
                        match tryParse2DList actualStr with
                        | Some actualRows -> compareRows actualRows
                        | None ->
                            match tryParse1DArray actualStr with
                            | Some flatActual ->
                                let flatExpected = List.concat expectedRows
                                if flatActual.Length <> flatExpected.Length then
                                    Some (sprintf "%s: expected %d elements (%d rows, row-major), got %d"
                                                  name flatExpected.Length expectedRows.Length flatActual.Length)
                                else
                                    List.zip flatExpected flatActual
                                    |> List.mapi (fun k (ev, av) -> ($"{name}: element {k} (row-major)", ev, av))
                                    |> firstNumIssue tolerance (fun label ev av ->
                                        sprintf "%s expected %.17g, got %.17g (diff=%.3e)"
                                                label ev.Value av.Value (abs (ev.Value - av.Value)))
                            | None -> Some ($"{name}: could not parse '{actualStr}' as a 2D array")
                    | None -> Some ($"{name}: not found in output")

                | ExpectedComplex (name, expectedReNum, expectedImNum) ->
                    let expectedRe, expectedIm = expectedReNum.Value, expectedImNum.Value
                    match actual.TryFind name with
                    | Some actualStr ->
                        let t = actualStr.Trim()
                        if t.StartsWith("(") && t.EndsWith(")") then
                            let inner = t.Substring(1, t.Length - 2)
                            match inner.Split([|','|], 2) with
                            | [| reStr; imStr |] ->
                                match tryParseNum reStr, tryParseNum imStr with
                                | Some re, Some im ->
                                    [ ($"{name}: real part", expectedReNum, re); ($"{name}: imaginary part", expectedImNum, im) ]
                                    |> firstNumIssue tolerance (fun _ _ _ ->
                                        sprintf "%s: expected (%g, %g), got (%g, %g)" name expectedRe expectedIm re.Value im.Value)
                                | _ -> Some ($"{name}: could not parse complex components from '{actualStr}'")
                            | _ -> Some ($"{name}: malformed complex output '{actualStr}'")
                        else Some (sprintf "%s: expected complex (%g, %g) but output '%s' isn't in (re,im) form" name expectedRe expectedIm actualStr)
                    | None -> Some ($"{name}: not found in output")
                
                | ExpectedArray1DComplex (name, expectedPairs) ->
                    match actual.TryFind name with
                    | Some actualStr ->
                        // `[(r1,i1), (r2,i2), ...]`, or the rows-bracketed form a
                        // rank-2 array prints. ONE parser for both the pin and
                        // the actual (parseComplexArray, which is depth-aware
                        // and flattens rows): the actual side used to carry its
                        // own `), (` split, which had to learn every shape twice
                        // and did not survive row brackets.
                        let t = actualStr.Trim()
                        if t.StartsWith("[") && t.EndsWith("]") then
                            let inner = t.Substring(1, t.Length - 2).Trim()
                            if String.IsNullOrWhiteSpace(inner) && expectedPairs.IsEmpty then None
                            else
                                match parseComplexArray t with
                                | Some actualPairs ->
                                    if actualPairs.Length <> expectedPairs.Length then
                                        Some ($"{name}: expected {expectedPairs.Length} complex elements, got {actualPairs.Length}")
                                    else
                                        let paired = List.zip expectedPairs actualPairs
                                        let valueMismatch =
                                            paired
                                            |> List.tryFind (fun ((eRe, eIm), (aRe, aIm)) ->
                                                not (floatEquals eRe.Value aRe.Value tolerance && floatEquals eIm.Value aIm.Value tolerance))
                                        match valueMismatch with
                                        | Some ((eRe, eIm), (aRe, aIm)) ->
                                            Some (sprintf "%s: expected element (%g, %g), got (%g, %g)" name eRe.Value eIm.Value aRe.Value aIm.Value)
                                        | None ->
                                            paired
                                            |> List.mapi (fun i ((eRe, eIm), (aRe, aIm)) ->
                                                [ ($"{name}: element {i} real part", eRe, aRe); ($"{name}: element {i} imaginary part", eIm, aIm) ])
                                            |> List.concat
                                            |> firstNumIssue tolerance (fun label _ _ -> $"{label}: value mismatch")
                                | None ->
                                    Some ($"{name}: could not parse complex array from '{actualStr}'")
                        else Some ($"{name}: expected complex array but output '{actualStr}' isn't in [(re,im),...] form")
                    | None -> Some ($"{name}: not found in output")

                | ExpectedString (name, expected) ->
                    // Scalar string output: `cout << name << endl` emits the
                    // raw chars without surrounding quotes, so the actual
                    // value text is compared directly against the expected
                    // unescaped contents.
                    match actual.TryFind name with
                    | Some actualStr ->
                        if actualStr.Trim() = expected then None
                        else Some ($"{name}: expected \"{expected}\", got \"{(actualStr.Trim())}\"")
                    | None -> Some ($"{name}: not found in output")

                | ExpectedAggregate (name, expected) ->
                    match actual.TryFind name with
                    | Some actualStr ->
                        if actualStr.Trim() = expected then None
                        else Some ($"{name}: expected {expected}, got {(actualStr.Trim())}")
                    | None -> Some ($"{name}: not found in output")

                | ExpectedArray1DString (name, expectedVals) ->
                    // Array print emits `[a, b, c]` with comma-separated raw
                    // chars (no quotes around elements). Split on `, ` to
                    // recover the per-element string and compare lists. A
                    // string element containing a literal `, ` would split
                    // incorrectly — flagged as a limitation since the print
                    // format itself is ambiguous in that case.
                    match actual.TryFind name with
                    | Some actualStr ->
                        let t = actualStr.Trim()
                        if t.StartsWith("[") && t.EndsWith("]") then
                            let inner = t.Substring(1, t.Length - 2)
                            let parts =
                                if String.IsNullOrWhiteSpace(inner) then []
                                else
                                    inner.Split([|", "|], StringSplitOptions.None)
                                    |> Array.map (_.Trim())
                                    |> Array.toList
                            if parts.Length <> expectedVals.Length then
                                Some ($"{name}: expected {expectedVals.Length} string elements, got {parts.Length} (\"{actualStr}\")")
                            else
                                let mismatch =
                                    List.zip expectedVals parts
                                    |> List.tryFind (fun (e, a) -> e <> a)
                                match mismatch with
                                | None -> None
                                | Some (e, a) -> Some ($"{name}: expected element \"{e}\", got \"{a}\"")
                        else Some ($"{name}: expected string array but output '{actualStr}' isn't in [a, b, ...] form")
                    | None -> Some ($"{name}: not found in output"))

        let allErrors = collapseErrors @ errors
        if allErrors.IsEmpty then Ok ()
        else Error allErrors

/// The first line of a program's output that shows a raw heap POINTER
/// (`samples: 0x1fe4df26e90`), or None. A printer that streams an address
/// instead of a value prints something different on every run, and both
/// differential normalizers used to mask `0x...` to make that "agree" -- which
/// hid the printer bug for as long as the mask stood. Program output never
/// legitimately contains an address (integers print in decimal; hex literals
/// are SOURCE syntax), so the gates now fail on one instead.
///
/// Eight or more hex digits after `0x`, not inside a word or a quoted string:
/// short enough for any 64-bit address a runtime prints, long enough that a
/// short `0x1F` a program deliberately printed as text is not mistaken for one.
let rawPointerLine (output: string) : string option =
    let re = System.Text.RegularExpressions.Regex(@"(?<![\w""])0x[0-9a-fA-F]{8,}\b")
    output.Replace("\r\n", "\n").Split('\n')
    |> Array.tryFind (fun l -> re.IsMatch l)
    |> Option.map _.Trim()

/// The `// ERROR:` / `// ERROR-CONTAINS:` lines `parseDiagPins` cannot turn
/// into the pin their author wrote, verbatim. `parseDiagPins` used to degrade
/// an unparseable `@ l:c` span to a CODE-ONLY pin -- `// ERROR: BL3006 @ 4;12`
/// silently asserted less than it said -- so the runners fail on these
/// instead. Rules: the code is `BL` + four digits; a span, when present, is
/// `l:c` or `l:c-l:c` with positive integers; `ERROR-CONTAINS:` needs text.
let parseMalformedDiagPinLines (source: string) : string list =
    let codeRe = System.Text.RegularExpressions.Regex(@"^BL\d{4}$")
    let lcRe = System.Text.RegularExpressions.Regex(@"^[1-9]\d*:[1-9]\d*$")
    [ for raw in source.Split('\n') do
        let t = raw.TrimEnd('\r').Trim()
        if t.StartsWith "// ERROR-CONTAINS:" then
            if t.Substring(18).Trim() = "" then yield t
        elif t.StartsWith "// ERROR:" then
            let spec = t.Substring(9).Trim()
            let parts = spec.Split([|'@'|], 2)
            let codeOk = codeRe.IsMatch(parts[0].Trim())
            let spanOk =
                parts.Length = 1
                || (let ends = parts[1].Trim().Split([|'-'|], 2)
                    ends |> Array.forall (fun e -> lcRe.IsMatch(e.Trim())))
            if not (codeOk && spanOk) then yield t ]

/// Every `// EXPECT:` line of a source, verbatim (trimmed). The reject-probe
/// rule needs the raw lines: an `=`-bearing `// EXPECT:` on a probe that is
/// refused before it runs parses as a pin nobody ever checks (tuples/005's
/// prose `requires N >= 2` read as the pin `... N > = 2`).
let expectLinesVerbatim (source: string) : string list =
    expectLines source |> List.map fst

/// `// NOPINS: <reason>` -- the explicit marker a value test that pins nothing
/// must carry (the runner fails an unmarked one: it would pass on "compiled
/// and exited 0" alone). Some reason text (possibly empty, which the runner
/// rejects), or None when there is no marker.
let parseNoPinsReason (source: string) : string option =
    source.Split('\n')
    |> Array.tryPick (fun raw ->
        let t = raw.TrimEnd('\r').Trim()
        if t.StartsWith "// NOPINS:" then Some (t.Substring(10).Trim())
        elif t = "// NOPINS" then Some ""
        else None)
