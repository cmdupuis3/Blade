// STABLE KEYS (K17): the one printer for a structural cache key, in place of `sprintf "%A"`.
//
// `%A` is not a key printer: its output is F#'s debugging view, it is not promised stable across compiler
// versions, and it TRUNCATES (a list past 100 elements prints `...`), so two different values could share a
// key. `text` prints a value of the shapes the compiler keys on -- null / unit, strings, numbers (bigint
// included), booleans, chars, enums, tuples, F# records and unions, F# lists, Maps and Sets, arrays, the
// key/value pairs a Map enumerates, and an object that names its own key text (`IStableKey`) -- in a
// bracketed, fully delimited form: every string is quoted with its quote and backslash escaped, every
// composite is enclosed, every element and field is separated. So the text parses back to a unique value of
// a given type: two keys built from values of one type are equal exactly when the values are structurally
// equal, which is the equality the elaborators' generated-function caches (ElabShapes.ensure, MLElaborate's
// `ensure`) and the type checker's instance cache dedupe on.
//
// IT FAILS CLOSED: an object of any other type (a class with reference equality, a mutable collection, a lazy
// sequence) has no structural text, and printing its `ToString()` would make two different values share a key
// (a `KeyValuePair` printed `[a, 1]` for the string "a" and for the number a alike). Such an object is an
// INTERNAL failure (BL9001, the type named), never a guess. A new keyed type is either structural or
// implements `IStableKey`.
module Blade.StableKey

open System
open System.Collections
open Microsoft.FSharp.Reflection

/// A type that names its own key text: a class with no structural shape for `text` to read. The text must be
/// self-delimiting (it is spliced between separators) and must tell apart every two values the key's caches
/// must keep apart (IR.SrcLoc: its location, as the percent-A key it replaced printed it). Null-admitting, so a
/// class that allows null (SrcLoc) may implement it.
[<AllowNullLiteral>]
type IStableKey =
    abstract StableKeyText : string

/// `s` as a quoted key string: its quote and backslash escaped.
let quote (s: string) : string = "\"" + s.Replace("\\", "\\\\").Replace("\"", "\\\"") + "\""

let private isGenericOf (def: Type) (t: Type) = t.IsGenericType && t.GetGenericTypeDefinition() = def

/// The stable, injective text of `o` (see the file header).
let rec text (o: objnull) : string =
    // TAILCALLS-OFF: a key of a deep tree (an AST, an IR type) recurses per level: a tree too deep is BL7006.
    // (Blade.Failure.checkStack, not StackGuard: this file is also compiled into the ML oracle, whose stand-in
    // defines only internalError and checkStack.)
    Blade.Failure.checkStack "stable key"
    match o with
    | null -> "()"
    | o -> textOf o

/// `text` of a value that is not null (`box ()` and `box None` are null: `text` prints them).
and private textOf (o: obj) : string =
    match o with
    | :? IStableKey as k -> k.StableKeyText
    | :? string as s -> quote s
    | :? bool as b -> if b then "true" else "false"
    | :? char as c -> "'" + (if c = '\'' || c = '\\' then "\\" + string c else string c) + "'"
    | :? float as f -> f.ToString("R", Globalization.CultureInfo.InvariantCulture)
    | :? float32 as f -> f.ToString("R", Globalization.CultureInfo.InvariantCulture) + "f"
    | :? IFormattable as n when o.GetType().IsPrimitive || (o :? decimal) ->
        n.ToString(null, Globalization.CultureInfo.InvariantCulture)
    | :? Numerics.BigInteger as n -> n.ToString(Globalization.CultureInfo.InvariantCulture) + "I"
    | _ ->
        let t = o.GetType()
        if t.IsEnum then t.Name + "." + o.ToString()
        elif FSharpType.IsTuple t then
            "(" + (FSharpValue.GetTupleFields o |> Array.map text |> String.concat ", ") + ")"
        elif FSharpType.IsRecord(t, true) then
            let fields = FSharpType.GetRecordFields(t, true)
            let values = FSharpValue.GetRecordFields(o, true)
            "{" + (Array.map2 (fun (p: Reflection.PropertyInfo) v -> p.Name + "=" + text v) fields values |> String.concat "; ") + "}"
        elif FSharpType.IsUnion(t, true) && not (isGenericOf typedefof<obj list> t) then
            let case, values = FSharpValue.GetUnionFields(o, t, true)
            if values.Length = 0 then case.Name
            else case.Name + "(" + (values |> Array.map text |> String.concat ", ") + ")"
        elif isGenericOf typedefof<Generic.KeyValuePair<obj, obj>> t then
            // What a Map enumerates: the pair, each side by its own text.
            let side (name: string) = match t.GetProperty name with null -> Blade.Failure.internalError "stable key" $"a KeyValuePair has no {name}" | p -> p.GetValue o
            "(" + text (side "Key") + " => " + text (side "Value") + ")"
        elif t.IsArray || isGenericOf typedefof<obj list> t || isGenericOf typedefof<Map<int, obj>> t
             || isGenericOf typedefof<Set<_>> t then
            // Structural collections, enumerated in their own (structural) order: an F# Map or Set in key order.
            "[" + ((o :?> IEnumerable) |> Seq.cast<obj> |> Seq.map text |> String.concat "; ") + "]"
        else
            // Only `Blade.Failure.internalError` (the ML oracle's stand-in defines that one function).
            Blade.Failure.internalError "stable key"
                $"an object of type {t.FullName} the key printer does not know: it has no structural text (make it structural or implement StableKey.IStableKey)"
