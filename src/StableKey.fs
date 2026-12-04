// STABLE KEYS (K17): the one printer for a structural cache key, in place of `sprintf "%A"`.
//
// `%A` is not a key printer: its output is F#'s debugging view, it is not promised stable across compiler
// versions, and it TRUNCATES (a list past 100 elements prints `...`), so two different values could share a
// key. `text` prints a value of the shapes the elaborators key on -- null / unit, strings, numbers, booleans,
// chars, tuples, lists, arrays and other sequences, F# records and unions -- in a bracketed, fully delimited
// form: every string is quoted with its quote and backslash escaped, every composite is enclosed, every
// element and field is separated. So the text parses back to a unique value of a given type: two keys built
// from values of one type are equal exactly when the values are structurally equal, which is the equality the
// elaborators' generated-function caches (ElabShapes.ensure, MLElaborate's `ensure`) dedupe on.
module Blade.StableKey

open System
open System.Collections
open Microsoft.FSharp.Reflection

let private quote (s: string) : string = "\"" + s.Replace("\\", "\\\\").Replace("\"", "\\\"") + "\""

/// The stable, injective text of `o` (see the file header).
let rec text (o: obj) : string =
    match o with
    | null -> "()"
    | :? string as s -> quote s
    | :? bool as b -> if b then "true" else "false"
    | :? char as c -> "'" + (if c = '\'' || c = '\\' then "\\" + string c else string c) + "'"
    | :? float as f -> f.ToString("R", Globalization.CultureInfo.InvariantCulture)
    | :? float32 as f -> f.ToString("R", Globalization.CultureInfo.InvariantCulture) + "f"
    | :? IFormattable as n when o.GetType().IsPrimitive || (o :? decimal) ->
        n.ToString(null, Globalization.CultureInfo.InvariantCulture)
    | _ ->
        let t = o.GetType()
        if FSharpType.IsTuple t then
            "(" + (FSharpValue.GetTupleFields o |> Array.map text |> String.concat ", ") + ")"
        elif FSharpType.IsRecord(t, true) then
            let fields = FSharpType.GetRecordFields(t, true)
            let values = FSharpValue.GetRecordFields(o, true)
            "{" + (Array.map2 (fun (p: Reflection.PropertyInfo) v -> p.Name + "=" + text v) fields values |> String.concat "; ") + "}"
        elif FSharpType.IsUnion(t, true) && not (t.IsGenericType && t.GetGenericTypeDefinition() = typedefof<_ list>) then
            let case, values = FSharpValue.GetUnionFields(o, t, true)
            if values.Length = 0 then case.Name
            else case.Name + "(" + (values |> Array.map text |> String.concat ", ") + ")"
        else
            match o with
            | :? IEnumerable as xs -> "[" + (xs |> Seq.cast<obj> |> Seq.map text |> String.concat "; ") + "]"
            | _ -> quote (o.ToString())
