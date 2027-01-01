// Shared vocabulary for the dense memory and symbolic loop validators.
// Only closed numerical tokens and simple identifiers may enter Lean terms.
module internal Blade.BackendProjection

open System
open Blade.IR
open Blade.Types

type Fragment = Dense | Symbolic

type Projection =
    { Definitions: string list
      Statements: string list
      Cells: int64
      Fragment: Fragment }

type Layout =
    { Kind: ElemType
      Dims: int list }

let layoutUpTo limit ty =
    match stripUnits ty with
    | ArrayElem a when not a.IsVirtual && (a.IndexTypes.Length = 1 || a.IndexTypes.Length = 2) ->
        let dims = a.IndexTypes |> List.choose (fun ix ->
            match ix.Extent with
            | IRLit (IRLitInt n) when IRStorage.isPlainDenseAxis ix && n > 0L && n <= limit -> Some (int n)
            | _ -> None)
        match stripUnits a.ElemType with
        | IRTScalar (ETFloat64 | ETInt64 | ETFloat32 | ETInt32 as k) when dims.Length = a.IndexTypes.Length ->
            Some { Kind = k; Dims = dims }
        | _ -> None
    | IRTScalar (ETFloat64 | ETInt64 | ETFloat32 | ETInt32 as k) -> Some { Kind = k; Dims = [] }
    | _ -> None

let shape = function
    | [r;c] -> $".matrix {r} {c}"
    | [n] -> $".vector {n}"
    | _ -> ".scalar"

let constant kind init expr =
    let neg, value = match expr with IRUnaryOp (IRNeg, v) -> true, v | _ -> false, expr
    let decimalPoint (s: string) = if s.Contains "." || s.Contains "E" then s else s + ".0"
    let signed (s: string) = if neg && (not init || kind = ETInt32) then $"-({s})" else s
    match kind, value with
    | ETInt32, IRUnaryOp (IRCast (ETInt32, _), IRLit (IRLitInt n))
        when n >= 0L && n <= int64 Int32.MaxValue ->
        Some (signed $"static_cast<int32_t>({n}LL)")
    | ETFloat32, IRLit (IRLitFloat32 f) when Single.IsFinite f ->
        let token =
            if init then
                let n = if neg then -float f else float f
                decimalPoint (n.ToString("R", Globalization.CultureInfo.InvariantCulture))
            else decimalPoint (f.ToString("R", Globalization.CultureInfo.InvariantCulture)) + "f"
        Some (signed token)
    | ETInt64, IRLit (IRLitInt n) ->
        if n = Int64.MinValue then None
        else
            let i = if neg && init then -n else n
            let suffix = if init then "" else "LL"
            Some (signed (i.ToString(Globalization.CultureInfo.InvariantCulture) + suffix))
    | ETFloat64, IRLit (IRLitFloat f) when Double.IsFinite f ->
        let n = if neg && init then -f else f
        let s = n.ToString("R", Globalization.CultureInfo.InvariantCulture)
        Some (signed (decimalPoint s))
    | _ -> None

let cells dims items =
    match dims with
    | [n] when List.length items = n -> Some items
    | [r;c] when List.length items = r ->
        let rows = items |> List.choose (function IRArrayLit (row, _) when row.Length = c -> Some row | _ -> None)
        if rows.Length = r then Some (List.concat rows) else None
    | _ -> None

let index dims indices =
    let literal = function
        | IRLit (IRLitInt i) when i >= 0L && i <= int64 Int32.MaxValue -> Some (int i)
        | _ -> None
    let coords = List.choose literal indices
    if coords.Length <> List.length indices then None
    else
        match dims, coords with
        | [n], [j] when j < n -> Some (0,j)
        | [r;c], [i;j] when i < r && j < c -> Some (i,j)
        | _ -> None

let simpleName (s: string) =
    s.Length > 0 && s.Length <= 48 && Char.IsAsciiLetter s[0] &&
    s |> Seq.forall (fun c -> Char.IsAsciiLetterOrDigit c || c = '_')

let kindName = function
    | ETFloat64 -> ".f64"
    | ETInt64 -> ".i64"
    | ETFloat32 -> ".f32"
    | ETInt32 -> ".i32"
    | _ -> Blade.Failure.unreachable "backend verification" "unprojected element type"

let definition (b: IRBinding) name l =
    $"def v{b.Id} : Ref := ⟨{b.Id},\"{name}\",{kindName l.Kind},{shape l.Dims}⟩"
