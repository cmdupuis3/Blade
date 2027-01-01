// Evidence for dense swap chains, binding copies and named splices. This file
// projects the IR independently of the optimizer's candidate generator.
module Blade.TransposeReplay

open Blade.Types
open Blade.IR

type Action = Exchange of int * int | Negate | Conjugate
type Encoding = Dense | Anti64 | Hermitian128 | Complex128

type Side =
    { Root: IRId
      Axes: IRId list
      ResultAxes: IRId list
      Steps: Action list }
    member s.Swaps = s.Steps |> List.choose (function Exchange (i, j) -> Some (i, j) | _ -> None)

type Witness =
    { Subject: string
      ElementType: IRType
      Encoding: Encoding
      Source: Side
      Replacement: Side }

/// Only bare, nonvirtual arrays of ungrouped axes. The two leaves must
/// be the very same IR occurrence. No binding, write or call can intervene.
let denseRoot (expr: IRExpr) =
    match expr with
    | IRVar (_, ArrayElem a) ->
        not a.IsVirtual && a.IndexTypes.Length >= 2 &&
        a.IndexTypes |> List.forall (fun ix -> ix.IxKind = IxKPlain && ix.Symmetry = SymNone && ix.Rank = 1)
    | _ -> false

// Build the inverse permutation by exchanging slots, independently of
// StructuralTransform.summarize, which renames each axis in its forward map.
let private project (expr: IRExpr) =
    // WALKER: spine -- reject anything other than transposes ending at a dense variable.
    let rec walk swaps node =
        match node with
        | IRTranspose (inner, i, j) -> walk ((i, j) :: swaps) inner
        | IRVar (id, ArrayElem a) when denseRoot node ->
            let axes = a.IndexTypes |> List.map _.Id
            let rank = axes.Length
            let inRange k = 0 <= k && k < rank
            if not (swaps |> List.forall (fun (i, j) -> inRange i && inRange j)) then
                Error "a swap is outside the base rank"
            else
                let inverse = Array.init rank (fun i -> i)
                for i, j in swaps do
                    let temp = inverse[i]
                    inverse[i] <- inverse[j]
                    inverse[j] <- temp
                let resultType = typeOf expr
                match resultType with
                | ArrayElem r when r.ElemType = a.ElemType && r.IndexTypes.Length = rank ->
                    let indices = List.toArray a.IndexTypes
                    if r.IndexTypes <> (inverse |> Array.map (fun i -> indices[i]) |> Array.toList) then
                        Error "the result axes disagree with the projected swaps"
                    else
                        let side = { Root = id; Axes = axes; ResultAxes = r.IndexTypes |> List.map _.Id; Steps = swaps |> List.map Exchange }
                        Ok (side, node, a.ElemType, inverse)
                | _ -> Error "the result changes rank or element type"
        | _ -> Error "expected only swaps over a dense variable"
    walk [] expr

/// Check both IR trees, including the rebuilt candidate. No plan collector or
/// Lean installation is required for this guard (proof link transpose-normal-form).
let check (subject: string) (source: IRExpr) (replacement: IRExpr) : Result<Witness, string> =
    match project source, project replacement with
    | Error why, _ | _, Error why -> Error why
    | Ok (a, left, elem, p), Ok (b, right, _, q) ->
        if b.Swaps.IsEmpty || b.Swaps.Length >= a.Swaps.Length then
            Error "the replacement must be shorter and still make a copy"
        elif not (obj.ReferenceEquals(left, right)) then Error "the base occurrence changed"
        elif p <> q then Error "the swaps have different permutations"
        elif a.ResultAxes <> b.ResultAxes then Error "the result axes changed"
        else Ok { Subject = subject; ElementType = elem; Encoding = Dense; Source = a; Replacement = b }

/// A bare variable replacement is legal only when the entire RHS binds a
/// different assignable array. The caller projects the actual enclosing binder.
let checkCopy (subject: string) dst source replacement : Result<Witness, string> =
    match project source, project replacement with
    | Error why, _ | _, Error why -> Error why
    | Ok (a, left, elem, p), Ok (b, right, _, q) ->
        if a.Swaps.IsEmpty || not b.Swaps.IsEmpty || b.Root = dst then Error "invalid copy-on-bind site"
        elif not (obj.ReferenceEquals(left, right)) then Error "the base occurrence changed"
        elif p <> q || a.ResultAxes <> b.ResultAxes then Error "the chain is not an identity"
        else Ok { Subject = subject; ElementType = elem; Encoding = Dense; Source = a; Replacement = b }

/// Project both real chains independently before composing them. The
/// declared intermediate must be the exact binding read by the outer chain.
let checkSplice subject dst mid declaration source replacement =
    match project declaration, project source, project replacement with
    | Error why, _, _ | _, Error why, _ | _, _, Error why -> Error why
    | Ok (a, left, elem, p), Ok (b, read, _, q), Ok (c, right, _, _) ->
        if b.Root <> mid || mid = dst || mid = a.Root || dst = c.Root then Error "invalid splice bindings"
        elif a.Swaps.IsEmpty || b.Swaps.IsEmpty || not c.Swaps.IsEmpty then Error "expected a named identity"
        elif not (obj.ReferenceEquals(left, right)) || typeOf declaration <> typeOf read then Error "splice base or type changed"
        elif a.ResultAxes <> b.Axes || b.ResultAxes <> c.ResultAxes ||
             (q |> Array.mapi (fun k j -> p[j] <> k) |> Array.contains true) then Error "invalid composed permutation"
        else
            let combined = { a with ResultAxes = b.ResultAxes; Steps = a.Steps @ b.Steps }
            Ok ({ Subject = subject; ElementType = elem; Encoding = Dense; Source = combined; Replacement = c }, a, b)

/// Compact axes denote one storage slot even when the logical index is
/// rank two. The dense complex representation has two independent axes.
let payloadEncoding = function
    | IRVar (_, ArrayElem a) when not a.IsVirtual ->
        match a.ElemType, a.IndexTypes with
        | IRTScalar ETFloat64, [ i ] when i.Rank = 2 && i.IxKind = IxKPlain && i.Symmetry = SymAntisymmetric -> Some Anti64
        | IRTScalar ETComplex128, [ i ] when i.Rank = 2 && i.IxKind = IxKPlain && i.Symmetry = SymHermitian -> Some Hermitian128
        | IRTScalar ETComplex128, [ i; j ] when
            [ i; j ] |> List.forall (fun k -> k.Rank = 1 && k.IxKind = IxKPlain && k.Symmetry = SymNone) -> Some Complex128
        | _ -> None
    | _ -> None

let private payloadSide encoding expr =
    // WALKER: spine -- recognize just the stored payload actions for this representation.
    let rec walk steps node =
        match node with
        | IRArrayNegate x when encoding = Anti64 -> walk (Negate :: steps) x
        | IRArrayConjugate x when encoding = Complex128 || encoding = Hermitian128 ->
            walk (Conjugate :: steps) x
        | IRTranspose (x, i, j) when encoding = Complex128 && min i j = 0 && max i j = 1 ->
            walk (Exchange (i, j) :: steps) x
        | IRVar (root, ArrayElem a) when payloadEncoding node = Some encoding ->
            let axes = a.IndexTypes |> List.map _.Id
            let indices = List.fold (fun xs -> function Exchange _ -> List.rev xs | _ -> xs) a.IndexTypes steps
            match typeOf expr with
            | ArrayElem r when r.IndexTypes = indices && a.ElemType = r.ElemType && not r.IsVirtual ->
                Ok ({ Root = root; Axes = axes; ResultAxes = indices |> List.map _.Id; Steps = steps }, node, a.ElemType)
            | _ -> Error "payload action changes the stored layout"
        | _ -> Error "invalid action for this payload representation"
    walk [] expr

let checkPayload subject encoding dst intermediate source replacement =
    match payloadSide encoding source, payloadSide encoding replacement with
    | Error why, _ | _, Error why -> Error why
    | Ok (outer, read, elem), Ok (target, right, _) ->
        let joined =
            match intermediate with
            | None -> Ok (outer, read, None)
            | Some (mid, declaration) ->
                payloadSide encoding declaration |> Result.bind (fun (inner, left, _) ->
                    if outer.Root <> mid || mid = dst || mid = inner.Root || typeOf declaration <> typeOf read ||
                       inner.Steps <> [ Negate ] || outer.Steps <> [ Negate ] then Error "invalid named negation"
                    else Ok ({ inner with Steps = inner.Steps @ outer.Steps }, left, Some (inner, outer)))
        joined |> Result.bind (fun (original, left, parts) ->
            let signs = original.Steps |> List.filter (function Exchange _ -> false | _ -> true) |> List.length
            if target.Root = dst || not target.Steps.IsEmpty || not (obj.ReferenceEquals(left, right)) then
                Error "invalid payload copy-on-bind"
            elif signs = 0 || signs % 2 <> 0 || original.Swaps.Length % 2 <> 0 || original.ResultAxes <> target.Axes then
                Error "payload chain is not an identity"
            else Ok ({ Subject = subject; ElementType = elem; Encoding = encoding; Source = original; Replacement = target }, parts))
