// Immutable facts from one type check. Binder IDs are SSA versions within
// the module. No certificate or storage graph survives beginOptimization.
module Blade.StructuralReplay

open Blade.Types
open Blade.IR
open Blade.StructuralTransform

type Layout = F64 | I64 | C128 | F32 | I32 | C64

type Certificate =
    { Scope: string
      Origin: IRId
      Version: IRId
      Layout: Layout
      Axes: IRId list
      ResultAxes: IRId list
      Steps: TnfOp list
      Normal: TnfOp list
      Permutation: int list
      Negative: bool
      Conjugated: bool }

/// Target is the representative actually selected for a use. A declaration
/// additionally records the binder being registered, including a plain alias.
type Selection = Root | Mapped | Named of IRId * TnfOp list
type Proposal =
    { Subject: string
      Certificate: Certificate
      Binding: IRId option
      Through: IRId option
      Selected: Selection }

type Pending =
    { Scope: string
      Subject: string
      Proposal: Result<Proposal, string> }

type Path = (IRId * TnfOp list) list

let private layout (t: IRType) =
    match stripUnits t with
    | ArrayElem a when not a.IsVirtual && not a.IndexTypes.IsEmpty &&
                       a.IndexTypes |> List.forall (fun ix -> ix.IxKind = IxKPlain && ix.Rank > 0) ->
        let kind =
            match stripUnits a.ElemType with
            | IRTScalar ETFloat64 -> Some F64
            | IRTScalar ETInt64 -> Some I64
            | IRTScalar ETComplex128 -> Some C128
            | IRTScalar ETFloat32 -> Some F32
            | IRTScalar ETInt32 -> Some I32
            | IRTScalar ETComplex64 -> Some C64
            | _ -> None
        kind |> Option.map (fun e -> e, a.IndexTypes |> List.collect (fun ix -> List.replicate ix.Rank ix.Id))
    | _ -> None

// Replay an inverse slot permutation, independent of the optimizer's
// forward fold. Equal axis extents or repeated IDs cannot hide a bad map.
let private project e (axes: IRId list) ops =
    let incoming = Array.init axes.Length id
    let mutable sign, star, legal = false, false, true
    for op in ops do
        match op with
        | TnfSwap (i,j) when i >= 0 && j >= 0 && i < axes.Length && j < axes.Length && i <> j ->
            let tmp = incoming[i]
            incoming[i] <- incoming[j]
            incoming[j] <- tmp
        | TnfNeg -> sign <- not sign
        | TnfConj when e = C64 || e = C128 -> star <- not star
        | _ -> legal <- false
    let source = List.toArray axes
    let forward = Array.zeroCreate incoming.Length
    incoming |> Array.iteri (fun i j -> forward[j] <- i)
    if legal then Some (Array.toList forward, sign, star, Array.toList (Array.map (fun k -> source[k]) incoming))
    else None

let valid (c: Certificate) =
    let expected = Some (c.Permutation, c.Negative, c.Conjugated, c.ResultAxes)
    not c.Axes.IsEmpty && project c.Layout c.Axes c.Steps = expected &&
    project c.Layout c.Axes c.Normal = expected

let validSelection (c: Certificate) = function
    | Root -> c.Normal.IsEmpty
    | Mapped -> not c.Normal.IsEmpty
    | Named (_, word) -> project c.Layout c.Axes word = project c.Layout c.Axes c.Steps

let propose subject origin version rootType resultType steps (p: int[]) (a: Action) binding through selected =
    let proposal =
        match layout rootType, layout resultType with
        | Some (e, axes), Some (e', out) when e = e' && axes.Length = p.Length ->
            let _, nf, _ = normal axes.Length steps
            let c =
                { Scope = ""; Origin = origin; Version = version; Layout = e; Axes = axes
                  ResultAxes = out; Steps = steps; Normal = nf; Permutation = List.ofArray p
                  Negative = a.Negated; Conjugated = a.Conjugated }
            if not (valid c) then Error "typed action or domain outside the replay fragment"
            else Ok { Subject = subject; Certificate = c; Binding = binding; Through = through; Selected = selected }
        | _ -> Error "unsupported typed array representation"
    { Scope = ""; Subject = subject; Proposal = proposal }

let inModule scope (p: Pending) =
    let stamp (v: Proposal) = { v with Certificate = { v.Certificate with Scope = scope } }
    { p with Scope = scope; Proposal = Result.map stamp p.Proposal }

let private peel expr =
    // WALKER: spine -- stop at the first non-transform and check the leaf independently.
    let rec loop ops node =
        match node with
        | IRTranspose (x, i, j) -> loop (TnfSwap (i,j) :: ops) x
        | IRArrayNegate x -> loop (TnfNeg :: ops) x
        | IRArrayConjugate x -> loop (TnfConj :: ops) x
        | _ -> ops, node
    loop [] expr

/// A type-checker's representative must still denote its recorded
/// origin, axes and action. Re-read the actual declarations, including
/// alias links, and return every binder whose snapshot is required.
let reconcile (byId: Map<IRId, IRBinding>) (p: Proposal) =
    let c = p.Certificate
    let mutable watched = Set.singleton c.Origin
    let trace id =
        let mutable seen = Set.empty
        let mutable head = id
        let mutable ops = []
        let mutable ok = true
        while ok && head <> c.Origin do
            if seen |> Set.contains head then ok <- false
            else
                seen <- seen.Add head
                match byId.TryFind head with
                | None -> ok <- false
                | Some b ->
                    match peel b.Value with
                    | steps, IRVar (parent, _) ->
                        head <- parent
                        ops <- steps @ ops
                    | _ -> ok <- false
        watched <- Set.union watched seen
        if ok then Some ops else None
    let represents id =
        match trace id, byId.TryFind id with
        | Some ops, Some b ->
            layout b.Type = Some (c.Layout, c.ResultAxes) &&
            project c.Layout c.Axes ops = project c.Layout c.Axes c.Steps
        | _ -> false
    let chosen =
        match p.Selected with
        | Named (id, ops) -> trace id = Some ops && represents id
        | selection -> validSelection c selection
    let via =
        match p.Through with
        | None -> true
        | Some id ->
            match trace id with
            | Some prefix -> List.truncate prefix.Length c.Steps = prefix
            | None -> false
    let matches id = byId.TryFind id |> Option.exists (fun b -> layout b.Type = Some (c.Layout, c.Axes))
    if valid c && matches c.Origin && matches c.Version && trace c.Version = Some [] &&
       chosen && via && Option.forall represents p.Binding then Some (Set.toList watched)
    else None

type ProjectionError = OutsideFragment | InvalidProjection of string

/// Compose the actual intervening declarations in evaluation order. Only
/// the innermost leaf may be reused by the replacement. Nothing is inferred
/// from a subject name, the decision text or equal-looking dimensions.
let check scope (path: (IRId * IRExpr) list) source replacement =
    let tail, leaf = peel source
    let target, right = peel replacement
    let mutable left = leaf
    let mutable parts = []
    let mutable validPath = true
    for mid, declaration in List.rev path do
        let word, inner = peel declaration
        match left with
        | IRVar (id, t) when id = mid && t = typeOf declaration && not word.IsEmpty ->
            parts <- (mid, word) :: parts
            left <- inner
        | _ -> validPath <- false
    let steps = (parts |> List.collect snd) @ tail
    match left, layout (typeOf left), layout (typeOf source), layout (typeOf replacement) with
    | IRVar (root, _), Some (e, axes), Some (e', out), Some (e'', out') ->
        match project e axes steps with
        | None -> Error OutsideFragment
        | Some (p,n,c,result) ->
            let k =
                { Scope = scope; Origin = root; Version = root; Layout = e; Axes = axes
                  ResultAxes = out; Steps = steps; Normal = target; Permutation = p
                  Negative = n; Conjugated = c }
            if not validPath || not (obj.ReferenceEquals(left, right)) || List.isEmpty tail ||
               result <> out || out <> out' || e <> e' || e <> e'' || target.Length >= steps.Length ||
               not (valid k) then Error (InvalidProjection "structural replay changed the leaf, domain, payload or permutation")
            else Ok (k, parts, tail)
    | _ -> Error OutsideFragment
