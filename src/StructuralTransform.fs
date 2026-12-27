// The uniform, typed fragment of the structural-call and relative-action models
// (proof link structural-key, proof link relative-action).
// The caller owns axis legality, identity/version, purity and layout eligibility.
// A map between operands is never, by itself, permission to change a call.
module Blade.StructuralTransform

open Blade.Types
open Blade.Ast

/// One coordinate exchange in a known simple compact class. Kept separate
/// from a composed action (which can both negate and conjugate).
type Mirror = Preserve | Negate | Conjugate

let classOf = function
    | Preserve -> SymSymmetric
    | Negate -> SymAntisymmetric
    | Conjugate -> SymHermitian

/// Plain axes move data. Wreath exchanges require their own per-level fold
/// (proof link storage-mirrors).
let mirrorOf = function
    | SymSymmetric -> Some Preserve
    | SymAntisymmetric -> Some Negate
    | SymHermitian -> Some Conjugate
    | SymNone | SymWreath -> None

let gramMirror isComplex = if isComplex then Conjugate else Preserve

/// The inheritance obligation for one mapped argument. For a wreath this
/// describes the possible payload action, never a licence for a raw swap.
let inheritedMirror cls (levels: (int * bool) list) =
    match cls with
    | SymWreath when levels |> List.exists (snd >> not) -> Negate
    | _ -> mirrorOf cls |> Option.defaultValue Preserve

[<Struct>]
type Action = { Negated: bool; Conjugated: bool }

let action = function
    | Preserve -> { Negated = false; Conjugated = false }
    | Negate -> { Negated = true; Conjugated = false }
    | Conjugate -> { Negated = false; Conjugated = true }

/// Both generators commute and square to the identity on stored cells.
let compose a b =
    { Negated = a.Negated <> b.Negated
      Conjugated = a.Conjugated <> b.Conjugated }

/// Mirrors the model's `typedDispatch` (proof link sign-routes). Reuse leaves all ordinary
/// unification and zip checks in place, including joint parity for A +/- A.
type SignRoute = Reuse | Full | Gather of odd: bool

let signRoute op left right allowStrictQuotient =
    match mirrorOf left, mirrorOf right with
    | Some ((Negate | Preserve) as l), Some ((Negate | Preserve) as r)
        when l = Negate || r = Negate ->
        match op with
        // A strict result would hide s / 0. A / A stores its diagonal.
        // For integer A / S, -MIN = MIN but -(MIN / 2) <> MIN / 2.
        // Also, skipping the diagonal could suppress BL8013 on 0 / 0.
        | OpDiv when l = Preserve && r = Negate -> Full
        | OpDiv when l = Negate && r = Preserve && not allowStrictQuotient -> Full
        | OpMul | OpDiv -> Gather (compose (action l) (action r)).Negated
        | OpAdd | OpSub when l = r -> Reuse
        | _ -> Full
    | _ -> Reuse

type TnfOp =
    | TnfSwap of int * int
    | TnfNeg
    | TnfConj

/// Innermost operation first. Base component k reads output axis p[k]
/// (proof link structural-key).
/// Fold the uniform action alongside the permutation in one pass.
let summarize rank ops =
    let p = Array.init rank id
    let mutable a = action Preserve
    for op in ops do
        match op with
        | TnfSwap (x,y) ->
            for k in 0 .. rank-1 do
                p[k] <- if p[k] = x then y elif p[k] = y then x else p[k]
        | TnfNeg -> a <- compose a (action Negate)
        | TnfConj -> a <- compose a (action Conjugate)
    p,a

/// Compare at a common rank. This is evidence for the proof harness only.
/// Neither call specialization nor the planner consumes it yet.
let relative rank left right =
    let p,a = summarize rank left
    let q,b = summarize rank right
    if p = q then Some (compose a b) else None

/// The MINIMAL swap sequence of p (INNERMOST first), deterministic: peel the
/// outermost swap (k, p k) for the smallest moved k; each step fixes k and
/// every point p already fixed, so rank - cycles swaps (the minimum).
let private minimalSwaps (p: int[]) : (int * int) list =
    let q = Array.copy p
    let outerFirst = ResizeArray<int * int>()
    let mutable k = 0
    while k < q.Length do
        if q[k] = k then k <- k + 1
        else
            let a, b = min k (q[k]), max k (q[k])
            outerFirst.Add((a, b))
            for x in 0 .. q.Length - 1 do
                q[x] <- (if q[x] = a then b elif q[x] = b then a else q[x])
    outerFirst |> Seq.rev |> List.ofSeq

/// Keep the established deterministic swap order and replay the candidate
/// (proof link transpose-normal-form).
let normal rank ops =
    let p,a = summarize rank ops
    let swaps = minimalSwaps p |> List.map TnfSwap
    let nf = swaps @ (if a.Negated then [TnfNeg] else []) @ (if a.Conjugated then [TnfConj] else [])
    let q,b = summarize rank nf
    p, nf, p = q && a = b
