// The wrap split: the innermost loop of a map, cut where a periodic subscript wraps (rule `wrap-split v1`).
//
// WHY. `x((i + 1) % n)` is how a periodic neighbour is written (formalism 3.10). The remainder keeps the
// loop scalar in g++ and in clang: the subscript is no affine function of the counter. It is one on each
// side of the wrap. So the loop over 0 .. n-1 becomes a long interior, in which every such subscript is
// `i + c` and the reads are ordinary vector loads, and the few cells at the ends, which keep the kernel as
// written. The run-time range check of the subscript (BL8006) is decided on the interior as well, and so
// is a comparison of the counter with a literal (`if i == 0 then x(n - 1) else x(i - 1)`).
//
// WHAT IT CHANGES. No value and no order: the cells are computed in the same order, each by the same
// arithmetic. Only integer expressions of the counter are replaced, by the value they have there.
//
// THE FACTS. `splitKernel` is a pure function of the kernel body, the counter's parameter and the literal
// trip count, over the shared IR. Both emitters ask it at their innermost level, so what `ad.jvp` or a
// fusion built is covered as the kernel the user wrote. It recognizes, for the counter i:
//   affine forms   a * i + b with literal a and b, through lets, casts and signs
//   remainders     (a * i + b) % n with a literal n > 0; Blade's `%` truncates, so the sign follows the
//                  dividend, and the quotient is constant between two wraps
//   comparisons    of two affine forms
//
// WHAT IT DECLINES. An offset or a modulus that is no literal, a trip count that is not one, a kernel with
// a loop of its own (it does not vectorize either way) or with a write, a level of a triangle, a fused or
// folding nest, a range with no long stretch between two wraps (`i % 2`), and a kernel so large that the
// copies would cost compile time.
module Blade.OptimizeWrapSplit

open Blade.Types
open Blade.Ast
open Blade.IR
open Blade.OptimizeGates
open Blade.OptimizePlans

/// BLADE_WRAP_SPLIT=0|off keeps the one loop with its remainders; unset = on. Read per call.
let wrapSplitEnabled () = gateOn Blade.Knobs.wrapSplit

/// One stretch [Lo, Hi) of the counter. Body = the kernel with its remainders resolved, None = as written.
type SplitPiece = { Lo: int64; Hi: int64; Body: IRExpr option }

/// A stretch this long gets a loop of its own; shorter ones keep the kernel as written.
let private longPiece = 8L
/// More remainder steps than this in one stretch are no wrap (`i % 2`): that site stays.
let private maxCuts = 6
/// Copies of the kernel times its size, in IR nodes.
let private maxNodes = 4000

/// a * i + b
[<Struct>]
type private Affine = { A: int64; B: int64 }

let private sizeOf (e: IRExpr) : int =
    let mutable n = 0
    iterIRExpr (fun _ -> n <- n + 1) e
    n

let private isInt (e: IRExpr) : bool =
    match Blade.IRTotality.scalarElem (typeOf e) with
    | Some (ETInt64 | ETInt32) -> true
    | _ -> false

/// The affine form of an integer expression in the counter `i`, whose values stay far inside 32 bits for
/// every counter below `n` (so no width wraps); None when it has none.
// WALKER: evaluator -- the affine form of an integer expression; default None = "has none", safe because the site that asked then stays as written
let rec private affineOf (i: IRId) (n: int64) (env: Map<IRId, Affine>) (e: IRExpr) : Affine option =
    // TAILCALLS-OFF: grows with the nesting of the expression; guarded by StackGuard.
    StackGuard.check "wrap split" noSpan
    let bounded (f: Affine) =
        let limit = 1L <<< 30
        if abs f.A <= 1024L && abs f.B < limit && abs f.A * n < limit then Some f else None
    match e with
    | IRLit (IRLitInt k) when abs k < (1L <<< 30) -> Some { A = 0L; B = k }
    | IRVar (id, _) when id = i -> Some { A = 1L; B = 0L }
    | IRVar (id, _) -> Map.tryFind id env
    | IRUnaryOp (IRNeg, x) -> affineOf i n env x |> Option.map (fun f -> { A = -f.A; B = -f.B })
    | IRUnaryOp (IRCast ((ETInt64 | ETInt32), _), x) when isInt x || (match x with IRVar (id, _) -> id = i | _ -> false) -> affineOf i n env x
    | IRBinOp (IRElementwise, (IRAdd | IRSub | IRMul as op), l, r, _) ->
        (match affineOf i n env l, affineOf i n env r with
         | Some a, Some b ->
             (match op with
              | IRAdd -> bounded { A = a.A + b.A; B = a.B + b.B }
              | IRSub -> bounded { A = a.A - b.A; B = a.B - b.B }
              | _ when a.A = 0L && abs a.B <= 1024L && abs b.B <= (1L <<< 20) -> bounded { A = a.B * b.A; B = a.B * b.B }
              | _ when b.A = 0L && abs b.B <= 1024L && abs a.B <= (1L <<< 20) -> bounded { A = a.A * b.B; B = a.B * b.B }
              | _ -> None)
         | _ -> None)
    | _ -> None

/// The program's module constants (`let static n`), for a kernel that names one: `if i < n - 1`, `(i + 1) % n`.
/// A binding with a literal integer value that no body assigns. Called once a module, by Lowering.
let noteIntConstants (programFuncs: IRCallable list) (modul: IRModule) : unit =
    let assigned = System.Collections.Generic.HashSet<IRId>()
    let scan (e: IRExpr) = iterIRExpr (function IRAssign (IRVar (id, _), _) -> assigned.Add id |> ignore | _ -> ()) e
    for f in programFuncs do scan f.Body
    for f in modul.Functions do scan f.Body
    for b in modul.Bindings do scan b.Value
    let found =
        modul.Bindings |> List.choose (fun b ->
            match b.Value with
            | (IRLit (IRLitInt v) | IRUnaryOp (IRCast ((ETInt64 | ETInt32), _), IRLit (IRLitInt v))) when b.IsConst && not b.IsMutable && not (assigned.Contains b.Id) -> Some (b.Id, v)
            | _ -> None)
    if not found.IsEmpty then
        updatePlans (fun p -> { p with IntConstants = found |> List.fold (fun m (id, v) -> Map.add id v m) p.IntConstants })

let private at (f: Affine) (x: int64) : int64 = f.A * x + f.B

/// The places in (lo, hi) where the monotone step function `g` changes; None past `maxCuts`.
let private changes (g: int64 -> int64) (lo: int64) (hi: int64) : int64 list option =
    let rec go (from: int64) (found: int64 list) =
        if g from = g (hi - 1L) then Some (List.rev found)
        elif found.Length >= maxCuts then None
        else
            // the first x in (from, hi) with another value than g from
            let mutable same = from
            let mutable other = hi - 1L
            while other - same > 1L do
                let mid = same + (other - same) / 2L
                if g mid = g from then same <- mid else other <- mid
            go other (other :: found)
    if hi - lo < 2L then Some [] else go lo []

/// A site the split can decide: its step function (monotone in the counter).
let private siteStep (i: IRId) (n: int64) (env: Map<IRId, Affine>) (e: IRExpr) : (int64 -> int64) option =
    match e with
    | IRBinOp (IRElementwise, IRMod, x, IRLit (IRLitInt m), _) when m > 0L && m < (1L <<< 30) && isInt x ->
        affineOf i n env x |> Option.map (fun f -> fun k -> at f k / m)
    | IRBinOp (IRElementwise, (IREq | IRNeq | IRLt | IRLe | IRGt | IRGe as op), l, r, _) ->
        (match affineOf i n env l, affineOf i n env r with
         | Some a, Some b ->
             let d = { A = a.A - b.A; B = a.B - b.B }
             // (the sign, as coarse as the comparison reads it: a cut fewer)
             Some (fun k ->
                match op, sign (at d k) with
                | (IRLt | IRGe), 0 -> 1L
                | (IRLe | IRGt), 0 -> -1L
                | _, s -> int64 s)
         | _ -> None)
    | _ -> None

/// The kernel on [lo, hi): every site that has one value there is replaced by it, and the places inside
/// where some other site changes. A remainder with too many steps contributes no place and stays.
let private specialize (i: IRId) (n: int64) (lo: int64) (hi: int64) (body: IRExpr) : IRExpr * Set<int64> =
    let mutable cuts = Set.empty
    let constantOn (g: int64 -> int64) =
        if g lo = g (hi - 1L) then Some (g lo)
        else
            (match changes g lo hi with
             | Some ps -> cuts <- Set.union cuts (Set.ofList ps)
             | None -> ())
            None
    let boolLit b = IRLit (IRLitBool b)
    // WALKER: rule -- rewrites remainders, comparisons and what they decide; default = the node over its rewritten children, safe because every replacement is the value the expression has on the stretch
    let rec go (env: Map<IRId, Affine>) (e: IRExpr) : IRExpr =
        // TAILCALLS-OFF: grows with the nesting of the kernel; guarded by StackGuard.
        StackGuard.check "wrap split" noSpan
        match e with
        | IRLet (id, v, rest) ->
            let v' = go env v
            // a check decided true is the unit it returns
            (match v' with
             | IRLit IRLitUnit when v <> v' -> go env rest
             | _ ->
                let env' = match (if isInt v' then affineOf i n env v' else None) with Some f -> Map.add id f env | None -> Map.remove id env
                IRLet (id, v', go env' rest))
        | IRConstraintCheck _ ->
            (match e with
             | ExprShape (kids, rebuild) ->
                let kids' = kids |> List.map (go env)
                (match kids' with
                 | [ IRLit (IRLitBool true) ] -> IRLit IRLitUnit
                 | _ -> rebuild kids'))
        | IRIf (c, a, b) ->
            (match go env c with
             | IRLit (IRLitBool true) -> go env a
             | IRLit (IRLitBool false) -> go env b
             | c' -> IRIf (c', go env a, go env b))
        | IRUnaryOp (IRNot, x) ->
            (match go env x with
             | IRLit (IRLitBool b) -> boolLit (not b)
             | x' -> IRUnaryOp (IRNot, x'))
        | IRBinOp (IRElementwise, (IRAnd | IROr as op), l, r, loc) ->
            (match op, go env l, go env r with
             | IRAnd, IRLit (IRLitBool true), x | IRAnd, x, IRLit (IRLitBool true)
             | IROr, IRLit (IRLitBool false), x | IROr, x, IRLit (IRLitBool false) -> x
             | IRAnd, IRLit (IRLitBool false), _ -> boolLit false
             | IROr, IRLit (IRLitBool true), _ -> boolLit true
             | _, l', r' -> IRBinOp (IRElementwise, op, l', r', loc))
        | IRBinOp (IRElementwise, op, l, r, loc) ->
            let l' = go env l
            let r' = go env r
            let e' = IRBinOp (IRElementwise, op, l', r', loc)
            (match siteStep i n env e' |> Option.bind constantOn with
             | None -> e'
             | Some v ->
                match op, r' with
                | IRMod, IRLit (IRLitInt m) ->
                    if v = 0L then l' else IRBinOp (IRElementwise, IRSub, l', IRLit (IRLitInt (v * m)), loc)
                | IREq, _ -> boolLit (v = 0L)
                | IRNeq, _ -> boolLit (v <> 0L)
                | IRLt, _ -> boolLit (v < 0L)
                | IRLe, _ -> boolLit (v <= 0L)
                | IRGt, _ -> boolLit (v > 0L)
                | IRGe, _ -> boolLit (v >= 0L)
                | _ -> e')
        | ExprShape (kids, rebuild) -> rebuild (kids |> List.map (go env))
    let body' = go Map.empty body
    body', cuts

/// The decline of a kernel that has none of the sites: no plan line is written for it.
let nothingToSplit = "no remainder and no comparison of the counter"

/// The pieces of the counter's range [0, n), in order, or why the loop stays one. `i` is the kernel's
/// parameter that holds the counter plus `offset`.
let splitKernel (i: IRId) (offset: int64) (n: int64) (written: IRExpr) : Result<SplitPiece list, string> =
    let constants = (plans ()).IntConstants
    let body =
        if constants.IsEmpty then written
        else written |> mapIRExpr (function IRVar (id, t) as v -> (match Map.tryFind id constants with Some k when isInt v && (match t with IRTScalar _ -> true | _ -> false) -> IRLit (IRLitInt k) | _ -> v) | e -> e)
    let anySite = body |> existsIRExpr (function IRBinOp (IRElementwise, (IRMod | IREq | IRNeq | IRLt | IRLe | IRGt | IRGe), _, _, _) -> true | _ -> false)
    if not anySite then Error nothingToSplit
    elif offset < 0L || offset > (1L <<< 20) || n > (1L <<< 28) then Error "the range is out of the analysis' bounds"
    elif n < longPiece then Error $"the loop has {n} cells"
    else
    let top = offset + n
    // The counter's own values, x = k + offset. A cut can uncover another one (a remainder of a remainder).
    let rec pieces (depth: int) (lo: int64) (hi: int64) (b: IRExpr) : (int64 * int64 * IRExpr) list =
        let (b', cuts) = specialize i top lo hi b
        if cuts.IsEmpty || depth = 0 then [ (lo, hi, b') ]
        else
            let edges = [ yield lo; yield! Set.toList cuts; yield hi ]
            edges |> List.pairwise |> List.collect (fun (l, h) ->
                if h - l >= longPiece then pieces (depth - 1) l h b else [ (l, h, b) ])
    let all = pieces 3 offset top body
    let long = all |> List.filter (fun (l, h, b) -> h - l >= longPiece && b <> body)
    let covered = long |> List.sumBy (fun (l, h, _) -> h - l)
    // (a counter read through a name, `let k = Int64(i)`, is seen here and not before)
    if (match all with [ (_, _, b) ] -> b = body | _ -> false) then Error nothingToSplit
    elif long.IsEmpty then Error "no long stretch between two wraps"
    elif covered * 2L < n then Error "the long stretches cover less than half of the range"
    elif long.Length > 3 then Error $"{long.Length} long stretches"
    elif (long.Length + long.Length + 1) * sizeOf body > maxNodes then Error $"the kernel is too large to repeat ({sizeOf body} nodes)"
    else
        let step (acc: SplitPiece list) (l: int64, h: int64, b: IRExpr) =
            let mine = { Lo = l - offset; Hi = h - offset; Body = (if h - l >= longPiece && b <> body then Some b else None) }
            match acc with
            | prev :: rest when prev.Body.IsNone && mine.Body.IsNone -> { prev with Hi = mine.Hi } :: rest
            | _ -> mine :: acc
        Ok (all |> List.fold step [] |> List.rev)

/// One `wrap-split` v1 record of `blade plan`.
let recordWrapSplit (subject: string) (outcome: Blade.Effects.DecisionOutcome) (evidence: string list) : unit =
    Blade.Effects.Decisions.record
        { Blade.Effects.Rule = "wrap-split"; Version = 1
          Span = noSpan; Subject = subject; Outcome = outcome; Evidence = evidence }

let describePieces (pieces: SplitPiece list) : string list =
    let one (p: SplitPiece) = match p.Body with Some _ -> $"[{p.Lo}, {p.Hi}) without a wrap" | None -> $"[{p.Lo}, {p.Hi}) as written"
    [ "the innermost loop runs as " + (pieces |> List.map one |> String.concat ", ")
      "the same cells in the same order: only integer expressions of the counter are replaced, by their values" ]
