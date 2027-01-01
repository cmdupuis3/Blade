// Integer ranges of IR expressions, and the run-time checks they prove (rule `range-proof v1`).
//
// THE QUERY. `intervalOf env e` answers "the value of the integer expression `e` lies in [Lo, Hi]". The
// environment holds what is known of names: `loopEnv` of a counted loop, `kernelEnvs` of the parameters
// and captures of every callable of a module, `assume` for a condition that holds. Generators may call it
// on the final IR: it is a pure function of the tree and keeps no table.
//
// THE FACTS. A kernel parameter that a `range<..>`, a halo or a static domain feeds lies inside that
// index set, at EVERY application of the kernel; a loop variable lies between its bounds; a `let` has its
// value's range; a branch is entered only when its condition held. A name that anything assigns has none.
//
// THE CLOSED WORLD. What is assumed of a NAMED function's parameters is the hull over every call in the
// program: `function g(m: T^1, k: Int64) = m(k)` called only as `g(A, 1)` reads without a check. That is
// sound ONLY because the compiler sees every caller that can ever run: there is no separate compilation,
// no exported function and no foreign caller. A call inside a function that nothing running can reach does
// not count, because it cannot run. A feature that adds a caller the compiler does not see (separate
// compilation, a callable library, a callback handed to C) MUST drop the caller facts of the functions it
// exposes: put their ids into `foreignRefs`.
//   - `foreignRefs` is that mechanism, and today it holds what ANOTHER MODULE of the same program names: an
//     id in its bindings, function bodies, captures, types and side tables (`moduleReferencedIds`). Modules
//     are optimized one at a time, so such a call is not among the module's own. Those functions get no
//     caller facts. (A function used as a value, or in a side table's operand, gets none either.)
//   - Without that census (`None`) the callers are unknown and the pass proves nothing.
//   - A session (REPL, notebook, `ide serve`) lowers all its cells again for every cell, so a later call
//     counts. It keeps finished VALUES of earlier cells, never a closure, a loop object or a deferred map
//     (`Interp.Run.memoizableValue`): code whose check was dropped for fewer callers must not outlive its cell.
//   - The render lane runs one executable for many values of a binding. It takes the literal out of the
//     source first (`IdeServe.cameraErasedSource`), so the binding has no known range.
//
// SOUNDNESS. Intervals are exact integers (bigint). An operation whose result may leave its type answers
// the whole type, because integers wrap (formalism 2.4). An expression the evaluator does not know has its
// type's range, or none.
//
// THE PASS (`proveRangeChecksModule`) drops an IRConstraintCheck whose condition is proved true. It never
// changes what a program prints: a check that cannot fail does nothing. What it buys is the loop around
// it: a check is a second exit, and neither g++ nor clang vectorizes a loop with one.
module Blade.OptimizeRanges

open System.Collections.Generic
open Blade.Types
open Blade.Ast
open Blade.IR
open Blade.OptimizeGates
open Blade.OptimizeAnalysis
open Blade.OptimizeStorage

/// The integers from Lo to Hi, both included.
type Interval = { Lo: bigint; Hi: bigint }

/// What is known of the names in scope: by variable id, by parameter NAME (an IRParam), and the
/// `x + c` form a let-bound name stands for, so that a condition on one name also bounds the other.
///
/// Not every IRParam is a parameter of the callable around it: lowering spells a qualified name (`m.k`) and a
/// variant constructor as one, at position 0, and an unknown extent is one named `?`. So a parameter is known by
/// its name, never by its position.
type RangeEnv =
    { Vars: Map<IRId, Interval>
      Params: Map<string, Interval>
      Shifts: Map<IRId, IRId * bigint> }

let emptyEnv = { Vars = Map.empty; Params = Map.empty; Shifts = Map.empty }

let private point (n: int64) = { Lo = bigint n; Hi = bigint n }
let private inside (outer: Interval) (i: Interval) = outer.Lo <= i.Lo && i.Hi <= outer.Hi
let private hull (a: Interval) (b: Interval) = { Lo = min a.Lo b.Lo; Hi = max a.Hi b.Hi }
/// The common part; the first one when they are disjoint (code that does not run: any answer is right).
let private meet (a: Interval) (b: Interval) =
    let r = { Lo = max a.Lo b.Lo; Hi = min a.Hi b.Hi }
    if r.Lo > r.Hi then a else r

let private int64Range = { Lo = bigint System.Int64.MinValue; Hi = bigint System.Int64.MaxValue }
let private int32Range = { Lo = bigint System.Int32.MinValue; Hi = bigint System.Int32.MaxValue }

/// Every value of a signed integer type; None for any other type (an unsigned one wraps differently in a
/// mixed comparison, so nothing is claimed of it).
let typeInterval (t: IRType) : Interval option =
    match Blade.IRTotality.scalarElem t with
    | Some ETInt64 -> Some int64Range
    | Some ETInt32 -> Some int32Range
    | _ -> None

let private exprTypeInterval (e: IRExpr) : Interval option =
    try typeInterval (typeOf e) with ex when not (Blade.Failure.mustSurface ex) -> None

let private litOf (e: IRExpr) : bigint option =
    match e with
    | IRLit (IRLitInt n) -> Some (bigint n)
    | IRUnaryOp (IRNeg, IRLit (IRLitInt n)) -> Some (-(bigint n))
    | _ -> None

/// `x`, `x + c` or `x - c` with a literal c, as (x, c).
let private shiftOf (e: IRExpr) : (IRId * bigint) option =
    match e with
    | IRVar (id, _) -> Some (id, bigint 0)
    | IRBinOp (IRElementwise, IRAdd, IRVar (id, _), c, _) | IRBinOp (IRElementwise, IRAdd, c, IRVar (id, _), _) ->
        litOf c |> Option.map (fun c -> (id, c))
    | IRBinOp (IRElementwise, IRSub, IRVar (id, _), c, _) -> litOf c |> Option.map (fun c -> (id, -c))
    | _ -> None

let private corners (f: bigint -> bigint -> bigint) (a: Interval) (b: Interval) : Interval =
    let vs = [ f a.Lo b.Lo; f a.Lo b.Hi; f a.Hi b.Lo; f a.Hi b.Hi ]
    { Lo = List.min vs; Hi = List.max vs }

/// The range of an integer expression; None when it has no signed integer type.
// WALKER: evaluator -- integer interval arithmetic; default = the range of the node's own type (or None), which holds for every value of it
let rec intervalOf (env: RangeEnv) (e: IRExpr) : Interval option =
    StackGuard.check "integer ranges" noSpan
    let whole = lazy (exprTypeInterval e)
    // the exact result when it fits the type, else the whole type: the operation may wrap
    let exact (r: Interval) =
        match whole.Value with
        | Some w -> Some (if inside w r then r else w)
        | None -> None
    match e with
    | IRLit (IRLitInt n) -> Some (point n)
    | IRVar (id, t) ->
        (match typeInterval t with
         | None -> None
         | Some w ->
             let own = Map.tryFind id env.Vars |> Option.defaultValue w
             match Map.tryFind id env.Shifts with
             | Some (of', c) when env.Vars.ContainsKey of' ->
                 let b = env.Vars[of']
                 let moved = { Lo = b.Lo + c; Hi = b.Hi + c }
                 Some (if inside w moved then meet own moved else own)
             | _ -> Some own)
    | IRParam (name, _, t) -> typeInterval t |> Option.map (fun w -> Map.tryFind name env.Params |> Option.defaultValue w)
    | IRUnaryOp (IRNeg, x) -> intervalOf env x |> Option.bind (fun i -> exact { Lo = -i.Hi; Hi = -i.Lo })
    | IRUnaryOp (IRMath "abs", x) ->
        intervalOf env x |> Option.bind (fun i ->
            if i.Lo >= bigint 0 then exact i
            elif i.Hi <= bigint 0 then exact { Lo = -i.Hi; Hi = -i.Lo }
            else exact { Lo = bigint 0; Hi = max (-i.Lo) i.Hi })
    | IRUnaryOp (IRCast ((ETInt64 | ETInt32), _), x) ->
        (match intervalOf env x with
         | Some i -> exact i
         | None -> whole.Value)
    | IRBinOp (IRElementwise, (IRAdd | IRSub | IRMul | IRDiv | IRMod as op), l, r, _) ->
        (match intervalOf env l, intervalOf env r with
         | Some a, Some b ->
             (match op with
              | IRAdd -> exact { Lo = a.Lo + b.Lo; Hi = a.Hi + b.Hi }
              | IRSub -> exact { Lo = a.Lo - b.Hi; Hi = a.Hi - b.Lo }
              | IRMul -> exact (corners (*) a b)
              // truncated division, by a divisor that is never zero or negative
              | IRDiv when b.Lo >= bigint 1 -> exact (corners (fun x y -> bigint.Divide (x, y)) a b)
              // the remainder has the sign of the dividend
              | IRMod when b.Lo >= bigint 1 ->
                  let m = b.Hi - bigint 1
                  if a.Lo >= bigint 0 && a.Hi < b.Lo then exact a
                  else exact { Lo = (if a.Lo >= bigint 0 then bigint 0 else max a.Lo (-m))
                               Hi = (if a.Hi <= bigint 0 then bigint 0 else min a.Hi m) }
              | _ -> whole.Value)
         | _ -> whole.Value)
    // the length of a range is what it says; no array's length is negative
    | IRExtent (IRRange (ixs, _), d) when d >= 0 && d < ixs.Length && ixs |> List.forall (fun ix -> ix.Rank = 1) ->
        intervalOf env ixs[d].Extent |> Option.map (fun n -> meet { n with Lo = bigint 0 } int64Range) |> Option.orElse whole.Value
    | IRExtent _ -> whole.Value |> Option.map (fun w -> { w with Lo = bigint 0 })
    | IRLet (id, v, body) -> intervalOf (bindLet env id v) body
    | IRIf (c, t, f) ->
        (match intervalOf (assume env c true) t, intervalOf (assume env c false) f with
         | Some a, Some b -> Some (hull a b)
         | _ -> whole.Value)
    | _ -> whole.Value

/// The environment behind `let id = v`. The caller must not bind a name that anything assigns.
and bindLet (env: RangeEnv) (id: IRId) (v: IRExpr) : RangeEnv =
    let vars = match intervalOf env v with Some i -> Map.add id i env.Vars | None -> Map.remove id env.Vars
    // (a rebound id ends every relation to its older value)
    let shifts = env.Shifts |> Map.filter (fun k (of', _) -> k <> id && of' <> id)
    let shifts = match shiftOf v with Some (of', c) when of' <> id && (exprTypeInterval v).IsSome -> Map.add id (of', c) shifts | _ -> shifts
    { env with Vars = vars; Shifts = shifts }

/// `env` with one more fact about the integer expression `e`: it lies in `i`.
// WALKER: spine -- pushes a bound through x + c to a name; default = the environment unchanged, a fact not used
and private narrow (env: RangeEnv) (e: IRExpr) (i: Interval) : RangeEnv =
    match e with
    | IRVar (id, t) ->
        (match typeInterval t, intervalOf env e with
         | Some w, Some old ->
             let now = meet old i
             let env = { env with Vars = Map.add id now env.Vars }
             (match Map.tryFind id env.Shifts with
              // id = of' + c without wrapping: of' = id - c
              | Some (of', c) when env.Vars.ContainsKey of' && inside w { Lo = env.Vars[of'].Lo + c; Hi = env.Vars[of'].Hi + c } ->
                  { env with Vars = Map.add of' (meet env.Vars[of'] { Lo = now.Lo - c; Hi = now.Hi - c }) env.Vars }
              | _ -> env)
         | _ -> env)
    // (a name the entry facts do not hold is no parameter of this callable: nothing is learnt of it)
    | IRParam (name, _, _) ->
        (match Map.tryFind name env.Params with
         | Some old -> { env with Params = Map.add name (meet old i) env.Params }
         | None -> env)
    | IRBinOp (IRElementwise, (IRAdd | IRSub as op), (IRVar _ | IRParam _ as x), c, _) when (litOf c).IsSome ->
        let c = if op = IRAdd then (litOf c).Value else -(litOf c).Value
        // only where x + c cannot wrap
        (match intervalOf env x, exprTypeInterval e with
         | Some old, Some w when inside w { Lo = old.Lo + c; Hi = old.Hi + c } -> narrow env x { Lo = i.Lo - c; Hi = i.Hi - c }
         | _ -> env)
    | _ -> env

/// `env` where the condition `c` was found to be `holds`.
// WALKER: evaluator -- the facts of a condition; default = the environment unchanged, a fact not used
and assume (env: RangeEnv) (c: IRExpr) (holds: bool) : RangeEnv =
    match c with
    | IRBinOp (IRElementwise, IRAnd, l, r, _) when holds -> assume (assume env l true) r true
    | IRBinOp (IRElementwise, IROr, l, r, _) when not holds -> assume (assume env l false) r false
    | IRUnaryOp (IRNot, x) -> assume env x (not holds)
    | IRBinOp (IRElementwise, op, l, r, _) ->
        (match intervalOf env l, intervalOf env r with
         | Some a, Some b ->
             let one = bigint 1
             let atMost k (env: RangeEnv) (e: IRExpr) (own: Interval) = narrow env e { own with Hi = min own.Hi k }
             let atLeast k (env: RangeEnv) (e: IRExpr) (own: Interval) = narrow env e { own with Lo = max own.Lo k }
             // l <= r + d
             let le (d: bigint) = let env = atMost (b.Hi + d) env l a in atLeast (a.Lo - d) env r b
             // l >= r + d
             let ge (d: bigint) = let env = atLeast (b.Lo + d) env l a in atMost (a.Hi - d) env r b
             (match op, holds with
              | IRLe, true | IRGt, false -> le (bigint 0)
              | IRLt, true | IRGe, false -> le (-one)
              | IRGe, true | IRLt, false -> ge (bigint 0)
              | IRGt, true | IRLe, false -> ge one
              | IREq, true | IRNeq, false -> narrow (narrow env l (meet a b)) r (meet a b)
              | _ -> env)
         | _ -> env)
    | _ -> env

/// Is the condition true (Some true) or false (Some false) for every value in the environment?
// WALKER: evaluator -- a condition's truth; default None = undecided, so the check stays
let rec decide (env: RangeEnv) (c: IRExpr) : bool option =
    match c with
    | IRLit (IRLitBool b) -> Some b
    | IRUnaryOp (IRNot, x) -> decide env x |> Option.map not
    | IRBinOp (IRElementwise, IRAnd, l, r, _) ->
        (match decide env l, decide (assume env l true) r with
         | Some true, Some true -> Some true
         | Some false, _ | Some true, Some false -> Some false
         | _ -> None)
    | IRBinOp (IRElementwise, IROr, l, r, _) ->
        (match decide env l, decide (assume env l false) r with
         | Some false, Some false -> Some false
         | Some true, _ | Some false, Some true -> Some true
         | _ -> None)
    | IRBinOp (IRElementwise, op, l, r, _) ->
        (match intervalOf env l, intervalOf env r with
         | Some a, Some b ->
             (match op with
              | IRLe -> if a.Hi <= b.Lo then Some true elif a.Lo > b.Hi then Some false else None
              | IRLt -> if a.Hi < b.Lo then Some true elif a.Lo >= b.Hi then Some false else None
              | IRGe -> if a.Lo >= b.Hi then Some true elif a.Hi < b.Lo then Some false else None
              | IRGt -> if a.Lo > b.Hi then Some true elif a.Hi <= b.Lo then Some false else None
              | _ -> None)
         | _ -> None)
    | _ -> None

/// The variable of a counted loop [lo, hi).
let loopEnv (env: RangeEnv) (id: IRId) (lo: IRExpr) (hi: IRExpr) : RangeEnv =
    let env = { env with Shifts = env.Shifts |> Map.filter (fun k (of', _) -> k <> id && of' <> id) }
    match intervalOf env lo, intervalOf env hi with
    | Some l, Some h -> { env with Vars = Map.add id { Lo = l.Lo; Hi = max l.Lo (h.Hi - bigint 1) } env.Vars }
    | _ -> { env with Vars = Map.remove id env.Vars }

/// The value ranges of a static domain's fields, outermost first.
let domainIntervals (plan: DomainPlan) : Interval list =
    let fields = Array.create plan.Levels.Length int64Range
    let form (upper: bool) (f: DomainAffine) : bigint option =
        // (a divided form is left out: the others, the box bound among them, still hold)
        if f.Divisor <> 1L then None else
        f.Coefs
        |> List.fold (fun acc (j, a) ->
            let i = fields[j]
            acc + bigint a * (if (a > 0L) = upper then i.Hi else i.Lo)) (bigint f.Const)
        |> Some
    plan.Levels |> List.iteri (fun k lvl ->
        let lo = lvl.Lo |> List.choose (form false)
        let hi = lvl.Hi |> List.choose (form true)
        fields[k] <- meet int64Range { Lo = (if lo.IsEmpty then int64Range.Lo else List.max lo)
                                       Hi = (if hi.IsEmpty then int64Range.Hi else List.min hi) })
    List.ofArray fields

/// What the parameters an operand feeds a kernel are bounded by: one entry per parameter, None for a
/// parameter nothing is known of.
let private operandIntervals (env: RangeEnv) (arr: IRExpr) : Interval option list =
    let count (ix: IRIndexType) = intervalOf env ix.Extent
    let slot (offset: Interval option) (ix: IRIndexType) : Interval option list =
        match ix.Extent with
        | IRSparseKeys (SkDomain plan) -> domainIntervals plan |> List.map Some
        | IRSparseKeys (SkStatic (first :: rest)) ->
            rest |> List.fold (List.map2 (fun i v -> hull i (point v))) (first |> List.map point) |> List.map Some
        | _ ->
        let plain = ix.IxKind = IxKPlain && ix.Rank = 1 && ix.Symmetry = SymNone
        // (an index set of no cells runs no kernel: Hi >= Lo is then as good as any)
        let from (lo: bigint) (hi: bigint) = Some { Lo = lo; Hi = max lo hi }
        if not plain then List.replicate ix.Rank None else
        match ix.Tag |> Option.bind haloAccessOfTag, count ix, offset with
        | Some h, Some n, _ when not h.IsCompound -> [ from (bigint h.Start) (bigint h.Start + n.Hi - bigint 1) ]
        | None, Some n, Some o when not (ix.Tag |> Option.exists (fun t -> t.StartsWith haloWinTagPrefix)) ->
            [ from o.Lo (o.Hi + n.Hi - bigint 1) ]
        | _ -> [ None ]
    match arr with
    | IRRange (ixs, None) -> ixs |> List.collect (slot (Some (point 0L)))
    | IRRange ([ ix ], Some o) -> slot (intervalOf env o) ix
    | IRRange (ixs, Some _) -> ixs |> List.collect (slot None)
    | IRVirtualReverse ix -> slot (Some (point 0L)) ix
    | _ -> [ None ]

/// The parameters' ranges at one application, by position; None when they cannot be matched one by one.
let private applicationIntervals (env: RangeEnv) (cl: IRCallable) (info: ApplyInfo) : Interval option list option =
    let given = info.Arrays |> List.collect (operandIntervals env)
    let fits =
        given.Length = cl.Params.Length
        && List.forall2 (fun (p: IRParam) (g: Interval option) ->
            match g with
            | None -> true
            | Some i -> match typeInterval p.Type with Some w -> inside w i | None -> false) cl.Params given
    // (a Reynolds sum hands the kernel its operands in every order)
    if fits && not info.HasReynolds then Some given else None

/// One walk over a module's code. `onCheck` sees every check with its verdict; `rewrite` drops proved ones
/// (the walk that marks divisions leaves the checks alone).
type private Walk =
    { Callables: Map<IRId, IRCallable>
      Assigned: HashSet<IRId>
      /// Per callable, what each of its uses says of its parameters and captures.
      Sites: Dictionary<IRId, ResizeArray<Interval option list * Map<IRId, Interval>>>
      /// Callables used in a way that says nothing: a value, a fold's kernel, another module's.
      Escaped: HashSet<IRId>
      /// Asked of every `/` and `%` by a positive literal, with the dividend's range: the node's new location.
      OnDivision: (Interval option -> SrcLoc -> SrcLoc) option }

let private assignedNames (bodies: IRExpr seq) : HashSet<IRId> =
    let s = HashSet<IRId>()
    // the root of an assignment's target; of a shape it does not know, every name in it
    let rec rootOf (t: IRExpr) =
        match t with
        | IRVar (id, _) -> s.Add id |> ignore
        | IRIndex (a, _, _) -> rootOf a
        | IRFieldAccess (o, _) -> rootOf o
        | other -> iterIRExpr (function IRVar (id, _) -> s.Add id |> ignore | _ -> ()) other
    for b in bodies do
        iterIRExpr (function IRAssign (t, _) -> rootOf t | _ -> ()) b
    s

let rec private patternNames (p: IRPattern) : IRId list =
    match p with
    | IRPatVar id -> [ id ]
    | IRPatTuple ps -> ps |> List.collect patternNames
    | IRPatCons (h, t) -> patternNames h @ patternNames t
    | IRPatVariant (_, _, Some q, _) -> patternNames q
    | IRPatStruct (_, fs) -> fs |> List.collect (snd >> patternNames)
    | IRPatVariant (_, _, None, _) | IRPatWild | IRPatLit _ -> []

let private forget (env: RangeEnv) (ids: IRId list) : RangeEnv =
    let gone id = List.contains id ids
    { env with Vars = env.Vars |> Map.filter (fun k _ -> not (gone k))
               Shifts = env.Shifts |> Map.filter (fun k (of', _) -> not (gone k || gone of')) }

let private useOf (w: Walk) (env: RangeEnv) (fid: IRId) (given: (IRCallable -> Interval option list option)) =
    match Map.tryFind fid w.Callables with
    | None -> ()
    | Some cl ->
        match given cl with
        | None -> w.Escaped.Add fid |> ignore
        | Some ps ->
            let captured =
                cl.Captures |> List.choose (fun c ->
                    match typeInterval c.Type with
                    | Some _ when not (w.Assigned.Contains c.Id) -> intervalOf env (IRVar (c.Id, c.Type)) |> Option.map (fun i -> (c.Id, i))
                    | _ -> None) |> Map.ofList
            let sites =
                match w.Sites.TryGetValue fid with
                | true, l -> l
                | _ -> (let l = ResizeArray() in w.Sites[fid] <- l; l)
            sites.Add (ps, captured)

let rec private walk (w: Walk) (onCheck: bool -> unit) (env: RangeEnv) (e: IRExpr) : IRExpr =
    StackGuard.check "integer ranges" noSpan
    let go = walk w onCheck
    let bind id v = if w.Assigned.Contains id then forget env [ id ] else bindLet env id v
    match e with
    | IRLet (id, (IRConstraintCheck (c, code, msg, sp)), rest) ->
        let proved = w.OnDivision.IsNone && decide env c = Some true
        onCheck proved
        let c' = go env c
        let rest' = go (assume env c true) rest
        if proved && not (existsIRExpr (function IRVar (v, _) -> v = id | _ -> false) rest) then rest'
        else IRLet (id, IRConstraintCheck ((if proved then IRLit (IRLitBool true) else c'), code, msg, sp), rest')
    | IRConstraintCheck (c, code, msg, sp) ->
        let proved = w.OnDivision.IsNone && decide env c = Some true
        onCheck proved
        if proved then IRConstraintCheck (IRLit (IRLitBool true), code, msg, sp)
        else IRConstraintCheck (go env c, code, msg, sp)
    | IRLet (id, v, body) ->
        let v' = go env v
        IRLet (id, v', go (bind id v) body)
    | IRSequence es ->
        let (es', _) =
            es |> List.mapFold (fun env x ->
                let x' = go env x
                (x', (match x with IRConstraintCheck (c, _, _, _) -> assume env c true | _ -> env))) env
        IRSequence es'
    | IRIf (c, t, f) -> IRIf (go env c, go (assume env c true) t, go (assume env c false) f)
    | IRBinOp (IRElementwise, IRAnd, l, r, loc) -> IRBinOp (IRElementwise, IRAnd, go env l, go (assume env l true) r, loc)
    | IRBinOp (IRElementwise, IROr, l, r, loc) -> IRBinOp (IRElementwise, IROr, go env l, go (assume env l false) r, loc)
    | IRBinOp (IRElementwise, (IRDiv | IRMod as op), l, (SizedIntLit n as r), loc) when n > 0L ->
        let l' = go env l
        let loc = match w.OnDivision with Some mark -> mark (intervalOf env l) loc | None -> loc
        IRBinOp (IRElementwise, op, l', r, loc)
    | IRForRange (id, lo, hi, body) ->
        let inner = if w.Assigned.Contains id then forget env [ id ] else loopEnv env id lo hi
        IRForRange (id, go env lo, go env hi, go inner body)
    | IRMatch (scr, cases) ->
        IRMatch (go env scr,
                 cases |> List.map (fun c ->
                     let env = forget env (patternNames c.Pattern)
                     { c with Guard = c.Guard |> Option.map (go env)
                              Body = go (match c.Guard with Some g -> assume env g true | None -> env) c.Body }))
    | IRApplyCombinator info ->
        // (Loop is provenance, a second copy that nothing runs: left as written. A loop bound to a name
        // is met where it is bound, and its kernel escapes there.)
        let kernel =
            match info.Kernel with
            | IRVar (fid, _) when w.Callables.ContainsKey fid -> useOf w env fid (fun cl -> applicationIntervals env cl info); info.Kernel
            | k -> go env k
        IRApplyCombinator { info with Kernel = kernel; Arrays = info.Arrays |> List.map (go env) }
    | IRAppAt ((IRVar (fid, _) as f), args, rt, loc) when w.Callables.ContainsKey fid ->
        useOf w env fid (fun cl -> if cl.Params.Length = args.Length then Some (args |> List.map (intervalOf env)) else None)
        IRAppAt (f, args |> List.map (go env), rt, loc)
    | IRVar (id, _) ->
        if w.Callables.ContainsKey id then w.Escaped.Add id |> ignore
        e
    | ExprShape ([], _) -> e
    | ExprShape (children, rebuild) -> rebuild (children |> List.map (go env))

/// What a callable's body may assume: the hull over all its uses. A callable with no use that says
/// something, or with a use that says nothing, may assume nothing.
let private entryEnv (w: Walk) (constants: RangeEnv) (cl: IRCallable) : RangeEnv =
    match w.Sites.TryGetValue cl.Id with
    | true, sites when not (w.Escaped.Contains cl.Id) ->
        let join a b = match a, b with Some x, Some y -> Some (hull x y) | _ -> None
        let ps = sites |> Seq.map fst |> Seq.reduce (List.map2 join)
        let facts =
            List.zip cl.Params ps |> List.choose (fun (p, i) ->
                match i with
                | Some i when not (w.Assigned.Contains p.VarId) -> Some (p, i)
                | _ -> None)
        let captured =
            sites |> Seq.map snd |> Seq.reduce (fun a b ->
                a |> Map.toSeq |> Seq.choose (fun (k, i) -> Map.tryFind k b |> Option.map (fun j -> (k, hull i j))) |> Map.ofSeq)
        { constants with
            Vars = facts |> List.fold (fun m (p, i) -> Map.add p.VarId i m) (captured |> Map.fold (fun m k i -> Map.add k i m) constants.Vars)
            // (a name two parameters share, `_` say, names neither)
            Params =
                facts
                |> List.filter (fun (p, _) -> (cl.Params |> List.filter (fun q -> q.Name = p.Name)).Length = 1)
                |> List.map (fun (p, i) -> (p.Name, i)) |> Map.ofList }
    | _ -> constants

/// How many times the uses are read again with what the last reading found: a kernel inside a kernel
/// needs one more reading per level. Each reading starts from proved facts, so stopping early is safe.
[<Literal>]
let private Readings = 3

/// The facts every callable of the module may assume at its entry, and the names assigned anywhere.
/// `foreignRefs` are the ids that other modules name.
let private moduleFacts (programFuncs: IRCallable list) (foreignRefs: Set<IRId>) (modul: IRModule) : Map<IRId, RangeEnv> * RangeEnv * HashSet<IRId> =
    // The module's own functions first: a pass that wrote a call out put the kernel it copied, and the new
    // body of the caller, there and nowhere else. `programFuncs` is the program as it was before.
    let everyFunction =
        let own = modul.Functions |> List.map _.Id |> Set.ofList
        modul.Functions @ (programFuncs |> List.filter (fun f -> not (own.Contains f.Id)))
    let roots = compactionRoots everyFunction modul
    let code =
        roots |> List.choose (function
            | RootBindingValue b -> Some b.Value
            | RootSideOperand (_, _, e) -> Some e
            | RootFunctionBody f -> Some f.Body
            | RootType _ | RootSourceRef _ | RootNameRef _ -> None)
    let assigned = assignedNames (Seq.append code (Seq.append programFuncs everyFunction |> Seq.map _.Body))
    for b in modul.LetMutBinders do assigned.Add b |> ignore
    let callables = modul.Functions |> List.map (fun f -> (f.Id, f)) |> Map.ofList
    // the module's own constants (a `let` of an integer that nothing assigns), in binding order
    let constants =
        modul.Bindings |> List.fold (fun env b -> if b.IsMutable || assigned.Contains b.Id then env else bindLet env b.Id b.Value) emptyEnv
    // A function that nothing running can reach says nothing about the arguments its callees get: a
    // call written out in its caller (`call-elision`) leaves such a function behind, with parameters of
    // no known range. Only a NAMED function counts as left behind, with the kernels that it alone
    // names: a kernel that nothing in the module names may live in a plan table (OptimizePlans).
    // (`programFuncs` still holds a kernel that a pass has dropped from the module, and the roots walk it)
    let known = everyFunction |> List.map (fun f -> (f.Id, f)) |> Map.ofList
    let live = HashSet<IRId> ()
    let dead = HashSet<IRId> ()
    let rec mark (seen: HashSet<IRId>) (skip: HashSet<IRId>) (e: IRExpr) =
        let named (x: IRExpr) =
            for id in collectVarRefsIR x do
                match Map.tryFind id known with
                | Some c when not (skip.Contains id) && seen.Add id ->
                    mark seen skip c.Body
                    for t in c.RetType :: (c.Params |> List.map _.Type) do irTypeExtentExprs t |> List.iter (mark seen skip)
                | _ -> ()
        named e
        embeddedExtentExprs e |> List.iter named
    let reach = mark live (HashSet<IRId> ())
    for root in roots do
        match root with
        | RootBindingValue b -> reach b.Value
        | RootSideOperand (_, _, e) -> reach e
        | RootType (_, t) -> irTypeExtentExprs t |> List.iter reach
        | RootSourceRef (_, id) -> reach (IRVar (id, IRTUnit))
        | RootFunctionBody f when f.IsStatic || foreignRefs.Contains f.Id -> reach (IRVar (f.Id, IRTUnit))
        | RootFunctionBody _ -> ()
        // (a name, not an id: whatever carries it stays)
        | RootNameRef (_, name) -> for f in modul.Functions do if f.Name = name || f.SourceName = name then reach (IRVar (f.Id, IRTUnit))
    for f in modul.Functions do
        if not (live.Contains f.Id || f.Name.StartsWith "__lambda_") then mark dead live (IRVar (f.Id, IRTUnit))
    let mutable entries : Map<IRId, RangeEnv> = Map.empty
    let mutable go = true
    let mutable n = 0
    while go && n < Readings do
        let w = { Callables = callables; Assigned = assigned; Sites = Dictionary (); Escaped = HashSet (); OnDivision = None }
        for id in foreignRefs do w.Escaped.Add id |> ignore
        let escapeAll (e: IRExpr) = iterIRExpr (function IRVar (id, _) when callables.ContainsKey id -> w.Escaped.Add id |> ignore | _ -> ()) e
        for root in roots do
            match root with
            | RootBindingValue b -> walk w ignore constants b.Value |> ignore
            | RootFunctionBody f when dead.Contains f.Id -> ()
            | RootFunctionBody f -> walk w ignore (Map.tryFind f.Id entries |> Option.defaultValue constants) f.Body |> ignore
            | RootSideOperand (_, _, e) -> escapeAll e
            | RootSourceRef (_, id) -> w.Escaped.Add id |> ignore
            | RootType _ | RootNameRef _ -> ()
        for e in code do embeddedExtentExprs e |> List.iter escapeAll
        let next =
            modul.Functions |> List.map (fun f -> (f.Id, entryEnv w constants f)) |> Map.ofList
        go <- next <> entries
        entries <- next
        n <- n + 1
    (entries, constants, assigned)

/// A call that only a dead named function makes is not among a callee's uses, so `modul` must still name every
/// live named function (its kernels may live in a plan table: they are never taken for dead on their own).
///
/// THE QUERY for a generator: what the body of each callable of `modul` may assume of its parameters and
/// captured integers. Walk down to the expression with `loopEnv`, `bindLet` (never for an assigned name)
/// and `assume`, then ask `intervalOf`.
let kernelEnvs (programFuncs: IRCallable list) (foreignRefs: Set<IRId>) (modul: IRModule) : Map<IRId, RangeEnv> =
    let (entries, _, _) = moduleFacts programFuncs foreignRefs modul
    entries

/// Drops the run-time checks that the ranges prove (rule `range-proof v1`, BLADE_RANGE_PROOF).
/// `foreignCensus`: the ids that other modules name; None when nobody collected them. The callers are then
/// unknown, and nothing is proved (THE CLOSED WORLD, above).
let proveRangeChecksModule (programFuncs: IRCallable list) (foreignCensus: Set<IRId> option) (modul: IRModule) : IRModule =
    match foreignCensus with
    | None -> modul
    | Some foreignRefs ->
    let hasCheck (e: IRExpr) = existsIRExpr (function IRConstraintCheck _ -> true | _ -> false) e
    if not (modul.Functions |> List.exists (fun f -> hasCheck f.Body) || modul.Bindings |> List.exists (fun b -> hasCheck b.Value)) then modul else
    let (entries, constants, assigned) = moduleFacts programFuncs foreignRefs modul
    let callables = modul.Functions |> List.map (fun f -> (f.Id, f)) |> Map.ofList
    let enabled = rangeProofEnabled ()
    let found = Dictionary<string, int * int>()
    let order = ResizeArray<string>()
    let over (subject: string) (env: RangeEnv) (e: IRExpr) : IRExpr =
        if not (hasCheck e) then e else
        let w = { Callables = callables; Assigned = assigned; Sites = Dictionary (); Escaped = HashSet (); OnDivision = None }
        let mutable proved, all = 0, 0
        let e' = walk w (fun ok -> all <- all + 1; if ok then proved <- proved + 1) env e
        (match found.TryGetValue subject with
         | true, (p, a) -> found[subject] <- (p + proved, a + all)
         | _ -> order.Add subject; found[subject] <- (proved, all))
        if enabled && proved > 0 then e' else e
    let functions = modul.Functions |> List.map (fun f -> { f with Body = over f.SourceName (Map.tryFind f.Id entries |> Option.defaultValue constants) f.Body })
    let bindings = modul.Bindings |> List.map (fun b -> { b with Value = over b.Name constants b.Value })
    for subject in order do
        let (proved, all) = found[subject]
        Blade.Effects.Decisions.record
            { Blade.Effects.Rule = "range-proof"; Version = 1; Span = declSpanOf subject; Subject = subject
              Outcome =
                (if proved = 0 then Blade.Effects.Declined $"none of the {all} run-time check(s) follows from the index sets, loop bounds, branch conditions and calls that lead to it"
                 elif not enabled then Blade.Effects.Declined "disabled by BLADE_RANGE_PROOF"
                 else Blade.Effects.Applied)
              Evidence = (if proved = 0 then [] else [ $"{proved} of {all} run-time check(s) proved by the index sets, loop bounds, branch conditions and calls that lead to them" ]) }
    { modul with Functions = functions; Bindings = bindings }

/// Marks every integer `/` and `%` by a positive literal whose dividend is proved non-negative
/// (`SrcLoc.SignFree`; rule `sign-free-division v1`, BLADE_SIGN_FREE_DIVISION), so that the compiled lanes
/// divide unsigned. No value changes: for a dividend >= 0 both divisions agree.
///
/// Why it is worth a pass: `x % 2147483648` is one `and` when x >= 0 and five operations when x may be
/// negative. g++ proves it only while it sees where x comes from, and the body of a parallel loop is a
/// function of its own, which knows neither the loop's bounds nor what a captured integer holds.
///
/// It runs on the final tree, behind the passes that merge or move expressions: the proof holds at the node
/// it stands on, and equality of nodes sees the mark.
let markSignFreeModule (programFuncs: IRCallable list) (foreignRefs: Set<IRId>) (modul: IRModule) : IRModule =
    let divides (e: IRExpr) =
        existsIRExpr (function IRBinOp (IRElementwise, (IRDiv | IRMod), _, SizedIntLit n, _) -> n > 0L | _ -> false) e
    if not (modul.Functions |> List.exists (fun f -> divides f.Body) || modul.Bindings |> List.exists (fun b -> divides b.Value)) then modul else
    let (entries, constants, assigned) = moduleFacts programFuncs foreignRefs modul
    let callables = modul.Functions |> List.map (fun f -> (f.Id, f)) |> Map.ofList
    let enabled = signFreeDivisionEnabled ()
    let over (subject: string) (env: RangeEnv) (e: IRExpr) : IRExpr =
        if not (divides e) then e else
        let mutable proved, all = 0, 0
        let mark (dividend: Interval option) (loc: SrcLoc) =
            match dividend with
            // (no range: not a signed integer division, so nothing to say of it)
            | None -> loc
            | Some i ->
                all <- all + 1
                if i.Lo >= bigint 0 then
                    proved <- proved + 1
                    SrcLoc (loc.Span, true)
                else loc
        let w = { Callables = callables; Assigned = assigned; Sites = Dictionary (); Escaped = HashSet (); OnDivision = Some mark }
        let e' = walk w ignore env e
        if all > 0 then
            Blade.Effects.Decisions.record
                { Blade.Effects.Rule = "sign-free-division"; Version = 1; Span = declSpanOf subject; Subject = subject
                  Outcome =
                    (if proved = 0 then Blade.Effects.Declined $"no dividend of the {all} integer division(s) by a literal is proved non-negative"
                     elif not enabled then Blade.Effects.Declined "disabled by BLADE_SIGN_FREE_DIVISION"
                     else Blade.Effects.Applied)
                  Evidence = (if proved = 0 then [] else [ $"{proved} of {all} integer division(s) by a literal divide unsigned: the dividend is never negative" ]) }
        if enabled && proved > 0 then e' else e
    let functions = modul.Functions |> List.map (fun f -> { f with Body = over f.SourceName (Map.tryFind f.Id entries |> Option.defaultValue constants) f.Body })
    let bindings = modul.Bindings |> List.map (fun b -> { b with Value = over b.Name constants b.Value })
    { modul with Functions = functions; Bindings = bindings }
