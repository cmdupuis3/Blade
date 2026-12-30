// Body normalization for the sweeps: the pre-pass (pipelines, rec-arrays,
// reduces), bounded call inlining, parameter classification, and the AD-able-
// subset analysis/rejection checks (write-after-read, scalar overwrite, loop
// discipline).
module Blade.GradNormalize

open Blade.Ast
open Blade.GradCommon
open Blade.GradExpand
open Blade.GradFusion
open Blade.GradPackUnroll
open Blade.GradBranches

// Units

/// The unit argument of a (resolved) Float type as a SURFACE unit expression:
/// `Float<meters>` (a lone name), `Float<meters/second>` (the parser's
/// TyUnitExpr), `Float<meters^2>` (the rank-marked type-variable spelling
/// the parser gives `name^INT`). None for a bare Float or a non-Float.
let internal unitArgOf (ctx: Ctx) (t: TypeExpr) : UnitExpr option =
    match resolveTy ctx t with
    | TyNamed (("Float" | "Float64" | "Float32"), [arg]) ->
        (match arg with
         | TyNamed (n, []) -> Some (UnitNamed n)
         | TyUnitExpr ue -> Some ue
         | TyVar (n, Some k) -> Some (UnitPow (UnitNamed n, k))
         | _ -> None)
    | _ -> None

/// The ELEMENT unit of a scalar or array type: `Float<u>` and
/// `Array<Float<u> like ...>` both answer `u`.
let internal elemUnitOf (ctx: Ctx) (t: TypeExpr) : UnitExpr option =
    match resolveTy ctx t with
    | TyArray (elem, _) -> unitArgOf ctx elem
    | other -> unitArgOf ctx other


// The C2-reverse lowering: eager map pipelines, lowered pre-grad
//
// `plan-equivariant-nn-notebooks.md` 5.2, a scoped amendment to
// `plan-ad-combinators.md` 4's C6 verdict. C6's reasoning still bounds it:
// no general reverse-through-combinators pass is built here, and no new
// adjoint theory is introduced. An eager map is REWRITTEN, before the sweeps
// run, into the element-write construction loop grad's v1 subset already
// differentiates -- exactly what `expandRecArray` does for `let rec`, and
// what `fuseProgram` does for pipelines. The adjoint is then the existing
// loop replay (`adjointOfStmt`'s NFor arm), which is why this buys reverse
// mode a capability without buying it a rule.

/// One loop operand, decomposed: the axes it contributes to the map's
/// iteration space, and one substitution per kernel parameter it feeds
/// (a `zip` operand feeds one parameter per zipped array; every other form
/// feeds exactly one).
type private MapSlot = {
    Axes: int list
    Readers: (Expr list -> Expr) list
    /// A halo slot: the reader hands its parameter the INTERIOR ordinal, and
    /// the kernel body's window reads `w(k)` are rewritten against it rather
    /// than the parameter being substituted (GradExpand.substWindowReads).
    Window: Blade.Types.HaloAccess option
}

/// Statements that are pure loop-object / kernel PLUMBING: `let L =
/// method_for(...)`, `let O = object_for(k)`, `let P = L1 <*> L2`,
/// `let k = lambda(...)`. The eager-map lowering resolves these by name at
/// the application site, which leaves the binding itself dead -- and a dead
/// one still trips the combinator refusal the rewrite exists to avoid.
let private loopPlumbingName (s: Stmt) : string option =
    match unwrapStmt s with
    | StmtLet { Pattern = { Kind = PatternKind.PatVar nm }
                Value = { Kind = ExprKind.ExprMethodFor _ | ExprKind.ExprObjectFor _
                               | ExprKind.ExprLambda _
                               | ExprKind.ExprBinOp (_, OpArrayProd, _, _) } } -> Some nm
    | _ -> None

/// Every variable a surface statement mentions (binders ignored -- this is
/// liveness for a whole-name drop, where over-reporting only KEEPS a binding).
let rec private stmtVarsOf (s: Stmt) : Set<string> =
    match unwrapStmt s with
    | StmtLet b -> allVarsDeep b.Value
    | StmtExpr e -> allVarsDeep e
    | StmtAssign (l, _, r) -> Set.union (allVarsDeep l) (allVarsDeep r)
    | StmtForIn (_, rg, body) ->
        body |> List.fold (fun acc s2 -> Set.union acc (stmtVarsOf s2)) (allVarsDeep rg)
    | StmtSpanned _ -> Set.empty

/// Drop the loop-object and kernel bindings the eager-map lowering consumed.
/// A binding still mentioned anywhere AFTER it is KEPT, so a shape the
/// lowering declined keeps refusing exactly as it did before.
///
/// REVERSE MODE ONLY: forward mode resolves let-bound loop objects at their
/// APPLICATION sites (`noteLoopBinding`), so the bindings are live there.
let private dropDeadLoopBindings (stmts: Stmt list) (fin: Expr option) : Stmt list =
    if not (reverseMode ()) then stmts else
    let seed = match fin with Some e -> allVarsDeep e | None -> Set.empty
    List.foldBack (fun s (acc, used) ->
        match loopPlumbingName s with
        | Some nm when not (Set.contains nm used) -> (acc, used)
        | _ -> (s :: acc, Set.union used (stmtVarsOf s)))
        stmts ([], seed)
    |> fst

/// The extent of an index type, when it is a literal `Idx<n>` after alias
/// resolution. Deliberately narrow: a `SymIdx`/`AntisymIdx` range builds a
/// PACKED array of its canonical cells, which a dense construction loop over
/// the iteration space does not address -- it must fail this test and be
/// refused by name.
let private literalIdxExtent (ctx: Ctx) (t: TypeExpr) : int option =
    match resolveTy ctx t with
    | TyIdx { Kind = ExprKind.ExprLit (LitInt n) } -> Some (int n)
    | _ -> None

/// ROUTE G admissibility (docs/plans/structural/02, 3.3): a sole-halo
/// stencil map whose reverse rule is the GATHER. Direct spelling with a
/// literal `Idx<n>` inner and literal offsets; a plain rank-0 lambda kernel
/// with no `where`; and a READ DISCIPLINE -- the window is read only as the
/// sole subscript of an array read `x(w(k))` with k literal, never passed to
/// a user function -- so every cotangent target the kernel's adjoint
/// produces is `__g_x(i + K)` with K static, and the gather's inverse is
/// exact. Anything else falls to the construction-loop lowering (route S),
/// which scatters and needs none of this.
let internal haloGatherPlan (ctx: Ctx) (resolve: string -> Expr option) (value: Expr)
    : (Blade.Types.HaloAccess * int * string * Expr) option =
    match soleHaloOfWith resolve value with
    | Some (inner, offs, kern) when (match kern.Kind with ExprKind.ExprLambda _ -> true | _ -> false) ->
        (match haloAccessOfSurface ctx inner offs, asKernelLambda ctx kern with
         | Some (h, n), Ok ([ p ], None, kbody, None)
                 when n - int h.Shrink >= 0
                      && (match p.Type |> Option.map (resolveTy ctx) with
                          | Some (TyVar (_, Some r)) -> r = 0
                          // `Float64^0` (concrete-element caret) is the scalar.
                          | Some (TyAbstractArray (_, { Kind = ExprKind.ExprLit (LitInt 0L) }, _)) -> true
                          | Some (TyAbstractArray _) | Some (TyArray _) -> false
                          | _ -> true) ->
             let w = p.Name
             let isCombinatorOp op =
                 match op with
                 | OpApply | OpBind | OpParallel | OpFusion | OpArrayProd | OpFunctor | OpChoice
                 | OpComposeObj | OpComposeMeth | OpCompose | OpCons -> true
                 | _ -> false
             let rec ok (e: Expr) : bool =
                 match e.Kind with
                 | ExprKind.ExprLit _ -> true
                 | ExprKind.ExprVar n -> n <> w
                 // the one admitted window read: `x(w(k))`, k literal
                 | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar f },
                                     [ { Kind = ExprKind.ExprApp ({ Kind = ExprKind.ExprVar w' }, [ off ]) } ])
                         when w' = w && f <> w && not (Map.containsKey f ctx.Decls) ->
                     (literalOffsetOf off).IsSome
                 // an intrinsic or a cast. A read at a fixed subscript, `x(0)`,
                 // has a cotangent target the gather does not own.
                 | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar f }, args)
                         when f <> w && (liftsOverArrays ctx f || (isTernaryMathIntrinsic f && not (Map.containsKey f ctx.Decls))) ->
                     args |> List.forall ok
                 | ExprKind.ExprApp _ -> false
                 | ExprKind.ExprBinOp (_, op, l, r) -> not (isCombinatorOp op) && ok l && ok r
                 | ExprKind.ExprUnaryOp (_, x) | ExprKind.ExprTyped (x, _) -> ok x
                 // (a choice has an adjoint of statements: the construction loop's)
                 | _ -> false
             if ok kbody then Some (h, n, w, kbody) else None
         | _ -> None)
    | _ -> None

/// Lower an EAGER map pipeline into the element-write construction loop the
/// reverse sweep already differentiates:
///
///     let m = method_for(range<Idx<n>>) <@> lambda(i) -> BODY |> compute
///  becomes
///     let mut m = <zeros of the iteration shape>
///     for __mi0 in 0 .. n { m(__mi0) = BODY[i := __mi0] }
///
/// Both spellings (`method_for(ops) <@> k`, `object_for(k) <@> ops`) and both
/// indirections (a let-bound loop object, a let-bound kernel lambda) reach
/// the same decomposition, via `MapApplyWith` and `asKernelLambda`.
///
/// Operands: `range<Idx<n>>` (the parameter IS the loop index), a named array
/// with statically-known dims (the parameter is its cell), and `zip(...)` of
/// such arrays (co-iteration -- one shared axis group, one parameter each).
/// Several operands are the outer product, so their axes CONCATENATE.
///
/// REVERSE MODE ONLY. Forward mode has a Tier-2 map rule (`tangentOfMap`)
/// that keeps the loop object, its `range<SymIdx>` symmetric fast path, and
/// its parallelism licences; densifying a map for jvp would be a regression,
/// not a widening.
///
/// Returns `Ok None` when the initializer is not an eager map -- the caller
/// is then byte-identical to before. An `Error` is a map this cannot lower,
/// named: today EVERY map in reverse-differentiated code is refused by one
/// blanket message, so a specific refusal is a strict improvement.
let internal expandEagerMap (fname: string) (ctx: Ctx) (denv: Map<string, int list>)
                           (loopEnv: Map<string, Expr>)
                           (name: string) (annot: TypeExpr option) (value: Expr)
    : Result<(Stmt list * int list) option, string> =
    if not (reverseMode ()) then Ok None else
    // `|> compute` is a materialization barrier with no value content; a
    // deferred binding read by index materializes anyway. Both strip.
    let rec strip (e: Expr) =
        match e.Kind with
        | ExprKind.ExprCompute inner -> strip inner
        | _ -> e
    // `<*>` concatenates two loops' operand lists and is symmetry-neutral --
    // "commutativity comes from the kernel later" (`formalism.md` 10.2), so
    // `method_for(A) <*> method_for(B)` IS `method_for(A, B)`. Flatten it
    // before the decomposition and the whole family below applies unchanged;
    // there is nothing else to say about `<*>` in either mode.
    let rec flattenProd (e: Expr) : Expr option =
        match e.Kind with
        | ExprKind.ExprMethodFor _ -> Some e
        | ExprKind.ExprVar n -> Map.tryFind n loopEnv |> Option.bind flattenProd
        | ExprKind.ExprBinOp (_, OpArrayProd, l, r) ->
            (match flattenProd l, flattenProd r with
             | Some { Kind = ExprKind.ExprMethodFor a }, Some { Kind = ExprKind.ExprMethodFor b } ->
                 Some (inheritSpan e (ExprMethodFor (a @ b)))
             | _ -> None)
        | _ -> None
    let core =
        match (strip value).Kind with
        | ExprKind.ExprBinOp (bm, OpApply, lo, rhs) when (match lo.Kind with
                                                          | ExprKind.ExprBinOp (_, OpArrayProd, _, _) -> true
                                                          | _ -> false) ->
            (match flattenProd lo with
             | Some flat -> inheritSpan (strip value) (ExprBinOp (bm, OpApply, flat, rhs))
             | None -> strip value)
        | _ -> strip value
    let resolveLoop (n: string) : Expr option =
        match Map.tryFind n loopEnv with
        | Some ({ Kind = ExprKind.ExprMethodFor _ | ExprKind.ExprObjectFor _ } as b) -> Some b
        | Some ({ Kind = ExprKind.ExprBinOp (_, OpArrayProd, _, _) } as b) -> flattenProd b
        | _ -> None
    match core with
    // C7 sort plumbing (`let __sx_s = method_for(range<I>) <@> lambda(i) -> i
    // |> compute`) is an INDEX array admitted by both sweeps as constant
    // plumbing. Lowering it would replace an Int iota with a Float buffer and
    // strand `SortPermForm`, which recognizes the surface shape.
    | IndexIota -> Ok None
    // ROUTE G keeps the map: its reverse rule is the gather in
    // GradSweeps.adjointOfInit, and it replays verbatim in the forward half.
    | MapApplyWith resolveLoop _ when haloGatherEnabled () && (haloGatherPlan ctx resolveLoop core).IsSome -> Ok None
    | MapApplyWith resolveLoop mv ->
        let refuse (m: string) : Result<(Stmt list * int list) option, string> = err fname m
        let kernE =
            match mv.Kern.Kind with
            | ExprKind.ExprVar n ->
                (match Map.tryFind n loopEnv with
                 | Some ({ Kind = ExprKind.ExprLambda _ } as b) -> b
                 | _ -> mv.Kern)
            | _ -> mv.Kern
        // An arity-polymorphic kernel is refused BY NAME, ahead of
        // `asKernelLambda` -- which would report its `match arity(a)` body as
        // a generic "block body" and say nothing about the pack. Reverse mode
        // has no unroller: `tryUnrollPackKernel` (Route A) runs inside the
        // TANGENT map rule, which reverse mode does not reach.
        let packParams (ps: ParamDecl list) =
            ps |> List.exists (fun p ->
                match p.Type |> Option.map (resolveTy ctx) with
                | Some (TyPoly _) -> true
                | _ -> false)
        let isPackKernel =
            match kernE.Kind with
            | ExprKind.ExprVar f when Map.containsKey f ctx.Decls -> packParams ctx.Decls[f].Params
            | ExprKind.ExprLambda (lps, _, _) ->
                lps |> List.exists (fun p ->
                    match p.Type |> Option.map (resolveTy ctx) with
                    | Some (TyPoly _) -> true
                    | _ -> false)
            | _ -> false
        if isPackKernel then
            refuse "reverse mode does not differentiate an arity-polymorphic `Poly<...>` pack kernel (v1): the surface unroller that expands one at its apply site (Route A) lives in the TANGENT map rule, so `ad.jvp` differentiates this kernel and `ad.grad` does not -- write the kernel at its fixed arity, or take the gradient through `ad.jvp` basis sweeps"
        else
        match asKernelLambda ctx kernE with
        | Error (KernBlockBody f) -> refuse (kernBlockBodyMsg f)
        | Error KernUnsupported -> refuse kernUnsupportedMsg
        | Ok (_, _, _, Some _) ->
            refuse "reverse mode differentiates a map with a plain lambda kernel (v1); a `reynolds(...)` kernel symmetrizes reads ACROSS loop slots, whose adjoint accumulation multiplicity this lowering does not model -- use `ad.jvp`, which has the Tier-2 reynolds rule"
        | Ok (_, Some _, _, None) ->
            refuse "reverse mode cannot lower a map whose kernel carries a `where` clause (v1): the lowering emits a DENSE construction loop, so a `comm`/`anticomm` license -- an iteration declaration, not a claim that the kernel IS symmetric -- would change which cells are computed, and an `omp`/`cuda` license has no loop object left to ride on. Drop the clause inside the differentiated function, or use `ad.jvp`, which keeps the loop object and its symmetric fast path"
        | Ok (ps, None, kbody, None) ->
        // A rank-raising kernel (an array-literal body) makes the result's
        // rank exceed the iteration space, which the zero buffer below cannot
        // size. Named rather than mis-shaped.
        match kbody.Kind with
        | ExprKind.ExprArrayLit _ ->
            refuse "reverse mode cannot lower a map whose kernel body is an array literal (a rank-raising row map, v1): the construction buffer is sized from the ITERATION space, which such a kernel exceeds"
        | _ ->
        if mv.Ops.IsEmpty then refuse "a differentiated map needs at least one loop operand" else
        // -- operand classification -------------------------------------------
        let arrayDims (n: string) =
            match Map.tryFind n denv with
            | Some ds when not ds.IsEmpty -> Some ds
            | _ -> None
        let classify (op: Expr) : Result<MapSlot, string> =
            match op.Kind with
            | ExprKind.ExprRange ts ->
                (match ts |> traverseO (literalIdxExtent ctx) with
                 | Some ns -> Ok { Axes = ns; Readers = ns |> List.mapi (fun k _ -> fun ixs -> List.item k ixs); Window = None }
                 | None ->
                     err fname "reverse mode lowers `range<I>` loops over a literal `Idx<n>` only (v1): a `SymIdx`/`AntisymIdx`/compound range builds a PACKED or masked array (its canonical cells only), whose cells a dense construction loop over the iteration space does not address")
            | ExprKind.ExprVar n ->
                (match arrayDims n with
                 | Some ds -> Ok { Axes = ds; Readers = [ fun ixs -> syn (ExprApp (v n, ixs)) ]; Window = None }
                 | None ->
                     err fname $"reverse mode needs each map operand to be a named array with statically-known extents (v1); '{n}' has none here -- annotate it `Array<Float64 like Idx<n>, ...>` or pass it as a parameter")
            | ExprKind.ExprZip zs ->
                let named =
                    zs |> List.map (fun z ->
                        match z.Kind with
                        | ExprKind.ExprVar n -> arrayDims n |> Option.map (fun ds -> (n, ds))
                        | _ -> None)
                if named |> List.exists Option.isNone then
                    err fname "reverse mode co-iterates `zip(...)` over named arrays with statically-known extents (v1); bind each zipped operand first"
                else
                    let named = named |> List.map Option.get
                    let ds0 = snd named.Head
                    if named |> List.exists (fun (_, ds) -> ds <> ds0) then
                        err fname "reverse mode co-iterates `zip(...)` over operands of IDENTICAL extents (v1); zip's shared min-rank prefix rule is not modelled by this lowering"
                    else
                        Ok { Axes = ds0
                             Readers = named |> List.map (fun (n, _) -> fun ixs -> syn (ExprApp (v n, ixs)))
                             Window = None }
            // ROUTE S (docs/plans/structural/02, 3.2): a halo slot iterates
            // the shrunk interior [0, N - Shrink); the kernel's window reads
            // become interior-ordinal-plus-offset reads of the operand, so
            // the construction loop's element write differentiates by the
            // ordinary rule and the adjoint SCATTERS -- no zero-Pad boundary
            // is needed, because a window that exists reads only inside.
            | ExprKind.ExprHalo (inner, offs) ->
                (match haloAccessOfSurface ctx inner offs with
                 | Some (h, n) when n - int h.Shrink >= 0 ->
                     Ok { Axes = [ n - int h.Shrink ]; Readers = [ fun ixs -> List.head ixs ]; Window = Some h }
                 | _ ->
                     err fname "reverse mode lowers a `halo<I, [offs]>` stencil map over a literal `Idx<n>` inner index with a literal offset set (v1); a compound inner or a computed offset set has no static interior here -- use `ad.jvp`, whose capture-read rule keeps the window")
            | ExprKind.ExprReverse _ ->
                err fname "reverse mode lowers `range<I>`, named-array and `zip(...)` map operands (v1); a `reverse<I>` traversal is not supported"
            | _ ->
                err fname "reverse mode needs each map operand to be `range<Idx<n>>`, a named array with statically-known extents, or `zip(...)` of such arrays (v1)"
        mv.Ops |> traverseR classify |> Result.bind (fun slots ->
        let expectedParams = slots |> List.sumBy (_.Readers.Length)
        if ps.Length <> expectedParams then
            refuse $"kernel arity {ps.Length} does not match the {expectedParams} cell(s) its {mv.Ops.Length} loop operand(s) supply in differentiated code"
        else
        // A parameter bound to a rank-k FIBER is not a cell, and the reverse
        // rule for a fiber map is a partial fold, not a construction loop.
        let rankOfTy (t: TypeExpr option) =
            match t |> Option.map (resolveTy ctx) with
            | Some (TyVar (_, Some r)) -> r
            | Some (TyAbstractArray (_, { Kind = ExprKind.ExprLit (LitInt r) }, _)) -> int r
            | Some (TyArray (_, its)) -> its.Length
            | _ -> 0
        match ps |> List.tryFind (fun p -> rankOfTy p.Type > 0) with
        | Some p ->
            refuse $"kernel parameter '{p.Name}' is rank-carrying (`T^k` / `Array<...>`), so it is bound to a FIBER rather than a cell; reverse mode lowers rank-0 (scalar-cell) kernels (v1) -- the fiber adjoint is a contraction over the remaining axes, which is `ad.jvp` territory today"
        | None ->
        let dims = slots |> List.collect (_.Axes)
        // The annotation, if any, must agree with the iteration space -- the
        // buffer keeps it so downstream reads keep their index types.
        let annotOk =
            match annot with
            | None -> Ok None
            | Some t ->
                match arrayLiteralExtents (resolveArrayTy ctx t) with
                | Some (true, ds) when ds = dims -> Ok (Some t)
                | _ ->
                    err fname $"the annotation on '{name}' does not read as `Array<Float64 like Idx<n>, ...>` matching the map's iteration space {dims} (v1); drop it, or spell the extents literally"
        annotOk |> Result.bind (fun keptAnnot ->
        // -- substitution -------------------------------------------------------
        let idxNames = dims |> List.map (fun _ -> fresh ctx "__mi")
        let idxVars = idxNames |> List.map v
        // hand each operand the index variables for ITS OWN axes, in order
        let _, subs =
            slots |> List.fold (fun (rest: Expr list, acc) slot ->
                let mine, remaining = List.splitAt slot.Axes.Length rest
                (remaining, acc @ (slot.Readers |> List.map (fun r -> r mine))))
                (idxVars, [])
        // A halo slot's parameter is the window: its reads are rewritten in
        // the body against the interior ordinal; every other parameter is
        // substituted by its reader's expression.
        let windows = slots |> List.collect (fun s -> s.Readers |> List.map (fun _ -> s.Window))
        List.zip3 (ps |> List.map _.Name) subs windows
        |> List.fold (fun acc (pn, sub, win) ->
            acc |> Result.bind (fun (body, keep) ->
                match win with
                | Some h -> substWindowReads fname pn h sub body |> Result.map (fun b -> (b, keep))
                | None -> Ok (body, keep @ [ (pn, sub) ])))
            (Ok (kbody, []))
        |> Result.bind (fun (kbody', keep) ->
        // The body becomes the right side of a statement, and the caller lowers what
        // is in it (a fold, a choice, a block) by the rules for statements. A cell is
        // substituted for its parameter; where a binder of the body stands in the way
        // (a block, an inner lambda), the parameter is a `let` of the loop instead.
        let bindParams () =
            let names = keep |> List.map (fun (pn, sub) -> (pn, (match sub.Kind with ExprKind.ExprVar i -> i | _ -> fresh ctx "__kp")))
            let lets =
                List.zip keep names |> List.choose (fun ((_, sub), (_, n)) ->
                    match sub.Kind with
                    | ExprKind.ExprVar _ -> None
                    | _ -> Some (StmtLet { Mutability = BindLet; Pattern = synPat (PatVar n); Type = None; Value = sub }))
            match renameExpr (Map.ofList names) kbody' with
            | Ok body -> Ok (lets, body)
            | Error m -> err fname m
        (match substParamMany fname keep kbody' with
         | Ok body -> Ok ([], body)
         | Error _ -> bindParams ())
        |> Result.map (fun (pre, body') ->
        let bufLet =
            StmtLet { Mutability = BindMut
                      Pattern = synPat (PatVar name)
                      Type = keptAnnot
                      Value = bufferOfDims ctx dims }
        let write =
            StmtExpr (syn (ExprAssign (syn (ExprApp (v name, idxVars)), body')))
        let loops =
            List.foldBack2 (fun nm n inner ->
                [ StmtForIn (nm, syn (ExprDotDot (iLit 0L, iLit (int64 n))), inner) ])
                idxNames dims (pre @ [write])
        (Some (bufLet :: loops, dims))))))
    | _ -> Ok None

/// Static dims of a MAP application's result (the outer product of its
/// operands' axes; a `zip` contributes its shared operand shape once), for the
/// partial-fold lowering below in FORWARD mode, where the map is kept as a
/// loop object and `staticDimsOf` does not see through it.
///
/// Only a CELL-WISE kernel makes the result's shape the iteration space: every
/// parameter rank 0 and a non-literal body. A rank-carrying parameter
/// (`lambda(row: T^1)`) is bound to a FIBER and iterates only the leading
/// axes; an array-literal body raises the rank. Those -- and a kernel this
/// cannot see (a let-bound lambda, anything unrecognized) -- answer None, as
/// does an operand whose dims are not literal.
let private mapIterDims (ctx: Ctx) (denv: Map<string, int list>) (e: Expr) : int list option =
    let rec strip (x: Expr) =
        match x.Kind with
        | ExprKind.ExprCompute inner | ExprKind.ExprTyped (inner, _) -> strip inner
        | _ -> x
    let rankOfTy (t: TypeExpr option) =
        match t |> Option.map (resolveTy ctx) with
        | Some (TyVar (_, Some r)) -> r
        | Some (TyAbstractArray (_, { Kind = ExprKind.ExprLit (LitInt r) }, _)) -> int r
        | Some (TyAbstractArray _) -> 1
        | Some (TyArray (_, its)) -> its.Length
        | _ -> 0
    let notLit (body: Expr) = match body.Kind with ExprKind.ExprArrayLit _ -> false | _ -> true
    let cellwise (k: Expr) =
        match k.Kind with
        | ExprKind.ExprLambda (ps, _, body) -> ps |> List.forall (fun p -> rankOfTy p.Type = 0) && notLit body
        | ExprKind.ExprVar f when Map.containsKey f ctx.Decls ->
            let fd = ctx.Decls[f]
            fd.Params |> List.forall (fun p -> rankOfTy p.Type = 0) && notLit fd.Body
        | ExprKind.ExprVar f -> isMathIntrinsic f
        | _ -> false
    match strip e with
    | MapApply mv when not mv.Ops.IsEmpty && cellwise mv.Kern ->
        let opDims (op: Expr) =
            match op.Kind with
            | ExprKind.ExprRange ts -> ts |> traverseO (literalIdxExtent ctx)
            | ExprKind.ExprVar n -> Map.tryFind n denv
            | ExprKind.ExprZip ({ Kind = ExprKind.ExprVar n } :: _) -> Map.tryFind n denv
            | _ -> None
        mv.Ops |> List.fold (fun acc op ->
            acc |> Option.bind (fun ds -> opDims op |> Option.map (fun d -> ds @ d))) (Some [])
    | _ -> None

/// The FULL static dims of every array the body can read by name: the module's
/// bindings (constant data), overlaid with the parameters, which shadow them.
let internal visibleDims (ctx: Ctx) (fd: FunctionDecl) : Map<string, int list> =
    let ofTy (t: TypeExpr option) =
        t |> Option.bind (fun t ->
            match arrayLiteralExtents (resolveArrayTy ctx t) with
            | Some (_, ds) -> Some ds
            | None -> None)
    let floatDims (t: TypeExpr option) =
        t |> Option.bind (fun t ->
            match arrayLiteralExtents (resolveArrayTy ctx t) with
            | Some (true, ds) -> Some ds
            | _ -> None)
    let moduleDims =
        ctx.ModuleLets |> Map.toSeq
        |> Seq.choose (fun (n, ml) ->
            match floatDims ml.Ty with
            | Some ds -> Some (n, ds)
            | None -> staticDimsOf ctx Map.empty ml.Value |> Option.map (fun ds -> (n, ds)))
        |> Map.ofSeq
    fd.Params |> List.fold (fun acc p ->
        match ofTy p.Type with
        | Some ds -> Map.add p.Name ds acc
        | None -> Map.remove p.Name acc) moduleDims

/// The static dims of what a call of a module function returns: the declared
/// ones, else (a generic `-> T^1`, no annotation) those its body computes from
/// the dims of the arguments. None when neither says; a function met again
/// inside its own body answers None.
let rec private callDims (ctx: Ctx) (within: Set<string>) (denv: Map<string, int list>) (e: Expr) : int list option =
    match e.Kind with
    | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar f }, args) when Map.containsKey f ctx.Decls && not (Set.contains f within) ->
        let fd = ctx.Decls[f]
        let literalDims (t: TypeExpr option) =
            t |> Option.bind (fun t -> arrayLiteralExtents (resolveArrayTy ctx t)) |> Option.map snd
        match literalDims fd.ReturnType with
        | Some ds -> Some ds
        | None when args.Length <> fd.Params.Length -> None
        | None ->
            let dimsOf env x =
                staticDimsOf ctx env x
                |> Option.orElseWith (fun () -> mapIterDims ctx env x)
                |> Option.orElseWith (fun () -> callDims ctx (Set.add f within) env x)
            let env0 =
                List.zip fd.Params args |> List.fold (fun env (p, a) ->
                    match literalDims p.Type |> Option.orElseWith (fun () -> dimsOf denv a) with
                    | Some ds -> Map.add p.Name ds env
                    | None -> Map.remove p.Name env) (visibleDims ctx fd)
            let rec body env (x: Expr) =
                match x.Kind with
                | ExprKind.ExprBlock (stmts, Some fin) ->
                    let env' =
                        stmts |> List.fold (fun env s ->
                            match (match s with StmtSpanned (i, _) -> i | s -> s) with
                            | StmtLet { Pattern = { Kind = PatternKind.PatVar n }; Type = t; Value = value } ->
                                (match literalDims t |> Option.orElseWith (fun () -> body env value) with
                                 | Some ds -> Map.add n ds env
                                 | None -> Map.remove n env)
                            | _ -> env) env
                    body env' fin
                | _ -> dimsOf env x
            body env0 fd.Body
    | _ -> None

/// Lower a PARTIAL additive fold bound by a `let` --
///
///     let rs = reduce(P, (+))            // P rank r >= 2: folds the innermost axis
///     let rs = reduce(P, (+), axes = k)  // folds the k innermost axes
///
/// -- into the element-accumulation construction loop both sweeps already
/// differentiate:
///
///     let mut rs = <zeros of P's leading r - k dims>
///     for i0 .. for i(r-1) { rs(i0 .. i(r-k-1)) = rs(...) + P(i0 .. i(r-1)) }
///
/// The adjoint of that element accumulation is the row BROADCAST
/// (Pbar(i, j) += rsbar(i)); the tangent is the same fold of the tangent. A
/// fold of every axis (k = r) accumulates into a scalar, like the rank-1
/// rewrite in `hoistReduces`. Without this, `hoistReduces` met a rank-2
/// source and emitted a SCALAR accumulator over its rows -- a type error at
/// user code in reverse mode (BL3001) and an internal BL5501 in forward mode.
///
/// `dimsOf` answers the source's static dims (the dims env, or -- forward
/// mode, where maps stay loop objects -- the map's iteration space). Returns
/// `Ok None` for anything that is not such a let (the caller is then
/// unchanged): a non-name source, an unknown or rank-1 shape.
let internal expandPartialFold (fname: string) (ctx: Ctx) (dimsOf: string -> int list option)
                               (name: string) (annot: TypeExpr option) (value: Expr)
    : Result<(Stmt list * int list) option, string> =
    let rec strip (x: Expr) =
        match x.Kind with
        | ExprKind.ExprTyped (inner, _) -> strip inner
        | _ -> x
    match (strip value).Kind with
    | ExprKind.ExprReduce ({ Kind = ExprKind.ExprVar src }, { Kind = ExprKind.ExprSection OpAdd }, initOpt, axesOpt) ->
        match dimsOf src with
        | Some dims when dims.Length >= 2 ->
            let rank = dims.Length
            let axesR =
                match axesOpt with
                | None -> Ok 1
                | Some { Kind = ExprKind.ExprLit (LitInt k) } when k >= 1L && int k <= rank -> Ok (int k)
                | Some _ -> err fname $"a partial `reduce` in differentiated code needs a literal `axes = k` with 1 <= k <= {rank} (the rank of '{src}')"
            axesR |> Result.bind (fun k ->
            if initOpt.IsSome then
                err fname $"a partial `reduce` over the rank-{rank} array '{src}' does not take an `init` in differentiated code (v1); add the offset after the fold"
            else
            let resDims = List.take (rank - k) dims
            let keptAnnot =
                match annot with
                | Some t when not resDims.IsEmpty ->
                    (match arrayLiteralExtents (resolveArrayTy ctx t) with
                     | Some (true, ds) when ds = resDims -> Ok (Some t)
                     | _ -> err fname $"the annotation on '{name}' does not read as `Array<Float64 like Idx<n>, ...>` matching the fold's result shape {resDims} (v1); drop it, or spell the extents literally")
                | other -> Ok other
            keptAnnot |> Result.map (fun keptAnnot ->
                let idxNames = dims |> List.map (fun _ -> fresh ctx "__pf")
                let idxVars = idxNames |> List.map v
                let read = syn (ExprApp (v src, idxVars))
                let target =
                    if resDims.IsEmpty then v name
                    else syn (ExprApp (v name, List.take (rank - k) idxVars))
                let bufLet =
                    StmtLet { Mutability = BindMut
                              Pattern = synPat (PatVar name)
                              Type = keptAnnot
                              Value = bufferOfDims ctx resDims }
                let write = StmtExpr (syn (ExprAssign (target, add target read)))
                let loops =
                    List.foldBack2 (fun nm n inner ->
                        [ StmtForIn (nm, syn (ExprDotDot (iLit 0L, iLit (int64 n))), inner) ])
                        idxNames dims [ write ]
                Some (bufLet :: loops, resDims)))
        | _ -> Ok None
    | _ -> Ok None

/// The names the body can read that are bound to an array: the module's (by
/// annotation or by value) and the parameters declared as one.
let internal visibleArrays (ctx: Ctx) (fd: FunctionDecl) : Set<string> =
    let rec settle (known: Set<string>) =
        let next =
            ctx.ModuleLets |> Map.fold (fun acc n ml ->
                match ml.Ty with
                | Some t -> if isArrayTy ctx t then Set.add n acc else acc
                | None -> if producesArray ctx Map.empty known ml.Value then Set.add n acc else acc) known
        if Set.count next = Set.count known then known else settle next
    fd.Params |> List.fold (fun acc p ->
        if p.Type |> Option.exists (isArrayTy ctx) then Set.add p.Name acc else Set.remove p.Name acc)
        (settle Set.empty)

/// Name the array operands the later rules read BY NAME. The rules for a map,
/// a fold, `gram` or a solve take a named array, and an array written as
/// lifted arithmetic is read cell by cell (GradExpand.liftedCell), which a
/// combinator inside it does not offer. So:
///
///     reduce(x * x, (+))              ->  let t = x * x;  reduce(t, (+))
///     2.0 * (method_for(..) <@> k)    ->  let t = method_for(..) <@> k |> compute;  2.0 * t
///     x [*] y                         ->  method_for(x, y) <@> lambda(a, b) -> a * b |> compute
///
/// Every binding goes directly in front of the statement that reads it, and
/// the walk enters no lambda, branch, guard or short-circuiting operand, so
/// nothing is computed that was not computed before.
let private nameArrayOperands (ctx: Ctx) (dims0: Map<string, int list>) (arrays0: Set<string>)
                              (stmts: Stmt list) (fin: Expr option) : Stmt list * Expr option =
    let mutable arrays = arrays0
    let mutable dims = dims0
    let isArr e = producesArray ctx dims arrays e
    let note (n: string) (annot: TypeExpr option) (e: Expr) =
        if (match annot with Some t -> isArrayTy ctx t | None -> isArr e) then arrays <- Set.add n arrays
        let known =
            match annot |> Option.bind (fun t -> arrayLiteralExtents (resolveArrayTy ctx t)) with
            | Some (_, ds) -> Some ds
            | None ->
                staticDimsOf ctx dims e
                |> Option.orElseWith (fun () -> mapIterDims ctx dims e)
                |> Option.orElseWith (fun () -> callDims ctx Set.empty dims e)
        match known with
        | Some ds -> dims <- Map.add n ds dims
        | None -> ()
    let bind (e: Expr) : Stmt list * Expr =
        let n = fresh ctx "__aw"
        note n None e
        ([ StmtLet { Mutability = BindLet; Pattern = synPat (PatVar n); Type = None; Value = e } ], inheritSpan e (ExprVar n))
    let rec strip (e: Expr) =
        match e.Kind with
        | ExprKind.ExprCompute i | ExprKind.ExprPure i | ExprKind.ExprTyped (i, _) -> strip i
        | _ -> e
    let isMap (e: Expr) = match (strip e).Kind with ExprKind.ExprBinOp (_, OpApply, _, _) -> true | _ -> false
    let isCall (e: Expr) =
        match (strip e).Kind with
        | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar f }, _) -> Map.containsKey f ctx.Decls && isArr e
        | _ -> false
    // `Float64([0.1, 0.2])` reads its literals at the cast's width, so the two
    // are named as one.
    let isCastLiteral (e: Expr) =
        match (strip e).Kind with
        | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar f }, [ x ]) when (Blade.Types.castTargetOf f).IsSome && not (Map.containsKey f ctx.Decls) ->
            (match (strip x).Kind with ExprKind.ExprArrayLit _ -> true | _ -> false)
        | _ -> false
    let forced (e: Expr) =
        match e.Kind with
        | ExprKind.ExprCompute _ -> e
        | _ when isMap e -> inheritSpan e (ExprCompute e)
        | _ -> e
    let rec value (e: Expr) : Stmt list * Expr =
        let re k = inheritSpan e k
        let one f mk x = let (p, x') = f x in (p, re (mk x'))
        let two f mk x y = let (p, x') = f x in let (q, y') = f y in (p @ q, re (mk x' y'))
        let many f mk xs = let rs = List.map f xs in (List.collect fst rs, re (mk (List.map snd rs)))
        match e.Kind with
        // a fold with `axes`, or of a rank >= 2 array, is lowered as the whole
        // initializer of a `let`
        | ExprKind.ExprReduce (_, _, _, axes) ->
            let (p, r) = fold e
            let wide =
                match r.Kind with
                | ExprKind.ExprReduce (src, _, _, _) -> (match staticDimsOf ctx dims src with Some ds -> ds.Length > 1 | None -> false)
                | _ -> false
            if wide || axes.IsSome then (let (b, n) = bind r in (p @ b, n)) else (p, r)
        | ExprKind.ExprBinOp (_, (OpAnd | OpOr), _, _) -> ([], e)
        | _ when isCastLiteral e -> ([], e)
        | ExprKind.ExprBinOp (Outer, (LiftedOp as op), l, r) when isArr l && isArr r ->
            let (p, l') = name l
            let (q, r') = name r
            let ps = [ for _ in 1 .. 2 -> fresh ctx "__ob" ]
            let kern =
                syn (ExprLambda (ps |> List.map (fun n -> { Name = n; Type = None; Default = None; NameSpan = noSpan }), None,
                                 re (ExprBinOp (Elementwise, op, v ps[0], v ps[1]))))
            (p @ q, re (ExprCompute (re (ExprBinOp (Elementwise, OpApply, syn (ExprMethodFor [ l'; r' ]), kern)))))
        | ExprKind.ExprBinOp (m, (LiftedOp as op), l, r) -> two cellOperand (fun a b -> ExprBinOp (m, op, a, b)) l r
        | ExprKind.ExprUnaryOp (op, x) -> one cellOperand (fun a -> ExprUnaryOp (op, a)) x
        | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar f } as head, args) when f = "__math_lu" || isLuSolveName f ->
            many operand (fun args' -> ExprApp (head, args')) args
        // `v(lo..hi)`, `m(i, lo..hi)`: the subset of what the subscripts before the range leave
        | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar n } as head, args)
                when Set.contains n arrays && not args.IsEmpty && (List.last args).Kind.IsExprDotDot
                     && args |> List.filter _.Kind.IsExprDotDot |> List.length = 1 ->
            let before = List.take (args.Length - 1) args
            value (re (ExprSubset ((if before.IsEmpty then head else re (ExprApp (head, before))), 0, List.last args)))
        // a literal handed to a function takes its element type from the
        // parameter; the inliner writes that type, a name here would lose it
        | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar f } as head, args) when Map.containsKey f ctx.Decls ->
            let arg (x: Expr) = match (strip x).Kind with ExprKind.ExprArrayLit _ -> value x | _ -> cellOperand x
            many arg (fun args' -> ExprApp (head, args')) args
        | ExprKind.ExprApp (head, args) -> many cellOperand (fun args' -> ExprApp (head, args')) args
        | ExprKind.ExprMethodFor ops -> many operand ExprMethodFor ops
        | ExprKind.ExprZip es -> many operand ExprZip es
        | ExprKind.ExprBinOp (m, OpApply, lo, rhs) ->
            let (p, lo') = value lo
            let (q, rhs') =
                match rhs.Kind with
                | ExprKind.ExprTuple es -> many operand ExprTuple es
                | _ -> operand rhs
            (p @ q, re (ExprBinOp (m, OpApply, lo', rhs')))
        // `compute` of a call has nothing left to force, and hides the call
        // from the inliner
        | ExprKind.ExprCompute x when isCall x -> value x
        | ExprKind.ExprCompute x -> one value ExprCompute x
        | ExprKind.ExprPure x -> one value ExprPure x
        | ExprKind.ExprTyped (x, t) -> one value (fun a -> ExprTyped (a, t)) x
        | ExprKind.ExprTranspose (x, a, b) -> one value (fun y -> ExprTranspose (y, a, b)) x
        | ExprKind.ExprStack es -> many cellOperand ExprStack es
        | ExprKind.ExprSequence es -> many cellOperand ExprSequence es
        | ExprKind.ExprJoin (es, d) -> many cellOperand (fun es' -> ExprJoin (es', d)) es
        | ExprKind.ExprSubset (x, d, rng) -> one subsetSource (fun y -> ExprSubset (y, d, rng)) x
        | ExprKind.ExprArrayLit es -> many value ExprArrayLit es
        | ExprKind.ExprTuple es -> many value ExprTuple es
        | ExprKind.ExprGram (a, b) -> two operand (fun x y -> ExprGram (x, y)) a b
        | ExprKind.ExprGramApply (a, b, x) ->
            many operand (function [ a'; b'; x' ] -> ExprGramApply (a', b', x') | _ -> e.Kind) [ a; b; x ]
        | ExprKind.ExprSort (a, k) -> one operand (fun a' -> ExprSort (a', k)) a
        | _ -> ([], e)
    and fold (e: Expr) : Stmt list * Expr =
        match e.Kind with
        | ExprKind.ExprReduce (src, k, init, axes) ->
            let (p, src') = foldSource src
            let (q, init') = match init with Some i -> (let (q, i') = value i in (q, Some i')) | None -> ([], None)
            (p @ q, inheritSpan e (ExprReduce (src', k, init', axes)))
        | _ -> value e
    /// An operand of lifted arithmetic: what `liftedCell` reads by cell stays,
    /// any other array is named.
    and cellOperand (e: Expr) : Stmt list * Expr =
        let (p, e') = value e
        let stays =
            match (strip e').Kind with
            | ExprKind.ExprVar _ | ExprKind.ExprExtents _ | ExprKind.ExprGroupBucket _ -> true
            | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar n }, _) when Set.contains n arrays -> true
            | _ when isCastLiteral e' -> false
            | _ -> not (isArr e') || isLiftedArray ctx dims arrays e'
        if stays then (p, e') else (let (b, n) = bind (forced e') in (p @ b, n))
    /// An operand a rule reads by name: arithmetic, a call and an outer
    /// operator are named; any other form keeps the rule's own answer.
    and operand (e: Expr) : Stmt list * Expr =
        let outer = match (strip e).Kind with ExprKind.ExprBinOp (Outer, LiftedOp, _, _) -> true | _ -> false
        let (p, e') = value e
        if outer || isCall e' || isLiftedArray ctx dims arrays e' then
            (let (b, n) = bind (forced e') in (p @ b, n))
        else (p, e')
    /// What `subset` cuts from: a name, or another subset (their offsets add up).
    and subsetSource (e: Expr) : Stmt list * Expr =
        match (strip e).Kind with
        | ExprKind.ExprSubset _ -> value e
        | _ -> name e
    and foldSource (e: Expr) : Stmt list * Expr =
        let (p, e') = operand e
        if isMap e' then (let (b, n) = bind (forced e') in (p @ b, n)) else (p, e')
    and name (e: Expr) : Stmt list * Expr =
        let (p, e') = value e
        match e'.Kind with
        | ExprKind.ExprVar _ -> (p, e')
        | _ -> (let (b, n) = bind (forced e') in (p @ b, n))
    let rec stmt (s: Stmt) : Stmt list =
        match s with
        | StmtSpanned (inner, sp) ->
            (match List.rev (stmt inner) with
             | last :: pre -> List.rev (StmtSpanned (last, sp) :: pre)
             | [] -> [])
        // an arm is a body of its own: an array it hands out that is a map or
        // arithmetic is named in it
        | ChoiceStmt (arms, rebuild) ->
            let arms' =
                arms |> List.map (fun (ss, fin) ->
                    let ss' = List.collect stmt ss
                    match s, fin with
                    | StmtLet _, Some e -> (let (p, e') = foldSource e in (ss' @ p, Some e'))
                    | _, Some e -> (ss' @ stmt (StmtExpr e), None)
                    | _, None -> (ss', None))
            let s' = rebuild arms'
            (match s' with
             | StmtLet ({ Pattern = { Kind = PatternKind.PatVar n } } as b) -> note n b.Type b.Value
             | _ -> ())
            [ s' ]
        | StmtLet ({ Pattern = { Kind = PatternKind.PatVar n } } as b) ->
            let (p, x) = fold b.Value
            note n b.Type x
            p @ [ StmtLet { b with Value = x } ]
        | StmtLet b -> (let (p, x) = value b.Value in p @ [ StmtLet { b with Value = x } ])
        | StmtExpr ({ Kind = ExprKind.ExprAssign (l, r) } as e) ->
            (let (p, r') = value r in p @ [ StmtExpr (inheritSpan e (ExprAssign (l, r'))) ])
        | StmtAssign (l, op, r) -> (let (p, r') = value r in p @ [ StmtAssign (l, op, r') ])
        | StmtForIn (i, rng, body) -> [ StmtForIn (i, rng, List.collect stmt body) ]
        | StmtExpr _ -> [ s ]
    let stmts' = List.collect stmt stmts
    match fin with
    // vjp seeds a buffer, and only a named array has one: arithmetic or a map
    // returned as it stands is named here
    | Some fe -> (let (p, fe') = (if errMode.Value = "vjp" then foldSource fe else value fe) in (stmts' @ p, Some fe'))
    | None -> (stmts', None)

/// The pre-pass proper: rewrite one function body's statements, expanding
/// recursive-array lets and hoisting reduces, threading an extent env so
/// reduce sources can recover their loop bound.
///
/// `taken` are the names bound in the function (GradBranches.liftChoices).
let internal preNormalizeBody (fname: string) (ctx: Ctx) (taken: System.Collections.Generic.HashSet<string>) (fd0: FunctionDecl) : Result<Expr, string> =
    // C7: pipelines first. Everything downstream -- the extent env, the
    // tangent walker, the reduce lowering -- then sees ordinary maps. A
    // pipeline the rewrite DECLINED is a refusal here rather than a
    // misleading BL5501 five seams later: the tangent walker has no other
    // rule to reach for.
    let fusedBody0, fuseDeclines = fuseFunctionBody ctx fd0
    // Then the grouped-peel lowering, which reads POST-fusion shapes and must
    // land before `hoistReduces` -- hoistReduces is what refuses the group
    // axis today, and it would refuse before ever seeing the peel.
    let fusedBody, gpDeclines = lowerGroupedPeels ctx fd0 fusedBody0
    let fd = { fd0 with Body = fusedBody }
    let declines = fuseDeclines @ gpDeclines
    if not (List.isEmpty declines) then err fname (List.head declines) else
    let paramExtents =
        fd.Params |> List.choose (fun p ->
            match p.Type with
            | Some t -> (match arrayLiteralExtents (resolveArrayTy ctx t) with Some (true, [n]) -> Some (p.Name, n) | _ -> None)
            | None -> None)
        |> Map.ofList
    let written, writtenFinal =
        match fd.Body.Kind with
        | ExprKind.ExprBlock (ss, fe) -> ss, fe
        | _ -> [], Some fd.Body
    liftChoices fname ctx taken (writtenIn written) true written writtenFinal |> Result.bind (fun (stmts0, finalOpt) ->
    // A let-bound `m.matmul(a, b)` (the elaborated `__math_matmul` marker,
    // which has no derivative rule of its own) becomes the gram form the
    // sweeps already own: `let __mt = transpose(b, [0, 1])`, `let x = gram(a, __mt)`
    // -- gram(A, B) = A·Bᵀ, so gram(a, bᵀ) = a·b -- with a non-name operand
    // bound first, since the gram rules read NAMED operands. Both adjoints are
    // then the gram rule's two matmuls (dA = G·B, dB = Aᵀ·G), BLAS-routed like
    // gram's, in reverse AND forward mode. A matmul anywhere other than a let
    // initializer keeps the refusal it always had.
    let stmts0 =
        stmts0 |> List.collect (fun st ->
            // Surface statements arrive StmtSpanned; match through the wrapper and
            // keep the let's span on the rewritten binding.
            let respan (s: Stmt) = match st with StmtSpanned (_, sp) -> StmtSpanned (s, sp) | _ -> s
            match unwrapStmt st with
            | StmtLet ({ Pattern = { Kind = PatternKind.PatVar _ } } as b) ->
                (match b.Value.Kind with
                 | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar "__math_matmul" }, [ aE; bE ]) ->
                     let nameOf (e: Expr) (prefix: string) : Stmt list * Expr =
                         match e.Kind with
                         | ExprKind.ExprVar _ -> [], e
                         | _ ->
                             let t = fresh ctx prefix
                             [ respan (StmtLet { Pattern = synPat (PatVar t); Type = None; Value = e; Mutability = BindLet }) ], v t
                     let preA, aN = nameOf aE "__ma"
                     let preB, bN = nameOf bE "__mb"
                     let bt = fresh ctx "__mt"
                     preA @ preB
                     @ [ respan (StmtLet { Pattern = synPat (PatVar bt); Type = None; Value = syn (ExprTranspose (bN, 0, 1)); Mutability = BindLet })
                         respan (StmtLet { b with Value = syn (ExprGram (aN, v bt)) }) ]
                 | _ -> [ st ])
            | _ -> [ st ])
    // C7: rank-1 index types per named array, for the sort expansion's
    // `range<I>` and gather-lambda annotations. Seeded from the parameters
    // and extended by ANNOTATED locals -- the index type has to be declared
    // somewhere, since a sort's own result type does not carry it back.
    let paramIdxTys =
        fd.Params |> List.choose (fun p ->
            match p.Type |> Option.map (resolveTy ctx) with
            | Some (TyArray (_, [ity])) -> Some (p.Name, ity)
            | _ -> None)
        |> Map.ofList
    // Every name the SURFACE body binds: the sort expansion checks its
    // synthesized names against this before emitting them.
    let preBound = Set.union (surfaceBoundNames stmts0) (fd.Params |> List.map _.Name |> Set.ofList)
    // A sort ANYWHERE other than directly as a `let` initializer has no
    // expansion site, so it is refused here where the message can say why
    // (rather than reaching the sweeps' generic "unsupported form").
    let noNestedSort (what: string) (e: Expr) : Result<unit, string> =
        if containsSort e then
            err fname $"differentiating `sort` requires it to be the whole initializer of a `let` (v1); {what} contains a nested sort -- bind it with `let s = sort(...)` first"
        else Ok ()
    // ANNOTATED rank-1 array locals, collected in one pass over the surface
    // body rather than threaded through the fold: order does not matter here
    // (a sort can only name a binding already in scope), and over-collecting
    // only widens the key-closure refusal set, which is the safe direction.
    let idxTys =
        let rec collect (acc: Map<string, TypeExpr>) (ss: Stmt list) =
            ss |> List.fold (fun m s ->
                match unwrapStmt s with
                | StmtLet { Pattern = { Kind = PatternKind.PatVar nm }; Type = Some t } ->
                    (match resolveTy ctx t with
                     | TyArray (_, [ity]) -> Map.add nm ity m
                     | _ -> m)
                | _ -> nestedStmts s |> List.fold collect m) acc
        collect paramIdxTys stmts0
    // A unit-carrying annotation on a let is a CONVERSION site (`let y:
    // Float<meters> = x` with x in km multiplies by 1000 --
    // TypeCheck.convertScaleTo), and the NStmt form the sweeps consume has no
    // annotation slot: the conversion would vanish from the replayed primal
    // and the derivative alike, silently. Refused up front, scanning through
    // StmtSpanned like `idxTys` above (the fold below passes spanned
    // statements through untouched). A dimensionless annotation converts
    // nothing and passes.
    let unitLetCheck : Result<unit, string> =
        let rec scan (ss: Stmt list) : string option =
            ss |> List.tryPick (fun s ->
                match unwrapStmt s with
                // (a literal takes the unit it is annotated with: no conversion)
                | StmtLet { Pattern = { Kind = PatternKind.PatVar nm }; Type = Some t; Value = value }
                        when (elemUnitOf ctx t).IsSome && not (literalDecides value) -> Some nm
                | _ -> nestedStmts s |> List.tryPick scan)
        match scan stmts0 with
        | Some nm ->
            err fname $"`let {nm}` is annotated with a unit-carrying type inside the differentiated body, which would be a unit conversion site whose factor the AD transform cannot see; convert outside the differentiated function, or drop the annotation (the value keeps the magnitude it was computed in)"
        | None -> Ok ()
    // Materialized index arrays already in the body -- see `SortPermForm`.
    let surfaceIotas =
        let rec collect (acc: Set<string>) (ss: Stmt list) =
            ss |> List.fold (fun m s ->
                match unwrapStmt s with
                | StmtLet { Pattern = { Kind = PatternKind.PatVar nm }; Value = IndexIota } -> Set.add nm m
                | _ -> nestedStmts s |> List.fold collect m) acc
        collect Set.empty stmts0
    // FULL static dims per named array, for the eager-map lowering: it sizes
    // a construction buffer and bounds its loops, where the extent env above
    // needs only the leading axis.
    let initDims = visibleDims ctx fd
    let assigned = writtenIn stmts0
    // (extent env, dims env, let-bound loop objects / kernel lambdas)
    let rec goStmts (st0: Map<string, int> * Map<string, int list> * Map<string, Expr>) (ss: Stmt list)
        : Result<(Map<string, int> * Map<string, int list> * Map<string, Expr>) * Stmt list, string> =
        /// The statements a map or a recursive array became: what their bodies
        /// hold (choices, blocks, maps, folds) is lowered as in the body itself.
        let lowered (st: Map<string, int> * Map<string, int list> * Map<string, Expr>) (emitted: Stmt list) : Result<Stmt list, string> =
            let (_, denv, _) = st
            let arrays = denv |> Map.fold (fun acc n _ -> Set.add n acc) (visibleArrays ctx fd)
            liftChoices fname ctx taken (Set.union assigned (writtenIn emitted)) false emitted None
            |> Result.map (fun (ss, _) -> fst (nameArrayOperands ctx denv arrays ss None))
            |> Result.bind (goStmts st)
            |> Result.map snd
        ss |> List.fold (fun acc s ->
            acc |> Result.bind (fun ((env, denv, loopEnv), outp) ->
                /// A binding REBINDS its name: drop whatever the two
                /// name-keyed envs held for it rather than leaving them
                /// pointing at the previous value.
                let rebound nm = (Map.remove nm denv, Map.remove nm loopEnv)
                match unwrapStmt s with
                // C7: the plumbing this pass itself emitted (recognized by
                // shape) rides through untouched -- a composition round
                // re-runs the pre-pass over an already-expanded body.
                | StmtLet { Value = SortPermForm surfaceIotas _ } -> Ok ((env, denv, loopEnv), outp @ [s])
                // C7: `let s = sort(A, key)` -- materialize the permutation
                // (and, in reverse mode, its inverse) BEFORE the unchanged
                // primal sort.
                | StmtLet ({ Value = { Kind = ExprKind.ExprSort (operand, key) }
                             Pattern = { Kind = PatternKind.PatVar nm } } as b) ->
                    expandSort fname ctx idxTys preBound nm operand key
                    |> Result.map (fun (plumbing, plan) ->
                        let env' =
                            match Map.tryFind plan.Src env with
                            | Some cnt -> Map.add nm cnt env
                            | None -> env
                        let denv0, loopEnv' = rebound nm
                        let denv' =
                            match Map.tryFind plan.Src denv0 with
                            | Some ds -> Map.add nm ds denv0
                            | None -> denv0
                        ((env', denv', loopEnv'), outp @ plumbing @ [StmtLet b]))
                | StmtLet { Value = { Kind = ExprKind.ExprSort _ } } ->
                    err fname "differentiating `sort` requires it to bind a single name (v1)"
                | StmtLet { Value = { Kind = ExprKind.ExprRecArray def }; Type = Some annot; Pattern = { Kind = PatternKind.PatVar nm } } ->
                    expandRecArray fname ctx nm annot def
                    |> Result.bind (fun (emitted, ext) ->
                        let denv0, loopEnv' = rebound nm
                        let st = (Map.add nm ext env, Map.add nm [ext] denv0, loopEnv')
                        lowered st emitted.Tail |> Result.map (fun tail -> (st, outp @ emitted.Head :: tail)))
                | StmtLet { Value = { Kind = ExprKind.ExprRecArray _ } } ->
                    err fname "recursive array must bind a single annotated name to be differentiable (v1)"
                // A let-bound loop object or kernel lambda: RECORDED, so the
                // eager-map lowering can resolve `L <@> k` by name, and kept
                // -- `dropDeadLoopBindings` removes it only once every use has
                // been rewritten away, so a shape the lowering declined still
                // meets the combinator refusal it met before.
                | StmtLet ({ Pattern = { Kind = PatternKind.PatVar nm } } as b)
                        when reverseMode () && (loopPlumbingName s).IsSome ->
                    Ok ((env, Map.remove nm denv, Map.add nm b.Value loopEnv), outp @ [s])
                // A choice: each arm is a body of its own, in the scope of here.
                | ChoiceStmt (arms, rebuild) as choice ->
                    arms
                    |> traverseR (fun (body, fin) ->
                        goStmts (env, denv, loopEnv) body |> Result.bind (fun ((envA, denvA, _), body') ->
                            match fin with
                            | None -> Ok (dropDeadLoopBindings body' None, None, None)
                            | Some fe ->
                                noNestedSort "an arm" fe |> Result.bind (fun () ->
                                hoistReduces fname ctx envA denvA fe |> Result.map (fun (pre, fe') ->
                                    let dims =
                                        staticDimsOf ctx denvA fe'
                                        |> Option.orElseWith (fun () -> callDims ctx Set.empty denvA fe')
                                        |> Option.orElseWith (fun () -> if reverseMode () then None else mapIterDims ctx denvA fe')
                                    (dropDeadLoopBindings (body' @ pre) (Some fe'), Some fe', dims)))))
                    |> Result.map (fun arms' ->
                        let s' = rebuild (arms' |> List.map (fun (body, fin, _) -> (body, fin)))
                        match choice with
                        | StmtLet { Pattern = { Kind = PatternKind.PatVar nm }; Type = ty } ->
                            let denv0, loopEnv' = rebound nm
                            let dims =
                                ty |> Option.bind (fun t -> arrayLiteralExtents (resolveArrayTy ctx t)) |> Option.map snd
                                |> Option.orElseWith (fun () -> arms' |> List.tryPick (fun (_, _, ds) -> ds))
                            (match dims with
                             | Some ((n :: _) as ds) -> ((Map.add nm n env, Map.add nm ds denv0, loopEnv'), outp @ [ s' ])
                             | _ -> ((Map.remove nm env, denv0, loopEnv'), outp @ [ s' ]))
                        | _ -> ((env, denv, loopEnv), outp @ [ s' ]))
                | StmtLet ({ Pattern = { Kind = PatternKind.PatVar nm } } as b) ->
                    noNestedSort $"the initializer of '{nm}'" b.Value |> Result.bind (fun () ->
                    // C2-reverse: an eager map becomes the construction loop
                    // the sweeps already differentiate, BEFORE hoistReduces
                    // (which would otherwise meet the map as a reduce source
                    // and refuse it).
                    let plainLet () =
                        hoistReduces fname ctx env denv b.Value |> Result.map (fun (pre, value') ->
                            let byAnn =
                                match b.Type with
                                | Some t -> arrayLiteralExtents (resolveArrayTy ctx t)
                                | None -> None
                            let denv0, loopEnv' = rebound nm
                            // Forward mode keeps an eager map as a loop object,
                            // so its dims come from the iteration space; reverse
                            // mode lowered every map it can before reaching here.
                            let dims =
                                match byAnn with
                                | Some (true, ds) -> Some ds
                                | _ ->
                                    match staticDimsOf ctx denv0 value' with
                                    | Some ds -> Some ds
                                    | None ->
                                    match callDims ctx Set.empty denv0 value' with
                                    | Some ds -> Some ds
                                    | None -> if reverseMode () then None else mapIterDims ctx denv0 value'
                            let denv' = match dims with Some ds -> Map.add nm ds denv0 | None -> denv0
                            // The fold's bound is the leading extent, whichever
                            // table knows it (G833: an unannotated map's is its
                            // iteration space, which only the dims table read).
                            let env' =
                                match dims with
                                | Some (n :: _) -> Map.add nm n env
                                | _ ->
                                    match staticExtentOf ctx env value' with
                                    | Some cnt -> Map.add nm cnt env
                                    | None -> env
                            ((env', denv', loopEnv'), outp @ pre @ [StmtLet { b with Value = value' }]))
                    expandEagerMap fname ctx denv loopEnv nm b.Type b.Value
                    |> Result.bind (fun mapped ->
                        match mapped with
                        | Some (emitted, dims) ->
                            let denv0, loopEnv' = rebound nm
                            let env' =
                                match dims with
                                | d :: _ -> Map.add nm d env
                                | [] -> env
                            let st = (env', Map.add nm dims denv0, loopEnv')
                            // (a kernel may use a loop object or a kernel bound outside it)
                            lowered st emitted.Tail |> Result.map (fun tail -> (st, outp @ emitted.Head :: tail))
                        | None ->
                            expandPartialFold fname ctx (fun src -> Map.tryFind src denv) nm b.Type b.Value
                            |> Result.bind (fun folded ->
                                match folded with
                                | Some (emitted, dims) ->
                                    let denv0, loopEnv' = rebound nm
                                    let env', denv' =
                                        match dims with
                                        | d :: _ -> Map.add nm d env, Map.add nm dims denv0
                                        | [] -> Map.remove nm env, denv0
                                    Ok ((env', denv', loopEnv'), outp @ emitted)
                                | None -> plainLet ())))
                | StmtLet b ->
                    noNestedSort "a let initializer" b.Value |> Result.bind (fun () ->
                    hoistReduces fname ctx env denv b.Value |> Result.map (fun (pre, value') ->
                        let names = patternBoundNames b.Pattern
                        let denv' = names |> List.fold (fun m n -> Map.remove n m) denv
                        let loopEnv' = names |> List.fold (fun m n -> Map.remove n m) loopEnv
                        ((env, denv', loopEnv'), outp @ pre @ [StmtLet { b with Value = value' }])))
                | StmtExpr ex ->
                    noNestedSort "this statement" ex |> Result.bind (fun () ->
                    hoistReduces fname ctx env denv ex |> Result.map (fun (pre, ex') ->
                        ((env, denv, loopEnv), outp @ pre @ [StmtExpr ex'])))
                | StmtAssign (lhs, op, rhs) ->
                    noNestedSort "this assignment" rhs |> Result.bind (fun () ->
                    hoistReduces fname ctx env denv rhs |> Result.map (fun (pre, rhs') ->
                        ((env, denv, loopEnv), outp @ pre @ [StmtAssign (lhs, op, rhs')])))
                | StmtForIn (var, range, body) ->
                    goStmts (env, denv, loopEnv) body |> Result.map (fun (_, body') ->
                        ((env, denv, loopEnv), outp @ [StmtForIn (var, range, body')]))
                | StmtSpanned _ -> Ok ((env, denv, loopEnv), outp @ [s])))
            (Ok (st0, []))
    // Sorts were located in the body as written; naming the operands of the
    // arithmetic around them moves none of them.
    let stmts1, finalOpt1 = nameArrayOperands ctx initDims (visibleArrays ctx fd) stmts0 finalOpt
    unitLetCheck
    |> Result.bind (fun () -> goStmts (paramExtents, initDims, Map.empty) stmts1)
    |> Result.bind (fun ((env, denvEnd, _), stmts') ->
        match finalOpt1 with
        | Some fe ->
            noNestedSort "the returned expression" fe |> Result.bind (fun () ->
            hoistReduces fname ctx env denvEnd fe |> Result.map (fun (pre, fe') ->
                inheritSpan fd.Body (ExprBlock (dropDeadLoopBindings (stmts' @ pre) (Some fe'), Some fe'))))
        | None ->
            Ok (inheritSpan fd.Body (ExprBlock (dropDeadLoopBindings stmts' None, None)))))

/// The name of a store's subscript bound ahead of the store (`subscriptsOnce`), as
/// it is or with the prefix an inlined body gives its names (`inlineCall`).
let private subscriptLet = "__sub"
let internal isSubscriptLet (name: string) : bool =
    name.StartsWith subscriptLet || (name.StartsWith "__in" && name.Contains ("_" + subscriptLet))

/// A STORE'S SUBSCRIPTS ARE EVALUATED ONCE, IN WRITTEN ORDER (formalism 2.4; gaps
/// G799 (b), G868). The sweeps name a store's target several times, and the parsed
/// form of `a(nx()) += v` names it twice, so a subscript that calls a function which
/// writes module state moved that state again and read one cell and wrote another.
/// Such a subscript is bound to a let ahead of the store, and with it each one
/// evaluated earlier that reads what a later part writes: a later subscript
/// (`a(k(0), nx())`), or the value of an `op=` (`a(k(0)) += step(x)`). The
/// coordinates of a tuple key are subscripts of their own. In a plain `a(nx()) = v`
/// the value comes first, and is bound when it calls such a function too or reads
/// what the subscripts write. Any other subscript (a loop variable, an index
/// array's cell, a pure call) stays as it was written.
let rec internal subscriptsOnce (ctx: Ctx) (stmts: NStmt list) : NStmt list =
    let rec reachesState (seen: Set<string>) (name: string) : bool =
        ctx.ModuleMuts.Contains name
        || (not (seen.Contains name)
            && (match Map.tryFind name ctx.Decls with
                | Some fd -> allVarsDeep fd.Body |> Set.exists (reachesState (seen.Add name))
                | None -> false))
    let callsWriter (e: Expr) =
        allVarsDeep e |> Set.exists (fun n -> ctx.Decls.ContainsKey n && reachesState Set.empty n)
    let writesOf (es: Expr list) = writtenByHoisted ctx (es |> List.map (fun e -> NLet ("", false, e)))
    let bind (prefix: string) (e: Expr) =
        let name = fresh ctx prefix
        (NLet (name, false, e), inheritSpan e (ExprVar name))
    let rec coordinates (sub: Expr) =
        match sub.Kind with
        | ExprKind.ExprTuple es -> es |> List.collect coordinates
        | _ -> [ sub ]
    // the lets of the target's subscripts, `after` being what runs after them, and
    // the target that names them
    let bindSubscripts (after: Expr list) (lhs: Expr) (target: Expr) (subs: Expr list) : NStmt list * Expr =
        let rec bound (coords: Expr list) =
            match coords with
            | [] -> []
            | x :: later when callsWriter x || readsWritten (writesOf (later @ after)) x ->
                let (l, x') = bind subscriptLet x
                ([ l ], x') :: bound later
            | x :: later -> ([], x) :: bound later
        let parts = bound (subs |> List.collect coordinates)
        let names = System.Collections.Generic.Queue<Expr>(parts |> List.map snd)
        let rec place (sub: Expr) =
            match sub.Kind with
            | ExprKind.ExprTuple es -> inheritSpan sub (ExprTuple (es |> List.map place))
            | _ -> names.Dequeue ()
        (List.collect fst parts, { lhs with Kind = ExprKind.ExprApp (target, subs |> List.map place) })
    stmts |> List.collect (fun s ->
        match s with
        | NAssign ({ Kind = ExprKind.ExprApp (target, subs) } as lhs, rhs) when callsWriter rhs || subs |> List.exists callsWriter ->
            (match rhs.Kind with
             | ExprKind.ExprBinOp (mode, op, read, v) when read = lhs ->
                 (match bindSubscripts [ v ] lhs target subs with
                  | ([], _) -> [ s ]
                  | (lets, lhs') -> lets @ [ NAssign (lhs', { rhs with Kind = ExprKind.ExprBinOp (mode, op, lhs', v) }) ])
             | _ ->
                 match bindSubscripts [] lhs target subs with
                 | ([], _) -> [ s ]
                 | (lets, lhs') when callsWriter rhs || readsWritten (writesOf subs) rhs ->
                     let (valueLet, value) = bind "__val" rhs
                     valueLet :: lets @ [ NAssign (lhs', value) ]
                 | (lets, lhs') -> lets @ [ NAssign (lhs', rhs) ])
        | NFor (var, lo, hi, body) -> [ NFor (var, lo, hi, subscriptsOnce ctx body) ]
        | NIf b -> [ NIf (mapBranch id (subscriptsOnce ctx) b) ]
        | s -> [ s ])

/// How deep call substitution may nest before the transform gives up. One
/// constant for BOTH inliners -- `normalizeBody`'s statement-level one and
/// `kernelCallBody`'s expression-level one -- because they cap the same
/// thing: a self-recursive callee has no finite substitution, and the cap is
/// the backstop for the chains the by-name recursion check cannot see.
let internal maxInlineDepth = 32

/// May this callee be substituted into differentiated code at all? One gate
/// for BOTH inliners -- `inlineCall`'s statement-level splice and
/// `kernelCallBody`'s expression-level substitution -- because the three
/// conditions are properties of the DECLARATION, not of the position it is
/// met in: a static function has no runtime body to differentiate, a
/// mut-parameter callee writes through its arguments (which neither sweep
/// tracks), and a call at the wrong arity has no parameter-to-argument
/// pairing to substitute. Each inliner keeps its own depth and recursion
/// caps, which ARE position-specific.
///
/// The messages are pinned by corpus `ERROR-CONTAINS` tests; they were
/// byte-identical in the two copies this replaces, which is exactly the
/// invariant a shared gate makes structural.
let internal checkInlinable (fname: string) (fd: FunctionDecl) (argCount: int)
    : Result<unit, string> =
    if fd.IsStatic then err fname $"cannot differentiate through static function '{fd.Name}'"
    elif fd.Params |> List.exists (fun p -> p.Mutability = Mutable) then
        err fname $"cannot differentiate through '{fd.Name}': mut-parameter functions are not inlinable (v1)"
    elif argCount <> fd.Params.Length then
        err fname $"'{fd.Name}' called with {argCount} arguments, expects {fd.Params.Length}"
    else Ok ()

/// Alpha-rename every same-name `let` REBINDING in a function body's
/// top-level block to a fresh name (SSA over the statement binders), before
/// anything downstream sees the body.
///
/// Both sweeps key their bookkeeping by NAME: the reverse sweep's cotangent
/// buffers are `d<name>`, and it re-evaluates forward expressions by name,
/// resolving to whatever the name is bound to LAST. So `let t = sin(x); let
/// t2 = t * t; let t = cos(x); ...` used to route t2's cotangent into the
/// second `t` and re-evaluate `t * t` at cos(x) -- a silently wrong gradient
/// for a legal program (`let` rebinding in its own scope is ordinary Blade).
/// After this pass every statement binder in the body is unique, which is
/// the invariant the name-keyed sweeps silently assumed.
///
/// A name counts as already bound when it is a parameter, a same-module
/// function or module value (a local shadowing `f` would otherwise be taken
/// for a call to the function `f` by the hoister), or an earlier statement
/// binder. The first binding of a fresh name keeps its spelling, so error
/// messages and the common no-rebind body are unchanged (the pass returns
/// the declaration itself when it renamed nothing). A recursive array's
/// self-name (`ExprRecArray.Name`) is its own binder, so its value renames
/// under the NEW mapping. Destructuring patterns are refused downstream;
/// their names only shadow here.
let internal ssaRebindLets (ctx: Ctx) (fd: FunctionDecl) : Result<FunctionDecl, string> =
    match fd.Body.Kind with
    | ExprKind.ExprBlock (stmts, finalOpt) ->
        let seen = System.Collections.Generic.HashSet<string>()
        for p in fd.Params do seen.Add p.Name |> ignore
        for KeyValue (n, _) in ctx.Decls do seen.Add n |> ignore
        for n in ctx.ModuleVals do seen.Add n |> ignore
        let mutable renamedAny = false
        let rec isRecArray (e: Expr) =
            match e.Kind with
            | ExprKind.ExprRecArray _ -> true
            | ExprKind.ExprTyped (inner, _) -> isRecArray inner
            | _ -> false
        let rec goStmt (ren: Map<string, string>) (st: Stmt) : Result<Stmt * Map<string, string>, string> =
            match st with
            | StmtSpanned (inner, sp) ->
                goStmt ren inner |> Result.map (fun (s', r') -> (StmtSpanned (s', sp), r'))
            | StmtLet b ->
                let rebind (n: string) =
                    if seen.Add n then (n, Map.remove n ren)
                    else
                        let n' = fresh ctx $"{n}__rb"
                        seen.Add n' |> ignore
                        renamedAny <- true
                        (n', Map.add n n' ren)
                let rec renamePat (p: Pattern) : (Pattern * Map<string, string>) option =
                    match p.Kind with
                    | PatternKind.PatVar n ->
                        let (n', renNext) = rebind n
                        Some ({ p with Kind = PatternKind.PatVar n' }, renNext)
                    | PatternKind.PatTyped (sub, t) ->
                        renamePat sub |> Option.map (fun (s', r') -> ({ p with Kind = PatternKind.PatTyped (s', t) }, r'))
                    | _ -> None
                match renamePat b.Pattern with
                | Some (pat', renNext) ->
                    renameExpr (if isRecArray b.Value then renNext else ren) b.Value
                    |> Result.map (fun v' -> (StmtLet { b with Pattern = pat'; Value = v' }, renNext))
                | None ->
                    let names = patternBoundNames b.Pattern
                    for n in names do seen.Add n |> ignore
                    renameExpr ren b.Value
                    |> Result.map (fun v' -> (StmtLet { b with Value = v' }, shadowNames names ren))
            | StmtAssign (l, op, rhs) ->
                renameExpr ren l |> Result.bind (fun l' ->
                renameExpr ren rhs |> Result.map (fun r' -> (StmtAssign (l', op, r'), ren)))
            | StmtExpr inner ->
                renameExpr ren inner |> Result.map (fun i -> (StmtExpr i, ren))
            | StmtForIn (v, rng, body) ->
                // Removed from the surface (BL1003); kept total in case an
                // internal producer still builds one: the loop variable and
                // the body's binders shadow only inside the body.
                renameExpr ren rng |> Result.bind (fun rng' ->
                seen.Add v |> ignore
                body
                |> List.fold (fun acc s2 ->
                    acc |> Result.bind (fun (ys, renB) ->
                        goStmt renB s2 |> Result.map (fun (s', renB') -> (s' :: ys, renB'))))
                    (Ok ([], Map.remove v ren))
                |> Result.map (fun (body', _) -> (StmtForIn (v, rng', List.rev body'), ren)))
        stmts
        |> List.fold (fun acc st ->
            acc |> Result.bind (fun (ys, ren) ->
                goStmt ren st |> Result.map (fun (s', ren') -> (s' :: ys, ren'))))
            (Ok ([], Map.empty))
        |> Result.bind (fun (stmts', renEnd) ->
            if not renamedAny then Ok fd
            else
            (match finalOpt with
             | None -> Ok None
             | Some fe -> renameExpr renEnd fe |> Result.map Some)
            |> Result.map (fun fe' ->
                { fd with Body = inheritSpan fd.Body (ExprBlock (List.rev stmts', fe')) }))
    | _ -> Ok fd

// What an inlined callee's DECLARATION says about its types (G269). A splice
// replaces the call by the callee's text, and a literal in that text -- or one
// passed as an argument -- took its width from the declaration: `bump() ->
// Float64 = { ...; 0.0 }` is a Float64 at the call and `let z = 0.0` is not.

/// The SCALAR numeric type a declaration gives (a unit included), None for
/// anything else: a type variable says nothing here.
let rec internal declaredScalar (ctx: Ctx) (declared: TypeExpr option) : TypeExpr option =
    match declared |> Option.map (resolveTy ctx) with
    | Some (TyFloat32 | TyFloat64 | TyInt32 | TyInt64 | TyComplex64 | TyComplex128 as t)
    | Some (TyNamed (("Float32" | "Float64" | "Int32" | "Int64" | "Nat" | "Nat32" | "Nat64" | "Complex64" | "Complex128"), ([] | [ _ ])) as t) -> Some t
    | Some (TyBounded (b, _, _)) -> declaredScalar ctx (Some b)
    | _ -> None

/// The type an unannotated `let` gives a value of literals (formalism 2.4: the
/// smaller width, the wider only for a literal that does not fit); None when
/// literals do not decide it.
let internal literalDefault (e: Expr) : TypeExpr option =
    if not (literalDecides e) then None
    else
        let mutable isFloat = false
        let mutable wide = false
        let rec look (x: Expr) =
            match x.Kind with
            | ExprKind.ExprLit (LitFloat v) ->
                isFloat <- true
                if v <> 0.0 && (abs v > float System.Single.MaxValue || float32 v = 0.0f) then wide <- true
            | ExprKind.ExprLit (LitInt n) -> if n > int64 System.Int32.MaxValue then wide <- true
            | ExprKind.ExprUnaryOp (_, a) -> look a
            | ExprKind.ExprBinOp (_, OpCaret, a, _) -> look a
            | ExprKind.ExprBinOp (_, _, a, b) -> look a; look b
            | ExprKind.ExprApp (_, args) -> isFloat <- true; args |> List.iter look
            | ExprKind.ExprIf (_, a, b) -> look a; look b
            | ExprKind.ExprMatch (_, cases) -> cases |> List.iter (fun c -> look c.Body)
            | ExprKind.ExprBlock (_, Some final) -> look final
            | ExprKind.ExprLet (_, body) -> look body
            | _ -> ()
        look e
        Some (match isFloat, wide with
              | true, false -> TyFloat32
              | true, true -> TyFloat64
              | false, false -> TyInt32
              | false, true -> TyInt64)

/// The type a callee's declaration gives a value literals would decide: its
/// `declared` type, or with nothing declared the literals' default.
let internal literalTypeAt (ctx: Ctx) (declared: TypeExpr option) (e: Expr) : TypeExpr option =
    match declared with
    | Some _ -> if literalDecides e then declaredScalar ctx declared else None
    | None -> literalDefault e

/// Does the type mean in the differentiated function what it means in the
/// callee's declaration? Its extents may name neither the callee's parameters
/// nor anything the differentiated function binds; no type variable. Plain
/// index types only (fail closed).
let internal closedInCaller (ctx: Ctx) (fname: string) (callee: FunctionDecl) (ty: TypeExpr) : bool =
    let boundIn (fd: FunctionDecl) =
        let rec ofStmts (ss: Stmt list) =
            ss |> List.collect (fun s ->
                match unwrapStmt s with
                | StmtLet { Pattern = { Kind = PatternKind.PatVar n } } -> n :: (nestedStmts s |> List.collect ofStmts)
                | StmtForIn (v, _, body) -> v :: ofStmts body
                | _ -> nestedStmts s |> List.collect ofStmts)
        (fd.Params |> List.map _.Name)
        @ (match fd.Body.Kind with ExprKind.ExprBlock (ss, _) -> ofStmts ss | _ -> [])
    let taken =
        lazy (Set.ofList (boundIn callee @ (match Map.tryFind fname ctx.Decls with Some fd -> boundIn fd | None -> [])))
    let typeVar (n: string) =
        List.contains n callee.TypeParams
        || (n.Length = 1 && System.Char.IsUpper n[0] && not (Map.containsKey n ctx.TypeAliases))
    let closedExtent (x: Expr) =
        match x.Kind with
        | ExprKind.ExprLit _ -> true
        | _ -> Map.containsKey fname ctx.Decls && not (mentionsDeep taken.Value x)
    match resolveTy ctx ty with
    | TyArray (elem, idxs) ->
        (match elem with
         | TyNamed (n, _) | TyVar (n, _) when typeVar n -> false
         | _ ->
             (declaredScalar ctx (Some elem)).IsSome)
        && idxs |> List.forall (fun i ->
            match i with
            | TyNamed (n, _) | TyVar (n, _) when typeVar n -> false
            | _ -> (match resolveTy ctx i with TyIdx x -> closedExtent x | _ -> false))
    | t -> (declaredScalar ctx (Some t)).IsSome

/// The ARRAY type a declaration gives, where it means the same after the splice.
let internal declaredArrayType (ctx: Ctx) (fname: string) (callee: FunctionDecl) (declared: TypeExpr option) : TypeExpr option =
    declared |> Option.filter (fun t ->
        (match resolveTy ctx t with TyArray _ -> true | _ -> false) && closedInCaller ctx fname callee t)

/// What the calls inside one operand of a subscript let had to have read first
/// (`pinBefore`), named as subscript lets too: `a(k(0), k(0) * nx())`, G868.
let private pinsOfSubscript (hoisted: NStmt list) (value: Expr) : Result<NStmt list * Expr, string> =
    let names =
        hoisted |> List.choose (function
            | NLet (n, _, _) when n.StartsWith "__hv" -> Some (n, subscriptLet + n)
            | _ -> None) |> Map.ofList
    if names.IsEmpty then Ok (hoisted, value)
    else
        renameNStmts names hoisted |> Result.bind (fun hoisted' ->
        renameExpr names value |> Result.map (fun value' -> (hoisted', value')))

/// Normalize + inline a function body to the flat NStmt fragment:
/// all user calls inlined, all statements validated.
///
/// The third component is the annotations of the body's lets (`letAnnotations`),
/// an inlined callee's included, by the names they have in the returned statements.
///
/// MEMOIZED per (callee, depth), which is what stops a helper CHAIN from
/// costing exponentially: `f` calling `g` twice, `g` calling `h` twice, is
/// four normalizations of `h` and 2^d at depth d, all of them producing the
/// same fragment. Every input that could make two normalizations of one
/// callee differ is fixed inside a single synthesis -- `Decls` (the memo
/// table is per-request, see `Ctx.NormMemo`), the top-level `fname` that
/// prefixes refusals, and `errMode` -- except `depth`, which is in the key:
/// it gates only the cap, so two calls at the SAME depth are interchangeable
/// while a deeper one must be allowed to hit the cap on its own.
///
/// Only successes are cached. Caching a refusal would be sound by the same
/// argument, but a refusal ends the synthesis anyway, so it would never be
/// read.
///
/// The arguments do not enter it: they bind AFTER normalization, through the
/// rename map `inlineCall` builds, which also gives the callee's binders a
/// call-site-unique `__in<N>_` prefix -- so one shared fragment cannot leak
/// a name from one site to another.
let rec internal normalizeBody (fname: string) (ctx: Ctx) (depth: int) (fd: FunctionDecl)
    : Result<NStmt list * Expr * Map<string, TypeExpr>, string> =
    if depth > maxInlineDepth then
        err fname $"call inlining exceeded depth {maxInlineDepth} (recursive functions are not differentiable)"
    else
    match ctx.NormMemo.TryGetValue ((fd.Name, depth)) with
    | true, hit -> Ok hit
    | _ ->
    normalizeBodyUncached fname ctx depth fd
    |> Result.map (fun r -> ctx.NormMemo[(fd.Name, depth)] <- r; r)

and internal normalizeBodyUncached (fname: string) (ctx: Ctx) (depth: int) (fd: FunctionDecl)
    : Result<NStmt list * Expr * Map<string, TypeExpr>, string> =
    // Lower the imperative-free surface constructs (recursive arrays, reduce)
    // into accumulation/construction statements before the NFor pipeline runs.
    // SSA the let rebinds first: every name-keyed pass below assumes unique
    // binders (see `ssaRebindLets`). Rename refusals carry the mode prefix.
    let fd =
        match fd.Body.Kind with
        | ExprKind.ExprBlock (ss, fin) -> { fd with Body = inheritSpan fd.Body (ExprBlock (List.collect (tupleLets ctx) ss, fin)) }
        | _ -> fd
    (match ssaRebindLets ctx fd with Ok v -> Ok v | Error m -> err fname m) |> Result.bind (fun fd ->
    let taken =
        let bound =
            match fd.Body.Kind with
            | ExprKind.ExprBlock (ss, _) ->
                ss |> List.collect (fun s -> match unwrapStmt s with StmtLet b -> patternBoundNames b.Pattern | _ -> [])
            | _ -> []
        System.Collections.Generic.HashSet<string> (
            Seq.concat [ Seq.ofList bound; fd.Params |> Seq.map _.Name; ctx.Decls |> Map.toSeq |> Seq.map fst; Set.toSeq ctx.ModuleVals ])
    preNormalizeBody fname ctx taken fd |> Result.bind (fun body' ->
    // The annotation each let of this body wrote, and what the declarations of
    // the calls spliced into it say of the names they bind.
    let written = ResizeArray<string * TypeExpr option>()
    let declared = System.Collections.Generic.Dictionary<string, TypeExpr>()
    convertBody fname (fun n ty -> written.Add (n, ty)) body' |> Result.bind (fun (stmts, finalE) ->
    let stmts = subscriptsOnce ctx stmts
    // hoist calls inside the final expression too
    hoistCalls fname ctx finalE |> Result.bind (fun (finalHoist, finalE') ->
    let rec normStmts (ss: NStmt list) : Result<NStmt list, string> =
        ss |> traverseR (fun s ->
            match s with
            // DIRECT user-call let: the call is already in inlinable
            // position -- hoist only inside its ARGUMENTS, then inline.
            // (Hoisting the call itself would create `let tmp = f(..)`
            // and re-normalizing that let would hoist again, forever.)
            | NLet (name, isMut, { Kind = ExprKind.ExprApp ({ Kind = ExprKind.ExprVar callee }, args) }) when Map.containsKey callee ctx.Decls ->
                let argsFolded =
                    args |> traverseR (hoistCalls fname ctx)
                    |> Result.map (fun pairs -> (pairs |> List.collect fst, pairs |> List.map snd))
                argsFolded |> Result.bind (fun (argHoists, args') ->
                normStmts argHoists |> Result.bind (fun argHoists' ->
                inlineCall fname ctx depth callee args' name isMut declared
                |> Result.map (fun inlined -> argHoists' @ inlined)))
            | NLet (name, isMut, value) ->
                hoistCalls fname ctx value
                |> Result.bind (fun (hoisted, value') -> if isSubscriptLet name then pinsOfSubscript hoisted value' else Ok (hoisted, value'))
                |> Result.bind (fun (hoisted, value') ->
                // `hoisted` contains only direct-call lets, which the
                // arm above inlines without further hoisting.
                normStmts hoisted |> Result.map (fun hoisted' ->
                    hoisted' @ [NLet (name, isMut, value')]))
            | NAssign (lhs, rhs) ->
                hoistCalls fname ctx rhs |> Result.bind (fun (hoisted, rhs') ->
                normStmts hoisted |> Result.map (fun hoisted' ->
                    hoisted' @ [NAssign (lhs, rhs')]))
            | NFor (var, lo, hi, body) ->
                normStmts body |> Result.map (fun body' ->
                    [NFor (var, lo, hi, body')])
            // A call in an arm is spliced into that arm; one a match tests runs ahead of it.
            | NIf b ->
                hoistCalls fname ctx b.Test |> Result.bind (fun (testHoist, test) ->
                normStmts testHoist |> Result.bind (fun testHoist' ->
                b.Arms
                |> traverseR (fun a ->
                    match a.Value with
                    | None -> normStmts a.Body |> Result.map (fun body -> { a with Body = body })
                    | Some value ->
                        hoistCalls fname ctx value |> Result.bind (fun (hoisted, value') ->
                        normStmts (a.Body @ hoisted) |> Result.map (fun body -> { a with Body = body; Value = Some value' })))
                |> Result.map (fun arms -> testHoist' @ [ NIf { b with Test = test; Arms = arms } ]))))
        |> Result.map List.concat
    normStmts (stmts @ finalHoist) |> Result.map (fun ns ->
        let own =
            written |> List.ofSeq |> List.groupBy fst |> List.map (fun (n, tys) ->
                (n, (match tys with
                     | [ (_, None) ] -> (match declared.TryGetValue n with | true, ty -> Some ty | _ -> None)
                     | [ (_, ty) ] -> ty
                     | _ -> None)))
            |> Map.ofList
        let spliced = declared |> Seq.choose (fun (KeyValue (n, ty)) -> if own.ContainsKey n then None else Some (n, ty))
        let annotations =
            Seq.append spliced (own |> Map.toSeq |> Seq.choose (fun (n, ty) -> ty |> Option.map (fun t -> (n, t))))
            |> Map.ofSeq
        (ns, finalE', annotations))))))

/// Inline `let target = callee(args)`: bind arguments to fresh param names,
/// splice the callee's own normalized body with all its binders renamed,
/// and bind the callee's final expression to `target` (or rename in place
/// when the final expression is just a local variable -- avoiding an array
/// alias, which the adjoint bookkeeping cannot track).
///
/// The callee's declaration still decides the types it decided at the call
/// (G269), as annotations of the lets the splice makes (`annotations`): a
/// literal argument has its parameter's declared type, a literal result the
/// declared return type, a literal local the width a `let` gives it, and an
/// array its declared type.
and internal inlineCall (fname: string) (ctx: Ctx) (depth: int)
                       (callee: string) (args: Expr list)
                       (target: string) (targetMut: bool)
                       (annotations: System.Collections.Generic.Dictionary<string, TypeExpr>)
    : Result<NStmt list, string> =
    let fd = ctx.Decls[callee]
    checkInlinable fname fd args.Length |> Result.bind (fun () ->
    normalizeBody fname ctx (depth + 1) fd |> Result.bind (fun (calleeStmts, calleeFinal, calleeAnnotations) ->
        let tag = freshTag ctx "__in"
        // Param binding: plain-var arguments bind by RENAMING the callee
        // param to the caller's variable (no let) -- this is what routes
        // array cotangents straight to the caller's d-buffers and avoids
        // array-alias lets, which the adjoint bookkeeping rejects.
        // Non-var arguments (scalar expressions) bind through a fresh let.
        let paramBinds =
            List.zip fd.Params args
            |> List.map (fun (p, a) ->
                match a.Kind with
                | ExprKind.ExprVar argName -> (p.Name, argName, None)
                | _ -> (p.Name, $"{tag}_{p.Name}", Some a))
        let paramRen =
            paramBinds |> List.map (fun (pn, target, _) -> (pn, target)) |> Map.ofList
        let localRen =
            boundNames calleeStmts
            |> List.distinct
            |> List.map (fun n -> (n, $"{tag}_{n}"))
            |> Map.ofList
        let ren = Map.fold (fun acc k v -> Map.add k v acc) paramRen localRen
        let annotate (name: string) (ty: TypeExpr option) = ty |> Option.iter (fun t -> annotations[name] <- t)
        // An unannotated let of literals has its own width, whatever name the
        // splice gives it (a compiler-made name leaves the literal open).
        let rec settle (ss: NStmt list) =
            for s in ss do
                match s with
                | NLet (n, _, value) when not (n.StartsWith "__") ->
                    Map.tryFind n localRen |> Option.iter (fun n' -> annotate n' (literalDefault value))
                | NFor (_, _, _, body) -> settle body
                | NIf b -> for a in b.Arms do settle a.Body
                | _ -> ()
        settle calleeStmts
        for KeyValue (n, ty) in calleeAnnotations do
            match Map.tryFind n localRen with
            | Some n' when closedInCaller ctx fname fd ty -> annotations[n'] <- ty
            | _ -> ()
        // Rename refusals (binder capture) carry the mode prefix via `err`
        // so the expand boundary codes them BL5500/BL5501 correctly.
        let viaErr res = match res with Ok v -> Ok v | Error m -> err fname m
        viaErr (renameNStmts ren calleeStmts) |> Result.bind (fun renStmts ->
        viaErr (renameExpr ren calleeFinal) |> Result.bind (fun renFinal ->
        let paramLets =
            List.zip fd.Params paramBinds |> List.choose (fun (p, (_, target, argOpt)) ->
                argOpt |> Option.map (fun a ->
                    annotate target (declaredArrayType ctx fname fd p.Type)
                    if p.Type.IsSome then annotate target (literalTypeAt ctx p.Type a)
                    NLet (target, false, a)))
        match renFinal.Kind with
        | ExprKind.ExprVar localName when (localRen |> Map.exists (fun _ v2 -> v2 = localName)) ->
            // Final expr is a callee-local: rename that local to the target
            // name instead of emitting `let target = local` (array-alias).
            let ren2 = Map.ofList [(localName, target)]
            (match annotations.TryGetValue localName with
             | true, ty -> annotations[target] <- ty
             | _ -> ())
            annotate target (declaredArrayType ctx fname fd fd.ReturnType)
            viaErr (renameNStmts ren2 renStmts) |> Result.map (fun renStmts2 -> paramLets @ renStmts2)
        | _ ->
            annotate target (declaredArrayType ctx fname fd fd.ReturnType)
            annotate target (literalTypeAt ctx fd.ReturnType renFinal)
            Ok (paramLets @ renStmts @ [NLet (target, targetMut, renFinal)])))))

// Classification: differentiable variables, array-ness

let internal isFloatTy (t: TypeExpr) : bool =
    match t with
    | TyFloat64 | TyFloat32 -> true
    | TyNamed (("Float" | "Float64" | "Float32"), []) -> true
    | _ -> false

type internal ParamClass =
    | DiffArray
    | DiffScalar
    | NonDiff

/// Classify one parameter. Complex types get an EXPLICIT refusal rather than
/// the NonDiff fall-through: silently treating a parameter as
/// non-differentiable drops its partial from the gradient with no diagnostic
/// -- the same wrong-answer class as an unknown-derivative intrinsic, and
/// worse than refusing. Unit-carrying Floats are differentiable in BOTH
/// modes: forward gives a tangent the primal's type, reverse declares each
/// cotangent as <loss>/<parameter> (Grad.cotangentTy) and lets the checker
/// hold the synthesized arithmetic to it.
let internal classifyParam (fname: string) (ctx: Ctx) (p: ParamDecl) : Result<ParamClass, string> =
    match p.Type with
    | None -> err fname $"parameter '{p.Name}' must have a type annotation"
    | Some t0 ->
        let refuseComplex (what: string) =
            err fname $"parameter '{p.Name}' {what}: complex parameters are not differentiable (v1); complex derivatives need a holomorphic/Wirtinger convention the AD subset does not define"
        let t = resolveTy ctx t0
        match t with
        | _ when isFloatTy t -> Ok DiffScalar
        | TyNamed (("Float" | "Float64" | "Float32"), _ :: _) -> Ok DiffScalar
        | TyComplex64 | TyComplex128 | TyNamed (("Complex64" | "Complex128"), _) -> refuseComplex "is complex"
        | TyArray (elem, _) ->
            let el = resolveTy ctx elem
            if isFloatTy el then Ok DiffArray
            else
                (match el with
                 | TyNamed (("Float" | "Float64" | "Float32"), _ :: _) -> Ok DiffArray
                 | TyComplex64 | TyComplex128 | TyNamed (("Complex64" | "Complex128"), _) -> refuseComplex "is a complex array"
                 | _ -> Ok NonDiff)
        | _ -> Ok NonDiff

/// Zero value matching an array literal's (or constant fill's) shape.
let rec internal zerosLikeLiteral (w: AdWidth) (e: Expr) : Expr option =
    match e with
    | { Kind = ExprKind.ExprArrayLit elems } ->
        let zs = elems |> List.map (fun el ->
            match zerosLikeLiteral w el with
            | Some z -> z
            | None -> wLit w 0.0)
        Some (inheritSpan e (ExprArrayLit zs))
    | ConstFill (cnt, _) -> Some (zeroFill w cnt)
    | _ -> None

/// Zero value for a differentiable param's declared type (arrays need
/// literal extents in v1 -- callers allocate those buffers, so this is only
/// used for LOCAL d-vars, which come from literals instead).
let internal zerosOfType (w: AdWidth) (fname: string) (t: TypeExpr) : Result<Expr, string> =
    let rec go t =
        match t with
        | _ when isFloatTy t -> Ok (wLit w 0.0)
        | TyArray (elem, idxs) ->
            let folded =
                idxs |> traverseR (fun ix ->
                    match ix with
                    | TyIdx { Kind = ExprKind.ExprLit (LitInt n) } -> Ok (int n)
                    | _ -> err fname "differentiable arrays need literal Idx<n> extents (v1)")
            folded |> Result.bind (fun ns ->
                go elem |> Result.map (fun z ->
                    ns |> List.rev |> List.fold (fun inner n -> syn (ExprArrayLit (List.replicate n inner))) z))
        | _ -> err fname "cannot build a zero cotangent for this type"
    go t

/// Partials of the two-argument intrinsics, per operand -- the binary sibling
/// of `derivRule`, whose signature (name -> Expr -> Expr option) is
/// structurally unary and has nowhere to put a second operand. Returns
/// (d/dFirst, d/dSecond) as expressions of the FORWARD operands; both AD
/// modes consume it the same way (reverse multiplies by the cotangent,
/// forward by the operand tangents).
///   atan2(y, x): d/dy =  x/(x^2+y^2),  d/dx = -y/(x^2+y^2)
///   log_base(x, b) = log x / log b:
///                    d/dx = 1/(x log b),  d/db = -log x/(b (log b)^2)
///   hypot(a, b) = h: d/da = a/h, d/db = b/h; both 0 at the origin, where h has a corner
///   min / max: 1 for the operand that is the result and 0 for the other; the first at a tie
let internal binaryDerivRule (name: string) (a: Expr) (b: Expr) : Expr * Expr =
    match name with
    | "atan2" ->
        // Divide by the larger coordinate before squaring. Its sign
        // cancels in the two divisions. Only the guards take abs, so
        // differentiating the partials does not need a rule for abs.
        let choose op x =
            let cond = syn (ExprBinOp (Elementwise, op, call "abs" [a], call "abs" [b]))
            syn (ExprGuard (cond, x))
        let scale = add (choose OpGe a) (choose OpLt b)
        let y, x = div a scale, div b scale
        let denom = add (mul x x) (mul y y)
        let partial u = div (div u denom) scale
        (partial x, neg (partial y))
    | "hypot" ->
        let h = call "hypot" [a; b]
        let partial u = syn (ExprGuard (syn (ExprBinOp (Elementwise, OpGt, h, fLit 0.0)), div u h))
        (partial a, partial b)
    | "min" | "max" ->
        // one, as a pure number at the operand's width: a literal alone in a guard is a Float32
        let one = add (fLit 1.0) (mul (fLit 0.0) (call "sign" [a]))
        let holds op = syn (ExprGuard (syn (ExprBinOp (Elementwise, op, a, b)), one))
        if name = "min" then (holds OpLe, holds OpGt) else (holds OpGe, holds OpLt)
    | _ ->  // log_base(x, b)
        let lb = call "log" [b]
        (div (fLit 1.0) (mul a lb),
         neg (div (call "log" [a]) (mul b (mul lb lb))))

// Taint analysis

/// The static dims of every named array of a normalized body: what `seed`
/// knows of the parameters and the module, then the locals in order, those of
/// a loop body included. A let whose initializer does not say has the extents
/// its annotation gives.
let rec internal dimsOfStmts (fname: string) (ctx: Ctx) (seed: Map<string, int list>) (stmts: NStmt list) : Map<string, int list> =
    let ofValue (m: Map<string, int list>) (value: Expr) =
        match staticDimsOf ctx m value with
        | Some ds -> Some ds
        | None -> if reverseMode () then None else mapIterDims ctx m value
    let bound (m: Map<string, int list>) (n: string) (values: Expr list) =
        match values |> List.tryPick (ofValue m) with
        | Some ds -> Map.add n ds m
        | None ->
            letArrayAnnotation ctx fname n
            |> Option.bind (fun t -> arrayLiteralExtents (resolveArrayTy ctx t))
            |> Option.map (fun (_, ds) -> Map.add n ds m)
            |> Option.defaultValue m
    stmts |> List.fold (fun m st ->
        match st with
        | NLet (n, _, value) -> bound m n [ value ]
        | NIf b ->
            let m = b.Arms |> List.fold (fun m a -> dimsOfStmts fname ctx m a.Body) m
            (match b.Bind with
             | Some (n, _) -> bound m n (b.Arms |> List.choose _.Value)
             | None -> m)
        | NFor (_, _, _, body) -> dimsOfStmts fname ctx m body
        | NAssign _ -> m) seed

/// Variables carrying differentiable (Float) dataflow, and which of those
/// are arrays (`arrayParams` seeds them with the parameters' and the module's
/// arrays). Two passes for loop-carried taint.
let internal analyze (fname: string) (ctx: Ctx)
                    (dims: Map<string, int list>)
                    (diffParams: Set<string>) (arrayParams: Set<string>)
                    (stmts: NStmt list) (finalE: Expr)
    : Result<Set<string> * Set<string>, string> =
    let mutable diff = diffParams
    let mutable arrays = arrayParams
    // The flags of choices that depend on differentiable data. A flag has no
    // derivative, but the value a choice picks by it does depend on that data.
    let mutable decided : Set<string> = Set.empty
    let luOf = luFactorsOf stmts
    let touches (e: Expr) : Result<bool, string> =
        let mutable hit = false
        walkExpr fname ctx (fun n -> if Set.contains n diff then hit <- true) false e
        |> Result.map (fun () -> hit)
    let rec pass (ss: NStmt list) : Result<unit, string> =
        ss |> iterR (fun s ->
            match s with
            | NLet (name, _, value) when isFlagLet name ->
                touches value |> Result.map (fun t -> if t then decided <- Set.add name decided)
            | NIf b ->
                testedParts b |> traverseR touches |> Result.map (List.exists id) |> Result.bind (fun active ->
                let takesApart = b.Arms |> List.exists (fun a -> not (patternBoundNames a.Pattern).IsEmpty)
                if active && takesApart then
                    err fname "this `match` takes apart a value that carries differentiable data, and the derivative of a constructor's or a tuple's payload is not built (v1); match on the numbers themselves, or on a tuple written in place, `match (a, b) with`"
                else
                b.Arms
                |> iterR (fun a ->
                    pass a.Body |> Result.bind (fun () ->
                    match b.Bind, a.Value with
                    | Some (n, m), Some value -> pass [ NLet (n, m, value) ]
                    | _ -> Ok ()))
                |> Result.map (fun () ->
                    match b.Bind with
                    | Some (n, _) when not (isFlagLet n) && not (Set.contains n arrays) && (active || not (Set.intersect decided (allVarsDeep b.Test)).IsEmpty) ->
                        diff <- Set.add n diff
                    | _ -> ()))
            // An LU factor (`let f = m.lu(A)`, elaborated `__math_lu(A)`) is
            // STRUCTURAL: it carries no taint of its own -- the solve arms
            // consult the matrix it was taken from (GradSweeps' lu arms) --
            // and a tuple is neither an array nor a scalar carrier.
            | NLet (_, _, { Kind = ExprKind.ExprApp ({ Kind = ExprKind.ExprVar "__math_lu" }, _) }) -> Ok ()
            // A solve against a factor is active when its right-hand side is
            // OR the factored matrix is (the factor itself never is).
            | NLet (name, _, { Kind = ExprKind.ExprApp ({ Kind = ExprKind.ExprVar op }, [ luE; _; bE ]) }) when isLuSolveName op ->
                arrays <- Set.add name arrays
                let viaMatrix =
                    match luFactorMatrix luOf luE with
                    | Some a -> Set.contains a diff
                    | None -> false
                touches bE |> Result.map (fun t -> if t || viaMatrix then diff <- Set.add name diff)
            | NLet (name, _, value) ->
                (match value with
                 | { Kind = ExprKind.ExprArrayLit _ } | ConstFill _ -> arrays <- Set.add name arrays
                 | { Kind = ExprKind.ExprVar src } when Set.contains src arrays ->
                     arrays <- Set.add name arrays
                 // C1: a local bound to a linear combinator is an array
                 // if the form produces one -- without this its element
                 // reads would silently yield no tangent.
                 | _ when producesArray ctx dims arrays value -> arrays <- Set.add name arrays
                 // `let y: A = s` fills an array with a number
                 | _ when (letArrayAnnotation ctx fname name).IsSome -> arrays <- Set.add name arrays
                 | _ -> ())
                // FLOAT array literals are differentiable carriers even
                // before any diff flow reaches them (their cotangents
                // must exist). Int-literal tables (index/offset data,
                // e.g. ML-elaboration path tables) are not -- their
                // reads only ever appear in index and bound positions.
                let rec isFloatLit (e: Expr) =
                    match e.Kind with
                    | ExprKind.ExprArrayLit es -> es |> List.forall isFloatLit
                    | ExprKind.ExprTyped (inner, _) -> isFloatLit inner
                    | ExprKind.ExprLit (LitFloat _) -> true
                    | _ -> false
                touches value |> Result.map (fun t ->
                    if t then diff <- Set.add name diff
                    match value with
                    | { Kind = ExprKind.ExprArrayLit _ } when isFloatLit value -> diff <- Set.add name diff
                    | ConstFill (_, LitFloat _) -> diff <- Set.add name diff
                    | _ -> ())
            | NAssign (lhs, rhs) ->
                touches rhs |> Result.map (fun t ->
                    if t then
                        match lhs.Kind with
                        | ExprKind.ExprVar n -> diff <- Set.add n diff
                        | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar a }, _) -> diff <- Set.add a diff
                        | _ -> ())
            | NFor (_, _, _, body) -> pass body)
    pass stmts
    |> Result.bind (fun () -> pass stmts)     // second pass: loop-carried
    |> Result.bind (fun () -> touches finalE)
    |> Result.bind (fun finalTouches ->
        if not finalTouches then
            err fname "the returned value does not depend on any differentiable parameter"
        else Ok (diff, arrays))

// Restriction checks (accumulator discipline)

/// Names assigned (either form) anywhere in a statement list.
let rec internal assignedNames (stmts: NStmt list) : Set<string> =
    stmts |> List.fold (fun acc s ->
        match s with
        | NLet _ -> acc
        | NAssign ({ Kind = ExprKind.ExprVar n }, _) -> Set.add n acc
        | NAssign ({ Kind = ExprKind.ExprApp ({ Kind = ExprKind.ExprVar a }, _) }, _) -> Set.add a acc
        | NAssign _ -> acc
        | NIf b -> b.Arms |> List.fold (fun acc a -> Set.union acc (assignedNames a.Body)) acc
        | NFor (_, _, _, body) -> Set.union acc (assignedNames body)) Set.empty

/// The same name, or the same cell written the same way.
let rec internal sameRead (a: Expr) (b: Expr) : bool =
    match a, b with
    | { Kind = ExprKind.ExprVar x }, { Kind = ExprKind.ExprVar y } -> x = y
    | { Kind = ExprKind.ExprApp ({ Kind = ExprKind.ExprVar x }, ix) }, { Kind = ExprKind.ExprApp ({ Kind = ExprKind.ExprVar y }, iy) } ->
        x = y && ix.Length = iy.Length && List.forall2 sameRead ix iy
    | { Kind = ExprKind.ExprLit l1 }, { Kind = ExprKind.ExprLit l2 } -> l1 = l2
    | { Kind = ExprKind.ExprBinOp (_, o1, a1, b1) }, { Kind = ExprKind.ExprBinOp (_, o2, a2, b2) } ->
        o1 = o2 && sameRead a1 a2 && sameRead b1 b2
    | { Kind = ExprKind.ExprTyped (i1, _) }, i2 | i1, { Kind = ExprKind.ExprTyped (i2, _) } -> sameRead i1 i2
    | _ -> false

/// `x = x + e` / `x = x - e` (and element forms), the additive-self
/// pattern, which the same-direction adjoint loop handles exactly.
/// Returns (sign, e, rebuild) when matched: +1.0 for add; -1.0 for sub.
/// `rebuild` is the right side with another target and another `e`.
let private additiveParts (lhs: Expr) (rhs: Expr) : (float * Expr * (Expr -> Expr -> Expr)) option =
    let first m op = fun l e -> { rhs with Kind = ExprKind.ExprBinOp (m, op, l, e) }
    match rhs.Kind with
    | ExprKind.ExprBinOp (m, OpAdd, l, e) when sameRead l lhs -> Some (1.0, e, first m OpAdd)
    | ExprKind.ExprBinOp (m, OpAdd, e, l) when sameRead l lhs ->
        Some (1.0, e, fun l e -> { rhs with Kind = ExprKind.ExprBinOp (m, OpAdd, e, l) })
    | ExprKind.ExprBinOp (m, OpSub, l, e) when sameRead l lhs -> Some (-1.0, e, first m OpSub)
    | _ -> None

let internal additiveSelf (lhs: Expr) (rhs: Expr) : (float * Expr) option =
    additiveParts lhs rhs |> Option.map (fun (sign, e, _) -> (sign, e))

/// The names a statement list declares itself, those of a nested loop or arm left out.
let internal declaredIn (stmts: NStmt list) : Set<string> =
    stmts |> List.choose (function NLet (n, _, _) | NIf { Bind = Some (n, _) } -> Some n | _ -> None) |> Set.ofList

/// The last position in `stmts` that writes each name; a whole loop is one position.
let private lastWrites (stmts: NStmt list) : Map<string, int> =
    stmts
    |> List.mapi (fun i s -> assignedNames [ s ] |> Set.toList |> List.map (fun n -> (n, i)))
    |> List.concat |> Map.ofList

/// A call that writes nothing: an intrinsic or a conversion.
let private isPureCall (ctx: Ctx) (f: string) : bool =
    liftsOverArrays ctx f || (isTernaryMathIntrinsic f && not (ctx.Decls.ContainsKey f))

/// What the reverse sweep must know of the names of a normalized body to say
/// which of their values it can keep (`saveOverwritten`).
type internal BodyNames =
    { Dims: Map<string, int list>
      Arrays: Set<string>
      /// The names known to hold one number.
      Scalars: Set<string>
      Diff: Set<string> }

/// The names of `stmts` known to hold one number, beside `seed`: a let annotated
/// as a number, or of a literal, a cell, or arithmetic over numbers.
let internal scalarNames (ctx: Ctx) (dims: Map<string, int list>) (arrays: Set<string>) (seed: Set<string>) (stmts: NStmt list) : Set<string> =
    let rec scalar (known: Set<string>) (e: Expr) =
        match e.Kind with
        | ExprKind.ExprLit _ -> true
        | ExprKind.ExprVar n -> known.Contains n
        | ExprKind.ExprTyped (inner, t) -> (declaredScalar ctx (Some t)).IsSome || scalar known inner
        | ExprKind.ExprUnaryOp (_, a) -> scalar known a
        | ExprKind.ExprBinOp (Elementwise, LiftedOp, a, b) -> scalar known a && scalar known b
        | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar a }, idxs) when arrays.Contains a ->
            (match Map.tryFind a dims with
             | Some ds -> ds.Length = idxs.Length && idxs |> List.forall (scalar known)
             | None -> false)
        | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar f }, args) when isPureCall ctx f -> args |> List.forall (scalar known)
        | _ -> false
    let rec go (known: Set<string>) (ss: NStmt list) =
        ss |> List.fold (fun known s ->
            match s with
            | NLet (n, _, _) when arrays.Contains n -> known
            | NLet (n, _, value) ->
                if scalar known value || (declaredScalar ctx (restoredLetAnnotation n)).IsSome then known.Add n else known
            | NAssign _ -> known
            | NIf b ->
                let known = b.Arms |> List.fold (fun known a -> go known a.Body) known
                (match b.Bind with
                 | Some (n, _) when not (arrays.Contains n)
                                    && ((b.Arms |> List.forall (fun a -> Option.forall (scalar known) a.Value))
                                        || (declaredScalar ctx (restoredLetAnnotation n)).IsSome) -> known.Add n
                 | _ -> known)
            | NFor (var, _, _, body) -> go (known.Add var) body) known
    go seed stmts

/// A read whose value a let can hold: a number, a cell, or a whole array of
/// known extents (which the let copies).
let private savableRead (ctx: Ctx) (names: BodyNames) (e: Expr) : bool =
    match e.Kind with
    | ExprKind.ExprVar n when names.Arrays.Contains n -> names.Dims.ContainsKey n
    | ExprKind.ExprVar n -> names.Scalars.Contains n
    | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar a }, idxs) when names.Arrays.Contains a ->
        (match Map.tryFind a names.Dims with
         | Some ds -> ds.Length = idxs.Length && idxs |> List.forall (producesArray ctx names.Dims names.Arrays >> not)
         | None -> false)
    | _ -> false

let private readName (e: Expr) : string option =
    match e.Kind with
    | ExprKind.ExprVar n | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar n }, _) -> Some n
    | _ -> None

let private literalIndex (e: Expr) = match e.Kind with ExprKind.ExprLit (LitInt n) -> Some n | _ -> None

/// Two cells of one array whose literal subscripts say they are not the same.
let private otherCell (a: Expr) (b: Expr) : bool =
    match a.Kind, b.Kind with
    | ExprKind.ExprApp (_, ia), ExprKind.ExprApp (_, ib) when ia.Length = ib.Length ->
        List.exists2 (fun x y ->
            match literalIndex x, literalIndex y with
            | Some m, Some n -> m <> n
            | _ -> false) ia ib
    | _ -> false

/// Replace the reads in `e` for which `lost` holds, evaluated wherever `e` is,
/// by what `keep` makes of them. A read evaluated only sometimes (the right side of
/// `&&`), inside a kernel or inside a form not listed stays, and `checkWriteAfterRead`
/// refuses it.
let private replaceReads (ctx: Ctx) (names: BodyNames) (lost: Expr -> bool) (keep: Expr -> Expr) (e: Expr) : Expr =
    let isReadOf (e: Expr) = savableRead ctx names e
    let rec go (e: Expr) : Expr =
        match e.Kind with
        | ExprKind.ExprVar _ -> if isReadOf e && lost e then keep e else e
        | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar a } as f, idxs) when names.Arrays.Contains a ->
            let e' = { e with Kind = ExprKind.ExprApp (f, idxs |> List.map go) }
            if isReadOf e && lost e then keep e' else e'
        | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar n } as f, args) when isPureCall ctx n ->
            { e with Kind = ExprKind.ExprApp (f, args |> List.map go) }
        | ExprKind.ExprTyped (inner, t) -> { e with Kind = ExprKind.ExprTyped (go inner, t) }
        | ExprKind.ExprUnaryOp (op, inner) -> { e with Kind = ExprKind.ExprUnaryOp (op, go inner) }
        | ExprKind.ExprBinOp (Elementwise, (OpAnd | OpOr), _, _) -> e
        | ExprKind.ExprBinOp (Elementwise, (LiftedOp as op), l, r) -> { e with Kind = ExprKind.ExprBinOp (Elementwise, op, go l, go r) }
        | ExprKind.ExprArrayLit es -> { e with Kind = ExprKind.ExprArrayLit (es |> List.map go) }
        // (what a `match` tests)
        | ExprKind.ExprTuple es -> { e with Kind = ExprKind.ExprTuple (es |> List.map go) }
        | _ -> e
    go e

/// Does `e` call something that is neither an array, an intrinsic nor a
/// conversion? Such a call may write, so no read may move across it.
let private callsUnknown (ctx: Ctx) (names: BodyNames) (e: Expr) : bool =
    let rec go (e: Expr) =
        match e.Kind with
        | ExprKind.ExprLit _ | ExprKind.ExprVar _ -> false
        | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar n }, args) -> not (names.Arrays.Contains n || isPureCall ctx n) || List.exists go args
        | ExprKind.ExprTyped (inner, _) | ExprKind.ExprUnaryOp (_, inner) -> go inner
        | ExprKind.ExprBinOp (_, _, l, r) -> go l || go r
        | ExprKind.ExprArrayLit es -> List.exists go es
        | ExprKind.ExprExtents { Kind = ExprKind.ExprVar _ } -> false
        | _ -> true
    go e

/// May `e`, the right side of a store into `target`, read the cell the store
/// writes? (Its `x` of `x += e` is not part of `e`.)
let private readsTarget (ctx: Ctx) (names: BodyNames) (target: Expr) (e: Expr) : bool =
    match readName target with
    | None -> false
    | Some a ->
        let rec go (e: Expr) =
            match e.Kind with
            | ExprKind.ExprVar n -> n = a
            | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar n }, idxs) when names.Arrays.Contains n ->
                (n = a && not (otherCell e target)) || List.exists go idxs
            | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar n }, args) when isPureCall ctx n -> List.exists go args
            | ExprKind.ExprTyped (inner, _) | ExprKind.ExprUnaryOp (_, inner) -> go inner
            | ExprKind.ExprBinOp (_, LiftedOp, l, r) -> go l || go r
            | ExprKind.ExprArrayLit es -> List.exists go es
            | ExprKind.ExprExtents { Kind = ExprKind.ExprVar _ } -> false
            | _ -> mentionsDeep (Set.singleton a) e
        go e

/// THE VALUES THE REVERSE SWEEP NEEDS AND THE BODY OVERWRITES, KEPT (gap G869).
/// The sweep evaluates forward expressions again after the whole body has run, so
/// `a(0) *= x` followed by `a(0) * a(0)` took the derivative of `a(0) * x` at the new
/// `a(0)`. Each read of a number, a cell or a whole array that its own statement or a
/// later one overwrites is bound to a let ahead of the statement, and the statement
/// names the let. The let's own adjoint adds to the cotangent of what it read and
/// needs no value. A loop body is treated the same way for the names it declares:
/// the sweep replays the body, so there too it sees the values of the body's end.
/// A read that cannot be moved stays, and `checkWriteAfterRead` refuses it.
let rec internal saveOverwritten (ctx: Ctx) (names: BodyNames) (owned: string -> bool) (stmts: NStmt list) : NStmt list =
    let last = lastWrites stmts
    /// A read that cannot fail wherever it is taken.
    let fixedCell (e: Expr) =
        match e.Kind with
        | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar a }, idxs) ->
            (match Map.tryFind a names.Dims with
             | Some ds when ds.Length = idxs.Length ->
                 List.forall2 (fun ix (d: int) -> match literalIndex ix with Some k -> k >= 0L && k < int64 d | None -> false) idxs ds
             | _ -> false)
        | _ -> true
    let rec unknownIn (ss: NStmt list) =
        ss |> List.exists (function
            | NLet (_, _, v) -> callsUnknown ctx names v
            | NAssign (l, r) -> callsUnknown ctx names l || callsUnknown ctx names r
            | NIf b -> branchExprs b |> List.exists (callsUnknown ctx names) || b.Arms |> List.exists (fun a -> unknownIn a.Body)
            | NFor (_, l, h, b) -> callsUnknown ctx names l || callsUnknown ctx names h || unknownIn b)
    let writtenFrom (i: int) (e: Expr) =
        match readName e with
        | Some n when owned n -> (match Map.tryFind n last with Some j -> j >= i | None -> false)
        | _ -> false
    // the lets one statement needs, one for each different read
    let saver () =
        let saved = ResizeArray<Expr * string>()
        let keep (read: Expr) =
            match saved |> Seq.tryFind (fun (r, _) -> sameRead r read) with
            | Some (_, n) -> inheritSpan read (ExprVar n)
            | None ->
                let n = fresh ctx "__old"
                saved.Add (read, n)
                inheritSpan read (ExprVar n)
        (keep, fun () -> saved |> Seq.map (fun (r, n) -> NLet (n, false, r)) |> List.ofSeq)
    stmts |> List.mapi (fun i s ->
        let later = writtenFrom (i + 1)
        match s with
        | NLet (_, _, value) when savableRead ctx names value || callsUnknown ctx names value -> [ s ]
        | NLet (n, m, value) ->
            let keep, lets = saver ()
            let value' = replaceReads ctx names later keep value
            lets () @ [ NLet (n, m, value') ]
        | NAssign (_, rhs) when callsUnknown ctx names rhs -> [ s ]
        | NAssign (lhs, rhs) ->
            let keep, lets = saver ()
            let active = match readName lhs with Some n -> names.Diff.Contains n | None -> false
            let own (read: Expr) = active && writtenFrom i read && readName read = readName lhs && not (otherCell read lhs)
            let value = replaceReads ctx names (fun r -> later r || own r) keep
            let lhs' =
                match lhs.Kind with
                | ExprKind.ExprApp (a, idxs) -> { lhs with Kind = ExprKind.ExprApp (a, idxs |> List.map value) }
                | _ -> lhs
            let rhs' =
                match additiveParts lhs rhs with
                | Some (_, e, rebuild) -> rebuild lhs' (value e)
                | None -> value rhs
            lets () @ [ NAssign (lhs', rhs') ]
        | NFor (var, lo, hi, body) ->
            let keep, lets = saver ()
            let bound = replaceReads ctx names (writtenFrom i) keep
            let lo', hi' = (if callsUnknown ctx names lo then lo else bound lo), (if callsUnknown ctx names hi then hi else bound hi)
            // a read inside the loop is taken ahead of it only when that is the same
            // read in every pass and cannot fail where no pass runs
            let inLoop = assignedNames body
            let mayMove = not (unknownIn body)
            let lost (e: Expr) = mayMove && later e && fixedCell e && (match readName e with Some n -> not (inLoop.Contains n) | None -> false)
            let value = replaceReads ctx names lost keep
            let rec inBody (ss: NStmt list) =
                ss |> List.map (fun s ->
                    match s with
                    | NLet (n, m, v) -> NLet (n, m, value v)
                    | NAssign (l, r) ->
                        let l' =
                            match l.Kind with
                            | ExprKind.ExprApp (a, idxs) -> { l with Kind = ExprKind.ExprApp (a, idxs |> List.map value) }
                            | _ -> l
                        (match additiveParts l r with
                         | Some (_, e, rebuild) -> NAssign (l', rebuild l' (value e))
                         | None -> NAssign (l', value r))
                    | NIf b -> NIf (mapBranch value inBody b)
                    | NFor (v, l, h, b) -> NFor (v, value l, value h, inBody b))
            let body' = inBody body
            let declared = declaredIn body
            lets () @ [ NFor (var, lo', hi', saveOverwritten ctx names declared.Contains body') ]
        | NIf b ->
            // The sweep repeats an arm's locals but not its writes to names from outside, so
            // a value from outside that is overwritten, in the arm or after the choice, is
            // taken ahead of the choice: where the arm has not written it yet, and where
            // taking it cannot fail if the arm does not run.
            let keep, lets = saver ()
            let inside = boundNames [ s ] |> Set.ofList
            let writes = assignedNames [ s ]
            let mayMove = not (unknownIn [ s ])
            let value (written: Set<string>) =
                replaceReads ctx names (fun e ->
                    mayMove && fixedCell e
                    && (match readName e with
                        | Some n -> not (inside.Contains n) && not (written.Contains n) && (later e || (owned n && writes.Contains n))
                        | None -> false)) keep
            let rec inArms (written: Set<string>) (b: NBranch) : NBranch * Set<string> =
                let arms =
                    b.Arms |> List.map (fun a ->
                        let guard = a.Guard |> Option.map (value written)
                        let (body, after) = inArm written a.Body
                        ({ a with Guard = guard; Body = body; Value = a.Value |> Option.map (value after) }, after))
                ({ b with Test = value written b.Test; Arms = List.map fst arms }, arms |> List.map snd |> Set.unionMany)
            and inArm (written: Set<string>) (ss: NStmt list) : NStmt list * Set<string> =
                List.mapFold (fun (written: Set<string>) s ->
                    let value = value written
                    match s with
                    | NLet (n, m, v) -> (NLet (n, m, value v), written)
                    | NAssign (l, r) ->
                        let l' =
                            match l.Kind with
                            | ExprKind.ExprApp (a, idxs) -> { l with Kind = ExprKind.ExprApp (a, idxs |> List.map value) }
                            | _ -> l
                        let r' = match additiveParts l r with Some (_, e, rebuild) -> rebuild l' (value e) | None -> value r
                        (NAssign (l', r'), Set.union written (assignedNames [ s ]))
                    | NIf b -> (let (b', after) = inArms written b in (NIf b', after))
                    | NFor (i, lo, hi, body) ->
                        let after = Set.union written (assignedNames body)
                        (NFor (i, value lo, value hi, fst (inArm after body)), after)) written ss
            let (b', _) = inArms Set.empty b
            lets () @ [ NIf (mapBranch id (fun body -> saveOverwritten ctx names (declaredIn body).Contains body) b') ])
    |> List.concat

/// An arm that writes a number from outside it, reads it and writes it again works on
/// a copy of its own, and hands the copy back at its end:
///
///     if c { s = s * x; let t = s * s; s = t * x }
///   is
///     if c { let mut s' = s; s' = s' * x; let t = s' * s'; s' = t * x; s = s' }
///
/// The sweep computes the arm's own names again, so it finds the value in between; the
/// value of `s` in between is gone when it runs.
let rec internal ownCopiesInArms (ctx: Ctx) (names: BodyNames) (stmts: NStmt list) : Result<NStmt list, string> =
    let writesOf (n: string) (ss: NStmt list) =
        let rec count (ss: NStmt list) =
            ss |> List.sumBy (function
                | NAssign ({ Kind = ExprKind.ExprVar m }, _) when m = n -> 1
                | NFor (_, _, _, body) -> count body
                | NIf b -> b.Arms |> List.sumBy (fun a -> count a.Body)
                | _ -> 0)
        count ss
    /// Is `n` read behind a write of it?
    let readsBetween (n: string) (ss: NStmt list) =
        let rec go (written: bool) (ss: NStmt list) : bool * bool =
            ss |> List.fold (fun (written, hit) s ->
                let reads e = written && mentionsVar n e
                match s with
                | NLet (_, _, e) -> (written, hit || reads e)
                | NAssign (l, r) ->
                    let value = match additiveSelf l r with Some (_, e) -> e | None -> r
                    let writes = match l.Kind with ExprKind.ExprVar m -> m = n | _ -> false
                    (written || writes, hit || reads value || (not writes && reads l))
                | NFor (_, lo, hi, body) -> (let (w, h) = go written body in (w, hit || h || reads lo || reads hi))
                | NIf b ->
                    let arms = b.Arms |> List.map (fun a -> go written a.Body)
                    (written || List.exists fst arms, hit || List.exists snd arms || List.exists reads (branchExprs b))) (written, false)
        snd (go false ss)
    stmts |> traverseR (fun s ->
        match s with
        | NLet _ | NAssign _ -> Ok s
        | NFor (i, lo, hi, body) -> ownCopiesInArms ctx names body |> Result.map (fun body -> NFor (i, lo, hi, body))
        | NIf b ->
            b.Arms |> traverseR (fun a ->
                ownCopiesInArms ctx names a.Body |> Result.bind (fun body ->
                let outer = Set.difference (assignedNames body) (boundNames body |> Set.ofList)
                let copied =
                    outer |> Set.toList
                    |> List.filter (fun n -> names.Scalars.Contains n && writesOf n body >= 2 && readsBetween n body)
                    |> List.map (fun n -> (n, fresh ctx "__own"))
                let ren = Map.ofList copied
                renameNStmts ren body |> Result.bind (fun body ->
                (match a.Value with None -> Ok None | Some e -> renameExpr ren e |> Result.map Some) |> Result.map (fun value ->
                    { a with Value = value
                             Body = (copied |> List.map (fun (n, own) -> NLet (own, true, syn (ExprVar n))))
                                    @ body
                                    @ (copied |> List.map (fun (n, own) -> NAssign (syn (ExprVar n), syn (ExprVar own)))) }))))
            |> Result.map (fun arms -> NIf { b with Arms = arms }))

/// Straight-line ordering discipline: the adjoint sweep re-evaluates
/// forward expressions, which see each variable's FINAL value. That is only
/// sound when no differentiable expression reads a mutable variable that is
/// written again LATER in forward order, or by its own statement (gap G869);
/// `saveOverwritten` has bound the reads it can. Whole loops count as one position
/// (intra-loop ordering is checkLoopDiscipline's job), and the names a loop body
/// declares are held to the same order inside it. The additive-self
/// lhs occurrence is exempt (its derivative is 1 regardless of value), and so are a
/// let whose value the sweep only names, `readOnce`: a store's subscript bound
/// ahead of it, outside a loop and with no derivative of its own (gap G868); and
/// a let of one name or one cell, whose adjoint needs the subscripts only. Not so an
/// arm's let of a name from outside the arm, `repeats`: the sweep computes the arm's
/// lets again, after every write.
let rec internal checkWriteAfterRead (fname: string) (ctx: Ctx) (names: BodyNames) (readOnce: string -> bool) (owned: string -> bool) (stmts: NStmt list) : Result<unit, string> =
    checkWritesIn fname ctx names readOnce (fun _ -> false) owned stmts

and private checkWritesIn (fname: string) (ctx: Ctx) (names: BodyNames) (readOnce: string -> bool) (repeats: string -> bool) (owned: string -> bool) (stmts: NStmt list) : Result<unit, string> =
    let last = lastWrites stmts
    let overwritten (n: string) : Result<unit, string> =
        err fname $"'{n}' is read here but written again later; the reverse sweep evaluates forward expressions again at FINAL values. It keeps the old value of a number, a cell or a whole array that is overwritten, but not of a row or view, and not of a read inside a loop, a kernel, a condition or an arm that has written it (bind a fresh let instead)"
    let checkExprAt (i: int) (e: Expr) : Result<unit, string> =
        let mutable bad = None
        walkExpr fname ctx (fun n ->
            if bad.IsNone && owned n then
                match Map.tryFind n last with
                | Some j when j > i -> bad <- Some n
                | _ -> ()) false e
        |> Result.bind (fun () ->
            match bad with
            | Some n -> overwritten n
            | None -> Ok ())
    // what the sweep reads to decide a choice again: nothing where it was recorded
    let decidedBy (b: NBranch) = if b.Recorded.IsSome then [] else testedParts b @ (b.Arms |> List.choose _.Guard)
    // the condition of an `if` is computed again in a loop and in an arm
    let repeatedToo (n: string) = readOnce n && not (isFlagLet n)
    let checkSubscripts (i: int) (target: Expr) =
        match target.Kind with
        | ExprKind.ExprApp (_, idxs) -> idxs |> iterR (checkExprAt i)
        | _ -> Ok ()
    let rec checkInside (i: int) (ss: NStmt list) : Result<unit, string> =
        ss |> iterR (fun s ->
            match s with
            | NLet (_, _, value) -> checkExprAt i value
            | NAssign (l, r) ->
                checkExprAt i (match additiveSelf l r with Some (_, e) -> e | None -> r)
            | NFor (_, lo, hi, body) ->
                checkExprAt i lo
                |> Result.bind (fun () -> checkExprAt i hi)
                |> Result.bind (fun () -> checkInside i body)
            | NIf b ->
                decidedBy b |> iterR (checkExprAt i)
                |> Result.bind (fun () ->
                    b.Arms |> iterR (fun a -> checkInside i a.Body |> Result.bind (fun () -> Option.toList a.Value |> iterR (checkExprAt i)))))
    stmts |> List.mapi (fun i s -> (i, s)) |> iterR (fun (i, s) ->
        match s with
        | NLet (name, _, _) when readOnce name -> Ok ()
        | NLet (_, _, value) when savableRead ctx names value && not (readName value |> Option.exists repeats) -> checkSubscripts i value
        | NLet (_, _, value) -> checkExprAt i value
        | NAssign (lhs, rhs) ->
            let value = match additiveSelf lhs rhs with Some (_, e) -> e | None -> rhs
            checkExprAt i value
            |> Result.bind (fun () -> checkSubscripts i lhs)
            |> Result.bind (fun () ->
                match readName lhs with
                | Some n when owned n && names.Diff.Contains n && readsTarget ctx names lhs value ->
                    err fname $"the value stored into '{n}' reads what the store overwrites, in a form the reverse sweep cannot keep the old value of; bind that part to a `let` of its own first"
                | _ -> Ok ())
        | NFor (_, lo, hi, body) ->
            checkExprAt i lo
            |> Result.bind (fun () -> checkExprAt i hi)
            |> Result.bind (fun () ->
                // expressions INSIDE the loop must not read vars written
                // after the loop either
                checkInside i body)
            |> Result.bind (fun () ->
                let declared = declaredIn body
                checkWritesIn fname ctx names repeatedToo repeats declared.Contains body)
        | NIf b ->
            // nothing an arm reads may be written after the choice, nor later in the arm
            checkInside i [ s ]
            |> Result.bind (fun () ->
                b.Arms |> iterR (fun a ->
                    let declared = declaredIn a.Body
                    let outside (n: string) = not (declared.Contains n)
                    checkWritesIn fname ctx names repeatedToo outside (fun n -> owned n || declared.Contains n) a.Body)))

/// `for t in lo..hi { stmts*; s(t) = s(t - 1) + INC }` -- the additive carry
/// the recursive-array pre-pass emits (GradExpand.expandRecArray) -- and,
/// since milestone B (docs/plans/structural/01, 2.3), any FIRST-ORDER slice
/// `s(t) = g(s(t-1), ..)`: the rhs and the lets may mention `s` only as the
/// read `s(t - 1)`. Its adjoint is the same loop run BACKWARDS: the
/// general-overwrite rule saves and zeros `__g_s(t)`, the array-read rule
/// scatters `c * dg/ds` into `__g_s(t - 1)` with `dg/ds` evaluated at the
/// primal `s(t-1)` (final at that point of the descending sweep -- the
/// trajectory buffer is the tape), and the other operands' adjoints follow
/// -- every step is already right, only the ORDER was not (the generic
/// `NFor` adjoint replays ascending). GradSweeps' `NFor` arm uses this to
/// emit the descending sweep; checkLoopDiscipline uses it to exempt the
/// buffer from the "array recurrence" refusal. Structural, so it survives
/// the inliner's renaming (a name-keyed table would not).
/// Returns (buffer, step var, lo, hi, leading lets, step expression): the
/// step expression is INC for the additive shape and the whole rhs
/// otherwise (its only use is the discipline walk against OTHER accumulators).
let internal (|CarryLoop|_|) (s: NStmt) : (string * string * Expr * Expr * NStmt list * Expr) option =
    match s with
    | NFor (t, lo, hi, body) when not body.IsEmpty ->
        let lets, last = List.splitAt (body.Length - 1) body
        let isStepMinusOne (e: Expr) =
            match e.Kind with
            | ExprKind.ExprBinOp (_, OpSub, { Kind = ExprKind.ExprVar sv }, { Kind = ExprKind.ExprLit (LitInt 1L) }) -> sv = t
            | _ -> false
        let rec strip (e: Expr) = match e.Kind with ExprKind.ExprTyped (i, _) -> strip i | _ -> e
        let isPrevRead (buf: string) (e: Expr) =
            match (strip e).Kind with
            | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar b }, [idx]) -> b = buf && isStepMinusOne idx
            | _ -> false
        let isLitOne (e: Expr) = match e.Kind with ExprKind.ExprLit (LitInt 1L) -> true | _ -> false
        // `e` mentions `buf` only as the read `buf(t - 1)`. Conservative over
        // the expression forms a slice can contain (the same set
        // expandRecArray's `onlyPrevReads` admits, plus a tuple projection);
        // an unknown form answers false and the loop keeps the generic
        // "array recurrence" refusal.
        let rec readsOnlyPrev (buf: string) (e: Expr) : bool =
            match e.Kind with
            | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar b }, [ idx ]) when b = buf -> isStepMinusOne idx
            | ExprKind.ExprVar b -> b <> buf
            | ExprKind.ExprLit _ -> true
            | ExprKind.ExprTyped (inner, _) | ExprKind.ExprUnaryOp (_, inner) -> readsOnlyPrev buf inner
            | ExprKind.ExprBinOp (_, _, l, r) | ExprKind.ExprDotDot (l, r) | ExprKind.ExprTupleIndex (l, r) ->
                readsOnlyPrev buf l && readsOnlyPrev buf r
            | ExprKind.ExprApp (fh, args) -> readsOnlyPrev buf fh && List.forall (readsOnlyPrev buf) args
            | ExprKind.ExprArrayLit es -> List.forall (readsOnlyPrev buf) es
            | ExprKind.ExprIf (c, a, b) -> readsOnlyPrev buf c && readsOnlyPrev buf a && readsOnlyPrev buf b
            | ExprKind.ExprTuple es -> List.forall (readsOnlyPrev buf) es
            | _ -> not (mentionsVar buf e)
        // The statements ahead of the write build the step's own values: lets, and the
        // choices and folds of the step, which write only what the step declares.
        let declared = boundNames lets |> Set.ofList
        let buildsOwn = Set.isSubset (assignedNames lets) declared
        let rec stmtsReadOnlyPrev (buf: string) (ss: NStmt list) =
            ss |> List.forall (function
                | NLet (_, _, value) -> readsOnlyPrev buf value
                | NAssign (l, r) -> readsOnlyPrev buf l && readsOnlyPrev buf r
                | NFor (_, l, h, inner) -> readsOnlyPrev buf l && readsOnlyPrev buf h && stmtsReadOnlyPrev buf inner
                | NIf b -> branchExprs b |> List.forall (readsOnlyPrev buf) && b.Arms |> List.forall (fun a -> stmtsReadOnlyPrev buf a.Body))
        let rec mentionsIn (buf: string) (ss: NStmt list) =
            ss |> List.exists (function
                | NLet (_, _, value) -> mentionsVar buf value
                | NAssign (l, r) -> mentionsVar buf l || mentionsVar buf r
                | NFor (_, l, h, inner) -> mentionsVar buf l || mentionsVar buf h || mentionsIn buf inner
                | NIf b -> branchExprs b |> List.exists (mentionsVar buf) || b.Arms |> List.exists (fun a -> mentionsIn buf a.Body))
        (match last with
         | [ NAssign ({ Kind = ExprKind.ExprApp ({ Kind = ExprKind.ExprVar buf }, [ { Kind = ExprKind.ExprVar tv } ]) }, rhs) ]
                when tv = t && buildsOwn && isLitOne lo ->
             let letsMention = mentionsIn buf lets
             let step =
                 match (strip rhs).Kind with
                 // the additive carry: the increment alone is the step expression
                 | ExprKind.ExprBinOp (_, OpAdd, a, b) when isPrevRead buf a && not (mentionsVar buf b) -> Some b
                 | ExprKind.ExprBinOp (_, OpAdd, a, b) when isPrevRead buf b && not (mentionsVar buf a) -> Some a
                 // any other first-order slice: the whole rhs. The carry may
                 // pass through a hoisted let (`let prev = s(t - 1)` from an
                 // inlined step function), in which case the rhs itself need
                 // not mention the buffer; a loop that mentions it nowhere is
                 // plain construction, not a carry, and keeps the generic arm.
                 | _ when readsOnlyPrev buf rhs && (mentionsVar buf rhs || letsMention) -> Some rhs
                 | _ -> None
             let letsOk = stmtsReadOnlyPrev buf lets
             (match step with
              | Some step when letsOk -> Some (buf, t, lo, hi, lets, step)
              | _ -> None)
         | _ -> None)
    | _ -> None

/// Non-additive reassignment of a differentiable name the sweep knows neither as a
/// number nor as an array of known extents is rejected. The others are overwritten as
/// a cell is: `saveOverwritten` kept what the right side reads, and the cotangent is
/// taken, zeroed, and flows into the right side.
let internal checkNoOpaqueOverwrite (fname: string) (names: BodyNames) (stmts: NStmt list) : Result<unit, string> =
    let known (x: string) = names.Scalars.Contains x || (names.Arrays.Contains x && names.Dims.ContainsKey x)
    let rec check ss =
        ss |> iterR (fun s ->
            match s with
            | NAssign (({ Kind = ExprKind.ExprVar x } as lhs), rhs) when names.Diff.Contains x && not (known x) ->
                (match additiveSelf lhs rhs with
                 | Some _ -> Ok ()
                 | None -> err fname $"non-additive reassignment of '{x}' is not differentiable in reverse mode; bind a fresh `let` instead")
            | NFor (_, _, _, body) -> check body
            | NIf b -> b.Arms |> iterR (fun a -> check a.Body)
            | _ -> Ok ())
    check stmts

/// Inside a loop, expressions may not READ accumulators mutated in the same
/// loop UNLESS the accumulator is DECLARED in that same loop body: the
/// adjoint loop replays the whole body, reconstructing loop-local values
/// per iteration, so reads of loop-local accumulators are exact.
/// Accumulators that OUTLIVE the loop have unrecoverable mid-iteration
/// values and stay read-banned. The additive-self lhs occurrence is exempt.
let internal checkLoopDiscipline (fname: string) (ctx: Ctx) (loops: NStmt list) : Result<unit, string> =
    let rec check (ss: NStmt list) (inLoop: bool) (loopAccums: Set<string>) : Result<unit, string> =
        ss |> iterR (fun s ->
            match s with
            | NLet (_, _, value) when inLoop ->
                let mutable bad = None
                walkExpr fname ctx (fun n -> if Set.contains n loopAccums && bad.IsNone then bad <- Some n) false value
                |> Result.bind (fun () ->
                    match bad with
                    | Some n -> err fname $"loop-body let reads accumulator '{n}' mutated in the same loop (mid-iteration values are not recoverable; restructure)"
                    | None -> Ok ())
            | NLet _ -> Ok ()
            | NAssign (lhs, rhs) when inLoop ->
                (match additiveSelf lhs rhs with
                 | Some (_, e) ->
                     let mutable bad = None
                     walkExpr fname ctx (fun n -> if Set.contains n loopAccums && bad.IsNone then bad <- Some n) false e
                     |> Result.bind (fun () ->
                         match bad with
                         | Some n -> err fname $"accumulation reads accumulator '{n}' mutated in the same loop; restructure"
                         | None -> Ok ())
                 | None ->
                     match lhs.Kind with
                     // declared in this very body, which the sweep replays: held to
                     // the order inside it by checkWriteAfterRead
                     | ExprKind.ExprVar a | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar a }, _) when not (Set.contains a loopAccums) ->
                         let mutable bad = None
                         walkExpr fname ctx (fun n -> if Set.contains n loopAccums && bad.IsNone then bad <- Some n) false rhs
                         |> Result.bind (fun () ->
                             match bad with
                             | Some n -> err fname $"a store reads accumulator '{n}' mutated in the same loop (mid-iteration values are not recoverable; restructure)"
                             | None -> Ok ())
                     | ExprKind.ExprVar x ->
                         err fname $"loop-carried reassignment of '{x}' is not additive (`{x} = {x} +/- e`); only additive accumulation is differentiable in loops (v1)"
                     | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar a }, _) ->
                         // plain element write inside a loop: allowed as
                         // construction, but the rhs may not read the
                         // array being written (array recurrence), nor
                         // another name the loop changes from pass to pass
                         let mutable bad = None
                         walkExpr fname ctx (fun n -> if Set.contains n loopAccums && bad <> Some a then bad <- Some n) false rhs
                         |> Result.bind (fun () ->
                             match bad with
                             | Some n when n = a -> err fname $"array recurrence on '{a}' (element write whose rhs reads the same array) is not differentiable (v1)"
                             | Some n -> err fname $"a store reads accumulator '{n}' mutated in the same loop (mid-iteration values are not recoverable; restructure)"
                             | None -> Ok ())
                     | _ -> err fname "unsupported assignment target")
            | NAssign _ -> Ok ()
            // An arm is straight-line code where it stands: in a loop its values are
            // held to what that loop allows.
            | NIf b ->
                let read (e: Expr) =
                    if not inLoop then Ok ()
                    else
                        let mutable bad = None
                        walkExpr fname ctx (fun n -> if Set.contains n loopAccums && bad.IsNone then bad <- Some n) false e
                        |> Result.bind (fun () ->
                            match bad with
                            | Some n -> err fname $"a choice in a loop reads accumulator '{n}' mutated in the same loop (mid-iteration values are not recoverable; restructure)"
                            | None -> Ok ())
                branchExprs b |> iterR read
                |> Result.bind (fun () -> b.Arms |> iterR (fun a -> check a.Body inLoop loopAccums))
            | CarryLoop (_, _, _, _, lets, inc) ->
                // The additive carry: its one element write reads the same
                // buffer at the previous ordinal BY DESIGN (that is the
                // recurrence), and its adjoint is exact in the descending
                // sweep -- so the "array recurrence" refusal below does not
                // apply. The increment and the leading lets are held to the
                // ordinary discipline against every OTHER accumulator.
                let declared = boundNames lets |> Set.ofList
                let accums = Set.difference (assignedNames lets) declared
                let outer = if inLoop then Set.union loopAccums accums else accums
                check lets true outer
                |> Result.bind (fun () ->
                    let mutable bad = None
                    walkExpr fname ctx (fun n -> if Set.contains n outer && bad.IsNone then bad <- Some n) false inc
                    |> Result.bind (fun () ->
                        match bad with
                        | Some n -> err fname $"accumulation reads accumulator '{n}' mutated in the same loop; restructure"
                        | None -> Ok ()))
            | NFor (_, _, _, body) ->
                // loop-local declarations are replay-reconstructed --
                // exclude them from the read ban
                let declared = boundNames body |> Set.ofList
                let accums = Set.difference (assignedNames body) declared
                check body true (if inLoop then Set.union loopAccums accums else accums))
    check loops false Set.empty

