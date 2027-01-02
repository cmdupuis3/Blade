// The inline-forms lifting pass: classification predicates (isInlineForm
// and friends), the liftChild family, liftExpr, and the module driver.
module Blade.IRLift

open Blade.Types
open Blade.IR

/// Predicate: is this an inline form that needs lifting when in a non-blessed
/// position? Excludes IRReduce (its own codegen handles inline forms via
/// IIFE; the array argument is what gets lifted, not reduce itself).
/// Includes IRReduceCompute (statement-shaped, no expression/IIFE rendering,
/// only emittable at a let-binding); IRCompute(IRApplyCombinator ...) (only
/// correct as a statement-form loop nest at a let-RHS -- the bare unwrapped
/// IRApplyCombinator is NOT lifted, being genuinely deferred with no
/// materialized value); IRMatmul (an intrinsic node from the math package's
/// in-place elaborator, so it reaches ordinary expression positions and must
/// be hoisted to materialize its pool); IRGram, IRStack and IRJoin, which a
/// program may write wherever an array is wanted (`g(gram(a, b), b)`); IREigh
/// (same elaborator, two pools plus the naming tuple); and IRSolve (same
/// elaborator, one fresh rank-1 pool plus its LU scratch).
let isInlineForm (e: IRExpr) : bool =
    match e with
    | IRMask _ | IRFiltered _ | IRSort _ | IRIntersect _ | IRUnion _ | IRUnique _
    | IRGroupBy _ | IRGroupKeys _ | IRGroupBucket _ | IRGroupSizes _ | IRSegments _ | IRSegmentsGrid _ | IRUngroup _ | IRUngroupRows _ | IRUngroupGrid _ | IRTranspose _ | IRSubset _ | IRDecompact _ | IRArrayNegate _ | IRArrayConjugate _
    | IRReduceCompute _ | IRGram _ | IRMatmul _ | IRGramApply _ | IREigh _ | IRSolve _ | IRLu _ | IRLuSolve _
    | IRStack _ | IRJoin _ -> true
    | IRCompute (IRApplyCombinator _) -> true
    // Every other node: classified, not defaulted (P3-12) -- a new IRExpr
    // variant must be placed here or above, never fall through a wildcard.
    | IRLit _ | IRVar _ | IRParam _ | IRBinOp _ | IRUnaryOp _ | IRArrayLit _ | IRIndex _
    | IRCurry _ | IRAppAt _ | IRTuple _ | IRComplex _ | IRFma _ | IRRandAt _ | IRTupleProj _
    | IRTupleCons _ | IRTupleDecons _ | IRFieldAccess _ | IRStructLit _ | IRIf _ | IRMatch _
    | IRLet _ | IRMethodFor _ | IRObjectFor _ | IRApplyCombinator _ | IRComposeApply _
    | IRBind _ | IRParallel _ | IRFusion _ | IRChoice _ | IRFallback _ | IRArrayProduct _
    | IRComposeObj _ | IRComposeMeth _ | IRCompose _ | IRFunctorMap _ | IRPure _ | IRCompute _
    | IRReynolds _ | IRGuard _ | IRSequence _ | IRReplicate _ | IRContains _ | IRDisplayEmit _
    | IRDisplayJson _ | IRDisplayNum _ | IRDisplayStr _ | IRReduce _ | IRProdSum _ | IRZip _
    | IRAlign _ | IRReverse _ | IRShift _ | IRDiag _
    | IRRange _ | IRVirtualReverse _ | IRHaloUnhash _ | IRArity _ | IRNth
    | IRZero _ | IRUnseededSeed _ | IRNonEmptySeed _ | IRUninit _ | IRRank _ | IRPolyIndex _ | IRPolyTail _ | IRExtent _ | IRRaggedLookup _
    | IRCompoundMask _ | IRCompoundProject _ | IRSparseKeys _ | IROrbitClass _ | IROpaqueExtent
    | IRAssignAt _ | IRForRange _ | IRBeginPoolScope _ | IRReleasePools _ | IRConstraintCheck _ | IRBreakIf _ | IRReplayRow _ -> false

/// Nodes whose ONLY emitter is `genBinding` -- they declare an extents table,
/// call `allocate<>`, and run a fill nest, which is a STATEMENT SEQUENCE.
/// `exprToCppCore` has no rendering for any of them: it answers either the
/// unhandled-node sentinel (BL7001) or a hand-written refusal (BL7004 for
/// `<|:>`). So wherever one of these lands in an expression position -- a
/// function-body `let`, a function RETURN, or a loop form's `Arrays` slot --
/// the only correct move is to bind it to a name and let `genBinding` emit it.
///
/// This is the single predicate behind all three of those routings. It lives
/// in IR.fs rather than beside CodeGen's `isMaterializedFreshArray` (where the
/// emitter-side neighbours are) for one hard reason: `liftExpr` below consumes
/// it, and IR.fs precedes CodeGen.fs in Blade.fsproj's compile order. One
/// definition read by both sides beats two that can drift apart.
///
/// Deliberate EXCLUSIONS, each of which would be a behavior change rather than
/// a gap closure:
///   * IRReduce / IRReduceCompute -- statement-shaped, but both already own
///     dedicated arms at every site this predicate feeds, and those arms do
///     more than bind-and-emit (the array-valued/scalar split for IRReduce,
///     `nestedTupleReturn` for the fused join). A catch-all that ran first
///     would silently drop that work.
///   * IRApplyCombinator / IRComposeApply -- DEFERRED forms with no name behind
///     them until a forcing site runs; they have their own arms for exactly
///     that reason.
///   * every view/projection form -- they render inline correctly today.
let isStatementShaped (e: IRExpr) : bool =
    match e with
    // Data-dependent cardinality forms.
    | IRMask _ | IRFiltered _ | IRSort _ | IRUnique _ | IRIntersect _ | IRUnion _ -> true
    // Shape-changing / contraction forms.
    | IRTranspose _ | IRDecompact _ | IRStack _ | IRJoin _ | IRSubset _
    | IRGram _ | IRGramApply _ | IRMatmul _ | IREigh _ | IRSolve _ | IRLu _ | IRLuSolve _ -> true
    // Whole-array eager unary forms.
    | IRArrayNegate _ | IRArrayConjugate _ -> true
    // Grouping: the `group_keys` CSR tables and the two accessors that read
    // them back out. All four hang a name-suffix ABI off the binding's name.
    | IRGroupKeys _ | IRGroupBy _ | IRGroupBucket _ | IRGroupSizes _ | IRSegments _ | IRSegmentsGrid _ | IRUngroup _ | IRUngroupRows _ | IRUngroupGrid _ -> true
    // Array literals: extents table + allocate + per-element init.
    | IRArrayLit _ -> true
    // The unfilled let-rec buffer: extents table + allocate, nothing else.
    | IRUninit _ -> true
    // The DEFERRING family. `genBinding` answers these with a comment and a
    // DeferredComputations entry rather than code, so binding one of them
    // BARE registers a name with no declaration behind it. They must be
    // routed in their FORCED spelling -- see `forceDeferringForm`.
    | IRChoice _ | IRFallback _ | IRGuard _ | IRSequence _ -> true
    // Every other node: classified, not defaulted (P3-12) -- a new IRExpr
    // variant must be placed here or above, never fall through a wildcard.
    | IRLit _ | IRVar _ | IRParam _ | IRBinOp _ | IRUnaryOp _ | IRIndex _
    | IRCurry _ | IRAppAt _ | IRTuple _ | IRComplex _ | IRFma _ | IRRandAt _ | IRTupleProj _ | IRTupleCons _
    | IRTupleDecons _ | IRFieldAccess _ | IRStructLit _ | IRIf _ | IRMatch _ | IRLet _
    | IRMethodFor _ | IRObjectFor _ | IRApplyCombinator _ | IRComposeApply _ | IRBind _
    | IRParallel _ | IRFusion _ | IRArrayProduct _ | IRComposeObj _ | IRComposeMeth _
    | IRCompose _ | IRFunctorMap _ | IRPure _ | IRCompute _ | IRReynolds _ | IRReplicate _
    | IRContains _ | IRDisplayEmit _ | IRDisplayJson _ | IRDisplayNum _ | IRDisplayStr _
    | IRReduce _ | IRReduceCompute _ | IRProdSum _ | IRZip _ | IRAlign _ | IRReverse _
    | IRShift _ | IRDiag _ | IRRange _ | IRVirtualReverse _ | IRHaloUnhash _
    | IRArity _ | IRNth | IRZero _ | IRUnseededSeed _ | IRNonEmptySeed _ | IRRank _ | IRPolyIndex _ | IRPolyTail _ | IRExtent _
    | IRRaggedLookup _ | IRCompoundMask _ | IRCompoundProject _ | IRSparseKeys _
    | IROrbitClass _ | IROpaqueExtent | IRAssignAt _ | IRForRange _ | IRBeginPoolScope _ | IRReleasePools _ | IRConstraintCheck _
    | IRBreakIf _ | IRReplayRow _ -> false

/// The four forms whose emission `genBinding` DEFERS: it records the value in
/// `DeferredComputations` and emits only a `// <deferred ...>` comment, leaving
/// materialization to a later `|> compute` that reaches `genComputeBinding`.
///
/// A function body and a loop form's `Arrays` slot both LACK such a forcing
/// site -- the callee is the last scope that can force (a caller receives a
/// VALUE, never a lazy combinator), and a loop nest subscripts its operand by
/// name in the very statement it is built into. Binding one of these bare in
/// either position therefore reproduces exactly the `'__v27' was not declared`
/// failure that `genFuncBodyScoped`'s IRApplyCombinator arm now raises a loud
/// invariant about.
///
/// So we hoist the FORCED shape. This is also what keeps the hoist free of the
/// extents-ALIASING hazard: `isFreshPoolForm` documents that these four BORROW
/// an operand's `.extents` pointer, and a bare hoist would put a second
/// borrowing wrapper into a deterministic-dealloc frame that already plans to
/// free the lender. `IRCompute` routes to the materializing emitter instead,
/// which builds a real pool -- and, since this change, its own extents table.
///
/// `isDeferringForm` is the MEMBERSHIP test and `forceDeferringForm` the
/// transform. They are split because not every consumer wants the transform:
/// genBinding's `|> compute` peel has to SUBTRACT this family from
/// `isStatementShaped` (forcing them there would route them back to the emitter
/// that defers, making the compute a no-op), and subtracting a set is only
/// honest if it names the same set.
let isDeferringForm (e: IRExpr) : bool =
    match e with
    | IRChoice _ | IRFallback _ | IRGuard _ | IRSequence _ -> true
    // Every other node: classified, not defaulted (P3-12) -- a new IRExpr
    // variant must be placed here or above, never fall through a wildcard.
    | IRLit _ | IRVar _ | IRParam _ | IRBinOp _ | IRUnaryOp _ | IRArrayLit _ | IRIndex _
    | IRCurry _ | IRAppAt _ | IRTuple _ | IRComplex _ | IRFma _ | IRRandAt _ | IRTupleProj _
    | IRTupleCons _ | IRTupleDecons _ | IRFieldAccess _ | IRStructLit _ | IRIf _ | IRMatch _
    | IRLet _ | IRMethodFor _ | IRObjectFor _ | IRApplyCombinator _ | IRComposeApply _
    | IRBind _ | IRParallel _ | IRFusion _ | IRArrayProduct _ | IRComposeObj _ | IRComposeMeth _
    | IRCompose _ | IRFunctorMap _ | IRPure _ | IRCompute _ | IRReynolds _ | IRReplicate _
    | IRMask _ | IRFiltered _ | IRIntersect _ | IRUnion _ | IRUnique _ | IRContains _ | IRDisplayEmit _
    | IRDisplayJson _ | IRDisplayNum _ | IRDisplayStr _ | IRGroupBy _ | IRGroupKeys _
    | IRGroupBucket _ | IRSegments _ | IRSegmentsGrid _ | IRUngroupGrid _ | IRUngroupRows _
    | IRUngroup _ | IRGroupSizes _ | IRSort _ | IRReduce _ | IRReduceCompute _ | IRProdSum _
    | IRZip _ | IRAlign _ | IRStack _ | IRTranspose _ | IRDecompact _ | IRGram _ | IRGramApply _
    | IRMatmul _ | IREigh _ | IRSolve _ | IRLu _ | IRLuSolve _ | IRArrayNegate _
    | IRArrayConjugate _ | IRReverse _ | IRShift _ | IRDiag _ | IRJoin _ | IRSubset _
    | IRRange _ | IRVirtualReverse _ | IRHaloUnhash _ | IRArity _ | IRNth | IRZero _ | IRUnseededSeed _ | IRNonEmptySeed _ | IRUninit _ | IRRank _
    | IRPolyIndex _ | IRPolyTail _ | IRExtent _ | IRRaggedLookup _ | IRCompoundMask _
    | IRCompoundProject _ | IRSparseKeys _ | IROrbitClass _ | IROpaqueExtent | IRAssignAt _
    | IRForRange _ | IRBeginPoolScope _ | IRReleasePools _ | IRConstraintCheck _ | IRBreakIf _ | IRReplayRow _ -> false

let forceDeferringForm (e: IRExpr) : IRExpr =
    if isDeferringForm e then IRCompute e else e

/// The CSR-TABLE grouping members of `isStatementShaped`: `group_keys` and the
/// `group_by` that reads it. Named for the same reason as `isDeferringForm` --
/// the one consumer that must subtract them (genBinding's `|> compute` peel,
/// where a grouping is not a spelling the surface produces and genComputeBinding
/// has no arm to fall back on) should say which set it is subtracting rather
/// than re-listing constructors.
///
/// The two ACCESSORS -- IRGroupBucket / IRGroupSizes -- are deliberately NOT
/// here. They materialize an ordinary array and peel like any other eager form.
let isGroupTableForm (e: IRExpr) : bool =
    match e with
    | IRGroupKeys _ | IRGroupBy _ | IRSegments _ | IRSegmentsGrid _ -> true
    // Every other node: classified, not defaulted (P3-12) -- a new IRExpr
    // variant must be placed here or above, never fall through a wildcard.
    | IRLit _ | IRVar _ | IRParam _ | IRBinOp _ | IRUnaryOp _ | IRArrayLit _ | IRIndex _
    | IRCurry _ | IRAppAt _ | IRTuple _ | IRComplex _ | IRFma _ | IRRandAt _ | IRTupleProj _
    | IRTupleCons _ | IRTupleDecons _ | IRFieldAccess _ | IRStructLit _ | IRIf _ | IRMatch _
    | IRLet _ | IRMethodFor _ | IRObjectFor _ | IRApplyCombinator _ | IRComposeApply _
    | IRBind _ | IRParallel _ | IRFusion _ | IRChoice _ | IRFallback _ | IRArrayProduct _
    | IRComposeObj _ | IRComposeMeth _ | IRCompose _ | IRFunctorMap _ | IRPure _ | IRCompute _
    | IRReynolds _ | IRGuard _ | IRSequence _ | IRReplicate _ | IRMask _ | IRFiltered _ | IRIntersect _
    | IRUnion _ | IRUnique _ | IRContains _ | IRDisplayEmit _ | IRDisplayJson _ | IRDisplayNum _
    | IRDisplayStr _ | IRGroupBucket _ | IRUngroupGrid _ | IRUngroupRows _ | IRUngroup _
    | IRGroupSizes _ | IRSort _ | IRReduce _ | IRReduceCompute _ | IRProdSum _ | IRZip _
    | IRAlign _ | IRStack _ | IRTranspose _ | IRDecompact _ | IRGram _ | IRGramApply _
    | IRMatmul _ | IREigh _ | IRSolve _ | IRLu _ | IRLuSolve _ | IRArrayNegate _
    | IRArrayConjugate _ | IRReverse _ | IRShift _ | IRDiag _ | IRJoin _ | IRSubset _
    | IRRange _ | IRVirtualReverse _ | IRHaloUnhash _ | IRArity _ | IRNth | IRZero _ | IRUnseededSeed _ | IRNonEmptySeed _ | IRUninit _ | IRRank _
    | IRPolyIndex _ | IRPolyTail _ | IRExtent _ | IRRaggedLookup _ | IRCompoundMask _
    | IRCompoundProject _ | IRSparseKeys _ | IROrbitClass _ | IROpaqueExtent | IRAssignAt _
    | IRForRange _ | IRBeginPoolScope _ | IRReleasePools _ | IRConstraintCheck _ | IRBreakIf _ | IRReplayRow _ -> false

/// Is `e` an EAGER operation that builds one array of its own (`sort`,
/// `transpose`, `subset`, `gram`, ...)? A statement computes it, and no C++
/// expression renders one. Not an array literal, whose rows its own emitter
/// walks, and not a deferring form, which is no value until it is forced.
let isEagerArrayForm (e: IRExpr) : bool =
    isStatementShaped e && not (isDeferringForm e) && not (isGroupTableForm e) && not e.IsIRArrayLit
    && (match typeOf e with ArrayElem _ -> true | _ -> false)

/// Is `e` a `<$>` STAGE OVER AN ARRAY, bare or under `|> compute` (gap G339)?
/// `f <$> c` over an array-valued computation c is an array of c's shape, but
/// `typeOf` answers the stage's own return type, a scalar, so the question is
/// asked of the computation the stages stand on. A stage over a scalar, and
/// the per-cell envelope the back ends build around a Reynolds sum
/// (IR.composeFunctorWrappers), answer false.
let isArrayStage (e: IRExpr) : bool =
    // WALKER: spine -- the computation under a stack of stages, through compute / guard / choice / fallback; default = the node's own type, safe because every other form's typeOf is the type of its cells
    let rec overArray (c: IRExpr) =
        match c with
        | IRCompute x | IRFunctorMap (_, x) | IRGuard (_, x) | IRChoice (x, _) | IRFallback (_, x) -> overArray x
        | x -> (match stripUnits (typeOf x) with ArrayElem _ -> true | _ -> false)
    match e with
    | IRFunctorMap (_, c) | IRCompute (IRFunctorMap (_, c)) -> overArray c
    | _ -> false

/// The `<$>` stage over an array written in place at `e`, bare or computed, and
/// the ARRAY type of its value (gap G590): the shape of the computation it
/// stands on, with the stage's own result as the cell. `typeOf` answers the
/// cell alone, so a slot that binds such an operand takes the type from here
/// (CodeGenBinding.stagedArrayType is the emitter's twin). None when the stage's
/// result is no closed cell type (isClosedCellType): the operand is left as it
/// was.
let arrayStageInPlace (e: IRExpr) : (IRExpr * IRType) option =
    // WALKER: spine -- the array type under a stack of stages, through compute / guard / choice / fallback (isArrayStage's spine); default = the node's own type, None when it is no array, safe because the operand is then left in place
    let rec arrayOf (c: IRExpr) : IRType option =
        match c with
        | IRCompute x | IRGuard (_, x) | IRChoice (x, _) | IRFallback (_, x) -> arrayOf x
        | IRFunctorMap (f, x) ->
            match arrayOf x, stageCellType f with
            | Some (ArrayElem arr), Some t when isClosedCellType t ->
                Some (mkArrayLike { arr with ElemType = t })
            | _ -> None
        | x -> (match stripUnits (typeOf x) with ArrayElem _ as t -> Some t | _ -> None)
    // strips IRCompute wrappers; default = the node itself, judged by the match below
    let rec strip (x: IRExpr) = match x with IRCompute i -> strip i | x -> x
    match strip e with
    | IRFunctorMap _ as w when isArrayStage w -> arrayOf w |> Option.map (fun ty -> (w, ty))
    | _ -> None

/// The type of the name an operand of a loop form, or of a linear-algebra call,
/// is bound to: `typeOf` answers a `<$>` stage's CELL, which for a tuple-valued
/// stage is a tuple, so a stage's is the array of its cells (gap G672).
let private boundOperandType (e: IRExpr) : IRType =
    match arrayStageInPlace e with
    | Some (_, ty) -> ty
    | None -> typeOf e

/// `isStatementShaped` through an explicit `|> compute`. The user's own force
/// is the SAME routing problem, not a different one: `sequence(a, b) |> compute`
/// as a body let arrives as `IRCompute(IRSequence ...)`, which matches neither
/// the bare-node arms nor `IRCompute(IRApplyCombinator)`, so it fell to the
/// default arm's inline rendering and the IRSequence sentinel -- the identical
/// BL7001 the unwrapped spelling raised. The wrapper is passed THROUGH to
/// `genBinding` rather than peeled here: `genComputeBinding` is where the
/// deferring family's materializing emitters live, and genBinding's own
/// eager-peel arm handles the rest.
let isStatementShapedValue (e: IRExpr) : bool =
    match e with
    | IRCompute inner -> isStatementShaped inner
    | _ -> isStatementShaped e

/// Is `e` an ARRAY-valued guard, choice or fallback (gaps G331, G592)? A guard is
/// its body's cells or zeros of its body's shape and a choice decides cell by
/// cell, so no C++ expression renders one: `(p ? A : 0.0)` has no type, and
/// `A != 0 ? A : B` over whole arrays compares A's pointer and answers A, its
/// zero cells included. It has to be computed into a name.
let isArrayWrapper (e: IRExpr) : bool =
    match e with
    | IRGuard _ | IRChoice _ | IRFallback _ -> (match stripUnits (typeOf e) with ArrayElem _ -> true | _ -> false)
    | _ -> false

/// Does `e` hold an array that only a STATEMENT can compute where no C++
/// expression has room for one (gaps G331, G590, G592): an array guard or choice,
/// or a `<$>` stage over an array bound by a let the lift left in place, or a map a let
/// computes (`if p then { let m = 2.0 * x |> compute; m(0) } else 0.0`, gap G1482)? Asked of
/// the arms of a conditional, whose lets stay inside them.
let armNeedsStatements (e: IRExpr) : bool =
    let computesMap (v: IRExpr) =
        match v with
        | IRCompute (IRApplyCombinator _ | IRComposeApply _) | IRApplyCombinator _ | IRComposeApply _ -> true
        | _ -> false
    e |> existsIRExpr (fun n ->
        match n with
        | IRLet (_, v, _) -> computesMap v || (arrayStageInPlace v).IsSome
        | _ -> isArrayWrapper n)

/// The array-valued guard, choice, fallback or sequence written in place at
/// `e`, bare or under `|> compute`: the operand a by-name slot has to bind.
let arrayWrapperInPlace (e: IRExpr) : IRExpr option =
    // WALKER: spine -- peels IRCompute wrappers; default = the node itself, safe because it is then judged by its own form and type
    let rec strip (x: IRExpr) =
        match x with
        | IRCompute i -> strip i
        | i -> i
    let w = strip e
    if isDeferringForm w && (match stripUnits (typeOf w) with ArrayElem _ -> true | _ -> false) then Some w
    else None

/// The inline forms a loop form's `Arrays` slot AUTO-MATERIALIZES on the
/// codegen side. They are the blessed positions `liftExpr`'s header comment
/// refers to, and hoisting one would route it away from a path that already
/// works -- so they are subtracted from the `isStatementShaped` lift below.
/// The list is exactly what CodeGen's auto-materialize arm knows; anything
/// else in that slot falls through to an undeclared `arr<i>`.
let isArraysSlotAutoMaterialized (e: IRExpr) : bool =
    match e with
    | IRMask _ | IRIntersect _ | IRUnion _ | IRUnique _ -> true
    // Every other node: classified, not defaulted (P3-12) -- a new IRExpr
    // variant must be placed here or above, never fall through a wildcard.
    | IRLit _ | IRVar _ | IRParam _ | IRBinOp _ | IRUnaryOp _ | IRArrayLit _ | IRIndex _
    | IRCurry _ | IRAppAt _ | IRTuple _ | IRComplex _ | IRFma _ | IRRandAt _ | IRTupleProj _
    | IRTupleCons _ | IRTupleDecons _ | IRFieldAccess _ | IRStructLit _ | IRIf _ | IRMatch _
    | IRLet _ | IRMethodFor _ | IRObjectFor _ | IRApplyCombinator _ | IRComposeApply _
    | IRBind _ | IRParallel _ | IRFusion _ | IRChoice _ | IRFallback _ | IRArrayProduct _
    | IRComposeObj _ | IRComposeMeth _ | IRCompose _ | IRFunctorMap _ | IRPure _ | IRCompute _
    | IRReynolds _ | IRGuard _ | IRSequence _ | IRReplicate _ | IRContains _ | IRDisplayEmit _
    | IRDisplayJson _ | IRDisplayNum _ | IRDisplayStr _ | IRGroupBy _ | IRGroupKeys _
    | IRGroupBucket _ | IRSegments _ | IRSegmentsGrid _ | IRUngroupGrid _ | IRUngroupRows _
    | IRUngroup _ | IRGroupSizes _ | IRSort _ | IRReduce _ | IRReduceCompute _ | IRProdSum _
    | IRZip _ | IRAlign _ | IRStack _ | IRTranspose _ | IRDecompact _ | IRGram _ | IRGramApply _
    | IRMatmul _ | IREigh _ | IRSolve _ | IRLu _ | IRLuSolve _ | IRArrayNegate _
    | IRArrayConjugate _ | IRReverse _ | IRShift _ | IRDiag _ | IRJoin _ | IRSubset _
    | IRRange _ | IRVirtualReverse _ | IRHaloUnhash _ | IRArity _ | IRNth | IRZero _ | IRUnseededSeed _ | IRNonEmptySeed _ | IRUninit _ | IRFiltered _ | IRRank _
    | IRPolyIndex _ | IRPolyTail _ | IRExtent _ | IRRaggedLookup _ | IRCompoundMask _
    | IRCompoundProject _ | IRSparseKeys _ | IROrbitClass _ | IROpaqueExtent | IRAssignAt _
    | IRForRange _ | IRBeginPoolScope _ | IRReleasePools _ | IRConstraintCheck _ | IRBreakIf _ | IRReplayRow _ -> false

/// The `Arrays`-slot half of `isStatementShaped`: statement-shaped, NOT already
/// auto-materialized there, and genuinely ARRAY-TYPED.
///
/// The type test is the same guard `isNestedLoopComputeArg` applies, and it is
/// load-bearing in one direction only -- it can never suppress a real hoist,
/// because a loop form's `Arrays` slot holds arrays by construction. What it
/// prevents is a hoist that would be actively harmful if the slot ever did hold
/// something else: minting a let for an `IRGroupKeys` would put a `gk` outside
/// the whitelist of blessed positions BL3017 enforces, turning a program that
/// compiled into one that is refused. IREigh is the same story from the other
/// side (tuple-typed, so no surface spelling reaches this slot). Keeping the
/// test here means neither has to be special-cased out of `isStatementShaped`,
/// where both belong for the function-body and RETURN routings.
let isStatementShapedArraysArg (e: IRExpr) : bool =
    isStatementShaped e
    && not (isArraysSlotAutoMaterialized e)
    && (match typeOf e with ArrayElem _ -> true | _ -> false)

/// A loop-form array operand (in a method_for / apply-combinator / compose-apply
/// `Arrays` list) that is itself a forced or inline elementwise computation --
/// e.g. the left input `A * B` of a chained positional op `A * B * C`, which
/// lowers to `IRCompute(IRApplyCombinator ...)`. Unlike the blessed inline forms
/// (mask/intersect/union/unique), these have NO codegen-side auto-materialize
/// path, so the loop-nest builder names them `arr0` and reads an array it never
/// declared (`error: 'arr0' was not declared in this scope`). They must be
/// hoisted to their own let-RHS so codegen materializes each into a real temp
/// before the outer loop consumes it -- exactly as writing the intermediate
/// `let` by hand would. Deliberately narrow: it does NOT list the blessed inline
/// forms, so their existing auto-materialize path stays untouched.
///
/// Array-typed APPLICATION and partial-INDEX operands are included for the same
/// reason -- `f(x) + g(x)` (both operands calls) and `m(0) + m(1)` (both operands
/// row views) equally leave the nest with no named array to read. A call operand
/// must also be evaluated exactly once rather than re-invoked per element. This
/// mirrors the `materialize` helper in `lowerArrayBinOpsModule`, which covers the
/// raw-`IRBinOp` half of the same problem. Fully-indexed reads are scalar, so
/// they fail the array-type test and stay inline.
let internal isNestedLoopComputeArg (e: IRExpr) : bool =
    let isArrayTyped () =
        match typeOf e with
        | ArrayElem _ -> true
        | _ -> false
    match e with
    | IRCompute _ -> true
    | IRAppAt (IRObjectFor _, _, _, _) -> true
    | IRAppAt _ | IRIndex _ -> isArrayTyped ()
    // `m.matmul(A, B) * 2.0` puts a matmul directly in a loop form's Arrays
    // list. As an intrinsic node -- not a synthesized function-call IRApp,
    // which the line above already hoists -- it needs its own entry or the
    // nest reads an `arr<i>` it never declared.
    | IRMatmul _ -> true
    // `m.solve(A, b) * 2.0` is the same shape as the matmul line above, and
    // ARRAY-typed (unlike eigh), so it genuinely can occupy an `Arrays` slot.
    | IRSolve _ -> true
    // `gram(A, B) * 2.0` -- the same shape again. IRGram allocates one fresh pool
    // with its own extents table, so it hoists exactly like IRMatmul beside it.
    | IRGram _ -> true
    // `gram_apply(A, B, x)` is array-typed (rank 1) and allocates its own
    // pools, so it hoists like the two above.
    | IRGramApply _ -> true
    // `lu_solve(...)` likewise (array-typed rank 1); `lu` is tuple-typed and
    // absent for IREigh's reason.
    | IRLuSolve _ -> true
    // IREigh is deliberately ABSENT, and its absence is a decision rather than
    // an omission: an eigh node is TUPLE-typed, and a loop form's `Arrays` slot
    // holds arrays. There is no surface spelling that puts a tuple where the
    // nest expects an array -- the destructured `Q` / `LAM` are what reach a
    // loop, and those are ordinary IRVars by then. Adding an arm here would be
    // a dead branch that reads as if it guarded something.
    // Every other node: classified, not defaulted (P3-12) -- a new IRExpr
    // variant must be placed here or above, never fall through a wildcard.
    | IRLit _ | IRVar _ | IRParam _ | IRBinOp _ | IRUnaryOp _ | IRArrayLit _
    | IRCurry _ | IRTuple _ | IRComplex _ | IRFma _ | IRRandAt _ | IRTupleProj _ | IRTupleCons _
    | IRTupleDecons _ | IRFieldAccess _ | IRStructLit _ | IRIf _ | IRMatch _ | IRLet _
    | IRMethodFor _ | IRObjectFor _ | IRApplyCombinator _ | IRComposeApply _ | IRBind _
    | IRParallel _ | IRFusion _ | IRChoice _ | IRFallback _ | IRArrayProduct _ | IRComposeObj _
    | IRComposeMeth _ | IRCompose _ | IRFunctorMap _ | IRPure _ | IRReynolds _ | IRGuard _
    | IRSequence _ | IRReplicate _ | IRMask _ | IRFiltered _ | IRIntersect _ | IRUnion _ | IRUnique _
    | IRContains _ | IRDisplayEmit _ | IRDisplayJson _ | IRDisplayNum _ | IRDisplayStr _
    | IRGroupBy _ | IRGroupKeys _ | IRGroupBucket _ | IRSegments _ | IRSegmentsGrid _
    | IRUngroupGrid _ | IRUngroupRows _ | IRUngroup _ | IRGroupSizes _ | IRSort _ | IRReduce _
    | IRReduceCompute _ | IRProdSum _ | IRZip _ | IRAlign _ | IRStack _ | IRTranspose _
    | IRDecompact _ | IREigh _ | IRLu _ | IRArrayNegate _ | IRArrayConjugate _ | IRReverse _
    | IRShift _ | IRDiag _ | IRJoin _ | IRSubset _ | IRRange _ | IRVirtualReverse _
    | IRHaloUnhash _ | IRArity _ | IRNth | IRZero _ | IRUnseededSeed _ | IRNonEmptySeed _ | IRUninit _ | IRRank _ | IRPolyIndex _ | IRPolyTail _
    | IRExtent _ | IRRaggedLookup _ | IRCompoundMask _ | IRCompoundProject _ | IRSparseKeys _
    | IROrbitClass _ | IROpaqueExtent | IRAssignAt _ | IRForRange _ | IRBeginPoolScope _ | IRReleasePools _ | IRConstraintCheck _
    | IRBreakIf _ | IRReplayRow _ -> false

/// An INLINE array literal sitting directly in a loop form's `Arrays` list --
/// e.g. the right operand of `yr - [2.0, -14.0]`. Same gap as
/// `isNestedLoopComputeArg`: the blessed-position exemption assumes codegen's
/// auto-materialize covers the slot, but that arm only knows the inline
/// mask/intersect/union/unique forms. An IRArrayLit falls through to the
/// `arr<i>` placeholder and the nest peels an identifier that was never
/// declared. Hoisting it to its own let-RHS routes it through the ordinary
/// array-literal emission, exactly as let-binding it by hand would.
let internal isInlineArrayLitArg (e: IRExpr) : bool = e.IsIRArrayLit

/// An ARRAY-VALUED SELECT sitting directly in a loop form's `Arrays` list --
/// the third instance of the same gap as `isInlineArrayLitArg`. A recursive
/// array's out-of-prefix lag read desugars to exactly this shape: TypeCheck's
/// `rewritePrefixReads` hoists the clamped row read into a `__lag<k>_` binding
/// and leaves the bounds SELECT inline (`if n - 3 >= 0 then __lag0_m else
/// __zs0_m`), so an elementwise use like `0.5 * prefix(n - 3)` puts the whole
/// `if` in a loop form's array slot. Codegen's auto-materialize knows only the
/// blessed mask/intersect/union/unique forms, so the select fell through to the
/// `arr<i>` placeholder and the nest peeled an identifier it never declared.
///
/// Hoisting the select to its own let-RHS is what routing the same expression
/// through a helper function (`method_for(zip(...)) <@> ... |> compute`) already
/// does. It is only half the fix: the binding this mints must also be DECLARED
/// as an `Array<T, N>` rather than a raw `promote<>::type` pointer, which is
/// CodeGen's `producesWrapperOf` IRIf and IRMatch arms. Changing one without the
/// other trades the undeclared `arr<i>` for a pointer with no `.extents`.
///
/// A `match` over arrays is the same select (gap G1073).
///
/// Scalar selects are untouched -- they render inline as an ordinary ternary
/// and never occupy an array slot.
let internal isArrayValuedSelect (e: IRExpr) : bool =
    match e with
    | IRIf _ | IRMatch _ ->
        match typeOf e with
        | ArrayElem _ -> true
        | _ -> false
    // Every other node: classified, not defaulted (P3-12) -- a new IRExpr
    // variant must be placed here or above, never fall through a wildcard.
    | IRLit _ | IRVar _ | IRParam _ | IRBinOp _ | IRUnaryOp _ | IRArrayLit _ | IRIndex _
    | IRCurry _ | IRAppAt _ | IRTuple _ | IRComplex _ | IRFma _ | IRRandAt _ | IRTupleProj _
    | IRTupleCons _ | IRTupleDecons _ | IRFieldAccess _ | IRStructLit _ | IRLet _
    | IRMethodFor _ | IRObjectFor _ | IRApplyCombinator _ | IRComposeApply _ | IRBind _
    | IRParallel _ | IRFusion _ | IRChoice _ | IRFallback _ | IRArrayProduct _ | IRComposeObj _
    | IRComposeMeth _ | IRCompose _ | IRFunctorMap _ | IRPure _ | IRCompute _ | IRReynolds _
    | IRGuard _ | IRSequence _ | IRReplicate _ | IRMask _ | IRFiltered _ | IRIntersect _ | IRUnion _
    | IRUnique _ | IRContains _ | IRDisplayEmit _ | IRDisplayJson _ | IRDisplayNum _
    | IRDisplayStr _ | IRGroupBy _ | IRGroupKeys _ | IRGroupBucket _ | IRSegments _
    | IRSegmentsGrid _ | IRUngroupGrid _ | IRUngroupRows _ | IRUngroup _ | IRGroupSizes _
    | IRSort _ | IRReduce _ | IRReduceCompute _ | IRProdSum _ | IRZip _ | IRAlign _ | IRStack _
    | IRTranspose _ | IRDecompact _ | IRGram _ | IRGramApply _ | IRMatmul _ | IREigh _
    | IRSolve _ | IRLu _ | IRLuSolve _ | IRArrayNegate _ | IRArrayConjugate _ | IRReverse _
    | IRShift _ | IRDiag _ | IRJoin _ | IRSubset _ | IRRange _ | IRVirtualReverse _
    | IRHaloUnhash _ | IRArity _ | IRNth | IRZero _ | IRUnseededSeed _ | IRNonEmptySeed _ | IRUninit _ | IRRank _ | IRPolyIndex _ | IRPolyTail _
    | IRExtent _ | IRRaggedLookup _ | IRCompoundMask _ | IRCompoundProject _ | IRSparseKeys _
    | IROrbitClass _ | IROpaqueExtent | IRAssignAt _ | IRForRange _ | IRBeginPoolScope _ | IRReleasePools _ | IRConstraintCheck _
    | IRBreakIf _ | IRReplayRow _ -> false

/// Does such a select have a call for an arm? What it yields is then an array somebody
/// has to own on that arm (gap G1107).
let private choosesACall (e: IRExpr) : bool =
    // WALKER: spine -- the arms under ifs, matches and blocks; default false = "an arm that makes no array of a call"
    let rec arm (e: IRExpr) =
        match e with
        | IRIf (_, a, b) -> arm a || arm b
        | IRMatch (_, cases) -> cases |> List.exists (fun c -> arm c.Body)
        | IRLet (_, _, rest) -> arm rest
        | IRApp (f, _, _) -> not f.IsIRObjectFor
        | _ -> false
    isArrayValuedSelect e && arm e

/// A LOOP FORM sitting directly in another loop form's `Arrays` list -- the
/// fourth instance of the same gap as `isArrayValuedSelect`. A CHAINED MAP
/// (`(A <@> f) <@> g`, the pipeline shape) lowers to exactly this: the inner
/// `<@>` is an apply-combinator occupying the outer one's array slot. Codegen's
/// auto-materialize knows only the blessed mask/intersect/union/unique forms, so
/// the inner map fell through to the `arr<i>` placeholder -- the outer nest then
/// read `arr0` for an intermediate that was never emitted, for ANY inner kernel
/// (lambda or operator section alike).
///
/// Hoisting it to its own let-RHS materializes the intermediate, which is
/// precisely what splitting the chain into two `let`s by hand already does.
///
/// Only INLINE forms are caught. A deferred map reaches a consuming slot as an
/// `IRVar` pointing at its let-binding, so the fusion paths that depend on
/// deferred operands staying unmaterialized -- `<&!>`'s shared-traversal
/// repointing above all -- never see this predicate.
let internal isNestedLoopFormArg (e: IRExpr) : bool =
    match e with
    | IRApplyCombinator _ | IRComposeApply _ -> true
    // Every other node: classified, not defaulted (P3-12) -- a new IRExpr
    // variant must be placed here or above, never fall through a wildcard.
    | IRLit _ | IRVar _ | IRParam _ | IRBinOp _ | IRUnaryOp _ | IRArrayLit _ | IRIndex _
    | IRCurry _ | IRAppAt _ | IRTuple _ | IRComplex _ | IRFma _ | IRRandAt _ | IRTupleProj _
    | IRTupleCons _ | IRTupleDecons _ | IRFieldAccess _ | IRStructLit _ | IRIf _ | IRMatch _
    | IRLet _ | IRMethodFor _ | IRObjectFor _ | IRBind _ | IRParallel _ | IRFusion _
    | IRChoice _ | IRFallback _ | IRArrayProduct _ | IRComposeObj _ | IRComposeMeth _
    | IRCompose _ | IRFunctorMap _ | IRPure _ | IRCompute _ | IRReynolds _ | IRGuard _
    | IRSequence _ | IRReplicate _ | IRMask _ | IRFiltered _ | IRIntersect _ | IRUnion _ | IRUnique _
    | IRContains _ | IRDisplayEmit _ | IRDisplayJson _ | IRDisplayNum _ | IRDisplayStr _
    | IRGroupBy _ | IRGroupKeys _ | IRGroupBucket _ | IRSegments _ | IRSegmentsGrid _
    | IRUngroupGrid _ | IRUngroupRows _ | IRUngroup _ | IRGroupSizes _ | IRSort _ | IRReduce _
    | IRReduceCompute _ | IRProdSum _ | IRZip _ | IRAlign _ | IRStack _ | IRTranspose _
    | IRDecompact _ | IRGram _ | IRGramApply _ | IRMatmul _ | IREigh _ | IRSolve _ | IRLu _
    | IRLuSolve _ | IRArrayNegate _ | IRArrayConjugate _ | IRReverse _ | IRShift _ | IRDiag _
    | IRJoin _ | IRSubset _ | IRRange _ | IRVirtualReverse _ | IRHaloUnhash _ | IRArity _
    | IRNth | IRZero _ | IRUnseededSeed _ | IRNonEmptySeed _ | IRUninit _ | IRRank _ | IRPolyIndex _ | IRPolyTail _ | IRExtent _ | IRRaggedLookup _
    | IRCompoundMask _ | IRCompoundProject _ | IRSparseKeys _ | IROrbitClass _ | IROpaqueExtent
    | IRAssignAt _ | IRForRange _ | IRBeginPoolScope _ | IRReleasePools _ | IRConstraintCheck _ | IRBreakIf _ | IRReplayRow _ -> false

/// Peel any IRLet chain that descendant lifts produced.
/// When a sub-expression's lift wraps it in `IRLet(id, v, IRLet(...,inner))`,
/// the chain shouldn't be visible to the parent context (e.g., an outer
/// IRArrayLit's element list, or a struct field value). Peeling pulls the
/// chain out as a list of bindings; the caller's wrapLets re-wraps them at
/// the appropriate enclosing level.
///
/// Without peeling, lifts produced by descendant calls would appear as
/// siblings of other elements in multi-child contexts, breaking codegen
/// (e.g., the genArrayLiteral walker treats IRLet as a leaf and emits an
/// IIFE that doesn't know how to render an IRArrayLit inline).
let peelLetChain (e: IRExpr) : (IRId * IRType * IRExpr) list * IRExpr =
    // WALKER: spine -- peels an IRLet chain; default (acc, e) = "the chain's final value", safe because every caller (shouldDeferValue, Core.makeStateWith, Core.letChainDefers, Lowering.norm, EmitLlvm.deferredValue) re-wraps or judges that final value
    let rec loop acc e =
        match e with
        | IRLet (id, v, body) -> loop (acc @ [(id, typeOf v, v)]) body
        | _ -> (acc, e)
    loop [] e

/// Predicate: is this an IRFieldAccess whose result type is an array? Such
/// accesses need to be hoisted to a let-RHS so codegen can synthesize the
/// companion `_extents` (and `_lens` for ragged) array -- without a let-RHS
/// drain point, the field access expression `t.samples` produces a pointer
/// but no shape information, breaking any consumer that expects an extents
/// sibling (kernel args, reduce, method_for, etc.).
let internal isArrayFieldAccess (e: IRExpr) : bool =
    match e with
    | IRFieldAccess _ ->
        match typeOf e with
        | ArrayElem _ -> true
        | _ -> false
    // Every other node: classified, not defaulted (P3-12) -- a new IRExpr
    // variant must be placed here or above, never fall through a wildcard.
    | IRLit _ | IRVar _ | IRParam _ | IRBinOp _ | IRUnaryOp _ | IRArrayLit _ | IRIndex _
    | IRCurry _ | IRAppAt _ | IRTuple _ | IRComplex _ | IRFma _ | IRRandAt _ | IRTupleProj _
    | IRTupleCons _ | IRTupleDecons _ | IRStructLit _ | IRIf _ | IRMatch _ | IRLet _
    | IRMethodFor _ | IRObjectFor _ | IRApplyCombinator _ | IRComposeApply _ | IRBind _
    | IRParallel _ | IRFusion _ | IRChoice _ | IRFallback _ | IRArrayProduct _ | IRComposeObj _
    | IRComposeMeth _ | IRCompose _ | IRFunctorMap _ | IRPure _ | IRCompute _ | IRReynolds _
    | IRGuard _ | IRSequence _ | IRReplicate _ | IRMask _ | IRFiltered _ | IRIntersect _ | IRUnion _
    | IRUnique _ | IRContains _ | IRDisplayEmit _ | IRDisplayJson _ | IRDisplayNum _
    | IRDisplayStr _ | IRGroupBy _ | IRGroupKeys _ | IRGroupBucket _ | IRSegments _
    | IRSegmentsGrid _ | IRUngroupGrid _ | IRUngroupRows _ | IRUngroup _ | IRGroupSizes _
    | IRSort _ | IRReduce _ | IRReduceCompute _ | IRProdSum _ | IRZip _ | IRAlign _ | IRStack _
    | IRTranspose _ | IRDecompact _ | IRGram _ | IRGramApply _ | IRMatmul _ | IREigh _
    | IRSolve _ | IRLu _ | IRLuSolve _ | IRArrayNegate _ | IRArrayConjugate _ | IRReverse _
    | IRShift _ | IRDiag _ | IRJoin _ | IRSubset _ | IRRange _ | IRVirtualReverse _
    | IRHaloUnhash _ | IRArity _ | IRNth | IRZero _ | IRUnseededSeed _ | IRNonEmptySeed _ | IRUninit _ | IRRank _ | IRPolyIndex _ | IRPolyTail _
    | IRExtent _ | IRRaggedLookup _ | IRCompoundMask _ | IRCompoundProject _ | IRSparseKeys _
    | IROrbitClass _ | IROpaqueExtent | IRAssignAt _ | IRForRange _ | IRBeginPoolScope _ | IRReleasePools _ | IRConstraintCheck _
    | IRBreakIf _ | IRReplayRow _ -> false

/// The same for the operand of a loop form, which reads it by name: a member of a tuple too
/// (`t[0] + t[1]`, `method_for(t[0])`), which the nest spelled `arr0`.
let internal isArrayMemberAccess (e: IRExpr) : bool =
    isArrayFieldAccess e
    || (e.IsIRTupleProj && (match stripUnits (typeOf e) with ArrayElem _ -> true | _ -> false))

/// A slot's lifted operand that is still an ARRAY guard, choice, fallback or
/// sequence written in place (gaps G331, G667), bound COMPUTED to a let of its
/// own, as writing `let t = guard(p, a) |> compute` first does. The slot reads
/// its operand by name, cell by cell, and no expression spells such an array:
/// `reduce(guard(p, a), (+))` was refused (BL7004), `reduce(a <|> b, (+))` read
/// a's cells alone. Its body is still evaluated only where the guard says so,
/// and inside an arm the let stays in the arm.
let bindWrapperOperand (builder: IRBuilder) (binds: (IRId * IRType * IRExpr) list, residual: IRExpr) : (IRId * IRType * IRExpr) list * IRExpr =
    match arrayWrapperInPlace residual with
    | Some w ->
        let id = builder.FreshId()
        let ty = typeOf w
        (binds @ [ (id, ty, IRCompute w) ], IRVar (id, ty))
    | None -> (binds, residual)

/// Lift a single child if it's an inline form. Returns either ([], child)
/// for the no-rewrite case, or ([(id, ty, child)], IRVar(id, ty)) for the
/// lifted case.
///
/// Also peels any IRLet chain the descendant produced, so the chain
/// bindings hoist alongside any new lift binding to the caller's wrap
/// point.
///
/// An array guard or choice stays in place: the reader of a type (`extents`,
/// a rank), which evaluates no cell, and `zip`, which stays deferred.
let private liftChildUncomputed (builder: IRBuilder) (child: IRExpr) : (IRId * IRType * IRExpr) list * IRExpr =
    let (peeled, inner) = peelLetChain child
    if isInlineForm inner then
        let id = builder.FreshId()
        let ty = typeOf inner
        (peeled @ [(id, ty, inner)], IRVar (id, ty))
    elif isArrayFieldAccess inner then
        // Hoist `t.samples` (when samples is array-typed) into a
        // let-RHS so codegen can synthesize `<bound_name>_extents`.
        let id = builder.FreshId()
        let ty = typeOf inner
        (peeled @ [(id, ty, inner)], IRVar (id, ty))
    else
        (peeled, inner)

/// `liftChildUncomputed` for a slot that reads its operand's cells by name.
let liftChild (builder: IRBuilder) (child: IRExpr) : (IRId * IRType * IRExpr) list * IRExpr =
    liftChildUncomputed builder child |> bindWrapperOperand builder

/// Like `liftChild`, but additionally lifts IRArrayLit. Used at sites
/// where an inline IRArrayLit can't render (struct field values, function
/// args). NOT used at IRArrayLit element positions -- there, the inner
/// IRArrayLit must remain so the genArrayLiteral walker sees full nesting
/// depth (otherwise dims and per-leaf indexing break). An array guard or choice
/// stays in place here, for a tuple the emitter orders itself.
let private liftMember (builder: IRBuilder) (child: IRExpr) : (IRId * IRType * IRExpr) list * IRExpr =
    let (peeled, inner) = peelLetChain child
    match inner with
    | IRArrayLit (_, arrTy) ->
        let id = builder.FreshId()
        let ty = mkArrayLike arrTy
        (peeled @ [(id, ty, inner)], IRVar (id, ty))
    | e when isInlineForm e ->
        let id = builder.FreshId()
        let ty = typeOf e
        (peeled @ [(id, ty, e)], IRVar (id, ty))
    | e when isArrayFieldAccess e ->
        // Same hoisting as liftChild, so struct field values and
        // function args carrying `t.samples` get the same treatment.
        let id = builder.FreshId()
        let ty = typeOf e
        (peeled @ [(id, ty, e)], IRVar (id, ty))
    | e -> (peeled, e)

/// `liftMember` for a slot that holds a value: a function argument, a struct
/// field, the operand of a mask or a sort.
let liftChildIncludingArrayLit (builder: IRBuilder) (child: IRExpr) : (IRId * IRType * IRExpr) list * IRExpr =
    liftMember builder child |> bindWrapperOperand builder

/// A slot's lifted operand that is still a COMPUTED `<$>` stage over an array
/// (gap G590) -- a tuple member, a struct field, a call argument, the base of a
/// subscript -- bound to a let of its own, as writing `let t = f <$> c |>
/// compute` first does: no C++ expression renders a stage. `bare` takes the
/// uncomputed spelling too, for a slot whose operand is a value by the slot's
/// own rule (a call argument, a member of a tuple that is a value).
let bindStageOperand (builder: IRBuilder) (bare: bool) (binds: (IRId * IRType * IRExpr) list, residual: IRExpr) : (IRId * IRType * IRExpr) list * IRExpr =
    match residual with
    | IRFunctorMap _ when not bare -> (binds, residual)
    | _ ->
        match arrayStageInPlace residual with
        | Some (w, ty) ->
            let id = builder.FreshId()
            (binds @ [ (id, ty, IRCompute w) ], IRVar (id, ty))
        | None -> (binds, residual)

/// A WAITING MAP IN A SLOT THAT READS STORED CELLS (gap G1348): `mask(xs <@> f, p)`,
/// `sort(xs <@> f, k)`, `contains(xs <@> f, v)`, `gram(xs <@> f, b)`, or a `<$>` stage
/// there. Such an operation is a use that computes the map (formalism 10.2) and reads
/// its cells by name, and no expression renders a map, so it is bound COMPUTED to a let
/// of its own, as writing `|> compute` on it does. Every lane then reads one stored
/// array, wherever the operation stands.
let bindWaitingOperand (builder: IRBuilder) (binds: (IRId * IRType * IRExpr) list, residual: IRExpr) : (IRId * IRType * IRExpr) list * IRExpr =
    match residual with
    | IRApplyCombinator _ | IRComposeApply _ | IRCompute (IRApplyCombinator _ | IRComposeApply _) ->
        let id = builder.FreshId()
        let ty = typeOf residual
        let computed = match residual with IRCompute _ -> residual | map -> IRCompute map
        (binds @ [ (id, ty, computed) ], IRVar (id, ty))
    | _ -> bindStageOperand builder true (binds, residual)

/// Like `liftChild`, but ALSO hoists array-typed applications, partial index
/// reads and forced computations -- i.e. everything `isNestedLoopComputeArg`
/// covers. Used for the LINALG intrinsic operands (`gram`, `matmul`): their
/// emission spells each operand's C++ text more than once (`X.extents[0]`,
/// `X.extents[1]`, `X.data`), so an unhoisted call operand would be
/// re-invoked per occurrence, allocating a fresh array each time and handing
/// the contraction two different (if equal-valued) pools. An array of a call's tuple
/// (`f(k)[0]`) is such an operand too, and a waiting map (bindWaitingOperand).
let liftChildEvaluatedOnce (builder: IRBuilder) (child: IRExpr) : (IRId * IRType * IRExpr) list * IRExpr =
    let (peeled, inner) = peelLetChain child
    let memberOfCall =
        match inner with
        | IRTupleProj (IRApp _, _, _) -> (match IR.stripUnits (typeOf inner) with ArrayElem _ -> true | _ -> false)
        | _ -> false
    if isInlineForm inner || isNestedLoopComputeArg inner || isArrayFieldAccess inner || memberOfCall then
        let id = builder.FreshId()
        let ty = boundOperandType inner
        (peeled @ [(id, ty, inner)], IRVar (id, ty))
    else
        bindWrapperOperand builder (peeled, inner) |> bindWaitingOperand builder

/// AN ARRAY GUARD THAT A FOLD READS IN PLACE (gap G791: `reduce(guard(p, m), (+))`),
/// bare, under `|> compute`, or as a side of a choice: bound to a let of its own and
/// computed there, as a call's argument is (G331). The fold reads its operand by
/// name, and no expression renders a guard. A `<$>` stage over one likewise, when it
/// keeps the type of the cells (a bound stage that changes it is gap G317).
let private bindGuardOperand (builder: IRBuilder) (binds: (IRId * IRType * IRExpr) list, residual: IRExpr) : (IRId * IRType * IRExpr) list * IRExpr =
    // WALKER: spine -- the sides of a computation down to a guard; default false = "no guard here", safe because the operand then keeps the form it had
    let rec overGuard (e: IRExpr) =
        match e with
        | IRGuard _ -> isArrayWrapper e
        | IRCompute x | IRFunctorMap (_, x) -> overGuard x
        | IRChoice (a, b) | IRFallback (a, b) -> overGuard a || overGuard b
        | _ -> false
    // WALKER: spine -- the array under the stages; default = the node's own type
    let rec cellUnderStages (e: IRExpr) =
        match e with
        | IRCompute x | IRFunctorMap (_, x) | IRGuard (_, x) | IRChoice (x, _) | IRFallback (x, _) -> cellUnderStages x
        | x -> (match stripUnits (typeOf x) with ArrayElem at -> Some (stripUnits at.ElemType) | _ -> None)
    let operand =
        if not (overGuard residual) then None
        else
            match arrayStageInPlace residual with
            | Some (stage, (ArrayElem at as ty)) when cellUnderStages stage = Some (stripUnits at.ElemType) -> Some (stage, ty)
            | Some _ -> None
            | None -> arrayWrapperInPlace residual |> Option.map (fun w -> (w, typeOf w))
    match operand with
    | Some (w, ty) ->
        let id = builder.FreshId()
        (binds @ [ (id, ty, IRCompute w) ], IRVar (id, ty))
    | None -> (binds, residual)

/// A PLAIN RANGE in a slot that reads an array's cells (an argument, an operand of `join` / `stack`, a fold's array) or
/// keeps it (a member of a tuple, a struct or an array literal, an arm, the value of an assignment: G1150), written there
/// bare or as `range |> compute`: hoisted to its own let, so the consumer reads the materialized binding (genRangeBinding) as it does when the range is bound by hand first. No expression spells a range, so left in place
/// it was BL7001 "no rule for IRRange in expression position" (G1100). The type is spelled here rather than taken from
/// `typeOf`, whose answer for a range is its ELEMENT under peeling. Compound, sparse, halo and symmetric ranges keep
/// their own (loud) path.
let bindRangeOperand (builder: IRBuilder) (binds: (IRId * IRType * IRExpr) list, residual: IRExpr) : (IRId * IRType * IRExpr) list * IRExpr =
    match residual with
    | IRRange (ixs, _) | IRCompute (IRRange (ixs, _)) when ixs |> List.forall (fun ix -> ix.IxKind = IxKPlain && ix.Symmetry = SymNone) ->
        let id = builder.FreshId()
        let ty = mkArrayLike { ElemType = IRTScalar ETInt64; IndexTypes = ixs; IsVirtual = false; Identity = None }
        // (bare: its let is what computes it, and a block's let renderer knows that form)
        let range = match residual with IRCompute r -> r | r -> r
        (binds @ [ (id, ty, range) ], IRVar (id, ty))
    | _ -> (binds, residual)

/// Like `liftChild`, but ALSO hoists a SYNTHESIZED ELEMENTWISE LOOP
/// APPLICATION -- `IRApp(IRObjectFor ..., [A])`, what an array/scalar
/// broadcast `x - s` lowers to when TypeCheck's `method_for(A) <@>
/// lambda(__bx) -> ...` re-synthesis does not fire (it is skipped when the
/// scalar operand's type is still an unresolved inference variable, e.g.
/// `reduce(x, (+)) / n` with an Int64 `n`). That form materializes only from a
/// let-RHS -- genBinding's IRApp(IRObjectFor) arm and genFuncBody's
/// hoistLoopApps are the two expansion sites -- so left inline in a consuming
/// operand slot it reaches exprToCpp and renders as the
/// LOOP_OBJECT_USED_AS_VALUE sentinel.
///
/// Deliberately NARROWER than `liftChildEvaluatedOnce`: it adds only this one
/// shape, not the whole `isNestedLoopComputeArg` family. In particular a bare
/// `IRCompute` operand is left alone -- a forced FUNCTOR MAP (`exp <$> (L <@>
/// k)`) still has to reach the consumer whole, since hoisting it splits the
/// wrapper off the loop it wraps and the consumer then reads a binding that
/// was never emitted under that id.
let liftChildIncludingLoopApp (builder: IRBuilder) (child: IRExpr) : (IRId * IRType * IRExpr) list * IRExpr =
    let (peeled, inner) = peelLetChain child
    match inner with
    | IRApp (IRObjectFor _, _, _) ->
        let id = builder.FreshId()
        let ty = typeOf inner
        (peeled @ [(id, ty, inner)], IRVar (id, ty))
    // A BARE range in a by-name operand slot (`reduce(0..n, (+))`, prodsum,
    // whole-array negate): hoist it to its own let-RHS so the consumer
    // subscripts a materialized binding (genRangeBinding) -- exactly what
    // writing the intermediate `let` by hand does. Ranges are deliberately
    // NOT `isInlineForm`: a method_for/nest operand slot must keep them
    // virtual so the nest peels them as induction values, and those slots
    // never route through this helper. The type is spelled here rather than
    // taken from `typeOf` -- IRRange sits in typeOf's IntValued tier (its
    // ELEMENT under peeling), which would type the hoisted binding as a
    // scalar and starve the fold of its extents.
    | IRRange (ixs, _) ->
        let id = builder.FreshId()
        let ty = mkArrayLike { ElemType = IRTScalar ETInt64; IndexTypes = ixs; IsVirtual = false; Identity = None }
        (peeled @ [(id, ty, inner)], IRVar (id, ty))
    | IRCompute (IRRange _) -> bindRangeOperand builder (peeled, inner)
    // A `<$>` stage over an array (`reduce(f <$> sorted, (+))`): read by name.
    | _ when (arrayStageInPlace inner).IsSome -> bindStageOperand builder true (peeled, inner)
    | _ ->
        let (b, e) = liftChild builder inner
        (peeled @ b, e)

/// `liftChildIncludingLoopApp`, plus the still-DEFERRED combinator forms.
///
/// Used only for `prodsum`'s operand slots, and for the reason that makes them
/// different from every other consuming position: the fused IIFE subscripts each
/// operand BY NAME (`__ps += a[__pt] * e[__pt]`), so an operand has to be a
/// binding, never an expression. A bare `sin <@> a` sitting there is genuinely
/// deferred -- it has no materialized value and no name -- and `exprToCpp`
/// answers with the UNEVALUATED_COMPUTATION_USED_AS_VALUE sentinel, which is a
/// diagnostic STRING spliced straight into the subscript position. That is the
/// one thing the by-name rule may never do: force it or fuse it, never splice.
///
/// Hoisting is the force. Minting `let __vN = <combinator>` puts the operand on
/// exactly the road a hand-written intermediate `let` takes, and the existing
/// deferred-forcing machinery finishes the job from there -- module level via
/// `ctx.DeferredComputations` + `collectDeferredPositionalReads` (whose IRProdSum
/// arm already notes every operand), function-body level via `forcedDeferredIds`,
/// which is seeded from the same collector. The RHS is carried over UNCHANGED
/// rather than wrapped in `IRCompute`: a wrap would only be recognised for the
/// IRApplyCombinator half (`isInlineForm`), leaving `IRComposeApply` -- a
/// `>>@`-composed pipeline applied with `<@>` -- to splice the sentinel exactly
/// as before, which it did even when the user wrote `|> compute` themselves.
let liftDeferredOperand (builder: IRBuilder) (child: IRExpr) : (IRId * IRType * IRExpr) list * IRExpr =
    let (peeled, inner) = peelLetChain child
    match inner with
    | IRApplyCombinator _ | IRComposeApply _
    | IRCompute (IRApplyCombinator _) | IRCompute (IRComposeApply _) ->
        let id = builder.FreshId()
        let ty = typeOf inner
        (peeled @ [(id, ty, inner)], IRVar (id, ty))
    // An INLINE ARRAY LITERAL operand (`prodsum([p0, p1, p2], X)`) has no name
    // for the IIFE to subscript either, and exprToCpp has no inline rendering
    // for a literal: it died BL7001 "no rule for IRArrayLit in expression
    // position". Hoist it to its own let-RHS -- the ordinary array-literal
    // emission, exactly what binding it by hand does. (reduce's slot needs no
    // arm: its emitter already materializes an inline literal.)
    | IRArrayLit (_, arrTy) ->
        let id = builder.FreshId()
        let ty = mkArrayLike arrTy
        (peeled @ [(id, ty, inner)], IRVar (id, ty))
    | _ ->
        let (b, e) = liftChildIncludingLoopApp builder inner
        (peeled @ b, e)
/// Lift an ARGUMENT of a synthesized elementwise loop application
/// (`IRApp(IRObjectFor ..., args)`, what an array/scalar broadcast `x - s`
/// lowers to). Its emitter -- `genObjectForApplication` -- spells each operand
/// by looking the arg up as an `IRVar` in `ctx.VarNames` and falling back to
/// the placeholder `arr<i>`, exactly like a loop form's `Arrays` list, and it
/// has no auto-materialize arm at all. So an arg that is not already a named
/// binding leaves the nest reading an identifier that was never declared
/// (`error: 'arr0' was not declared in this scope`).
///
/// The failing shape is an INLINE ROW VIEW: `a(i) - mean(a(i))` inside a kernel
/// body, where the broadcast's array operand is the partial index `a(i)` rather
/// than a rank-1 parameter. Naming it in a `let` is what writing the
/// intermediate binding by hand already does.
///
/// The predicate set is deliberately the SAME one the `IRMethodFor` /
/// `IRApplyCombinator` / `IRComposeApply` arms apply to their `Arrays` slots
/// (`isArrayMemberAccess`, `isNestedLoopComputeArg`, `isInlineArrayLitArg`,
/// `isArrayValuedSelect`, `isNestedLoopFormArg`, `isStatementShapedArraysArg`)
/// -- the operand-naming rule is shared, so the hoisting rule has to be -- PLUS
/// `isInlineForm`, which the loop forms exempt only because codegen
/// auto-materializes mask/intersect/union/unique in an `Arrays` slot and this
/// emitter does not.
///
/// `isStatementShapedArraysArg` is the fourth consumer of the one predicate the
/// three sibling arms already share, and it is here because "same predicate
/// set" was a claim this lane did not actually satisfy when it was added: a
/// hand-copied list omitted it, so `stack(x, y) * 2.0` in a function body still
/// reached `genObjectForApplication` as a bare IRStack and the nest read an
/// `arr0` nothing declared. Everything statement-shaped that is not already
/// covered above enters through that one name -- IRStack and IRJoin, and the
/// DEFERRING family (`<|:>` / sequence / guard / choice), which hoists in its
/// FORCED spelling for the reason `forceDeferringForm` gives: bound bare, its
/// emitter records a deferral and declares no name at all.
let liftLoopAppOperand (builder: IRBuilder) (child: IRExpr) : (IRId * IRType * IRExpr) list * IRExpr =
    let (peeled, inner) = peelLetChain child
    let needsName =
        match inner with
        | IRArrayLit _ -> true
        | e ->
            isInlineForm e || isArrayMemberAccess e || isNestedLoopComputeArg e
            || isInlineArrayLitArg e || isArrayValuedSelect e || isNestedLoopFormArg e
            || isStatementShapedArraysArg e
    if needsName then
        let id = builder.FreshId()
        // IRArrayLit carries its array type in the node rather than through
        // `typeOf` (mirroring liftChildIncludingArrayLit).
        let ty = match inner with IRArrayLit (_, arrTy) -> mkArrayLike arrTy | _ -> boundOperandType inner
        // Identity for everything but the deferring family, exactly as in the
        // three sibling arms.
        (peeled @ [(id, ty, forceDeferringForm inner)], IRVar (id, ty))
    else
        (peeled, inner)

/// A FOLD SEED holding a map (K10 finding F13, ledger G350): a block seed
/// `{ let m = xs <@> f; reduce(m, (+)) }`, or a seed that is itself a fused
/// fold `reduce(xs <@> f, (+))`. The C++ lane renders a seed as one inline
/// expression, where a map has no rendering (BL7004 "array-valued elementwise
/// kernel body not supported inside a kernel", or "reduce over a deferred
/// computation must be bound to a let"), even with `|> compute` written by
/// hand; the LLVM lane and the interpreter evaluated it.
///
/// WHERE IT IS BOUND keeps the fold's argument order (the G207 rule: the
/// fold's OPERAND STAGE -- operand forcing, co-iteration guards -- comes
/// before the seed, in every lane). An EAGER fold (IRReduce) evaluates its
/// operand as a value, so the seed's lets are floated out AFTER the operand's
/// own hoisted lets (liftFoldSeed below). A FUSED fold (IRReduceCompute) has
/// its operand stage inside its own emission, so its seed is left in place and
/// bound at the seed stage by the emitter (C++: genReduceComputeBindingUnheld,
/// through the ordinary binding emitters; the interpreter and the LLVM lane
/// evaluate a let-chain seed where they evaluate any seed). A seed with no map
/// keeps its inline form (its emission is unchanged), and a reduction join's
/// per-leg TUPLE of seeds is left as it is. An array guard or choice, and a
/// `<$>` stage over an array, that the lift bound inside the seed is no
/// expression either (gap G667): it counts as a map does.
let foldSeedNeedsBinding (seed: IRExpr) : bool =
    let isMapValue (v: IRExpr) =
        match v with
        | IRApplyCombinator _ | IRComposeApply _ | IRReduceCompute _
        | IRCompute (IRApplyCombinator _) | IRCompute (IRComposeApply _) -> true
        | v -> (arrayWrapperInPlace v).IsSome || (arrayStageInPlace v).IsSome
    let (peeled, inner) = peelLetChain seed
    (match inner with
     | IRReduceCompute _ | IRCompute (IRApplyCombinator _) | IRCompute (IRComposeApply _) -> true
     | _ -> false)
    || peeled |> List.exists (fun (_, _, v) -> isMapValue v)

/// An eager fold's seed holding a map, bound before the fold (after its operand's lets).
let liftFoldSeed (builder: IRBuilder) (seed: IRExpr) : (IRId * IRType * IRExpr) list * IRExpr =
    let (peeled, inner) = peelLetChain seed
    let tailIsBound =
        match inner with
        | IRReduceCompute _ | IRCompute (IRApplyCombinator _) | IRCompute (IRComposeApply _) -> true
        | _ -> false
    if not (foldSeedNeedsBinding seed) then ([], seed)
    elif tailIsBound then
        let id = builder.FreshId()
        let ty = typeOf inner
        (peeled @ [(id, ty, inner)], IRVar (id, ty))
    else (peeled, inner)

/// A DEFERRED FORM: a value bound to it has no storage of its own -- its
/// producer runs where the binder is read (the C++ lane's deferred
/// registration, the LLVM lane's virtual producers). The node test of the
/// deferred-value predicate below.
let isDeferredValueForm (e: IRExpr) : bool =
    match e with
    | IRApplyCombinator _ | IRComposeApply _ | IRFusion _ | IRParallel _
    | IRComposeObj _ | IRComposeMeth _ | IRBind _ | IRFunctorMap _ | IRZip _
    | IRMethodFor _ | IRObjectFor _
    | IRChoice _ | IRFallback _ | IRGuard _ | IRSequence _ -> true
    // an object_for application is a VIRTUAL array in the LLVM lane
    | IRApp (IRObjectFor _, _, _) -> true
    | _ -> false

// ---------------------------------------------------------------------------
// THE ORDER OF LIFTED SIBLINGS (decision 6, R1 (e); survey entry S1-W2).
//
// The lift binds an operand that has no expression rendering to a `let` AHEAD
// of the expression that holds it, and leaves its siblings in place. Every
// lane consumes the lifted program, so an EARLIER sibling left in place is
// evaluated AFTER the lifted one: `h3(bump(cnt), method_for(cnt) <@> k |>
// compute)` read cnt before bump wrote it, in all three lanes. The operands
// of a call, an operator, a tuple, a literal, a struct are evaluated left to
// right (formalism 10.2), and a serial write is ordered against every read of
// its storage (RULING R1 (e)), so when a sibling is lifted every EARLIER
// sibling whose order against it can matter is bound to a `let` first, in
// source order. Where no sibling writes, nothing is bound and the lift is
// exactly what it was.
// ---------------------------------------------------------------------------

/// THE TYPE CHANNEL: the extent expressions a TYPE carries (its index
/// records' extents, a tagged index's anonymous extent, nested types'
/// extents), which the generic child walk (`childrenOf`, `existsIRExpr`)
/// never enters. THE ONE DEFINITION: `OptimizeAnalysis.irTypeExtentExprs` (the
/// optimizer's write, liveness and census walks) calls it; it lives here because
/// this file compiles first and the lift's sibling order reads the same channel.
let rec typeExtentExprs (t: IRType) : IRExpr list =
    match t with
    | IRTScalar _ | IRTUnit | IRTNat _ | IRTNamed _ | IRTInfer _ -> []
    | IRTTuple ts -> List.collect typeExtentExprs ts
    | IRTLoop l -> List.collect typeExtentExprs l.ArrayTypes @ (l.KernelType |> Option.map typeExtentExprs |> Option.defaultValue [])
    | IRTComputation t | IRTPoly (t, _) | IRTUnitAnnotated (t, _) -> typeExtentExprs t
    | IRTIdxTagged (t, tag) -> typeExtentExprs t @ (match tag with IRefAnon (_, e) -> [ e ] | _ -> [])
    | IRTDist (_, t, axes) -> typeExtentExprs t @ (axes |> List.map _.Extent)
    | IRTGroupKeys (a, b, _) -> [ a.Extent; b.Extent ]
    | IRTArrow (slots, r, _) ->
        (slots |> List.collect (function SIdx ix | SIdxVirt ix -> [ ix.Extent ] | SVal st -> typeExtentExprs st)) @ typeExtentExprs r

let private arrayTypeExtentExprs (at: IRArrayType) : IRExpr list =
    (at.IndexTypes |> List.map _.Extent) @ typeExtentExprs at.ElemType

/// The extent expressions a node itself carries in its types and index
/// records (not its children's): a name's, a call's, a literal's, an apply's
/// output / operand / shared index types, a range's index records, an
/// ungroup's source records. THE ONE DEFINITION of the per-node half of
/// `OptimizeAnalysis.embeddedExtentExprs`, which calls it (one constructor table).
let nodeExtentExprs (n: IRExpr) : IRExpr list =
    match n with
    | IRVar (_, ty) | IRParam (_, _, ty) | IRZero ty | IRUnseededSeed (_, ty, _) | IRUninit ty | IRFiltered (_, _, ty) | IRAppAt (_, _, ty, _) -> typeExtentExprs ty
    | IRArrayLit (_, at) -> arrayTypeExtentExprs at
    | IRApplyCombinator info ->
        typeExtentExprs info.OutputType
        @ (info.ArrayTypes |> List.collect arrayTypeExtentExprs)
        @ (info.SharedIndexTypes |> List.map _.Extent)
        @ (info.KernelTDims |> List.map _.Extent)
    | IRComposeApply info -> typeExtentExprs info.OutputType
    | IRMethodFor mf -> (mf.ArrayTypes |> List.collect arrayTypeExtentExprs) @ (mf.SharedIndexTypes |> List.map _.Extent)
    | IRRange (ixs, _) -> ixs |> List.map _.Extent
    | IRVirtualReverse ix -> [ ix.Extent ]
    | IRUngroup (_, src) -> [ src.Extent ]
    | IRUngroupRows (_, _, src) -> [ src.Extent ]
    | IRUngroupGrid (_, srcs, _) -> srcs |> List.map _.Extent
    // Every other node: classified, not defaulted -- it carries no type and no
    // index record (its expressions are children the generic walk visits).
    | IRLit _ | IRBinOp _ | IRUnaryOp _ | IRIndex _ | IRCurry _ | IRTuple _ | IRComplex _
    | IRNonEmptySeed _
    | IRFma _ | IRRandAt _ | IRTupleProj _ | IRTupleCons _ | IRTupleDecons _ | IRFieldAccess _
    | IRStructLit _ | IRIf _ | IRMatch _ | IRLet _ | IRBeginPoolScope _ | IRReleasePools _
    | IRObjectFor _ | IRBind _ | IRParallel _ | IRFusion _ | IRChoice _ | IRFallback _
    | IRArrayProduct _ | IRComposeObj _ | IRComposeMeth _ | IRCompose _ | IRFunctorMap _ | IRPure _
    | IRCompute _ | IRReynolds _ | IRGuard _ | IRSequence _ | IRReplicate _ | IRMask _
    | IRIntersect _ | IRUnion _ | IRUnique _ | IRContains _ | IRDisplayEmit _ | IRDisplayJson _
    | IRDisplayNum _ | IRDisplayStr _ | IRGroupBy _ | IRGroupKeys _ | IRGroupBucket _ | IRSegments _
    | IRSegmentsGrid _ | IRGroupSizes _ | IRSort _ | IRReduce _ | IRReduceCompute _ | IRProdSum _
    | IRZip _ | IRAlign _ | IRStack _ | IRTranspose _ | IRDecompact _ | IRGram _ | IRGramApply _
    | IRMatmul _ | IREigh _ | IRSolve _ | IRLu _ | IRLuSolve _ | IRArrayNegate _ | IRArrayConjugate _
    | IRReverse _ | IRShift _ | IRDiag _ | IRJoin _ | IRSubset _ | IRHaloUnhash _ | IRArity _ | IRNth
    | IRRank _ | IRPolyIndex _ | IRPolyTail _ | IRExtent _ | IRRaggedLookup _ | IRCompoundMask _
    | IRCompoundProject _ | IRSparseKeys _ | IROrbitClass _ | IROpaqueExtent | IRAssignAt _ | IRForRange _
    | IRConstraintCheck _ | IRBreakIf _ | IRReplayRow _ -> []

/// Every type and index expression embedded in the nodes of `e` -- a
/// variable's or call's type, an array literal's, an apply's output, operand
/// and shared index types, a range's index records, an `ungroup`'s source
/// index records -- as extent expressions; and, recursively, those embedded
/// in the extracted extents themselves, to COMPLETION (types are finite
/// trees; each extent object is expanded once, by reference, which also keeps
/// it linear on a type shared by many nodes). Each extent object is returned
/// once. The per-node half is ONE definition, `nodeExtentExprs` (its
/// exhaustive constructor table; OptimizeTests
/// `rec_fold_ring_constructor_table_walkers` pins every type-carrying field
/// against this function).
let embeddedExtentExprs (e: IRExpr) : IRExpr list =
    let acc = ResizeArray<IRExpr>()
    let seen = System.Collections.Generic.HashSet<IRExpr>(HashIdentity.Reference)
    let rec visit (depth: int) (root: IRExpr) =
        let found = ResizeArray<IRExpr>()
        iterIRExpr (fun n -> found.AddRange(nodeExtentExprs n)) root
        for x in found do
            // COMPLETE (gap G89, lane-D review): every extent is expanded
            // once, by reference -- extents are subterms of finite type
            // trees, so this terminates without a depth bound (the old bound
            // of 8 let a write nested deeper slip past every client: the
            // never-written closure, the foreign-reference census).
            if seen.Add x then
                acc.Add x
                visit (depth + 1) x
    visit 0 e
    List.ofSeq acc

/// `iterIRExpr` (its order: children first) over `e`, then over every extent
/// expression its types carry.
let iterIRExprAndExtents (f: IRExpr -> unit) (e: IRExpr) : unit =
    iterIRExpr f e
    for x in embeddedExtentExprs e do iterIRExpr f x

/// A type with every extent expression it carries rewritten by `f`: the
/// rewriting twin of `typeExtentExprs`, which it follows case by case.
let rec mapTypeExtentExprs (f: IRExpr -> IRExpr) (t: IRType) : IRType =
    let ix (r: IRIndexType) = { r with Extent = f r.Extent }
    let self = mapTypeExtentExprs f
    match t with
    | IRTScalar _ | IRTUnit | IRTNat _ | IRTNamed _ | IRTInfer _ -> t
    | IRTTuple ts -> IRTTuple (ts |> List.map self)
    | IRTLoop l -> IRTLoop { l with ArrayTypes = l.ArrayTypes |> List.map self; KernelType = l.KernelType |> Option.map self }
    | IRTComputation t -> IRTComputation (self t)
    | IRTPoly (t, v) -> IRTPoly (self t, v)
    | IRTUnitAnnotated (t, u) -> IRTUnitAnnotated (self t, u)
    | IRTIdxTagged (t, tag) ->
        IRTIdxTagged (self t, (match tag with IRefAnon (id, e) -> IRefAnon (id, f e) | other -> other))
    | IRTDist (order, t, axes) -> IRTDist (order, self t, axes |> List.map ix)
    | IRTGroupKeys (a, b, ev) -> IRTGroupKeys (ix a, ix b, ev)
    | IRTArrow (slots, r, identity) ->
        IRTArrow (slots |> List.map (function
                      | SIdx r -> SIdx (ix r)
                      | SIdxVirt r -> SIdxVirt (ix r)
                      | SVal t -> SVal (self t)), self r, identity)

/// A node with the extent expressions it carries itself rewritten by `f` (the
/// rewriting twin of `nodeExtentExprs`: the same constructors, its children
/// left alone). A node whose extents `f` hands back is returned as it is.
let mapNodeExtentExprs (f: IRExpr -> IRExpr) (n: IRExpr) : IRExpr =
    if nodeExtentExprs n |> List.forall (fun x -> obj.ReferenceEquals (f x, x)) then n
    else
        let ty = mapTypeExtentExprs f
        let ix (r: IRIndexType) = { r with Extent = f r.Extent }
        let arr (at: IRArrayType) = { at with IndexTypes = at.IndexTypes |> List.map ix; ElemType = ty at.ElemType }
        match n with
        | IRVar (id, t) -> IRVar (id, ty t)
        | IRParam (name, i, t) -> IRParam (name, i, ty t)
        | IRZero t -> IRZero (ty t)
        | IRUnseededSeed (b, t, r) -> IRUnseededSeed (b, ty t, r)
        | IRUninit t -> IRUninit (ty t)
        | IRFiltered (a, s, t) -> IRFiltered (a, s, ty t)
        | IRAppAt (fn, args, t, loc) -> IRAppAt (fn, args, ty t, loc)
        | IRArrayLit (es, at) -> IRArrayLit (es, arr at)
        | IRApplyCombinator info ->
            IRApplyCombinator { info with
                                  OutputType = ty info.OutputType
                                  ArrayTypes = info.ArrayTypes |> List.map arr
                                  SharedIndexTypes = info.SharedIndexTypes |> List.map ix
                                  KernelTDims = info.KernelTDims |> List.map ix }
        | IRComposeApply info -> IRComposeApply { info with OutputType = ty info.OutputType }
        | IRMethodFor mf ->
            IRMethodFor { mf with ArrayTypes = mf.ArrayTypes |> List.map arr; SharedIndexTypes = mf.SharedIndexTypes |> List.map ix }
        | IRRange (ixs, off) -> IRRange (ixs |> List.map ix, off)
        | IRVirtualReverse r -> IRVirtualReverse (ix r)
        | IRUngroup (x, src) -> IRUngroup (x, ix src)
        | IRUngroupRows (x, g, src) -> IRUngroupRows (x, g, ix src)
        | IRUngroupGrid (x, srcs, g) -> IRUngroupGrid (x, srcs |> List.map ix, g)
        | _ ->
            Blade.Failure.internalError "IR traversal" "mapNodeExtentExprs: a node that carries an extent has no case here"

/// `mapIRExpr` over an expression AND its type channel: `f` reaches the
/// variables and calls a length is written with (`0..extents(x)[0]`,
/// `0..h(n)`), which `mapIRExpr` leaves alone. A pass that renames variables
/// or redirects calls uses this one: with the other, a length keeps the old
/// name. Returns the rewriter of expressions and that of types, which share
/// one memo (each extent object is rewritten once).
let rewriterWithTypeChannel (f: IRExpr -> IRExpr) : (IRExpr -> IRExpr) * (IRType -> IRType) =
    let memo = System.Collections.Generic.Dictionary<IRExpr, IRExpr>(HashIdentity.Reference)
    let rec expr (e: IRExpr) : IRExpr = mapIRExpr (mapNodeExtentExprs extent >> f) e
    and extent (x: IRExpr) : IRExpr =
        match memo.TryGetValue x with
        | true, y -> y
        | _ ->
            StackGuard.check "IR traversal" Blade.Ast.noSpan
            let y = expr x
            memo[x] <- y
            y
    expr, mapTypeExtentExprs extent

let mapWithTypeChannel (f: IRExpr -> IRExpr) (e: IRExpr) : IRExpr = fst (rewriterWithTypeChannel f) e

/// `existsIRExpr` over `e` AND the type channel: every extent expression a
/// type in `e` carries, and those extents' own nodes and types, to completion
/// (each extent object once, by reference -- types are finite trees).
let existsWithTypeChannel (p: IRExpr -> bool) (e: IRExpr) : bool =
    let seen = System.Collections.Generic.HashSet<IRExpr>(HashIdentity.Reference)
    let pending = System.Collections.Generic.Stack<IRExpr>()
    pending.Push e
    let mutable hit = false
    while not hit && pending.Count > 0 do
        let root = pending.Pop()
        hit <-
            root |> existsIRExpr (fun n ->
                for x in nodeExtentExprs n do
                    if seen.Add x then pending.Push x
                p n)
    hit

/// `iterIRExpr` over `e` and its type channel (as `existsWithTypeChannel`).
let iterWithTypeChannel (f: IRExpr -> unit) (e: IRExpr) : unit =
    existsWithTypeChannel (fun n -> f n; false) e |> ignore

/// The extent expressions carried in a callable's parameter, return and
/// capture types (the callable's own type channel; its body's is walked with
/// the body).
let callableTypeExtentExprs (f: IRCallable) : IRExpr list =
    (f.Params |> List.collect (fun p -> typeExtentExprs p.Type))
    @ typeExtentExprs f.RetType
    @ (f.Captures |> List.collect (fun c -> typeExtentExprs c.Type))

/// The operands a module SIDE TABLE runs at a binding's site (a compound's
/// dense and mask, a sparse value, a random fill's key / parameters / weights
/// / address, a fill modulus). THE ONE DEFINITION: `OptimizeAnalysis.bindingSideOperands`
/// calls it.
let moduleSideOperands (modul: IRModule) (id: IRId) : IRExpr list =
    (match Map.tryFind id modul.CompoundInits with Some (d, m) -> [ d; m ] | None -> [])
    @ (match Map.tryFind id modul.SparseInits with Some v -> [ v ] | None -> [])
    @ (match Map.tryFind id modul.RandomInits with
       | Some (FillModulus e) -> [ e ]
       | Some (RandGen (_, key, pars, weights, address)) ->
           key :: pars
           @ (weights |> Option.map fst |> Option.toList)
           @ (address |> Option.map (fun (s, o) -> [ s; o ]) |> Option.defaultValue [])
       | None -> [])

/// What the lift carries besides the id builder: the write test of the
/// sibling order (`shapeMayWrite`, one instance per module), the names no
/// write can reach and the names that can be rebound (`assignmentCensus`).
type LiftContext =
    { Builder: IRBuilder
      MayWrite: IRExpr -> bool
      NeverAssigned: IRId -> bool
      Rebindable: IRId -> bool
      WholeRebound: IRId -> bool
      /// the names a whole assignment reaches (WholeRebound as a list)
      WholeReboundIds: IRId list
      /// Static scalar snapshots must own a copy before captured moves can free
      /// the operand. Collected per lift, then installed in MutableArrayLets.
      SnapshotCopies: System.Collections.Generic.HashSet<IRId>
      /// shapeReaches over this module's callables: (node test, answer for a
      /// call it cannot read) -> expression -> reached
      Reaches: (IRExpr -> bool) -> bool -> IRExpr -> bool
      /// the kernels of `zip` as a value, which pair the cells they get (Types.zipMemberPrefix)
      Pairs: Set<IRId>
      /// an array NAME this module binds to a value with storage (not a deferred
      /// map or an alias of one): its cells can be read one by one without
      /// evaluating a producer (`selectIntoBuffer`)
      StoredName: IRId -> bool
      /// the value of a name bound to a map or a join of maps nothing has computed
      /// (`orderJoinBounds` reads the ranges under it)
      DeferredValue: IRId -> IRExpr option
      /// the names `orderJoinBounds` gave the bounds and seeds of joins, which nothing assigns
      JoinNames: System.Collections.Generic.HashSet<IRId>
      /// the maps a join reads by a copy over those names, and the names on the way to them.
      /// One that nothing else reads is no value to make: the join was its reader
      JoinCopied: System.Collections.Generic.HashSet<IRId>
      /// the tuples, calls and subscripts standing where the C++ emitter gives an
      /// operand a temporary itself (`markOrderedRoots`), by reference: their
      /// computed `<$>` stages stay in place
      OrderedRoots: System.Collections.Generic.HashSet<IRExpr>
      /// the array operations that are a whole module binding, by reference, whose
      /// emitter computes a waiting map in an operand slot itself (`markForcingRoot`)
      ForcesOperand: System.Collections.Generic.HashSet<IRExpr>
      /// a module binding's source name, for a message
      NameOf: IRId -> string option }

/// The nodes of a root value whose COMPUTED `<$>` stages the C++ emitter binds
/// itself, one at a time and in source order (gap G590): a call that is a whole
/// statement value (genOrderedCallBinding, a function body's splitOrderedArgs),
/// and, where a statement goes through `genBinding` (`emitter`: a module
/// binding, a block's let there, a loop's body), a value tuple, through `if`
/// arms, and the base of a subscript. A tuple in an `if` arm has to keep its
/// member in sight there: `ifNeedsOrderedArms` judges it. Everywhere else the
/// lift binds the stage.
// WALKER: whitelist -- the statement positions listed above; default () = "not one", safe because the lift then binds the stage to a let ahead of the node
let rec private markOrderedRoots (roots: System.Collections.Generic.HashSet<IRExpr>) (emitter: bool) (e: IRExpr) : unit =
    match e with
    | IRLet (_, v, b) ->
        markOrderedRoots roots emitter v
        markOrderedRoots roots emitter b
    | IRForRange (_, _, _, body) -> markOrderedRoots roots true body
    // (a whole assignment of an array call binds the call to a let first)
    | IRAssign (_, (IRApp (_, _, ty) as call)) when (match stripUnits ty with ArrayElem _ -> true | _ -> false) ->
        roots.Add call |> ignore
    | IRApp _ -> roots.Add e |> ignore
    | IRIndex _ when emitter -> roots.Add e |> ignore
    | IRTuple _ | IRIf _ when emitter -> markArms roots e
    | _ -> ()
// WALKER: spine -- `if` arms and nested tuples; default () = a leaf, whose own operands the lift binds
and private markArms (roots: System.Collections.Generic.HashSet<IRExpr>) (e: IRExpr) : unit =
    match e with
    | IRTuple es ->
        roots.Add e |> ignore
        es |> List.iter (markArms roots)
    | IRIf (_, t, f) ->
        markArms roots t
        markArms roots f
    | _ -> ()

/// A module binding's value, or the mask of a module `compound`, whose emitter
/// computes its waiting operands (CodeGenBinding.forceDeferredArrayInput).
let private markForcingRoot (roots: System.Collections.Generic.HashSet<IRExpr>) (value: IRExpr) : unit =
    match (match value with IRCompute v -> v | v -> v) with
    | IRMask _ | IRSort _ | IRUnique _ | IRIntersect _ | IRUnion _ | IRTranspose _ | IRDecompact _
    | IRStack _ | IRJoin _ | IRSubset _ | IRArrayNegate _ | IRArrayConjugate _ as operation -> roots.Add operation |> ignore
    | _ -> ()

/// The storage an assignment target writes: the name at the root of an
/// element, field or member write (`a(i) = ..`, `s.f = ..`, `x = ..`).
// WALKER: spine -- follows an assignment target's index / field / member spine to its root name; default None = "no named root" (a parameter or a computed target), safe because the only consumer (assignmentCensus) then neither clears it nor calls it rebindable: a scalar it does not clear stays unstable, and a rebound function or tuple always has a named root (an assignment `x = ..` targets a name)
let rec private assignmentRootOf (target: IRExpr) : IRId option =
    match target with
    | IRVar (id, _) -> Some id
    | IRIndex (a, _, _) | IRFieldAccess (a, _) | IRTupleProj (a, _, _) -> assignmentRootOf a
    | _ -> None

/// Three answers about the module's names, from one walk of every binding value
/// and callable body. NEVER ASSIGNED: bound here (a module binding, a `let`, a
/// callable's parameter, a loop variable, a match pattern variable) and never
/// the root of an assignment target anywhere in the module -- a callee's write
/// to a captured `let mut` is an assignment in the callee's body, and the
/// module's callables are all read; a name bound elsewhere (another module's
/// binding) is not cleared. REBINDABLE: the root of some assignment target in
/// the module (LEAD.md L10: reading such a name is an evaluation, read where it
/// is written); a callable's own name and a parameter never are. (A module
/// binding's `IsMutable` cannot tell a `let mut`: Lowering sets it on every
/// top-level binding, which its own scope may reassign -- functions/235's lambda
/// `h` carried it. A write to this module's binding from another module's
/// callable is not seen here.) WHOLE REBOUND: the target of a whole
/// assignment `x = ..` somewhere in the module -- the one write that changes
/// which storage an ARRAY name reads (an element write does not).
///
/// The walk covers every binding's value AND its side-table operands
/// (`moduleSideOperands`), every callable's body AND its parameter / return /
/// capture types, each with its type channel (`iterWithTypeChannel`).
let assignmentCensus (modul: IRModule) : (IRId -> bool) * (IRId -> bool) * (IRId -> bool) * IRId list =
    let bound = System.Collections.Generic.HashSet<IRId>()
    let assigned = System.Collections.Generic.HashSet<IRId>()
    let wholeAssigned = System.Collections.Generic.HashSet<IRId>()
    let note (e: IRExpr) =
        iterWithTypeChannel (fun n ->
            match n with
            | IRLet (id, _, _) -> bound.Add id |> ignore
            | IRForRange (v, _, _, _) -> bound.Add v |> ignore
            | IRMatch (_, cases) -> for c in cases do for v in patternBoundIds c.Pattern do bound.Add v |> ignore
            | IRAssign (IRVar (id, _), _) ->
                assigned.Add id |> ignore
                wholeAssigned.Add id |> ignore
            | IRAssign (target, _) ->
                (match assignmentRootOf target with
                 | Some id -> assigned.Add id |> ignore
                 | None -> ())
            | _ -> ()) e
    for b in modul.Bindings do
        bound.Add b.Id |> ignore
        note b.Value
        for op in moduleSideOperands modul b.Id do note op
    for f in modul.Functions do
        // a callable's own name is bound here and never assigned
        bound.Add f.Id |> ignore
        for p in f.Params do bound.Add p.VarId |> ignore
        note f.Body
        for x in callableTypeExtentExprs f do note x
    let neverAssigned (id: IRId) = bound.Contains id && not (assigned.Contains id)
    let rebindable (id: IRId) = assigned.Contains id
    let wholeRebound (id: IRId) = wholeAssigned.Contains id
    (neverAssigned, rebindable, wholeRebound, List.ofSeq wholeAssigned)

/// THE CONSERVATIVE SHAPE TEST behind the sibling order: may evaluating `e`
/// write storage (or print)? True for an assignment, a display emission, a
/// call of anything but one of the module's callables or an object_for loop
/// application (a callback, a let-bound lambda, a function value: unknown, so
/// it counts), a function VALUE that is not one of the module's callables,
/// and a module callable that `e` calls or names -- a callee, a map's, fold's
/// or loop's kernel -- whose body is true by the same test (an assignment
/// anywhere in a reachable body counts, a write through a `mut` parameter
/// included). This is a shape test, not the write analysis
/// (`Optimize.scheduleMayWriteIn`, which compiles after this file): it answers
/// at least as often, and a true answer only binds an earlier operand to a
/// `let` in its own source position.
///
/// THE CHANNELS IT WALKS: the expression's nodes (`existsIRExpr`); the TYPE
/// CHANNEL -- every extent expression a type or index record in it carries,
/// to completion (`existsWithTypeChannel`: `method_for(0..bump(cnt))` writes
/// in its range's extent); and, for every module callable reached (called or
/// named), its body with its type channel and the extents of its parameter,
/// return and capture types (`callableTypeExtentExprs`). A module binding's
/// side-table operands run at the binding's own statement, not where the name
/// is read, so a read of the name does not reach them.
/// `shapeReaches`: the same walk with the node test a parameter -- does evaluating
/// `e` reach a node `isHit` accepts, in `e`, its type channel or a module callable
/// it calls or names? `unknownHits` is the answer for a call or function value it
/// cannot read. `shapeMayWrite` is its instance for assignments and display.
/// `shapeReachesThrough` also reads a call through a FUNCTION-VALUED PARAMETER
/// (or a capture of one) through what the program passes for it: `callbacks
/// id` is the argument expressions every call site passes for that parameter
/// (the callback table, `OptimizeAnalysis.callbackTable`, as the write
/// analysis joins it; None for a name the table does not resolve). Every
/// candidate is joined; a name the table does not resolve, or a candidate it
/// cannot read, still answers `unknownHits`. `shapeReaches` is it with no
/// table.
let shapeReachesThrough (callbacks: IRId -> IRExpr list option) (callables: IRCallable list) (isHit: IRExpr -> bool) (unknownHits: bool) : IRExpr -> bool =
    let bodies =
        callables
        |> List.map (fun f -> (f.Id, IRSequence (f.Body :: callableTypeExtentExprs f)))
        |> Map.ofList
    let known = System.Collections.Generic.Dictionary<IRId, bool>()
    // WALKER: channel -- the per-node callback of existsWithTypeChannel (the generic existsIRExpr descent plus every type-carried extent); default false = "this node is not itself a write", safe because the walker still visits every child and every extent of the node
    let rec writes (visiting: Set<IRId>) (e: IRExpr) : bool =
        e |> existsWithTypeChannel (fun n ->
            match n with
            | _ when isHit n -> true
            | IRApp (IRObjectFor _, _, _) -> false
            | IRApp (IRVar (fid, _), _, _) when bodies.ContainsKey fid -> kernelWrites visiting fid
            // a call through a callback: its head (visited below) answers
            | IRApp (IRVar (pid, _), _, _) when (callbacks pid).IsSome -> false
            | IRApp _ -> unknownHits
            | IRVar (id, _) when bodies.ContainsKey id -> kernelWrites visiting id
            | IRVar (id, _) when (callbacks id).IsSome -> callbackWrites visiting id
            | IRVar (_, ty) | IRParam (_, _, ty) ->
                (match stripUnits ty with
                 | FuncElem _ -> unknownHits
                 | _ -> false)
            | _ -> false)
    // every value the program passes for the callback, joined; a callback met
    // again inside its own candidates adds nothing new
    and callbackWrites (visiting: Set<IRId>) (id: IRId) : bool =
        if visiting.Contains id then false
        else (callbacks id).Value |> List.exists (writes (visiting.Add id))
    // a body reached again through its own kernels adds nothing new (a call
    // in it already answered true); only an answer computed outside such a
    // cycle, or a true one, is remembered
    and kernelWrites (visiting: Set<IRId>) (id: IRId) : bool =
        match known.TryGetValue id with
        | true, w -> w
        | _ when visiting.Contains id -> false
        | _ ->
            let w = writes (visiting.Add id) bodies[id]
            if w || visiting.IsEmpty then known[id] <- w
            w
    writes Set.empty

/// `shapeReachesThrough` with no callback table: a call through a
/// function-valued parameter answers `unknownHits`.
let shapeReaches (callables: IRCallable list) (isHit: IRExpr -> bool) (unknownHits: bool) : IRExpr -> bool =
    shapeReachesThrough (fun _ -> None) callables isHit unknownHits

/// The write test of the sibling order: `shapeReaches` for an assignment or a
/// display emission, an unreadable call counting as one.
let shapeMayWrite (callables: IRCallable list) : IRExpr -> bool =
    shapeReaches callables (fun n -> match n with IRAssign _ | IRDisplayEmit _ -> true | _ -> false) true

let private isScalarValued (e: IRExpr) : bool =
    match stripUnits (typeOf e) with
    | ArrayElem _ | FuncElem _ | IRTTuple _ -> false
    | _ -> true

/// An earlier sibling that may stay in place when a later one is lifted: its
/// value cannot depend on WHEN it is evaluated against a write, and it writes
/// nothing -- a literal, a parameter (a scalar one is immutable, an array one
/// is passed as the storage itself), a name of an array no WHOLE assignment
/// reaches (`LiftContext.WholeRebound`: an element write does not change
/// which storage the name reads, `arr = [7]` does), a name of a function or a
/// tuple that cannot be rebound (`LiftContext.Rebindable`: a callable's own
/// name, a parameter, a name no assignment reaches; a rebound tuple is never a
/// deferred one, the borrow rule refuses rebinding those), a deferred form (it has no value of its own until it is
/// forced, and binding it would make it a named deferred value), a scalar name
/// of this module that no assignment reaches (`LiftContext.NeverAssigned`), an
/// extent read of a stable name, and scalar arithmetic over these. THE TYPE
/// CHANNEL: a node that EVALUATES the extents its type or index records carry
/// -- a range (virtual: `0..(cnt(0) + 2)` reads cnt where it is forced), a
/// typed zero or unseeded seed (allocated by those extents) -- is stable only
/// when every such extent is. Reading a NAME or a parameter evaluates no
/// extent (the storage, the closure or the tuple carries its own in every
/// lane), so a name's type channel does not make it unstable; scalar
/// arithmetic carries no type. Any other name is not one: a callee may write a
/// captured `let mut`.
// WALKER: whitelist -- clears literals, parameters, reference-like names, deferred forms and scalar arithmetic over cleared leaves; default false = "bind it in its source position", safe because binding an earlier operand to a let ahead of the later lifts evaluates it where the reference reading does
let rec isOrderStable (lc: LiftContext) (e: IRExpr) : bool =
    let extentsStable () = nodeExtentExprs e |> List.forall (isOrderStable lc)
    match e with
    | IRLit _ | IRNth | IROpaqueExtent | IRParam _ -> true
    | IRZero _ | IRUnseededSeed _ -> extentsStable ()
    | IRRange (_, off) -> extentsStable () && (off |> Option.forall (isOrderStable lc))
    | IRVar (id, ty) ->
        (match stripUnits ty with
         | ArrayElem _ -> not (lc.WholeRebound id)
         | FuncElem _ | IRTTuple _ -> not (lc.Rebindable id)
         | IRTScalar _ | IRTIdxTagged _ | IRTNamed _ -> lc.NeverAssigned id
         // a generic or not-yet-resolved type (a monomorphized lambda's name):
         // not a scalar snapshot, so only a rebinding makes it unstable
         | _ -> not (lc.Rebindable id))
    | IRExtent (a, _) -> isOrderStable lc a
    | IRBinOp (_, _, l, r, _) -> isScalarValued e && isOrderStable lc l && isOrderStable lc r
    | IRUnaryOp (_, x) -> isScalarValued e && isOrderStable lc x
    | e -> isDeferredValueForm e

/// A RANGE whose extent or offset expression is not order-stable, with those
/// expressions bound to `let`s first (the offset, then each extent) and the
/// range rebuilt over the bound names. Binding the range itself does not fix
/// when its extent is read: the interpreter keeps a range virtual and reads
/// its extent where the range is FORCED (`Interp.Core.evalExpr`'s IRRange arm
/// answers a suspended value), so `h5(0..(cnt(0) + 2), <map writing cnt>)`
/// read cnt after the write there. Any other expression is returned as it is.
let private stabilizeRange (lc: LiftContext) (e: IRExpr) : (IRId * IRType * IRExpr) list * IRExpr =
    let bindOne (x: IRExpr) =
        if isOrderStable lc x then ([], x)
        else
            let id = lc.Builder.FreshId()
            let ty = typeOf x
            ([ (id, ty, x) ], IRVar (id, ty))
    match e with
    | IRRange (ixs, off) when not (isOrderStable lc e) ->
        let (offBinds, off') =
            match off with
            | Some o -> let (b, o') = bindOne o in (b, Some o')
            | None -> ([], None)
        let (extBinds, ixs') =
            ixs |> List.fold (fun (accB, accI) (ix: IRIndexType) ->
                let (b, x') = bindOne ix.Extent
                (accB @ b, accI @ [ { ix with Extent = x' } ])) ([], [])
        (offBinds @ extBinds, IRRange (ixs', off'))
    | _ -> ([], e)

/// An ARRAY name that is not order-stable (a whole assignment reaches it) and
/// that no lane-safe `let` can hold:
/// `let t = arr` inside an expression is an ALIAS in the C++ lane and the
/// interpreter but a COPY in the LLVM lane (probe z01: `rd3(cnt, bump(cnt),
/// <lifted map>)` with cnt bound read 4001 there, 4011 elsewhere), so an
/// element write through a `mut` parameter would miss the bound copy. Such a
/// name is never bound, and a later operand that may write is then not moved
/// ahead of it (`orderLiftedSiblings`). Looks through tuple members and
/// literal elements, which are bound member by member.
// WALKER: spine -- descends tuple members and literal elements to an array name; default false = "not an unbindable array name", safe because every other residual pinResidual binds whole
let rec private holdsUnbindableArrayName (lc: LiftContext) (e: IRExpr) : bool =
    match e with
    | IRVar (_, ty) when (match stripUnits ty with ArrayElem _ -> true | _ -> false) -> not (isOrderStable lc e)
    | IRTuple es | IRArrayLit (es, _) -> es |> List.exists (holdsUnbindableArrayName lc)
    | _ -> false

/// The array names `holdsUnbindableArrayName` finds, by id.
// WALKER: spine -- descends tuple members and literal elements to an array name; default [] = "no unbindable array name", the same spine as holdsUnbindableArrayName
let rec private unbindableArrayNamesIn (lc: LiftContext) (e: IRExpr) : IRId list =
    match e with
    | IRVar (id, ty) when (match stripUnits ty with ArrayElem _ -> true | _ -> false) ->
        if isOrderStable lc e then [] else [ id ]
    | IRTuple es | IRArrayLit (es, _) -> es |> List.collect (unbindableArrayNamesIn lc)
    | _ -> []

/// Where the first whole assignment to `arr` that running `writers` reaches is
/// written: the walk of the rule that refused it, stopped at the assignment.
/// noSpan when only a call the walk cannot read counted as one.
let private rebindingSpan (lc: LiftContext) (arr: IRId) (writers: IRExpr list) : Blade.Ast.Span =
    let mutable found = Blade.Ast.noSpan
    let isRebinding (n: IRExpr) =
        match n with
        | IRAssignAt (IRVar (id, _), _, loc) when id = arr ->
            if found.StartLine = 0 then found <- loc.Span
            true
        | _ -> false
    writers |> List.exists (fun w -> lc.Reaches isRebinding false w && found.StartLine > 0) |> ignore
    found

/// THE REFUSAL OF LEAD.md L20 (BL6002): an array name that a whole assignment
/// rebinds cannot be held in place by any lane-safe `let`, so the two shapes in
/// which the lift would evaluate the rebinding before a read of the name that
/// precedes it in the source (or a read that follows it after it) are refused.
/// Raised at the rebinding itself when `writers` -- the expressions that may
/// run it -- lead to one the walk reads (G305), else without a span:
/// `liftInlineFormsModuleIn` places it against the declaration being lifted.
let private refuseRebinding (lc: LiftContext) (arr: IRId) (writers: IRExpr list) (where: string -> string) : 'a =
    let name = lc.NameOf arr |> Option.defaultValue "the array"
    Blade.Failure.refuse
        (Blade.Diagnostics.mkError "BL6002" Blade.Diagnostics.PhIRValidate (rebindingSpan lc arr writers)
            $"`{name}` is rebound by a whole assignment (`{name} = ...`) {where name}"
         |> Blade.Diagnostics.withNote
            $"help: give the rebinding its own statement, or read a copy first (`let a0 = {name} |> compute`) and use `a0` in the expression")

let private refuseRebindingBesideRead (lc: LiftContext) (arr: IRId) (writers: IRExpr list) : 'a =
    refuseRebinding lc arr writers (fun name ->
        $"in one operand of an expression while another operand reads `{name}`: the operands cannot be evaluated in source order around that rebinding in every lane")

/// THE TWO SHAPES (LEAD.md L20), checked where the sibling order is decided:
///   (1) an operand's own hoisted statements whole-assign (`x = ..`, directly or
///       in a module callable they reach) an array name an EARLIER operand reads
///       in place (`rd(arr, { arr = [7]; 0 })`);
///   (2) a writing operand stays in place behind such a name (`blocked`), it may
///       whole-assign an array name, and something hoisted out of a LATER operand
///       reads that same name (`rd3(arr3, swap3(), method_for(arr3) <@> k |>
///       compute)`).
/// A call the walk cannot read counts as an assignment; a read must be seen.
let private refuseUnorderableRebindings (lc: LiftContext) (children: ((IRId * IRType * IRExpr) list * IRExpr) list) (heldBefore: IRId list list) (held: bool list) (pinned: bool list) : unit =
    let assignsWhole (x: IRId) =
        lc.Reaches (fun n -> match n with IRAssign (IRVar (id, _), _) -> id = x | _ -> false) true
    let reads (x: IRId) =
        lc.Reaches (fun n -> match n with IRVar (id, _) -> id = x | _ -> false) false
    let arr = Array.ofList children
    let pins = Array.ofList pinned
    // (1)
    for k in 0 .. arr.Length - 1 do
        let (binds, _) = arr[k]
        if not binds.IsEmpty then
            for x in heldBefore[k] do
                match binds |> List.filter (fun (_, _, v) -> assignsWhole x v) with
                | [] -> ()
                | writers -> refuseRebindingBesideRead lc x (writers |> List.map (fun (_, _, v) -> v))
    // (2)
    held |> List.iteri (fun j isHeld ->
        if isHeld then
            let (_, writer) = arr[j]
            // what is evaluated ahead of the writer: later operands' hoisted lets
            // and their residuals the order binds
            let laterHoisted =
                [ for k in j + 1 .. arr.Length - 1 do
                    yield! (fst arr[k] |> List.map (fun (_, _, v) -> v))
                    if pins[k] then yield snd arr[k] ]
            for x in lc.WholeReboundIds do
                if assignsWhole x writer && laterHoisted |> List.exists (reads x) then
                    refuseRebindingBesideRead lc x [ writer ])

/// A THIRD SHAPE of the same refusal (decision-6 reviewer N1, lane i2): a FOLD
/// whose kernel or seed may whole-assign an array name the fold traverses
/// (`reduce(arr, lambda(a, b) -> a + b + swp(0))`, `reduce(arr, (+), swp(0))`
/// with swp rebinding arr; a reduce over a deferred computation reading arr
/// likewise). The reference reading takes the operand's storage first and
/// traverses it; the C++ lane's fold emitters (serial, laned, team, compact,
/// streaming) read the operand by its NAME inside the traversal, after the seed
/// and between kernel calls, so they traversed the new array (33 for 6), and no
/// lane-safe `let` can hold the name ahead of the fold (L20: an alias in the C++
/// lane and the interpreter, a copy in the LLVM lane). Refused at the exact
/// condition: the traversed operand reads a name a whole assignment reaches, and
/// the kernel or the seed may assign that name. A call through a function-valued
/// parameter is read through what the program passes for it (the callback table,
/// `LiftContext.Reaches`); only a callee the walk cannot read at all counts as an
/// assignment (the reviewer's j06: `reduce(arr, lambda(p, q) -> f(p, q))` with
/// every `f` passed a pure lambda is a value, j08 with one that rebinds `arr` is
/// refused). Over a deferred computation, the computation's own kernels count
/// with the fold's (`reduce(method_for(arr) <@> k, (+))`, k rebinding arr).
/// The callables a deferred computation runs per cell: every apply's kernel and
/// loop object, every composed apply's composition, through the join / fusion
/// tree and the let chains the lift wrapped around its members. Not its array
/// operands: those are evaluated before the traversal.
/// The callables an apply runs per cell: its kernel, and an object_for loop's
/// kernel. Not its loop's provenance arrays (a method_for carries its operands
/// there too: they are evaluated before the traversal).
let private applyKernels (info: ApplyInfo) : IRExpr list =
    info.Kernel :: (match info.Loop with IRObjectFor oi -> [ oi.Kernel ] | _ -> [])

// WALKER: spine -- descends the computation tree a fused fold folds (apply, composed apply, fusion, parallel, compute, let bodies); default [] = "no kernel of this computation", safe because the only consumer (refuseFoldRebindingItsOperand) also judges the fold's own kernel and seed, and an operand that is not a computation is evaluated before the fold
let rec private computationKernels (comp: IRExpr) : IRExpr list =
    match comp with
    | IRApplyCombinator info -> applyKernels info
    | IRComposeApply info -> [ info.Composition ]
    | IRFusion (a, b) | IRParallel (a, b, _) | IRChoice (a, b) | IRFallback (a, b) -> computationKernels a @ computationKernels b
    | IRFunctorMap (f, c) -> f :: computationKernels c
    | IRGuard (_, c) | IRCompute c -> computationKernels c
    | IRLet (_, _, body) -> computationKernels body
    | _ -> []

/// The arrays a deferred computation traverses: every apply's operands, every
/// composed apply's inputs, through the same tree as `computationKernels`, and
/// the values of the lets the lift wrapped around its members (a snapshot's
/// name). Not its kernels: a name a kernel binds and rebinds for itself (a
/// kernel-local `let mut out`) is not traversed by the fold.
// WALKER: spine -- the same computation tree as computationKernels; default [ comp ] = "an operand evaluated as it stands", safe because the consumer then judges the whole expression, which can only answer yes more often
let rec private computationOperands (comp: IRExpr) : IRExpr list =
    match comp with
    | IRApplyCombinator info -> info.Arrays
    | IRComposeApply info -> info.InputArrays
    | IRFusion (a, b) | IRParallel (a, b, _) | IRChoice (a, b) | IRFallback (a, b) -> computationOperands a @ computationOperands b
    | IRFunctorMap (_, c) | IRGuard (_, c) | IRCompute c -> computationOperands c
    | IRLet (_, v, body) -> v :: computationOperands body
    | _ -> [ comp ]

/// A FOLDED computation's array operands that have no inline rendering (a mask,
/// a sort, ...): a map's own let materializes them beside the output, but a fold
/// that streams the map has no such let, so the nest read an `arr<i>` nothing
/// declared and `reduce(Int64(mask(xs, p)), (+))` ended in BL9002 (G458). Each
/// is bound ahead of the fold -- the operand stage, before the seed -- in
/// operand order. Only the traversed operands of the fold's own maps: a choice
/// or a guard decides at run time whether its side runs, and keeps it.
// WALKER: rule -- every other computation keeps its operands where they are (a choice or guard side may not run), safe because an operand left in place is the form every other map already has
let rec private hoistFoldedOperands (builder: IRBuilder) (comp: IRExpr) : (IRId * IRType * IRExpr) list * IRExpr =
    let hoistArrays (arrays: IRExpr list) =
        let parts =
            arrays |> List.map (fun a ->
                if isStatementShaped a then
                    let id = builder.FreshId()
                    let ty = typeOf a
                    ([ (id, ty, a) ], IRVar (id, ty))
                else ([], a))
        (parts |> List.collect fst, parts |> List.map snd)
    let both a b rebuild =
        let (ba, a') = hoistFoldedOperands builder a
        let (bb, b') = hoistFoldedOperands builder b
        (ba @ bb, rebuild (a', b'))
    match comp with
    | IRApplyCombinator info ->
        let (binds, arrays) = hoistArrays info.Arrays
        (binds, (if binds.IsEmpty then comp else IRApplyCombinator { info with Arrays = arrays }))
    | IRComposeApply info ->
        let (binds, arrays) = hoistArrays info.InputArrays
        (binds, (if binds.IsEmpty then comp else IRComposeApply { info with InputArrays = arrays }))
    | IRFunctorMap (f, c) ->
        let (binds, c') = hoistFoldedOperands builder c
        (binds, (if binds.IsEmpty then comp else IRFunctorMap (f, c')))
    | IRFusion (a, b) -> both a b IRFusion
    | IRParallel (a, b, x) -> both a b (fun (a', b') -> IRParallel (a', b', x))
    // (an operand of an operand was hoisted here already, as in
    // `reduce(Int64(mask(xs + 1.0, p)), (+))`: the operand stage starts with it)
    | IRLet _ ->
        let (outer, tail) = peelLetChain comp
        let (binds, tail') = hoistFoldedOperands builder tail
        if binds.IsEmpty then ([], comp) else (outer @ binds, tail')
    | _ -> ([], comp)

let private refuseFoldRebindingItsOperand (lc: LiftContext) (operands: IRExpr list) (kernelAndSeed: IRExpr list) : unit =
    let reads (x: IRId) =
        lc.Reaches (fun n ->
            match n with
            | IRVar (id, ty) -> id = x && (match stripUnits ty with ArrayElem _ -> true | _ -> false)
            | _ -> false) false
    let assignsWhole (x: IRId) =
        lc.Reaches (fun n -> match n with IRAssign (IRVar (id, _), _) -> id = x | _ -> false) true
    for x in lc.WholeReboundIds do
        if operands |> List.exists (reads x) && kernelAndSeed |> List.exists (assignsWhole x) then
            refuseRebinding lc x kernelAndSeed (fun name ->
                $"by a callable a fold runs while it traverses `{name}` (its kernel, its seed, or a kernel of the computation it folds): the fold traverses the storage `{name}` held when the fold began, which no lane can keep while the rebinding runs inside the traversal")

/// `s.v(i) op= w` STORES INTO THE CELL IT READ (formalism 2.4). A `w` that may
/// rebind the field holding the array, or the struct whole, leaves that cell in the
/// old array while the store names the new one (gap G799; it read the old array and
/// stored into the new). An array NAMED by a variable is kept by the checker, in a
/// let the store goes through (TypeCheckInfer's `mayBeRebound`); one held by a field
/// is not, and no lane-safe `let` holds an array name (`holdsUnbindableArrayName`),
/// so the shape is refused. The parser gives a compound assignment and its operator
/// ONE span, which a written-out `s.v(i) = s.v(i) + w` never has: that one reads and
/// stores where it says so.
let private refuseCompoundRebindingItsArray (lc: LiftContext) (assign: IRExpr) : unit =
    match assign with
    | IRAssignAt (IRIndex (arr, _, _), IRBinOp (_, _, _, v, opLoc), loc)
            when loc.Span.StartLine > 0 && loc.Span = opLoc.Span ->
        // WALKER: spine -- an array target's name and field path; default None = "no named array", safe because a computed base is evaluated once and names nothing a rebinding could change
        let rec fieldPath (e: IRExpr) =
            match e with
            | IRVar (id, _) -> Some (id, [])
            | IRFieldAccess (o, f) -> fieldPath o |> Option.map (fun (id, path) -> (id, path @ [ f ]))
            | IRIndex (a, _, _) -> fieldPath a
            | _ -> None
        (match fieldPath arr with
         | None -> ()
         | Some (root, path) ->
             let rebinds (n: IRExpr) =
                 match n with
                 | IRAssign (IRVar (id, _), _) -> id = root
                 | IRAssign (IRFieldAccess _ as t, _) ->
                     (match fieldPath t with
                      | Some (id, p) -> id = root && p.Length <= path.Length && List.take p.Length path = p
                      | None -> false)
                 | _ -> false
             // a call the walk cannot read counts only when the module rebinds the
             // name whole somewhere (a field store alone does not say which field)
             if lc.Rebindable root && lc.Reaches rebinds (lc.WholeRebound root) v then
                 refuseRebinding lc root [ v ] (fun name ->
                     $"in the value of a compound assignment to a cell of `{name}`: the cell is read before that value runs and stored after it, so it would be read from one array and stored into another"))
    | _ -> ()

/// THE TRAVERSAL SNAPSHOT (the reviewer's third pass, T3). An operation that
/// traverses an ARRAY NAME while running a callable of the program -- a sort
/// key, a mask predicate, a map's kernel, a composed object's stages -- reads
/// the storage the name held when the operation began (the reference reading
/// evaluates the operand first), and a callable that rebinds the name
/// (`arr = [9, 9, 9]`) does not change what is traversed. The C++ lane's
/// emitters read the operand by its NAME inside the traversal (the sort's key
/// comparator and gather, a loop nest's per-row peel; only the flat elementwise
/// map took the pool pointer before its loop), so `sort(arr, lambda(v) -> { arr
/// = [9, 9, 9]; 0 - v })` sorted the new array. Such an operand is bound to a
/// `let` ahead of the operation, which every lane evaluates there: the
/// operation traverses the bound name, the callables keep reading `arr` itself.
/// Static rank-one scalar snapshots are marked as owned copies (G417). Other
/// snapshots remain aliases in C++/the interpreter and copies in LLVM (L20).
/// (A `compound(dense, mask)` traverses its DENSE operand too, after the mask:
/// `liftInlineFormsModuleWith` snapshots that name against the mask, G410.)
/// These agree only in the absence of an element write to the
/// traversed storage during the traversal: a callable that may also write
/// ELEMENTS of the name is refused (BL6002), the one shape no lane-safe `let`
/// holds. The condition: the operand IS the name, a whole assignment reaches the
/// name, and some callable may assign it (read through the callback table).
let private snapshotTraversedNames (lc: LiftContext) (callables: IRExpr list) (operands: IRExpr list) : (IRId * IRType * IRExpr) list * IRExpr list =
    let assignsWhole (x: IRId) =
        lc.Reaches (fun n -> match n with IRAssign (IRVar (id, _), _) -> id = x | _ -> false) true
    let writesElements (x: IRId) =
        lc.Reaches (fun n ->
            match n with
            | IRAssign (IRVar _, _) -> false
            | IRAssign (target, _) -> assignmentRootOf target = Some x
            | _ -> false) true
    // one bound name per traversed name: an operand repeated in one operation
    // (`method_for(arr, arr)`) stays one array, as its storage deduction reads it
    let bound = System.Collections.Generic.Dictionary<IRId, IRId>()
    let placed =
        operands |> List.map (fun op ->
            match op with
            | IRVar (x, ty) when bound.ContainsKey x -> ([], IRVar (bound[x], ty))
            | IRVar (x, ty) when (match stripUnits ty with ArrayElem _ -> true | _ -> false)
                                 && lc.WholeRebound x && callables |> List.exists (assignsWhole x) ->
                if callables |> List.exists (writesElements x) then
                    refuseRebinding lc x callables (fun name ->
                        $"and its elements are written by a callable that runs while an operation traverses `{name}`: the traversal reads the storage `{name}` held when it began, and no lane-safe `let` holds that storage against an element write")
                let id = lc.Builder.FreshId()
                bound[x] <- id
                // G417: a borrowed wrapper pins the first pool while every key
                // call replaces the original. A static rank-one scalar copy
                // disconnects the traversal from ALL subsequent replacements.
                // Other layouts retain the borrowed snapshot and decline moves.
                let copyable =
                    match stripUnits ty with
                    | ArrayElem at when not at.IsVirtual ->
                        let scalar =
                            match stripUnits at.ElemType with
                            | IRTScalar _ -> true
                            | _ -> false
                        let plainStatic =
                            match at.IndexTypes with
                            | [ix] when ix.IxKind = IxKPlain && ix.Symmetry = SymNone
                                        && ix.Rank = 1 && ix.Dependencies.IsEmpty ->
                                match ix.Extent with
                                | IRLit (IRLitInt n) -> n > 0L
                                | _ -> false
                            | _ -> false
                        scalar && plainStatic
                    | _ -> false
                if copyable then lc.SnapshotCopies.Add id |> ignore
                ([ (id, ty, op) ], IRVar (id, ty))
            | _ -> ([], op))
    (placed |> List.collect fst, placed |> List.map snd)

/// Bind an earlier sibling's residual to a `let` in its source position. A
/// tuple or an array literal is not bound whole: its members are, left to
/// right (a tuple keeps its shape for the member-ordered and deferred-tuple
/// judgments; a literal keeps the nesting `genArrayLiteral` measures). An
/// ARRAY-valued element of a literal that is not itself a literal (a row of the
/// rank-raising literal, a call returning a row) is bound like any operand: a
/// named row is the spelling `[a, b]` already takes.
// WALKER: spine -- descends tuple members and literal elements; default = "bind the residual whole" (or leave a stable one), safe because a bound residual is evaluated exactly once, in its source position
let rec private pinResidual (lc: LiftContext) (e: IRExpr) : (IRId * IRType * IRExpr) list * IRExpr =
    if isOrderStable lc e then ([], e)
    else
        match e with
        | IRTuple es ->
            let (b, es') = pinAll lc es
            (b, IRTuple es')
        | IRArrayLit (es, ty) ->
            let (b, es') = pinAll lc es
            (b, IRArrayLit (es', ty))
        // A range is a virtual array: what makes it unstable is an extent or
        // offset expression, which is bound in place (`stabilizeRange`); the
        // range itself then reads only bound names and stays where it is.
        | IRRange _ -> stabilizeRange lc e
        // an array name: no lane-safe `let` holds one (`holdsUnbindableArrayName`)
        | IRVar (_, ty) when (match stripUnits ty with ArrayElem _ -> true | _ -> false) -> ([], e)
        | _ ->
            let id = lc.Builder.FreshId()
            let ty = typeOf e
            ([ (id, ty, e) ], IRVar (id, ty))

// members left to right; after a member holding an array name no `let` can
// hold, a member that may write stays in place (not moved ahead of it)
and private pinAll (lc: LiftContext) (es: IRExpr list) : (IRId * IRType * IRExpr) list * IRExpr list =
    let (binds, members, _) =
        es |> List.fold (fun (accB, accE, blocked) e ->
            let (b, e') = if blocked && lc.MayWrite e then ([], e) else pinResidual lc e
            (accB @ b, accE @ [e'], blocked || holdsUnbindableArrayName lc e)) ([], [], false)
    (binds, members)

/// THE SIBLING ORDER. `children` are the operands of one node in source order,
/// each as the lift left it: the lets it hoisted and its residual. An earlier
/// residual that is not `isOrderStable` is bound to a `let` (`pinResidual`),
/// after its own lets and before every later operand's, when some later
/// operand hoisted a `let` and either that residual or a later hoisted value
/// (or bound residual) may write (`LiftContext.MayWrite`). Decided right to
/// left, so a bound residual counts as a later hoisted value for the ones
/// before it. When nothing is bound the answer is the plain concatenation the
/// lift always produced.
///
/// `pinEvery`: the node is about to be rebuilt in another order, so every
/// residual that is not `isOrderStable` is bound, the last one included.
let private orderLiftedSiblingsWith (pinEvery: bool) (lc: LiftContext) (children: ((IRId * IRType * IRExpr) list * IRExpr) list) : (IRId * IRType * IRExpr) list * IRExpr list =
    // per operand: does an EARLIER residual hold an array name no `let` can
    // hold? Then a writing residual must not be moved ahead of it (a whole
    // rebinding would be read before the name), and stays in place.
    let unbindableBefore =
        children
        |> List.scan (fun acc (_, residual) -> acc || holdsUnbindableArrayName lc residual) false
        |> List.take children.Length
    // per operand: (bind its residual, a later operand may write, held in
    // place behind such a name although it would be bound)
    let (decisions, _, _) =
        List.foldBack (fun ((binds: (IRId * IRType * IRExpr) list, residual: IRExpr), blocked: bool) (decisions, bindsAfter, writingAfter) ->
            let wanted =
                bindsAfter
                && not (isOrderStable lc residual)
                && (writingAfter || lc.MayWrite residual)
            let isHeld = wanted && blocked && lc.MayWrite residual
            let pin = wanted && not isHeld
            let bindsAfter' = bindsAfter || pin || not binds.IsEmpty
            let writingAfter' =
                writingAfter
                || (pin && lc.MayWrite residual)
                || binds |> List.exists (fun (_, _, v) -> lc.MayWrite v)
            ((pin, writingAfter, isHeld) :: decisions, bindsAfter', writingAfter')) (List.zip children unbindableBefore) ([], pinEvery, pinEvery)
    // the two shapes no lane can order (LEAD.md L20) are refused, only where
    // an unbindable array name precedes something
    if unbindableBefore |> List.exists id then
        let heldBefore =
            children
            |> List.scan (fun acc (_, residual) -> acc @ unbindableArrayNamesIn lc residual) []
            |> List.take children.Length
        refuseUnorderableRebindings lc children heldBefore
            (decisions |> List.map (fun (_, _, h) -> h)) (decisions |> List.map (fun (p, _, _) -> p))
    // A RANGE an operand's own lift bound (a call argument `0..(cnt(0) + 2)`)
    // is still read where it is forced; when a later operand may write, its
    // unstable extent is bound in place too (`stabilizeRange`).
    let stabilizeBound (binds: (IRId * IRType * IRExpr) list) =
        binds |> List.collect (fun (id, ty, v) ->
            match v with
            | IRRange _ ->
                let (b, v') = stabilizeRange lc v
                b @ [ (id, ty, v') ]
            | _ -> [ (id, ty, v) ])
    List.zip children decisions
    |> List.fold (fun (accB, accE) ((binds, residual), (pin, writingAfter, _)) ->
        let binds = if writingAfter then stabilizeBound binds else binds
        if pin then
            let (b, r) = pinResidual lc residual
            (accB @ binds @ b, accE @ [r])
        else (accB @ binds, accE @ [residual])) ([], [])

/// Operands in source order, evaluated in it.
let orderLiftedSiblings (lc: LiftContext) (children: ((IRId * IRType * IRExpr) list * IRExpr) list) : (IRId * IRType * IRExpr) list * IRExpr list =
    orderLiftedSiblingsWith false lc children

/// Two operands through `orderLiftedSiblings`.
let private orderPair (lc: LiftContext) (x: (IRId * IRType * IRExpr) list * IRExpr) (y: (IRId * IRType * IRExpr) list * IRExpr) : (IRId * IRType * IRExpr) list * IRExpr * IRExpr =
    match orderLiftedSiblings lc [ x; y ] with
    | (b, [ x'; y' ]) -> (b, x', y')
    | _ -> Blade.Failure.unreachable "inline-forms lift" "orderPair: two operands in, two out"

/// EVALUATE ONCE (decision-6 round, lane i). The C++ lane's materializers of
/// mask, sort, unique, intersect, union, join, stack, transpose and decompact (gap
/// G985) spell an operand's text at every use (its extents, its data, once per cell), so an
/// operand that CALLS ran once per spelling there and once in the interpreter
/// and the LLVM lane: a writing call wrote several times (`join(bumpa(cnt),
/// ..)` left cnt = [3] where the interpreter left [1]). Such an operand -- not
/// order-stable, and calling or possibly writing -- is bound to a `let` after
/// its own hoisted lets, which every lane evaluates once, in operand order. An
/// operand that neither calls nor writes keeps its place.
let bindEvaluatedOperand (lc: LiftContext) (binds: (IRId * IRType * IRExpr) list, residual: IRExpr) : (IRId * IRType * IRExpr) list * IRExpr =
    let calls =
        residual |> existsIRExpr (fun n ->
            match n with
            | IRApp (IRObjectFor _, _, _) -> false
            | IRApp _ -> true
            | _ -> false)
    if not (isOrderStable lc residual) && (calls || lc.MayWrite residual) then
        let id = lc.Builder.FreshId()
        let ty = match residual with IRArrayLit (_, arrTy) -> mkArrayLike arrTy | _ -> typeOf residual
        (binds @ [ (id, ty, residual) ], IRVar (id, ty))
    else (binds, residual)

/// An operand of the array operation `node` (mask, sort, unique, join, transpose, ...),
/// which reads stored cells: a waiting map is computed first (bindWaitingOperand), a
/// call runs once (bindEvaluatedOperand). Where `node` is a whole module binding
/// its emitter computes the map itself, and the plans that read the binding's value
/// (compaction, equijoin) see the operation there, so the operand stays in place.
let bindStoredOperand (lc: LiftContext) (node: IRExpr) (operand: (IRId * IRType * IRExpr) list * IRExpr) : (IRId * IRType * IRExpr) list * IRExpr =
    (if lc.ForcesOperand.Contains node then operand else bindWaitingOperand lc.Builder operand)
    |> bindEvaluatedOperand lc

/// Lift a list of children, accumulating bindings, in operand order.
let liftChildren (lc: LiftContext) (children: IRExpr list) : (IRId * IRType * IRExpr) list * IRExpr list =
    children |> List.map (liftChild lc.Builder) |> orderLiftedSiblings lc

/// Wrap an expression with a sequence of let-bindings (innermost first).
let wrapLets (bindings: (IRId * IRType * IRExpr) list) (body: IRExpr) : IRExpr =
    List.foldBack (fun (id, _, v) acc -> IRLet (id, v, acc)) bindings body

/// Which array names of the module have storage (`LiftContext.StoredName`): bound
/// here, to a value that is no deferred form and no alias of one. A name bound
/// elsewhere is not cleared.
let private storedNamesOf (modul: IRModule) : IRId -> bool =
    let census =
        lazy (
            let stored = System.Collections.Generic.HashSet<IRId>()
            let bind (id: IRId) (value: IRExpr) =
                match snd (peelLetChain value) with
                | IRVar (source, _) when not (stored.Contains source) -> ()
                | v when isDeferredValueForm v -> ()
                | _ -> stored.Add id |> ignore
            let note (e: IRExpr) =
                e |> visitTopDown (fun n ->
                    (match n with
                     | IRLet (id, value, _) -> bind id value
                     | IRMatch (_, cases) ->
                         for c in cases do
                             for v in patternBoundIds c.Pattern do stored.Add v |> ignore
                     | _ -> ())
                    true)
            for f in modul.Functions do
                for p in f.Params do stored.Add p.VarId |> ignore
            for b in modul.Bindings do
                // the lets of the value first: the binding may name one of them
                note b.Value
                bind b.Id b.Value
            for f in modul.Functions do note f.Body
            stored)
    fun id -> census.Value.Contains id

/// The names of the module bound to a map, a join of maps or a second name of one
/// (`LiftContext.DeferredValue`).
let private deferredValuesOf (modul: IRModule) : IRId -> IRExpr option =
    let census =
        lazy (
            let values = System.Collections.Generic.Dictionary<IRId, IRExpr>()
            let bind (id: IRId) (value: IRExpr) =
                match value with
                | IRApplyCombinator _ | IRFusion _ | IRVar _ -> values[id] <- value
                | _ -> ()
            let note (e: IRExpr) = e |> visitTopDown (fun n -> (match n with IRLet (id, v, _) -> bind id v | _ -> ()); true)
            for b in modul.Bindings do
                note b.Value
                bind b.Id b.Value
            for f in modul.Functions do note f.Body
            values)
    fun id -> match census.Value.TryGetValue id with | true, v -> Some v | _ -> None

/// Does this length or start read the same value wherever it is evaluated? Integer
/// arithmetic over literals, lengths of arrays and names nothing assigns, in which nothing
/// can write.
// WALKER: whitelist -- the forms named above; default false = "evaluate it once, in its place", safe because the bound is then given a let of its own
let rec boundIsFixed (neverAssigned: IRId -> bool) (e: IRExpr) : bool =
    match e with
    | IRLit _ | IRParam _ -> true
    | IRVar (id, _) -> neverAssigned id
    | IRExtent (IRVar (id, _), _) -> neverAssigned id
    | IRBinOp (_, (IRAdd | IRSub | IRMul), a, b, _) -> boundIsFixed neverAssigned a && boundIsFixed neverAssigned b
    | _ -> false

/// Is this operand of a loop a plain range one of whose bounds is not fixed?
let private hasOpenBounds (neverAssigned: IRId -> bool) (arr: IRExpr) : bool =
    match arr with
    | IRRange (ixs, offset) ->
        ixs |> List.forall (fun ix -> ix.IxKind = IxKPlain && ix.Rank = 1)
        && ((ixs |> List.map _.Extent) @ Option.toList offset |> List.exists (boundIsFixed neverAssigned >> not))
    | _ -> false

/// The range `lo..hi` (or one of several axes) with its bounds as `bind` gives them, the start
/// before the end, and each length it had beside the one it has: the types of a loop over it
/// spell the length too (`withRanges`).
let private rangeOver (bind: IRExpr -> IRExpr) (ixs: IRIndexType list) (offset: IRExpr option) : IRExpr * (IRExpr * IRExpr) list =
    match ixs, offset with
    // `lo..hi` holds lo twice: lo once, then hi
    | [ { Extent = IRBinOp (mode, IRSub, hi, lo2, loc) } as ix ], Some lo when lo2 = lo ->
        let lo' = bind lo
        let hi' = bind hi
        let extent = IRBinOp (mode, IRSub, hi', lo', loc)
        (IRRange ([ { ix with Extent = extent } ], Some lo'), [ (ix.Extent, extent) ])
    | _ ->
        let offset' = offset |> Option.map bind
        let ixs' = ixs |> List.map (fun ix -> { ix with Extent = bind ix.Extent })
        (IRRange (ixs', offset'), List.map2 (fun (a: IRIndexType) (b: IRIndexType) -> (a.Extent, b.Extent)) ixs ixs')

/// The loop application `info` over the operands `parts`, each with the lengths its range had
/// and has (`rangeOver`): its types, and the loop it came from, spell the new ones.
let private withRanges (info: ApplyInfo) (parts: (IRExpr * (IRExpr * IRExpr) list) list) : ApplyInfo =
    let arrays = parts |> List.map fst
    let renaming (pairs: (IRExpr * IRExpr) list) (x: IRExpr) =
        pairs |> List.tryPick (fun (was, is) -> if was = x then Some is else None) |> Option.defaultValue x
    let all = parts |> List.collect snd
    let index (pairs: (IRExpr * IRExpr) list) (ix: IRIndexType) = { ix with Extent = renaming pairs ix.Extent }
    let arrayTypes (types: IRArrayType list) =
        if types.Length <> parts.Length then types
        else List.map2 (fun (at: IRArrayType) (_, pairs) -> { at with IndexTypes = at.IndexTypes |> List.map (index pairs) }) types parts
    { info with
        Arrays = arrays
        ArrayTypes = arrayTypes info.ArrayTypes
        SharedIndexTypes = info.SharedIndexTypes |> List.map (index all)
        OutputType = mapTypeExtentExprs (renaming all) info.OutputType
        Loop =
            (match info.Loop with
             | IRMethodFor mf when mf.Arrays.Length = arrays.Length ->
                 IRMethodFor { mf with Arrays = arrays; ArrayTypes = arrayTypes mf.ArrayTypes; SharedIndexTypes = mf.SharedIndexTypes |> List.map (index all) }
             | loop -> loop) }

/// A range whose bound holds a form only a statement computes (`0..extents(join(a, a, 0))`,
/// `0..reduce(a * 2, (+))`): the lets of such bounds and the range over their names. The bounds
/// of a loop are written into its header, where no such form has a rendering (gap G1445).
let private bindStatementBounds (builder: IRBuilder) (ixs: IRIndexType list) (offset: IRExpr option) : ((IRId * IRType * IRExpr) list * IRExpr) option =
    let needsStatements (bound: IRExpr) =
        bound |> existsIRExpr (fun n -> isInlineForm n || isStatementShaped n || isNestedLoopFormArg n || n.IsIRObjectFor)
    if not (ixs |> List.exists (fun ix -> ix.IxKind = IxKPlain && needsStatements ix.Extent) || offset |> Option.exists needsStatements) then None
    else
        let binds = ResizeArray<IRId * IRType * IRExpr>()
        let bind (e: IRExpr) =
            match e with
            | IRLit _ | IRVar _ | IRParam _ -> e
            | _ ->
                let id = builder.FreshId ()
                let ty = IRTScalar ETInt64
                binds.Add (id, ty, e)
                IRVar (id, ty)
        let (range, _) = rangeOver bind ixs offset
        Some (List.ofSeq binds, range)

/// `withRanges` for operands the lift is done with: `lifted` are those of `info` in their
/// places, some of them ranges over the names of their bounds (`bindStatementBounds`).
let private withLiftedRanges (info: ApplyInfo) (lifted: IRExpr list) : ApplyInfo =
    let parts =
        List.map2 (fun was is ->
            match was, is with
            | IRRange (a, _), IRRange (b, _) when a.Length = b.Length -> (is, List.map2 (fun (x: IRIndexType) (y: IRIndexType) -> (x.Extent, y.Extent)) a b |> List.filter (fun (x, y) -> x <> y))
            | _ -> (is, [])) info.Arrays lifted
    if parts |> List.forall (snd >> List.isEmpty) then { info with Arrays = lifted } else withRanges info parts

/// THE ORDER OF A JOIN'S BOUNDS AND SEEDS (decision G601; formalism 10.2). The legs of a
/// `<&!>` join of folds are taken left to right, each leg's range bounds first and then its
/// seed, and the traversal comes after all of them. A bound or a seed may write, so where one
/// of them is more than a fixed value it gets a let of its own here, in that order, and
/// every lane runs the join over names:
///
///     object_for(<&!>) <@> (reduce(method_for(0..f(1)) <@> k, (+), g(2)), reduce(..))
///     let n = f(1) in let s = g(2) in .. object_for(<&!>) <@> (reduce(method_for(0..n) <@> k, (+), s), ..)
///
/// A range that several legs share under the name of a map (`let p = method_for(0..n) <@> k`)
/// is read once, where the first of them stands: the join reads a copy of p over the names.
/// The one seed of a fold over a fused tree (`reduce(p <&!> q, op, s)`) is an argument after
/// the tree, and follows all bounds.
///
/// None: no join, or nothing in it that a place matters to. A leg this does not recognise
/// leaves the join as it was, and the C++ and LLVM lanes refuse an open bound in it.
let private orderJoinBounds (lc: LiftContext) (expr: IRExpr) : IRExpr option =
    let fixedName (id: IRId) = lc.NeverAssigned id || lc.JoinNames.Contains id
    let isOpen = hasOpenBounds fixedName
    // WALKER: spine -- a name and the names it stands for, down to a map; default None = "no map under this name", safe because the join then reads the name as it is, and a leg that has none leaves the join as it was
    let rec applyOf (seen: Set<IRId>) (id: IRId) : ApplyInfo option =
        match (if seen.Contains id then None else lc.DeferredValue id) with
        | Some (IRApplyCombinator info) -> Some info
        | Some (IRVar (src, _)) -> applyOf (seen.Add id) src
        | _ -> None
    let sharedApply (e: IRExpr) = match e with IRVar (id, _) -> applyOf Set.empty id |> Option.map (fun info -> (id, info)) | _ -> None
    // does the map read an open range, by itself or through a map it names?
    let rec opens (seen: Set<IRId>) (info: ApplyInfo) : bool =
        info.Arrays |> List.exists (fun a ->
            isOpen a || (match sharedApply a with Some (id, di) when not (seen.Contains id) -> opens (seen.Add id) di | _ -> false))
    // the legs in order; None: a leg that is no map
    // WALKER: spine -- the fusion tree and the names of parts of it; default None = "a leg this pass does not know", safe because the join then stays as it was
    let rec legsOf (seen: Set<IRId>) (e: IRExpr) : ApplyInfo list option =
        match e with
        | IRFusion (l, r) -> Option.map2 (@) (legsOf seen l) (legsOf seen r)
        | IRApplyCombinator info -> Some [ info ]
        | IRVar (id, _) when not (seen.Contains id) ->
            (match applyOf Set.empty id, lc.DeferredValue id with
             | Some info, _ -> Some [ info ]
             | None, Some (IRFusion _ | IRVar _ as v) -> legsOf (seen.Add id) v
             | _ -> None)
        | _ -> None
    match expr with
    | IRReduceCompute (comp, kernel, seed) ->
        let (prelude, tree) = peelLetChain comp
        let legs = legsOf Set.empty tree
        let seedsPerLeg = match kernel, seed, legs with IRTuple ks, IRTuple ss, Some ls when ks.Length = ls.Length && ss.Length = ls.Length -> Some ss | _ -> None
        let inert (s: IRExpr) = match s with IRLit _ | IRZero _ | IRUnseededSeed _ | IRNonEmptySeed _ -> true | _ -> false
        let seedsWrite = seedsPerLeg |> Option.exists (List.exists lc.MayWrite)
        match legs with
        | Some ls when ls.Length >= 2 && (ls |> List.exists (opens Set.empty) || seedsWrite) ->
            // the lets of the bounds and the seeds in their order; those of the maps read again
            let binds = ResizeArray<IRId * IRType * IRExpr>()
            let copies = ResizeArray<IRId * IRType * IRExpr>()
            let copied = System.Collections.Generic.Dictionary<IRId, IRExpr>()
            let bind (e: IRExpr) : IRExpr =
                if boundIsFixed fixedName e then e
                else
                    let id = lc.Builder.FreshId ()
                    lc.JoinNames.Add id |> ignore
                    let ty = IRTScalar ETInt64
                    binds.Add (id, ty, e)
                    IRVar (id, ty)
            let rec overNames (info: ApplyInfo) : ApplyInfo =
                let parts =
                    info.Arrays |> List.map (fun a ->
                        match a with
                        | IRRange (ixs, offset) when isOpen a -> rangeOver bind ixs offset
                        | _ -> (copyOf a, []))
                withRanges info parts
            // the name and those it stands for
            // WALKER: spine -- second names of a map down to the map's own; default = "no further name", safe because a binding is dropped only when nothing names it
            and passed (id: IRId) =
                if lc.JoinCopied.Add id then
                    match lc.DeferredValue id with
                    | Some (IRVar (src, _)) -> passed src
                    | _ -> ()
            // a map under a name, read again over names, once for all legs
            and copyOf (e: IRExpr) : IRExpr =
                match sharedApply e with
                | Some (id, info) when opens Set.empty info ->
                    passed id
                    (match copied.TryGetValue id with
                     | true, known -> known
                     | _ ->
                         let value = IRApplyCombinator (overNames info)
                         let copy = lc.Builder.FreshId ()
                         let ty = typeOf value
                         copies.Add (copy, ty, value)
                         let name = IRVar (copy, ty)
                         copied[id] <- name
                         name)
                | _ -> e
            let seeds = ResizeArray<IRExpr>()
            // is anything after leg `k`'s bounds a write?
            let writesAfter (k: int) =
                (seedsPerLeg |> Option.defaultValue [] |> List.skip k |> List.exists lc.MayWrite)
                || (ls |> List.skip (k + 1) |> List.exists (fun info ->
                        info.Arrays |> List.exists (fun a ->
                            let rec writes (seen: Set<IRId>) (a: IRExpr) =
                                lc.MayWrite a
                                || (match sharedApply a with Some (id, di) when not (seen.Contains id) -> di.Arrays |> List.exists (writes (seen.Add id)) | _ -> false)
                            writes Set.empty a)))
            let mutable leg = 0
            let placeSeed () =
                (match seedsPerLeg with
                 | Some ss ->
                     let s = ss[leg]
                     if inert s || not (writesAfter leg) then seeds.Add s
                     else
                         let id = lc.Builder.FreshId ()
                         let ty = typeOf s
                         binds.Add (id, ty, s)
                         seeds.Add (IRVar (id, ty))
                 | None -> ())
                leg <- leg + 1
            // WALKER: spine -- the tree legsOf walked, leg by leg; default = the leg as it was, which legsOf admits none of
            let rec rebuild (e: IRExpr) : IRExpr =
                match e with
                | IRFusion (l, r) ->
                    let l' = rebuild l
                    IRFusion (l', rebuild r)
                | IRApplyCombinator info ->
                    let info' = overNames info
                    placeSeed ()
                    IRApplyCombinator info'
                | IRVar (id, _) when (applyOf Set.empty id).IsNone ->
                    lc.JoinCopied.Add id |> ignore
                    (match lc.DeferredValue id with Some v -> rebuild v | None -> e)
                | _ ->
                    let e' = copyOf e
                    placeSeed ()
                    e'
            let tree' = rebuild tree
            if binds.Count = 0 then None
            else
                let seed' = match seedsPerLeg with Some _ -> IRTuple (List.ofSeq seeds) | None -> seed
                Some (wrapLets prelude (wrapLets (List.ofSeq binds) (wrapLets (List.ofSeq copies) (IRReduceCompute (tree', kernel, seed')))))
        | _ -> None
    | _ -> None

/// orderJoinBounds as a pattern.
[<return: Struct>]
let private (|JoinInOrder|_|) (lc: LiftContext) (expr: IRExpr) : IRExpr voption =
    match orderJoinBounds lc expr with
    | Some ordered -> ValueSome ordered
    | None -> ValueNone

/// THE CALLS INSIDE AN ARM'S ARRAY (gap G660). `selectIntoBuffer` binds an arm that is
/// no literal to a name and copies it. Where that value is a row, a field or a member
/// of a call's result (`grid(x)(0)`, `boxed(x).v`, `pair(x)[0]`), or a call with calls
/// among its arguments (`f(g(x))`), each such call gets a let of its own in the arm,
/// so that its array has a statement to be freed at: `let g = grid(x) in g(0)`. The
/// base of a subscript is evaluated before the subscripts anyway; the arguments of a
/// call are named only when none of them may write, so no read moves across a write.
let private nameCalls (lc: LiftContext) (value: IRExpr) : (IRId * IRType * IRExpr) list * IRExpr =
    let holdsArray (e: IRExpr) =
        match stripUnits (typeOf e) with
        | ArrayElem _ | IRTTuple _ | IRTNamed _ -> true
        | _ -> false
    let named (binds: (IRId * IRType * IRExpr) list, call: IRExpr) =
        let id = lc.Builder.FreshId()
        let ty = typeOf call
        (binds @ [ (id, ty, call) ], IRVar (id, ty))
    // WALKER: whitelist -- the call a view, a field or a member is taken from, and a call's arguments; default ([], e) = "left as written", safe because the value is then evaluated in its place and only its storage may leak
    let rec inside (e: IRExpr) : (IRId * IRType * IRExpr) list * IRExpr =
        StackGuard.check "calls inside an arm" Blade.Ast.noSpan
        match e with
        | IRIndex (b, idxs, ident) ->
            let (binds, b') = from b
            (binds, IRIndex (b', idxs, ident))
        | IRFieldAccess (b, field) ->
            let (binds, b') = from b
            (binds, IRFieldAccess (b', field))
        | IRTupleProj (b, i, flat) ->
            let (binds, b') = from b
            (binds, IRTupleProj (b', i, flat))
        | IRApp (IRObjectFor _, _, _) -> ([], e)
        | IRAppAt (f, args, ty, loc) when not (args |> List.exists lc.MayWrite) ->
            let parts = args |> List.map from
            (parts |> List.collect fst, IRAppAt (f, parts |> List.map snd, ty, loc))
        | _ -> ([], e)
    // the same, `e` itself named when it is a call that hands back storage
    and from (e: IRExpr) =
        match e with
        | IRApp (IRObjectFor _, _, _) -> ([], e)
        | IRApp _ when holdsArray e -> named (inside e)
        | _ -> inside e
    inside value

/// AN ARRAY LITERAL IN AN ARM (gap G631): `if c then [1.0, 2.0] else xs`. A
/// literal is a statement in the C++ back end (an allocation and its stores), and
/// an arm renders as the operand of a ternary, so the literal had no rendering
/// there (BL7001). It cannot be hoisted either: its cells would be evaluated when
/// the arm is not taken. The select is made a STATEMENT instead: one unfilled
/// buffer (`IRUninit`, the let-rec buffer, owned and freed like any let-bound
/// pool) ahead of it, and each arm stores its own cells:
///
///     let buf = uninit in
///     let _ = if c then { buf(0) = 1.0; buf(1) = 2.0 } else { buf(0) = xs(0); buf(1) = xs(1) } in
///     buf
///
/// Only the arm taken is evaluated, its cells in their written order, and the
/// value is storage of its own whichever arm ran (formalism 2.7: an `if` value
/// that is bound is a copy).
///
/// ADMITTED: some arm -- through nested `if`s, `match` cases and lets -- is a
/// bracket literal, the type is plain and dense with literal extents, and every
/// arm is a full literal of that shape, a stored array name of it, or a call, a
/// view, a field or a tuple member of it (bound to a name in its own arm, then
/// copied). Anything else returns None and leaves the select as it was: an arm
/// that is a computation is the ordered form's (`ifNeedsOrderedArms`), and a
/// ragged, compact or run-time shaped literal stays the back end's refusal.
/// Nothing is minted unless the whole select is admitted.
let private selectIntoBuffer (lc: LiftContext) (expr: IRExpr) : IRExpr option =
    // WALKER: spine -- the values an if / match / let chain may have, to the first bracket literal; default None = "no literal here", safe because the select is then left as it was
    let rec literalOf (e: IRExpr) : IRArrayType option =
        StackGuard.check "array literal in an arm" Blade.Ast.noSpan
        match e with
        | IRArrayLit (_, at) -> Some at
        | IRIf (_, a, b) -> literalOf a |> Option.orElseWith (fun () -> literalOf b)
        | IRMatch (_, cases) -> cases |> List.tryPick (fun c -> literalOf c.Body)
        | IRLet (_, _, body) -> literalOf body
        | IRCompute body -> literalOf body
        | _ -> None
    // the literal extents of a plain dense array type
    let extentsOf (at: IRArrayType) : int list option =
        let exts =
            at.IndexTypes |> List.map (fun ix ->
                match ix.Extent with
                | IRLit (IRLitInt n) when n > 0L && n <= int64 System.Int32.MaxValue
                                          && ix.IxKind = IxKPlain && ix.Symmetry = SymNone && ix.Rank = 1 -> Some (int n)
                | _ -> None)
        if at.IsVirtual || exts.IsEmpty || exts |> List.exists Option.isNone then None
        else Some (exts |> List.map Option.get)
    let rec storableCell (t: IRType) =
        match stripUnits t with
        | IRTScalar _ | IRTNamed _ | IRTNat _ -> true
        | IRTIdxTagged (inner, _) -> storableCell inner
        | IRTTuple ts -> ts |> List.forall storableCell
        | _ -> false
    let admittedType =
        match expr with
        | IRIf _ | IRMatch _ ->
            literalOf expr |> Option.bind (fun at ->
                if storableCell at.ElemType then extentsOf at |> Option.map (fun exts -> (at, exts)) else None)
        | _ -> None
    match admittedType with
    | None -> None
    | Some (at, exts) ->
        let isArray (t: IRType) = match stripUnits t with ArrayElem _ -> true | _ -> false
        let isShape (rest: int list) (t: IRType) =
            match stripUnits t with
            | ArrayElem a -> extentsOf a = Some rest
            | _ -> false
        // `rest`: the extents below this point of the literal
        // WALKER: whitelist -- a literal's bracket nest and the array values it may hold; default false = "not copied cell by cell", safe because the select is then left as it was
        let rec fits (rest: int list) (e: IRExpr) =
            StackGuard.check "array literal in an arm" Blade.Ast.noSpan
            match e, rest with
            | IRArrayLit (es, _), n :: below -> es.Length = n && es |> List.forall (fits below)
            | cell, [] -> not (isArray (typeOf cell))
            | IRVar (id, ty), _ -> lc.StoredName id && isShape rest ty
            | IRParam (_, _, ty), _ -> isShape rest ty
            | IRApp (IRObjectFor _, _, _), _ -> false
            | (IRApp _ | IRIndex _ | IRFieldAccess _ | IRTupleProj _), _ -> isShape rest (typeOf e)
            | _ -> false
        // WALKER: spine -- the same values as literalOf; default = the leaf's own judgment (`fits`), so nothing is skipped
        let rec armsFit (e: IRExpr) =
            StackGuard.check "array literal in an arm" Blade.Ast.noSpan
            match e with
            | IRIf (_, a, b) -> armsFit a && armsFit b
            | IRMatch (_, cases) -> cases |> List.forall (fun c -> armsFit c.Body)
            | IRLet (_, _, body) -> armsFit body
            | IRCompute body when (literalOf body).IsSome -> armsFit body
            | leaf -> fits exts leaf
        if not (armsFit expr) then None
        else
            let bufId = lc.Builder.FreshId()
            let bufTy = mkArrayLike { at with Identity = None }
            let buf = IRVar (bufId, bufTy)
            let position (i: int) = IRLit (IRLitInt (int64 i))
            let store (cell: IRExpr list) (value: IRExpr) = IRAssign (IRIndex (buf, cell, None), value)
            // the statements in order, nested by halves (a plain chain would be
            // as deep as the literal is long)
            let rec inOrder (stmts: IRExpr[]) =
                match stmts with
                | [||] -> IRLit IRLitUnit
                | [| s |] -> s
                | _ ->
                    let (first, second) = Array.splitAt (stmts.Length / 2) stmts
                    IRLet (lc.Builder.FreshId(), inOrder first, inOrder second)
            let rec positions (rest: int list) : IRExpr list list =
                match rest with
                | [] -> [ [] ]
                | n :: below -> [ for i in 0 .. n - 1 do for tail in positions below -> position i :: tail ]
            // `cell`: the subscripts down to this point
            // WALKER: whitelist -- the shapes `fits` admitted, each stored in its place; default = an array value bound to a name and copied, the last shape it admits
            let rec fill (cell: IRExpr list) (rest: int list) (e: IRExpr) : IRExpr list =
                match e, rest with
                | IRArrayLit (es, _), _ :: below ->
                    es |> List.mapi (fun i x -> fill (cell @ [ position i ]) below x) |> List.concat
                // a fold or another form only a let can hold gets its let
                | value, [] when isInlineForm value ->
                    let id = lc.Builder.FreshId()
                    [ store cell (IRLet (id, value, IRVar (id, typeOf value))) ]
                | value, [] -> [ store cell value ]
                | (IRVar _ | IRParam _), _ ->
                    positions rest |> List.map (fun ixs -> store (cell @ ixs) (IRIndex (e, ixs, None)))
                | _ ->
                    let (calls, value) = nameCalls lc e
                    let id = lc.Builder.FreshId()
                    let name = IRVar (id, typeOf e)
                    [ wrapLets calls (IRLet (id, value, inOrder [| for ixs in positions rest -> store (cell @ ixs) (IRIndex (name, ixs, None)) |])) ]
            // WALKER: spine -- the same values as armsFit, each replaced by its stores; default = the leaf `fits` admitted
            let rec intoBuffer (e: IRExpr) =
                match e with
                | IRIf (c, a, b) -> IRIf (c, intoBuffer a, intoBuffer b)
                | IRMatch (s, cases) -> IRMatch (s, cases |> List.map (fun c -> { c with Body = intoBuffer c.Body }))
                | IRLet (id, value, body) -> IRLet (id, value, intoBuffer body)
                | IRCompute body when (literalOf body).IsSome -> intoBuffer body
                | leaf -> inOrder (Array.ofList (fill [] exts leaf))
            Some (IRLet (bufId, IRUninit bufTy, IRLet (lc.Builder.FreshId(), intoBuffer expr, buf)))

/// `selectIntoBuffer` as a pattern.
[<return: Struct>]
let private (|SelectIntoBuffer|_|) (lc: LiftContext) (expr: IRExpr) : IRExpr voption =
    match selectIntoBuffer lc expr with
    | Some filled -> ValueSome filled
    | None -> ValueNone

/// `selectIntoBuffer`'s two lets, by their values: an unfilled buffer and the
/// select that fills it.
let isSelectBuffer (cells: IRExpr) (fill: IRExpr) : bool =
    cells.IsIRUninit
    && (match snd (peelLetChain fill) with
        | IRIf _ | IRMatch _ -> true
        | _ -> false)

/// `selectIntoBuffer`'s result, wherever it sits. A kernel holding one is called,
/// not inlined (CodeGenExprSupport.kernelBodyNeedsCall): the called body frees the
/// buffer at its scope's exit, however it is used.
let holdsSelectBuffer (body: IRExpr) : bool =
    body |> existsIRExpr (fun e ->
        match e with
        | IRLet (_, cells, IRLet (_, fill, _)) -> isSelectBuffer cells fill
        | _ -> false)

/// `let a = if c then [1.0, 2.0] else ..` where no pass flattens a let's value: a
/// block rendered inside an expression (gap G648). The buffer's lets sit INSIDE
/// a's value and hand the buffer out of it, so the block that binds `a` had
/// nothing to free. As one chain `a` is the buffer:
///
///     let a = uninit in let _ = if c then { a(0) = 1.0; .. } else .. in body
///
/// Only the select's own stores name the buffer, so nothing else is renamed, and
/// an expression that does not name it keeps its identity (the emitter's
/// substitutions are by reference).
///
/// An assignable `let mut a = if ..` names the buffer after its fill, and the
/// block copied it into a second array that alone was freed. Where nothing else
/// reads the buffer, `a` is the buffer there too.
[<return: Struct>]
let (|SelectBufferLet|_|) (e: IRExpr) : IRExpr voption =
    let naming (buf: IRId) (x: IRExpr) = x |> existsIRExpr (fun n -> match n with IRVar (v, _) -> v = buf | _ -> false)
    // the same, a use through a callable's captures included (existsIRExpr reads no callable)
    let usedBy (buf: IRId) (x: IRExpr) =
        naming buf x
        || x |> existsIRExpr (fun n ->
            match resolveCallable n with
            | Some c -> c.Captures |> List.exists (fun cap -> cap.Id = buf)
            | None -> false)
    let rec rename (buf: IRId) (id: IRId) (x: IRExpr) : IRExpr =
        StackGuard.check "array literal in an arm" Blade.Ast.noSpan
        match x with
        | IRVar (v, ty) when v = buf -> IRVar (id, ty)
        | _ when not (naming buf x) -> x
        | ExprShape (children, rebuild) -> rebuild (children |> List.map (rename buf id))
    match e with
    | IRLet (buf, cells, IRLet (u, fill, IRLet (id, IRVar (named, _), body)))
            when named = buf && isSelectBuffer cells fill && not (usedBy buf body) ->
        ValueSome (IRLet (id, cells, IRLet (u, rename buf id fill, body)))
    | IRLet (id, (IRLet _ as value), body) ->
        (match peelLetChain value with
         | (lets, IRVar (buf, _)) when lets.Length >= 2 ->
             (match List.splitAt (lets.Length - 2) lets with
              | (before, [ (owner, _, cells); (u, _, fill) ]) when owner = buf && isSelectBuffer cells fill ->
                  ValueSome (wrapLets before (IRLet (id, cells, IRLet (u, rename buf id fill, body))))
              | _ -> ValueNone)
         | _ -> ValueNone)
    | _ -> ValueNone

/// A SCALAR's store -- a cell's (a scalar recursion's step, `x(n) = ..`) or a
/// name's (`acc = acc + reduce(m, (+))`, gap G667) -- whose lifted value folds a
/// map, an array guard or a stage, written in the value or bound by a let of its
/// block: none has an expression rendering, so the lets go ahead of the store,
/// where they are statements. A value that holds none keeps its form.
let private storeScalar (lc: LiftContext) (store: IRExpr) (target: IRExpr) (v: IRExpr) : IRExpr =
    if foldSeedNeedsBinding v && not (lc.MayWrite target) then
        let (tailLets, tail) = liftFoldSeed lc.Builder v
        wrapLets tailLets (withAssignParts store (target, tail))
    else withAssignParts store (target, v)

/// An arm of an `if` or a `match` that IS an eager array operation, `if p
/// then sort(xs, k) else xs`: bound to a let INSIDE the arm, as the block
/// spelling `{ let r = sort(xs, k); r }` has it, which is evaluated where the
/// arm is taken. A range in an arm, `if p then 0..3 else 1..4`, likewise (gap
/// G1150): no expression spells one, and its let is the array of its positions.
let private bindEagerArm (builder: IRBuilder) (arm: IRExpr) : IRExpr =
    let (lets, tail) = peelLetChain arm
    if isEagerArrayForm tail then
        let id = builder.FreshId()
        wrapLets lets (IRLet (id, tail, IRVar (id, typeOf tail)))
    else
        let (binds, bound) = bindRangeOperand builder (lets, tail)
        if binds.Length = lets.Length then arm else wrapLets binds bound

/// A `zip`, by its node or as the map of tuples a zip of arrays is (TypeCheckInfer.inferZip), whose
/// kernel only pairs its arguments (LiftContext.Pairs): a zip nothing reads need not run.
let private isZipValue (lc: LiftContext) (value: IRExpr) : bool =
    match value with
    | IRZip _ -> true
    | IRApplyCombinator { Kernel = IRVar (kernel, _) } -> lc.Pairs.Contains kernel
    | _ -> false

/// Walk an expression bottom-up, hoisting any inline form found in a
/// non-blessed child position into a fresh IRLet wrapping the parent.
///
/// Note: when an inline form is itself the IRLet-RHS, we leave it alone
/// (that's the canonical position). When it's nested inside IRMethodFor's
/// or IRApplyCombinator's Arrays list, we also leave it -- codegen's
/// auto-materialize handles those positions.
let rec liftExpr (lc: LiftContext) (expr: IRExpr) : IRExpr =
    let builder = lc.Builder
    match expr with
    // Leaves: nothing to do
    | IRLit _ | IRVar _ | IRParam _ | IRNth | IRZero _ | IRUnseededSeed _ | IRNonEmptySeed _ | IRUninit _
    | IRVirtualReverse _ | IRArity _
    | IROpaqueExtent -> expr
    | IRRange (ixs, offset) ->
        (match bindStatementBounds builder ixs offset with
         | Some (binds, range) -> wrapLets (binds |> List.map (fun (id, ty, v) -> (id, ty, liftExpr lc v))) range
         | None -> expr)

    // Blessed positions: don't lift the value's top-level inline form; do
    // descend into both sides for nested cases.
    | IRLet (id, value, body) ->
        // A value whose own operands were hoisted -- `let r = join([0.0], v, 0)`
        // becomes `let r = (let t = [0.0] in join(t, v, 0))` -- is FLOATED:
        // `let t = [0.0] in let r = join(t, v, 0) in ...`. Ids are unique, so
        // nothing is captured. Only when the chain ends in a statement-shaped
        // form: a kernel body's let renderer materializes such a form only when
        // it is the let's value itself, and sent the nested chain to the
        // expression emitter (BL7004 "join(...) must be bound to a let").
        let value' = liftExpr lc value
        let body' = liftExpr lc body
        match peelLetChain value' with
        | (hoisted, tail) when not hoisted.IsEmpty && isStatementShaped tail ->
            wrapLets hoisted (IRLet (id, tail, body'))
        // A named zip (`let z = zip(xs, 0..n)`) is read by the loops over it, which
        // hold its operands themselves: once no use of the name is left it is no
        // value to make. (It is the map of its tuples, G1084: a body would store them.)
        | (hoisted, value) when isZipValue lc value && not (lc.Reaches (fun n -> match n with IRVar (x, _) -> x = id | _ -> false) false body') ->
            wrapLets hoisted body'
        // (a map a join alone read, which reads its copy now: orderJoinBounds)
        | _ when lc.JoinCopied.Contains id && not (lc.Reaches (fun n -> match n with IRVar (x, _) -> x = id | _ -> false) false body') -> body'
        | _ -> IRLet (id, value', body')

    // The inline forms themselves: descend into their sub-expressions
    // (which may contain further nested inline forms), but DO NOT lift
    // them at this point -- the parent's child slot will lift them if
    // needed.
    | IRMask (a, p) ->
        // Lift inline-form array arg so codegen sees a let-bound name in
        // the array slot (rather than another inline form it can't render
        // inside its own template). The predicate is a lambda -- not an
        // inline form -- so it just recurses normally.
        let a' = liftExpr lc a
        let p' = liftExpr lc p
        // (an operand that calls is evaluated once: bindEvaluatedOperand)
        let (binds, aFinal) = bindStoredOperand lc expr (liftChildIncludingArrayLit builder a' |> bindRangeOperand builder)
        let (snaps, aFinal) = match snapshotTraversedNames lc [ p' ] [ aFinal ] with | (s, [ x ]) -> (s, x) | (s, _) -> (s, aFinal)
        wrapLets (binds @ snaps) (IRMask (aFinal, p'))
    | IRFiltered (a, sel, ty) ->
        // The array and its mask or keys are read by name.
        let (bindsA, a') = bindStoredOperand lc expr (liftChildIncludingArrayLit builder (liftExpr lc a))
        let (bindsS, sel') = bindStoredOperand lc expr (liftChildIncludingArrayLit builder (liftExpr lc sel))
        wrapLets (bindsA @ bindsS) (IRFiltered (a', sel', ty))
    | IRSort (a, k) ->
        let a' = liftExpr lc a
        let k' = liftExpr lc k
        let (binds, aFinal) = bindStoredOperand lc expr (liftChildIncludingArrayLit builder a')
        let (snaps, aFinal) = match snapshotTraversedNames lc [ k' ] [ aFinal ] with | (s, [ x ]) -> (s, x) | (s, _) -> (s, aFinal)
        wrapLets (binds @ snaps) (IRSort (aFinal, k'))
    | IRIntersect (a, b) ->
        let a' = liftExpr lc a
        let b' = liftExpr lc b
        let (binds, aFinal, bFinal) =
            orderPair lc (bindStoredOperand lc expr (liftChildIncludingArrayLit builder a' |> bindRangeOperand builder)) (bindStoredOperand lc expr (liftChildIncludingArrayLit builder b' |> bindRangeOperand builder))
        wrapLets binds (IRIntersect (aFinal, bFinal))
    | IRUnion (a, b) ->
        let a' = liftExpr lc a
        let b' = liftExpr lc b
        let (binds, aFinal, bFinal) =
            orderPair lc (bindStoredOperand lc expr (liftChildIncludingArrayLit builder a' |> bindRangeOperand builder)) (bindStoredOperand lc expr (liftChildIncludingArrayLit builder b' |> bindRangeOperand builder))
        wrapLets binds (IRUnion (aFinal, bFinal))
    | IRUnique a ->
        let a' = liftExpr lc a
        let (binds, aFinal) = bindStoredOperand lc expr (liftChildIncludingArrayLit builder a' |> bindRangeOperand builder)
        wrapLets binds (IRUnique aFinal)
    | IRGroupBy (v, k) -> IRGroupBy (liftExpr lc v, liftExpr lc k)
    // A key array written in place is read by name in the emitted passes, so it is bound first (gap G1051).
    | IRGroupKeys ks ->
        let (binds, ks') = ks |> List.map (liftExpr lc >> liftChildIncludingArrayLit builder >> bindRangeOperand builder >> bindStoredOperand lc expr) |> orderLiftedSiblings lc
        wrapLets binds (IRGroupKeys ks')
    | IRSegments _ -> expr
    | IRUngroup (g, src) -> IRUngroup (liftExpr lc g, src)
    | IRUngroupRows (rows, offs, src) -> IRUngroupRows (List.map (liftExpr lc) rows, offs, src)
    | IRSegmentsGrid _ -> expr
    | IRUngroupGrid (g, srcs, b) -> IRUngroupGrid (liftExpr lc g, srcs, b)
    // The gk operand is a bare name by construction (inferGroupBucket refuses
    // anything else), so there is nothing to lift out of it.
    | IRGroupBucket gk -> IRGroupBucket (liftExpr lc gk)
    | IRGroupSizes gk -> IRGroupSizes (liftExpr lc gk)

    // Contains returns a scalar Bool -- its array argument may be an inline
    // form that needs lifting (so codegen can read .extents off a named binding).
    | IRContains (arr, v) ->
        let arr' = liftExpr lc arr
        let v' = liftExpr lc v
        let (binds, arrFinal) = liftChild builder arr' |> bindRangeOperand builder |> bindWaitingOperand builder
        // the value is evaluated after the array is named (the reference
        // reading); a value that rebinds the array leaves the searched one as
        // it was (snapshotTraversedNames)
        let (snaps, arrFinal) = match snapshotTraversedNames lc [ v' ] [ arrFinal ] with | (s, [ x ]) -> (s, x) | (s, _) -> (s, arrFinal)
        wrapLets (binds @ snaps) (IRContains (arrFinal, v'))

    // display.emit's payload is a plain String scalar -- nothing to lift, but
    // the child still recurses so an inline form INSIDE the payload
    // expression is handled like anywhere else.
    | IRDisplayEmit (h, q, data, m, idOpt) ->
        IRDisplayEmit (h, q, liftExpr lc data, m, Option.map (liftExpr lc) idOpt)

    // display.json_array consumes an ARRAY: recurse, then hoist an inline
    // form in the data slot into a let, exactly like IRReduce's array slot.
    | IRDisplayJson (r, data, mask) ->
        let data' = liftExpr lc data
        let (binds, dataFinal) = liftChild builder data'
        let (maskBinds, maskFinal) =
            match mask with
            | None -> ([], None)
            | Some m -> let (bs, m') = liftChild builder (liftExpr lc m) in (bs, Some m')
        wrapLets (binds @ maskBinds) (IRDisplayJson (r, dataFinal, maskFinal))
    | IRDisplayNum data -> IRDisplayNum (liftExpr lc data)
    | IRDisplayStr data -> IRDisplayStr (liftExpr lc data)

    // Single-child consumers where the array slot can hold an inline form.
    //
    // Both use liftChildIncludingLoopApp, not liftChild: neither emitter has a
    // rendering for a synthesized elementwise loop application, so an operand
    // holding one (`x - s`, when TypeCheck's method_for re-synthesis is skipped
    // -- see that helper's note) reached exprToCpp and rendered as codegen's
    // LOOP_OBJECT_USED_AS_VALUE sentinel. Hoisting it to its own let-RHS is
    // what writing the intermediate `let` by hand already does.
    | IRReduce (arr, kernel, init) ->
        let arr' = liftExpr lc arr
        let kernel' = liftExpr lc kernel
        let init' = init |> Option.map (liftExpr lc)
        let (binds, arrFinal) =
            match liftChildIncludingLoopApp builder arr' |> bindGuardOperand builder with
            // (a literal the fold walks by name: `reduce(replicate(2, x), (+))` in a kernel)
            | binds, (IRArrayLit (_, arrTy) as lit) ->
                let id = builder.FreshId()
                let ty = mkArrayLike arrTy
                (binds @ [ (id, ty, lit) ], IRVar (id, ty))
            | lifted -> lifted
        refuseFoldRebindingItsOperand lc [ arrFinal ] (kernel' :: Option.toList init')
        // a seed holding a map is bound before the fold, after the operand's
        // own hoisted lets (operand, then seed: the evaluation order) -- and
        // after the operand itself when that may write (the sibling order)
        match init' with
        | Some s ->
            let (allBinds, arrOrdered, seedFinal) = orderPair lc (binds, arrFinal) (liftFoldSeed builder s)
            wrapLets allBinds (IRReduce (arrOrdered, kernel', Some seedFinal))
        | None -> wrapLets binds (IRReduce (arrFinal, kernel', None))
    // (each bound and seed that matters gets a let, so this fires once)
    | JoinInOrder lc ordered -> liftExpr lc ordered
    | IRReduceCompute (comp, kernel, seed) ->
        // The computation child is a deferred combinator (apply/fusion
        // tree) -- never lift it into a binding (it has no materialized
        // value); recurse for nested inline forms in kernel arrays/seed.
        // A seed holding a map stays here: the emitter binds it at the seed
        // stage, after the fold's operand stage (foldSeedNeedsBinding, G207).
        let (comp', kernel', seed') = (liftExpr lc comp, liftExpr lc kernel, liftExpr lc seed)
        // the computation's own kernels run during the traversal; its array
        // operands (a materialized mask, a snapshot) are evaluated before it
        refuseFoldRebindingItsOperand lc (computationOperands comp') (kernel' :: seed' :: computationKernels comp')
        let (operandBinds, compFinal) = hoistFoldedOperands builder comp'
        wrapLets operandBinds (IRReduceCompute (compFinal, kernel', seed'))
    | IRProdSum args ->
        // Every operand slot can hold an inline form; lift each so codegen
        // reads .extents off named bindings. `liftDeferredOperand`, not
        // `liftChildIncludingLoopApp`: the fused IIFE reads EVERY operand by
        // name, so a still-deferred combinator has to be hoisted too (see its
        // doc -- the alternative is the sentinel spliced into the subscript).
        let (allBinds, finals) =
            args
            |> List.map (fun a -> liftDeferredOperand builder (liftExpr lc a))
            |> orderLiftedSiblings lc
        wrapLets allBinds (IRProdSum finals)
    | IRExtent (arr, dim) ->
        let arr' = liftExpr lc arr
        let (binds, arrFinal) = liftChildUncomputed builder arr'
        wrapLets binds (IRExtent (arrFinal, dim))
    | IRIndex (arr, idxs, identity) ->
        let arr' = liftExpr lc arr
        let idxs' = idxs |> List.map (liftExpr lc)
        let computed (binds, residual) =
            match residual with
            | IRFunctorMap _ -> bindStageOperand builder false (binds, residual)
            | _ -> bindWaitingOperand builder (binds, residual)
        let (binds, arrFinal) = liftChild builder arr' |> (if lc.OrderedRoots.Contains expr then id else computed)
        wrapLets binds (IRIndex (arrFinal, idxs', identity))
    | IRCurry (arr, idx, r) ->
        let arr' = liftExpr lc arr
        let idx' = liftExpr lc idx
        let (binds, arrFinal) = liftChild builder arr' |> bindWaitingOperand builder
        wrapLets binds (IRCurry (arrFinal, idx', r))
    | IRTranspose (arr, d1, d2) ->
        let arr' = liftExpr lc arr
        let (binds, arrFinal) = bindStoredOperand lc expr (liftChild builder arr')
        wrapLets binds (IRTranspose (arrFinal, d1, d2))
    // The array, then the bounds (values; literals in most programs), in that order.
    | IRSubset (arr, dim, lo, hi) ->
        let arr' = liftExpr lc arr
        let bound (e: IRExpr) = liftChild builder (liftExpr lc e)
        (match orderLiftedSiblings lc [ bindStoredOperand lc expr (liftChildIncludingArrayLit builder arr'); bound lo; bound hi ] with
         | (binds, [ arrFinal; loFinal; hiFinal ]) -> wrapLets binds (IRSubset (arrFinal, dim, loFinal, hiFinal))
         | _ -> Blade.Failure.unreachable "inline-forms lift" "subset: three operands in, three out")
    | IRDecompact (arr, d) ->
        let arr' = liftExpr lc arr
        let (binds, arrFinal) = bindStoredOperand lc expr (liftChild builder arr')
        wrapLets binds (IRDecompact (arrFinal, d))
    | IRHaloUnhash (w, o) ->
        // Scalar coordinate read; the window is a param var -- nothing to lift.
        IRHaloUnhash (liftExpr lc w, o)
    // Both linalg intrinsics use the evaluate-once lift: their emitters spell
    // each operand several times (extents + data), so a call/index operand has
    // to arrive as a named binding.
    | IRGram (l, r, s) ->
        let l' = liftExpr lc l
        let r' = liftExpr lc r
        let (binds, lFinal, rFinal) =
            orderPair lc (liftChildEvaluatedOnce builder l') (liftChildEvaluatedOnce builder r')
        wrapLets binds (IRGram (lFinal, rFinal, s))
    | IRGramApply (l, r, x) ->
        let l' = liftExpr lc l
        let r' = liftExpr lc r
        let x' = liftExpr lc x
        match [ l'; r'; x' ] |> List.map (liftChildEvaluatedOnce builder) |> orderLiftedSiblings lc with
        | (binds, [ lFinal; rFinal; xFinal ]) -> wrapLets binds (IRGramApply (lFinal, rFinal, xFinal))
        | _ -> Blade.Failure.unreachable "inline-forms lift" "gram_apply: three operands in, three out"
    | IRMatmul (l, r) ->
        let l' = liftExpr lc l
        let r' = liftExpr lc r
        let (binds, lFinal, rFinal) =
            orderPair lc (liftChildEvaluatedOnce builder l') (liftChildEvaluatedOnce builder r')
        wrapLets binds (IRMatmul (lFinal, rFinal))
    | IRLu matrix ->
        let m' = liftExpr lc matrix
        let (binds, mFinal) = liftChildEvaluatedOnce builder m'
        wrapLets binds (IRLu mFinal)
    // `m.lu_solve(f(k), b)` arrives as the two halves of one call: it runs once, under a
    // name, ahead of the right-hand side
    | IRLuSolve (IRTupleProj (factors, i, flatL), IRTupleProj (again, j, flatP), b, t) when factors.IsIRAppAt && factors = again ->
        let (inside, call) = peelLetChain (liftExpr lc factors)
        let id = builder.FreshId()
        let named = IRVar (id, typeOf call)
        let bound = (inside @ [ (id, typeOf call, call) ], IRTupleProj (named, i, flatL))
        (match orderLiftedSiblings lc [ bound; ([], IRTupleProj (named, j, flatP)); liftChildEvaluatedOnce builder (liftExpr lc b) ] with
         | (binds, [ lFinal; pFinal; bFinal ]) -> wrapLets binds (IRLuSolve (lFinal, pFinal, bFinal, t))
         | _ -> Blade.Failure.unreachable "inline-forms lift" "lu_solve: three operands in, three out")
    | IRLuSolve (l, p, b, t) ->
        let l' = liftExpr lc l
        let p' = liftExpr lc p
        let b' = liftExpr lc b
        match [ l'; p'; b' ] |> List.map (liftChildEvaluatedOnce builder) |> orderLiftedSiblings lc with
        | (binds, [ lFinal; pFinal; bFinal ]) -> wrapLets binds (IRLuSolve (lFinal, pFinal, bFinal, t))
        | _ -> Blade.Failure.unreachable "inline-forms lift" "lu_solve: three operands in, three out"
    | IREigh operand ->
        // Same evaluate-once lift, same reason: `materializeEighForm` spells
        // the operand THREE times (`.extents[0]`, and `.data` twice, bare and
        // via `pool_base`), so `eigh(f(A))` would otherwise re-invoke `f`
        // per occurrence, each call allocating a fresh pool.
        let operand' = liftExpr lc operand
        let (binds, opFinal) = liftChildEvaluatedOnce builder operand'
        wrapLets binds (IREigh opFinal)
    | IRSolve (a, b) ->
        // Same evaluate-once lift as matmul/eigh, and needed harder here:
        // `materializeSolveForm` spells A FIVE times (`.extents[0]` twice plus
        // `.data` in the copy-in loop and in either dispatch arm), so
        // `solve(f(A), b)` would otherwise re-invoke `f` per occurrence, each
        // call allocating a fresh pool -- and, worse, factorize a different
        // matrix than the one whose extent bounded the loops.
        let a' = liftExpr lc a
        let b' = liftExpr lc b
        let (binds, aFinal, bFinal) =
            orderPair lc (liftChildEvaluatedOnce builder a') (liftChildEvaluatedOnce builder b')
        wrapLets binds (IRSolve (aFinal, bFinal))
    // liftChildIncludingLoopApp, not liftChild, for the same reason as
    // IRReduce/IRProdSum above: the whole-array negate/conjugate emitters have
    // no rendering for a synthesized elementwise loop application, so
    // `-(A [-] B)` -- a bracketed op, which lowers to IRApp(IRObjectFor ..) --
    // reached exprToCpp and rendered as codegen's LOOP_OBJECT_USED_AS_VALUE
    // sentinel. Bare `A [-] B` already worked because a let-RHS is a blessed
    // position; only the wrapped form fell through.
    | IRArrayNegate arr ->
        let arr' = liftExpr lc arr
        let (binds, arrFinal) = bindStoredOperand lc expr (liftChildIncludingLoopApp builder arr')
        wrapLets binds (IRArrayNegate arrFinal)
    | IRArrayConjugate arr ->
        let arr' = liftExpr lc arr
        let (binds, arrFinal) = bindStoredOperand lc expr (liftChildIncludingLoopApp builder arr')
        wrapLets binds (IRArrayConjugate arrFinal)
    | IRReverse (arr, d) ->
        let arr' = liftExpr lc arr
        let (binds, arrFinal) = liftChild builder arr'
        wrapLets binds (IRReverse (arrFinal, d))
    | IRDiag arr ->
        let arr' = liftExpr lc arr
        let (binds, arrFinal) = liftChild builder arr'
        wrapLets binds (IRDiag arrFinal)
    | IRRank arr ->
        let arr' = liftExpr lc arr
        let (binds, arrFinal) = liftChildUncomputed builder arr'
        wrapLets binds (IRRank arrFinal)
    | IRShift (arr, d, off, bm) ->
        let arr' = liftExpr lc arr
        let off' = liftExpr lc off
        let (binds, arrFinal) = liftChild builder arr'
        wrapLets binds (IRShift (arrFinal, d, off', bm))

    // Multi-child consumers (any arg can be an inline form)
    | IRAppAt (fn, args, retTy, _) ->
        // Function args may contain inline IRArrayLit (e.g.,
        // `f([1.0, 2.0, 3.0])`) which can't render inline. Use the
        // extended helper that lifts both inline forms and IRArrayLit.
        let fn' = liftExpr lc fn
        // (the operands of an outer operator stand in one tuple, and a range among them is walked, not kept: no let)
        let isRange (e: IRExpr) = match e with IRRange _ | IRCompute (IRRange _) -> true | _ -> false
        let args' =
            args |> List.map (fun a ->
                match fn', a with
                | IRObjectFor _, IRTuple es when es |> List.exists isRange ->
                    (match peelLetChain (liftExpr lc (IRTuple (es |> List.map (fun e -> if isRange e then IRLit IRLitUnit else e)))) with
                     | (binds, IRTuple es') when es'.Length = es.Length ->
                         wrapLets binds (IRTuple (List.map2 (fun e e' -> if isRange e then e else e') es es'))
                     | _ -> liftExpr lc a)
                | _ -> liftExpr lc a)
        // A SYNTHESIZED LOOP APPLICATION (`IRApp(IRObjectFor ...)`, the shape
        // an array/scalar broadcast lowers to) does not consume its args as
        // ordinary call arguments: they are the loop's ARRAY OPERANDS, named
        // positionally by genObjectForApplication. They need the loop-form
        // Arrays hoisting rule, not the call-argument one -- see
        // `liftLoopAppOperand`.
        // A plain RANGE in an ordinary call-argument slot (`tot(0..5)`,
        // `tot(range<I>)`) is hoisted to its own let (bindRangeOperand).
        let liftCallArg (a: IRExpr) =
            match liftChildIncludingArrayLit builder a |> bindRangeOperand builder with
            // (an ARRAY guard or choice in the argument slot, `tot(guard(p, a))`,
            // gap G331, is a value there -- laziness never crosses a call -- and
            // is bound computed already: bindWrapperOperand)
            // a `<$>` stage over an array likewise (gap G590); a computed one at
            // a statement's root call is bound in order by the emitter
            | (_, IRCompute _) as res when lc.OrderedRoots.Contains expr -> res
            | res -> bindStageOperand builder true res
        let liftArg =
            match fn' with
            | IRObjectFor _ ->
                fun (arg: IRExpr) ->
                    match peelLetChain arg with
                    // the operands of an outer operator stand in one tuple (`t[0] [*] t[1]`)
                    | (peeled, IRTuple es) ->
                        let (binds, es') = es |> List.map (liftLoopAppOperand builder) |> orderLiftedSiblings lc
                        (peeled @ binds, IRTuple es')
                    | _ -> liftLoopAppOperand builder arg
            | _ -> liftCallArg
        // Arguments are evaluated left to right: an earlier argument that may
        // write is bound before a later one's hoisted lets (the sibling order).
        let (binds, argsFinal) = args' |> List.map liftArg |> orderLiftedSiblings lc
        wrapLets binds (IRApp (fn', argsFinal, retTy))
    | IRJoin (arrs, dim) ->
        // A LITERAL operand is hoisted too, as a call argument's is: the join
        // materializer renders each operand as an expression, and inside a
        // kernel body `join([0.0, 0.0], row(k), 0)` reached it as a bare
        // IRArrayLit (BL7001 "no rule for IRArrayLit in expression position").
        let arrs' = arrs |> List.map (liftExpr lc)
        let (binds, arrsFinal) =
            arrs' |> List.map (liftChildIncludingArrayLit builder >> bindRangeOperand builder >> bindStoredOperand lc expr) |> orderLiftedSiblings lc
        wrapLets binds (IRJoin (arrsFinal, dim))
    | IRStack arrs ->
        let arrs' = arrs |> List.map (liftExpr lc)
        let (binds, arrsFinal) =
            arrs' |> List.map (liftChild builder >> bindRangeOperand builder >> bindStoredOperand lc expr) |> orderLiftedSiblings lc
        wrapLets binds (IRStack arrsFinal)
    | IRZip arrs ->
        let arrs' = arrs |> List.map (liftExpr lc)
        let (binds, arrsFinal) = arrs' |> List.map (liftChildUncomputed builder) |> orderLiftedSiblings lc
        wrapLets binds (IRZip arrsFinal)
    | IRAlign (arrs, sp) ->
        let arrs' = arrs |> List.map (liftExpr lc)
        let (binds, arrsFinal) = arrs' |> List.map (liftChildUncomputed builder) |> orderLiftedSiblings lc
        wrapLets binds (IRAlign (arrsFinal, sp))
    | IRTuple es ->
        // A tuple component is a VALUE slot, like a function argument: an
        // inline array literal there (`f(([1.5, 2.0], [2, 3]))`, `let t =
        // ([1.0], 2)`) has no expression rendering and reached codegen as
        // BL7001 "no rule for IRArrayLit". Hoisted to its own let-RHS it takes
        // the road binding the component by hand takes. A NESTED tuple's own
        // hoists come back as a let chain, which the helper peels up here.
        // Members are evaluated left to right at the construction (formalism
        // 10.2): an earlier member that may write is bound before a later
        // member's hoisted lets (the sibling order).
        let es' = es |> List.map (liftExpr lc)
        // A computed `<$>` stage over an array is bound too (gap G590), unless
        // the emitter orders this tuple itself (`markOrderedRoots`); so is an
        // uncomputed one beside a member that is a value (a tuple of nothing
        // but computations stays deferred, formalism 10.2).
        let stage =
            if lc.OrderedRoots.Contains expr then id
            else
                let holdsValue =
                    es' |> List.exists (fun m ->
                        match m with
                        | IRApplyCombinator _ | IRComposeApply _ | IRParallel _ | IRFusion _ | IRFunctorMap _ -> false
                        | IRVar (v, ty) -> lc.StoredName v || (match stripUnits ty with IRTScalar _ -> true | _ -> false)
                        | _ -> true)
                bindStageOperand builder holdsValue
        // (so is an array guard or choice, which the emitter computes itself in
        // a tuple it orders)
        // A tuple of nothing but computations is deferred (formalism 10.2). A choice, a fallback or another array
        // combinator written in place in one is given a name (gap G815): a deferred member is then a map in place
        // or a name (`isDeferredTupleMember`), in every lane.
        let combinatorInPlace (m: IRExpr) =
            match m with
            | IRChoice _ | IRFallback _ | IRSequence _ | IRBind _ | IRComposeMeth _ ->
                (match stripUnits (typeOf m) with ArrayElem _ -> true | _ -> false)
            | _ -> false
        let allDeferred =
            lc.OrderedRoots.Contains expr
            && es' |> List.exists combinatorInPlace
            && es' |> List.forall (fun m ->
                match m with
                | IRApplyCombinator _ | IRComposeApply _ | IRParallel _ | IRFusion _ | IRFunctorMap _ -> true
                | IRVar (v, ty) -> not (lc.StoredName v) && (match stripUnits ty with IRTScalar _ -> false | _ -> true)
                | m -> combinatorInPlace m)
        let liftOne =
            if allDeferred then
                fun (m: IRExpr) ->
                    if combinatorInPlace m then
                        let id = builder.FreshId()
                        let ty = typeOf m
                        ([ (id, ty, m) ], IRVar (id, ty))
                    else liftMember builder m
            elif lc.OrderedRoots.Contains expr then liftMember builder
            else liftChildIncludingArrayLit builder
        let (binds, esFinal) =
            es' |> List.map (liftOne >> stage >> bindRangeOperand builder) |> orderLiftedSiblings lc
        wrapLets binds (IRTuple esFinal)
    | IRComplex (re, im) ->
        let re' = liftExpr lc re
        let im' = liftExpr lc im
        let (binds, esFinal) = liftChildren lc [re'; im']
        match esFinal with
        | [reF; imF] -> wrapLets binds (IRComplex (reF, imF))
        | _ -> wrapLets binds (IRComplex (re', im'))  // unreachable; defensive
    | IRFma (a, b, c) ->
        let a' = liftExpr lc a
        let b' = liftExpr lc b
        let c' = liftExpr lc c
        let (binds, esFinal) = liftChildren lc [a'; b'; c']
        match esFinal with
        | [aF; bF; cF] -> wrapLets binds (IRFma (aF, bF, cF))
        | _ -> wrapLets binds (IRFma (a', b', c'))  // unreachable; defensive
    | IRRandAt (kind, args, weights) ->
        let ops = args @ (weights |> Option.map fst |> Option.toList) |> List.map (liftExpr lc)
        let (binds, esFinal) = liftChildren lc ops
        let n = args.Length
        let rebuilt =
            match weights with
            | Some (_, k) when esFinal.Length = n + 1 -> IRRandAt (kind, List.take n esFinal, Some (List.last esFinal, k))
            | None when esFinal.Length = n -> IRRandAt (kind, esFinal, None)
            | _ -> IRRandAt (kind, args, weights)  // unreachable; defensive
        wrapLets binds rebuilt
    | IRArrayLit (es, ty) ->
        // Peel any IRLet chains from element results
        // (descendant lifts) and re-wrap them at THIS level. Don't lift an
        // ARRAY-TYPED peeled element further -- those are the structure the
        // genArrayLiteral walker measures (nested IRArrayLit for multi-dim,
        // row values for the rank-raising row map). Replacing one with an
        // IRVar would shorten computeArrayDims to just this level and break
        // extents/print/walker.
        //
        // A SCALAR LEAF that is an inline form is the opposite case, and must
        // be lifted. `[reduce(A * B, (+)), reduce(C * D, (+))]` puts an
        // IRReduceCompute -- accumulators plus a fused loop nest, with no
        // expression rendering anywhere -- in a leaf slot, where exprToCppCore
        // answers it with the BL7004 "must be bound to a let" refusal while the
        // interpreter evaluates it happily: a silent lane divergence that an
        // interp-first notebook only meets when it finally compiles. Hoisting
        // it is exactly what writing the intermediate `let` by hand does, and
        // exactly what CodeGen's own IRReduceCompute arms already do for the
        // body-let and RETURN positions.
        //
        // Elements are evaluated left to right: an earlier element that may
        // write is bound before a later one's hoisted lets (the sibling order;
        // a nested literal is ordered element by element and any other
        // array-valued row is bound whole, `pinResidual`). A row that is an array
        // guard or choice has no name to be read by: bound too.
        let es' = es |> List.map (liftExpr lc)
        let (binds, esPeeled) =
            es'
            |> List.map (fun e ->
                let (b, e') = peelLetChain e
                // (a row that is an eager array operation, `[sort(a, k), b]`, has no
                // name to be read by either)
                if isEagerArrayForm e' || (isInlineForm e' && (match typeOf e' with ArrayElem _ -> false | _ -> true)) then
                    let id = builder.FreshId()
                    let ty = typeOf e'
                    (b @ [(id, ty, e')], IRVar (id, ty))
                else bindWrapperOperand builder (b, e') |> bindRangeOperand builder)
            |> orderLiftedSiblings lc
        wrapLets binds (IRArrayLit (esPeeled, ty))

    // Short-circuit operators: `l && r` evaluates r only when l is true (and
    // `l || r` only when l is false -- formalism.md's `&&` short-circuits), so
    // r's lifts must NOT hoist above the operator: that would evaluate r's
    // statement-shaped operand (a solve, a reduce) unconditionally -- a panic
    // the program never raises when l decides the result. l's lifts hoist as
    // usual (l is always evaluated). When r lifts nothing the node is kept
    // as is; when it does, the operator becomes the select it means, with
    // r's lets drained INSIDE the arm that evaluates it -- the same place
    // the IRIf arm below leaves a branch's lifts.
    // (Scalar only: an ARRAY-typed `&&` is an elementwise map and has no
    // single select to become -- it keeps the ordinary binop arm below.)
    | IRBinOp (mode, (IRAnd | IROr as op), l, r, loc)
        when (match typeOf l with ArrayElem _ -> false | _ -> true) ->
        let (lBinds, lFinal) = liftChild builder (liftExpr lc l)
        let r' = liftExpr lc r
        let (rBinds, rFinal) = liftChild builder r'
        (match rBinds with
         | [] -> wrapLets lBinds (IRBinOp (mode, op, lFinal, rFinal, loc))
         | _ ->
             let rArm = wrapLets rBinds rFinal
             let sel =
                 match op with
                 | IRAnd -> IRIf (lFinal, rArm, IRLit (IRLitBool false))
                 | _ -> IRIf (lFinal, IRLit (IRLitBool true), rArm)
             wrapLets lBinds sel)
    // BinOps: array-typed binops can have inline forms on either side.
    | IRBinOp (mode, op, l, r, loc) ->
        let l' = liftExpr lc l
        let r' = liftExpr lc r
        // the left operand first: bound before the right one's hoisted lets
        // when either may write (the sibling order)
        let (binds, lFinal, rFinal) = orderPair lc (liftChild builder l') (liftChild builder r')
        wrapLets binds (IRBinOp (mode, op, lFinal, rFinal, loc))
    | IRUnaryOp (op, e) ->
        let e' = liftExpr lc e
        let (binds, eFinal) = liftChild builder e'
        wrapLets binds (IRUnaryOp (op, eFinal))

    // A member of what a call or a read hands back (`(f <$> c |> compute)(2)[1]`):
    // the lets its lift made go ahead of the statement, as every operand's do.
    | IRTupleProj (e, i, fl) ->
        let (binds, value) = peelLetChain (liftExpr lc e)
        wrapLets binds (IRTupleProj (value, i, fl))
    | IRFieldAccess (e, f) ->
        let (binds, value) = peelLetChain (liftExpr lc e)
        wrapLets binds (IRFieldAccess (value, f))
    // Pass-through traversals (no lift at this level; descend into sub-expressions)
    | IRTupleCons (h, t) -> IRTupleCons (liftExpr lc h, liftExpr lc t)
    | IRTupleDecons e -> IRTupleDecons (liftExpr lc e)
    | IRStructLit (n, flds) ->
        // Nested element types: descend into each field expression,
        // then lift IRArrayLit and inline-form values into auto-let bindings.
        // Array literals are statement-level constructs (allocation; rendered
        // by genArrayLiteral, not exprToCpp), so they cannot appear inline as
        // struct field values. The auto-let pattern moves the literal to a
        // let-RHS where genArrayLiteral handles it; the field value becomes
        // an IRVar reference. liftChildIncludingArrayLit also peels any
        // IRLet chains the descent produced (so they hoist past this struct
        // lit to the next drain point).
        // Fields are evaluated in their written order: an earlier field that
        // may write is bound before a later one's hoisted lets (the sibling
        // order).
        //
        // The back ends take a literal in DECLARATION order, so one written in
        // another order is put into it here, after every field whose place could
        // be told is bound in its written place (G767).
        let flds' = flds |> List.map (fun (fn, fe) -> (fn, liftExpr lc fe))
        let lifted = flds' |> List.map (fun (_, fe) -> liftChildIncludingArrayLit builder fe |> bindStageOperand builder true |> bindRangeOperand builder)
        let names = List.map fst flds'
        let declared = IR.tryLookupStructFieldsByName n |> Option.map (List.map fst) |> Option.defaultValue names
        let reordered = declared <> names
        let placeTold = lifted |> List.filter (fun (b, v) -> not b.IsEmpty || not (isOrderStable lc v)) |> List.length
        let (binds, valuesLifted) = orderLiftedSiblingsWith (reordered && placeTold > 1) lc lifted
        let values = List.zip names valuesLifted
        let values = if reordered then declared |> List.map (fun d -> values |> List.find (fst >> (=) d)) else values
        wrapLets binds (IRStructLit (n, values))
    // An array select with a bracket literal in an arm (gap G631).
    | SelectIntoBuffer lc filled -> liftExpr lc filled
    | IRIf (c, t, e) ->
        // The CONDITION's lifts hoist ABOVE the select; the BRANCHES' stay put.
        // A condition is evaluated exactly once whatever the select does, so a
        // statement-shaped operand inside it (`if reduce(A * B, (+)) > 0.0 ...`,
        // whose IRBinOp arm mints the let that then had nowhere to live but the
        // condition slot, where codegen renders it inline and hits the BL7004
        // reduce refusal) belongs at the enclosing drain point. A BRANCH is
        // not: hoisting out of an untaken arm would compute it unconditionally
        // -- a cost change at best, and a panic the interpreter never raises at
        // worst. Statement-shaped values in conditional arms stay refused; of an
        // array literal, the selects `selectIntoBuffer` did not take above.
        // (An arm that IS an eager array operation, `if p then sort(xs, k) else
        // xs`, is bound to a let INSIDE it: the block spelling `{ let r =
        // sort(xs, k); r }`, which every lane evaluates where the arm is taken.)
        let (binds, cFinal) = peelLetChain (liftExpr lc c)
        wrapLets binds (IRIf (cFinal, bindEagerArm builder (liftExpr lc t), bindEagerArm builder (liftExpr lc e)))
    | IRMatch (scr, cases) ->
        IRMatch (liftExpr lc scr, cases |> List.map (fun c ->
            { c with Guard = c.Guard |> Option.map (liftExpr lc)
                     Body = bindEagerArm builder (liftExpr lc c.Body) }))
    | IRSequence es -> IRSequence (es |> List.map (liftExpr lc))
    | IRGuard (c, b) -> IRGuard (liftExpr lc c, liftExpr lc b)
    | IRReplicate (c, b) -> IRReplicate (liftExpr lc c, liftExpr lc b)
    | IRPure e -> IRPure (liftExpr lc e)
    | IRCompute e ->
        // Drain any let-chain that lifting the inner expression produced out
        // of the IRCompute wrapper: genComputeBinding has no IRLet arm, so a
        // let left inside IRCompute falls to the scalar exprToCpp path and
        // errors (BLADE_CODEGEN_ERROR_UNEVALUATED_COMPUTATION). Peeling it out
        // yields `let __t = A * B in (... |> compute)`, materialized by
        // genLetChainBinding as ordered statement bindings.
        let e' = liftExpr lc e
        let (peeled, inner) = peelLetChain e'
        wrapLets peeled (IRCompute inner)
    | IRReynolds (e, a) -> IRReynolds (liftExpr lc e, a)
    | IRBind (c, k) -> IRBind (liftExpr lc c, liftExpr lc k)
    // A join / parallel tree's legs are deferred applies that every consumer
    // walks LEAF BY LEAF (genReduceComputeBinding's collectLeaves, the
    // interpreter's forceReduceCompute, genFusionTree) and recognizes only as
    // bare combinators. A leg whose operand the arms below hoisted --
    // `L <@> k` over `let L = method_for([1.0, 2.0])`, whose literal the loop
    // object carries into every leg -- comes back as `let v = [..] in apply`,
    // which no leaf walker recognizes (BL7004 "requires unforced
    // method_for/object_for applications at every leaf"). FLOAT those lets
    // above the tree (ids are unique, the values are pure materializations),
    // so the tree keeps its canonical shape and the chain sits where every
    // consumer already peels it: a binding's let chain, or the IRLet prelude
    // genReduceComputeBinding / forceReduceCompute peel off a fold's
    // computation.
    | IRParallel (a, b, d) ->
        let (la, fa) = peelLetChain (liftExpr lc a)
        let (lb, fb) = peelLetChain (liftExpr lc b)
        wrapLets (la @ lb) (IRParallel (fa, fb, d))
    | IRFusion (a, b) ->
        let (la, fa) = peelLetChain (liftExpr lc a)
        let (lb, fb) = peelLetChain (liftExpr lc b)
        wrapLets (la @ lb) (IRFusion (fa, fb))
    // Over arrays both sides run whole (formalism 10.4), so the lets an inline operand
    // hoisted (`(method_for([x, y]) <@> f) <|> b`) go above the choice, as a join's do:
    // no lane reads a side that is a let chain (gap G826). A right side whose own lets
    // may write runs them after the left side, which is computed first.
    | IRChoice (a, b) when (match stripUnits (typeOf expr) with ArrayElem _ -> true | _ -> false) ->
        let (la, fa) = peelLetChain (liftExpr lc a) |> bindRangeOperand builder
        let (lb, fb) = peelLetChain (liftExpr lc b) |> bindRangeOperand builder
        if lb |> List.exists (fun (_, _, v) -> lc.MayWrite v) && not (fa.IsIRVar || fa.IsIRParam) then
            let id, ty = builder.FreshId(), typeOf expr
            wrapLets (la @ [ (id, ty, (match fa with IRCompute _ -> fa | _ -> IRCompute fa)) ] @ lb) (IRChoice (IRVar (id, ty), fb))
        else wrapLets (la @ lb) (IRChoice (fa, fb))
    | IRChoice (a, b) -> IRChoice (liftExpr lc a, liftExpr lc b)
    | IRFallback (a, b) -> IRFallback (liftExpr lc a, liftExpr lc b)
    | IRArrayProduct (a, b) -> IRArrayProduct (liftExpr lc a, liftExpr lc b)
    | IRComposeObj (a, b) -> IRComposeObj (liftExpr lc a, liftExpr lc b)
    | IRComposeMeth (a, b) -> IRComposeMeth (liftExpr lc a, liftExpr lc b)
    | IRCompose (a, b) -> IRCompose (liftExpr lc a, liftExpr lc b)
    | IRFunctorMap (fn, c) ->
        // A stage reads its operand by name, as a map does: a call or a sort
        // written in place (`f <$> g(x)`) is bound first. A computation stays
        // where it is, for the stage to fuse with.
        let fn' = liftExpr lc fn
        let (lc', c') = peelLetChain (liftExpr lc c)
        let writtenInPlace =
            match c' with
            | IRAppAt (IRObjectFor _, _, _, _) -> false
            | IRAppAt _ | IRSort _ -> (match stripUnits (typeOf c') with ArrayElem _ -> true | _ -> false)
            | _ -> false
        if writtenInPlace then
            let id = lc.Builder.FreshId()
            let ty = typeOf c'
            wrapLets (lc' @ [ (id, ty, c') ]) (IRFunctorMap (fn', IRVar (id, ty)))
        else wrapLets lc' (IRFunctorMap (fn', c'))
    | IRPolyIndex (p, i) -> IRPolyIndex (liftExpr lc p, liftExpr lc i)
    | IRPolyTail (p, drop) -> IRPolyTail (liftExpr lc p, drop)
    | IRRaggedLookup l -> IRRaggedLookup (liftExpr lc l)
    | IRCompoundMask (mk, axes) -> IRCompoundMask (liftExpr lc mk, axes)
    | IRCompoundProject (parent, plen, axes) -> IRCompoundProject (liftExpr lc parent, plen, axes)
    | IRSparseKeys (SkRuntime (keys, labels)) -> IRSparseKeys (SkRuntime (liftExpr lc keys, labels))
    | IRSparseKeys (SkStatic _) | IRSparseKeys (SkDomain _) -> expr
    // Only the base extent can hold a liftable inline form; the level list is data.
    | IROrbitClass (levels, n, axis) -> IROrbitClass (levels, liftExpr lc n, axis)
    // A WHOLE-ARRAY assignment whose right-hand side is an allocating form
    // (an array literal, a statement-shaped node, an elementwise or combinator
    // computation) has no expression rendering: `a = [3.0, x]` reached the
    // back end as an inline IRArrayLit (BL7001), and `a = a * 2.0 + x` as an
    // array-valued inline combinator (BL7004), in function bodies and at
    // module level alike (F1). Bind the right-hand side to a fresh let --
    // FORCED, so a deferred combinator materializes rather than registering a
    // name with no declaration -- and assign the binding. The temp is fully
    // computed before the target is touched, so a self-referential RHS reads
    // the old value, as the assignment's semantics require; the copy-in-place
    // path then applies to the `target = temp` shape as it does to a written
    // `let`.
    // (a whole ROW's store too: its cells are copied, so its value needs a name;
    // and an ARRAY MEMBER of a struct or a tuple, `c.v = [7.0, 7.0]`, gap G862:
    // the member holds the array the name was given, which outlives the store as
    // one bound by hand does)
    | IRAssign (target, v) when (match target with
                                 | LVVar _ | IRFieldAccess _ | IRTupleProj _ -> true
                                 | _ -> (rowStoreOf target).IsSome) ->
        refuseCompoundRebindingItsArray lc expr
        let v' = liftExpr lc v
        let (peeled, inner) = peelLetChain v'
        let arrayTyped = (match typeOf inner with ArrayElem _ -> true | _ -> false)
        let allocating =
            arrayTyped
            && (isStatementShapedValue inner
                || (match inner with
                    | IRApplyCombinator _ | IRComposeApply _ | IRCompute _ -> true
                    | IRBinOp _ | IRUnaryOp _ -> true
                    // a call's result is named too: the owned move (gaps G92, G508)
                    // judges a NAMED fresh value, and the call has read the old
                    // array before the target is touched
                    | IRApp _ -> true
                    // ... and a choice with a call for an arm (gap G1107)
                    | IRIf _ | IRMatch _ -> choosesACall inner
                    | _ -> false))
        // a select stored into a buffer of its own (`selectIntoBuffer`) is that
        // fresh value under a name: its lets go ahead of the assignment
        let buffered =
            match inner with
            | IRVar (b, _) -> peeled |> List.exists (fun (id, _, v) -> id = b && v.IsIRUninit)
            | _ -> false
        let (rangeBinds, range) = bindRangeOperand builder (peeled, inner)
        if buffered then wrapLets peeled (withAssignParts expr (target, inner))
        elif rangeBinds.Length > peeled.Length then wrapLets rangeBinds (withAssignParts expr (target, range))
        // a `<$>` stage over an array (gap G590): `typeOf` answers its cell, so
        // the array test above does not see it
        elif (arrayStageInPlace inner).IsSome then
            let (binds, value) = bindStageOperand builder true (peeled, inner)
            wrapLets binds (withAssignParts expr (target, value))
        elif allocating then
            let id = builder.FreshId()
            let forced =
                match inner with
                | IRApplyCombinator _ | IRComposeApply _ -> IRCompute inner
                | _ -> forceDeferringForm inner
            let ty = typeOf forced
            wrapLets (peeled @ [ (id, ty, forced) ]) (withAssignParts expr (target, IRVar (id, ty)))
        elif arrayTyped then withAssignParts expr (target, v')
        else storeScalar lc expr target v'
    | IRAssign (target, v) when (match typeOf v with ArrayElem _ -> false | _ -> true) ->
        refuseCompoundRebindingItsArray lc expr
        storeScalar lc expr target (liftExpr lc v)
    | IRAssignAt (t, v, loc) -> IRAssignAt (t, liftExpr lc v, loc)
    | IRBeginPoolScope _ -> expr
    | IRReleasePools (scope, pools, call) -> IRReleasePools (scope, pools, call)
    | IRConstraintCheck (c, code, msg, sp) -> IRConstraintCheck (liftExpr lc c, code, msg, sp)
    | IRBreakIf c -> IRBreakIf (liftExpr lc c)
    | IRReplayRow (t, r) -> IRReplayRow (t, liftExpr lc r)
    | IRForRange (vid, lo, hi, body) ->
        IRForRange (vid, liftExpr lc lo, liftExpr lc hi, liftExpr lc body)

    // Loop forms: their auto-materialize handles top-level Arrays for
    // inline forms. We still descend into the kernels and any nested
    // expressions, AND lift any array-typed IRFieldAccess in Arrays so
    // codegen can find the companion `_extents` (auto-materialize doesn't
    // synthesize extents from struct field types).
    | IRMethodFor info ->
        let arrays' = info.Arrays |> List.map (liftExpr lc)
        let (binds, arraysFinal) =
            arrays' |> List.map (fun a ->
                let (peeled, inner) = peelLetChain a
                if isArrayMemberAccess inner || isNestedLoopComputeArg inner || isInlineArrayLitArg inner
                   || isArrayValuedSelect inner || isNestedLoopFormArg inner
                   // Statement-shaped forms (gram, decompact, transpose, the
                   // <|:> / sequence family, ...) have no inline rendering, so
                   // left in this slot the nest peels an `arr<i>` that was
                   // never declared. Hoist to a let-RHS, minus the four the
                   // codegen-side auto-materialize already covers. The
                   // deferring members hoist in their FORCED spelling -- a
                   // bare one would bind a name genBinding never declares.
                   || isStatementShapedArraysArg inner then
                    let id = builder.FreshId()
                    let ty = boundOperandType inner
                    (peeled @ [(id, ty, forceDeferringForm inner)], IRVar (id, ty))
                else
                    (peeled, inner))
            // operands in order: an earlier one that may write is bound before a
            // later one's hoisted lets (the sibling order)
            |> orderLiftedSiblings lc
        wrapLets binds (IRMethodFor { info with Arrays = arraysFinal })
    | IRObjectFor info ->
        IRObjectFor { info with Kernel = liftExpr lc info.Kernel }
    | IRApplyCombinator info ->
        let loop' = liftExpr lc info.Loop
        let kernel' = liftExpr lc info.Kernel
        let arrays' = info.Arrays |> List.map (liftExpr lc)
        let (binds, arraysFinal) =
            arrays' |> List.map (fun a ->
                let (peeled, inner) = peelLetChain a
                if isArrayMemberAccess inner || isNestedLoopComputeArg inner || isInlineArrayLitArg inner
                   || isArrayValuedSelect inner || isNestedLoopFormArg inner
                   // Statement-shaped forms (gram, decompact, transpose, the
                   // <|:> / sequence family, ...) have no inline rendering, so
                   // left in this slot the nest peels an `arr<i>` that was
                   // never declared. Hoist to a let-RHS, minus the four the
                   // codegen-side auto-materialize already covers. The
                   // deferring members hoist in their FORCED spelling -- a
                   // bare one would bind a name genBinding never declares.
                   || isStatementShapedArraysArg inner then
                    let id = builder.FreshId()
                    let ty = boundOperandType inner
                    (peeled @ [(id, ty, forceDeferringForm inner)], IRVar (id, ty))
                else
                    (peeled, inner))
            // operands in order: an earlier one that may write is bound before a
            // later one's hoisted lets (the sibling order)
            |> orderLiftedSiblings lc
        let (snaps, arraysFinal) = snapshotTraversedNames lc (applyKernels { info with Loop = loop'; Kernel = kernel' }) arraysFinal
        let over = withLiftedRanges info arraysFinal
        // (the loop keeps the operands it was written with, but for the names of a range's bounds)
        let loopFinal = if obj.ReferenceEquals (over.Loop, info.Loop) then loop' else over.Loop
        wrapLets (binds @ snaps) (IRApplyCombinator { over with Loop = loopFinal; Kernel = kernel' })
    | IRComposeApply info ->
        // Same array-let lifting as IRApplyCombinator, applied to
        // InputArrays. No Kernel slot to lift (slot inversion: the
        // arrays *are* what would have gone in the kernel position).
        let composition' = liftExpr lc info.Composition
        let arrays' = info.InputArrays |> List.map (liftExpr lc)
        let (binds, arraysFinal) =
            arrays' |> List.map (fun a ->
                let (peeled, inner) = peelLetChain a
                if isArrayMemberAccess inner || isNestedLoopComputeArg inner || isInlineArrayLitArg inner
                   || isArrayValuedSelect inner || isNestedLoopFormArg inner
                   // Statement-shaped forms (gram, decompact, transpose, the
                   // <|:> / sequence family, ...) have no inline rendering, so
                   // left in this slot the nest peels an `arr<i>` that was
                   // never declared. Hoist to a let-RHS, minus the four the
                   // codegen-side auto-materialize already covers. The
                   // deferring members hoist in their FORCED spelling -- a
                   // bare one would bind a name genBinding never declares.
                   || isStatementShapedArraysArg inner then
                    let id = builder.FreshId()
                    let ty = boundOperandType inner
                    (peeled @ [(id, ty, forceDeferringForm inner)], IRVar (id, ty))
                else
                    (peeled, inner))
            // operands in order: an earlier one that may write is bound before a
            // later one's hoisted lets (the sibling order)
            |> orderLiftedSiblings lc
        let (snaps, arraysFinal) = snapshotTraversedNames lc [ composition' ] arraysFinal
        wrapLets (binds @ snaps) (IRComposeApply { info with Composition = composition'; InputArrays = arraysFinal })

/// The highest id a module gives or names: its bindings, functions, parameters and captures, and
/// every binder and name in what they run or measure. Whoever mints ids for a finished module
/// (the C++ generator, the interpreter) starts above it, so that no two functions or names can
/// get one id however the module was numbered (gap G1383). -1: a module without any.
let highestId (modul: IRModule) : IRId =
    let mutable top = -1
    let note (id: IRId) = if id > top then top <- id
    let read (e: IRExpr) =
        e |> iterWithTypeChannel (fun n ->
            match n with
            | IRVar (id, _) -> note id
            | BinderShape (_, scopes) -> for (ids, _) in scopes do Set.iter note ids
            | _ -> ())
    for b in modul.Bindings do
        note b.Id
        read b.Value
        moduleSideOperands modul b.Id |> List.iter read
    for f in modul.Functions do
        note f.Id
        for p in f.Params do note p.VarId
        for c in f.Captures do note c.Id
        read f.Body
        callableTypeExtentExprs f |> List.iter read
    top

/// Lift inline forms across an entire IR module's bindings and functions.
/// `programFuncs` are the callables of the other modules: the sibling order's
/// write test reads a callee's body when it has one, and counts a call it
/// cannot read as a write (`liftInlineFormsModule` passes none).
/// `callbacks` is the callback table the rebinding refusals read a call through
/// a function-valued parameter with (`shapeReachesThrough`); Lowering passes
/// the write analysis's (`OptimizeAnalysis.scheduleFactsWith`), and
/// `liftInlineFormsModuleIn` none.
///
/// `foreign`: the ids another module of the program names, which stay.
let liftInlineFormsModuleWith (callbacks: IRId -> IRExpr list option) (foreign: Set<IRId>) (programFuncs: IRCallable list) (modul: IRModule) (builder: IRBuilder) : IRModule =
    // Populate the struct fields cache so typeOf can resolve IRFieldAccess
    // result types. Required for hoisting array-typed field accesses to
    // let-RHS so codegen can synthesize their _extents companions.
    setStructFieldsCache modul.Types
    let (neverAssigned, rebindable, wholeRebound, wholeReboundIds) = assignmentCensus modul
    let callables = programFuncs @ modul.Functions
    let names = modul.Bindings |> List.map (fun b -> (b.Id, b.Name)) |> Map.ofList
    let lc =
        { Builder = builder
          MayWrite = shapeMayWrite callables
          NeverAssigned = neverAssigned
          Rebindable = rebindable
          WholeRebound = wholeRebound
          WholeReboundIds = wholeReboundIds
          SnapshotCopies = System.Collections.Generic.HashSet<IRId>()
          Reaches = shapeReachesThrough callbacks callables
          Pairs =
            callables
            |> List.choose (fun f ->
                match f.Params with
                | first :: _ when first.Name.StartsWith Blade.Types.zipMemberPrefix -> Some f.Id
                | _ -> None)
            |> Set.ofList
          StoredName = storedNamesOf modul
          DeferredValue = deferredValuesOf modul
          JoinNames = System.Collections.Generic.HashSet<IRId>()
          JoinCopied = System.Collections.Generic.HashSet<IRId>()
          OrderedRoots = System.Collections.Generic.HashSet<IRExpr>(HashIdentity.Reference)
          ForcesOperand = System.Collections.Generic.HashSet<IRExpr>(HashIdentity.Reference)
          NameOf = fun id -> Map.tryFind id names }
    // A refusal the sibling order raises is about a REBINDING (`refuseRebinding`),
    // and carries the assignment's span when the walk read one. Inside the
    // declaration being lifted that is where it is reported (G305). Otherwise --
    // the assignment is in a function the expression calls, or was not read -- the
    // fault is the expression's, reported at the declaration (the program's
    // declaration-span table, `declSpanOf`), with the assignment as a note.
    let atDeclaration (names: string list) (lift: unit -> 'r) : 'r =
        try lift ()
        with Blade.Diagnostics.BladeDiagnosticException d when d.Code = "BL6002" ->
            match names |> List.tryPick (fun n -> let s = declSpanOf n in if s.StartLine > 0 then Some s else None) with
            | Some decl when d.Span.StartLine <= 0 -> Blade.Failure.refuse { d with Span = decl }
            | Some decl when not (Blade.Ast.spanContains decl d.Span) ->
                Blade.Failure.refuse ({ d with Span = decl } |> Blade.Diagnostics.withNoteAt d.Span "the rebinding is here")
            | _ -> Blade.Failure.refuse d
    // A `where omp` FOLD left inside a top-level binding's result TUPLE --
    // `let (a, b) = { ...; (kernel(x), reduce(x, lambda(u, v) where omp -> u + v, 0.0)) }`
    // -- rendered as an expression-position reduce, which opens no thread team,
    // while the same fold bound to its own `let` takes the parallel form (bench
    // gap G27 / G14). A module binding's tuple is a STATEMENT position (never a
    // kernel body, never inside a team), so the component is bound to its own
    // let here: one spelling, one emission. Scalar folds only (a rank-1
    // operand); function bodies are left alone -- there the expression form's
    // structural reason (the context may already be a parallel region) holds.
    let ompKernelIds =
        modul.Functions |> List.filter _.IsOmpParallel |> List.map _.Id |> Set.ofList
    let liftLicensedTupleFolds (value: IRExpr) : IRExpr =
        if Set.isEmpty ompKernelIds then value
        else
        let (outer, tail) = peelLetChain value
        match tail with
        | IRTuple es ->
            let isLicensedScalarFold (e: IRExpr) =
                match e with
                | IRReduce (_, IRVar (kid, _), _) when Set.contains kid ompKernelIds ->
                    (match typeOf e with IRTScalar _ -> true | _ -> false)
                | _ -> false
            if not (List.exists isLicensedScalarFold es) then value
            else
                // an earlier member that may write is bound before a later
                // bound fold (the sibling order)
                let (binds, esFinal) =
                    es
                    |> List.map (fun e ->
                        if isLicensedScalarFold e then
                            let id = builder.FreshId()
                            let ty = typeOf e
                            ([(id, ty, e)], IRVar (id, ty))
                        else ([], e))
                    |> orderLiftedSiblings lc
                wrapLets (outer @ binds) (IRTuple esFinal)
        | _ -> value
    let liftedBindings =
        modul.Bindings |> List.map (fun b ->
            markOrderedRoots lc.OrderedRoots true b.Value
            markForcingRoot lc.ForcesOperand b.Value
            atDeclaration [ b.Name ] (fun () -> { b with Value = liftLicensedTupleFolds (liftExpr lc b.Value) }))
    // A KERNEL lambda whose whole body is a data-dependent form --
    // `lambda(row) -> sort(row, k)` -- is inlined into the loop nest and its
    // body rendered as an expression, where these forms have no rendering
    // (BL7001 "no rule for IRSort in expression position"). Bound to a name it
    // takes the let route the block spelling `{ let r = sort(..); r }` already
    // took (materializeInlineForm). The same holds for every form that let
    // route materializes (G836: `lambda(d) -> m.lu_solve(f, d)`), and for one
    // that is the last expression of a block. Named functions return through
    // their own statement-shaped return arm, so only lambdas are rewritten.
    // (`sequence` and `replicate` are computed where a kernel stands: an array literal of their scalars, a stack of
    // their arrays, both of which the nest renders, G867)
    let placeSequences (f: IRFuncDef) (body: IRExpr) =
        if not (f.Name.StartsWith "__lambda") || not (existsIRExpr _.IsIRSequence body) then body
        else
            body |> mapIRExpr (fun n ->
                match n with
                | IRSequence es ->
                    (match typeOf n with
                     | ArrayElem at when at.IndexTypes.Length = 1 -> IRArrayLit (es, at)
                     | ArrayElem at when at.IndexTypes.Tail |> List.forall (fun ix -> ix.IxKind = IxKPlain && ix.Symmetry = SymNone) -> IRStack es
                     | _ -> n)
                | IRCompute (IRArrayLit _ | IRStack _ as made) -> made
                | _ -> n)
    let bindBareInlineBody (f: IRFuncDef) (body: IRExpr) =
        if not (f.Name.StartsWith "__lambda") then body
        else
        let (lets, tail) = peelLetChain body
        match tail with
        | IRMask _ | IRFiltered _ | IRSort _ | IRUnique _ | IRIntersect _ | IRUnion _
        | IRTranspose _ | IRDecompact _ | IRStack _ | IRJoin _ | IRSubset _ | IRArrayNegate _ | IRArrayConjugate _
        | IRGram _ | IRGramApply _ | IRMatmul _ | IRSolve _ | IRLuSolve _ ->
            let id = builder.FreshId()
            let ty = typeOf tail
            wrapLets lets (IRLet (id, tail, IRVar (id, ty)))
        | _ -> body
    let liftedFunctions =
        modul.Functions |> List.map (fun f ->
            markOrderedRoots lc.OrderedRoots false f.Body
            atDeclaration [ f.Name; f.SourceName ] (fun () -> { f with Body = bindBareInlineBody f (liftExpr lc (placeSequences f f.Body)) }))
    // A `compound(dense, mask)` constructor keeps its operands OUTSIDE the
    // binding's value (which is a unit placeholder), so the map above never
    // sees them. A COMPUTED mask -- `compound(t, a && b && c)`, or one whose
    // operands are themselves inline `mask(...)` calls -- is emitted by the
    // constructor as a let of its own (CodeGenBinding.genCompoundInitBinding),
    // and that let needs the same hoisting any let-RHS gets: without it the
    // nested forms reach the loop nest unmaterialized ('arr0' was not
    // declared). A bare variable, or a single inline mask over a plain
    // variable, is left exactly as it was -- the constructor reads those
    // directly. An inline mask whose SOURCE is itself computed --
    // `compound(V, mask(2.0 * V - 7.0, p))` -- is lifted like the let-bound
    // `let m = mask(2.0 * V - 7.0, p)` it spells: its nested forms become
    // lets and the constructor emits it through the computed arm. A DENSE
    // operand computed in place (`compound(W * S, m)`) gets the same hoisting
    // for the constructor's own computed-dense arm.
    //
    // REBOUND NAMES (G410). The constructor names the dense operand first,
    // evaluates the mask, then gathers from the dense operand. A mask whose
    // predicate, or a function it calls, rebinds a name either traversal reads
    // (`compound(arr, mask(arr, lambda(v) -> v + sw(0) > 1))`, sw assigning
    // arr) reads the array the name held before the mask ran (formalism 2.4:
    // a mask predicate, a name read where it is written), and the C++ lane
    // reads both operands by NAME: each such name is bound ahead of its
    // operand (`snapshotTraversedNames`). A mask written as a BLOCK whose own
    // statements rebind the dense operand's name is the shape formalism 2.4
    // refuses (BL6002). Neither applies unless a whole assignment reaches the
    // name, so every other compound keeps its operands as they were.
    let refuseBlockMaskRebinding (dense: IRId) (mask: IRExpr) : unit =
        if lc.WholeRebound dense then
            let assignsDense =
                lc.Reaches (fun n -> match n with IRAssign (IRVar (id, _), _) -> id = dense | _ -> false) true
            match fst (peelLetChain mask) |> List.map (fun (_, _, v) -> v) |> List.filter assignsDense with
            | [] -> ()
            | writers -> refuseRebindingBesideRead lc dense writers
    let liftedCompoundInits =
        modul.CompoundInits
        |> Map.map (fun id (dense, mask) ->
            markForcingRoot lc.ForcesOperand dense
            markForcingRoot lc.ForcesOperand mask
            atDeclaration (Map.tryFind id names |> Option.toList) (fun () ->
                let dense' =
                    match dense with
                    | IRVar (x, _) ->
                        refuseBlockMaskRebinding x mask
                        (match snapshotTraversedNames lc [ mask ] [ dense ] with
                         | (snaps, [ held ]) -> wrapLets snaps held
                         | _ -> dense)
                    | IRParam _ -> dense
                    | computed -> liftExpr lc computed
                let mask' =
                    match mask with
                    | IRVar _ -> mask
                    | IRMask ((IRVar _ | IRParam _) as src, pred) ->
                        (match snapshotTraversedNames lc [ pred ] [ src ] with
                         | ((_ :: _) as snaps, [ held ]) -> wrapLets snaps (IRMask (held, pred))
                         | _ -> mask)
                    | computed -> liftExpr lc computed
                (dense', mask')))
    // The values of a `sparse(values, keys)` stand outside the binding too.
    let liftedSparseInits =
        modul.SparseInits
        |> Map.map (fun id values ->
            match values with
            | IRVar _ | IRParam _ -> values
            | computed ->
                markForcingRoot lc.ForcesOperand computed
                atDeclaration (Map.tryFind id names |> Option.toList) (fun () -> liftExpr lc computed))
    // A map of the module a join alone read is no binding any more: the join reads its copy
    // (orderJoinBounds), and left behind it would be computed and printed at the end.
    let liftedBindings =
        let rec settle (bindings: IRBinding list) =
            let candidates = bindings |> List.filter (fun b -> lc.JoinCopied.Contains b.Id && not (foreign.Contains b.Id) && not (modul.ProviderWrites |> Map.exists (fun _ w -> w.SourceId = b.Id)))
            if candidates.IsEmpty then bindings
            else
                let named = System.Collections.Generic.HashSet<IRId>()
                let note (e: IRExpr) = e |> iterWithTypeChannel (function IRVar (id, _) -> named.Add id |> ignore | _ -> ())
                for b in bindings do
                    note b.Value
                    for op in moduleSideOperands modul b.Id do note op
                for f in liftedFunctions do
                    note f.Body
                    for x in callableTypeExtentExprs f do note x
                    for c in f.Captures do named.Add c.Id |> ignore
                let gone = candidates |> List.filter (fun b -> not (named.Contains b.Id)) |> List.map _.Id |> Set.ofList
                if gone.IsEmpty then bindings else settle (bindings |> List.filter (fun b -> not (gone.Contains b.Id)))
        settle liftedBindings
    { modul with
        Bindings = liftedBindings
        Functions = liftedFunctions
        CompoundInits = liftedCompoundInits
        SparseInits = liftedSparseInits
        MutableArrayLets = Set.union modul.MutableArrayLets (Set.ofSeq lc.SnapshotCopies) }

/// `liftInlineFormsModuleWith` with no callback table.
let liftInlineFormsModuleIn (programFuncs: IRCallable list) (modul: IRModule) (builder: IRBuilder) : IRModule =
    liftInlineFormsModuleWith (fun _ -> None) Set.empty programFuncs modul builder

/// `liftInlineFormsModuleIn` reading this module's callables only: a call
/// into another module counts as a write in the sibling order.
let liftInlineFormsModule (modul: IRModule) (builder: IRBuilder) : IRModule =
    liftInlineFormsModuleIn [] modul builder


// ---------------------------------------------------------------------------
// Deferred bindings and their aliases (round 3 wave 4, W4-1; formalism 10.2,
// "Aliases and printing of deferred maps"). ONE classification every lane
// and the lowering refusals share.
// ---------------------------------------------------------------------------

/// A member that leaves a tuple DEFERRED when every member is one (formalism 10.2): a map written in place, or a
/// name `isDeferred` answers for. The one list: `computeDeferredIds`, `isWhollyDeferredTupleOf` and the
/// interpreter's two tests ask it (gap G815: the first counted a choice, a scalar one too, and the others did not).
/// Any other form is a value there, evaluated at the construction; the lift names an array combinator that stands
/// among computations.
let isDeferredTupleMember (isDeferred: IRId -> bool) (e: IRExpr) : bool =
    match e with
    | IRApplyCombinator _ | IRComposeApply _ | IRParallel _ | IRFusion _ | IRFunctorMap _ -> true
    | IRVar (id, _) -> isDeferred id
    | _ -> false

/// A choice of two NUMBERS is a number, evaluated where it stands, whatever its operands are spelled as: the
/// deferral rules below and the interpreter's answer for the choice of ARRAYS (gaps G1074, G1101).
let isScalarChoice (e: IRExpr) : bool =
    // WALKER: spine -- the operands under choices and guards; default = the node's own type, an array for every map; a `<$>` stage answers false, since its own type is the stage's result (isArrayStage), and a choice over one keeps the deferral it had
    let rec isNumber (x: IRExpr) =
        match x with
        | IRChoice (a, b) -> isNumber a && isNumber b
        | IRGuard (_, body) -> isNumber body
        | IRFunctorMap _ -> false
        | leaf -> (match stripUnits (typeOf leaf) with IRTScalar _ -> true | _ -> false)
    e.IsIRChoice && isNumber e

/// Which top-level binding ids are deferred (no storage of their own until a
/// forcing use materializes them). Moved here from CodeGen (which re-exports
/// it) so the lowering refusals, the interpreter and the llvm lane read the
/// SAME classification the C++ lane's print pass does.
let computeDeferredIds (bindings: IRBinding list) : Set<int> =
    let isDeferred (ids: Set<int>) (e: IRExpr) =
        match e with
        | IRChoice _ when isScalarChoice e -> false
        | IRApplyCombinator _ | IRComposeApply _ | IRParallel _ | IRFusion _ | IRFunctorMap _ | IRChoice _ | IRFallback _ | IRComposeObj _ | IRComposeMeth _ | IRBind _ | IRZip _ | IRSequence _ -> true
        | IRVar (id, _) -> Set.contains id ids
        | _ -> false
    // WALKER: evaluator -- THE deferred-binding classification every lane shares; default false = "evaluated at its binding, has storage", the meaning of every non-listed form; safety analyses use the wider deferredValuePredicate (opaque fails closed)
    let rec shouldDeferValue (ids: Set<int>) (ty: IRType) (value: IRExpr) : bool =
        // A combinator whose RESULT TYPE is an array is a deferred computation
        // regardless of whether its operands are already deferred -- it materializes
        // only at |> compute, exactly like `<@>` (which always defers). Without this,
        // `<$>` / sequence / `<|>` / guard / `>>=` / `>>@` applied to CONCRETE arrays
        // fell through to `| _ -> false` and were eagerly materialized (and printed)
        // with no |> compute. Scalar `<|>` / guard stay eager ternaries (result type
        // is IRTScalar, so resultIsArray is false).
        let resultIsArray = match stripUnits ty with ArrayElem _ -> true | _ -> false
        match value with
        // A let CHAIN defers exactly when its final value does: genBinding
        // routes it through genLetChainBinding, which emits the inner lets as
        // temporaries and then genBinding's the final expression under the
        // binding's own name. IRLift wraps a deferred binding this way when it
        // hoists an inline operand -- `method_for(T(0)) <@> k`, `method_for([1.0,
        // 2.0]) <@> k` lift the row / literal into a `__v<id>` let -- and the
        // binding stays a deferred computation (only a comment in the C++),
        // so it must not print ('mapped' was not declared, BL9002). An inner
        // let that itself defers makes a final alias of it defer too.
        | IRLet _ ->
            let (lets, finalExpr) = peelLetChain value
            let inner =
                lets |> List.fold (fun acc (id, lty, v) ->
                    if shouldDeferValue acc lty v then Set.add id acc else acc) ids
            shouldDeferValue inner ty finalExpr
        | _ ->
            match value with
            | IRApplyCombinator _ | IRComposeApply _ | IRParallel _ | IRFusion _ -> true
            | IRZip _ -> true
            | IRComposeObj _ -> true
            | IRBind (comp, _) -> resultIsArray || isDeferred ids comp
            | IRComposeMeth (left, right) -> resultIsArray || isDeferred ids left || isDeferred ids right
            | IRFunctorMap (_, inner) -> resultIsArray || isDeferred ids inner
            | IRChoice (left, right) -> resultIsArray || isDeferred ids left || isDeferred ids right
            // <|:> operands are arrays, so the binding ALWAYS defers
            // (genFallbackBinding) -- materialization happens at |> compute.
            | IRFallback _ -> true
            | IRGuard (_, body) ->
                // WALKER: spine -- follows nested IRGuard bodies to their leaf; default isDeferred ids e = the leaf's own judgment, so nothing is skipped
                let rec leafIsDeferred e =
                    match e with
                    | IRGuard (_, inner) -> leafIsDeferred inner
                    | _ -> isDeferred ids e
                resultIsArray || leafIsDeferred body
            | IRSequence elems -> resultIsArray || (elems |> List.exists (isDeferred ids))
            | IRTuple elems -> elems |> List.forall (isDeferredTupleMember ids.Contains)
            | ProjOfNamed (pid, _, _, _) -> Set.contains pid ids
            | IRVar (srcId, _) -> Set.contains srcId ids
            | _ -> false
    bindings |> List.fold (fun ids b ->
        if shouldDeferValue ids b.Type b.Value then Set.add b.Id ids else ids
    ) Set.empty

/// The ALIAS CLASSES of deferred array bindings: `let g2 = g` (g deferred)
/// joins g2 to g's class, transitively (`let g3 = g2`, siblings `let g4 =
/// g`). Every member of a class is the SAME deferred value (formalism 10.2),
/// so the print rule is the class's: when any member was forced at module
/// level, every member prints (with the same cells -- a write through any
/// member is refused, Lowering.refuseWritesToDeferred). Maps each member of
/// a class of two or more to the whole class, root (the non-alias binding)
/// first, then declaration order.
let deferredAliasClasses (bindings: IRBinding list) (deferredIds: Set<int>) : Map<IRId, IRId list> =
    let isArray (t: IRType) = match stripUnits t with ArrayElem _ -> true | _ -> false
    let parent = System.Collections.Generic.Dictionary<IRId, IRId>()
    let valueOf = bindings |> List.map (fun b -> (b.Id, b.Value)) |> Map.ofList
    for b in bindings do
        match b.Value with
        | IRVar (src, _) when deferredIds.Contains b.Id && deferredIds.Contains src && isArray b.Type ->
            parent[b.Id] <- src
        // A projection of a WHOLLY-DEFERRED tuple of named members (`let p =
        // (d1, d2); let v = p[0]`) is that member by substitution (gap G111):
        // the same class, so forcing either prints both (siblings included).
        | ProjOfNamed (pid, _, k, _) when deferredIds.Contains b.Id && isArray b.Type ->
            // through tuple ALIASES (`let q = p`) to the tuple itself
            // WALKER: spine -- follows `let q = p` aliases to the tuple; default other = "end of alias chain", safe because the caller (deferredAliasClasses) then adds no class link and borrowPrintingClasses' closure (Lowering.borrowPrintingClasses) still forces every name a forced value reads
            let rec tupleOf (seen: Set<IRId>) (id: IRId) =
                match Map.tryFind id valueOf with
                | Some (IRVar (q, _)) when not (seen.Contains q) -> tupleOf (seen.Add q) q
                | other -> other
            (match tupleOf (Set.singleton pid) pid with
             | Some (IRTuple elems) when k >= 0 && k < elems.Length
                                         && deferredIds.Contains pid
                                         && not (elems |> List.exists (function IRTuple _ -> true | _ -> false)) ->
                 (match elems[k] with
                  | IRVar (src, _) when deferredIds.Contains src -> parent[b.Id] <- src
                  | _ -> ())
             | _ -> ())
        | _ -> ()
    // To the chain's end, no depth cutoff (gap G59); a module binding's
    // initializer names only earlier bindings, so the walk ends -- the visited
    // set only guards it.
    let rec rootOf (seen: Set<IRId>) (id: IRId) =
        match parent.TryGetValue id with
        | true, p when not (seen.Contains p) -> rootOf (seen.Add id) p
        | _ -> id
    let members =
        bindings
        |> List.filter (fun b -> parent.ContainsKey b.Id)
        |> List.map (fun b -> (rootOf Set.empty b.Id, b.Id))
        |> List.groupBy fst
        |> List.map (fun (r, xs) -> r :: (xs |> List.map snd))
    members
    |> List.collect (fun cls -> cls |> List.map (fun m -> (m, cls)))
    |> Map.ofList

// (`isDeferredValueForm`, the node test of the predicate below, is defined
// ahead of `liftExpr`, whose sibling order reads it.)

/// THE DEFERRED-VALUE PREDICATE (round 4 wave 4, gap G98; PM35's rule made
/// shared): is `id` bound to a value with no storage of its own, so a READ of
/// it runs (and may fail in) its producer? At least as wide as
/// `computeDeferredIds` for the module bindings, and the same let rules for
/// EVERY let of `roots` (the lets inside the module bindings' values and in
/// every expression the caller passes -- callable bodies, side-table
/// payloads): a deferred form, an alias of a deferred binder (any chain of
/// `let b = a`), a tuple whose members are all deferred, a projection of
/// such a tuple, and a let chain whose final value is deferred. An id this
/// table never saw answers false unless `opaque` says otherwise (a caller that
/// must fail closed on another module's binders, or on a streamed provider
/// read, says so there -- Optimize.programDeferredId); `opaque` is consulted
/// at every link of an alias chain.
let deferredValuePredicate (bindings: IRBinding list) (roots: IRExpr seq) (opaque: IRId -> bool) : IRId -> bool =
    let moduleDeferred = computeDeferredIds bindings
    let letValues = System.Collections.Generic.Dictionary<IRId, IRExpr>()
    for b in bindings do letValues[b.Id] <- b.Value
    let noteLets (e: IRExpr) =
        iterIRExpr (fun n -> match n with IRLet (id, v, _) -> letValues[id] <- v | _ -> ()) e
    for b in bindings do noteLets b.Value
    for r in roots do noteLets r
    let rec go (seen: Set<IRId>) (id: IRId) =
        opaque id
        || moduleDeferred.Contains id
        || (match letValues.TryGetValue id with
            | true, v when not (seen.Contains id) -> valueDeferred (seen.Add id) v
            | _ -> false)
    // WALKER: evaluator -- storage-less value: isDeferredValueForm, aliases, all-deferred tuples, projections, let results; default false = "evaluated at binding" (agrees with computeDeferredIds); unknown ids go through `opaque` (Optimize.programDeferredId)
    and valueDeferred (seen: Set<IRId>) (v: IRExpr) =
        isDeferredValueForm v
        || (match v with
            | IRVar (a, _) -> go seen a
            | IRTuple (_ :: _ as es) -> es |> List.forall (valueDeferred seen)
            | IRTupleProj (p, _, _) -> valueDeferred seen p
            | IRLet _ ->
                let rec final (e: IRExpr) = match e with IRLet (_, _, b) -> final b | _ -> e
                valueDeferred seen (final v)
            | _ -> false)
    go Set.empty

/// What a member-order judgment needs to know about deferred binders: whether
/// a binder is a still-deferred computation, its deferred value (to see a
/// deferred TUPLE through aliases), and an expression's type. The C++ emitter
/// supplies its context (DeferredComputations, inferExprType); the lowering
/// refusal supplies the program's let table -- so the two judge the member-
/// ordered shapes with ONE function (Codex second look of W4-1, finding 4).
type DeferredView =
    { IsDeferred: IRId -> bool
      ValueOf: IRId -> IRExpr option
      TypeOfExpr: IRExpr -> IRType }

let private isArrayTyped (t: IRType) = match stripUnits t with ArrayElem _ -> true | _ -> false

let rec internal stripComputes (e: IRExpr) = match e with IRCompute x -> stripComputes x | e -> e

let private isMapForm (e: IRExpr) =
    match e with
    | IRApplyCombinator _ | IRComposeApply _ | IRFunctorMap _ | IRComposeMeth _ | IRBind _ -> true
    | _ -> false

/// A member that EXPLICITLY computes an unforced array (`x |> compute` over a
/// deferred binder, or a map written in place under its compute): the
/// computation under the wrapper.
let explicitComputeMemberOf (dv: DeferredView) (e: IRExpr) : IRExpr option =
    match e with
    | IRCompute _ ->
        match stripComputes e with
        | IRVar (id, ty) as c when dv.IsDeferred id && isArrayTyped ty -> Some c
        // (a `<$>` stage's own type is its cell's: gap G590)
        | c when isMapForm c && (isArrayTyped (dv.TypeOfExpr c) || isArrayStage c) -> Some c
        | _ -> None
    | _ -> None

/// A BARE unforced array member (`g`, or a map in place with no compute).
let bareDeferredMemberOf (dv: DeferredView) (e: IRExpr) : bool =
    match e with
    | IRVar (id, ty) -> dv.IsDeferred id && isArrayTyped ty
    | c when isMapForm c -> isArrayTyped (dv.TypeOfExpr c) || isArrayStage c
    | _ -> false

/// A member naming a deferred TUPLE (through `|> compute` and deferred
/// aliases, `let q = p`): its members. The alias chain is followed to its end
/// with NO depth cutoff (gap G59: a cutoff of 16 links made the lowering
/// pass's raw let chain answer "not a deferred tuple" where the C++ emitter's
/// already-resolved view saw one, so the two judged one `if` differently). A
/// chain that revisits a binder has no end and so no answer: it is REFUSED
/// (BL6002) rather than answered "not deferred" -- unreachable through a let
/// table (an initializer names only earlier binders, and a rebinding of a
/// deferred binder is refused at lowering, BL4005), kept as the fail-closed
/// backstop; the lowering pass re-spans it at the binding.
///
/// A binder whose value is a STRUCTURAL PROJECTION of such a tuple (`let q =
/// t[0]`, t's member 0 itself a deferred tuple; K10 finding F3, ledger G348)
/// is that member: its members are the projected member's (`q[1]` is d2, as
/// `t[0][1]` is). Before, the walk answered "not a deferred tuple" for q, so
/// `q[1]` was left as written while `t[0][1]` was resolved, and the C++ lane
/// named a q it never declared (BL9002). Only a binder's VALUE is followed
/// through a projection: a projection written as an expression is the
/// caller's (IRDeferredTupleProj.membersOf), a flat (join-leaf) projection is
/// not a structural member.
let deferredTupleMembersOf (dv: DeferredView) (e: IRExpr) : IRExpr list option =
    // WALKER: spine -- resolves a member that NAMES a deferred binder (through `|> compute`); default None = "not the name of a deferred tuple", safe because a member written in place is judged by the caller's own arms (explicit compute, bare map, IRDeferredTupleProj's written projections)
    let rec go (seen: Set<IRId>) (e: IRExpr) =
        match stripComputes e with
        | IRVar (id, _) when dv.IsDeferred id ->
            if seen.Contains id then
                raise (Blade.Diagnostics.BladeDiagnosticException
                        (Blade.Diagnostics.mkError "BL6002" Blade.Diagnostics.PhIRValidate Blade.Ast.noSpan
                            "a deferred tuple whose alias chain is cyclic (a binder reached again through its own aliases): it has no provenance a lane can evaluate. Bind each tuple once (`let p = (a, b)`) and alias it without rebinding."))
            // The binder's value NORMALIZED (Codex review of W4B-A, finding 3):
            // a block-valued initializer `{ let n = ..; (m, m) }` is judged by
            // its let chain's RESULT, as computeDeferredIds and the C++
            // emitter (genLetChainBinding) already do -- so the lowering
            // pass's raw let table and the emitter's resolved view agree.
            // WALKER: spine -- normalizes a binder's let-chain value to its result; default v = "already the result", nothing skipped
            let rec norm (v: IRExpr) =
                match v with
                | IRLet _ -> norm (snd (peelLetChain v))
                | v -> v
            (match dv.ValueOf id |> Option.map norm with
             | Some v -> valueMembers (seen.Add id) v
             | None -> None)
        | _ -> None
    // a binder's (normalized) value, or a member reached through a projection
    // WALKER: spine -- follows a deferred binder's value (alias, tuple, structural projection) to its tuple; default None = "no members", safe because every value computeDeferredIds calls deferred is a map form (it has no members), an alias, a tuple or a structural projection, the last three listed
    and valueMembers (seen: Set<IRId>) (v: IRExpr) =
        match v with
        | IRTuple es -> Some es
        | IRVar _ -> go seen v
        | IRTupleProj (b, k, false) ->
            (match valueMembers seen b with
             | Some ms when k >= 0 && k < ms.Length -> valueMembers seen ms[k]
             | _ -> None)
        | _ -> None
    go Set.empty e

/// Every element of a tuple value is a deferred computation: the whole tuple
/// is a deferred tuple.
let isWhollyDeferredTupleOf (dv: DeferredView) (elems: IRExpr list) : bool =
    elems |> List.forall (isDeferredTupleMember dv.IsDeferred)

/// Some leaf of a (possibly nested) tuple member is an explicit compute of an
/// unforced array, a bare one, or a named deferred tuple.
// WALKER: spine -- follows nested IRTuple members to leaves; default = the leaf judgment (explicit compute / bare deferred / deferred tuple), so nothing is skipped
let rec memberNeedsOrderOf (dv: DeferredView) (e: IRExpr) : bool =
    match e with
    | IRTuple es -> es |> List.exists (memberNeedsOrderOf dv)
    | e -> (explicitComputeMemberOf dv e).IsSome || bareDeferredMemberOf dv e || (deferredTupleMembersOf dv e).IsSome

/// A tuple member whose evaluation MAY FAIL (gap G62) -- THE predicate, shared
/// by the C++ emitter (CodeGenBinding.memberMayFail, which delegates here) and
/// the lowering refusal's forcing regions, so the two cannot disagree on which
/// tuples the emitter evaluates member by member. Conservative in the direction
/// that matters: only forms that CANNOT panic are cleared -- names, literals, a
/// tuple / field projection or an extent of one, and `+ - * /` arithmetic,
/// comparisons and logic over them (an INTEGER `/` or `%`, a possibly negative
/// integer `^`, a float -> int cast count); everything else may fail.
let memberMayFailOf (dv: DeferredView) (e: IRExpr) : bool =
    let rec scalarElem (t: IRType) =
        match t with
        | IRTScalar et -> Some et
        | Tagged inner -> scalarElem inner
        | _ -> None
    let isIntTyped (x: IRExpr) =
        match scalarElem (dv.TypeOfExpr x) with
        | Some et -> et = ETInt64 || et = ETInt32
        | None -> false
    let isFloatTyped (x: IRExpr) =
        match scalarElem (dv.TypeOfExpr x) with
        | Some et -> et = ETFloat64 || et = ETFloat32
        | None -> false
    // WALKER: whitelist -- clears only lit/param/non-deferred names and total arithmetic, if, projections; default true = "may fail", safe because CodeGenBinding.memberMayFail, EmitLlvm.callArgsNeedOrder, the if-rule region walk and inert in Lowering then order members / treat as non-inert
    let rec mayFail (x: IRExpr) =
        match x with
        | IRLit _ | IRParam _ -> false
        | IRVar (id, _) -> dv.IsDeferred id
        | IRBinOp (_, op, a, b, _) ->
            (match op with
             | IRDiv | IRMod -> isIntTyped a || isIntTyped b
             | IRCaret ->
                 isIntTyped b && (match b with IRLit (IRLitInt n) -> n < 0L | _ -> true)
             | _ -> false)
            || mayFail a || mayFail b
        | IRUnaryOp (IRCast (et, _), a) -> ((et = ETInt64 || et = ETInt32) && isFloatTyped a) || mayFail a
        | NanTested _ -> true
        | IRUnaryOp (_, a) -> mayFail a
        | IRTupleProj (a, _, _) | IRFieldAccess (a, _) | IRExtent (a, _) -> mayFail a
        | IRTuple es -> es |> List.exists mayFail
        | IRIf (c, t, f) -> mayFail c || mayFail t || mayFail f
        | _ -> true
    match stripComputes e with
    | IRVar _ | IRParam _ | IRLit _ -> false
    | e -> mayFail e

/// The leaves of a (possibly nested) tuple value, left to right.
// WALKER: spine -- flattens nested IRTuple values; default [e] = "a leaf", correct for every non-tuple node (each leaf is then judged by memberMayFailOf)
let rec tupleLeavesOf (value: IRExpr) : IRExpr list =
    match value with
    | IRTuple es -> es |> List.collect tupleLeavesOf
    | e -> [ e ]

/// THE member-ordered TUPLE judgment: the C++ emitter evaluates a binding's
/// tuple value member by member (genMemberOrderedTupleBinding) iff some leaf
/// is a compute / bare deferred / deferred-tuple member, or two or more leaves
/// may fail (G62). Shared with Lowering's forcing regions (gap G77).
let tupleNeedsMemberOrderOf (dv: DeferredView) (value: IRExpr) : bool =
    memberNeedsOrderOf dv value
    || (tupleLeavesOf value |> List.filter (memberMayFailOf dv) |> List.length) >= 2

/// An `if` arm that is an ARRAY GUARD, choice or fallback written in place (gaps
/// G331, G592): computed (`guard(p, m) |> compute`, `(a <|> b) |> compute`), or a
/// bare guard or choice of arrays that are not computations (`guard(p, a)`, a
/// stored: evaluated where it stands). A bare guard of a map is an uncomputed
/// arm, as a bare map is, and is not this shape.
let arrayWrapperArmOf (dv: DeferredView) (e: IRExpr) : IRExpr option =
    // WALKER: spine -- strips nested guards to the leaf body; default = the leaf's own judgment (a deferred name, map or wrapper is a computation), safe because a leaf judged a computation leaves the arm as it was
    let rec leafIsComputation (x: IRExpr) =
        match x with
        | IRGuard (_, inner) -> leafIsComputation inner
        | IRParallel _ | IRFusion _ -> true
        | x -> isDeferringForm x || bareDeferredMemberOf dv x
    match stripComputes e with
    | (IRGuard _ | IRChoice _ | IRFallback _) as w when isArrayTyped (dv.TypeOfExpr w) ->
        (match e, w with
         | IRCompute _, _ -> Some w
         | _, IRGuard (_, body) when not (leafIsComputation body) -> Some w
         | _, IRChoice (l, r) when not (leafIsComputation l || leafIsComputation r) -> Some w
         | _ -> None)
    | _ -> None

/// WHERE A GUARD'S FALSE SIDE IS KNOWN WITHOUT RUNNING ITS BODY (formalism 10.4,
/// gap G790): the array type and the length of each axis, for a dense or packed
/// (symmetric, antisymmetric, Hermitian) array of numbers or Bools whose extents are
/// all literals. Such a guard runs its body only where its condition holds. None: the
/// body has to run to tell the shape of the zeros.
let staticGuardShape (t: IRType) : (IRArrayType * int64 list) option =
    match stripUnits t with
    | ArrayElem at when not at.IsVirtual && not at.IndexTypes.IsEmpty ->
        let axes =
            at.IndexTypes |> List.map (fun ix ->
                match ix.Extent with
                | IRLit (IRLitInt n) when n > 0L && ix.IxKind = IxKPlain && ix.Dependencies.IsEmpty
                                          && (match ix.Symmetry with
                                              | SymNone -> ix.Rank = 1
                                              | SymSymmetric | SymAntisymmetric | SymHermitian -> (productFrameFactorsOf ix).IsNone
                                              | SymWreath -> false) ->
                    Some (List.replicate ix.Rank n)
                | _ -> None)
        let number =
            match stripUnits at.ElemType with
            | IRTScalar (ETFloat64 | ETFloat32 | ETInt64 | ETInt32 | ETNat32 | ETNat64 | ETBool | ETComplex128 | ETComplex64) -> true
            | _ -> false
        if number && axes |> List.forall Option.isSome then Some (at, axes |> List.collect Option.get) else None
    | _ -> None

/// The deferred names the evaluation of a guard's body forces under their own
/// names: the operands of the maps it computes and what its other forms read, not
/// a map it computes itself (a copy). No lane's print list follows the condition,
/// so they are forced whether it holds or not, as the operands of a guard over one
/// map are. `valueOf` answers a deferred name's computation.
let guardNamedInputs (valueOf: IRId -> IRExpr option) (body: IRExpr) : IRId list =
    let rec reads (e: IRExpr) : IRId list =
        StackGuard.check "guard inputs" Blade.Ast.noSpan
        match e with
        | IRVar (id, _) -> if (valueOf id).IsSome then [ id ] else []
        | e -> let (ExprShape (kids, _)) = e in kids |> List.collect reads
    // WALKER: spine -- the maps the body computes, through choices, stages, guards, lets and deferred names; default `reads` = every deferred name in the node, safe because forcing one early only evaluates it where the body would
    let rec go (seen: Set<IRId>) (e: IRExpr) : IRId list =
        StackGuard.check "guard inputs" Blade.Ast.noSpan
        match e with
        | IRCompute x | IRFunctorMap (_, x) -> go seen x
        | IRGuard (c, x) -> reads c @ go seen x
        | IRChoice (a, b) | IRFallback (a, b) -> go seen a @ go seen b
        | IRLet (_, v, x) -> go seen v @ go seen x
        | IRVar (id, _) ->
            (match valueOf id with
             | Some v when not (seen.Contains id) -> go (seen.Add id) v
             | _ -> [])
        | IRApplyCombinator info -> info.Arrays |> List.collect reads
        | IRComposeApply info -> info.InputArrays |> List.collect reads
        | e -> reads e
    go Set.empty body |> List.distinct

/// THE member-ordered `if` judgment (gap G59): an arm, through nested `if`s,
/// is a non-deferred tuple holding such a member, or is itself an explicit
/// compute or an array guard or choice (arrayWrapperArmOf). The C++ emitter routes exactly these through its ordered path,
/// and Lowering.refuseDeferredWritesAndUnorderedIfs audits exactly these.
let ifNeedsOrderedArms (dv: DeferredView) (value: IRExpr) : bool =
    // WALKER: spine -- follows nested `if` arms and tuple arms; default explicitComputeMemberOf / arrayWrapperArmOf = the leaf judgment; other arm shapes are audited by Lowering's ifRuleBadRead, which refuses an arm forcing a deferred read
    let rec armNeeds (e: IRExpr) =
        match e with
        | IRIf (_, t, f) -> armNeeds t || armNeeds f
        | IRTuple es -> not (isWhollyDeferredTupleOf dv es) && es |> List.exists (memberNeedsOrderOf dv)
        | e -> (explicitComputeMemberOf dv e).IsSome || (arrayWrapperArmOf dv e).IsSome
    match value with
    | IRIf (_, t, f) -> armNeeds t || armNeeds f
    | _ -> false

/// True iff `e` is a node the C++ lane's `exprToCppCore` refuses outright in
/// expression position. Deliberately narrow: a false "not expression-shaped"
/// costs one non-inlined call per output cell, a false "expression-shaped"
/// a sentinel (CodeGenExprSupport's routing note). Lives here, ahead of the
/// optimizer, because kernel-invariant hoisting (Optimize, gap G151) needs the
/// SAME answer the C++ lane's `routeKernelBodyThroughCall` gets: whether a map
/// kernel is called per cell (its shadow frame pushed) or inlined.
let isNonExpressionNode (e: IRExpr) : bool =
    match e with
    | IRApplyCombinator _ | IRComposeApply _ -> true     // exprToCppCore: "unevaluated computation used as value"
    | IRMethodFor _ | IRObjectFor _ -> true              // exprToCppCore: "loop object used as value"
    | IRReduceCompute _ -> true                          // exprToCppCore: "reduce over a deferred computation ..."
    | IRCompute (IRApplyCombinator _) -> true            // genApplyCombinatorExpr: unconditional refusal
    // exprToCppCore: "functor_map in expression position". Only the computed
    // spelling: a bare IRFunctorMap is also a Reynolds sum's envelope.
    | IRCompute (IRFunctorMap _) -> true
    // no C++ expression decides cell by cell (G331, G592: isArrayWrapper)
    | _ -> isArrayWrapper e

/// Does the kernel body render as a single C++ expression? False when a
/// materializing node appears anywhere in it (including as an `IRLet` RHS, which
/// is the shape stage S2's Lowering half now produces for a kernel-local array).
let kernelBodyIsExpressionShaped (body: IRExpr) : bool =
    not (existsIRExpr isNonExpressionNode body)
