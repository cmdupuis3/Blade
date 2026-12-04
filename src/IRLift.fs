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
/// be hoisted to materialize its pool -- IRGram is NOT included, entering
/// only via the `gram` keyword's let-RHS); IREigh (same elaborator, two
/// pools plus the naming tuple); and IRSolve (same elaborator, one fresh
/// rank-1 pool plus its LU scratch).
let isInlineForm (e: IRExpr) : bool =
    match e with
    | IRMask _ | IRSort _ | IRIntersect _ | IRUnion _ | IRUnique _
    | IRGroupBy _ | IRGroupKeys _ | IRGroupBucket _ | IRGroupSizes _ | IRSegments _ | IRSegmentsGrid _ | IRUngroup _ | IRUngroupRows _ | IRUngroupGrid _ | IRTranspose _ | IRDecompact _ | IRArrayNegate _ | IRArrayConjugate _
    | IRReduceCompute _ | IRMatmul _ | IRGramApply _ | IREigh _ | IRSolve _ | IRLu _ | IRLuSolve _ -> true
    | IRCompute (IRApplyCombinator _) -> true
    // Every other node: classified, not defaulted (P3-12) -- a new IRExpr
    // variant must be placed here or above, never fall through a wildcard.
    | IRLit _ | IRVar _ | IRParam _ | IRBinOp _ | IRUnaryOp _ | IRArrayLit _ | IRIndex _
    | IRSlice _ | IRCurry _ | IRAppAt _ | IRTuple _ | IRComplex _ | IRFma _ | IRRandAt _ | IRTupleProj _
    | IRTupleCons _ | IRTupleDecons _ | IRFieldAccess _ | IRStructLit _ | IRIf _ | IRMatch _
    | IRLet _ | IRMethodFor _ | IRObjectFor _ | IRApplyCombinator _ | IRComposeApply _
    | IRBind _ | IRParallel _ | IRFusion _ | IRChoice _ | IRFallback _ | IRArrayProduct _
    | IRComposeObj _ | IRComposeMeth _ | IRCompose _ | IRFunctorMap _ | IRPure _ | IRCompute _
    | IRReynolds _ | IRGuard _ | IRSequence _ | IRReplicate _ | IRContains _ | IRDisplayEmit _
    | IRDisplayJson _ | IRDisplayNum _ | IRDisplayStr _ | IRReduce _ | IRProdSum _ | IRZip _
    | IRAlign _ | IRStack _ | IRGram _ | IRReverse _ | IRShift _ | IRDiag _ | IRJoin _
    | IRSubset _ | IRRange _ | IRVirtualReverse _ | IRHaloUnhash _ | IRArity _ | IRNth
    | IRZero _ | IRUnseededSeed _ | IRUninit _ | IRRank _ | IRPolyIndex _ | IRPolyTail _ | IRExtent _ | IRRaggedLookup _
    | IRCompoundMask _ | IRCompoundProject _ | IRSparseKeys _ | IROrbitClass _ | IROpaqueExtent
    | IRAssign _ | IRForRange _ | IRBeginPoolScope _ | IRReleasePools _ | IRConstraintCheck _ | IRBreakIf _ | IRReplayRow _ -> false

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
    | IRMask _ | IRSort _ | IRUnique _ | IRIntersect _ | IRUnion _ -> true
    // Shape-changing / contraction forms.
    | IRTranspose _ | IRDecompact _ | IRStack _ | IRJoin _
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
    | IRLit _ | IRVar _ | IRParam _ | IRBinOp _ | IRUnaryOp _ | IRIndex _ | IRSlice _
    | IRCurry _ | IRAppAt _ | IRTuple _ | IRComplex _ | IRFma _ | IRRandAt _ | IRTupleProj _ | IRTupleCons _
    | IRTupleDecons _ | IRFieldAccess _ | IRStructLit _ | IRIf _ | IRMatch _ | IRLet _
    | IRMethodFor _ | IRObjectFor _ | IRApplyCombinator _ | IRComposeApply _ | IRBind _
    | IRParallel _ | IRFusion _ | IRArrayProduct _ | IRComposeObj _ | IRComposeMeth _
    | IRCompose _ | IRFunctorMap _ | IRPure _ | IRCompute _ | IRReynolds _ | IRReplicate _
    | IRContains _ | IRDisplayEmit _ | IRDisplayJson _ | IRDisplayNum _ | IRDisplayStr _
    | IRReduce _ | IRReduceCompute _ | IRProdSum _ | IRZip _ | IRAlign _ | IRReverse _
    | IRShift _ | IRDiag _ | IRSubset _ | IRRange _ | IRVirtualReverse _ | IRHaloUnhash _
    | IRArity _ | IRNth | IRZero _ | IRUnseededSeed _ | IRRank _ | IRPolyIndex _ | IRPolyTail _ | IRExtent _
    | IRRaggedLookup _ | IRCompoundMask _ | IRCompoundProject _ | IRSparseKeys _
    | IROrbitClass _ | IROpaqueExtent | IRAssign _ | IRForRange _ | IRBeginPoolScope _ | IRReleasePools _ | IRConstraintCheck _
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
    | IRSlice _ | IRCurry _ | IRAppAt _ | IRTuple _ | IRComplex _ | IRFma _ | IRRandAt _ | IRTupleProj _
    | IRTupleCons _ | IRTupleDecons _ | IRFieldAccess _ | IRStructLit _ | IRIf _ | IRMatch _
    | IRLet _ | IRMethodFor _ | IRObjectFor _ | IRApplyCombinator _ | IRComposeApply _
    | IRBind _ | IRParallel _ | IRFusion _ | IRArrayProduct _ | IRComposeObj _ | IRComposeMeth _
    | IRCompose _ | IRFunctorMap _ | IRPure _ | IRCompute _ | IRReynolds _ | IRReplicate _
    | IRMask _ | IRIntersect _ | IRUnion _ | IRUnique _ | IRContains _ | IRDisplayEmit _
    | IRDisplayJson _ | IRDisplayNum _ | IRDisplayStr _ | IRGroupBy _ | IRGroupKeys _
    | IRGroupBucket _ | IRSegments _ | IRSegmentsGrid _ | IRUngroupGrid _ | IRUngroupRows _
    | IRUngroup _ | IRGroupSizes _ | IRSort _ | IRReduce _ | IRReduceCompute _ | IRProdSum _
    | IRZip _ | IRAlign _ | IRStack _ | IRTranspose _ | IRDecompact _ | IRGram _ | IRGramApply _
    | IRMatmul _ | IREigh _ | IRSolve _ | IRLu _ | IRLuSolve _ | IRArrayNegate _
    | IRArrayConjugate _ | IRReverse _ | IRShift _ | IRDiag _ | IRJoin _ | IRSubset _
    | IRRange _ | IRVirtualReverse _ | IRHaloUnhash _ | IRArity _ | IRNth | IRZero _ | IRUnseededSeed _ | IRUninit _ | IRRank _
    | IRPolyIndex _ | IRPolyTail _ | IRExtent _ | IRRaggedLookup _ | IRCompoundMask _
    | IRCompoundProject _ | IRSparseKeys _ | IROrbitClass _ | IROpaqueExtent | IRAssign _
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
    | IRSlice _ | IRCurry _ | IRAppAt _ | IRTuple _ | IRComplex _ | IRFma _ | IRRandAt _ | IRTupleProj _
    | IRTupleCons _ | IRTupleDecons _ | IRFieldAccess _ | IRStructLit _ | IRIf _ | IRMatch _
    | IRLet _ | IRMethodFor _ | IRObjectFor _ | IRApplyCombinator _ | IRComposeApply _
    | IRBind _ | IRParallel _ | IRFusion _ | IRChoice _ | IRFallback _ | IRArrayProduct _
    | IRComposeObj _ | IRComposeMeth _ | IRCompose _ | IRFunctorMap _ | IRPure _ | IRCompute _
    | IRReynolds _ | IRGuard _ | IRSequence _ | IRReplicate _ | IRMask _ | IRIntersect _
    | IRUnion _ | IRUnique _ | IRContains _ | IRDisplayEmit _ | IRDisplayJson _ | IRDisplayNum _
    | IRDisplayStr _ | IRGroupBucket _ | IRUngroupGrid _ | IRUngroupRows _ | IRUngroup _
    | IRGroupSizes _ | IRSort _ | IRReduce _ | IRReduceCompute _ | IRProdSum _ | IRZip _
    | IRAlign _ | IRStack _ | IRTranspose _ | IRDecompact _ | IRGram _ | IRGramApply _
    | IRMatmul _ | IREigh _ | IRSolve _ | IRLu _ | IRLuSolve _ | IRArrayNegate _
    | IRArrayConjugate _ | IRReverse _ | IRShift _ | IRDiag _ | IRJoin _ | IRSubset _
    | IRRange _ | IRVirtualReverse _ | IRHaloUnhash _ | IRArity _ | IRNth | IRZero _ | IRUnseededSeed _ | IRUninit _ | IRRank _
    | IRPolyIndex _ | IRPolyTail _ | IRExtent _ | IRRaggedLookup _ | IRCompoundMask _
    | IRCompoundProject _ | IRSparseKeys _ | IROrbitClass _ | IROpaqueExtent | IRAssign _
    | IRForRange _ | IRBeginPoolScope _ | IRReleasePools _ | IRConstraintCheck _ | IRBreakIf _ | IRReplayRow _ -> false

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
    | IRSlice _ | IRCurry _ | IRAppAt _ | IRTuple _ | IRComplex _ | IRFma _ | IRRandAt _ | IRTupleProj _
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
    | IRRange _ | IRVirtualReverse _ | IRHaloUnhash _ | IRArity _ | IRNth | IRZero _ | IRUnseededSeed _ | IRUninit _ | IRRank _
    | IRPolyIndex _ | IRPolyTail _ | IRExtent _ | IRRaggedLookup _ | IRCompoundMask _
    | IRCompoundProject _ | IRSparseKeys _ | IROrbitClass _ | IROpaqueExtent | IRAssign _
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
    // `gram(A, B) * 2.0` -- the same shape again, and its omission was a plain
    // oversight rather than a decision. `isInlineForm`'s header says IRGram
    // "enters only via the `gram` keyword's let-RHS", but that premise is
    // false for a CONSUMED gram: the operand slot of an elementwise op is an
    // ordinary expression position, and the nest read an `arr0` it never
    // declared. IRGram allocates one fresh pool with its own extents table, so
    // it hoists exactly like IRMatmul beside it.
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
    | IRLit _ | IRVar _ | IRParam _ | IRBinOp _ | IRUnaryOp _ | IRArrayLit _ | IRSlice _
    | IRCurry _ | IRTuple _ | IRComplex _ | IRFma _ | IRRandAt _ | IRTupleProj _ | IRTupleCons _
    | IRTupleDecons _ | IRFieldAccess _ | IRStructLit _ | IRIf _ | IRMatch _ | IRLet _
    | IRMethodFor _ | IRObjectFor _ | IRApplyCombinator _ | IRComposeApply _ | IRBind _
    | IRParallel _ | IRFusion _ | IRChoice _ | IRFallback _ | IRArrayProduct _ | IRComposeObj _
    | IRComposeMeth _ | IRCompose _ | IRFunctorMap _ | IRPure _ | IRReynolds _ | IRGuard _
    | IRSequence _ | IRReplicate _ | IRMask _ | IRIntersect _ | IRUnion _ | IRUnique _
    | IRContains _ | IRDisplayEmit _ | IRDisplayJson _ | IRDisplayNum _ | IRDisplayStr _
    | IRGroupBy _ | IRGroupKeys _ | IRGroupBucket _ | IRSegments _ | IRSegmentsGrid _
    | IRUngroupGrid _ | IRUngroupRows _ | IRUngroup _ | IRGroupSizes _ | IRSort _ | IRReduce _
    | IRReduceCompute _ | IRProdSum _ | IRZip _ | IRAlign _ | IRStack _ | IRTranspose _
    | IRDecompact _ | IREigh _ | IRLu _ | IRArrayNegate _ | IRArrayConjugate _ | IRReverse _
    | IRShift _ | IRDiag _ | IRJoin _ | IRSubset _ | IRRange _ | IRVirtualReverse _
    | IRHaloUnhash _ | IRArity _ | IRNth | IRZero _ | IRUnseededSeed _ | IRUninit _ | IRRank _ | IRPolyIndex _ | IRPolyTail _
    | IRExtent _ | IRRaggedLookup _ | IRCompoundMask _ | IRCompoundProject _ | IRSparseKeys _
    | IROrbitClass _ | IROpaqueExtent | IRAssign _ | IRForRange _ | IRBeginPoolScope _ | IRReleasePools _ | IRConstraintCheck _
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
/// CodeGen's `producesWrapperOf` IRIf arm. Changing one without the other trades
/// the undeclared `arr<i>` for a pointer with no `.extents`.
///
/// Scalar selects are untouched -- they render inline as an ordinary ternary
/// and never occupy an array slot.
let internal isArrayValuedSelect (e: IRExpr) : bool =
    match e with
    | IRIf _ ->
        match typeOf e with
        | ArrayElem _ -> true
        | _ -> false
    // Every other node: classified, not defaulted (P3-12) -- a new IRExpr
    // variant must be placed here or above, never fall through a wildcard.
    | IRLit _ | IRVar _ | IRParam _ | IRBinOp _ | IRUnaryOp _ | IRArrayLit _ | IRIndex _
    | IRSlice _ | IRCurry _ | IRAppAt _ | IRTuple _ | IRComplex _ | IRFma _ | IRRandAt _ | IRTupleProj _
    | IRTupleCons _ | IRTupleDecons _ | IRFieldAccess _ | IRStructLit _ | IRMatch _ | IRLet _
    | IRMethodFor _ | IRObjectFor _ | IRApplyCombinator _ | IRComposeApply _ | IRBind _
    | IRParallel _ | IRFusion _ | IRChoice _ | IRFallback _ | IRArrayProduct _ | IRComposeObj _
    | IRComposeMeth _ | IRCompose _ | IRFunctorMap _ | IRPure _ | IRCompute _ | IRReynolds _
    | IRGuard _ | IRSequence _ | IRReplicate _ | IRMask _ | IRIntersect _ | IRUnion _
    | IRUnique _ | IRContains _ | IRDisplayEmit _ | IRDisplayJson _ | IRDisplayNum _
    | IRDisplayStr _ | IRGroupBy _ | IRGroupKeys _ | IRGroupBucket _ | IRSegments _
    | IRSegmentsGrid _ | IRUngroupGrid _ | IRUngroupRows _ | IRUngroup _ | IRGroupSizes _
    | IRSort _ | IRReduce _ | IRReduceCompute _ | IRProdSum _ | IRZip _ | IRAlign _ | IRStack _
    | IRTranspose _ | IRDecompact _ | IRGram _ | IRGramApply _ | IRMatmul _ | IREigh _
    | IRSolve _ | IRLu _ | IRLuSolve _ | IRArrayNegate _ | IRArrayConjugate _ | IRReverse _
    | IRShift _ | IRDiag _ | IRJoin _ | IRSubset _ | IRRange _ | IRVirtualReverse _
    | IRHaloUnhash _ | IRArity _ | IRNth | IRZero _ | IRUnseededSeed _ | IRUninit _ | IRRank _ | IRPolyIndex _ | IRPolyTail _
    | IRExtent _ | IRRaggedLookup _ | IRCompoundMask _ | IRCompoundProject _ | IRSparseKeys _
    | IROrbitClass _ | IROpaqueExtent | IRAssign _ | IRForRange _ | IRBeginPoolScope _ | IRReleasePools _ | IRConstraintCheck _
    | IRBreakIf _ | IRReplayRow _ -> false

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
    | IRSlice _ | IRCurry _ | IRAppAt _ | IRTuple _ | IRComplex _ | IRFma _ | IRRandAt _ | IRTupleProj _
    | IRTupleCons _ | IRTupleDecons _ | IRFieldAccess _ | IRStructLit _ | IRIf _ | IRMatch _
    | IRLet _ | IRMethodFor _ | IRObjectFor _ | IRBind _ | IRParallel _ | IRFusion _
    | IRChoice _ | IRFallback _ | IRArrayProduct _ | IRComposeObj _ | IRComposeMeth _
    | IRCompose _ | IRFunctorMap _ | IRPure _ | IRCompute _ | IRReynolds _ | IRGuard _
    | IRSequence _ | IRReplicate _ | IRMask _ | IRIntersect _ | IRUnion _ | IRUnique _
    | IRContains _ | IRDisplayEmit _ | IRDisplayJson _ | IRDisplayNum _ | IRDisplayStr _
    | IRGroupBy _ | IRGroupKeys _ | IRGroupBucket _ | IRSegments _ | IRSegmentsGrid _
    | IRUngroupGrid _ | IRUngroupRows _ | IRUngroup _ | IRGroupSizes _ | IRSort _ | IRReduce _
    | IRReduceCompute _ | IRProdSum _ | IRZip _ | IRAlign _ | IRStack _ | IRTranspose _
    | IRDecompact _ | IRGram _ | IRGramApply _ | IRMatmul _ | IREigh _ | IRSolve _ | IRLu _
    | IRLuSolve _ | IRArrayNegate _ | IRArrayConjugate _ | IRReverse _ | IRShift _ | IRDiag _
    | IRJoin _ | IRSubset _ | IRRange _ | IRVirtualReverse _ | IRHaloUnhash _ | IRArity _
    | IRNth | IRZero _ | IRUnseededSeed _ | IRUninit _ | IRRank _ | IRPolyIndex _ | IRPolyTail _ | IRExtent _ | IRRaggedLookup _
    | IRCompoundMask _ | IRCompoundProject _ | IRSparseKeys _ | IROrbitClass _ | IROpaqueExtent
    | IRAssign _ | IRForRange _ | IRBeginPoolScope _ | IRReleasePools _ | IRConstraintCheck _ | IRBreakIf _ | IRReplayRow _ -> false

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
    | IRSlice _ | IRCurry _ | IRAppAt _ | IRTuple _ | IRComplex _ | IRFma _ | IRRandAt _ | IRTupleProj _
    | IRTupleCons _ | IRTupleDecons _ | IRStructLit _ | IRIf _ | IRMatch _ | IRLet _
    | IRMethodFor _ | IRObjectFor _ | IRApplyCombinator _ | IRComposeApply _ | IRBind _
    | IRParallel _ | IRFusion _ | IRChoice _ | IRFallback _ | IRArrayProduct _ | IRComposeObj _
    | IRComposeMeth _ | IRCompose _ | IRFunctorMap _ | IRPure _ | IRCompute _ | IRReynolds _
    | IRGuard _ | IRSequence _ | IRReplicate _ | IRMask _ | IRIntersect _ | IRUnion _
    | IRUnique _ | IRContains _ | IRDisplayEmit _ | IRDisplayJson _ | IRDisplayNum _
    | IRDisplayStr _ | IRGroupBy _ | IRGroupKeys _ | IRGroupBucket _ | IRSegments _
    | IRSegmentsGrid _ | IRUngroupGrid _ | IRUngroupRows _ | IRUngroup _ | IRGroupSizes _
    | IRSort _ | IRReduce _ | IRReduceCompute _ | IRProdSum _ | IRZip _ | IRAlign _ | IRStack _
    | IRTranspose _ | IRDecompact _ | IRGram _ | IRGramApply _ | IRMatmul _ | IREigh _
    | IRSolve _ | IRLu _ | IRLuSolve _ | IRArrayNegate _ | IRArrayConjugate _ | IRReverse _
    | IRShift _ | IRDiag _ | IRJoin _ | IRSubset _ | IRRange _ | IRVirtualReverse _
    | IRHaloUnhash _ | IRArity _ | IRNth | IRZero _ | IRUnseededSeed _ | IRUninit _ | IRRank _ | IRPolyIndex _ | IRPolyTail _
    | IRExtent _ | IRRaggedLookup _ | IRCompoundMask _ | IRCompoundProject _ | IRSparseKeys _
    | IROrbitClass _ | IROpaqueExtent | IRAssign _ | IRForRange _ | IRBeginPoolScope _ | IRReleasePools _ | IRConstraintCheck _
    | IRBreakIf _ | IRReplayRow _ -> false

/// Lift a single child if it's an inline form. Returns either ([], child)
/// for the no-rewrite case, or ([(id, ty, child)], IRVar(id, ty)) for the
/// lifted case.
///
/// Also peels any IRLet chain the descendant produced, so the chain
/// bindings hoist alongside any new lift binding to the caller's wrap
/// point.
let liftChild (builder: IRBuilder) (child: IRExpr) : (IRId * IRType * IRExpr) list * IRExpr =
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

/// Like `liftChild`, but additionally lifts IRArrayLit. Used at sites
/// where an inline IRArrayLit can't render (struct field values, function
/// args). NOT used at IRArrayLit element positions -- there, the inner
/// IRArrayLit must remain so the genArrayLiteral walker sees full nesting
/// depth (otherwise dims and per-leaf indexing break).
let liftChildIncludingArrayLit (builder: IRBuilder) (child: IRExpr) : (IRId * IRType * IRExpr) list * IRExpr =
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

/// Like `liftChild`, but ALSO hoists array-typed applications, partial index
/// reads and forced computations -- i.e. everything `isNestedLoopComputeArg`
/// covers. Used for the LINALG intrinsic operands (`gram`, `matmul`): their
/// emission spells each operand's C++ text more than once (`X.extents[0]`,
/// `X.extents[1]`, `X.data`), so an unhoisted call operand would be
/// re-invoked per occurrence, allocating a fresh array each time and handing
/// the contraction two different (if equal-valued) pools.
let liftChildEvaluatedOnce (builder: IRBuilder) (child: IRExpr) : (IRId * IRType * IRExpr) list * IRExpr =
    let (peeled, inner) = peelLetChain child
    if isInlineForm inner || isNestedLoopComputeArg inner || isArrayFieldAccess inner then
        let id = builder.FreshId()
        let ty = typeOf inner
        (peeled @ [(id, ty, inner)], IRVar (id, ty))
    else
        (peeled, inner)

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
/// (`isArrayFieldAccess`, `isNestedLoopComputeArg`, `isInlineArrayLitArg`,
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
            isInlineForm e || isArrayFieldAccess e || isNestedLoopComputeArg e
            || isInlineArrayLitArg e || isArrayValuedSelect e || isNestedLoopFormArg e
            || isStatementShapedArraysArg e
    if needsName then
        let id = builder.FreshId()
        // IRArrayLit carries its array type in the node rather than through
        // `typeOf` (mirroring liftChildIncludingArrayLit).
        let ty = match inner with IRArrayLit (_, arrTy) -> mkArrayLike arrTy | _ -> typeOf inner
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
/// per-leg TUPLE of seeds is left as it is.
let foldSeedNeedsBinding (seed: IRExpr) : bool =
    let isMapValue (v: IRExpr) =
        match v with
        | IRApplyCombinator _ | IRComposeApply _ | IRReduceCompute _
        | IRCompute (IRApplyCombinator _) | IRCompute (IRComposeApply _) -> true
        | _ -> false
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

/// Lift a list of children, accumulating bindings.
let liftChildren (builder: IRBuilder) (children: IRExpr list) : (IRId * IRType * IRExpr) list * IRExpr list =
    children |> List.fold (fun (binds, acc) child ->
        let (b, c) = liftChild builder child
        (binds @ b, acc @ [c])) ([], [])

/// Wrap an expression with a sequence of let-bindings (innermost first).
let wrapLets (bindings: (IRId * IRType * IRExpr) list) (body: IRExpr) : IRExpr =
    List.foldBack (fun (id, _, v) acc -> IRLet (id, v, acc)) bindings body

/// Walk an expression bottom-up, hoisting any inline form found in a
/// non-blessed child position into a fresh IRLet wrapping the parent.
///
/// Note: when an inline form is itself the IRLet-RHS, we leave it alone
/// (that's the canonical position). When it's nested inside IRMethodFor's
/// or IRApplyCombinator's Arrays list, we also leave it -- codegen's
/// auto-materialize handles those positions.
let rec liftExpr (builder: IRBuilder) (expr: IRExpr) : IRExpr =
    match expr with
    // Leaves: nothing to do
    | IRLit _ | IRVar _ | IRParam _ | IRNth | IRZero _ | IRUnseededSeed _ | IRUninit _
    | IRRange _ | IRVirtualReverse _ | IRArity _
    | IROpaqueExtent -> expr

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
        let value' = liftExpr builder value
        let body' = liftExpr builder body
        match peelLetChain value' with
        | (hoisted, tail) when not hoisted.IsEmpty && isStatementShaped tail ->
            wrapLets hoisted (IRLet (id, tail, body'))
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
        let a' = liftExpr builder a
        let p' = liftExpr builder p
        let (binds, aFinal) = liftChildIncludingArrayLit builder a'
        wrapLets binds (IRMask (aFinal, p'))
    | IRSort (a, k) ->
        let a' = liftExpr builder a
        let k' = liftExpr builder k
        let (binds, aFinal) = liftChildIncludingArrayLit builder a'
        wrapLets binds (IRSort (aFinal, k'))
    | IRIntersect (a, b) ->
        let a' = liftExpr builder a
        let b' = liftExpr builder b
        let (bindsA, aFinal) = liftChildIncludingArrayLit builder a'
        let (bindsB, bFinal) = liftChildIncludingArrayLit builder b'
        wrapLets (bindsA @ bindsB) (IRIntersect (aFinal, bFinal))
    | IRUnion (a, b) ->
        let a' = liftExpr builder a
        let b' = liftExpr builder b
        let (bindsA, aFinal) = liftChildIncludingArrayLit builder a'
        let (bindsB, bFinal) = liftChildIncludingArrayLit builder b'
        wrapLets (bindsA @ bindsB) (IRUnion (aFinal, bFinal))
    | IRUnique a ->
        let a' = liftExpr builder a
        let (binds, aFinal) = liftChildIncludingArrayLit builder a'
        wrapLets binds (IRUnique aFinal)
    | IRGroupBy (v, k) -> IRGroupBy (liftExpr builder v, liftExpr builder k)
    | IRGroupKeys ks -> IRGroupKeys (List.map (liftExpr builder) ks)
    | IRSegments _ -> expr
    | IRUngroup (g, src) -> IRUngroup (liftExpr builder g, src)
    | IRUngroupRows (rows, offs, src) -> IRUngroupRows (List.map (liftExpr builder) rows, offs, src)
    | IRSegmentsGrid _ -> expr
    | IRUngroupGrid (g, srcs, b) -> IRUngroupGrid (liftExpr builder g, srcs, b)
    // The gk operand is a bare name by construction (inferGroupBucket refuses
    // anything else), so there is nothing to lift out of it.
    | IRGroupBucket gk -> IRGroupBucket (liftExpr builder gk)
    | IRGroupSizes gk -> IRGroupSizes (liftExpr builder gk)

    // Contains returns a scalar Bool -- its array argument may be an inline
    // form that needs lifting (so codegen can read .extents off a named binding).
    | IRContains (arr, v) ->
        let arr' = liftExpr builder arr
        let v' = liftExpr builder v
        let (binds, arrFinal) = liftChild builder arr'
        wrapLets binds (IRContains (arrFinal, v'))

    // display.emit's payload is a plain String scalar -- nothing to lift, but
    // the child still recurses so an inline form INSIDE the payload
    // expression is handled like anywhere else.
    | IRDisplayEmit (h, q, data, m, idOpt) ->
        IRDisplayEmit (h, q, liftExpr builder data, m, Option.map (liftExpr builder) idOpt)

    // display.json_array consumes an ARRAY: recurse, then hoist an inline
    // form in the data slot into a let, exactly like IRReduce's array slot.
    | IRDisplayJson (r, data) ->
        let data' = liftExpr builder data
        let (binds, dataFinal) = liftChild builder data'
        wrapLets binds (IRDisplayJson (r, dataFinal))
    | IRDisplayNum data -> IRDisplayNum (liftExpr builder data)
    | IRDisplayStr data -> IRDisplayStr (liftExpr builder data)

    // Single-child consumers where the array slot can hold an inline form.
    //
    // Both use liftChildIncludingLoopApp, not liftChild: neither emitter has a
    // rendering for a synthesized elementwise loop application, so an operand
    // holding one (`x - s`, when TypeCheck's method_for re-synthesis is skipped
    // -- see that helper's note) reached exprToCpp and rendered as codegen's
    // LOOP_OBJECT_USED_AS_VALUE sentinel. Hoisting it to its own let-RHS is
    // what writing the intermediate `let` by hand already does.
    | IRReduce (arr, kernel, init) ->
        let arr' = liftExpr builder arr
        let kernel' = liftExpr builder kernel
        let init' = init |> Option.map (liftExpr builder)
        let (binds, arrFinal) = liftChildIncludingLoopApp builder arr'
        // a seed holding a map is bound before the fold, after the operand's
        // own hoisted lets (operand, then seed: the evaluation order)
        let (seedBinds, initFinal) =
            match init' with
            | Some s -> let (b, s') = liftFoldSeed builder s in (b, Some s')
            | None -> ([], None)
        wrapLets (binds @ seedBinds) (IRReduce (arrFinal, kernel', initFinal))
    | IRReduceCompute (comp, kernel, seed) ->
        // The computation child is a deferred combinator (apply/fusion
        // tree) -- never lift it into a binding (it has no materialized
        // value); recurse for nested inline forms in kernel arrays/seed.
        // A seed holding a map stays here: the emitter binds it at the seed
        // stage, after the fold's operand stage (foldSeedNeedsBinding, G207).
        IRReduceCompute (liftExpr builder comp, liftExpr builder kernel, liftExpr builder seed)
    | IRProdSum args ->
        // Every operand slot can hold an inline form; lift each so codegen
        // reads .extents off named bindings. `liftDeferredOperand`, not
        // `liftChildIncludingLoopApp`: the fused IIFE reads EVERY operand by
        // name, so a still-deferred combinator has to be hoisted too (see its
        // doc -- the alternative is the sentinel spliced into the subscript).
        let (allBinds, finals) =
            args |> List.fold (fun (bs, fs) a ->
                let a' = liftExpr builder a
                let (b, aFinal) = liftDeferredOperand builder a'
                (bs @ b, fs @ [aFinal])) ([], [])
        wrapLets allBinds (IRProdSum finals)
    | IRExtent (arr, dim) ->
        let arr' = liftExpr builder arr
        let (binds, arrFinal) = liftChild builder arr'
        wrapLets binds (IRExtent (arrFinal, dim))
    | IRIndex (arr, idxs, identity) ->
        let arr' = liftExpr builder arr
        let idxs' = idxs |> List.map (liftExpr builder)
        let (binds, arrFinal) = liftChild builder arr'
        wrapLets binds (IRIndex (arrFinal, idxs', identity))
    | IRSlice (arr, dim, s, e) ->
        let arr' = liftExpr builder arr
        let s' = liftExpr builder s
        let e' = liftExpr builder e
        let (binds, arrFinal) = liftChild builder arr'
        wrapLets binds (IRSlice (arrFinal, dim, s', e'))
    | IRSubset (arr, dim, s, l) ->
        let arr' = liftExpr builder arr
        let s' = liftExpr builder s
        let l' = liftExpr builder l
        let (binds, arrFinal) = liftChild builder arr'
        wrapLets binds (IRSubset (arrFinal, dim, s', l'))
    | IRCurry (arr, idx, r) ->
        let arr' = liftExpr builder arr
        let idx' = liftExpr builder idx
        let (binds, arrFinal) = liftChild builder arr'
        wrapLets binds (IRCurry (arrFinal, idx', r))
    | IRTranspose (arr, d1, d2) ->
        let arr' = liftExpr builder arr
        let (binds, arrFinal) = liftChild builder arr'
        wrapLets binds (IRTranspose (arrFinal, d1, d2))
    | IRDecompact (arr, d) ->
        let arr' = liftExpr builder arr
        let (binds, arrFinal) = liftChild builder arr'
        wrapLets binds (IRDecompact (arrFinal, d))
    | IRHaloUnhash (w, o) ->
        // Scalar coordinate read; the window is a param var -- nothing to lift.
        IRHaloUnhash (liftExpr builder w, o)
    // Both linalg intrinsics use the evaluate-once lift: their emitters spell
    // each operand several times (extents + data), so a call/index operand has
    // to arrive as a named binding.
    | IRGram (l, r, s) ->
        let l' = liftExpr builder l
        let r' = liftExpr builder r
        let (bindsL, lFinal) = liftChildEvaluatedOnce builder l'
        let (bindsR, rFinal) = liftChildEvaluatedOnce builder r'
        wrapLets (bindsL @ bindsR) (IRGram (lFinal, rFinal, s))
    | IRGramApply (l, r, x) ->
        let l' = liftExpr builder l
        let r' = liftExpr builder r
        let x' = liftExpr builder x
        let (bindsL, lFinal) = liftChildEvaluatedOnce builder l'
        let (bindsR, rFinal) = liftChildEvaluatedOnce builder r'
        let (bindsX, xFinal) = liftChildEvaluatedOnce builder x'
        wrapLets (bindsL @ bindsR @ bindsX) (IRGramApply (lFinal, rFinal, xFinal))
    | IRMatmul (l, r) ->
        let l' = liftExpr builder l
        let r' = liftExpr builder r
        let (bindsL, lFinal) = liftChildEvaluatedOnce builder l'
        let (bindsR, rFinal) = liftChildEvaluatedOnce builder r'
        wrapLets (bindsL @ bindsR) (IRMatmul (lFinal, rFinal))
    | IRLu matrix ->
        let m' = liftExpr builder matrix
        let (binds, mFinal) = liftChildEvaluatedOnce builder m'
        wrapLets binds (IRLu mFinal)
    | IRLuSolve (l, p, b, t) ->
        let l' = liftExpr builder l
        let p' = liftExpr builder p
        let b' = liftExpr builder b
        let (bindsL, lFinal) = liftChildEvaluatedOnce builder l'
        let (bindsP, pFinal) = liftChildEvaluatedOnce builder p'
        let (bindsB, bFinal) = liftChildEvaluatedOnce builder b'
        wrapLets (bindsL @ bindsP @ bindsB) (IRLuSolve (lFinal, pFinal, bFinal, t))
    | IREigh operand ->
        // Same evaluate-once lift, same reason: `materializeEighForm` spells
        // the operand THREE times (`.extents[0]`, and `.data` twice, bare and
        // via `pool_base`), so `eigh(f(A))` would otherwise re-invoke `f`
        // per occurrence, each call allocating a fresh pool.
        let operand' = liftExpr builder operand
        let (binds, opFinal) = liftChildEvaluatedOnce builder operand'
        wrapLets binds (IREigh opFinal)
    | IRSolve (a, b) ->
        // Same evaluate-once lift as matmul/eigh, and needed harder here:
        // `materializeSolveForm` spells A FIVE times (`.extents[0]` twice plus
        // `.data` in the copy-in loop and in either dispatch arm), so
        // `solve(f(A), b)` would otherwise re-invoke `f` per occurrence, each
        // call allocating a fresh pool -- and, worse, factorize a different
        // matrix than the one whose extent bounded the loops.
        let a' = liftExpr builder a
        let b' = liftExpr builder b
        let (bindsA, aFinal) = liftChildEvaluatedOnce builder a'
        let (bindsB, bFinal) = liftChildEvaluatedOnce builder b'
        wrapLets (bindsA @ bindsB) (IRSolve (aFinal, bFinal))
    // liftChildIncludingLoopApp, not liftChild, for the same reason as
    // IRReduce/IRProdSum above: the whole-array negate/conjugate emitters have
    // no rendering for a synthesized elementwise loop application, so
    // `-(A [-] B)` -- a bracketed op, which lowers to IRApp(IRObjectFor ..) --
    // reached exprToCpp and rendered as codegen's LOOP_OBJECT_USED_AS_VALUE
    // sentinel. Bare `A [-] B` already worked because a let-RHS is a blessed
    // position; only the wrapped form fell through.
    | IRArrayNegate arr ->
        let arr' = liftExpr builder arr
        let (binds, arrFinal) = liftChildIncludingLoopApp builder arr'
        wrapLets binds (IRArrayNegate arrFinal)
    | IRArrayConjugate arr ->
        let arr' = liftExpr builder arr
        let (binds, arrFinal) = liftChildIncludingLoopApp builder arr'
        wrapLets binds (IRArrayConjugate arrFinal)
    | IRReverse (arr, d) ->
        let arr' = liftExpr builder arr
        let (binds, arrFinal) = liftChild builder arr'
        wrapLets binds (IRReverse (arrFinal, d))
    | IRDiag arr ->
        let arr' = liftExpr builder arr
        let (binds, arrFinal) = liftChild builder arr'
        wrapLets binds (IRDiag arrFinal)
    | IRRank arr ->
        let arr' = liftExpr builder arr
        let (binds, arrFinal) = liftChild builder arr'
        wrapLets binds (IRRank arrFinal)
    | IRShift (arr, d, off, bm) ->
        let arr' = liftExpr builder arr
        let off' = liftExpr builder off
        let (binds, arrFinal) = liftChild builder arr'
        wrapLets binds (IRShift (arrFinal, d, off', bm))

    // Multi-child consumers (any arg can be an inline form)
    | IRAppAt (fn, args, retTy, _) ->
        // Function args may contain inline IRArrayLit (e.g.,
        // `f([1.0, 2.0, 3.0])`) which can't render inline. Use the
        // extended helper that lifts both inline forms and IRArrayLit.
        let fn' = liftExpr builder fn
        let args' = args |> List.map (liftExpr builder)
        // A SYNTHESIZED LOOP APPLICATION (`IRApp(IRObjectFor ...)`, the shape
        // an array/scalar broadcast lowers to) does not consume its args as
        // ordinary call arguments: they are the loop's ARRAY OPERANDS, named
        // positionally by genObjectForApplication. They need the loop-form
        // Arrays hoisting rule, not the call-argument one -- see
        // `liftLoopAppOperand`.
        // A plain RANGE in an ordinary call-argument slot (`tot(0..5)`,
        // `tot(range<I>)`) is hoisted to its own let, as in the by-name
        // operand slots of `liftChildIncludingLoopApp`: the callee takes an
        // array, and a bare IRRange has no rendering as a value outside a
        // binding (BL7001 "no rule for IRRange in expression position") --
        // binding it by hand first was the only spelling that compiled. Same
        // spelled array type as there, for the same reason. Compound, sparse
        // and symmetric ranges keep their existing (loud) path.
        let liftCallArg (a: IRExpr) =
            match liftChildIncludingArrayLit builder a with
            | (binds, (IRRange (ixs, _) as r))
                when ixs |> List.forall (fun ix -> ix.IxKind = IxKPlain && ix.Symmetry = SymNone) ->
                let id = builder.FreshId()
                let ty = mkArrayLike { ElemType = IRTScalar ETInt64; IndexTypes = ixs; IsVirtual = false; Identity = None }
                (binds @ [(id, ty, r)], IRVar (id, ty))
            | res -> res
        let liftArg =
            match fn' with
            | IRObjectFor _ -> liftLoopAppOperand builder
            | _ -> liftCallArg
        let (binds, argsFinal) =
            args' |> List.fold (fun (accB, accA) a ->
                let (b, a') = liftArg a
                (accB @ b, accA @ [a'])) ([], [])
        wrapLets binds (IRApp (fn', argsFinal, retTy))
    | IRJoin (arrs, dim) ->
        // A LITERAL operand is hoisted too, as a call argument's is: the join
        // materializer renders each operand as an expression, and inside a
        // kernel body `join([0.0, 0.0], row(k), 0)` reached it as a bare
        // IRArrayLit (BL7001 "no rule for IRArrayLit in expression position").
        let arrs' = arrs |> List.map (liftExpr builder)
        let (binds, arrsFinal) =
            arrs' |> List.fold (fun (accB, accA) a ->
                let (b, a') = liftChildIncludingArrayLit builder a
                (accB @ b, accA @ [a'])) ([], [])
        wrapLets binds (IRJoin (arrsFinal, dim))
    | IRStack arrs ->
        let arrs' = arrs |> List.map (liftExpr builder)
        let (binds, arrsFinal) = liftChildren builder arrs'
        wrapLets binds (IRStack arrsFinal)
    | IRZip arrs ->
        let arrs' = arrs |> List.map (liftExpr builder)
        let (binds, arrsFinal) = liftChildren builder arrs'
        wrapLets binds (IRZip arrsFinal)
    | IRAlign (arrs, sp) ->
        let arrs' = arrs |> List.map (liftExpr builder)
        let (binds, arrsFinal) = liftChildren builder arrs'
        wrapLets binds (IRAlign (arrsFinal, sp))
    | IRTuple es ->
        // A tuple component is a VALUE slot, like a function argument: an
        // inline array literal there (`f(([1.5, 2.0], [2, 3]))`, `let t =
        // ([1.0], 2)`) has no expression rendering and reached codegen as
        // BL7001 "no rule for IRArrayLit". Hoisted to its own let-RHS it takes
        // the road binding the component by hand takes. A NESTED tuple's own
        // hoists come back as a let chain, which the helper peels up here.
        let es' = es |> List.map (liftExpr builder)
        let (binds, esFinal) =
            es' |> List.fold (fun (accB, accE) e ->
                let (b, e') = liftChildIncludingArrayLit builder e
                (accB @ b, accE @ [e'])) ([], [])
        wrapLets binds (IRTuple esFinal)
    | IRComplex (re, im) ->
        let re' = liftExpr builder re
        let im' = liftExpr builder im
        let (binds, esFinal) = liftChildren builder [re'; im']
        match esFinal with
        | [reF; imF] -> wrapLets binds (IRComplex (reF, imF))
        | _ -> wrapLets binds (IRComplex (re', im'))  // unreachable; defensive
    | IRFma (a, b, c) ->
        let a' = liftExpr builder a
        let b' = liftExpr builder b
        let c' = liftExpr builder c
        let (binds, esFinal) = liftChildren builder [a'; b'; c']
        match esFinal with
        | [aF; bF; cF] -> wrapLets binds (IRFma (aF, bF, cF))
        | _ -> wrapLets binds (IRFma (a', b', c'))  // unreachable; defensive
    | IRRandAt (kind, args, weights) ->
        let ops = args @ (weights |> Option.map fst |> Option.toList) |> List.map (liftExpr builder)
        let (binds, esFinal) = liftChildren builder ops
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
        let es' = es |> List.map (liftExpr builder)
        let (binds, esPeeled) = es' |> List.fold (fun (accB, accE) e ->
            let (b, e') = peelLetChain e
            if isInlineForm e' && (match typeOf e' with ArrayElem _ -> false | _ -> true) then
                let id = builder.FreshId()
                let ty = typeOf e'
                (accB @ b @ [(id, ty, e')], accE @ [IRVar (id, ty)])
            else (accB @ b, accE @ [e'])) ([], [])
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
        let (lBinds, lFinal) = liftChild builder (liftExpr builder l)
        let r' = liftExpr builder r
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
        let l' = liftExpr builder l
        let r' = liftExpr builder r
        let (lBinds, lFinal) = liftChild builder l'
        let (rBinds, rFinal) = liftChild builder r'
        wrapLets (lBinds @ rBinds) (IRBinOp (mode, op, lFinal, rFinal, loc))
    | IRUnaryOp (op, e) ->
        let e' = liftExpr builder e
        let (binds, eFinal) = liftChild builder e'
        wrapLets binds (IRUnaryOp (op, eFinal))

    // Pass-through traversals (no lift at this level; descend into sub-expressions)
    | IRTupleProj (e, i, fl) -> IRTupleProj (liftExpr builder e, i, fl)
    | IRTupleCons (h, t) -> IRTupleCons (liftExpr builder h, liftExpr builder t)
    | IRTupleDecons e -> IRTupleDecons (liftExpr builder e)
    | IRFieldAccess (e, f) -> IRFieldAccess (liftExpr builder e, f)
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
        let flds' = flds |> List.map (fun (fn, fe) -> (fn, liftExpr builder fe))
        let (binds, fldsLifted) =
            flds' |> List.fold (fun (accBinds, accFlds) (fn, fe) ->
                let (b, fe') = liftChildIncludingArrayLit builder fe
                (accBinds @ b, accFlds @ [(fn, fe')])) ([], [])
        wrapLets binds (IRStructLit (n, fldsLifted))
    | IRIf (c, t, e) ->
        // The CONDITION's lifts hoist ABOVE the select; the BRANCHES' stay put.
        // A condition is evaluated exactly once whatever the select does, so a
        // statement-shaped operand inside it (`if reduce(A * B, (+)) > 0.0 ...`,
        // whose IRBinOp arm mints the let that then had nowhere to live but the
        // condition slot, where codegen renders it inline and hits the BL7004
        // reduce refusal) belongs at the enclosing drain point. A BRANCH is
        // not: hoisting out of an untaken arm would compute it unconditionally
        // -- a cost change at best, and a panic the interpreter never raises at
        // worst. Statement-shaped values in conditional arms stay refused (the
        // whole family: an IRArrayLit there is the same BL7001 today).
        let (binds, cFinal) = peelLetChain (liftExpr builder c)
        wrapLets binds (IRIf (cFinal, liftExpr builder t, liftExpr builder e))
    | IRMatch (scr, cases) ->
        IRMatch (liftExpr builder scr, cases |> List.map (fun c ->
            { c with Guard = c.Guard |> Option.map (liftExpr builder)
                     Body = liftExpr builder c.Body }))
    | IRSequence es -> IRSequence (es |> List.map (liftExpr builder))
    | IRGuard (c, b) -> IRGuard (liftExpr builder c, liftExpr builder b)
    | IRReplicate (c, b) -> IRReplicate (liftExpr builder c, liftExpr builder b)
    | IRPure e -> IRPure (liftExpr builder e)
    | IRCompute e ->
        // Drain any let-chain that lifting the inner expression produced out
        // of the IRCompute wrapper: genComputeBinding has no IRLet arm, so a
        // let left inside IRCompute falls to the scalar exprToCpp path and
        // errors (BLADE_CODEGEN_ERROR_UNEVALUATED_COMPUTATION). Peeling it out
        // yields `let __t = A * B in (... |> compute)`, materialized by
        // genLetChainBinding as ordered statement bindings.
        let e' = liftExpr builder e
        let (peeled, inner) = peelLetChain e'
        wrapLets peeled (IRCompute inner)
    | IRReynolds (e, a) -> IRReynolds (liftExpr builder e, a)
    | IRBind (c, k) -> IRBind (liftExpr builder c, liftExpr builder k)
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
        let (la, fa) = peelLetChain (liftExpr builder a)
        let (lb, fb) = peelLetChain (liftExpr builder b)
        wrapLets (la @ lb) (IRParallel (fa, fb, d))
    | IRFusion (a, b) ->
        let (la, fa) = peelLetChain (liftExpr builder a)
        let (lb, fb) = peelLetChain (liftExpr builder b)
        wrapLets (la @ lb) (IRFusion (fa, fb))
    | IRChoice (a, b) -> IRChoice (liftExpr builder a, liftExpr builder b)
    | IRFallback (a, b) -> IRFallback (liftExpr builder a, liftExpr builder b)
    | IRArrayProduct (a, b) -> IRArrayProduct (liftExpr builder a, liftExpr builder b)
    | IRComposeObj (a, b) -> IRComposeObj (liftExpr builder a, liftExpr builder b)
    | IRComposeMeth (a, b) -> IRComposeMeth (liftExpr builder a, liftExpr builder b)
    | IRCompose (a, b) -> IRCompose (liftExpr builder a, liftExpr builder b)
    | IRFunctorMap (fn, c) -> IRFunctorMap (liftExpr builder fn, liftExpr builder c)
    | IRPolyIndex (p, i) -> IRPolyIndex (liftExpr builder p, liftExpr builder i)
    | IRPolyTail (p, drop) -> IRPolyTail (liftExpr builder p, drop)
    | IRRaggedLookup l -> IRRaggedLookup (liftExpr builder l)
    | IRCompoundMask mk -> IRCompoundMask (liftExpr builder mk)
    | IRCompoundProject (parent, plen) -> IRCompoundProject (liftExpr builder parent, plen)
    | IRSparseKeys (SkRuntime keys) -> IRSparseKeys (SkRuntime (liftExpr builder keys))
    | IRSparseKeys (SkStatic _) | IRSparseKeys (SkDomain _) -> expr
    // Only the base extent can hold a liftable inline form; the level list is data.
    | IROrbitClass (levels, n) -> IROrbitClass (levels, liftExpr builder n)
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
    | IRAssign ((LVVar _) as target, v) ->
        let v' = liftExpr builder v
        let (peeled, inner) = peelLetChain v'
        let arrayTyped = (match typeOf inner with ArrayElem _ -> true | _ -> false)
        let allocating =
            arrayTyped
            && (isStatementShapedValue inner
                || (match inner with
                    | IRApplyCombinator _ | IRComposeApply _ | IRCompute _ -> true
                    | IRBinOp _ | IRUnaryOp _ -> true
                    | _ -> false))
        if allocating then
            let id = builder.FreshId()
            let forced =
                match inner with
                | IRApplyCombinator _ | IRComposeApply _ -> IRCompute inner
                | _ -> forceDeferringForm inner
            let ty = typeOf forced
            wrapLets (peeled @ [ (id, ty, forced) ]) (IRAssign (target, IRVar (id, ty)))
        else IRAssign (target, v')
    | IRAssign (t, v) -> IRAssign (t, liftExpr builder v)
    | IRBeginPoolScope _ -> expr
    | IRReleasePools (scope, pools, call) -> IRReleasePools (scope, pools, call)
    | IRConstraintCheck (c, code, msg, sp) -> IRConstraintCheck (liftExpr builder c, code, msg, sp)
    | IRBreakIf c -> IRBreakIf (liftExpr builder c)
    | IRReplayRow (t, r) -> IRReplayRow (t, liftExpr builder r)
    | IRForRange (vid, lo, hi, body) ->
        IRForRange (vid, liftExpr builder lo, liftExpr builder hi, liftExpr builder body)

    // Loop forms: their auto-materialize handles top-level Arrays for
    // inline forms. We still descend into the kernels and any nested
    // expressions, AND lift any array-typed IRFieldAccess in Arrays so
    // codegen can find the companion `_extents` (auto-materialize doesn't
    // synthesize extents from struct field types).
    | IRMethodFor info ->
        let arrays' = info.Arrays |> List.map (liftExpr builder)
        let (binds, arraysFinal) =
            arrays' |> List.fold (fun (accB, accA) a ->
                let (peeled, inner) = peelLetChain a
                if isArrayFieldAccess inner || isNestedLoopComputeArg inner || isInlineArrayLitArg inner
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
                    let ty = typeOf inner
                    (accB @ peeled @ [(id, ty, forceDeferringForm inner)], accA @ [IRVar (id, ty)])
                else
                    (accB @ peeled, accA @ [inner])) ([], [])
        wrapLets binds (IRMethodFor { info with Arrays = arraysFinal })
    | IRObjectFor info ->
        IRObjectFor { info with Kernel = liftExpr builder info.Kernel }
    | IRApplyCombinator info ->
        let loop' = liftExpr builder info.Loop
        let kernel' = liftExpr builder info.Kernel
        let arrays' = info.Arrays |> List.map (liftExpr builder)
        let (binds, arraysFinal) =
            arrays' |> List.fold (fun (accB, accA) a ->
                let (peeled, inner) = peelLetChain a
                if isArrayFieldAccess inner || isNestedLoopComputeArg inner || isInlineArrayLitArg inner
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
                    let ty = typeOf inner
                    (accB @ peeled @ [(id, ty, forceDeferringForm inner)], accA @ [IRVar (id, ty)])
                else
                    (accB @ peeled, accA @ [inner])) ([], [])
        wrapLets binds (IRApplyCombinator { info with Loop = loop'; Kernel = kernel'; Arrays = arraysFinal })
    | IRComposeApply info ->
        // Same array-let lifting as IRApplyCombinator, applied to
        // InputArrays. No Kernel slot to lift (slot inversion: the
        // arrays *are* what would have gone in the kernel position).
        let composition' = liftExpr builder info.Composition
        let arrays' = info.InputArrays |> List.map (liftExpr builder)
        let (binds, arraysFinal) =
            arrays' |> List.fold (fun (accB, accA) a ->
                let (peeled, inner) = peelLetChain a
                if isArrayFieldAccess inner || isNestedLoopComputeArg inner || isInlineArrayLitArg inner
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
                    let ty = typeOf inner
                    (accB @ peeled @ [(id, ty, forceDeferringForm inner)], accA @ [IRVar (id, ty)])
                else
                    (accB @ peeled, accA @ [inner])) ([], [])
        wrapLets binds (IRComposeApply { info with Composition = composition'; InputArrays = arraysFinal })

/// Lift inline forms across an entire IR module's bindings and functions.
let liftInlineFormsModule (modul: IRModule) (builder: IRBuilder) : IRModule =
    // Populate the struct fields cache so typeOf can resolve IRFieldAccess
    // result types. Required for hoisting array-typed field accesses to
    // let-RHS so codegen can synthesize their _extents companions.
    setStructFieldsCache modul.Types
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
                let (binds, esFinal) =
                    es |> List.fold (fun (accB, accE) e ->
                        if isLicensedScalarFold e then
                            let id = builder.FreshId()
                            let ty = typeOf e
                            (accB @ [(id, ty, e)], accE @ [IRVar (id, ty)])
                        else (accB, accE @ [e])) ([], [])
                wrapLets (outer @ binds) (IRTuple esFinal)
        | _ -> value
    let liftedBindings =
        modul.Bindings |> List.map (fun b -> { b with Value = liftLicensedTupleFolds (liftExpr builder b.Value) })
    // A KERNEL lambda whose whole body is a data-dependent form --
    // `lambda(row) -> sort(row, k)` -- is inlined into the loop nest and its
    // body rendered as an expression, where these forms have no rendering
    // (BL7001 "no rule for IRSort in expression position"). Bound to a name it
    // takes the let route the block spelling `{ let r = sort(..); r }` already
    // took (materializeInlineForm). Named functions return through their own
    // statement-shaped return arm, so only lambdas are rewritten.
    let bindBareInlineBody (f: IRFuncDef) (body: IRExpr) =
        match body with
        | IRMask _ | IRSort _ | IRUnique _ | IRIntersect _ | IRUnion _ when f.Name.StartsWith "__lambda" ->
            let id = builder.FreshId()
            let ty = typeOf body
            IRLet (id, body, IRVar (id, ty))
        | _ -> body
    let liftedFunctions =
        modul.Functions |> List.map (fun f -> { f with Body = bindBareInlineBody f (liftExpr builder f.Body) })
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
    let liftedCompoundInits =
        modul.CompoundInits
        |> Map.map (fun _ (dense, mask) ->
            let dense' =
                match dense with
                | IRVar _ | IRParam _ -> dense
                | computed -> liftExpr builder computed
            match mask with
            | IRVar _ -> (dense', mask)
            | IRMask ((IRVar _ | IRParam _), _) -> (dense', mask)
            | computed -> (dense', liftExpr builder computed))
    { modul with Bindings = liftedBindings; Functions = liftedFunctions; CompoundInits = liftedCompoundInits }


// ---------------------------------------------------------------------------
// Deferred bindings and their aliases (round 3 wave 4, W4-1; formalism 10.2,
// "Aliases and printing of deferred maps"). ONE classification every lane
// and the lowering refusals share.
// ---------------------------------------------------------------------------

/// Which top-level binding ids are deferred (no storage of their own until a
/// forcing use materializes them). Moved here from CodeGen (which re-exports
/// it) so the lowering refusals, the interpreter and the llvm lane read the
/// SAME classification the C++ lane's print pass does.
let computeDeferredIds (bindings: IRBinding list) : Set<int> =
    let isDeferred (ids: Set<int>) (e: IRExpr) =
        match e with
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
            | IRTuple elems -> elems |> List.forall (isDeferred ids)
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

let rec private stripComputes (e: IRExpr) = match e with IRCompute x -> stripComputes x | e -> e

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
        | c when isMapForm c && isArrayTyped (dv.TypeOfExpr c) -> Some c
        | _ -> None
    | _ -> None

/// A BARE unforced array member (`g`, or a map in place with no compute).
let bareDeferredMemberOf (dv: DeferredView) (e: IRExpr) : bool =
    match e with
    | IRVar (id, ty) -> dv.IsDeferred id && isArrayTyped ty
    | c when isMapForm c -> isArrayTyped (dv.TypeOfExpr c)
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
    elems |> List.forall (fun e ->
        match e with
        | IRApplyCombinator _ | IRComposeApply _ | IRParallel _ | IRFusion _ | IRFunctorMap _ -> true
        | IRVar (id, _) -> dv.IsDeferred id
        | _ -> false)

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

/// THE member-ordered `if` judgment (gap G59): an arm, through nested `if`s,
/// is a non-deferred tuple holding such a member, or is itself an explicit
/// compute. The C++ emitter routes exactly these through its ordered path,
/// and Lowering.refuseDeferredWritesAndUnorderedIfs audits exactly these.
let ifNeedsOrderedArms (dv: DeferredView) (value: IRExpr) : bool =
    // WALKER: spine -- follows nested `if` arms and tuple arms; default explicitComputeMemberOf = the leaf judgment; other arm shapes are audited by Lowering's ifRuleBadRead, which refuses an arm forcing a deferred read
    let rec armNeeds (e: IRExpr) =
        match e with
        | IRIf (_, t, f) -> armNeeds t || armNeeds f
        | IRTuple es -> not (isWhollyDeferredTupleOf dv es) && es |> List.exists (memberNeedsOrderOf dv)
        | e -> (explicitComputeMemberOf dv e).IsSome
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
    | _ -> false

/// Does the kernel body render as a single C++ expression? False when a
/// materializing node appears anywhere in it (including as an `IRLet` RHS, which
/// is the shape stage S2's Lowering half now produces for a kernel-local array).
let kernelBodyIsExpressionShaped (body: IRExpr) : bool =
    not (existsIRExpr isNonExpressionNode body)
