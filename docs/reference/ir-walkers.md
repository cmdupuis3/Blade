# Hand-written IR walkers (census, cleanup K10)

`src/IR.fs` states every `IRExpr` case's children once, in the total active pattern `(|ExprShape|)`, and
the generic walkers (`childrenOf`, `rebuildWith`, `mapIRExpr`, `iterIRExpr`, `existsIRExpr`,
`visitTopDown`, `rewriteTopDown`) fold over it. A HAND-WRITTEN walker -- a `let rec` that matches some
`IRExpr` cases, recurses into their children by hand and ends in a default arm -- silently skips every
case it does not list, including one added later. This page lists every such function in `src/` and how
it treats a case it does not list. The table is generated from the source by `tests/IRWalkerCensus.fs`
(`blade test ir-traversal --write`); the check in that block (also in the default suite) fails when a
walker is in none of the states below.

**Recognition.** A recursive definition (`let rec f`, or an `and f` member of a function rec group, at
any depth) whose own body has a match arm headed by an `IRExpr` constructor or one of IR.fs's views, and
that recurses (a member of its rec group, or a local alias of one) from such an arm, or whose own body
names `ExprShape` / `childrenOf` / `rebuildWith` / `BinderShape` and recurses.

**States.**

- **1, converted:** the generic walker does the descent; the function is no longer recognized. Listed
  by hand under "Converted" below.
- **2, exhaustive by construction** (read from the code, never declared): every outermost `IRExpr` match
  that recurses has no unguarded default arm (the compiler then checks it lists every case), or descends
  in its default (`| ExprShape ..`, `childrenOf` / `rebuildWith` / a generic walker), or hands the node to
  the walker again; or the match is a generic walker's callback; or the generic descent stands outside
  every arm. A default that returns the node unchanged is NOT state 2.
- **3, deliberately shallow:** a comment directly above the head,
  `// WALKER: <category> -- <reason>`, the reason saying what the default answers and why that answer is
  SAFE for a node the walker has never heard of. Categories: `spine` (follows one path: a let-body chain,
  an alias chain, compose / fusion / tuple leaves, tail positions), `whitelist` (admits the listed forms;
  the default is the conservative answer for every other node), `evaluator` (computes the node's meaning:
  the interpreter, a type, a printer; the default is a refusal or the right value), `rule` (a one-node
  rewrite a generic walk applies; it recurses only into its own output), `channel` (reaches what
  `ExprShape` skips: types, callable bodies, patterns, side tables). A walker answering a question about
  the WHOLE tree whose default answers "nothing here" for an unlisted node is never markable.
- **finding:** a walker whose default is fail-open for some caller, recorded in `knownFindings`
  (tests/IRWalkerCensus.fs) with its review-page row until it is fixed (then it is state 1 or 2).
- **pending:** a file the census does not judge yet (round K, wave 2: `src/Optimize*`, `src/CodeGen*`,
  `src/EmitLlvm.fs`).

A marker on a state-2 walker or on no walker, and a known finding that no longer names an open walker,
fail the check (stale). The table has no line numbers (a line count instead), so an edit elsewhere does
not make it stale; its sync check runs under `blade test ir-traversal` only.

<!-- BEGIN GENERATED: blade test ir-traversal --write -->

499 hand-written IR walkers in src/: 153 in state 2, 109 in state 3, 8 open findings, 229 pending (wave 2), 0 unclassified.

| file | function | lines | state | how it treats an unlisted case |
|---|---|---|---|---|
| src/CodeGen.fs | `groupKeysTypeInScope/scan` | 4 | 2 | generic descent |
| src/CodeGen.fs | `genFuncBodyScoped/collapse` | 4 | pending | wave 2 |
| src/CodeGen.fs | `moduleDeferredReadParts/walk` | 15 | 2 | generic descent |
| src/CodeGen.fs | `moduleDeferredReadParts/scan` | 10 | 2 | generic descent |
| src/CodeGen.fs | `callableLetEscapes/visit` | 13 | 2 | generic descent |
| src/CodeGen.fs | `genFuncBodyWith/deepUnroll` | 11 | pending | wave 2 |
| src/CodeGen.fs | `genFuncBodyWith/hoistLoopApps` | 29 | pending | wave 2 |
| src/CodeGen.fs | `paramCppNames/walk` | 11 | 2 | generic descent |
| src/CodeGen.fs | `isComputeBindingExpr` | 10 | pending | wave 2 |
| src/CodeGen.fs | `genPrintStatements/printableValue` | 6 | pending | wave 2 |
| src/CodeGen.fs | `genPrintStatements/unwrapMaterialization` | 4 | pending | wave 2 |
| src/CodeGenBinding.fs | `rowViewFoldOf/spine` | 4 | pending | wave 2 |
| src/CodeGenBinding.fs | `rowSlotAdmission/spine` | 4 | pending | wave 2 |
| src/CodeGenBinding.fs | `tryGenRank1StreamJoin/arithmetic` | 20 | pending | wave 2 |
| src/CodeGenBinding.fs | `planRecPrintReplays/root` | 5 | pending | wave 2 |
| src/CodeGenBinding.fs | `stagedArrayType/arrayOf` | 16 | pending | wave 2 |
| src/CodeGenBinding.fs | `genBindingDispatch` | 413 | pending | wave 2 |
| src/CodeGenBinding.fs | `genScalarExprBinding` | 93 | pending | wave 2 |
| src/CodeGenBinding.fs | `stripComputeWrappers` | 4 | pending | wave 2 |
| src/CodeGenBinding.fs | `tupleLeaves` | 4 | pending | wave 2 |
| src/CodeGenBinding.fs | `tupleHoldsArrayGuard` | 4 | 2 | exhaustive (no default arm) |
| src/CodeGenBinding.fs | `genMemberOrderedTupleBinding/go` | 37 | pending | wave 2 |
| src/CodeGenBinding.fs | `genMemberOrderedIfBinding` | 46 | 2 | exhaustive (no default arm) |
| src/CodeGenBinding.fs | `genOrderedCallBinding` | 41 | 2 | exhaustive (no default arm) |
| src/CodeGenBinding.fs | `genComputeBinding` | 181 | pending | wave 2 |
| src/CodeGenBinding.fs | `genComputeBinding/resolveComputation` | 49 | pending | wave 2 |
| src/CodeGenBinding.fs | `genComputeBinding/extractInlinableKernel` | 15 | pending | wave 2 |
| src/CodeGenBinding.fs | `genComputeApplyBinding` | 77 | pending | wave 2 |
| src/CodeGenBinding.fs | `genComputeComposeMethBinding/resolveDeferred` | 7 | pending | wave 2 |
| src/CodeGenBinding.fs | `genComputeBindBinding/resolveDeferred` | 7 | pending | wave 2 |
| src/CodeGenBinding.fs | `genComputeGuardBinding` | 199 | pending | wave 2 |
| src/CodeGenBinding.fs | `genCompoundInitBinding` | 287 | 2 | exhaustive (no default arm) |
| src/CodeGenBinding.fs | `forceDeferredArrayInput` | 53 | pending | wave 2 |
| src/CodeGenBinding.fs | `materializeCompoundOperand` | 17 | 2 | exhaustive (no default arm) |
| src/CodeGenBinding.fs | `treeLeafInputForces/leavesOf` | 8 | pending | wave 2 |
| src/CodeGenBinding.fs | `deferredBinderIsTotal/go` | 21 | pending | wave 2 |
| src/CodeGenBinding.fs | `genReduceComputeBinding/valuesInScope` | 4 | 2 | generic descent |
| src/CodeGenBinding.fs | `genReduceComputeBinding/innerApply` | 5 | pending | wave 2 |
| src/CodeGenBinding.fs | `genReduceComputeBinding/rebuildInner` | 4 | pending | wave 2 |
| src/CodeGenBinding.fs | `genReduceComputeBinding/leafInfos` | 17 | pending | wave 2 |
| src/CodeGenBinding.fs | `genReduceComputeBinding/topLeafCount` | 8 | pending | wave 2 |
| src/CodeGenBinding.fs | `genReduceComputeBindingUnheld/peelCompLets` | 10 | pending | wave 2 |
| src/CodeGenBinding.fs | `genReduceComputeBindingUnheld/dResolve` | 4 | pending | wave 2 |
| src/CodeGenBinding.fs | `genReduceComputeBindingUnheld/dLeaves` | 4 | pending | wave 2 |
| src/CodeGenBinding.fs | `genReduceComputeBindingUnheld/dOnSpine` | 6 | pending | wave 2 |
| src/CodeGenBinding.fs | `genReduceComputeBindingUnheld/go` | 5 | pending | wave 2 |
| src/CodeGenBinding.fs | `genReduceComputeBindingUnheld/safeBound` | 14 | pending | wave 2 |
| src/CodeGenBinding.fs | `planReduceStreamedLeaf/resolve` | 7 | pending | wave 2 |
| src/CodeGenBinding.fs | `planReduceStreamedLeaf/leaves` | 4 | pending | wave 2 |
| src/CodeGenBinding.fs | `admitStreamFoldFuse` | 33 | pending | wave 2 |
| src/CodeGenBinding.fs | `collectReduceDeferredOperandIds/resolve` | 7 | pending | wave 2 |
| src/CodeGenBinding.fs | `collectReduceDeferredOperandIds/leaves` | 4 | pending | wave 2 |
| src/CodeGenBinding.fs | `collectReduceDeferredOperandIds/onSpine` | 9 | pending | wave 2 |
| src/CodeGenBinding.fs | `collectReduceDeferredCaptureIds/resolve` | 7 | pending | wave 2 |
| src/CodeGenBinding.fs | `collectReduceDeferredCaptureIds/leaves` | 4 | pending | wave 2 |
| src/CodeGenBinding.fs | `collectReduceDeferredCaptureIds/onSpine` | 9 | pending | wave 2 |
| src/CodeGenBinding.fs | `collectReduceDeferredCaptureIds/isMap` | 14 | pending | wave 2 |
| src/CodeGenBinding.fs | `tryReduceSpineRoute` | 39 | pending | wave 2 |
| src/CodeGenBinding.fs | `reduceFoldCoIterationGuards/resolve` | 7 | pending | wave 2 |
| src/CodeGenBinding.fs | `reduceFoldCoIterationGuards/leafInfos` | 5 | pending | wave 2 |
| src/CodeGenBinding.fs | `tryGenOrbitActionCpp/resolveDeferred` | 7 | pending | wave 2 |
| src/CodeGenBinding.fs | `genReduceComputeBindingCore/resolveDeferred` | 7 | pending | wave 2 |
| src/CodeGenBinding.fs | `tryReduceJoinEncoding` | 23 | pending | wave 2 |
| src/CodeGenBinding.fs | `genReduceComputeNest/collectLeaves` | 4 | pending | wave 2 |
| src/CodeGenBinding.fs | `genReduceJoinCore/resolveDeferred` | 7 | pending | wave 2 |
| src/CodeGenBinding.fs | `genReduceJoinCore/collectLeaves` | 9 | pending | wave 2 |
| src/CodeGenBinding.fs | `genReduceJoinCore/substVar` | 5 | 2 | generic descent |
| src/CodeGenBinding.fs | `genGuardBinding/leafIsComputation` | 6 | pending | wave 2 |
| src/CodeGenBinding.fs | `genLetChainBinding` | 82 | 2 | exhaustive (no default arm) |
| src/CodeGenCuda.fs | `deviceFreeVarIds/go` | 9 | 2 | generic descent |
| src/CodeGenCuda.fs | `deviceCalleeName/go` | 9 | 2 | generic descent |
| src/CodeGenCuda.fs | `deviceParamRef/go` | 5 | 2 | generic descent |
| src/CodeGenCuda.fs | `deviceVariableIntPow/go` | 8 | 2 | generic descent |
| src/CodeGenCuda.fs | `deviceConstraintCheck/go` | 5 | 2 | generic descent |
| src/CodeGenCuda.fs | `cudaInlineCalls` | 18 | 2 | generic descent |
| src/CodeGenCuda.fs | `cudaScalarNodeOk` | 14 | pending | wave 2 |
| src/CodeGenCuda.fs | `hoistFolds` | 31 | 2 | generic descent |
| src/CodeGenCuda.fs | `emitJoin/peel` | 5 | pending | wave 2 |
| src/CodeGenCuda.fs | `emitJoin/leavesOf` | 4 | pending | wave 2 |
| src/CodeGenCuda.fs | `emitJoin/operandIds` | 8 | pending | wave 2 |
| src/CodeGenCuda.fs | `bindLet` | 42 | pending | wave 2 |
| src/CodeGenCuda.fs | `resolveArray` | 19 | pending | wave 2 |
| src/CodeGenCuda.fs | `walk` | 5 | pending | wave 2 |
| src/CodeGenCuda.fs | `coIterationGuardLines/valuesInScope` | 4 | 2 | generic descent |
| src/CodeGenCuda.fs | `materializeApplyOperands/valuesInScope` | 4 | 2 | generic descent |
| src/CodeGenExpr.fs | `kernelOwnedLet/walk` | 22 | 2 | generic descent |
| src/CodeGenExpr.fs | `orderFreeComponent` | 14 | 2 | generic descent |
| src/CodeGenExpr.fs | `exprToCppCore` | 280 | 2 | generic descent |
| src/CodeGenExpr.fs | `renderAppExpr` | 43 | 2 | exhaustive (no default arm) |
| src/CodeGenExpr.fs | `renderProdSumExpr/isParam` | 4 | 2 | generic descent |
| src/CodeGenExpr.fs | `renderIndexExpr` | 327 | pending | wave 2 |
| src/CodeGenExpr.fs | `renderReduceExpr` | 245 | pending | wave 2 |
| src/CodeGenExpr.fs | `bindInlineArrayCall` | 23 | pending | wave 2 |
| src/CodeGenExpr.fs | `kernelLetCopy` | 59 | pending | wave 2 |
| src/CodeGenExpr.fs | `kernelLetCopy/elementOnly` | 6 | 2 | generic descent |
| src/CodeGenExpr.fs | `renderLetExpr` | 110 | 2 | exhaustive (no default arm) |
| src/CodeGenExpr.fs | `renderUnitStmts` | 74 | 2 | exhaustive (no default arm) |
| src/CodeGenExpr.fs | `renderExtentExpr` | 80 | pending | wave 2 |
| src/CodeGenExpr.fs | `renderExtentExpr/namesOnlyInScope` | 4 | 2 | generic descent |
| src/CodeGenExpr.fs | `materializeInlineForm` | 119 | pending | wave 2 |
| src/CodeGenExpr.fs | `materializeSortForm` | 135 | pending | wave 2 |
| src/CodeGenExprSupport.fs | `domainMapKernelsIn/walk` | 9 | 2 | generic descent |
| src/CodeGenExprSupport.fs | `i64SplitReachOf/calls` | 5 | 2 | generic descent |
| src/CodeGenExprSupport.fs | `exprToCppSimple` | 33 | pending | wave 2 |
| src/CodeGenExprSupport.fs | `computeExtentsOnlyGroupBys/scan` | 8 | 2 | generic descent |
| src/CodeGenExprSupport.fs | `computeReboundVarIds/storeRoot` | 9 | pending | wave 2 |
| src/CodeGenExprSupport.fs | `branchingReturnMaterializes` | 6 | pending | wave 2 |
| src/CodeGenExprSupport.fs | `evalDepIdxExtent` | 17 | pending | wave 2 |
| src/CodeGenExprSupport.fs | `flatTupleProjection/peel` | 4 | pending | wave 2 |
| src/CodeGenExprSupport.fs | `domainMapKernelPure/ok` | 14 | 2 | generic descent |
| src/CodeGenFusion.fs | `unrollLetChain` | 6 | pending | wave 2 |
| src/CodeGenFusion.fs | `composeStageKernels/resolveDeferred` | 10 | pending | wave 2 |
| src/CodeGenFusion.fs | `composeStageKernels/stages` | 5 | pending | wave 2 |
| src/CodeGenFusion.fs | `genComposeApply/resolveDeferred` | 14 | pending | wave 2 |
| src/CodeGenFusion.fs | `genParallelTree/collectLeaves` | 9 | pending | wave 2 |
| src/CodeGenFusion.fs | `collectFusionLeaves` | 4 | pending | wave 2 |
| src/CodeGenFusion.fs | `buildPairTree` | 10 | 2 | exhaustive (no default arm) |
| src/CodeGenFusion.fs | `isDeferredWrapperOperand/go` | 8 | pending | wave 2 |
| src/CodeGenFusion.fs | `collectDeferredPositionalReads/walk` | 68 | pending | wave 2 |
| src/CodeGenFusion.fs | `rewriteByNameOperands/f` | 17 | 2 | generic descent |
| src/CodeGenFusion.fs | `forcedAliasClosure/go` | 11 | pending | wave 2 |
| src/CodeGenLoopNest.fs | `kernelBodyContainsInnerLoop` | 9 | 2 | generic descent |
| src/CodeGenLoopNest.fs | `flattenAssocOp` | 5 | pending | wave 2 |
| src/CodeGenLoopNest.fs | `canonicalKey/norm` | 33 | 2 | generic descent |
| src/CodeGenLoopNest.fs | `arrayLitScalarLeaves` | 17 | pending | wave 2 |
| src/CodeGenLoopNest.fs | `certifyRank1WindowReads/body` | 28 | pending | wave 2 |
| src/CodeGenLoopNest.fs | `tryCertifyRank2BandPeels/body` | 27 | pending | wave 2 |
| src/CodeGenLoopNest.fs | `nestRowWriteLines/renderLetPrefix` | 12 | pending | wave 2 |
| src/CodeGenLoopNest.fs | `tryGenRowFoldJamNest/collect` | 5 | 2 | generic descent |
| src/CodeGenLoopNest.fs | `extractLiteralValues` | 12 | pending | wave 2 |
| src/CodeGenLoopNest.fs | `computeArrayDims` | 8 | pending | wave 2 |
| src/CodeGenLoopNest.fs | `deepUnrollBody` | 9 | pending | wave 2 |
| src/CodeGenLoopNest.fs | `allSubExprs` | 3 | 2 | generic descent |
| src/CodeGenLoopNest.fs | `letValuesIn` | 4 | 2 | generic descent |
| src/CodeGenLoopNest.fs | `occursOutsideBlessedPositions` | 27 | 2 | generic descent |
| src/CodeGenLoopNest.fs | `computeOwnedMoveAssigns/walk` | 21 | 2 | generic descent |
| src/CodeGenLoopNest.fs | `computeOwnedMoveAssigns/ownsDensePool` | 6 | pending | wave 2 |
| src/CodeGenLoopNest.fs | `computeOwnedMoveAssigns/chain` | 4 | pending | wave 2 |
| src/CodeGenLoopNest.fs | `computeOwnedMoveAssigns/insideFresh` | 8 | 2 | generic descent |
| src/CodeGenLoopNest.fs | `computeOwnedMoveAssigns/go` | 36 | 2 | generic descent |
| src/CodeGenLoopNest.fs | `computeOwnedMoveAssigns/goTail` | 7 | pending | wave 2 |
| src/CodeGenLoopNest.fs | `computeScopeEscapes/fusionLeafKernels` | 5 | pending | wave 2 |
| src/CodeGenLoopNest.fs | `computeScopeEscapes/slotsOf` | 34 | pending | wave 2 |
| src/CodeGenLoopNest.fs | `hoistFreshPoolCallArgs/go` | 13 | pending | wave 2 |
| src/CodeGenLoopNest.fs | `genArrayLiteral/walkLeaves#1` | 5 | pending | wave 2 |
| src/CodeGenLoopNest.fs | `genArrayLiteral/walkLeaves#2` | 7 | pending | wave 2 |
| src/CodeGenLoopNest.fs | `genScalarBinding/producesWrapperOf` | 39 | pending | wave 2 |
| src/CodeGenState.fs | `isUnitValue` | 4 | pending | wave 2 |
| src/CodeGenState.fs | `expandStage/go` | 8 | pending | wave 2 |
| src/CostModel.fs | `extentPoly` | 22 | 3 | whitelist -- spells an extent over literals, scalar names, size vars, extent reads and + - *; default Error = "not spellable", safe because cellsOf/mapCells fail and recompute/streaming then decline, elision lines say `cost: not priced` |
| src/CostModel.fs | `exprOps` | 52 | 3 | whitelist -- prices real scalar ops (lit/var/binop/unop/fma/if/let/resolved call); default Error = "not priced", safe because kernelOps/mapPerCell fail and OptimizeRecompute.processSpine / OptimizeStreaming.planStreamMaskReplay then decline |
| src/CostModel.fs | `mapPerCell` | 21 | 3 | whitelist -- prices map operands: stored name, range, nested (computed) apply; default Error = "operand not priced", safe because OptimizeRecompute.processSpine declines and the elision cost lines print `cost: not priced` (legality is separate) |
| src/EarlyPoolRelease.fs | `scalar/go` | 6 | 3 | whitelist -- admits float literals, known Float64 snapshots and + - * over them; default false = "not closed scalar", safe because kernel and the observation arm of rewrite then `require` fails and no schedule is made |
| src/EarlyPoolRelease.fs | `exprReads` | 23 | 2 | generic descent |
| src/EarlyPoolRelease.fs | `scheduleModule/spine` | 4 | 3 | spine -- follows the body's IRLet chain to its tail; default ([], tail) = "end of chain", safe because rewrite admits only `(pool, compute map) :: obs, compute map` and leaves anything else unscheduled |
| src/EarlyPoolRelease.fs | `scheduleModule/directCallsOnly` | 5 | 2 | generic descent |
| src/EmitLlvm.fs | `collectPositionalReadsLl/walk` | 42 | pending | wave 2 |
| src/EmitLlvm.fs | `setSpine/go` | 6 | pending | wave 2 |
| src/EmitLlvm.fs | `setSpine/isWrapper` | 8 | pending | wave 2 |
| src/EmitLlvm.fs | `setSpine/unroll` | 4 | pending | wave 2 |
| src/EmitLlvm.fs | `callArgsNeedOrder/isWrapper` | 8 | pending | wave 2 |
| src/EmitLlvm.fs | `emitRaw` | 487 | pending | wave 2 |
| src/EmitLlvm.fs | `emitForRange/lastStmt` | 5 | pending | wave 2 |
| src/EmitLlvm.fs | `emitBinOp` | 163 | 2 | exhaustive (no default arm) |
| src/EmitLlvm.fs | `emitCall` | 175 | 2 | exhaustive (no default arm) |
| src/EmitLlvm.fs | `bindLetIn` | 22 | 2 | generic descent |
| src/EmitLlvm.fs | `bindNamed` | 224 | pending | wave 2 |
| src/EmitLlvm.fs | `bindNamed/deferredFormOf` | 7 | pending | wave 2 |
| src/EmitLlvm.fs | `tryBindFlatEpilogueProducer` | 122 | 2 | exhaustive (no default arm) |
| src/EmitLlvm.fs | `classifyValue` | 34 | 2 | exhaustive (no default arm) |
| src/EmitLlvm.fs | `emitArr` | 487 | pending | wave 2 |
| src/EmitLlvm.fs | `emitArr/resolve` | 7 | pending | wave 2 |
| src/EmitLlvm.fs | `emitArr/isDeferredFrom` | 11 | pending | wave 2 |
| src/EmitLlvm.fs | `emitArrayLit/flatten` | 5 | pending | wave 2 |
| src/EmitLlvm.fs | `consumeArrOperand` | 12 | 2 | exhaustive (no default arm) |
| src/EmitLlvm.fs | `consumePrereqs` | 8 | pending | wave 2 |
| src/EmitLlvm.fs | `tupleNeedsMemberOrderLl/mayFail` | 16 | pending | wave 2 |
| src/EmitLlvm.fs | `consumeArrOperandAllTotal` | 6 | 2 | exhaustive (no default arm) |
| src/EmitLlvm.fs | `consumeArrOperandAnyOrderTotal` | 7 | 2 | exhaustive (no default arm) |
| src/EmitLlvm.fs | `materializeExpr` | 144 | pending | wave 2 |
| src/EmitLlvm.fs | `forceCopyInputs` | 63 | pending | wave 2 |
| src/EmitLlvm.fs | `forceCopyInputs/root` | 8 | pending | wave 2 |
| src/EmitLlvm.fs | `forceCopyInputs/membersOf` | 5 | pending | wave 2 |
| src/EmitLlvm.fs | `forcePrivatePrereqs` | 19 | pending | wave 2 |
| src/EmitLlvm.fs | `markNamedInWith/walk` | 90 | 2 | generic descent |
| src/EmitLlvm.fs | `applyToArr` | 576 | pending | wave 2 |
| src/EmitLlvm.fs | `emitReduceCore` | 253 | pending | wave 2 |
| src/EmitLlvm.fs | `tryOrbitFold` | 33 | pending | wave 2 |
| src/EmitLlvm.fs | `forcePrivateOperandInputs/resolve` | 4 | pending | wave 2 |
| src/EmitLlvm.fs | `forcePrivateOperandInputs/leaves#1` | 4 | pending | wave 2 |
| src/EmitLlvm.fs | `forcePrivateOperandInputs/onSpine` | 6 | pending | wave 2 |
| src/EmitLlvm.fs | `forcePrivateOperandInputs/isMapCapture` | 18 | pending | wave 2 |
| src/EmitLlvm.fs | `forcePrivateOperandInputs/tupleOf` | 4 | pending | wave 2 |
| src/EmitLlvm.fs | `forcePrivateOperandInputs/go` | 6 | pending | wave 2 |
| src/EmitLlvm.fs | `forcePrivateOperandInputs/namedLeaf` | 5 | pending | wave 2 |
| src/EmitLlvm.fs | `forcePrivateOperandInputs/leaves#2` | 5 | pending | wave 2 |
| src/EmitLlvm.fs | `emitReduceComputeCoreInner/resolveLeaf` | 8 | pending | wave 2 |
| src/EmitLlvm.fs | `emitReduceComputeCoreInner/rebuild` | 4 | pending | wave 2 |
| src/EmitLlvm.fs | `emitReduceComputeBody` | 229 | pending | wave 2 |
| src/EmitLlvm.fs | `emitReduceComputeBody/leaves` | 5 | pending | wave 2 |
| src/EmitLlvm.fs | `emitTupleParts` | 245 | 2 | exhaustive (no default arm) |
| src/EmitLlvm.fs | `emitTupleParts/leavesOf` | 13 | pending | wave 2 |
| src/EmitLlvm.fs | `emitTupleParts/leafIds` | 9 | pending | wave 2 |
| src/EmitLlvm.fs | `emitArrCall` | 7 | pending | wave 2 |
| src/EmitLlvm.fs | `returnPoolDestination/computedMap` | 5 | pending | wave 2 |
| src/EmitLlvm.fs | `returnPoolDestination/closed` | 6 | pending | wave 2 |
| src/EmitLlvm.fs | `emitFunctionBody/bindOriginal` | 6 | pending | wave 2 |
| src/EmitLlvm.fs | `emitFunctionBody/emitReturn` | 21 | pending | wave 2 |
| src/EmitLlvm.fs | `deferredBindingIds/deferredValue` | 32 | pending | wave 2 |
| src/EmitLlvm.fs | `printableValue` | 6 | pending | wave 2 |
| src/EmitLlvm.fs | `forceComputeOperandsAtTop/resolve` | 9 | pending | wave 2 |
| src/IR.fs | `rewriteTopDown` | 9 | 2 | generic descent |
| src/IR.fs | `functorWrapperRetType` | 4 | 3 | spine -- follows an `@>>` IRCompose to its last stage; default resolveCallable w RetType = that stage's own return (None if unresolved), safe because callers (composeFunctorWrappers, CodeGenBinding.arrayOf, CodeGenBinding.zeroType) fall back to the kernel's type |
| src/IR.fs | `fusedSeedRepeatable` | 6 | 3 | whitelist -- admits literal/name/param and unary/binary scalar arithmetic over them; default false = "not repeatable", safe because CodeGenBinding.genReduceComputeFusedTree / EmitLlvm.emitReduceComputeBody then bind the seed once and copy it |
| src/IR.fs | `joinSeedsOf` | 5 | 3 | spine -- follows IRLift's let chain to the join's seed IRTuple; default None = "not a join pack", safe because CodeGenBinding.tryReduceJoinEncoding takes no join route (shared-fold core refuses a tuple kernel, BL7004) and CodeGenBinding.planReduceStreamedLeaf's staging needs a resolved 2-param kernel |
| src/IR.fs | `isFreshPoolFormWith` | 39 | 2 | exhaustive (no default arm) |
| src/IR.fs | `mapIRExpr` | 8 | 2 | generic descent |
| src/IR.fs | `iterIRExpr` | 7 | 2 | generic descent |
| src/IR.fs | `collectVarRefsIR` | 7 | 2 | generic descent |
| src/IR.fs | `typeOf` | 27 | 2 | exhaustive (no default arm) |
| src/IR.fs | `typeOfReconstruct` | 610 | 2 | exhaustive (no default arm) |
| src/IR.fs | `typeOfReconstruct/shape` | 4 | 3 | evaluator -- types a fused-fold terminal's IRFusion tree as nested pairs; default typeOf seed = "one leaf's accumulator", correct because a non-join comp is a fusion tree or one leaf (a kept spine name is one leaf only, TypeCheckInferReduce.tryInferReduceComputeLeaves) |
| src/IR.fs | `exprTypeIfKnown` | 190 | 3 | whitelist -- answers only node-carried types and fixed functions of known children; default None = "type not carried", safe because IRMono HM sites then use the callee's declared vars, OptimizeHoist.valueType falls back to typeOf, Lowering.identityOf keeps the base, IRMono.adapt does not narrow |
| src/IRDeferredTupleProj.fs | `rewriteWith/membersOf` | 7 | 3 | spine -- follows nested structural projections `t[i][j]`; default delegates to IRLift.deferredTupleMembersOf (None = left as written); inherits that function's open gap (finding K10-F3) |
| src/IRDeferredTupleProj.fs | `rewriteWith/f` | 15 | 2 | generic descent |
| src/IRLift.fs | `peelLetChain/loop` | 4 | 3 | spine -- peels an IRLet chain; default (acc, e) = "the chain's final value", safe because every caller (shouldDeferValue, Core.makeStateWith, Core.letChainDefers, Lowering.norm, EmitLlvm.deferredValue) re-wraps or judges that final value |
| src/IRLift.fs | `liftExpr` | 622 | 2 | exhaustive (no default arm) |
| src/IRLift.fs | `computeDeferredIds/shouldDeferValue` | 49 | 3 | evaluator -- THE deferred-binding classification every lane shares; default false = "evaluated at its binding, has storage", the meaning of every non-listed form; safety analyses use the wider deferredValuePredicate (opaque fails closed) |
| src/IRLift.fs | `computeDeferredIds/leafIsDeferred` | 4 | 3 | spine -- follows nested IRGuard bodies to their leaf; default isDeferred ids e = the leaf's own judgment, so nothing is skipped |
| src/IRLift.fs | `deferredAliasClasses/tupleOf` | 4 | 3 | spine -- follows `let q = p` aliases to the tuple; default other = "end of alias chain", safe because the caller (deferredAliasClasses) then adds no class link and borrowPrintingClasses' closure (Lowering.borrowPrintingClasses) still forces every name a forced value reads |
| src/IRLift.fs | `deferredValuePredicate/valueDeferred` | 10 | 3 | evaluator -- storage-less value: isDeferredValueForm, aliases, all-deferred tuples, projections, let results; default false = "evaluated at binding" (agrees with computeDeferredIds); unknown ids go through `opaque` (Optimize.programDeferredId) |
| src/IRLift.fs | `deferredTupleMembersOf/go` | 22 | finding | K10-F3 |
| src/IRLift.fs | `deferredTupleMembersOf/norm` | 4 | 3 | spine -- normalizes a binder's let-chain value to its result; default v = "already the result", nothing skipped |
| src/IRLift.fs | `memberNeedsOrderOf` | 4 | 3 | spine -- follows nested IRTuple members to leaves; default = the leaf judgment (explicit compute / bare deferred / deferred tuple); inherits the deferredTupleMembersOf gap |
| src/IRLift.fs | `memberMayFailOf/mayFail` | 17 | 3 | whitelist -- clears only lit/param/non-deferred names and total arithmetic, if, projections; default true = "may fail", safe because CodeGenBinding.memberMayFail, EmitLlvm.callArgsNeedOrder, the if-rule region walk and inert in Lowering then order members / treat as non-inert |
| src/IRLift.fs | `tupleLeavesOf` | 4 | 3 | spine -- flattens nested IRTuple values; default [e] = "a leaf", correct for every non-tuple node (each leaf is then judged by memberMayFailOf) |
| src/IRLift.fs | `ifNeedsOrderedArms/armNeeds` | 5 | 3 | spine -- follows nested `if` arms and tuple arms; default explicitComputeMemberOf = the leaf judgment; other arm shapes are audited by Lowering's ifRuleBadRead, which refuses an arm forcing a deferred read |
| src/IRMono.fs | `rawBinOpOperandType` | 27 | 3 | whitelist -- types a raw elementwise binop through compute/let/carried leaves; default None = "type unknown", safe because hmArgType -> collectHMCallSites / collectHMCallSiteReturnBindings then learn nothing from that arg (no spec; BL6001 at validation) |
| src/IRMono.fs | `learnFromInnerCallsAt` | 189 | 2 | generic descent |
| src/IRMono.fs | `learnFromInnerCallsAt/scan` | 11 | 2 | generic descent |
| src/IRMono.fs | `learnFromInnerCallsAt/bodyTypeIfKnown` | 53 | 3 | evaluator -- array-instance types of cast/math/binop/outer/let built over a body; default exprTypeIfKnown e = the canonical node typing, safe because learnFrom then binds only concrete, not-yet-bound vars, None learns nothing |
| src/IRMono.fs | `refuseEnumKeyArithModule/typeOf` | 38 | finding | K10-F4 |
| src/IRMono.fs | `adaptFloatLiteralsModule/intLiteralTree` | 7 | 3 | whitelist -- admits int-literal-only trees (lit, neg, + - * / % ^); default false = "not a literal tree", safe because misfitAt / narrowLit / floatTree then neither narrow nor refuse, the literal keeps its width |
| src/IRMono.fs | `adaptFloatLiteralsModule/narrowLit` | 14 | 3 | whitelist -- rebuilds a float-literal-only tree at Float32; default None = "not narrowable", safe because adapt then leaves the tree at its written width (admitted set equals floatTree's, misfit checked first) |
| src/IRMono.fs | `adaptFloatLiteralsModule/narrowInt` | 11 | 3 | whitelist -- casts each fitting int leaf of a literal-only tree to Int32; default None = "not narrowable", safe because adapt then leaves the tree wide; Some only when every leaf fits |
| src/IRMono.fs | `adaptFloatLiteralsModule/intMisfit` | 8 | 3 | whitelist -- finds the first int leaf that does not fit Int32; default None, safe because misfitAt runs it only on trees intLiteralTree admitted, whose every node is a listed arm |
| src/IRMono.fs | `adaptFloatLiteralsModule/floatTree` | 7 | 3 | whitelist -- admits float-literal-only trees (lit, neg/math, + - * / math2, ^ int); default false = "not a literal tree", safe because adapt / misfitAt then neither refuse nor narrow (narrowLit admits the same set) |
| src/IRMono.fs | `adaptFloatLiteralsModule/floatMisfit` | 9 | 3 | whitelist -- finds the first float leaf that misfits Float32; default None, safe because adapt and misfitAt run it only on trees floatTree admitted, every node of which is a listed arm |
| src/IRMono.fs | `adaptFloatLiteralsModule/find` | 10 | 3 | whitelist -- finds a degenerate-literal marker in a literal tree; default None, safe because degenerateAt runs it only when literalOnly admitted the tree, and literalOnly admits exactly find's arms |
| src/IRMono.fs | `adaptFloatLiteralsModule/literalOnly` | 8 | 3 | whitelist -- admits literal-only trees incl. the degenerate marker; default false = "has a non-literal leaf", safe because degenerateAt then defers to the leaf's own operator (adapt visits every binop) and narrowLit does not narrow such a tree |
| src/IRMono.fs | `rebindThroughClosuresWith/rewrite` | 15 | 2 | generic descent |
| src/IRMono.fs | `abOperandType` | 22 | 3 | spine -- follows compute/let to the yielded operand type (carried, else a scalar exprTypeIfKnown); default None = "not a known operand", safe because abRewrite / abIsArrayBinOpTrigger then leave the op raw (g++ BL9002, never a wrong rewrite) |
| src/IRMono.fs | `abCapturesOf/walk` | 24 | 2 | generic descent |
| src/IRMono.fs | `abRewrite` | 66 | 3 | rule -- one-node lift of an instance-array binop/outer/unary/objectfor cell op; default e = "not this rule's node", safe because lowerArrayBinOpsModule applies it bottom-up over every node via mapIRExpr |
| src/IRMono.fs | `tilePureBody` | 19 | 2 | generic descent |
| src/IRMono.fs | `tileMayAbort` | 19 | 2 | generic descent |
| src/IRMono.fs | `occursOnlyUnconditionally/walk` | 16 | 2 | generic descent |
| src/IRMono.fs | `psRewrite/constInt` | 16 | 3 | whitelist -- folds a constant int index expr (lit, neg, + - * / %); default None = "not constant", safe because psRewrite then keeps the dynamic read, which psRefuseDynamicSubscripts refuses |
| src/IRMono.fs | `psDropAliasLets` | 5 | 2 | generic descent |
| src/IRMono.fs | `psRefusePastEndRead/pastEndRead` | 7 | 2 | generic descent |
| src/IRMono.fs | `psUnrollForRanges` | 18 | 3 | spine -- follows the let chain to literal-bound IRForRange nodes; default expr = "not unrolled here", safe because the loop stays a valid loop and any pack read left dynamic is refused by psRefuseDynamicSubscripts |
| src/IRMono.fs | `psHoldsPack` | 5 | 3 | spine -- admits a pack id or a tuple holding one; default false = "not a recognized holder", safe because psAliasesIn / psPassesIn refusals are backed by the collectVarRefsIR checks of psUnrollFormerCopies and psTryUnrollFormer and BL6001 dangling-VarId validation |
| src/IRMono.fs | `psRefuseInlineFormers/isPack` | 5 | 3 | spine -- admits a pack id or a tuple holding one as a local value; default false, safe because psRefuseInlineFormers' touches still sees dynamic reads/arity in the value, and a missed holder ends at the BL6001 dangling-VarId refusal |
| src/IRMono.fs | `psFinalScalarType` | 12 | 3 | spine -- follows the let chain to a scalar tail (carried, or a scalar-proved cast); default None = "not a scalar base", safe because specializeFunction then keeps the declared return type (narrow only, never widen) |
| src/IRMono.fs | `monomorphizeModule/literalOnlyBase` | 7 | 3 | whitelist -- admits literal-only scalar trees; default false = "not literal-only", safe because rewriteCallSiteWith then keeps the call to the spec instead of inlining its body |
| src/IRMono.fs | `shapeRewriteExtent` | 8 | 3 | whitelist -- bakes a symbolic placeholder through + - * / unary / orbit class; default e = "runtime extent, left alone", safe because codegen (CodeGenExprSupport.literalOrRuntimeExtent) then reads the runtime .extents[] |
| src/IRPrint.fs | `ppIRExprWithNames` | 131 | 3 | evaluator -- the human-readable IR text (debug dumps, plan evidence, messages); default "<expr>" elides an unlisted node, safe only because the text is read by people: it must never be a key or an identity (finding K10-F2) |
| src/IRPrint.fs | `tryEvalIntIR` | 17 | 3 | evaluator -- literal integer arithmetic; default None = "not a compile-time integer", callers keep the run-time extent path or decline a static proof (see observation on EmitLlvm.applyToArr) |
| src/IRPrint.fs | `exprAttrs` | 63 | 2 | generic descent |
| src/IRStorage.fs | `rewriteStoredLeaves/go` | 8 | 3 | spine -- follows a fused-fold IRFusion tree to its leaves; default e = "leaf left as written" (deferred, fused by every lane); caller then keeps compExpr unless `changed` (CodeGenBinding.genReduceComputeBindingUnheld, CodeGenBinding.tryReduceSpineRoute, Loops.storedLeafRewrite) |
| src/IRTotality.fs | `evalInt` | 16 | 3 | whitelist -- literal integer arithmetic; default None = "not static", safe because sameIndex then answers false (subscript unproven -> Error) and rangeIx None (inner fold declined) |
| src/IRTotality.fs | `walk` | 200 | 3 | whitelist -- the closed purity/totality whitelist; every default arm is an Error or false = "declined", safe because auditCallable/auditApply callers then refuse |
| src/IRValidate.fs | `collectTypesInExpr/go` | 11 | 2 | generic descent |
| src/IRValidate.fs | `validateModule/checkCasts` | 26 | 2 | generic descent |
| src/IRValidate.fs | `validateModule/checkScope` | 11 | 2 | generic descent |
| src/IRValidate.fs | `validateModule/exprRefs` | 12 | 2 | generic descent |
| src/IRValidate.fs | `validateModule/value` | 17 | 2 | generic descent |
| src/IRValidate.fs | `validateModule/spine` | 37 | 2 | exhaustive (no default arm) |
| src/Interp/Core.fs | `shouldDeferBindingIn/leafIsDeferred` | 4 | 3 | spine -- follows a nested `guard` chain to its leaf body; default isDeferredOperand(leaf) = "the leaf's own deferral", safe because shouldDeferBindingIn then mirrors CodeGen computeDeferredIds' guard arm |
| src/Interp/Core.fs | `groupKeysTypeInScope/scan` | 4 | 2 | generic descent |
| src/Interp/Core.fs | `evalExpr` | 700 | 3 | evaluator -- interprets every IR node; default raises InterpUnsupported(nodeName) = "not interpreted", safe because test interp / REPL then skip (M0 parity) or fall back to the compiled lane |
| src/Interp/Core.fs | `evalExpr/leafIsComp` | 4 | 3 | spine -- follows a nested `guard` chain to its leaf body; default isDeferredOperand(leaf) = "the leaf's own deferral", safe because evalExpr's IRGuard arm then mirrors genGuardBinding.leafIsComputation (same list) |
| src/Interp/Core.fs | `evalApp` | 43 | 2 | exhaustive (no default arm) |
| src/Interp/Core.fs | `evalAssign` | 51 | 2 | exhaustive (no default arm) |
| src/Interp/Core.fs | `checkArrayLitRowExtents/walk` | 22 | 3 | evaluator -- walks only IRArrayLit nesting (codegen walkLeaves twin); default () = "full-rank scalar leaf, no row to guard", safe because checkArrayLitRowExtents guards every shorter-path computed row above |
| src/Interp/Loops.fs | `force` | 77 | 2 | exhaustive (no default arm) |
| src/Interp/Loops.fs | `forceKernelDeferredCaptures/memberOf` | 19 | 3 | spine -- follows a captured tuple projection's alias chain to its member; default false = "not a map root", safe because forceKernelDeferredCaptures (anyDeferred=false) then leaves it to be forced at its first read, mirroring the compiled isMap filter |
| src/Interp/Loops.fs | `resolveComp` | 22 | 3 | spine -- peels compute / `<$>` / deferred vars / guard / `@>>` (resolveComputation twin); default (expr, wrappers, env) = "this is the base", safe because forceExpr then dispatches on the base and refuses an unknown one |
| src/Interp/Loops.fs | `expandStageIn` | 11 | 3 | spine -- expands a `>>` composition (inline or named) into its stages; default [f] = "a single stage", safe because applyWrappersToValue / resolveComp then resolve it via resolveUnaryKernel, which refuses an unresolvable kernel |
| src/Interp/Loops.fs | `extractInlinableKernel` | 13 | 3 | spine -- follows deferred vars / `<$>` to the `@>>` right operand's kernel; default None = "no inline kernel", safe because resolveComp keeps the IRComposeMeth whole and forceComposeMeth raises InterpUnsupported |
| src/Interp/Loops.fs | `applyWrappersToValue/wrapperFn` | 4 | 3 | spine -- splits IRCompose(k, f) into f.k; default resolveUnaryKernel w = "a single kernel", safe because applyWrappersToValue then runs it, and resolveUnaryKernel refuses an unresolvable one |
| src/Interp/Loops.fs | `stageResultElem/declaredRet` | 10 | 3 | spine -- follows IRCompose to the last stage's declared scalar return; default typeOf/resolveKernel or None = "unknown", safe because stageResultElem then falls back to the first cell's kind, then the input's element type |
| src/Interp/Loops.fs | `forceExpr` | 63 | 2 | exhaustive (no default arm) |
| src/Interp/Loops.fs | `forceTreeShaped` | 12 | 2 | exhaustive (no default arm) |
| src/Interp/Loops.fs | `forceLeaf` | 4 | 2 | exhaustive (no default arm) |
| src/Interp/Loops.fs | `forceGuard` | 50 | 2 | exhaustive (no default arm) |
| src/Interp/Loops.fs | `resolveContRef` | 7 | 3 | spine -- follows deferred vars to a bind continuation; default e = "end of chain", safe because forceBind then needs resolveCallable to succeed, else raises InterpUnsupported |
| src/Interp/Loops.fs | `materializeComposeApply` | 158 | 3 | evaluator -- evaluates `>>@` compose-apply; its defaults raise InterpUnsupported or keep the flowing element type, safe because unknown shapes then are refused |
| src/Interp/Loops.fs | `materializeComposeApply/resolveDef` | 14 | 3 | spine -- follows deferred vars / let-bound loop objects to the composition; default (e, en) = "end of chain", safe because materializeComposeApply then requires IRComposeObj, else raises InterpUnsupported |
| src/Interp/Loops.fs | `materializeComposeApply/wrapperFn` | 4 | 3 | spine -- splits IRCompose(k, f) into f.k; default resolveUnaryKernel w = "a single kernel", safe because materializeComposeApply then runs it, and resolveUnaryKernel refuses an unresolvable one |
| src/Interp/Loops.fs | `materializeComposeApply/wrapperLeaves` | 4 | 3 | spine -- lists the kernels a wrapper runs (IRCompose leaves, exactly the ones wrapperFn runs); default [w] = "one kernel", safe because forceKernelDeferredCaptures then forces that kernel's captures as a unit |
| src/Interp/Loops.fs | `forceInputArray` | 15 | 3 | evaluator -- forces an eager-op input to a stored array; default raises InterpUnsupported = "bare virtual source", safe because every eager-op caller then is refused (skip), never a wrong value |
| src/Interp/Loops.fs | `materializeApply` | 229 | finding | K10-F9 |
| src/Interp/Loops.fs | `materializeWreathApply` | 65 | 3 | evaluator -- evaluates an OrbIdx wreath apply; every default raises InterpUnsupported = "not interpreted", safe because test interp then skips the program |
| src/Interp/Loops.fs | `resolveArraySource` | 50 | 2 | exhaustive (no default arm) |
| src/Interp/Loops.fs | `resolveFusedArraySource/rootOf` | 10 | 3 | spine -- follows a deferred alias chain to its root map (G266); default (e, eEnv, chain) = "root reached", safe because resolveFusedArraySource then forces that root privately and refuses a non-array |
| src/Interp/Loops.fs | `forceReduceComputeBody/peelCompLets` | 7 | 3 | spine -- binds a hoisted let chain around a fold's computation; default e = "the computation", safe because forceReduceComputeBody then dispatches on it and refuses an unknown leaf |
| src/Interp/Loops.fs | `forceReduceComputeBody/resolveDeferred` | 4 | 3 | spine -- follows deferred vars to their expression; default e = "end of chain", safe because collect / assemble / collectIds then treat it as one leaf |
| src/Interp/Loops.fs | `forceReduceComputeBody/collect` | 4 | 3 | spine -- flattens a `<&!>` fusion tree into leaves; default [other] = "one leaf", safe because forceReduceComputeBody then admits only apply leaves and refuses others |
| src/Interp/Loops.fs | `forceReduceComputeBody/jointTraversal` | 137 | 3 | evaluator -- one shared nest for a join with shared operands; every admission default is None = "not admitted", safe because the caller then keeps the per-leg nests and the failure-order probe |
| src/Interp/Loops.fs | `forceReduceComputeBody/collectIds#1` | 4 | 3 | spine -- fusion-tree leaf ids; default Some id for a var leaf else None = "no share", safe because jointTraversal then folds that leg on its own nest (a length mismatch disables all shares) |
| src/Interp/Loops.fs | `forceReduceComputeBody/collectIds#2` | 4 | 3 | spine -- fusion-tree leaf ids; default Some id for a var leaf else None = "no share", safe because shareOrderIds then names no share for that leg and jointTraversal declines |
| src/Interp/Loops.fs | `forceReduceComputeBody/assemble` | 10 | 3 | evaluator -- rebuilds the fusion tree's tuple shape from the leaf accumulators; default takes one accumulator or raises InterpUnsupported on a shape mismatch, safe because collect used the same tree |
| src/Interp/Loops.fs | `evalArrayNode` | 415 | finding | K10-F10 |
| src/Interp/Print.fs | `checkAmbientSelection/printableValue` | 6 | 3 | spine -- peels `\|> compute` to decide printability (CodeGen.printableValue twin, identical text); default true = "prints", safe because checkAmbientSelection then type-dispatches and raises PrintUnsupported on what it cannot print |
| src/Interp/Print.fs | `printBindingsOnly/unwrapMaterialization` | 4 | 3 | spine -- peels `\|> compute`; default e = "the materialization node", safe because the ragged-peel test at printArrayBinding then just answers false and keeps the dense print route |
| src/Interp/Print.fs | `printBindingsOnly/printableValue` | 6 | 3 | spine -- peels `\|> compute` to decide printability (CodeGen.printableValue twin, identical text); default true = "prints", safe because printBindings then type-dispatches and raises PrintUnsupported on what it cannot print |
| src/LinAlgPatterns.fs | `componentPeel/lit` | 5 | 3 | whitelist -- admits an int literal through casts as a component index; default None = "not a literal component", safe because componentPeel then answers None and the row-contraction pattern declines |
| src/Lowering.fs | `joinDeferrableIdsMany/leavesOf` | 4 | 3 | spine -- leaves of an IRFusion tree; default [other] = "a leaf", safe because joinDeferrableIdsMany counts a join ref only for an apply/var leaf, so an unlisted leaf leaves its id forced by S2 |
| src/Lowering.fs | `forceBareCombinatorLetsExcept` | 19 | 2 | generic descent |
| src/Lowering.fs | `forceReturnCombinator` | 8 | finding | K10-F12 |
| src/Lowering.fs | `lowerUnwrapI32Literal` | 5 | 3 | rule -- strips the Int32 cast around an int literal under negation; default e = "keep the cast", safe because lowerTypedExpr calls it only on a literal operand and the cast is the as-written form |
| src/Lowering.fs | `lowerTypedReduce` | 28 | 2 | exhaustive (no default arm) |
| src/Lowering.fs | `lowerTypedBinOp` | 198 | 2 | exhaustive (no default arm) |
| src/Lowering.fs | `refuseUnorderableSortKeys/callableRet` | 10 | finding | K10-F7 |
| src/Lowering.fs | `forceEffectfulModuleLets/spine` | 16 | 2 | generic descent |
| src/Lowering.fs | `programWriteContext/chaseAlias` | 7 | 3 | spine -- follows let aliases of a name; default e = "end of the chain", safe because resolve then answers None and the WriteFacts count an unresolved callee as a write (UnknownIsWrite = true, programWriteContext) |
| src/Lowering.fs | `reproFoldUsesProgram/variantOf` | 18 | 3 | spine -- points a binary callable kernel (through aliases) at its repro twin; default k = "not a named callable", safe because every emitter licence resolves only an IRVar kernel (IR.resolveCallable), so the fold stays serial |
| src/Lowering.fs | `deferredExtentSourceOf/source` | 18 | 3 | whitelist -- the stored operand of a deferred elementwise map; default None = "no stored source", safe because resolveDeferredExtentsModule then keeps `extents(d)` (the force) unchanged |
| src/Lowering.fs | `resolveUnseededSeedsModule/kernelRepro` | 12 | 3 | whitelist -- mirrors foldKernelReproVetoed (CodeGenExprSupport.foldKernelReproVetoed); default false = "not a repro-vetoed callable", the same answer the emitter gives for any kernel resolveCallable cannot resolve |
| src/Lowering.fs | `refuseWritingJoinLegs/resolveComp` | 7 | 3 | spine -- follows let aliases of a named join tree; default e = "the computation itself", safe because refuseWritingJoinLegs splits it with leavesOf and judges every leaf with exprMayWriteWith (unknown = write) |
| src/Lowering.fs | `refuseWritingJoinLegs/leavesOf` | 4 | 3 | spine -- leaves of a fusion/parallel tree; default [other] = "a leaf", safe because refuseWritingJoinLegs judges each leaf whole with Optimize.exprMayWriteWith (UnknownIsWrite) |
| src/Lowering.fs | `acIsLiteral` | 10 | 3 | whitelist -- literal trees with no user cast; default false = "a fixed value", safe because acClashArg, acJudgeFold and the struct arm of acJudgeKernelSlots then apply the stricter numeric judgment |
| src/Lowering.fs | `acIsPlainLiteral` | 7 | 3 | whitelist -- literal trees with no user cast; default false = "not a literal", safe because acClashArg and acJudgeCall then refuse an Int64 -> Int32 narrowing unless fitsInt32 proves it |
| src/Lowering.fs | `acClashArg` | 26 | 3 | whitelist -- per-component argument judgment; default = acClash true (the full numeric judgment), the strictest answer; only tuples, literals and integer statics get the lenient arms |
| src/Lowering.fs | `acCalleeOf/go` | 10 | finding | K10-F8 |
| src/Lowering.fs | `acFitsInt32/rangeOf` | 24 | 3 | whitelist -- static Int64 range of literals, bounded loop vars, lets and +/- literal; default None = "unproven", safe because acFitsInt32 is then false and acJudgeCall refuses BL3020 |
| src/Lowering.fs | `acKernelSig` | 21 | 3 | evaluator -- a kernel's signature by definition, composition, else its own type (total over IR nodes); default None = "not a function type", where acJudgeSlot / acJudgeFold have no slot to judge |
| src/Lowering.fs | `acStageKernel` | 9 | 3 | whitelist -- mirrors extractInlinableKernel (CodeGenBinding.extractInlinableKernel, Loops.extractInlinableKernel); default None = "no inlinable stage kernel", the same shapes neither lane inlines |
| src/Lowering.fs | `acJudgeKernelSlots/leaves` | 5 | 3 | spine -- fusion/compute leaves of a fused fold; default [e] = "a leaf", safe because IRReduceCompute holds only apply/fusion/kept-spine-var comps (as lowerTypedReduce builds them) and a leaf is typed via acTyOf |
| src/Lowering.fs | `acJudgeKernelSlots/tailLoc` | 6 | 3 | spine -- locates a kernel's tail call for a diagnostic; default Nowhere = "no located tail", safe because acJudgeKernelSlots falls back to acFirstLoc then the declaration (location only) |
| src/Lowering.fs | `refuseArgumentConversions/rootOf` | 7 | 2 | generic descent |
| src/Lowering.fs | `mutParamPositionsOf/etaPositions` | 14 | 3 | spine -- mut positions an eta-wrapper lambda forwards; default [] = "not an eta wrapper", safe because a user lambda declares no mut param and passing its read-only param to one is refused (BL4005) |
| src/Lowering.fs | `maCalleeReadsT/walk` | 69 | 2 | generic descent |
| src/Lowering.fs | `maCompositionOf` | 11 | 3 | spine -- a composition value through let/binding aliases; default None = "not a composition", safe because maScanValueUses refuses a mut-stage composition anywhere but bound or applied (scanV) |
| src/Lowering.fs | `maStagesOf` | 5 | 3 | spine -- stage kernels of an object_for composition; default [] for an aliased stage, safe because scanComp -> scanV refuses that stage as a value (scanV via maCompositionOf) before maJudgeCalls relies on it |
| src/Lowering.fs | `maScanValueUses/scanV` | 70 | 2 | generic descent |
| src/Lowering.fs | `maScanValueUses/scanComp` | 5 | 2 | exhaustive (no default arm) |
| src/Lowering.fs | `writeRulesDeferredBinders/norm` | 4 | 3 | spine -- a block initializer's let-chain result; default v = "the value itself", the classification computeDeferredIds and the C++ emitter use for a let's value |
| src/Lowering.fs | `swParamCandidatesFrom/rebound` | 8 | 3 | spine -- whether a name's alias chain passes a rebound binder; default false for a non-name, safe because w.Resolve follows only the same IRVar chain and swParamOfHead otherwise answers None (unknown) |
| src/Lowering.fs | `writeRulesExprHoldsStorageF` | 13 | finding | K10-F6 |
| src/Lowering.fs | `swStorageAt` | 182 | 2 | exhaustive (no default arm) |
| src/Lowering.fs | `wjStatesOf/rebindsIn` | 14 | 2 | generic descent |
| src/Lowering.fs | `wjStatesOf/flow` | 33 | 2 | generic descent |
| src/Lowering.fs | `wjJudgedStorage/peel` | 6 | 3 | spine -- root name of a write target for the reaching-definitions refinement; default None = "no root", safe because wjJudgedStorage then uses swStorageOfCapture (the flow-insensitive superset) |
| src/Lowering.fs | `wjCompositionOfLocal` | 8 | 3 | spine -- a composition through let aliases; default None = "not a composition", safe because a mut-stage composition elsewhere is refused (scanV) and borrowWalk falls back to borrowKernelsOf |
| src/Lowering.fs | `writeRulesStagesOfLocal` | 5 | 3 | spine -- stage kernels of an object_for composition; default [] for an aliased stage, safe because the mut-argument rule refuses composing a bound mut loop object (scanComp -> scanV) |
| src/Lowering.fs | `borrowValueSuccs` | 42 | 2 | exhaustive (no default arm) |
| src/Lowering.fs | `borrowWalk` | 121 | 2 | generic descent |
| src/Lowering.fs | `borrowWalkTarget` | 9 | 2 | exhaustive (no default arm) |
| src/Lowering.fs | `borrowWalkDeferredValue` | 7 | 3 | evaluator -- an uncomputed value runs only its block-initializer lets at binding; default s = "evaluates nothing here", safe because writing maps were forced at their let (G45 forceEffectfulModuleLets, S2) and reads are charged at uses |
| src/Lowering.fs | `ifRuleBadRead/badRead` | 16 | 3 | whitelist -- the first deferred binder an if arm forces; default = ifRuleReadsOf over the whole subtree (collectVarRefsIR + captures), the broadest answer, so the if rule refuses (BL6002) |
| src/Lowering.fs | `ifRuleFirstForceOf/first` | 129 | 2 | generic descent |
| src/Lowering.fs | `ifRuleDefinitelyForces/definitelyForces` | 24 | 2 | generic descent |
| src/Lowering.fs | `ifRuleCheck/walk` | 66 | 2 | generic descent |
| src/Lowering.fs | `borrowPrintingClasses/visit` | 21 | 2 | generic descent |
| src/Lowering.fs | `borrowPrintingClasses/visitFused` | 4 | 2 | generic descent |
| src/Lowering.fs | `splitDeferredBodyReadsModule/admissible` | 11 | 2 | generic descent |
| src/Lowering.fs | `splitDeferredBodyReadsModule/readOffSpine` | 10 | 2 | generic descent |
| src/Lowering.fs | `splitDeferredBodyReadsModule/walk#1` | 16 | 2 | generic descent |
| src/Lowering.fs | `splitDeferredBodyReadsModule/walk#2` | 5 | 2 | generic descent |
| src/Lowering.fs | `splitDeferredBodyReadsModule/normStmt` | 144 | 2 | generic descent |
| src/Lowering.fs | `splitDeferredBodyReadsModule/root` | 5 | 3 | spine -- the binder an assignment target writes; default () = "no binder root", safe because snapVar only snapshots SCALAR locals, which are assigned only whole (the IRVar arm) |
| src/Lowering.fs | `splitDeferredBodyReadsModule/spine` | 97 | 3 | whitelist -- ANF of a statement spine in interpreter order; default: a read in an unlisted node raises BodyReadsCannotSplit, so topStmt keeps the statement byte-identical (do-not-touch) |
| src/Lowering.fs | `splitDeferredBodyReadsModule/lvalueOk` | 5 | 3 | whitelist -- admits var / inert-index assignment targets; default false = "not admitted", safe because splitDeferredBodyReadsModule's spine raises BodyReadsCannotSplit and topStmt leaves the statement unchanged |
| src/Lowering.fs | `splitDeferredBodyReadsModule/region` | 21 | 2 | generic descent |
| src/Lowering.fs | `splitDeferredBodyReadsModule/rewriteBody` | 8 | 3 | spine -- a callable body's let chain; default topStmt e = "the tail statement", safe because topStmt rewrites only an admissible statement and otherwise returns it unchanged |
| src/Lowering.fs | `splitDeferredBodyReadsModule/walk#3` | 6 | 2 | generic descent |
| src/OptimizeAnalysis.fs | `cseFactsOf/ofExpr` | 46 | 2 | generic descent |
| src/OptimizeAnalysis.fs | `outerDeferredValue/chase` | 25 | pending | wave 2 |
| src/OptimizeAnalysis.fs | `writeAnalyzer/rootVar` | 5 | pending | wave 2 |
| src/OptimizeAnalysis.fs | `writeAnalyzer/prov` | 32 | pending | wave 2 |
| src/OptimizeAnalysis.fs | `writeAnalyzer/targetBase` | 4 | pending | wave 2 |
| src/OptimizeAnalysis.fs | `writeAnalyzer/visit` | 74 | 2 | exhaustive (no default arm) |
| src/OptimizeAnalysis.fs | `writeAnalyzer/callAt` | 19 | pending | wave 2 |
| src/OptimizeAnalysis.fs | `writeAnalyzer/kernelRef` | 15 | pending | wave 2 |
| src/OptimizeAnalysis.fs | `callbackTable/scan` | 30 | 2 | generic descent |
| src/OptimizeAnalysis.fs | `callbackTable/eval` | 42 | pending | wave 2 |
| src/OptimizeAnalysis.fs | `retentionAnalyzer/visit` | 55 | 2 | exhaustive (no default arm) |
| src/OptimizeAnalysis.fs | `retentionAnalyzer/callAt` | 10 | pending | wave 2 |
| src/OptimizeAnalysis.fs | `retentionAnalyzer/kernelRef` | 13 | pending | wave 2 |
| src/OptimizeAnalysis.fs | `scheduleFactsWith/chaseAlias` | 7 | pending | wave 2 |
| src/OptimizeAnalysis.fs | `scheduleHasLifetimeBarrierIn/go` | 11 | 2 | generic descent |
| src/OptimizeAssemblyDest.fs | `planAssemblyDest/go` | 4 | pending | wave 2 |
| src/OptimizeCallElision.fs | `elideCallsModule/rootVar` | 5 | pending | wave 2 |
| src/OptimizeCallElision.fs | `elideCallsModule/plainExtent` | 10 | pending | wave 2 |
| src/OptimizeCallElision.fs | `elideCallsModule/countCalls` | 4 | 2 | generic descent |
| src/OptimizeCallElision.fs | `elideCallsModule/unroll` | 4 | pending | wave 2 |
| src/OptimizeCallElision.fs | `elideCallsModule/nest` | 6 | pending | wave 2 |
| src/OptimizeCompactRows.fs | `planCompactRowClasses/chain` | 4 | pending | wave 2 |
| src/OptimizeCompaction.fs | `fuseSelectedTerminalModule/total` | 13 | pending | wave 2 |
| src/OptimizeCompaction.fs | `cfPositionsDemand/scan` | 27 | 2 | generic descent |
| src/OptimizeCompaction.fs | `cfPositionsDemand/scanMapRest` | 10 | 2 | exhaustive (no default arm) |
| src/OptimizeCompaction.fs | `planCompactionFusion/ok` | 17 | pending | wave 2 |
| src/OptimizeCompaction.fs | `planCompactionFusion/stableExtentExpr` | 8 | 2 | generic descent |
| src/OptimizeCompaction.fs | `planCompactionFusion/shapeRoot` | 19 | pending | wave 2 |
| src/OptimizeComputeElision.fs | `gatherTerminalCertificate/stripCastChecks` | 6 | 2 | generic descent |
| src/OptimizeComputeElision.fs | `ceRenamedBinderCaptured/reach` | 13 | 2 | generic descent |
| src/OptimizeComputeElision.fs | `elideSingleConsumerComputesModule/rootVar` | 5 | pending | wave 2 |
| src/OptimizeComputeElision.fs | `elideSingleConsumerComputesModule/plainExtent` | 10 | pending | wave 2 |
| src/OptimizeComputeElision.fs | `elideSingleConsumerComputesModule/descend` | 6 | pending | wave 2 |
| src/OptimizeComputeElision.fs | `elideSingleConsumerComputesModule/processSpine` | 304 | pending | wave 2 |
| src/OptimizeComputeElision.fs | `elideSingleConsumerComputesModule/flatten#1` | 4 | pending | wave 2 |
| src/OptimizeComputeElision.fs | `elideSingleConsumerComputesModule/flatten#2` | 4 | pending | wave 2 |
| src/OptimizeCse.fs | `cseModule/unroll` | 9 | pending | wave 2 |
| src/OptimizeDecompact.fs | `decompactRowFoldModule/rootOf` | 5 | pending | wave 2 |
| src/OptimizeDecompact.fs | `decompactRowFoldModule/go` | 42 | pending | wave 2 |
| src/OptimizeDecompact.fs | `decompactRowFoldModule/walk` | 13 | pending | wave 2 |
| src/OptimizeEquiJoin.fs | `peelApply` | 6 | pending | wave 2 |
| src/OptimizeEquiJoin.fs | `ejKeyKernel/conjuncts` | 4 | pending | wave 2 |
| src/OptimizeEquiJoin.fs | `planEquiJoin/scan` | 34 | 2 | generic descent |
| src/OptimizeEquiJoin.fs | `planEquiJoin/lit` | 8 | pending | wave 2 |
| src/OptimizeGroupAgg.fs | `planGroupAggregate/spineOf` | 4 | pending | wave 2 |
| src/OptimizeHoist.fs | `hoistKernelInvariantsModule/mulRooted` | 5 | pending | wave 2 |
| src/OptimizeHoist.fs | `hoistKernelInvariantsModule/inlineSafe` | 10 | pending | wave 2 |
| src/OptimizeHoist.fs | `hoistKernelInvariantsModule/go#1` | 14 | pending | wave 2 |
| src/OptimizeHoist.fs | `hoistKernelInvariantsModule/rw` | 39 | 2 | exhaustive (no default arm) |
| src/OptimizeHoist.fs | `hoistKernelInvariantsModule/peel` | 4 | pending | wave 2 |
| src/OptimizeHoist.fs | `hoistKernelInvariantsModule/rwChildren` | 4 | 2 | generic descent |
| src/OptimizeHoist.fs | `hoistKernelInvariantsModule/planFor` | 276 | pending | wave 2 |
| src/OptimizeHoist.fs | `hoistKernelInvariantsModule/go#2` | 6 | 2 | generic descent |
| src/OptimizeHoist.fs | `hoistKernelInvariantsModule/walk` | 27 | pending | wave 2 |
| src/OptimizeHoist.fs | `hoistKernelInvariantsModule/replaceAll` | 7 | 2 | generic descent |
| src/OptimizeHotRow.fs | `planHotRowFolds/planChain` | 156 | pending | wave 2 |
| src/OptimizeHotRow.fs | `planHotRowFolds/chain` | 4 | pending | wave 2 |
| src/OptimizeLateRewrites.fs | `floatComputedBlocksModule/chain` | 4 | pending | wave 2 |
| src/OptimizeLateRewrites.fs | `floatComputedBlocksModule/spine` | 11 | pending | wave 2 |
| src/OptimizeLateRewrites.fs | `elideJoinProducersModule/bumpVars` | 4 | 2 | generic descent |
| src/OptimizeLateRewrites.fs | `elideJoinProducersModule/spine` | 4 | pending | wave 2 |
| src/OptimizeLateRewrites.fs | `elideJoinProducersModule/rebuild` | 7 | pending | wave 2 |
| src/OptimizeMemberHoist.fs | `planMembershipHoist/lit` | 8 | pending | wave 2 |
| src/OptimizeOrbit.fs | `planOrbitPull/chain` | 4 | pending | wave 2 |
| src/OptimizePoolReuse.fs | `planPoolReuse/unroll` | 9 | pending | wave 2 |
| src/OptimizePrivateSpool.fs | `scalarBody` | 6 | pending | wave 2 |
| src/OptimizeRecFold.fs | `wrAuditRegion/walk` | 39 | 2 | generic descent |
| src/OptimizeRecFold.fs | `wrTryRegion/find` | 26 | 2 | generic descent |
| src/OptimizeRecFold.fs | `wrTryRegion/go` | 7 | 2 | generic descent |
| src/OptimizeRecFold.fs | `wrTryRegion/closed` | 10 | pending | wave 2 |
| src/OptimizeRecFold.fs | `windowRecFoldsModule/chainOf` | 4 | pending | wave 2 |
| src/OptimizeRecFold.fs | `windowRecFoldsModule/simple` | 6 | pending | wave 2 |
| src/OptimizeRecFold.fs | `windowRecFoldsModule/visit` | 16 | 2 | generic descent |
| src/OptimizeRecFold.fs | `windowRecFoldsModule/rw` | 18 | 2 | exhaustive (no default arm) |
| src/OptimizeRecFold.fs | `windowRecFoldsModule/descend` | 5 | pending | wave 2 |
| src/OptimizeRecFold.fs | `windowRecFoldsModule/rwInner` | 5 | 2 | generic descent |
| src/OptimizeRecompute.fs | `selectRecomputeModule/rootVar` | 5 | pending | wave 2 |
| src/OptimizeRecompute.fs | `selectRecomputeModule/fusedLeaves` | 4 | pending | wave 2 |
| src/OptimizeRecompute.fs | `selectRecomputeModule/plainExtent` | 10 | pending | wave 2 |
| src/OptimizeRecompute.fs | `selectRecomputeModule/descend` | 6 | pending | wave 2 |
| src/OptimizeRecompute.fs | `selectRecomputeModule/processSpine` | 154 | pending | wave 2 |
| src/OptimizeRecompute.fs | `selectRecomputeModule/flatten` | 4 | pending | wave 2 |
| src/OptimizeSiblingFolds.fs | `sfWalk/go` | 31 | pending | wave 2 |
| src/OptimizeSiblingFolds.fs | `sfProcessRegion/structural` | 6 | pending | wave 2 |
| src/OptimizeSiblingFolds.fs | `shareSiblingFoldsModule/sfTotal` | 48 | pending | wave 2 |
| src/OptimizeSiblingFolds.fs | `shareSiblingFoldsModule/leavesOf` | 4 | pending | wave 2 |
| src/OptimizeSiblingFolds.fs | `shareSiblingFoldsModule/noteFunctionUses` | 5 | 2 | generic descent |
| src/OptimizeSiblingFolds.fs | `shareSiblingFoldsModule/unrollSpine` | 6 | pending | wave 2 |
| src/OptimizeSiblingMaps.fs | `planSiblingMaps/spine` | 4 | pending | wave 2 |
| src/OptimizeSliceWrites.fs | `fuseSliceWritesModule/go` | 103 | pending | wave 2 |
| src/OptimizeSliceWrites.fs | `fuseSliceWritesModule/isDeferredForm` | 7 | pending | wave 2 |
| src/OptimizeSliceWrites.fs | `fuseSliceWritesModule/moduleReadable` | 5 | 2 | exhaustive (no default arm) |
| src/OptimizeSliceWrites.fs | `fuseSliceWritesModule/rw` | 148 | 2 | generic descent |
| src/OptimizeSliceWrites.fs | `fuseSliceWritesModule/outsideOk` | 21 | 2 | exhaustive (no default arm) |
| src/OptimizeSliceWrites.fs | `fuseSliceWritesModule/walk` | 11 | 2 | generic descent |
| src/OptimizeSliceWrites.fs | `fuseSliceWritesModule/rwInner` | 8 | 2 | generic descent |
| src/OptimizeSliceWrites.fs | `fuseRowFoldsModule/walk` | 10 | 2 | generic descent |
| src/OptimizeSliceWrites.fs | `fuseRowFoldsModule/chainOf` | 4 | pending | wave 2 |
| src/OptimizeSliceWrites.fs | `fuseRowFoldsModule/unitTail` | 5 | pending | wave 2 |
| src/OptimizeSliceWrites.fs | `fuseRowFoldsModule/withUpdate` | 4 | pending | wave 2 |
| src/OptimizeSliceWrites.fs | `fuseRowFoldsModule/rw` | 15 | 2 | exhaustive (no default arm) |
| src/OptimizeSliceWrites.fs | `fuseRowFoldsModule/rwInner` | 5 | 2 | generic descent |
| src/OptimizeSort.fs | `planSortForms/valueDeferred` | 10 | pending | wave 2 |
| src/OptimizeStorage.fs | `storedArrayProof/storageOf` | 28 | pending | wave 2 |
| src/OptimizeStorage.fs | `totalScalarOver/go` | 14 | pending | wave 2 |
| src/OptimizeStorage.fs | `allocFreeScalar/go` | 16 | pending | wave 2 |
| src/OptimizeStreaming.fs | `planKeyedCellProjection/root` | 5 | pending | wave 2 |
| src/OptimizeTranspose.fs | `freshRootForm` | 13 | pending | wave 2 |
| src/OptimizeTranspose.fs | `freshStoredChain/go` | 24 | pending | wave 2 |
| src/OptimizeTranspose.fs | `aliasWriteClosure/resolveId` | 7 | pending | wave 2 |
| src/OptimizeTranspose.fs | `tnfPeel/go` | 6 | pending | wave 2 |
| src/OptimizeTranspose.fs | `normalizeTransposesModule/visit` | 14 | 2 | generic descent |
| src/OptimizeTranspose.fs | `normalizeTransposesModule/go` | 150 | 2 | generic descent |
| src/OptimizeTranspose.fs | `aliasPlanChain/callRoot` | 29 | pending | wave 2 |
| src/OptimizeTranspose.fs | `planAliasElision/chainLets` | 4 | pending | wave 2 |
| src/OrbitFold.fs | `pureScalarBody` | 24 | 3 | whitelist -- admits a pure scalar function of the read (lit, read var, bound/scalar names, ops, if, let, fma); default Some reason = refusal, so the orbit-class fold declines |
| src/OrbitFold.fs | `parityOf` | 30 | 2 | generic descent |
| src/OrbitFold.fs | `recogniseWalk/collect` | 12 | 3 | spine -- follows nested level folds; default (List.rev acc, body) = "innermost body", which pureScalarBody / strictWalk then audit in full |
| src/OrbitFold.fs | `strictWalk` | 34 | 3 | whitelist -- structural scatter whitelist collecting free scalars; default Some reason = refusal, so the strict plan declines (no unlisted node reaches emission uncollected) |
| src/SameCellReturn.fs | `certify/spine` | 6 | 3 | spine -- follows cl.Body's IRLet chain; default ([], tail) = "end of chain", safe because certify admits only one computed same-cell map tail, else `require false` |
| src/SameCellReturn.fs | `certify/scalar` | 6 | 3 | whitelist -- admits float literals, Float64 vars in scope and + - *; default false = "not closed scalar", safe because kernel and the observation check in certify then fail the certificate |

<!-- END GENERATED -->

## Converted (state 1)

| file | function | was | now | note |
|---|---|---|---|---|
| src/IR.fs | `betaReduceFunctorWrapper/subst` | 12 hand-written arms, `\| _ -> expr` | `rewriteTopDown` | finding K10-F1: a `<$>` stage whose lambda body holds the parameter under an unlisted node (a `match`) left it unbound, BL9002 (tests/corpus/stage-zero/125) |
| src/Lowering.fs | `forceEffectfulModuleLets/spine` | the statement spine (let / if / for / match), `\| _ -> e` | generic descent (state 2) | finding K10-F5: a writing map bound in a block in an expression position at module level stayed deferred (G45), BL9002 in C++ (tests/corpus/loops/946) |
| src/Lowering.fs | `forceBareCombinatorLetsExcept` | the statement spine (let / if / for / match), `\| _ -> expr` | generic descent (state 2) | finding K10-F11: a writing map bound in a block in a fold seed of a function body ran once per read in the interpreter (probes in the K10 scratch notes); the C++ lane's refusal of that program is F13 |
