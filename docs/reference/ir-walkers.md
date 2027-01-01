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

A marker on a state-2 walker or on no walker, and a known finding that no longer names an open walker,
fail the check (stale). The table has no line numbers (a line count instead), so an edit elsewhere does
not make it stale; its sync check runs under `blade test ir-traversal` only.

<!-- BEGIN GENERATED: blade test ir-traversal --write -->

836 hand-written IR walkers in src/: 227 in state 2, 589 in state 3, 20 open findings, 0 unclassified.

| file | function | lines | state | how it treats an unlisted case |
|---|---|---|---|---|
| src/CodeGen.fs | `groupKeysTypeInScope/scan` | 4 | 2 | generic descent |
| src/CodeGen.fs | `returnedChoiceCopy/select` | 11 | 3 | evaluator -- the arms copiedChoiceArms admitted (calls, nested ifs, names); default = a name, copied |
| src/CodeGen.fs | `returnedChoiceCopy/hasCall` | 5 | 3 | whitelist -- the nested ifs of the choice; default = the arm itself, a call or not |
| src/CodeGen.fs | `computeReturnedWaiting/members` | 5 | 3 | spine -- the members of a returned tuple; default = a member that is a value already, or is computed where it stands |
| src/CodeGen.fs | `lentChoiceText/select` | 10 | 3 | evaluator -- the arms the fact admitted; default = storage handed back, as it is |
| src/CodeGen.fs | `genFuncBodyScoped/collapse` | 7 | 3 | spine -- strips stacked IRCompute(IRCompute ..) to one wrapper; default e = "not a stacked compute", safe because the let dispatch below then matches the value as written (one wrapper or none) |
| src/CodeGen.fs | `moduleDeferredReadParts/walk` | 15 | 2 | generic descent |
| src/CodeGen.fs | `moduleDeferredReadParts/scan` | 10 | 2 | generic descent |
| src/CodeGen.fs | `callableLetEscapes/visit` | 13 | 2 | generic descent |
| src/CodeGen.fs | `genFuncBodyWith/deepUnroll` | 11 | 3 | spine -- flattens the body's IRLet chain (and lets nested in a let VALUE) into a flat list; default ([], expr) = "end of the chain", safe because genFuncBodyWith renders that expr as the return value through the general path |
| src/CodeGen.fs | `genFuncBodyWith/hoistLoopApps` | 31 | 3 | whitelist -- hoists IRApp(IRObjectFor) only through eager value positions (let, app, binop, unary, tuple, index); default ([], e) = "not hoisted", safe because the node keeps source order and exprToCppCore renders it or refuses it loudly ("loop object used as value") |
| src/CodeGen.fs | `paramCppNames/walk` | 11 | 2 | generic descent |
| src/CodeGen.fs | `isComputeBindingExpr` | 10 | 3 | spine -- follows the let-body chain to the operative form and admits the combinator family; default false = "data-setup phase", safe because isComputeBinding feeds only the split-timing report's phase label |
| src/CodeGen.fs | `computeMainLocalFuncIds/go` | 9 | 2 | generic descent |
| src/CodeGen.fs | `repeatableCallables/walk` | 26 | 2 | generic descent |
| src/CodeGen.fs | `rewriteOneCellReads/root` | 4 | 3 | spine -- follows a deferred alias chain to its root binder; default id = "this binder is the root", safe because the caller then reads that binder's value and rewrites only a plain map |
| src/CodeGen.fs | `genModuleBinding/openingLets` | 4 | 3 | spine -- the lets a module binding's value OPENS with are |
| src/CodeGen.fs | `isPrintedRaggedRow/isRow` | 7 | 3 | spine -- the arms of a choice of rows; default false = "no row binding", safe because it only withholds the print |
| src/CodeGen.fs | `genPrintStatements/printableValue` | 6 | 3 | evaluator -- decides whether a binding value prints; default true = "a value", safe because isPrintableBinding first drops deferred, unforced and streamed bindings, and the interpreter's Print mirrors the same rule |
| src/CodeGen.fs | `genPrintStatements/unwrapMaterialization` | 4 | 3 | spine -- peels IRCompute wrappers; default e = "the operative form", safe because isRaggedPeelOutput then tests only for IRApplyCombinator and every other form takes the ordinary print path |
| src/CodeGenBinding.fs | `rowViewFoldOf/spine` | 4 | 3 | spine -- follows a row body's IRLet chain to its value; default = "the value", safe because rowViewFoldOf then admits only IRReduce over a row view and returns None (no row-view record) for anything else |
| src/CodeGenBinding.fs | `rowSlotAdmission/spine` | 4 | 3 | spine -- follows the row callable's IRLet chain to its value; default = "the value", safe because isCompleteFold admits only IRReduceCompute / row-view IRReduce and rowSlotAdmission otherwise returns Error (serial walk) |
| src/CodeGenBinding.fs | `tryGenRank1StreamJoin/arithmetic` | 20 | 3 | whitelist -- admits closed Float64 literals, bound names, + - * , negation, lets and closed nonrecursive calls; default false = "not admitted", safe because closedKernel fails and tryGenRank1StreamJoin refuses the route |
| src/CodeGenBinding.fs | `planRecPrintReplays/root` | 5 | 2 | generic descent |
| src/CodeGenBinding.fs | `stagedArrayType/arrayOf` | 16 | 3 | evaluator -- the array type of a staged value through compute / stage / choice / guard; default = the node's own inferExprType when an array, else None, safe because stagedArrayType then keeps the binding's checked type |
| src/CodeGenBinding.fs | `reduceNonEmptyTest/leaves` | 74 | 3 | spine -- follows a fold's computation to its leaf applies; default Error = "no readable leaf", safe because the guard then refuses the fold (coded) instead of dropping the test |
| src/CodeGenBinding.fs | `armIsBlock` | 5 | 3 | spine -- a block arm through nested `if` arms; default false = "not a block", safe because the arm then keeps the emission it had |
| src/CodeGenBinding.fs | `materializeLiteralMembers/go` | 11 | 3 | spine -- follows literal nesting (array, struct, tuple); default = the member judgment, safe because any other member renders its own reads by name and startReadsOf forces those |
| src/CodeGenBinding.fs | `genBindingDispatch` | 423 | 3 | evaluator -- emits a binding by its value's form; default = recordUnhandledIRNode + codegenError (a coded refusal), safe because an unlisted form is never emitted as something it is not |
| src/CodeGenBinding.fs | `genScalarExprBinding` | 113 | 3 | evaluator -- orders tuple / if / call members, then forces positional reads; default = genScalarBinding of the whole value (the general emitter), correct for every remaining scalar form |
| src/CodeGenBinding.fs | `stripComputeWrappers` | 4 | 3 | spine -- peels IRCompute wrappers; default = the node itself, safe because computedWrapperMember / genMemberOrderedTupleBinding then classify it or bind it through the general genBinding path |
| src/CodeGenBinding.fs | `genMemberOrderedTupleBinding/leavesOf` | 5 | 3 | spine -- the same tuple / named-deferred-tuple spine as `go` below; default = a leaf, safe because a leaf this list misplaces makes the judgment fall back to the whole value |
| src/CodeGenBinding.fs | `genMemberOrderedTupleBinding/go` | 36 | 3 | spine -- walks tuple structure (and named deferred tuples); default = a leaf, bound through genBinding (the general path) unless inert, and a leaf left deferred sets refused, so the binding is a coded refusal |
| src/CodeGenBinding.fs | `genMemberOrderedIfBinding` | 48 | 2 | exhaustive (no default arm) |
| src/CodeGenBinding.fs | `genOrderedCallBinding` | 44 | 2 | exhaustive (no default arm) |
| src/CodeGenBinding.fs | `genComputeBinding` | 191 | 3 | evaluator -- materializes a computation by its resolved form; default = forced positional reads + genScalarBinding (general emitter), correct for any scalar or eager value the arms above do not own |
| src/CodeGenBinding.fs | `genComputeBinding/resolveComputation` | 50 | 3 | spine -- peels deferred aliases, IRCompute, stages, guards and inlinable @>> to the form to materialize; default (expr, wrappers) = "this is the form", safe because genComputeBinding dispatches it, refusing what it cannot build |
| src/CodeGenBinding.fs | `genComputeBinding/extractInlinableKernel` | 15 | 3 | spine -- the right side of @>> as one inlinable kernel; default None = "not inlinable", safe because resolveComputation then keeps the IRComposeMeth for genComputeComposeMethBinding |
| src/CodeGenBinding.fs | `genComputeApplyBinding` | 79 | 3 | evaluator -- forces deferred-name and inline-stage operands, captures and range sources; default = operand kept as named (stored, param, range), safe because IRLift.liftLoopAppOperand hoists every other computed operand |
| src/CodeGenBinding.fs | `genComputeComposeMethBinding/resolveDeferred` | 7 | 3 | spine -- follows a deferred-alias chain; default = the node, safe because genComputeComposeMethBinding materializes it through genBinding (IRCompute) whatever it is |
| src/CodeGenBinding.fs | `genComputeBindBinding/resolveDeferred` | 7 | 3 | spine -- follows a deferred-alias chain; default = the node, safe because genComputeBindBinding materializes it through genBinding (IRCompute) / resolveCallable, falling back to a refusal |
| src/CodeGenBinding.fs | `genComputeGuardBinding/joined` | 8 | 3 | spine -- joins the conditions of guards nested directly (inline or a deferred name); default (cond, body) = "the guarded computation", safe because genGuardedComputation then judges it |
| src/CodeGenBinding.fs | `genGuardedComputation` | 290 | 3 | evaluator -- guards a computation (kernel wrap for one map, else materialize then guard per cell); default (isComputation false) = the concrete-array arm, which computes the body via genBinding, same cells |
| src/CodeGenBinding.fs | `genGroupedChoiceBinding/groupings` | 6 | 3 | spine -- the arms of a choice, each to the grouping of the array it names; default [ None ] = "no grouping known here", safe because the choice is then refused |
| src/CodeGenBinding.fs | `genCompoundInitBinding` | 320 | 2 | exhaustive (no default arm) |
| src/CodeGenBinding.fs | `forceDeferredArrayInput` | 73 | 3 | whitelist -- forces a deferred name (an alias through its source first), an inline computation or an inline deferred wrapper into storage; default = the operand is already stored (a name that is not deferred, a literal, a call result, a view of a stored array), and an inline object_for application renders through exprToCppCore, which refuses a loop object used as a value |
| src/CodeGenBinding.fs | `materializeCompoundOperand` | 17 | 2 | exhaustive (no default arm) |
| src/CodeGenBinding.fs | `treeLeafInputForces/leavesOf` | 8 | 3 | spine -- the leaves of a parallel / fusion tree through deferred names; default [e] = "e is a leaf", safe because inputsOf then reads the inputs of each map leaf and a leaf of any other form forces none |
| src/CodeGenBinding.fs | `deferredBinderIsTotal/go` | 58 | 3 | whitelist -- admits alias chains to a total map over stored / param / plain-range inputs; default false = "may fail", safe because hoistNamedComputeSlots then keeps the force at its use |
| src/CodeGenBinding.fs | `genReduceComputeBinding/valuesInScope` | 4 | 2 | generic descent |
| src/CodeGenBinding.fs | `genReduceComputeBinding/innerApply` | 5 | 3 | spine -- follows the hoisted-operand IRLet prelude to an IRApplyCombinator; default None = "no single apply", safe because genReduceComputeBinding then takes no range holders (unheld path) |
| src/CodeGenBinding.fs | `genReduceComputeBinding/rebuildInner` | 4 | 3 | spine -- rebuilds the IRLet prelude around a new apply; default = the apply position, safe because rebuildInner runs only when innerApply proved the chain is lets then that apply |
| src/CodeGenBinding.fs | `genReduceComputeBinding/leafInfos` | 17 | 3 | spine -- apply infos of a fused tree's leaves (and join shares); default [] = "no apply here", safe because genReduceComputeNest / genReduceJoinCore refuse any non-apply leaf (coded) |
| src/CodeGenBinding.fs | `genReduceComputeBinding/topLeafCount` | 8 | 3 | spine -- counts IRFusion leaves through deferred names; default 1 = "one leaf", safe because a non-apply leaf (IRParallel too) is refused by genReduceComputeNest / genReduceJoinCore |
| src/CodeGenBinding.fs | `genReduceComputeBinding/overHolders` | 7 | 3 | spine -- the maps of a tree of legs; default e = "holds none of these ranges", safe because leafInfos found them all under this spine |
| src/CodeGenBinding.fs | `genReduceComputeBindingUnheld/peelCompLets` | 10 | 3 | spine -- emits the hoisted-operand IRLet prelude; default = the remaining computation, safe because genReduceComputeBindingUnheld then routes it, the cores refusing a non-apply leaf |
| src/CodeGenBinding.fs | `genReduceComputeBindingUnheld/dResolve` | 4 | 3 | spine -- follows a deferred-alias chain; default = the node, safe because dLeaves / tryReduceSpineRoute then classify it as a leaf |
| src/CodeGenBinding.fs | `genReduceComputeBindingUnheld/dLeaves` | 4 | 3 | spine -- leaves of a fusion tree through deferred names; default [other] = "a leaf", safe because tryReduceSpineRoute admits only one stored IRVar leaf and otherwise rewrites stored leaves or refuses |
| src/CodeGenBinding.fs | `genReduceComputeBindingUnheld/go` | 5 | 3 | spine -- ids on the fold operand's spine (deferred names, fusion); default [] = "off the spine", mirroring dLeaves, safe because a non-apply leaf is refused by the fold cores |
| src/CodeGenBinding.fs | `planReduceStreamedLeaf/resolve` | 7 | 3 | spine -- follows a deferred-alias chain; default = the node, safe because leaves treats it as a leaf and planReduceStreamedLeaf stages only an IRApplyCombinator leaf |
| src/CodeGenBinding.fs | `planReduceStreamedLeaf/leaves` | 4 | 3 | spine -- leaves of a fusion tree; default [other] = "a leaf", safe because planReduceStreamedLeaf stages only one apply leaf, refuses the rest, and the cores refuse non-apply leaves |
| src/CodeGenBinding.fs | `admitStreamFoldFuse` | 36 | 3 | whitelist -- admits one closed total elementwise map of one streamed rank-1 variable; default Error = "not admitted", safe because genReduceStreamedLeafFold then materializes the map and folds the array |
| src/CodeGenBinding.fs | `collectReduceDeferredOperandIds/resolve` | 7 | 3 | spine -- follows a deferred-alias chain; default = the node, safe because leaves treats it as a leaf |
| src/CodeGenBinding.fs | `collectReduceDeferredOperandIds/leaves` | 4 | 3 | spine -- leaves of a fusion tree; default [other] = "a leaf", safe because collectReduceDeferredOperandIds reads operands of apply leaves only and the cores refuse non-apply leaves |
| src/CodeGenBinding.fs | `collectReduceDeferredOperandIds/onSpine` | 9 | 3 | spine -- is id on the leaf walk's own spine (alias chain + fusion, exactly what leaves follows); default false = "not on it", safe because the id is then a private operand the fold forces |
| src/CodeGenBinding.fs | `collectReduceDeferredCaptureIds/resolve` | 7 | 3 | spine -- follows a deferred-alias chain; default = the node, safe because leaves treats it as a leaf |
| src/CodeGenBinding.fs | `collectReduceDeferredCaptureIds/leaves` | 4 | 3 | spine -- leaves of a fusion tree; default [other] = "a leaf", safe because leafKernels reads apply leaves only and the cores refuse non-apply leaves |
| src/CodeGenBinding.fs | `collectReduceDeferredCaptureIds/isMap` | 14 | finding | K10b-F2 |
| src/CodeGenBinding.fs | `tryReduceSpineRoute` | 39 | 3 | spine -- the captured-spine route: forces a named spine, folds one stored leaf or the stored-leaf traversal; default None / ([], ctx, compExpr) = "no spine route", safe because the ordinary fold path runs |
| src/CodeGenBinding.fs | `reduceFoldCoIterationGuards/resolve` | 7 | 3 | spine -- follows a deferred-alias chain; default = the node, safe because leafInfos treats it as a leaf |
| src/CodeGenBinding.fs | `reduceFoldCoIterationGuards/leafInfos` | 5 | 3 | spine -- apply infos of a fusion tree; default [] = "no nest leaf", safe because genReduceComputeNest / genReduceJoinCore build a nest only when every leaf is an apply (else coded refusal) |
| src/CodeGenBinding.fs | `tryGenOrbitActionCpp/resolveDeferred` | 7 | 3 | spine -- follows a deferred-alias chain for OrbitFold.recogniseAction; default = the node, safe because recogniseAction answers ActionNotAction and the ordinary apply emitter runs |
| src/CodeGenBinding.fs | `genReduceComputeBindingCore/resolveDeferred` | 7 | 3 | spine -- follows a deferred-alias chain for the orbit planners; default = the node, safe because they answer NotOrbit / StrictNotWalk and genReduceComputeNest runs or refuses |
| src/CodeGenBinding.fs | `tryReduceJoinEncoding` | 23 | 3 | spine -- recognises tuple kernel + tuple / let-wrapped tuple seed; default ValueNone = "not a join", safe because genReduceComputeBindingCore's later attempts refuse a tuple kernel (coded) |
| src/CodeGenBinding.fs | `genReduceComputeNest/collectLeaves` | 4 | 3 | spine -- leaves of a fusion tree through deferred names; default [other] = "a leaf", safe because genReduceComputeNest refuses unless every leaf is an IRApplyCombinator |
| src/CodeGenBinding.fs | `genReduceLanesDomain/size` | 11 | 2 | generic descent |
| src/CodeGenBinding.fs | `genReduceJoinCore/resolveDeferred` | 7 | 3 | spine -- follows a deferred-alias chain; default = the node, safe because collectLeaves treats it as a leaf |
| src/CodeGenBinding.fs | `genReduceJoinCore/collectLeaves` | 9 | 3 | spine -- join leaves (named apply keeps its id); default [(other, None)] = "an unnamed leaf", safe because genReduceJoinCore refuses unless every leaf is an apply |
| src/CodeGenBinding.fs | `genReduceJoinCore/substVar` | 5 | 2 | generic descent |
| src/CodeGenBinding.fs | `genGuardBinding/leafIsComputation` | 7 | 3 | whitelist -- nested guard leaf is a deferred form; default false = "a value", safe because genGuardBinding then defers it at top level (array) or computes it at its binding via genBinding (IRCompute), same cells |
| src/CodeGenBinding.fs | `loopStepSpineAliases/walk` | 15 | 3 | whitelist -- the unconditional positions of a loop step; default () = "no alias here", safe because an unlisted node then keeps today's emission (the alias is not forced ahead of the loop) |
| src/CodeGenCuda.fs | `deviceFreeVarIds/go` | 9 | 2 | generic descent |
| src/CodeGenCuda.fs | `deviceCalleeName/go` | 9 | 2 | generic descent |
| src/CodeGenCuda.fs | `deviceParamRef/go` | 5 | 2 | generic descent |
| src/CodeGenCuda.fs | `deviceVariableIntPow/go` | 8 | 2 | generic descent |
| src/CodeGenCuda.fs | `deviceConstraintCheck/go` | 5 | 2 | generic descent |
| src/CodeGenCuda.fs | `cudaInlineCalls` | 18 | 2 | generic descent |
| src/CodeGenCuda.fs | `cudaScalarNodeOk` | 16 | 3 | whitelist -- admits the scalar node forms a device expression renders (lit, var, elementwise binop, unary, complex, fma, if); default false = "no device form", safe because planCudaDeviceBody then refuses the device body |
| src/CodeGenCuda.fs | `hoistFolds` | 31 | 2 | generic descent |
| src/CodeGenCuda.fs | `emitJoin/peel` | 5 | 3 | spine -- peels let binders (bindLet) and IRCompute off a join traversal; default other = "the traversal itself", safe because leavesOf then hands each leaf to resolveArray, which fails the join unless it is a pointwise device map |
| src/CodeGenCuda.fs | `emitJoin/leavesOf` | 4 | 3 | spine -- splits an IRFusion tree into legs; default [other] = "one leg", safe because emitJoin checks the leg count against the fold kernels and resolveArray fails any leg that is not a pointwise device map |
| src/CodeGenCuda.fs | `emitJoin/operandIds` | 8 | 3 | spine -- names the deferred producers a join leg reads in its OPERAND slot (one level, by design); default [] = "nothing to share", safe because emitJoin then renders the producer inline per leg (pure pointwise kernel: same value, no share local) |
| src/CodeGenCuda.fs | `bindLet` | 42 | 3 | evaluator -- binds a device kernel-local let by its type (join tuple, one-leg fold, pointwise array, device scalar); non-scalar types fail via fail, and the scalar arm renders through renderScalar, which refuses unknown nodes |
| src/CodeGenCuda.fs | `resolveArray` | 19 | 3 | whitelist -- admits a forwarded capture, a let chain, compute, and a rank-0 single-axis object_for / co-iterated map; default None = "not a device array", safe because bindLet, emitJoin and pointwise then fail the device body |
| src/CodeGenCuda.fs | `walk` | 5 | 3 | spine -- follows the kernel body's let chain through bindLet; default renderScalar tail = "the body's scalar value", safe because renderScalar is the device evaluator (it refuses unlisted nodes through err) |
| src/CodeGenCuda.fs | `coIterationGuardLines/valuesInScope` | 4 | 2 | generic descent |
| src/CodeGenCuda.fs | `materializeApplyOperands/valuesInScope` | 4 | 2 | generic descent |
| src/CodeGenExpr.fs | `callArm` | 8 | 3 | spine -- the arms of the choice under its ifs and matches; default false = "an arm that makes nothing" |
| src/CodeGenExpr.fs | `off` | 9 | 3 | spine -- the subscripts and members selected on the way down to the call; default None = "read off no call", safe because the operand's text then stays as it is |
| src/CodeGenExpr.fs | `kernelOwnedLetIn/walk` | 43 | 2 | generic descent |
| src/CodeGenExpr.fs | `keepAssignedChoice/holder` | 5 | 3 | spine -- a member down to the name that holds it; default None = "no name this function knows", safe because the calls then keep their arrays as before |
| src/CodeGenExpr.fs | `blockReleases/rooted` | 5 | 3 | spine -- a view, member or field down to the name it is of; default false = "not a part of the storage", safe because the read is then judged as it was written, which only declines more |
| src/CodeGenExpr.fs | `blockReleases/copied` | 10 | 2 | generic descent |
| src/CodeGenExpr.fs | `ownedCallFreeWith/frees` | 6 | 3 | spine -- the calls freshCallChoice admitted; default [] = "no call", which it admits none of |
| src/CodeGenExpr.fs | `private/off` | 6 | 3 | spine -- the members selected on the way down to the call; default None = "read off no call", safe because the text stays as it is |
| src/CodeGenExpr.fs | `withBlockTails/chain` | 6 | 3 | spine -- the lets of a block whose own blocks end where it ends, through the respellings the renderers make; default [] = "the chain's value", whose lets end before the block does and are not listed (their arrays stay unfreed) |
| src/CodeGenExpr.fs | `orderFreeComponent` | 14 | 2 | generic descent |
| src/CodeGenExpr.fs | `exprToCppNode` | 383 | 2 | generic descent |
| src/CodeGenExpr.fs | `renderAppExpr` | 96 | 2 | exhaustive (no default arm) |
| src/CodeGenExpr.fs | `renderProdSumExpr/isParam` | 4 | 2 | generic descent |
| src/CodeGenExpr.fs | `renderFullTabulatedAccess` | 53 | 2 | exhaustive (no default arm) |
| src/CodeGenExpr.fs | `renderIndexExpr` | 396 | 2 | exhaustive (no default arm) |
| src/CodeGenExpr.fs | `renderMatchExpr/plainRead` | 6 | 3 | whitelist -- names, literals and their members, tuples of them; default false = "bound to a local first", which is always right |
| src/CodeGenExpr.fs | `renderReduceExpr` | 301 | 3 | evaluator -- renders an expression-position fold; the defaults pick the general IIFE path, "not a bare range", "dense operand", "guard needed", and a kernel that is neither callable nor a function value is refused (exprError) |
| src/CodeGenExpr.fs | `kernelLetCopy` | 61 | 3 | spine -- copies an assignable kernel-local let mut c = G of a supported stored array; the effect visitor flags every IRAssign, call (IRApp view covers IRAppAt) and callable reference; defaults keep the plain binding exactly where the interpreter aliases |
| src/CodeGenExpr.fs | `kernelLetCopy/elementOnly` | 13 | 2 | generic descent |
| src/CodeGenExpr.fs | `renderLetBlock` | 150 | 2 | exhaustive (no default arm) |
| src/CodeGenExpr.fs | `renderUnitStmts` | 97 | 2 | exhaustive (no default arm) |
| src/CodeGenExpr.fs | `renderExtentExpr` | 96 | 3 | evaluator -- renders extents(a, dim): gather bind, group length, static literal, run-time extents table, range extent; the defaults fall to the general table read, and a non-array operand is refused (exprError) |
| src/CodeGenExpr.fs | `renderExtentExpr/namesOnlyInScope` | 4 | 2 | generic descent |
| src/CodeGenExpr.fs | `materializeInlineForm` | 171 | 3 | evaluator -- materializes the inline array forms (mask, sort, linear algebra, range, uninit, small literals); default None = "not an inline form", safe because renderLetExpr / renderUnitStmts then render the ordinary auto __v = ... binding |
| src/CodeGenExpr.fs | `materializeSortForm` | 136 | 3 | evaluator -- emits sort(A, key) for a resolved one-parameter key, a key that is a function value (called as the value) or the identity-source / gather forms; an unresolved non-function key is refused (exprError), never sorted by a constant key |
| src/CodeGenExprSupport.fs | `domainMapKernelsIn/walk` | 9 | 2 | generic descent |
| src/CodeGenExprSupport.fs | `i64SplitReachOf/calls` | 5 | 2 | generic descent |
| src/CodeGenExprSupport.fs | `computeExtentsOnlyGroupBys/scan` | 8 | 2 | generic descent |
| src/CodeGenExprSupport.fs | `computeReboundVarIds/storeRoot` | 10 | 3 | spine -- follows an assignment target's chain (field, tuple projection, non-array subscript) to the binding it rebinds; default None = "rebinds no captured binding": the store lands in array cells a copied wrapper shares, or the root is an IRParam (no closure captures it by id), or the target is one renderAssignExpr refuses (LVOther), so a by-value capture never misses a write |
| src/CodeGenExprSupport.fs | `deepUnrollBody` | 9 | 3 | spine -- verbatim mirror of genFuncBodyWith's deepUnroll over the IRLet chain; default ([], expr) = "end of the chain", safe because the escape analysis must see exactly the statement list codegen emits, and it does |
| src/CodeGenExprSupport.fs | `arrayStageParts/go` | 5 | 3 | spine -- the stages of a `<$>`, through compute; default = the form they stand on, which each asker names |
| src/CodeGenExprSupport.fs | `isPlainCallArm/plain` | 7 | 3 | whitelist -- one argument: names, literals, scalar arithmetic and calls; default false = "needs statements", safe because the choice is then not proved and the caller frees nothing |
| src/CodeGenExprSupport.fs | `copiedChoiceArms` | 13 | 3 | whitelist -- the arms of a returned choice; default None = "an arm that is neither a name nor a plain call", safe because no copy is made and the caller then frees nothing |
| src/CodeGenExprSupport.fs | `raggedPoolProof/ownedCall` | 4 | 3 | whitelist -- a call, judged by its callee; default false = "storage of another origin", as `tail` |
| src/CodeGenExprSupport.fs | `raggedPoolProof/tail` | 30 | 3 | whitelist -- a returned literal, elementwise map, stage or pipeline, a name bound to one, a forwarding call or a choice of those; default false = "storage of another origin", safe because the caller then frees nothing (a leak) |
| src/CodeGenExprSupport.fs | `keepChosenCalls/arm` | 11 | 3 | spine -- the arms of ifs, matches, blocks and literals down to the calls; default e = "no call that makes an array", left as it is |
| src/CodeGenExprSupport.fs | `rowValueIsFresh` | 7 | 3 | spine -- lets and if arms down to the body's value; default false = "not proved fresh", safe because the row is then copied and not freed (a leak, never a free of shared storage) |
| src/CodeGenExprSupport.fs | `branchingReturnMaterializes` | 6 | 3 | spine -- follows the return spine (if / match arms, let tails); default isNonExpressionNode leaf = "this leaf's own verdict", safe because genFuncBodyScoped only uses true to refuse early with an accurate message, false keeps the general return path |
| src/CodeGenExprSupport.fs | `carrierCallees/go` | 7 | 3 | whitelist -- a call, or the arms of an `if` or a match that are calls; default None = "storage of another origin", safe because nothing is then freed |
| src/CodeGenExprSupport.fs | `evalDepIdxExtent` | 17 | 3 | evaluator -- statically evaluates a DepIdx inner-extent formula (int literal, the outer var, + - * / %, negation); default None = "not static", safe because the _lens table builder then refuses the literal |
| src/CodeGenExprSupport.fs | `returnedMembers/within` | 6 | 3 | spine -- the members of nested tuple and struct literals; default = one member, whatever it is |
| src/CodeGenExprSupport.fs | `returnedMemberPath` | 6 | 3 | spine -- projections and fields down to a name; default None = "no part of the carrier", which the caller judges as an ordinary expression |
| src/CodeGenExprSupport.fs | `computeFixedTableReturns/fixedTable` | 16 | 3 | whitelist -- a literal, a map, a name bound to one, or a tail call; default false = "a table of another origin", safe because the return then settles it |
| src/CodeGenExprSupport.fs | `settledChoiceTables/tables` | 10 | 3 | spine -- the calls that are arms, under ifs and matches; default [] = "makes no array", a name, a row or a member |
| src/CodeGenExprSupport.fs | `settledChoiceTables/select` | 7 | 3 | evaluator -- the same arms, each rendered in its place; default = the arm as written |
| src/CodeGenExprSupport.fs | `handingBackParts/rootOf` | 5 | 3 | spine -- members down to the name they are read off; default None = "no name" |
| src/CodeGenExprSupport.fs | `handingBackParts/parts` | 28 | 3 | whitelist -- a call, the arms of a choice, the names and rows an arm may be; default None = "storage nobody can compare with", safe because the holder then frees nothing (a leak) |
| src/CodeGenExprSupport.fs | `freshCallChoice/arm` | 6 | 3 | whitelist -- the arms of a returned `if`; default false = "an arm that may name existing storage", safe because the caller then frees nothing |
| src/CodeGenExprSupport.fs | `freshChoiceText/callees` | 6 | 3 | spine -- the arms freshCallChoice admitted, nested ifs down to the calls |
| src/CodeGenExprSupport.fs | `rowValueOwnsTable` | 7 | 3 | spine -- the leaves rowValueIsFresh reads; a leaf that is no owned call brings none the caller frees |
| src/CodeGenExprSupport.fs | `flatTupleProjection/peel` | 4 | 3 | spine -- peels an IRTupleProj chain to its root; default (root, steps) = "the root", safe because flatTupleProjection answers Some only for an IRVar root in flatTupleIdsCell and otherwise the ordinary tuple-projection render runs |
| src/CodeGenExprSupport.fs | `domainMapKernelPure/ok` | 14 | 2 | generic descent |
| src/CodeGenExprSupport.fs | `cannotFail` | 7 | 3 | whitelist -- the listed scalar arithmetic; default false = "may fail, call or write", so the caller keeps the written form |
| src/CodeGenFusion.fs | `unrollLetChain` | 6 | 3 | spine -- unrolls an IRLet chain into statements; default ([], expr) = "end of the chain, the return expression", which every caller renders through the general path |
| src/CodeGenFusion.fs | `composeStageKernels/resolveDeferred` | 10 | 3 | spine -- chases an IRVar alias through DeferredComputations / ObjectLoopBindings; default e = "end of the alias chain", safe because stages then classifies the resolved node |
| src/CodeGenFusion.fs | `composeStageKernels/stages` | 8 | 3 | spine -- the stage kernels of an applied composition through IRComposeObj; default [other] = "this leaf is the stage kernel itself", as genComposeApply's stageKernelOf reads it, so its captures are forced or refused like any stage's |
| src/CodeGenFusion.fs | `genComposeApply/resolveDeferred` | 14 | 3 | spine -- chases an IRVar through DeferredComputations / ObjectLoopBindings; default e = "end of the alias chain", safe because genComposeApply matches IRComposeObj and otherwise takes its general fallback |
| src/CodeGenFusion.fs | `genParallelTree/collectLeaves` | 9 | 3 | spine -- splits a <&> / <&!> tree into leaves through deferred aliases; default [e] = "one leaf", safe because genParallelTree renders an unlisted leaf through genScalarBinding |
| src/CodeGenFusion.fs | `collectFusionLeaves` | 4 | 3 | spine -- splits an IRFusion tree into leaves; default [expr] = "one leaf", safe because genFusionTree falls back to genParallelTree unless every leaf is an IRApplyCombinator |
| src/CodeGenFusion.fs | `buildPairTree` | 10 | 2 | exhaustive (no default arm) |
| src/CodeGenFusion.fs | `isDeferredWrapperOperand/go` | 10 | 3 | spine -- follows deferred aliases to a named choice / fallback / guard / map; default false = "not a named wrapper": a non-IRVar operand is folded where it stands and a name bound to anything else is a stored array |
| src/CodeGenFusion.fs | `isDeferredWrapperOperand/overStoredArray` | 9 | 3 | spine -- the computation under a stack of stages; default = "an array the stage reads by name" when it is one, else false: the fold resolves a map itself |
| src/CodeGenFusion.fs | `collectDeferredPositionalReads/walk` | 91 | 2 | generic descent |
| src/CodeGenFusion.fs | `visitStatementSpine` | 17 | 2 | generic descent |
| src/CodeGenFusion.fs | `rewriteByNameOperands/f` | 21 | 2 | generic descent |
| src/CodeGenFusion.fs | `forcedAliasClosure/go` | 11 | 3 | spine -- closes forced ids over DeferredAliasOf and deferred IRVar aliases; default acc = "end of the alias chain", safe because the closure only grows the excluded set namedComputeSlotOf consults |
| src/CodeGenLibrary.fs | `moduleValueRefusal/writtenIn` | 29 | 3 | channel -- every node of a function, through iterIRExpr, and the functions it reaches by a module value's name; default () = "this node writes nothing", safe because it only words a refusal already decided |
| src/CodeGenLibrary.fs | `moduleValueRefusal/root` | 6 | 3 | spine -- the root name of a place, through its subscripts, views and lets; default None = "no name to report", safe because it only words a refusal already decided |
| src/CodeGenLoopNest.fs | `makesCallArguments` | 11 | 2 | exhaustive (no default arm) |
| src/CodeGenLoopNest.fs | `statementArmsOf/go` | 40 | 2 | generic descent |
| src/CodeGenLoopNest.fs | `kernelBodyContainsInnerLoop` | 9 | 2 | generic descent |
| src/CodeGenLoopNest.fs | `readsAtUnitStride` | 41 | 2 | generic descent |
| src/CodeGenLoopNest.fs | `readsAtUnitStride/readsAnArray` | 4 | 2 | generic descent |
| src/CodeGenLoopNest.fs | `traversesAnArray` | 13 | 2 | generic descent |
| src/CodeGenLoopNest.fs | `independentCells/pure'` | 15 | 3 | whitelist -- pure scalar arithmetic over plain rank-1 reads; default false = "not independent", safe because the loop then keeps its ordinary form |
| src/CodeGenLoopNest.fs | `withoutLiteralDivisions` | 6 | 2 | generic descent |
| src/CodeGenLoopNest.fs | `calleesCannotFail/calls` | 4 | 2 | generic descent |
| src/CodeGenLoopNest.fs | `nanReachesOutput` | 15 | 2 | generic descent |
| src/CodeGenLoopNest.fs | `handsOn` | 7 | 3 | whitelist -- as nanReachesOutput; default false = "may lose it" |
| src/CodeGenLoopNest.fs | `flattenAssocOp` | 5 | 3 | spine -- flattens a chain of ONE commutative-associative op at one mode into operands; default [expr] = "an operand, not this op", safe because each operand is rendered whole by the caller |
| src/CodeGenLoopNest.fs | `canonicalKey/norm` | 33 | 2 | generic descent |
| src/CodeGenLoopNest.fs | `arrayLitScalarLeaves` | 17 | 3 | whitelist -- the scalar leaves of a rectangular array literal; default = type test: array / tuple / unit leaf -> None ("not a scalar cell"), safe because the row-write emitter then keeps the generic copy path; a scalar leaf is one cell |
| src/CodeGenLoopNest.fs | `certifyRank1WindowReads/body` | 29 | 3 | whitelist -- certifies a streamed segment's kernel body (literals, scalar vars / params, elementwise ops, if, let, certified halo reads, capture-free scalar callees); default false = "uncertified", safe because the caller then refuses the segment form |
| src/CodeGenLoopNest.fs | `tryCertifyRank2BandPeels/body` | 27 | 3 | whitelist -- certifies a Float64 zip kernel body (float literals, params, locals, + - * /, negation, let, flagged Float64 callees); default false = "uncertified", safe because require then refuses the form |
| src/CodeGenLoopNest.fs | `mixedRowOwnership/pair` | 21 | 3 | spine -- preserves lets and if arms and pairs their return leaves with a proof; default false ownership keeps unknown forms borrowed, so nestRowWriteLines never frees an unproved leaf |
| src/CodeGenLoopNest.fs | `nestRowWriteLines/named` | 8 | 3 | whitelist -- the tail of a kernel block; default false = "may be a new array", safe because the row is then written as before |
| src/CodeGenLoopNest.fs | `nestRowWriteLines/renderLetPrefix` | 12 | 3 | spine -- renders the let prefix of a literal-row kernel body as scoped locals; default (nm, acc) = "end of the prefix", safe because literalTailOf proved the tail is the array literal whose leaves are stored next |
| src/CodeGenLoopNest.fs | `tryGenRowFoldJamNest/collect` | 5 | 2 | generic descent |
| src/CodeGenLoopNest.fs | `tryGenColumnFoldNest/total` | 9 | 3 | whitelist -- arithmetic on literals, names and stored cells named by names; default false = "may call, write, fail or read a waiting map", so the nest stays as written |
| src/CodeGenLoopNest.fs | `extractLiteralValues` | 12 | 3 | whitelist -- the scalar literal leaves of an array literal, row-major; default [] = "not a literal leaf", safe because every caller compares the count with the expected cell count and takes the per-element exprToCpp path or refuses (ragged, DepIdx) |
| src/CodeGenLoopNest.fs | `computeArrayDims` | 8 | 3 | spine -- follows the first element of each bracket level; default [] = "no further bracket level", safe because the rectangular literal path fills the missing inner extents from the type or refuses loudly |
| src/CodeGenLoopNest.fs | `allSubExprs` | 3 | 2 | generic descent |
| src/CodeGenLoopNest.fs | `returnedArms` | 6 | 3 | spine -- the arms of a returned select; default = the value itself, one arm |
| src/CodeGenLoopNest.fs | `joinMakesItsArrays/leaves` | 4 | 3 | spine -- the leaves of a join; default = one leaf, judged by `makes` |
| src/CodeGenLoopNest.fs | `joinMakesItsArrays/makes` | 6 | 3 | whitelist -- the maps a join runs; default false = "storage of another origin", safe because no caller then frees it |
| src/CodeGenLoopNest.fs | `memberOrigin/selects` | 12 | 2 | exhaustive (no default arm) |
| src/CodeGenLoopNest.fs | `memberPathOf/go` | 6 | 3 | spine -- projections and fields down to a name; default None = "no part of the carrier", which the caller judges as an ordinary expression |
| src/CodeGenLoopNest.fs | `memberSelected/root` | 5 | 3 | spine -- projections and fields down to a name; default None = "no member of a name", which its readers judge as storage of another origin |
| src/CodeGenLoopNest.fs | `letValuesIn` | 4 | 2 | generic descent |
| src/CodeGenLoopNest.fs | `placeReturnedCarriers/waiting` | 23 | 3 | whitelist -- names, projections, tuples and maps; default None = "not followed", safe because the return is then left to the emitter |
| src/CodeGenLoopNest.fs | `placeReturnedCarriers/computed` | 8 | 2 | exhaustive (no default arm) |
| src/CodeGenLoopNest.fs | `placeReturnedCarriers/root` | 4 | 3 | spine -- a let that names another let; default id = "the let with the value", safe because the return is rewritten only when that value is a literal or a join |
| src/CodeGenLoopNest.fs | `placeReturnedCarriers/leaves` | 4 | 3 | spine -- the leaves of a join; default = one leaf |
| src/CodeGenLoopNest.fs | `placeReturnedCarriers/returnOk` | 6 | 3 | spine -- the literals of the return; default = membersOnly, the rule of every other expression |
| src/CodeGenLoopNest.fs | `placeReturnedCarriers/storedByMembers` | 6 | 3 | spine -- the literals of the return; default = a member as it is |
| src/CodeGenLoopNest.fs | `placeReturnedCarriers/membersOnly` | 7 | 2 | generic descent |
| src/CodeGenLoopNest.fs | `placeReturnedCarriers/go` | 16 | 2 | generic descent |
| src/CodeGenLoopNest.fs | `closedFramesOf/root` | 5 | 3 | spine -- an assignment's target down to the name it re-points; default None = "a store into cells, no name", safe because such a store keeps a reference and the maker is not closed |
| src/CodeGenLoopNest.fs | `computeClosureFrames/walk` | 15 | 2 | generic descent |
| src/CodeGenLoopNest.fs | `originsInCall/origins` | 38 | 3 | whitelist -- a value the call made, a name of one, a parameter or a row of one, an arm, a block ending in one, or what a call returns of it; default = `owns`, whose "no" keeps the array out of the caller's hands (a leak) |
| src/CodeGenLoopNest.fs | `originsInCall/partOf` | 14 | 3 | whitelist -- the literals, names, members, arms and calls a carrier may come from; default None = "storage of another origin", which the caller then never frees |
| src/CodeGenLoopNest.fs | `originsInCall/offCall` | 6 | 3 | spine -- projections and fields down to the call; default None = "off no call", safe because the array's origin is then not known |
| src/CodeGenLoopNest.fs | `computeFreshReturnFacts/members` | 30 | 3 | whitelist -- the literal each arm makes, a name for one, or what a call returned; default None = "storage of another origin", safe because the caller then frees nothing |
| src/CodeGenLoopNest.fs | `computeFreshReturnFacts/value` | 56 | 3 | whitelist -- the values a returned array may be: arms, names, calls, rows of a parameter; default None = "storage of another origin", safe because the caller then frees nothing |
| src/CodeGenLoopNest.fs | `occursOutsideBlessedPositions` | 40 | 2 | generic descent |
| src/CodeGenLoopNest.fs | `computeCopiedBuffers/walk` | 14 | 2 | generic descent |
| src/CodeGenLoopNest.fs | `computeOwnedMoveAssigns/walk` | 22 | 2 | generic descent |
| src/CodeGenLoopNest.fs | `computeOwnedMoveAssigns/at` | 5 | 3 | spine -- the comparisons between a value's let and its assignment; default = "not that shape", safe because every reference then counts and the move declines |
| src/CodeGenLoopNest.fs | `computeOwnedMoveAssigns/ownsDensePool` | 9 | 3 | whitelist -- admits values that own a fresh dense pool (computed map, literal, FreshPool call, through a let prefix); default false = "not an owner", safe because the owned-move plan then declines and keeps the pointer move (leak, gap G92) |
| src/CodeGenLoopNest.fs | `computeOwnedMoveAssigns/chain` | 4 | 3 | spine -- follows rid's own let chain looking for the unconditional move tid = rid; default isMove e = "the tail is or is not the move", safe because false makes movedDirectly decline the owned move |
| src/CodeGenLoopNest.fs | `computeOwnedMoveAssigns/untouched` | 6 | 3 | spine -- rid's own let chain up to the move; default false = "no move here", safe because the move is then declined |
| src/CodeGenLoopNest.fs | `computeOwnedMoveAssigns/go#1` | 26 | 2 | generic descent |
| src/CodeGenLoopNest.fs | `computeOwnedMoveAssigns/insideFresh` | 10 | 2 | generic descent |
| src/CodeGenLoopNest.fs | `computeOwnedMoveAssigns/go#2` | 101 | 2 | generic descent |
| src/CodeGenLoopNest.fs | `computeOwnedMoveAssigns/value` | 5 | 3 | spine -- the let chain in front of the value; the default is its tail, proved a materialized fresh array by the guard above |
| src/CodeGenLoopNest.fs | `computeOwnedMoveAssigns/arms` | 14 | 3 | spine -- the arms under ifs and matches; default = the walk every other expression gets |
| src/CodeGenLoopNest.fs | `computeOwnedMoveAssigns/goTail` | 20 | 3 | spine -- follows a home's let-chain tail to spare the target's own final value; default go e = the full aliasing walk (ExprShape descent), so nothing is skipped |
| src/CodeGenLoopNest.fs | `nameReturnedNumbers/members` | 5 | 3 | whitelist -- the members of nested tuple, struct and array literals; default [ e ] = "one member", which moves only when it is a number or a call that makes its array |
| src/CodeGenLoopNest.fs | `nameReturnedNumbers/name` | 10 | 3 | rule -- the same members as `members`, in the same order; default = the member itself, or the name of its let |
| src/CodeGenLoopNest.fs | `computeScopeEscapes/forcedKernels` | 12 | 3 | whitelist -- the kernels a forced computation runs; default [] = "no slot", safe because an unnamed occurrence stays in the scope's escape seeds (no free: a leak, never a dangle) |
| src/CodeGenLoopNest.fs | `computeScopeEscapes/objectParts` | 6 | 3 | whitelist -- objects, compositions and names; default [] = "no slot", safe because an unnamed occurrence stays seeded (no free) |
| src/CodeGenLoopNest.fs | `computeScopeEscapes/slotsOf` | 20 | 2 | generic descent |
| src/CodeGenLoopNest.fs | `computeScopeEscapes/callSlots` | 6 | 3 | whitelist -- one array call and its arguments; default [] = "no slot", safe because an unnamed occurrence stays seeded (no free) |
| src/CodeGenLoopNest.fs | `computeScopeEscapes/letSlots` | 22 | 3 | whitelist -- the slots of a let's value: members and elements, scalar expressions, folds, sorts, masks and forced computations with a plain result; default [] = "no slot", safe because an unnamed occurrence stays seeded (no free) |
| src/CodeGenLoopNest.fs | `computeScopeEscapes/stmtSlots` | 12 | 2 | generic descent |
| src/CodeGenLoopNest.fs | `literalsLeavingScope/carried` | 12 | 2 | generic descent |
| src/CodeGenLoopNest.fs | `hoistCallArgs/stays` | 8 | 3 | whitelist -- literals, names nothing rebinds, scalar arithmetic over them; default false = "may read what a later operand writes", safe because it is then bound where it stands, or nothing moves |
| src/CodeGenLoopNest.fs | `hoistCallArgs/store` | 10 | 3 | rule -- one scalar store; default ([], e) = "another statement, or a store that must stay whole", safe because it is emitted as written (a leak) |
| src/CodeGenLoopNest.fs | `hoistCallArgs/storedBlock` | 8 | 3 | spine -- the let chain of a stored block; default = the value it ends in, handed to `go` |
| src/CodeGenLoopNest.fs | `hoistCallArgs/statement` | 5 | 2 | exhaustive (no default arm) |
| src/CodeGenLoopNest.fs | `hoistCallArgs/block` | 9 | 2 | exhaustive (no default arm) |
| src/CodeGenLoopNest.fs | `holdHere/names` | 6 | 3 | spine -- the names a returned literal is made of; default [] = "a value with no let of its own" |
| src/CodeGenLoopNest.fs | `genArrayLiteral/walkLeaves#1` | 5 | 3 | spine -- follows a compact array literal's bracket nesting; default [(path, leaf)] = "a leaf here", safe because the compact path refuses any leaf whose path length is not the rank |
| src/CodeGenLoopNest.fs | `genArrayLiteral/walkLeaves#2` | 7 | 3 | spine -- follows a rectangular literal's bracket nesting; default [(path, leaf)] = "a leaf here", safe because the per-element path renders a full-depth leaf via exprToCpp and deep-copies a shallower array-valued leaf |
| src/CodeGenLoopNest.fs | `genScalarBindingWith/producesWrapperOf` | 54 | 3 | evaluator -- decides whether a let's C++ declaration is the Array wrapper (names, calls, set ops, fields, projections, agreeing selects); default false = the raw promote<>::type declaration of every other producer, and site-3 pool registration requires true, so an unlisted value is never registered for a free |
| src/CodeGenLoopNest.fs | `genScalarBindingWith/armIsWrapper` | 8 | 2 | exhaustive (no default arm) |
| src/CodeGenReturns.fs | `namedCall/root` | 6 | 3 | spine -- the members down to the call; default None = "read off no call" |
| src/CodeGenReturns.fs | `outlineArm/own` | 5 | 3 | spine -- a target down to the name it is stored through; default false = "another place" |
| src/CodeGenReturns.fs | `rewriteReturn/isViewOfOwn` | 9 | 3 | spine -- second names and views down to the array; default false = "an array of its own, or storage of another origin", which the proofs judge |
| src/CodeGenReturns.fs | `rewriteReturn/isForeign` | 6 | 3 | spine -- names, members and rows down to where the storage comes from; default false = "made here", which the proofs judge |
| src/CodeGenReturns.fs | `rewriteReturn/go` | 12 | 3 | spine -- the arms of the choice under its ifs and matches; default = one arm |
| src/CodeGenReturns.fs | `rewriteReturn/bad` | 8 | 3 | spine -- the arms of the choice under its ifs and matches; default true = "an arm to settle" |
| src/CodeGenReturns.fs | `rewriteReturn/memberOfCall` | 6 | 3 | spine -- the selections down to the call selectsCall found; default = its name |
| src/CodeGenReturns.fs | `rewriteReturn/selectsCall` | 5 | 3 | spine -- the selections down to a call; default false = "a member of no call", which stays as it is written |
| src/CodeGenReturns.fs | `rewriteReturn/carrier` | 26 | 3 | rule -- one tuple or struct of the return; default = the value as it is, safe because the proofs then judge it as written |
| src/CodeGenReturns.fs | `settleHeldArms/bringsOwn` | 10 | 3 | spine -- a block to its value; default false = "a value of another kind", left where it stands |
| src/CodeGenReturns.fs | `settleHeldArms/isPatternName` | 5 | 3 | spine -- a name, a row or a member down to its root; default false = "no name a pattern binds" |
| src/CodeGenReturns.fs | `settleHeldArms/armsToSettle` | 5 | 3 | spine -- the arms of a choice under its ifs and matches; default = one arm |
| src/CodeGenReturns.fs | `settleHeldArms/makes` | 6 | 3 | spine -- the arms of a choice; default false = "makes no array of its own" |
| src/CodeGenReturns.fs | `settleHeldArms/namesOfPatterns` | 5 | 3 | spine -- the same arms with what their patterns bind; default = a name bound there, or not |
| src/CodeGenReturns.fs | `settleHeldArms/go` | 6 | 3 | spine -- the same arms, each settled where it can be; default = the arm as written |
| src/CodeGenState.fs | `isUnitValue` | 14 | 3 | spine -- follows a let chain to its tail; default isUnitExpr expr = the tail's own unit verdict, so no node is skipped |
| src/CodeGenState.fs | `isUnitValue/statementArm` | 6 | 3 | spine -- the arms of nested ifs and matches to their tails; default isUnitExpr / isUnitCall = the tail's own verdict |
| src/CodeGenState.fs | `expandStage/go` | 8 | 3 | spine -- expands a <$> stage through compositions and StageCompositions bindings; default [w] = "one callable stage", safe because the kernel slot then resolves it as a callable (an unresolvable one is refused there) |
| src/ComputationReplay.fs | `pointReads/compareBody` | 13 | 3 | whitelist -- compare the two arithmetic kernels in lockstep. |
| src/CostModel.fs | `extentPoly` | 22 | 3 | whitelist -- spells an extent over literals, scalar names, size vars, extent reads and + - *; default Error = "not spellable", safe because cellsOf/mapCells fail and recompute/streaming then decline, elision lines say `cost: not priced` |
| src/CostModel.fs | `exprOps` | 53 | 3 | whitelist -- prices real scalar ops (lit/var/binop/unop/fma/if/let/resolved call); default Error = "not priced", safe because kernelOps/mapPerCell fail and OptimizeRecompute.processSpine / OptimizeStreaming.planStreamMaskReplay then decline |
| src/CostModel.fs | `mapPerCell` | 21 | 3 | whitelist -- prices map operands: stored name, range, nested (computed) apply; default Error = "operand not priced", safe because OptimizeRecompute.processSpine declines and the elision cost lines print `cost: not priced` (legality is separate) |
| src/EarlyPoolRelease.fs | `scalar/go` | 6 | 3 | whitelist -- admits float literals, known Float64 snapshots and + - * over them; default false = "not closed scalar", safe because kernel and the observation arm of rewrite then `require` fails and no schedule is made |
| src/EarlyPoolRelease.fs | `exprReads` | 23 | 2 | generic descent |
| src/EarlyPoolRelease.fs | `scheduleModule/spine` | 4 | 3 | spine -- follows the body's IRLet chain to its tail; default ([], tail) = "end of chain", safe because rewrite admits only `(pool, compute map) :: obs, compute map` and leaves anything else unscheduled |
| src/EarlyPoolRelease.fs | `scheduleModule/directCallsOnly` | 5 | 2 | generic descent |
| src/EmitLlvm.fs | `computeModuleFacts/made` | 19 | 3 | whitelist -- names, rows, calls and the arms of an `if`; default None = "not followed", safe because the return is then not claimed |
| src/EmitLlvm.fs | `computeModuleFacts/tupleMade` | 9 | 3 | spine -- the selections and names down to the value that made the tuple; default None = "not followed", safe because the return is then not claimed |
| src/EmitLlvm.fs | `computeModuleFacts/choosesPools` | 14 | 3 | whitelist -- the arms of a returned choice, a name of one among them; default false = "not a pool this lane can compare", safe because the return is then not claimed (a leak) |
| src/EmitLlvm.fs | `collectPositionalReadsLl/walk` | 59 | 2 | generic descent |
| src/EmitLlvm.fs | `visitUnconditional/go` | 22 | 3 | whitelist -- descends only through positions every evaluation of the statement reaches; default () = "a conditional or opaque position, not visited", safe because each caller keeps its fail-closed answer for an unvisited node (emitCall's G57 decline, bindNamed's block-alias decline) |
| src/EmitLlvm.fs | `setSpine/go` | 6 | 3 | spine -- follows a statement's IRLet value/body chain and IRSequence members; default () = "end of the spine", safe because spineStatement / callArgsNeedOrder then treat an off-spine node as no positional statement: its call takes the ordinary path, and the G57 hazard is refused in a conditional position (emitCall) |
| src/EmitLlvm.fs | `setSpine/isWrapper` | 8 | finding | K10b-F7 |
| src/EmitLlvm.fs | `setSpine/unroll` | 4 | 3 | spine -- follows a let chain to its tail, collecting the let values; default (lets, fin) = "the chain's final value", safe because setSpine then takes the tuple-tail form only for IRTuple and the whole-value walk otherwise |
| src/EmitLlvm.fs | `setSpine/registerValue` | 7 | 3 | spine -- follows nested let chains among a block's let values; default register = "a statement value", safe because every non-chain value is registered whole, as before |
| src/EmitLlvm.fs | `callArgsNeedOrder/isWrapper` | 8 | finding | K10b-F7 |
| src/EmitLlvm.fs | `boundAdmitted` | 27 | 3 | whitelist -- admits the nodes of a bound that may be evaluated once at the range's place; default false = "not admitted", safe because rangeBoundOp then refuses by name and the C++ lane takes the program |
| src/EmitLlvm.fs | `emitRaw` | 532 | 3 | evaluator -- emits the scalar value of each listed IR node; final default refuses "the IR node <case> in value position -- no arm in the llvm lane" (the program falls back to the C++ lane); inner defaults are per-arm refusals or the non-member-table path |
| src/EmitLlvm.fs | `emitForRange/lastStmt` | 5 | 3 | spine -- follows a cell loop body's let chain to its last unit-valued statement; default None = "not the planned store", safe because emitForRange then declines the cell-epilogue chain (records the decline) |
| src/EmitLlvm.fs | `emitProdSum` | 79 | 3 | whitelist -- marks the deferred module inputs of an inline-map operand (or the lift's let of one); default () = "not an inline map, nothing to mark", safe because every operand is then consumed by consumeArrOperandAllTotal as before |
| src/EmitLlvm.fs | `emitBinOp` | 209 | 2 | exhaustive (no default arm) |
| src/EmitLlvm.fs | `emitCallOf` | 292 | 2 | exhaustive (no default arm) |
| src/EmitLlvm.fs | `blockLetStatement` | 22 | 3 | whitelist -- forces the IRVar entries of a let's force list; default () = "not a module name, nothing to force", safe because the list holds only the IRVar nodes collectPositionalReadsLl and stepAliasSources record (setSpine) |
| src/EmitLlvm.fs | `forceComputeOperandsAtTop` | 22 | 3 | rule -- only a `\|> compute` value forces its deferred array operands here; the default does nothing, safe because every other value is read where it stands (the lane's behaviour before this rule) and the function descends into nothing itself |
| src/EmitLlvm.fs | `forceComputeOperandsAtTop/resolve` | 9 | finding | K10b-F14 |
| src/EmitLlvm.fs | `bindLetInValue` | 41 | 2 | generic descent |
| src/EmitLlvm.fs | `bindNamed` | 246 | finding | K10b-F8 |
| src/EmitLlvm.fs | `bindNamed/deferredFormOf` | 7 | 3 | whitelist -- admits the forms whose binding builds a producer and evaluates nothing; default false = "binding evaluates", safe because bindNamed then classifies with BuildingDeferred off, the general eager path that forces captures |
| src/EmitLlvm.fs | `tryBindFlatEpilogueProducer` | 122 | 2 | exhaustive (no default arm) |
| src/EmitLlvm.fs | `emitHotRowConsumer` | 33 | 3 | whitelist -- the guard mark of the fold's seed; default s = "an unguarded seed", emitted as before |
| src/EmitLlvm.fs | `classifyValue` | 34 | 2 | exhaustive (no default arm) |
| src/EmitLlvm.fs | `choiceSideCannotFail` | 14 | 3 | whitelist -- admits stored names, ranges, total deferred names and audited maps; default false = "may fail", safe because the choice then computes its sides whole, or refuses |
| src/EmitLlvm.fs | `emitArr` | 530 | 3 | evaluator -- emits the array value of each listed IR node; final default refuses "the IR node <case> in array position -- no arm in the llvm lane"; inner defaults are per-arm refusals |
| src/EmitLlvm.fs | `emitArr/resolve` | 7 | 3 | spine -- follows a name through the module's binding values; default expr = "not a name to follow", safe because stage / the composition match then refuse anything but IRObjectFor / IRComposeObj |
| src/EmitLlvm.fs | `emitArrayLit/flatten` | 5 | 3 | spine -- flattens nested IRArrayLit rows into cells; default [ other ] = "one cell", safe because emitArrayLit refuses a cell count that differs from the shape and emitExpr refuses an array-valued cell |
| src/EmitLlvm.fs | `consumeArrOperand` | 47 | 2 | exhaustive (no default arm) |
| src/EmitLlvm.fs | `consumePrereqs` | 8 | 3 | spine -- tests the operand head for a block-local deferred let name; default () = "no local let at the head", safe because consumeArrOperand / materializeExpr then emit the operand through emitArr's general path |
| src/EmitLlvm.fs | `tupleNeedsMemberOrderLl/mayFail` | 17 | 3 | whitelist -- admits literals, params, stored names, total arithmetic, casts, projections, tuples, ifs as unable to fail; default true = "may fail", safe because tupleNeedsMemberOrderLl then member-orders the tuple |
| src/EmitLlvm.fs | `consumeArrOperandAllTotal` | 6 | 2 | exhaustive (no default arm) |
| src/EmitLlvm.fs | `consumeArrOperandAnyOrderTotal` | 31 | 2 | exhaustive (no default arm) |
| src/EmitLlvm.fs | `mustReadSlots` | 28 | 3 | whitelist -- collects the module maps a body reads in every execution; default Set.empty = "conditional or unknown, nothing is must-execute there", safe because a read it misses keeps the flagged lazy read (the fill is only ever hoisted for a read in this set) |
| src/EmitLlvm.fs | `materializeExpr` | 189 | 3 | evaluator -- forces a value to a pool, with the hoist / slot-upgrade rules for a module name; defaults (non-IRVar) = "no slot to upgrade, no prior producer", the general materialize (emitArr) path that is correct for every other node |
| src/EmitLlvm.fs | `recordProducerDeps` | 22 | 2 | generic descent |
| src/EmitLlvm.fs | `forceCopyInputs` | 64 | finding | K10b-F10 |
| src/EmitLlvm.fs | `forceCopyInputs/root` | 8 | 3 | spine -- follows a top-level alias chain sharing the same producer slot; default x = "chain root", safe because forceCopyInputs then marks that root's children (the map's inputs), the conservative force |
| src/EmitLlvm.fs | `forceCopyInputs/membersOf` | 5 | finding | K10b-F10 |
| src/EmitLlvm.fs | `forcePrivatePrereqs` | 19 | finding | K10b-F11 |
| src/EmitLlvm.fs | `markNamedInWith/walk` | 91 | 2 | generic descent |
| src/EmitLlvm.fs | `applyRuntimeRanges` | 126 | 3 | evaluator -- reads the operands of one map; default refuses "beside an operand that is not a stored array's name" |
| src/EmitLlvm.fs | `applyToArr` | 643 | finding | K10b-F11 |
| src/EmitLlvm.fs | `emitReduceCore` | 256 | 3 | evaluator -- emits a fold; defaults: the compaction plan not taken -> the general fold, an inline operand consumed by emitArr, accTy from the operand, the rank-1 nest; every other operand shape is refused by name |
| src/EmitLlvm.fs | `memoWalkPool` | 18 | 3 | whitelist -- takes the walk's source only as the NAME of a waiting map (an orbit plan's source is a name; its children are not reads of the slot); default None = "no slot serves this walk", safe because tryOrbitFold then reads a stored source or keeps the logical walk |
| src/EmitLlvm.fs | `tryOrbitFold` | 52 | 2 | exhaustive (no default arm) |
| src/EmitLlvm.fs | `forcePrivateOperandInputs/resolve` | 4 | 3 | spine -- follows a still-deferred module name to its value; default e = "not a deferred name", safe because leaves then treat it as one leaf, the same resolution as the C++ collectReduceDeferredCaptureIds.resolve |
| src/EmitLlvm.fs | `forcePrivateOperandInputs/leaves#1` | 4 | 3 | spine -- flattens the IRFusion tree after resolve; default [ other ] = "one leaf", safe because operandIds / leafKernels then consider only IRApplyCombinator leaves, as the C++ twin does |
| src/EmitLlvm.fs | `forcePrivateOperandInputs/onSpine` | 6 | 3 | spine -- is an id on the fold's IRVar/IRFusion leaf-walk spine; default false = "off the spine", safe because forcePrivateOperandInputs then treats the id as a private operand / forces its capture (the forcing outcome) |
| src/EmitLlvm.fs | `forcePrivateOperandInputs/isMapCapture` | 19 | finding | K10b-F12 |
| src/EmitLlvm.fs | `forcePrivateOperandInputs/tupleOf` | 4 | 3 | spine -- follows a tuple name through its module aliases; default v = "the parent's value", safe because isMapCapture then requires IRTuple (its own default is F8) |
| src/EmitLlvm.fs | `forcePrivateOperandInputs/go` | 6 | 3 | spine -- follows a deferred alias chain to a map root; default None = "not an alias of a map", safe because forcePrivateOperandInputs then keeps the id out of the private operands and the fold reads it fused, as the C++ alias entry (maps only) does |
| src/EmitLlvm.fs | `forcePrivateOperandInputs/namedLeaf` | 5 | 3 | spine -- is the id a NAMED leaf of the fold's IRFusion tree; default false = "an inline leaf names no id", true for every unlisted node, so the capture test falls to keptSpineRoot / onSpine |
| src/EmitLlvm.fs | `forcePrivateOperandInputs/provedTotalAt` | 19 | 3 | rule -- a deferred operand proved total through its deferred operands; default false = "not proved", safe because the operand is then pooled ahead of the seeds (the C++ order) |
| src/EmitLlvm.fs | `forcePrivateOperandInputs/leaves#2` | 5 | 3 | spine -- flattens the IRFusion tree through private module maps; default [ other ] = "one leaf", safe because leafKernels then take only IRApplyCombinator leaves' kernels |
| src/EmitLlvm.fs | `tryPickBySearch` | 66 | 3 | whitelist -- the one shape a search can take, a map kernel that writes its tuple in place; default None = "not a search", safe because the caller then emits the fold as it always did |
| src/EmitLlvm.fs | `emitReduceComputeCoreInner/resolveLeaf` | 8 | 3 | spine -- follows a deferred alias to an apply reading a pooled private operand; default None = "no rebuild", safe because operandIds chose exactly those IRVar inputs of resolved apply leaves, so an unlisted leaf reads its own producer |
| src/EmitLlvm.fs | `emitReduceComputeCoreInner/rebuild` | 4 | 3 | spine -- rebuilds the IRFusion tree with each leaf re-resolved; default defaultArg (resolveLeaf ..) e = "the leaf unchanged unless it reads a private pool" |
| src/EmitLlvm.fs | `emitReduceComputeBody/leaves` | 5 | 3 | spine -- flattens the IRFusion tree; default [ other ] = "one leg", safe because emitReduceComputeBody then emits each leg through emitArr and refuses mismatched legs |
| src/EmitLlvm.fs | `emitTupleParts` | 261 | 2 | exhaustive (no default arm) |
| src/EmitLlvm.fs | `emitTupleParts/leavesOf` | 13 | finding | K10b-F10 |
| src/EmitLlvm.fs | `emitTupleParts/leafIds` | 16 | 3 | spine -- follows a computed <&> / <&!> tree through named sub-trees and deferred aliases to its map leaves, named or inline, whose inputs it marks forced (the C++ treeLeafInputForces); default [] = a leaf that is no map (a stored name, a functor map, a wrapper), which the C++ twin does not force either |
| src/EmitLlvm.fs | `emitArrCall` | 10 | 3 | evaluator -- emits an array-returning call; default refuses "a non-call in array-call position" |
| src/EmitLlvm.fs | `returnPoolDestination/computedMap` | 5 | 3 | whitelist -- admits IRCompute (IRApplyCombinator ..) (through nested computes) as the return map; default None = "not a computed map", safe because returnPoolDestination then blocks the pool reuse (Error, the materialize path) |
| src/EmitLlvm.fs | `returnPoolDestination/closed` | 6 | 3 | whitelist -- admits Float64 literals, kernel params / captures and + - * / over them as closed arithmetic; default false = "not closed", safe because returnPoolDestination then blocks the donor reuse |
| src/EmitLlvm.fs | `emitFunctionBody/arms` | 27 | 3 | spine -- the lets of the body and the arms of the `if`s it ends in; default = the value of an arm, whose cells are copied out |
| src/EmitLlvm.fs | `emitFunctionBody/bindOriginal` | 6 | 3 | spine -- binds the certified body's let chain; default () = "end of the chain", safe because the certificate (SameCellReturn.certify) admits only a let chain ending in the certified tail, emitted next through applyToArr |
| src/EmitLlvm.fs | `emitFunctionBody/emitReturn` | 21 | 3 | spine -- binds a function body's let chain, then the tail; default (the tail arm) = returnPoolDestination's admission or the general materialize (emitArr) of the tail |
| src/EmitLlvm.fs | `choosesSmallResult/ends` | 5 | 3 | spine -- the lets of a body down to its value; default false = "no `if` at the end", safe because the function then keeps its own return |
| src/EmitLlvm.fs | `emitStaticTablePrint/part` | 10 | 3 | whitelist -- the literal of a folded static: lets the lift hoisted out of it, tuples, brackets, scalars; default = refuse, and the C++ lane prints it |
| src/EmitLlvm.fs | `printableValue` | 6 | 3 | evaluator -- does a top-level value print; default true = "prints when its type has a printed form", safe because emitPrints then also filters by printableType and the deferred-binding set |
| src/IR.fs | `rewriteTopDown` | 9 | 2 | generic descent |
| src/IR.fs | `functorWrapperRetType` | 4 | 3 | spine -- follows an `@>>` IRCompose to its last stage; default resolveCallable w RetType = that stage's own return (None if unresolved), safe because callers (composeFunctorWrappers, CodeGenBinding.arrayOf, CodeGenBinding.zeroType) fall back to the kernel's type |
| src/IR.fs | `fusedSeedRepeatable` | 6 | 3 | whitelist -- admits literal/name/param and unary/binary scalar arithmetic over them; default false = "not repeatable", safe because CodeGenBinding.genReduceComputeFusedTree / EmitLlvm.emitReduceComputeBody then bind the seed once and copy it |
| src/IR.fs | `joinSeedsOf` | 5 | 3 | spine -- follows IRLift's let chain to the join's seed IRTuple; default None = "not a join pack", safe because CodeGenBinding.tryReduceJoinEncoding takes no join route (shared-fold core refuses a tuple kernel, BL7004) and CodeGenBinding.planReduceStreamedLeaf's staging needs a resolved 2-param kernel |
| src/IR.fs | `isFreshPoolFormWith` | 46 | 2 | exhaustive (no default arm) |
| src/IR.fs | `withoutNanTests` | 6 | 2 | generic descent |
| src/IR.fs | `mapIRExpr` | 8 | 2 | generic descent |
| src/IR.fs | `iterIRExpr` | 7 | 2 | generic descent |
| src/IR.fs | `collectVarRefsIR` | 7 | 2 | generic descent |
| src/IR.fs | `typeOf` | 27 | 2 | exhaustive (no default arm) |
| src/IR.fs | `typeOfReconstruct` | 644 | 2 | exhaustive (no default arm) |
| src/IR.fs | `typeOfReconstruct/leaves` | 4 | 3 | evaluator -- counts a fused-fold terminal's IRFusion leaves (the flat k-tuple of accumulators); default 1 = "one leaf", correct because a non-join comp is a fusion tree or one leaf (a kept spine name is one leaf only, TypeCheckInferReduce.tryInferReduceComputeLeaves) |
| src/IR.fs | `exprTypeIfKnown` | 230 | 3 | whitelist -- answers only node-carried types and fixed functions of known children; default None = "type not carried", safe because IRMono HM sites then use the callee's declared vars, OptimizeHoist.valueType falls back to typeOf, Lowering.identityOf keeps the base, IRMono.adapt does not narrow |
| src/IRDeferredTupleProj.fs | `membersOfWith` | 7 | 3 | spine -- follows nested structural projections `t[i][j]`; default delegates to IRLift.deferredTupleMembersOf (None = left as written), which follows a binder's value through aliases, tuples and projections |
| src/IRDeferredTupleProj.fs | `namedTupleBase` | 15 | 3 | spine -- follows a projection's base through projections and projection-valued names to the named tuple it denotes; default None = "the base is as written", safe because the projection is then left exactly as before |
| src/IRDeferredTupleProj.fs | `rewriteWith/f` | 23 | 2 | generic descent |
| src/IRDeferredTupleProj.fs | `rewriteLocalTuples/go` | 27 | 2 | generic descent |
| src/IRLift.fs | `isArrayStage/overArray` | 4 | 3 | spine -- the computation under a stack of stages, through compute / guard / choice / fallback; default = the node's own type, safe because every other form's typeOf is the type of its cells |
| src/IRLift.fs | `arrayStageInPlace/arrayOf` | 9 | 3 | spine -- the array type under a stack of stages, through compute / guard / choice / fallback (isArrayStage's spine); default = the node's own type, None when it is no array, safe because the operand is then left in place |
| src/IRLift.fs | `arrayWrapperInPlace/strip` | 4 | 3 | spine -- peels IRCompute wrappers; default = the node itself, safe because it is then judged by its own form and type |
| src/IRLift.fs | `choosesACall/arm` | 7 | 3 | spine -- the arms under ifs, matches and blocks; default false = "an arm that makes no array of a call" |
| src/IRLift.fs | `peelLetChain/loop` | 4 | 3 | spine -- peels an IRLet chain; default (acc, e) = "the chain's final value", safe because every caller (shouldDeferValue, Core.makeStateWith, Core.letChainDefers, Lowering.norm, EmitLlvm.deferredValue) re-wraps or judges that final value |
| src/IRLift.fs | `bindGuardOperand/overGuard` | 6 | 3 | spine -- the sides of a computation down to a guard; default false = "no guard here", safe because the operand then keeps the form it had |
| src/IRLift.fs | `bindGuardOperand/cellUnderStages` | 4 | 3 | spine -- the array under the stages; default = the node's own type |
| src/IRLift.fs | `markOrderedRoots` | 13 | 3 | whitelist -- the statement positions listed above; default () = "not one", safe because the lift then binds the stage to a let ahead of the node |
| src/IRLift.fs | `markArms` | 9 | 3 | spine -- `if` arms and nested tuples; default () = a leaf, whose own operands the lift binds |
| src/IRLift.fs | `assignmentRootOf` | 5 | 3 | spine -- follows an assignment target's index / field / member spine to its root name; default None = "no named root" (a parameter or a computed target), safe because the only consumer (assignmentCensus) then neither clears it nor calls it rebindable: a scalar it does not clear stays unstable, and a rebound function or tuple always has a named root (an assignment `x = ..` targets a name) |
| src/IRLift.fs | `shapeReachesThrough/writes` | 16 | 3 | channel -- the per-node callback of existsWithTypeChannel (the generic existsIRExpr descent plus every type-carried extent); default false = "this node is not itself a write", safe because the walker still visits every child and every extent of the node |
| src/IRLift.fs | `isOrderStable` | 18 | 3 | whitelist -- clears literals, parameters, reference-like names, deferred forms and scalar arithmetic over cleared leaves; default false = "bind it in its source position", safe because binding an earlier operand to a let ahead of the later lifts evaluates it where the reference reading does |
| src/IRLift.fs | `holdsUnbindableArrayName` | 5 | 3 | spine -- descends tuple members and literal elements to an array name; default false = "not an unbindable array name", safe because every other residual pinResidual binds whole |
| src/IRLift.fs | `unbindableArrayNamesIn` | 6 | 3 | spine -- descends tuple members and literal elements to an array name; default [] = "no unbindable array name", the same spine as holdsUnbindableArrayName |
| src/IRLift.fs | `computationKernels` | 9 | 3 | spine -- descends the computation tree a fused fold folds (apply, composed apply, fusion, parallel, compute, let bodies); default [] = "no kernel of this computation", safe because the only consumer (refuseFoldRebindingItsOperand) also judges the fold's own kernel and seed, and an operand that is not a computation is evaluated before the fold |
| src/IRLift.fs | `computationOperands` | 8 | 3 | spine -- the same computation tree as computationKernels; default [ comp ] = "an operand evaluated as it stands", safe because the consumer then judges the whole expression, which can only answer yes more often |
| src/IRLift.fs | `hoistFoldedOperands` | 33 | 3 | rule -- every other computation keeps its operands where they are (a choice or guard side may not run), safe because an operand left in place is the form every other map already has |
| src/IRLift.fs | `refuseCompoundRebindingItsArray/fieldPath` | 6 | 3 | spine -- an array target's name and field path; default None = "no named array", safe because a computed base is evaluated once and names nothing a rebinding could change |
| src/IRLift.fs | `pinResidual` | 20 | 3 | spine -- descends tuple members and literal elements; default = "bind the residual whole" (or leave a stable one), safe because a bound residual is evaluated exactly once, in its source position |
| src/IRLift.fs | `boundIsFixed` | 7 | 3 | whitelist -- the forms named above; default false = "evaluate it once, in its place", safe because the bound is then given a let of its own |
| src/IRLift.fs | `orderJoinBounds/applyOf` | 5 | 3 | spine -- a name and the names it stands for, down to a map; default None = "no map under this name", safe because the join then reads the name as it is, and a leg that has none leaves the join as it was |
| src/IRLift.fs | `orderJoinBounds/legsOf` | 10 | 3 | spine -- the fusion tree and the names of parts of it; default None = "a leg this pass does not know", safe because the join then stays as it was |
| src/IRLift.fs | `orderJoinBounds/passed` | 5 | 3 | spine -- second names of a map down to the map's own; default = "no further name", safe because a binding is dropped only when nothing names it |
| src/IRLift.fs | `orderJoinBounds/rebuild` | 16 | 3 | spine -- the tree legsOf walked, leg by leg; default = the leg as it was, which legsOf admits none of |
| src/IRLift.fs | `nameCalls/inside` | 17 | 3 | whitelist -- the call a view, a field or a member is taken from, and a call's arguments; default ([], e) = "left as written", safe because the value is then evaluated in its place and only its storage may leak |
| src/IRLift.fs | `nameCalls/from` | 5 | 2 | exhaustive (no default arm) |
| src/IRLift.fs | `selectIntoBuffer/literalOf` | 9 | 3 | spine -- the values an if / match / let chain may have, to the first bracket literal; default None = "no literal here", safe because the select is then left as it was |
| src/IRLift.fs | `selectIntoBuffer/fits` | 10 | 3 | whitelist -- a literal's bracket nest and the array values it may hold; default false = "not copied cell by cell", safe because the select is then left as it was |
| src/IRLift.fs | `selectIntoBuffer/armsFit` | 8 | 3 | spine -- the same values as literalOf; default = the leaf's own judgment (`fits`), so nothing is skipped |
| src/IRLift.fs | `selectIntoBuffer/fill` | 16 | 3 | whitelist -- the shapes `fits` admitted, each stored in its place; default = an array value bound to a name and copied, the last shape it admits |
| src/IRLift.fs | `selectIntoBuffer/intoBuffer` | 7 | 3 | spine -- the same values as armsFit, each replaced by its stores; default = the leaf `fits` admitted |
| src/IRLift.fs | `rename` | 6 | 2 | generic descent |
| src/IRLift.fs | `liftExpr` | 837 | 2 | exhaustive (no default arm) |
| src/IRLift.fs | `isScalarChoice/isNumber` | 6 | 3 | spine -- the operands under choices and guards; default = the node's own type, an array for every map; a `<$>` stage answers false, since its own type is the stage's result (isArrayStage), and a choice over one keeps the deferral it had |
| src/IRLift.fs | `computeDeferredIds/shouldDeferValue` | 49 | 3 | evaluator -- THE deferred-binding classification every lane shares; default false = "evaluated at its binding, has storage", the meaning of every non-listed form; safety analyses use the wider deferredValuePredicate (opaque fails closed) |
| src/IRLift.fs | `computeDeferredIds/leafIsDeferred` | 4 | 3 | spine -- follows nested IRGuard bodies to their leaf; default isDeferred ids e = the leaf's own judgment, so nothing is skipped |
| src/IRLift.fs | `deferredAliasClasses/tupleOf` | 4 | 3 | spine -- follows `let q = p` aliases to the tuple; default other = "end of alias chain", safe because the caller (deferredAliasClasses) then adds no class link and borrowPrintingClasses' closure (Lowering.borrowPrintingClasses) still forces every name a forced value reads |
| src/IRLift.fs | `deferredValuePredicate/valueDeferred` | 10 | 3 | evaluator -- storage-less value: isDeferredValueForm, aliases, all-deferred tuples, projections, let results; default false = "evaluated at binding" (agrees with computeDeferredIds); unknown ids go through `opaque` (Optimize.programDeferredId) |
| src/IRLift.fs | `deferredTupleMembersOf/go` | 21 | 3 | spine -- resolves a member that NAMES a deferred binder (through `\|> compute`); default None = "not the name of a deferred tuple", safe because a member written in place is judged by the caller's own arms (explicit compute, bare map, IRDeferredTupleProj's written projections) |
| src/IRLift.fs | `deferredTupleMembersOf/norm` | 4 | 3 | spine -- normalizes a binder's let-chain value to its result; default v = "already the result", nothing skipped |
| src/IRLift.fs | `deferredTupleMembersOf/valueMembers` | 9 | 3 | spine -- follows a deferred binder's value (alias, tuple, structural projection) to its tuple; default None = "no members", safe because every value computeDeferredIds calls deferred is a map form (it has no members), an alias, a tuple or a structural projection, the last three listed |
| src/IRLift.fs | `memberNeedsOrderOf` | 4 | 3 | spine -- follows nested IRTuple members to leaves; default = the leaf judgment (explicit compute / bare deferred / deferred tuple), so nothing is skipped |
| src/IRLift.fs | `memberMayFailOf/mayFail` | 18 | 3 | whitelist -- clears only lit/param/non-deferred names and total arithmetic, if, projections; default true = "may fail", safe because CodeGenBinding.memberMayFail, EmitLlvm.callArgsNeedOrder, the if-rule region walk and inert in Lowering then order members / treat as non-inert |
| src/IRLift.fs | `tupleLeavesOf` | 4 | 3 | spine -- flattens nested IRTuple values; default [e] = "a leaf", correct for every non-tuple node (each leaf is then judged by memberMayFailOf) |
| src/IRLift.fs | `arrayWrapperArmOf/leafIsComputation` | 5 | 3 | spine -- strips nested guards to the leaf body; default = the leaf's own judgment (a deferred name, map or wrapper is a computation), safe because a leaf judged a computation leaves the arm as it was |
| src/IRLift.fs | `guardNamedInputs/reads` | 5 | 2 | generic descent |
| src/IRLift.fs | `guardNamedInputs/go` | 14 | 3 | spine -- the maps the body computes, through choices, stages, guards, lets and deferred names; default `reads` = every deferred name in the node, safe because forcing one early only evaluates it where the body would |
| src/IRLift.fs | `ifNeedsOrderedArms/armNeeds` | 5 | 3 | spine -- follows nested `if` arms and tuple arms; default explicitComputeMemberOf / arrayWrapperArmOf = the leaf judgment; other arm shapes are audited by Lowering's ifRuleBadRead, which refuses an arm forcing a deferred read |
| src/IRMono.fs | `rawBinOpOperandType` | 48 | 3 | whitelist -- types a raw elementwise binop through compute/let/carried leaves; default None = "type unknown", safe because hmArgType -> collectHMCallSites / collectHMCallSiteReturnBindings then learn nothing from that arg (no spec; BL6001 at validation) |
| src/IRMono.fs | `literalAdaptedScalar/leaves` | 19 | 3 | whitelist -- joins the leaf types of arithmetic, math, conditionals and lets; default the leaf's own known scalar type, else None = "not decided", from which the caller keeps the node's own type |
| src/IRMono.fs | `hmArgType` | 24 | 3 | spine -- follows an array guard / choice / fallback / stage / `if` / `match` / block, under compute, to the operand that carries its type; default = the known or raw-binop type, else None = "type unknown", from which a call site learns nothing (BL6001 at validation) |
| src/IRMono.fs | `foldOperandElem` | 15 | 3 | whitelist -- reads an operand's element through abs/neg/conj/math only; default None = "element unknown", safe |
| src/IRMono.fs | `learnFromInnerCallsAt` | 198 | 2 | generic descent |
| src/IRMono.fs | `learnFromInnerCallsAt/scan` | 11 | 2 | generic descent |
| src/IRMono.fs | `learnFromInnerCallsAt/bodyTypeIfKnown` | 59 | 3 | evaluator -- array-instance types of cast/math/binop/outer/let built over a body; default exprTypeIfKnown e = the canonical node typing, safe because learnFrom then binds only concrete, not-yet-bound vars, None learns nothing |
| src/IRMono.fs | `resolveTypeVarCastsModule/integerLiteral` | 8 | 3 | whitelist -- admits the integer literal-only trees of the type checker (a literal, at the width it was typed, its negation and abs, a binary operator of two; TypeCheckSupport.isLiteralOnly); default false = "not a literal", safe because the two sets are equal, so an operand turned away here is one the call judgment refuses at an integer instance, and the caller refuses it with a code (BL3019) |
| src/IRMono.fs | `refuseEnumKeyArithModule/typeOf` | 38 | finding | K10-F4 |
| src/IRMono.fs | `inlineLiteralArityBasesModule/literalTree` | 6 | 3 | whitelist -- admits literal-only trees (a number, its negation, a math intrinsic, + - * / of them); default false = |
| src/IRMono.fs | `adaptFloatLiteralsModule/intLiteralTree` | 7 | 3 | whitelist -- admits int-literal-only trees (lit, neg, + - * / % ^); default false = "not a literal tree", safe because misfitAt / narrowLit / floatTree then neither narrow nor refuse, the literal keeps its width |
| src/IRMono.fs | `adaptFloatLiteralsModule/narrowLit` | 14 | 3 | whitelist -- rebuilds a float-literal-only tree at Float32; default None = "not narrowable", safe because adapt then leaves the tree at its written width (admitted set equals floatTree's, misfit checked first) |
| src/IRMono.fs | `adaptFloatLiteralsModule/narrowInt` | 12 | 3 | whitelist -- casts each fitting int leaf of a literal-only tree to Int32; default None = "not narrowable", safe because adapt then leaves the tree wide; Some only when every leaf fits |
| src/IRMono.fs | `adaptFloatLiteralsModule/intMisfit` | 8 | 3 | whitelist -- finds the first int leaf that does not fit Int32; default None, safe because misfitAt runs it only on trees intLiteralTree admitted, whose every node is a listed arm |
| src/IRMono.fs | `adaptFloatLiteralsModule/floatTree` | 7 | 3 | whitelist -- admits float-literal-only trees (lit, neg/math, + - * / math2, ^ int); default false = "not a literal tree", safe because adapt / misfitAt then neither refuse nor narrow (narrowLit admits the same set) |
| src/IRMono.fs | `adaptFloatLiteralsModule/floatMisfit` | 9 | 3 | whitelist -- finds the first float leaf that misfits Float32; default None, safe because adapt and misfitAt run it only on trees floatTree admitted, every node of which is a listed arm |
| src/IRMono.fs | `adaptFloatLiteralsModule/find` | 10 | 3 | whitelist -- finds a degenerate-literal marker in a literal tree; default None, safe because degenerateAt runs it only when literalOnly admitted the tree, and literalOnly admits exactly find's arms |
| src/IRMono.fs | `adaptFloatLiteralsModule/literalOnly` | 8 | 3 | whitelist -- admits literal-only trees incl. the degenerate marker; default false = "has a non-literal leaf", safe because degenerateAt then defers to the leaf's own operator (adapt visits every binop) and narrowLit does not narrow such a tree |
| src/IRMono.fs | `adaptFloatLiteralsModule/narrowYield` | 13 | 3 | spine -- narrows the float literal trees an expression may yield; default None = "yields no bare literal", safe because the value then keeps its own width |
| src/IRMono.fs | `adaptFloatLiteralsModule/yieldsNarrow` | 6 | 3 | spine -- finds a Float32 / Complex64 value among the arms of a join; default the node's own known type, safe because an unknown one narrows nothing |
| src/IRMono.fs | `rebindThroughClosuresWith/rewriter` | 15 | 3 | rule -- renames one node (a name, a let); default n = "names no renamed binder", safe because rewriterWithTypeChannel applies it bottom-up to every node and every length |
| src/IRMono.fs | `abOperandType` | 40 | 3 | spine -- follows compute/let to the yielded operand type (carried, else a scalar exprTypeIfKnown); default None = "not a known operand", safe because abRewrite / abIsArrayBinOpTrigger then leave the op raw (g++ BL9002, never a wrong rewrite) |
| src/IRMono.fs | `abCapturesOf/walk` | 24 | 2 | generic descent |
| src/IRMono.fs | `abSignChanges` | 14 | 2 | generic descent |
| src/IRMono.fs | `abConjugates` | 9 | 3 | rule -- an operation not listed is not shown to commute with conjugation, and the map is refused |
| src/IRMono.fs | `abIsForced` | 5 | 3 | spine -- follows let bodies to the yielded value; default false = "not forced", safe because the written force then stays |
| src/IRMono.fs | `abRewrite` | 70 | 3 | rule -- one-node lift of an instance-array binop/outer/unary/objectfor cell op; default e = "not this rule's node", safe because lowerArrayBinOpsModule applies it bottom-up over every node via mapIRExpr |
| src/IRMono.fs | `tilePureBody` | 19 | 2 | generic descent |
| src/IRMono.fs | `tileMayAbort` | 19 | 2 | generic descent |
| src/IRMono.fs | `occursOnlyUnconditionally/walk` | 16 | 2 | generic descent |
| src/IRMono.fs | `psConstInt` | 16 | 3 | whitelist -- folds a constant int index expr (lit, neg, + - * / %); default None = "not constant", safe because psRewrite then keeps the dynamic read, which psRefuseDynamicSubscripts refuses, and a length stays an expression evaluated at run time |
| src/IRMono.fs | `psDropAliasLets` | 5 | 2 | generic descent |
| src/IRMono.fs | `psRefusePastEndRead/pastEndRead` | 7 | 2 | generic descent |
| src/IRMono.fs | `psUnrollForRanges` | 18 | 3 | spine -- follows the let chain to literal-bound IRForRange nodes; default expr = "not unrolled here", safe because the loop stays a valid loop and any pack read left dynamic is refused by psRefuseDynamicSubscripts |
| src/IRMono.fs | `psHoldsPack` | 5 | 3 | spine -- admits a pack id or a tuple holding one; default false = "not a recognized holder", safe because psAliasesIn / psPassesIn refusals are backed by the collectVarRefsIR checks of psUnrollFormerCopies and psTryUnrollFormer and BL6001 dangling-VarId validation |
| src/IRMono.fs | `psRefuseInlineFormers/isPack` | 5 | 3 | spine -- admits a pack id or a tuple holding one as a local value; default false, safe because psRefuseInlineFormers' touches still sees dynamic reads/arity in the value, and a missed holder ends at the BL6001 dangling-VarId refusal |
| src/IRMono.fs | `psFinalScalarType` | 12 | 3 | spine -- follows the let chain to a scalar tail (carried, or a scalar-proved cast); default None = "not a scalar base", safe because specializeFunction then keeps the declared return type (narrow only, never widen) |
| src/IRMono.fs | `specializePacks/literalOnlyBase` | 7 | 3 | whitelist -- admits literal-only scalar trees; default false = "not literal-only", safe because rewriteCallSiteWith then keeps the call to the spec instead of inlining its body |
| src/IRMono.fs | `shapeRewriteExtent` | 8 | 3 | whitelist -- bakes a symbolic placeholder through + - * / unary / orbit class; default e = "runtime extent, left alone", safe because codegen (CodeGenExprSupport.literalOrRuntimeExtent) then reads the runtime .extents[] |
| src/IRMono.fs | `shapeMonomorphizeModules/returned` | 6 | 3 | spine -- the values a body can return, through blocks, arms and forces; default = the node's own type |
| src/IRPrint.fs | `ppIRExprWithNames` | 133 | 3 | evaluator -- the human-readable IR text (debug dumps, plan evidence, messages); default "<expr>" elides an unlisted node, safe only because the text is read by people: it must never be a key or an identity (finding K10-F2) |
| src/IRPrint.fs | `tryEvalIntIR` | 17 | 3 | evaluator -- literal integer arithmetic; default None = "not a compile-time integer", callers keep the run-time extent path or decline a static proof (see observation on EmitLlvm.applyToArr) |
| src/IRPrint.fs | `exprAttrs` | 63 | 2 | generic descent |
| src/IRStorage.fs | `rewriteStoredLeaves/go` | 8 | 3 | spine -- follows a fused-fold IRFusion tree to its leaves; default e = "leaf left as written" (deferred, fused by every lane); caller then keeps compExpr unless `changed` (CodeGenBinding.genReduceComputeBindingUnheld, CodeGenBinding.tryReduceSpineRoute, Loops.storedLeafRewrite) |
| src/IRTotality.fs | `evalInt` | 16 | 3 | whitelist -- literal integer arithmetic; default None = "not static", safe because sameIndex then answers false (subscript unproven -> Error) and rangeIx None (inner fold declined) |
| src/IRTotality.fs | `axisMeasured` | 6 | 3 | whitelist -- the three spellings of one axis's length; default None = "some other length", safe because a level is then not proved in range by it |
| src/IRTotality.fs | `walkWith` | 326 | 3 | whitelist -- the closed purity/totality whitelist; every default arm is an Error or false = "declined", safe because auditCallable/auditApply callers then refuse |
| src/IRValidate.fs | `collectTypesInExpr/go` | 11 | 2 | generic descent |
| src/IRValidate.fs | `validateModule/checkCasts` | 26 | 2 | generic descent |
| src/IRValidate.fs | `validateModule/checkScope` | 11 | 2 | generic descent |
| src/IRValidate.fs | `validateModule/exprRefs` | 12 | 2 | generic descent |
| src/IRValidate.fs | `validateModule/value` | 17 | 2 | generic descent |
| src/IRValidate.fs | `validateModule/spine` | 37 | 2 | exhaustive (no default arm) |
| src/Interp/Core.fs | `shouldDeferBindingIn/leafIsDeferred` | 4 | 3 | spine -- follows a nested `guard` chain to its leaf body; default isDeferredOperand(leaf) = "the leaf's own deferral", safe because shouldDeferBindingIn then mirrors CodeGen computeDeferredIds' guard arm |
| src/Interp/Core.fs | `groupKeysTypeInScope/scan` | 4 | 2 | generic descent |
| src/Interp/Core.fs | `evalExpr` | 804 | 3 | evaluator -- interprets every IR node; default raises InterpUnsupported(nodeName) = "not interpreted", safe because test interp / REPL then skip (M0 parity) or fall back to the compiled lane |
| src/Interp/Core.fs | `evalExpr/leafIsComp` | 4 | 3 | spine -- follows a nested `guard` chain to its leaf body; default isDeferredOperand(leaf) = "the leaf's own deferral", safe because evalExpr's IRGuard arm then mirrors genGuardBinding.leafIsComputation (same list) |
| src/Interp/Core.fs | `evalArrayLitNamed/literal` | 16 | 3 | evaluator -- walks only IRArrayLit nesting (codegen walkLeaves twin); default = "a cell or a computed row", safe because evalExpr evaluates it and a row's lengths are compared below |
| src/Interp/Core.fs | `evalApp` | 43 | 2 | exhaustive (no default arm) |
| src/Interp/Core.fs | `evalTabulatedIndex` | 34 | 3 | evaluator -- evaluates one keyed read; a key it cannot classify as partial is evaluated whole by evalFullTabulatedKey, and any other base raises InterpUnsupported, safe because the differential reports it |
| src/Interp/Core.fs | `updatePlace` | 27 | 3 | spine -- the places an assignment target is made of (a name, fields, tuple members, one subscript); default raises InterpUnsupported = "not a place", safe because the type checker admits no other target (TypeCheckSupport.assignRootName) |
| src/Interp/Loops.fs | `forceAt` | 87 | 2 | exhaustive (no default arm) |
| src/Interp/Loops.fs | `resolveComp` | 22 | 3 | spine -- peels compute / `<$>` / deferred vars / guard / `@>>` (resolveComputation twin); default (expr, wrappers, env) = "this is the base", safe because forceExpr then dispatches on the base and refuses an unknown one |
| src/Interp/Loops.fs | `expandStageIn` | 11 | 3 | spine -- expands a `>>` composition (inline or named) into its stages; default [f] = "a single stage", safe because applyWrappersToValue / resolveComp then resolve it via resolveUnaryKernel, which refuses an unresolvable kernel |
| src/Interp/Loops.fs | `extractInlinableKernel` | 13 | 3 | spine -- follows deferred vars / `<$>` to the `@>>` right operand's kernel; default None = "no inline kernel", safe because resolveComp keeps the IRComposeMeth whole and forceComposeMeth raises InterpUnsupported |
| src/Interp/Loops.fs | `applyWrappersToValue/wrapperFn` | 4 | 3 | spine -- splits IRCompose(k, f) into f.k; default resolveUnaryKernel w = "a single kernel", safe because applyWrappersToValue then runs it, and resolveUnaryKernel refuses an unresolvable one |
| src/Interp/Loops.fs | `stageResultElem/declaredRet` | 10 | 3 | spine -- follows IRCompose to the last stage's declared scalar return; default typeOf/resolveKernel or None = "unknown", safe because stageResultElem then falls back to the first cell's kind, then the input's element type |
| src/Interp/Loops.fs | `forceExpr` | 82 | 2 | exhaustive (no default arm) |
| src/Interp/Loops.fs | `forceTreeShaped` | 17 | 2 | exhaustive (no default arm) |
| src/Interp/Loops.fs | `forceLeaf` | 4 | 2 | exhaustive (no default arm) |
| src/Interp/Loops.fs | `forceGuard` | 91 | 2 | exhaustive (no default arm) |
| src/Interp/Loops.fs | `resolveContRef` | 7 | 3 | spine -- follows deferred vars to a bind continuation; default e = "end of chain", safe because forceBind then needs resolveCallable to succeed, else raises InterpUnsupported |
| src/Interp/Loops.fs | `materializeComposeApply` | 156 | 3 | evaluator -- evaluates `>>@` compose-apply; its defaults raise InterpUnsupported or keep the flowing element type, safe because unknown shapes then are refused |
| src/Interp/Loops.fs | `materializeComposeApply/resolveDef` | 14 | 3 | spine -- follows deferred vars / let-bound loop objects to the composition; default (e, en) = "end of chain", safe because materializeComposeApply then requires IRComposeObj, else raises InterpUnsupported |
| src/Interp/Loops.fs | `materializeComposeApply/wrapperFn` | 4 | 3 | spine -- splits IRCompose(k, f) into f.k; default resolveUnaryKernel w = "a single kernel", safe because materializeComposeApply then runs it, and resolveUnaryKernel refuses an unresolvable one |
| src/Interp/Loops.fs | `forceInputArray` | 15 | 3 | evaluator -- forces an eager-op input to a stored array; default raises InterpUnsupported = "bare virtual source", safe because every eager-op caller then is refused (skip), never a wrong value |
| src/Interp/Loops.fs | `materializeApply` | 236 | finding | K10-F9 |
| src/Interp/Loops.fs | `materializeWreathApply` | 63 | 3 | evaluator -- evaluates an OrbIdx wreath apply; every default raises InterpUnsupported = "not interpreted", safe because test interp then skips the program |
| src/Interp/Loops.fs | `resolveArraySource` | 50 | 2 | exhaustive (no default arm) |
| src/Interp/Loops.fs | `resolveFusedArraySource/rootOf` | 10 | 3 | spine -- follows a deferred alias chain to its root map (G266); default (e, eEnv, chain) = "root reached", safe because resolveFusedArraySource then forces that root privately and refuses a non-array |
| src/Interp/Loops.fs | `forceReduceComputeBody/peelCompLets` | 7 | 3 | spine -- binds a hoisted let chain around a fold's computation; default e = "the computation", safe because forceReduceComputeBody then dispatches on it and refuses an unknown leaf |
| src/Interp/Loops.fs | `forceReduceComputeBody/resolveDeferred` | 4 | 3 | spine -- follows deferred vars to their expression; default e = "end of chain", safe because collect / assemble / collectIds then treat it as one leaf |
| src/Interp/Loops.fs | `forceReduceComputeBody/collect` | 4 | 3 | spine -- flattens a `<&!>` fusion tree into leaves; default [other] = "one leaf", safe because forceReduceComputeBody then admits only apply leaves and refuses others |
| src/Interp/Loops.fs | `forceReduceComputeBody/jointTraversal` | 137 | 3 | evaluator -- one shared nest for a join with shared operands; every admission default is None = "not admitted", safe because the caller then keeps the per-leg nests and the failure-order probe |
| src/Interp/Loops.fs | `forceReduceComputeBody/collectIds#1` | 4 | 3 | spine -- fusion-tree leaf ids; default Some id for a var leaf else None = "no share", safe because jointTraversal then folds that leg on its own nest (a length mismatch disables all shares) |
| src/Interp/Loops.fs | `forceReduceComputeBody/collectIds#2` | 4 | 3 | spine -- fusion-tree leaf ids; default Some id for a var leaf else None = "no share", safe because shareOrderIds then names no share for that leg and jointTraversal declines |
| src/Interp/Loops.fs | `evalArrayNode` | 438 | finding | K10-F10 |
| src/Interp/Print.fs | `checkAmbientSelection/printableValue` | 6 | 3 | spine -- peels `\|> compute` to decide printability (CodeGen.printableValue twin, identical text); default true = "prints", safe because checkAmbientSelection then type-dispatches and raises PrintUnsupported on what it cannot print |
| src/Interp/Print.fs | `printBindingsOnly/unwrapMaterialization` | 4 | 3 | spine -- peels `\|> compute`; default e = "the materialization node", safe because the ragged-peel test at printArrayBinding then just answers false and keeps the dense print route |
| src/Interp/Print.fs | `printBindingsOnly/printableValue` | 6 | 3 | spine -- peels `\|> compute` to decide printability (CodeGen.printableValue twin, identical text); default true = "prints", safe because printBindings then type-dispatches and raises PrintUnsupported on what it cannot print |
| src/KernelReplay.fs | `projectModule/expr` | 43 | 3 | whitelist -- serialize only side-effect-free, first-order arithmetic. |
| src/LinAlgPatterns.fs | `componentPeel/lit` | 5 | 3 | whitelist -- admits an int literal through casts as a component index; default None = "not a literal component", safe because componentPeel then answers None and the row-contraction pattern declines |
| src/LinAlgPatterns.fs | `classifyContraction/read` | 22 | 3 | evaluator -- the subscripts of an array read, through partial applications and `let` rows; default None = "not a bare read", and the contraction declines |
| src/LinAlgPatterns.fs | `classifyContraction/zeroSeed` | 5 | 3 | evaluator -- is a fold's seed a zero literal, through casts; default false = "not zero", safe because the contraction then declines |
| src/LinAlgPatterns.fs | `classifyContraction/negative` | 6 | 3 | evaluator -- the sign of a zero literal, through casts, asked only of a seed zeroSeed admitted; default false = "+0.0" |
| src/LinAlgPatterns.fs | `classifyContraction/products` | 18 | 3 | evaluator -- looks through the `let` rows and the `compute` around a fold's map; default None = "not a sum of products", and the contraction declines |
| src/LinAlgPatterns.fs | `classifyContraction/peelLets` | 4 | 3 | evaluator -- takes the leading `let`s of a kernel that name a row or the sum; default = the body as it stands, safe because any other body matches no sum and the contraction declines |
| src/LoopLength.fs | `work` | 52 | 2 | generic descent |
| src/LoopLength.fs | `foldBody` | 8 | 3 | spine -- a join's tuple of kernels, then the kernel's callable; default = "one kernel", safe because one that does not resolve is Unpriced (the loop keeps its threads) |
| src/Lowering.fs | `joinDeferrableIdsMany/leavesOf` | 4 | 3 | spine -- leaves of an IRFusion tree; default [other] = "a leaf", safe because joinDeferrableIdsMany counts a join ref only for an apply/var leaf, so an unlisted leaf leaves its id forced by S2 |
| src/Lowering.fs | `forceBareCombinatorLetsExcept` | 21 | 2 | generic descent |
| src/Lowering.fs | `forceReturnCombinator` | 18 | 3 | spine -- follows a callable's RETURN leaves (let / if / match tails, tuple and struct members); default expr = "not a bare map in return position", safe because a map nested under any other node is that node's operand, forced by its own consumer (forceValuePositions, the fold, the loop application) or refused by it |
| src/Lowering.fs | `forceMapTail` | 9 | 3 | spine -- follows a let chain to its final value; default e = "not a bare map", safe because the caller forces only a value whose consumer reads it whole and leaves anything else as written |
| src/Lowering.fs | `forceValuePositions` | 20 | 2 | generic descent |
| src/Lowering.fs | `lowerUnwrapI32Literal` | 5 | 3 | rule -- strips the Int32 cast around an int literal under negation; default e = "keep the cast", safe because lowerTypedExpr calls it only on a literal operand and the cast is the as-written form |
| src/Lowering.fs | `lowerTypedReduce` | 28 | 2 | exhaustive (no default arm) |
| src/Lowering.fs | `lowerTypedBinOp` | 202 | 2 | exhaustive (no default arm) |
| src/Lowering.fs | `refuseUnorderableSortKeys/callableRet` | 10 | 3 | spine -- follows a sort key's let aliases to the callable; default typedRet = the resolved callable's or the key's own function type's result, so no key is skipped |
| src/Lowering.fs | `forceEffectfulModuleLets/spine` | 16 | 2 | generic descent |
| src/Lowering.fs | `programWriteContext/chaseAlias` | 7 | 3 | spine -- follows let aliases of a name; default e = "end of the chain", safe because resolve then answers None and the WriteFacts count an unresolved callee as a write (UnknownIsWrite = true, programWriteContext) |
| src/Lowering.fs | `reproFoldUsesProgram/variantOf` | 18 | 3 | spine -- points a binary callable kernel (through aliases) at its repro twin; default k = "not a named callable", safe because every emitter licence resolves only an IRVar kernel (IR.resolveCallable), so the fold stays serial |
| src/Lowering.fs | `isCalledValue` | 5 | 3 | spine -- the call of a KNOWN function a block or a `\|> compute` hands on; default = "no call", safe because the check then stays |
| src/Lowering.fs | `settledExtent` | 20 | 3 | spine -- the components between a length check and the name it reads; default = "no name" |
| src/Lowering.fs | `settledExtent/givenAt` | 5 | 3 | spine -- the components between a length check and the name it reads; default = "no name" |
| src/Lowering.fs | `comparedCalls/reads` | 5 | 3 | spine -- the comparisons between the name and its assignment; default None = "not that shape", safe because the assignment is then judged by the name and copies |
| src/Lowering.fs | `checksAhead/leading` | 6 | 3 | spine -- the comparisons in front of a value; the default is the value itself |
| src/Lowering.fs | `checksAhead/isPlace` | 6 | 3 | spine -- a place whose own evaluation does nothing; default false = "may do something", safe because the assignment then stays as it is |
| src/Lowering.fs | `settleLengthChecks/subjectOf` | 7 | 3 | spine -- the array a length check reads; default = "no name held it", safe because the let around it then stays |
| src/Lowering.fs | `compareDeclaredLengths/forwardedAt` | 9 | 3 | spine -- the call an eta wrapper is; default e = "not a wrapper", safe because a user lambda's stated lengths are on its own parameters |
| src/Lowering.fs | `compareDeclaredLengths/asValue` | 14 | 3 | spine -- the value positions of a block; the default leaves the value as it is, and a call through it compares what its type states |
| src/Lowering.fs | `compareDeclaredLengths/firstStage` | 11 | 3 | spine -- the first stage of a chain; default = the chain as it is, a named chain included |
| src/Lowering.fs | `compareDeclaredLengths/returned` | 6 | 3 | spine -- the result of a block; default e = the node as it is, safe because the arms of a choice and the parts of a tuple are rewriteNode's |
| src/Lowering.fs | `deferredExtentSourceOf/source` | 18 | 3 | whitelist -- the stored operand of a deferred elementwise map; default None = "no stored source", safe because resolveDeferredExtentsModule then keeps `extents(d)` (the force) unchanged |
| src/Lowering.fs | `resolveUnseededSeedsModule/kernelRepro` | 12 | 3 | whitelist -- mirrors foldKernelReproVetoed (CodeGenExprSupport.foldKernelReproVetoed); default false = "not a repro-vetoed callable", the same answer the emitter gives for any kernel resolveCallable cannot resolve |
| src/Lowering.fs | `resolveUnseededSeedsModule/isOneLiteral` | 5 | 3 | whitelist -- a literal one under casts; default false = "not a one", safe because the seed then takes the (+) route's resolution, which is the existing behaviour |
| src/Lowering.fs | `resolveUnseededSeedsModule/leafTypes` | 8 | 3 | spine -- follows a fold's computation to its leaves' carried types; default = "a leaf, typed by exprTypeIfKnown", safe because an unknown type is no proof (the fold keeps its guard) |
| src/Lowering.fs | `refuseWritingJoinLegs/resolveComp` | 7 | 3 | spine -- follows let aliases of a named join tree; default e = "the computation itself", safe because refuseWritingJoinLegs splits it with leavesOf and judges every leaf with exprMayWriteWith (unknown = write) |
| src/Lowering.fs | `refuseWritingJoinLegs/leavesOf` | 4 | 3 | spine -- leaves of a fusion/parallel tree; default [other] = "a leaf", safe because refuseWritingJoinLegs judges each leaf whole with Optimize.exprMayWriteWith (UnknownIsWrite) |
| src/Lowering.fs | `refuseWritingJoinLegs/cellsOf` | 16 | 3 | spine -- a map, the maps it names; default [ e ] = "the leg whole", safe because it is then judged with its bounds |
| src/Lowering.fs | `refuseWritingJoinLegs/underFold` | 7 | 3 | spine -- the fusion tree of a join of folds; default = "a leg", safe because every join that is not noted here is judged whole |
| src/Lowering.fs | `acIsLiteral` | 10 | 3 | whitelist -- literal trees with no user cast; default false = "a fixed value", safe because acClashArg, acJudgeFold and the struct arm of acJudgeKernelSlots then apply the stricter numeric judgment |
| src/Lowering.fs | `acIsPlainLiteral` | 7 | 3 | whitelist -- literal trees with no user cast; default false = "not a literal", safe because acClashArg and acJudgeCall then refuse an Int64 -> Int32 narrowing unless fitsInt32 proves it |
| src/Lowering.fs | `acClashArg` | 26 | 3 | whitelist -- per-component argument judgment; default = acClash true (the full numeric judgment), the strictest answer; only tuples, literals and integer statics get the lenient arms |
| src/Lowering.fs | `acCalleeOf/go` | 10 | 3 | rule -- resolves a NAME (through local aliases) to its callable; default None = "not a name", safe because every other caller falls back to the expression's type, and the one that does not (the function-argument judgment, G275) needs a definition only for a lambda value whose type may be stale, which a non-name argument (an `if`, a block, a projection) never is: the checker unifies its arms with the slot's arrow type at the call (BL3001; K10 finding F8, probes in the lane report) |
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
| src/Lowering.fs | `armComputesArray` | 11 | 3 | spine -- a block arm's lets and result; default writeRulesIsDeferredForm = "a map or a choice", and any other form is left as written: the lanes render it, or refuse it |
| src/Lowering.fs | `armIsArray` | 5 | 3 | spine -- the arms of a choice; default = the value's own type |
| src/Lowering.fs | `returnBareCalls/tail` | 13 | 3 | spine -- lets, arms and members down to what a body returns; default = "no forced call here", left as written |
| src/Lowering.fs | `returnBareCalls/row` | 6 | 3 | spine -- the lets ahead of the result; default = "no forced row here", left as written |
| src/Lowering.fs | `writeRulesDeferredBinders/norm` | 4 | 3 | spine -- a block initializer's let-chain result; default v = "the value itself", the classification computeDeferredIds and the C++ emitter use for a let's value |
| src/Lowering.fs | `swParamCandidatesFrom/rebound` | 8 | 3 | spine -- whether a name's alias chain passes a rebound binder; default false for a non-name, safe because w.Resolve follows only the same IRVar chain and swParamOfHead otherwise answers None (unknown) |
| src/Lowering.fs | `writeRulesExprHoldsStorageF` | 13 | finding | K10-F6 |
| src/Lowering.fs | `swIsWaiting` | 20 | 3 | whitelist -- names, projections, tuple literals, `if`s and the deferred forms; default false = "not proved waiting", safe because the storage walk then follows the operand |
| src/Lowering.fs | `swStorageAt` | 182 | 2 | exhaustive (no default arm) |
| src/Lowering.fs | `wjStatesOf/rebindsIn` | 14 | 2 | generic descent |
| src/Lowering.fs | `wjStatesOf/flow` | 33 | 2 | generic descent |
| src/Lowering.fs | `wjJudgedStorage/peel` | 6 | 3 | spine -- root name of a write target for the reaching-definitions refinement; default None = "no root", safe because wjJudgedStorage then uses swStorageOfCapture (the flow-insensitive superset) |
| src/Lowering.fs | `wjValueRoot` | 7 | 3 | spine -- the fields and tuple members of a write target; default None = "through an array, or no variable", safe because the caller then judges every storage the target may reach |
| src/Lowering.fs | `wjCompositionOfLocal` | 8 | 3 | spine -- a composition through let aliases; default None = "not a composition", safe because a mut-stage composition elsewhere is refused (scanV) and borrowWalk falls back to borrowKernelsOf |
| src/Lowering.fs | `writeRulesStagesOfLocal` | 5 | 3 | spine -- stage kernels of an object_for composition; default [] for an aliased stage, safe because the mut-argument rule refuses composing a bound mut loop object (scanComp -> scanV) |
| src/Lowering.fs | `borrowValueSuccs` | 42 | 2 | exhaustive (no default arm) |
| src/Lowering.fs | `borrowStoreIn` | 22 | 2 | generic descent |
| src/Lowering.fs | `borrowWalk` | 124 | 2 | generic descent |
| src/Lowering.fs | `borrowWalkTarget` | 8 | 2 | exhaustive (no default arm) |
| src/Lowering.fs | `borrowWalkDeferredValue` | 7 | 3 | evaluator -- an uncomputed value runs only its block-initializer lets at binding; default s = "evaluates nothing here", safe because writing maps were forced at their let (G45 forceEffectfulModuleLets, S2) and reads are charged at uses |
| src/Lowering.fs | `borrowUnprovedDetachedSites/freshish` | 6 | 3 | whitelist -- the value-carrying operands of the identity wrappers and of a choice / fallback; default false = "not proved fresh", safe because the site is then published and the memo's storage gate declines |
| src/Lowering.fs | `ifRuleBadRead/badRead` | 16 | 3 | whitelist -- the first deferred binder an if arm forces; default = ifRuleReadsOf over the whole subtree (collectVarRefsIR + captures), the broadest answer, so the if rule refuses (BL6002) |
| src/Lowering.fs | `ifRulePeelLets` | 6 | 3 | spine -- peels one IRLet chain; default ([], e) = "the chain's final value", which every caller judges as an ordinary expression |
| src/Lowering.fs | `ifRuleRecSweeps/visit` | 12 | 2 | generic descent |
| src/Lowering.fs | `ifRuleForcesOf/forces` | 40 | 2 | generic descent |
| src/Lowering.fs | `ifRuleCheck/walk` | 104 | 2 | generic descent |
| src/Lowering.fs | `borrowPrintingClasses/visit` | 21 | 2 | generic descent |
| src/Lowering.fs | `borrowPrintingClasses/visitFused` | 4 | 2 | generic descent |
| src/Lowering.fs | `directCellWrites/visit` | 40 | 3 | channel -- every node through visitTopDown; default () = "no store, call or callable here", and the walk goes on below it |
| src/Lowering.fs | `detachReturnedStorage/viewOfCall` | 4 | 3 | spine -- the base of a view; default false = "not a view of a call", safe because a view of a name is a view by design |
| src/Lowering.fs | `detachReturnedStorage/memberHandsOut` | 8 | 3 | spine -- the members of a carrier literal, through selects and blocks; default false = "no such member", safe because a name or a view in a literal shares by design and a carrier CALL is handsOut's |
| src/Lowering.fs | `detachReturnedStorage/go` | 42 | 3 | spine -- the values a body may return (lets, selects, computes, names bound here, calls); default = one value, judged by the storage it may be |
| src/Lowering.fs | `detachReturnedStorage/leaves` | 8 | 3 | spine -- a returned select and block down to its values; default = one value, which an arm shares or copies unless it may be both |
| src/Lowering.fs | `detachReturnedStorage/forwards` | 10 | 3 | whitelist -- a call; default false = "not settled", safe because the caller then copies the whole result |
| src/Lowering.fs | `detachReturnedStorage/settled#1` | 5 | 3 | whitelist -- a returned select, or a call handed on; default false, as above |
| src/Lowering.fs | `detachReturnedStorage/memberOf` | 11 | 3 | spine -- a returned select or block, down to the literals; default = the literal's member by `step`, None for a value of another form |
| src/Lowering.fs | `detachReturnedStorage/arrays` | 6 | 3 | spine -- the members of a returned tuple or struct literal; default [] = a member with no array (a scalar) |
| src/Lowering.fs | `detachReturnedStorage/detachMembers` | 15 | 3 | spine -- memberHandsOut's own walk; default = "as written", safe because only a value memberHandsOut admits reaches it |
| src/Lowering.fs | `detachReturnedStorage/arm#1` | 12 | 3 | spine -- the values of a select and a block; default = one value, judged by how it hands its array back |
| src/Lowering.fs | `detachReturnedStorage/undoneArm` | 8 | 3 | spine -- an arm's let chain to its assignment; default None = "not one assignment", safe because the arms then stay as they are |
| src/Lowering.fs | `detachReturnedStorage/detachedArm` | 4 | 3 | spine -- the same chain; default false = "no copy was made here" |
| src/Lowering.fs | `detachReturnedStorage/result` | 15 | 3 | spine -- the returned blocks, selects and literals; default = an operand like any other (mapIRExpr) |
| src/Lowering.fs | `detachReturnedStorage/makesLiteral` | 7 | 3 | spine -- the values of the select, to the first bracket literal (IRLift.selectIntoBuffer's own walk); default false = "no literal here" |
| src/Lowering.fs | `detachReturnedStorage/cellsOf` | 7 | 3 | whitelist -- the bracket nest of a literal of the result's shape; default None = "assigned whole", safe because `own` then takes the literal's array |
| src/Lowering.fs | `detachReturnedStorage/again` | 15 | 3 | whitelist -- a subscript that may be read again; default None = the view is not re-read, the leaf stays as written |
| src/Lowering.fs | `detachReturnedStorage/viewOf` | 10 | 3 | whitelist -- an arm's name for a view, and the view; default = the value as written, judged by `readsOnlyIntegers` |
| src/Lowering.fs | `detachReturnedStorage/statement` | 23 | 3 | spine -- the value positions of a select and a block; any other form is one value, judged whole by how it hands its array back |
| src/Lowering.fs | `detachReturnedStorage/arm#2` | 9 | 3 | spine -- nested selects and blocks down to the values a member may be; default = the value as written, safe because only one `handBack` calls asked for is copied |
| src/Lowering.fs | `detachReturnedStorage/settled#2` | 6 | 3 | whitelist -- literals, names nothing assigns, and arrays named or viewed; default false = "named ahead", safe because a name only fixes when the value is read |
| src/Lowering.fs | `detachReturnedStorage/named` | 9 | 3 | spine -- the members of the literal, through nested ones; default = the value named by a `let`, or as written where it is settled |
| src/Lowering.fs | `detachReturnedStorage/returned` | 18 | 3 | spine -- the members of the literal, through nested ones; default = the member as written, safe because only a select that both shares and copies, or shares beside an array literal, is rewritten |
| src/Lowering.fs | `detachReturnedStorage/arms` | 10 | 3 | spine -- the arms of a returned select, down to the literal each makes; default = the arm as written, safe because only such a literal has members to judge |
| src/Lowering.fs | `detachReturnedStorage/arm#3` | 22 | 3 | spine -- nested selects down to their arms; default = the arm as written, safe because only a copy named by `copied` replaces one |
| src/Lowering.fs | `detachReturnedStorage/served` | 8 | 3 | spine -- `arm`'s own walk; default = an arm that hands back no value the caller owns, or is a call that settled it for itself (a select it does not enter: only the first) |
| src/Lowering.fs | `ownReboundLocals/existing` | 6 | 3 | whitelist -- the arrays an assigned value names; default false = "an array made for the assignment", safe because the assignment then keeps the form it had |
| src/Lowering.fs | `ownReboundLocals/walk` | 5 | 2 | generic descent |
| src/Lowering.fs | `computeDeferredArms/guardsAMap` | 4 | 3 | spine -- through nested guards; default isUncomputed = the value's own judgment |
| src/Lowering.fs | `computeDeferredArms/made` | 5 | 3 | spine -- the arms of an `if`; default false = "no call this pass made", safe because the choice then stays as it is |
| src/Lowering.fs | `computeDeferredArms/owned` | 10 | 3 | spine -- the same arms; default e = "left as written" |
| src/Lowering.fs | `computeDeferredArms/arm` | 10 | 3 | spine -- a block arm to its result; default e = "not an uncomputed array this pass knows", left as written: the lanes then refuse what they cannot emit |
| src/Lowering.fs | `computeDeferredArms/walk` | 35 | 2 | generic descent |
| src/Lowering.fs | `splitDeferredBodyReadsModule/admissible` | 11 | 2 | generic descent |
| src/Lowering.fs | `splitDeferredBodyReadsModule/readOffSpine` | 10 | 2 | generic descent |
| src/Lowering.fs | `splitDeferredBodyReadsModule/walk#1` | 16 | 2 | generic descent |
| src/Lowering.fs | `splitDeferredBodyReadsModule/walk#2` | 5 | 2 | generic descent |
| src/Lowering.fs | `splitDeferredBodyReadsModule/binderTotal` | 41 | 3 | whitelist -- a deferred binder's computation proved unable to fail (aliases to a total one, or a map whose kernel IRTotality.auditApply admits over operands that are total deferred binders, parameters, plain ranges or arrays not possibly streamed (OptimizeStorage.mayBeStreamed, storedArrayProof first), every array the kernel captures total or not possibly streamed); default false = "may fail", safe because placeStmt then places or refuses the use instead of leaving it to the statement pre-pass |
| src/Lowering.fs | `splitDeferredBodyReadsModule/mapRootOf` | 7 | 3 | spine -- a module alias chain (a binding whose whole value is a deferred binder); default None = "no map root", safe because the use is then not placed and is refused BL6002 off the spine as before |
| src/Lowering.fs | `splitDeferredBodyReadsModule/isWrapperBinder` | 6 | 3 | whitelist -- a deferred binder that is, through aliases, a choice / fallback / guard; default false = "not a wrapper", safe because a fold over a deferred MAP fuses and forces nothing at the statement (the pre-pass's own reading, CodeGenFusion.isDeferredWrapperOperand) |
| src/Lowering.fs | `splitDeferredBodyReadsModule/walkIn` | 35 | 2 | generic descent |
| src/Lowering.fs | `splitDeferredBodyReadsModule/bodyStatements` | 4 | 3 | spine -- a callable body's let chain; default [e] = "the tail statement", the same split rewriteBody makes |
| src/Lowering.fs | `splitDeferredBodyReadsModule/walk#3` | 9 | 2 | generic descent |
| src/Lowering.fs | `splitDeferredBodyReadsModule/normStmt` | 144 | 2 | generic descent |
| src/Lowering.fs | `splitDeferredBodyReadsModule/root` | 5 | 3 | spine -- the binder an assignment target writes; default () = "no binder root", safe because snapVar only snapshots SCALAR locals, which are assigned only whole (the IRVar arm) |
| src/Lowering.fs | `splitDeferredBodyReadsModule/spine` | 97 | 3 | whitelist -- ANF of a statement spine in interpreter order; default: a read in an unlisted node raises BodyReadsCannotSplit, so topStmt keeps the statement byte-identical (do-not-touch) |
| src/Lowering.fs | `splitDeferredBodyReadsModule/lvalueOk` | 5 | 3 | whitelist -- admits var / inert-index assignment targets; default false = "not admitted", safe because splitDeferredBodyReadsModule's spine raises BodyReadsCannotSplit and topStmt leaves the statement unchanged |
| src/Lowering.fs | `splitDeferredBodyReadsModule/region` | 21 | 2 | generic descent |
| src/Lowering.fs | `splitDeferredBodyReadsModule/placeIn` | 19 | 2 | generic descent |
| src/Lowering.fs | `splitDeferredBodyReadsModule/rewriteBody` | 8 | 3 | spine -- a callable body's let chain; default stmt e = "the tail statement", safe because stmt rewrites only an admissible statement and otherwise returns it unchanged |
| src/NanPoison.fs | `waits` | 9 | 3 | spine -- the last expression of a value; default false = "computed where it stands", safe because the map is then treated as stored and tested |
| src/NanPoison.fs | `forcedNames` | 12 | 2 | generic descent |
| src/NanPoison.fs | `cleanOperand` | 6 | 3 | whitelist -- operands that are stored arrays or ranges; default false = "may hold a NaN", safe because the kernel's comparisons are then tested |
| src/NanPoison.fs | `factOf` | 31 | 3 | whitelist -- literals, names, reads of stored cells and arithmetic that cannot make a NaN; default MayBeNan = "tested", safe because a test too many changes no value |
| src/NanPoison.fs | `testedCell/last` | 9 | 3 | spine -- a body's last expression; default = "tested as a whole", which is the rule itself |
| src/NanPoison.fs | `splitScan/checks` | 5 | 3 | spine -- the check lets `scanned` writes behind its product; default None = "no scan", safe because the value is then bound as it is |
| src/NanPoison.fs | `foldsPerCell/holdsFold` | 5 | 2 | generic descent |
| src/NanPoison.fs | `storesInto` | 7 | 3 | whitelist -- the targets known to be locals; default Some None = "a store without a name", safe because the value is then tested |
| src/NanPoison.fs | `markNode` | 165 | 2 | generic descent |
| src/NanPoison.fs | `markNode/place'` | 7 | 2 | generic descent |
| src/NanPoison.fs | `storedKernel` | 21 | 3 | evaluator -- the kernels with a readable body; default None = "not read", safe because every caller then tests the cells behind the kernel |
| src/NanPoison.fs | `sortKey` | 41 | 3 | evaluator -- the function a key is; default = "called and tested here", safe because no key is then left out |
| src/NanPoison.fs | `noteCleanParams/scan` | 17 | 2 | generic descent |
| src/NanPoison.fs | `survey/lets` | 7 | 2 | generic descent |
| src/NanPoison.fs | `survey/scan` | 6 | 2 | generic descent |
| src/NanPoison.fs | `handsNanOn` | 13 | 3 | whitelist -- arithmetic that carries a NaN; default false = "may lose it", safe because the test of the variable is then kept |
| src/NanPoison.fs | `testsReachValue` | 11 | 2 | generic descent |
| src/NanPoison.fs | `onlyCarried` | 15 | 2 | generic descent |
| src/NanPoison.fs | `storedLast` | 5 | 3 | spine -- the last expression behind lets; default None = "no such test", safe because the earlier test is then kept |
| src/NanPoison.fs | `withoutRedundant` | 41 | 2 | generic descent |
| src/NanPoison.fs | `dropRedundant/count` | 5 | 2 | generic descent |
| src/OptimizeAnalysis.fs | `cseJudgesOf/ofExpr` | 47 | 2 | generic descent |
| src/OptimizeAnalysis.fs | `outerDeferredValue/chase` | 43 | 3 | spine -- follows a read of an outer let through aliases, tuple projections, array views, tuples and let chains (the IRLift rule) to the deferred computation it runs; default [] = "a stored value, nothing runs at the read": every other form is evaluated at its binding by IRLift.computeDeferredIds |
| src/OptimizeAnalysis.fs | `writeAnalyzer/rootVar` | 5 | 3 | spine -- assignment target's root name through element/field/projection steps; default None = "no local/param root", safe because only an IRVar root names a local or parameter and visit judges the write itself via targetBase/prov |
| src/OptimizeAnalysis.fs | `writeAnalyzer/prov` | 34 | 3 | whitelist -- storage provenance of a value (params, locals, views, branches, lets, fresh pools); default {External = true} = "may be outside storage", safe because writeAnalyzer then counts a write through it as observable |
| src/OptimizeAnalysis.fs | `writeAnalyzer/targetBase` | 4 | 3 | spine -- strips element/field/projection steps off an assignment target; default other = "the base", safe because visit hands it to prov, which answers External for any base it cannot prove fresh |
| src/OptimizeAnalysis.fs | `writeAnalyzer/throughCells` | 5 | 3 | spine -- the element, field and projection steps of an assignment target; default false = "no step reads an array's cell", safe because the walk ends at the target's root, which visit then judges by itself |
| src/OptimizeAnalysis.fs | `writeAnalyzer/visit` | 79 | 2 | exhaustive (no default arm) |
| src/OptimizeAnalysis.fs | `writeAnalyzer/callAt` | 19 | 3 | whitelist -- resolved callee / callback candidates / combinator heads of a call; default = "unresolved head", safe because it adds External whenever facts.UnknownIsWrite, which every WriteFacts builder sets |
| src/OptimizeAnalysis.fs | `writeAnalyzer/kernelRef` | 15 | 3 | whitelist -- a name resolving to a callable or callback; default false = "not judged as a callable", safe because visit then counts a function-typed name as a write and chases a data name's outer deferred value |
| src/OptimizeAnalysis.fs | `callbackTable/scan` | 30 | 2 | generic descent |
| src/OptimizeAnalysis.fs | `callbackTable/eval` | 42 | 3 | evaluator -- abstract function values for callbackTable; default = resolve, else fvTop for any value that may hold a function, safe because fvTop makes the callback unknown and Callbacks then answers None (UnknownIsWrite) |
| src/OptimizeAnalysis.fs | `retentionAnalyzer/memberOfFrame` | 5 | 3 | spine -- a member of a tuple or struct down to the name that holds it; default false = "somebody else's storage", safe because the store then counts as kept |
| src/OptimizeAnalysis.fs | `retentionAnalyzer/visit` | 61 | 2 | exhaustive (no default arm) |
| src/OptimizeAnalysis.fs | `retentionAnalyzer/callAt` | 10 | 3 | whitelist -- retaining callee / callback candidates / combinator heads; default = found when an unresolved head gets a storage-bearing argument (the documented fail-closed rule), and visit walks the head itself afterwards |
| src/OptimizeAnalysis.fs | `retentionAnalyzer/kernelRef` | 13 | 3 | whitelist -- callable reference in a kernel slot; default false = "not a callable", safe because walk then sets found for a function-typed name and chases a data name's outer deferred value; an unresolved callback candidate sets found |
| src/OptimizeAnalysis.fs | `scheduleFactsWith/chaseAlias` | 7 | 3 | spine -- follows let f = g aliases to a callee; default e = "end of chain", safe because resolve then answers None and scheduleFactsWith's UnknownIsWrite = true counts the call as a write |
| src/OptimizeAnalysis.fs | `scheduleHasLifetimeBarrierIn/go` | 15 | 2 | generic descent |
| src/OptimizeAssemblyDest.fs | `planAssemblyDest/go` | 4 | 3 | spine -- a binding's let spine to its tail; default (lets, tail) = "end of spine", safe because planAssemblyDest plans only a tail that is a transpose / stack / join and ignores any other |
| src/OptimizeBlockedSweep.fs | `planBlockedSweeps/leavesOf` | 4 | 3 | spine -- a join's leaves; default [other] = "one leaf", safe because consumerOf admits only plain applies |
| src/OptimizeBlockedSweep.fs | `planBlockedSweeps/spine` | 4 | 3 | spine -- a body's let spine as statements; default = "end of the spine": the tail only reads |
| src/OptimizeCallElision.fs | `elideCallsModule/rootVar` | 5 | 3 | spine -- assignment target's root id for the assigned census; default None = "no id of this module", safe because only an IRVar root can name a binding the mutArg and ecResultNotAssigned checks ask about |
| src/OptimizeCallElision.fs | `elideCallsModule/plainExtent` | 10 | 3 | whitelist -- extent forms that cannot fail or write (literals, non-callable non-deferred names, extent reads, + - * and negation); default false, safe because ecJudge then declines the callee's map |
| src/OptimizeCallElision.fs | `elideCallsModule/countCalls` | 4 | 2 | generic descent |
| src/OptimizeCallElision.fs | `elideCallsModule/unroll` | 4 | 3 | spine -- a body's let spine; default ([], t) = "the tail", safe because ecJudge requires the tail to be a map (ecSpineMap) and audits every peeled let (ecLetProblem); processSpine reaches other tails through nest |
| src/OptimizeCallElision.fs | `elideCallsModule/foldsOf` | 8 | 2 | generic descent |
| src/OptimizeCallElision.fs | `elideCallsModule/nest` | 6 | 3 | spine -- enters nested statement spines (a let value, if arms, match arms); default v unchanged = "no spine here", safe because call elision is optional: an unvisited call keeps its ordinary call |
| src/OptimizeCallElision.fs | `foldCalleeBody/over` | 38 | 3 | whitelist -- total scalar arithmetic over one fold of the parameter; default None = "not such a body", so the call stays |
| src/OptimizeCallElision.fs | `foldNestsModule/loops` | 5 | 3 | spine -- follows one nest of counted loops down to its single assignment; default None = "not such a nest", safe because the nest then stays as written |
| src/OptimizeCompactRows.fs | `planCompactRowClasses/chain` | 4 | 3 | spine -- a let chain's statements; default [] = "end of chain", safe because planChain pairs a producer only with a later let of the same chain and audits every let between them |
| src/OptimizeCompaction.fs | `fuseSelectedTerminalModule/total` | 13 | finding | K10b-F4 |
| src/OptimizeCompaction.fs | `cfPositionsDemand/scan` | 27 | 2 | generic descent |
| src/OptimizeCompaction.fs | `cfPositionsDemand/scanMapRest` | 10 | 2 | exhaustive (no default arm) |
| src/OptimizeCompaction.fs | `planCompactionFusion/ok` | 17 | 3 | whitelist -- certified contains-probes under && \\|\\| ! if; default = totalScalar or fail, safe because probeCertificate then returns Error and predicateAdmission declines the shared selection |
| src/OptimizeCompaction.fs | `planCompactionFusion/stableExtentExpr` | 8 | 2 | generic descent |
| src/OptimizeCompaction.fs | `planCompactionFusion/shapeRoot` | 19 | 3 | spine -- follows never-assigned pointwise maps to their shape root; default id = "its own root", safe because two sources then share a root only when they are one binding, so G283's shape agreement stays unproved |
| src/OptimizeComputeElision.fs | `gatherTerminalCertificate/stripCastChecks` | 6 | 2 | generic descent |
| src/OptimizeComputeElision.fs | `ceRenamedBinderCaptured/reach` | 13 | 2 | generic descent |
| src/OptimizeComputeElision.fs | `elideSingleConsumerComputesModule/rootVar` | 5 | 3 | spine -- assignment target's root id for the assigned census; default None = "no id of this module", safe because only an IRVar root can name a let ceNotAssigned asks about |
| src/OptimizeComputeElision.fs | `elideSingleConsumerComputesModule/plainExtent` | 10 | 3 | whitelist -- extent forms that cannot fail or write (literals, non-callable non-deferred names, extent reads, + - * and negation); default false, safe because the producer admission (and innerProducerOk) then declines |
| src/OptimizeComputeElision.fs | `elideSingleConsumerComputesModule/descend` | 6 | 3 | spine -- enters nested spines (let, if arms, match arms); default e unchanged = "no spine", safe because compute elision is optional: an unvisited \\|> compute stays materialized |
| src/OptimizeComputeElision.fs | `elideSingleConsumerComputesModule/processSpine` | 317 | 3 | spine -- one let spine's compute-to-consumer candidates; every unlisted let value, consumer or operand shape declines or keeps the statement as written, so the default is "no elision" |
| src/OptimizeComputeElision.fs | `elideSingleConsumerComputesModule/flatten#1` | 4 | 3 | spine -- a let spine to its tail; default (lets, t) = "the tail", safe because processSpine drops only a let it proved, rewrites the tail only as that let's consumer and rebuilds the chain on it |
| src/OptimizeComputeElision.fs | `elideSingleConsumerComputesModule/flatten#2` | 4 | 3 | spine -- the rebuilt top-level spine's lets; default [] = "the IRLit false sentinel tail", safe because the spine is built over that sentinel and processSpine never rewrites a tail that reads nothing |
| src/OptimizeCopyElision.fs | `storeRoot` | 5 | 3 | spine -- an assignment target down to its name; default None = "no name", which declines |
| src/OptimizeCopyElision.fs | `elideLocalCopies/storesWithin` | 24 | 3 | channel -- the bodies of the callables an expression names; the expression itself is walked whole (iterIRExpr), so the default is "this node stores nothing" |
| src/OptimizeCopyElision.fs | `elideLocalCopies/distance` | 11 | 2 | generic descent |
| src/OptimizeCopyElision.fs | `elideLocalCopies/apart` | 19 | 2 | generic descent |
| src/OptimizeCse.fs | `cseModule/unroll` | 9 | 3 | spine -- a body's let spine, nested let values flattened in order; default ([], e) = "the return value", safe because rewriteBody shares values only among the listed lets and rebuilds them in front of the return |
| src/OptimizeDecompact.fs | `decompactRowFoldModule/rootOf` | 5 | 3 | spine -- assignment target's root id for assignedAnywhere; default None = "no id here", safe because only an IRVar root can name the body let dcBodyLetNotAssigned asks about |
| src/OptimizeDecompact.fs | `decompactRowFoldModule/go` | 57 | 3 | whitelist -- locates a pool / vector: a parameter, an alias of one, or an earlier \\|> compute / array-literal let; default answers None or an Error proof, so the decompaction host declines |
| src/OptimizeDecompact.fs | `decompactRowFoldModule/walk` | 13 | 3 | spine -- the function body's let spine to decompaction hosts; default tail unchanged = "not a host", safe because the rewrite is optional and the as-written decompaction stays |
| src/OptimizeEquiJoin.fs | `peelApply` | 6 | 3 | spine -- an outer product through \\|> compute / a trivial let t = apply; t; default None, safe because ejDenseShape / ejMaskShape then return Error and the equi-join plan declines |
| src/OptimizeEquiJoin.fs | `ejKeyKernel/conjuncts` | 4 | 3 | spine -- splits an && tree; default [e] = "one conjunct", safe because ejKeyKernel then requires one conjunct to be the key equality and the whole body to pass totalScalarOver |
| src/OptimizeEquiJoin.fs | `planEquiJoin/scan` | 34 | 2 | generic descent |
| src/OptimizeEquiJoin.fs | `planEquiJoin/lit` | 8 | 3 | evaluator -- wrapping Int64 literal arithmetic of a right key; default None = "not a literal", safe because literalKeys then gives no form and the evidence says the form is chosen at run time |
| src/OptimizeEscape.fs | `isNumberOf` | 73 | 3 | whitelist -- forms whose own type is their value's; default false = "it may hold storage", which declines |
| src/OptimizeEscape.fs | `isNumberOf/boundTo` | 12 | 3 | spine -- a name to its values, a block to its last value; default Some [ x ] = "itself", which the callers judge by its kind |
| src/OptimizeEscape.fs | `holds` | 10 | 3 | whitelist -- numbers and stored fresh arrays hold nothing (a call may hand back its argument); default = "holds what it names", which declines |
| src/OptimizeEscape.fs | `copyIsReal/arrayOf` | 5 | 3 | spine -- a stored cell down to the array's name; default None = "no name", no write that forces the copy |
| src/OptimizeEscape.fs | `escapeOf/kernel` | 7 | 2 | exhaustive (no default arm) |
| src/OptimizeEscape.fs | `escapeOf/left` | 22 | 2 | generic descent |
| src/OptimizeGroupAgg.fs | `planGroupAggregate/spineOf` | 4 | 3 | spine -- a function body's top-level let chain; default = end of chain, safe because a grouping, group_by or peel off it declines and use counts are taken over the whole program (countProgram) |
| src/OptimizeGuardRing.fs | `chainOf` | 4 | 3 | spine -- a let chain down to its value; default = "end of the chain", safe because tryRing then matches the value's own shape or gives up |
| src/OptimizeGuardRing.fs | `guardRingModule/seedUse` | 11 | 3 | whitelist -- the statements ahead of the loop that name the trajectory; default () = "does not name it" (namesIn walked all of it), safe because nothing in it can read or write a row |
| src/OptimizeGuardRing.fs | `guardRingModule/stepUse` | 14 | 2 | generic descent |
| src/OptimizeGuardRing.fs | `guardRingModule/use'` | 10 | 2 | generic descent |
| src/OptimizeGuardRing.fs | `guardRingModule/restUse` | 9 | 2 | generic descent |
| src/OptimizeGuardRing.fs | `guardRingModule/rw` | 10 | 2 | generic descent |
| src/OptimizeHoist.fs | `hoistKernelInvariantsModule/mulRooted` | 5 | 3 | spine -- follows negation to the head: a product or power; default false = "head is not a product", true of every other head by definition, so admit's contraction-adjacency rule (no product-rooted hoist) holds |
| src/OptimizeHoist.fs | `hoistKernelInvariantsModule/inlineSafe` | 10 | 3 | whitelist -- forms that render as one C++ expression; default false, safe because planFor then binds the value through a nullary helper lambda, the general route |
| src/OptimizeHoist.fs | `hoistKernelInvariantsModule/go#1` | 14 | 3 | evaluator -- evidence text of a hoisted value; default ".." = "elided", display only (the invariant-hoist decision evidence), never code |
| src/OptimizeHoist.fs | `hoistKernelInvariantsModule/rw` | 40 | 2 | exhaustive (no default arm) |
| src/OptimizeHoist.fs | `hoistKernelInvariantsModule/peel` | 4 | 3 | spine -- the hoisted lets rw put in front of a let value; default (acc, v) = "first non-hoisted node", safe because only ids in hoistedIds move and any other let stays where it is |
| src/OptimizeHoist.fs | `hoistKernelInvariantsModule/rwChildren` | 4 | 2 | generic descent |
| src/OptimizeHoist.fs | `hoistKernelInvariantsModule/planFor` | 284 | 3 | whitelist -- plans the hoist of one kernel's admitted invariant values (admit / closedOver chose them); its defaults are "no plan" (None), the run-time extent read, or the provenance kept, so an unlisted value stays in the kernel as written |
| src/OptimizeHoist.fs | `hoistKernelInvariantsModule/go#2` | 6 | 2 | generic descent |
| src/OptimizeHoist.fs | `hoistKernelInvariantsModule/walk` | 27 | 3 | spine -- strict positions in evaluation order for hoist candidates; default = no descent, abortSeen set if e may abort, safe because nothing inside is hoisted and a later failing candidate stays in the kernel (G152) |
| src/OptimizeHoist.fs | `hoistKernelInvariantsModule/replaceAll` | 7 | 2 | generic descent |
| src/OptimizeHotRow.fs | `planHotRowFolds/planChain` | 160 | 3 | spine -- producer / consumer pairs of a let chain; unlisted producers, consumers and fold result types decline or plan nothing, so the default is "no hot-row schedule" |
| src/OptimizeHotRow.fs | `planHotRowFolds/chain` | 4 | 3 | spine -- a let chain's statements; default [] = "end of chain", safe because planChain pairs a producer only with a later let of the same chain and audits every let between them |
| src/OptimizeJoinAgg.fs | `planJoinAggregate/literalSeed` | 5 | 3 | whitelist -- a literal, through negation and casts; default false = "not a literal", safe because the fold then walks the probe at its own site, where its seed is evaluated |
| src/OptimizeLateRewrites.fs | `floatComputedBlocksModule/chain` | 4 | 3 | spine -- splits a let chain into (lets, final value); default ([], fin) = "end of the chain", safe because floatComputedBlocksModule.spine floats only when fin is a computed map and every let holds no storage, else keeps the block |
| src/OptimizeLateRewrites.fs | `floatComputedBlocksModule/spine` | 11 | 3 | spine -- follows a callable body's let spine looking for let u = <block>; default other = "end of the spine", returned unchanged, safe because floatComputedBlocksModule only moves statements it matched (no float = as written) |
| src/OptimizeLateRewrites.fs | `elideJoinProducersModule/bumpVars` | 4 | 2 | generic descent |
| src/OptimizeLateRewrites.fs | `elideJoinProducersModule/spine` | 4 | 3 | spine -- collects the body's let spine as statements; default (stmts, tail) = "end of the spine", safe because processBody counts every reference over the whole body (countRefs, embeddedExtentExprs) and declines a join read in the tail |
| src/OptimizeLateRewrites.fs | `elideJoinProducersModule/rebuild` | 7 | 3 | spine -- rewrites lets keyed in rewrites along the same let spine processBody's spine walked; default tail = "end of the spine", safe because every key was taken from that spine's statements, so none lies beyond the tail |
| src/OptimizeMemberHoist.fs | `planMembershipHoist/lit` | 8 | 3 | evaluator -- evaluates integer literals and their wrapping + - * and negation; default None = "not a static key", safe because literalKeys then reports the run-time chooser (repLine) and staticM falls back to the static extent or a run-time M |
| src/OptimizeOrbit.fs | `planOrbitPull/chain` | 4 | 3 | spine -- collects a body's let spine as items for planChain; default [] = "end of the spine", safe because a walk off the spine gets no OrbitPullTable audit and the C++ orbit pull (CodeGenBinding) declines an unaudited walk ("unknown declines") |
| src/OptimizePoolReuse.fs | `planPoolReuse/unroll` | 9 | 3 | spine -- flattens the body's let spine (inner let chains hoisted) into positions; default ([], e) = "end of the spine", safe because planPoolReuse adds the tail as a position and refsOf reads each position's whole tree, extents and captures |
| src/OptimizePrivateMemo.fs | `freshResult` | 16 | 3 | whitelist -- the forms proved to allocate their own result, with isFreshPoolFormWith as the base; default false = "not proved fresh", safe because the gate then counts the callable as an unsafe storage escape and (with any write in the program) declines every memo |
| src/OptimizePrivateMemo.fs | `planModuleFull/binderTotal` | 64 | 3 | whitelist -- a deferred binder whose whole fill is proved unable to fail (an alias of a total one, or a map whose kernel Blade.IRTotality.auditModuleMap admits over operands proved stored (storedArrayProof, evaluatedAtBinding) / total deferred / plain ranges with literal or stored-scalar bounds, every array the kernel captures total or proved stored too -- the Lowering binderTotal reading); default false = "may fail", safe because the fill then stays lazy or locked at the first executed use (never eager) |
| src/OptimizePrivateMemo.fs | `planModuleFull/boundOk` | 7 | 3 | whitelist -- a range bound proved unable to fail (literals, evaluated names, stored arrays' lengths, their sums and products); default false = "may fail", safe because the slot then stays lazy or locked |
| src/OptimizePrivateSpool.fs | `scalarBody` | 6 | 3 | whitelist -- admits Float64 literals, listed Float64 vars and + - * / and negation of them; default false = "not admitted", safe because tryPlan's kernel pattern then fails and the private spool plan is not formed |
| src/OptimizeRanges.fs | `intervalOf` | 59 | 3 | evaluator -- integer interval arithmetic; default = the range of the node's own type (or None), which holds for every value of it |
| src/OptimizeRanges.fs | `narrow` | 25 | 3 | spine -- pushes a bound through x + c to a name; default = the environment unchanged, a fact not used |
| src/OptimizeRanges.fs | `assume` | 24 | 3 | evaluator -- the facts of a condition; default = the environment unchanged, a fact not used |
| src/OptimizeRanges.fs | `decide` | 25 | 3 | evaluator -- a condition's truth; default None = undecided, so the check stays |
| src/OptimizeRanges.fs | `assignedNames/rootOf` | 6 | 2 | generic descent |
| src/OptimizeRanges.fs | `walk` | 58 | 2 | generic descent |
| src/OptimizeRecFold.fs | `wrAuditRegion/walk` | 39 | 2 | generic descent |
| src/OptimizeRecFold.fs | `wrTryRegion/find` | 30 | 2 | generic descent |
| src/OptimizeRecFold.fs | `wrTryRegion/go` | 7 | 2 | generic descent |
| src/OptimizeRecFold.fs | `wrTryRegion/closed` | 11 | 3 | whitelist -- admits a seed of literals, scalar names bound before the recursion and never assigned, arithmetic and if; default false = "not closed", safe because seedOk then fails and wrTryRegion's admit declines the fold |
| src/OptimizeRecFold.fs | `windowRecFoldsModule/chainOf` | 4 | 3 | spine -- splits a let chain into (statements, final value); default ([], e) = "end of the chain", safe because each caller (wrTryRegion, wrAuditRegion, the interval upTo) matches the final value's shape or includes it, else declines |
| src/OptimizeRecFold.fs | `windowRecFoldsModule/simple` | 6 | 3 | whitelist -- admits type-carried extents of literals, names and scalar arithmetic; default false = "computes", safe because typeCarriedSimple then fails and wrTryRegion's typesQuiet declines the ring |
| src/OptimizeRecFold.fs | `windowRecFoldsModule/visit` | 16 | 2 | generic descent |
| src/OptimizeRecFold.fs | `windowRecFoldsModule/constInt` | 13 | 3 | whitelist -- evaluates literals, integer constants, + - *, integer casts and lets of those; default None = "not a constant", safe because the caller then keeps the subscript and its check |
| src/OptimizeRecFold.fs | `windowRecFoldsModule/constTrue` | 8 | 3 | whitelist -- evaluates && and the two comparisons of a range check over constInt; default false = "not proved", safe because the subscript then keeps its check |
| src/OptimizeRecFold.fs | `windowRecFoldsModule/go` | 8 | 3 | spine -- a checked subscript's lets and checks down to its value; default constInt = None for another form, safe because the subscript then stays as written |
| src/OptimizeRecFold.fs | `windowRecFoldsModule/rw` | 19 | 2 | exhaustive (no default arm) |
| src/OptimizeRecFold.fs | `windowRecFoldsModule/descend` | 5 | 3 | spine -- after a ring rewrite, follows the new prefix lets to the trajectory's own let to keep rewriting its tail; default x = "not found", safe because windowRecFoldsModule then leaves that tail as written (no further ring) |
| src/OptimizeRecFold.fs | `windowRecFoldsModule/rwInner` | 5 | 2 | generic descent |
| src/OptimizeRecompute.fs | `selectRecomputeModule/rootVar` | 5 | 3 | spine -- follows an assignment target through index, field and projection to its named root; default None = "no root", safe because selectRecomputeModule's reference census (rcReadOnlyInBlock, classify) still counts that target's IRVar and declines, and the interval write check runs |
| src/OptimizeRecompute.fs | `selectRecomputeModule/fusedLeaves` | 4 | 3 | evaluator -- counts the leaves a fused nest reads per operand, splicing computed maps; default 1 = "one unspliced leaf", safe because it only sizes the fan-in cap, fusion applies its own cap and recordRecomputeMapOutcomes checks the realized form |
| src/OptimizeRecompute.fs | `selectRecomputeModule/plainExtent` | 10 | 3 | whitelist -- admits extents of literals, non-deferred scalar names, extent reads and + - * of them; default false = "not plain", safe because selectRecomputeModule's producer admission then declines the recompute |
| src/OptimizeRecompute.fs | `selectRecomputeModule/descend` | 6 | 3 | spine -- follows let spines and if / match arms to plan recomputes; default e = "no spine here", returned unchanged, safe because selectRecomputeModule only rewrites spines it planned (no plan = as written) |
| src/OptimizeRecompute.fs | `selectRecomputeModule/processSpine` | 155 | 3 | spine -- plans each computed let of a spine against its later readers; default arms decline a reader that is not a fold or pointwise map (classify) and skip a non-candidate let, safe because selectRecomputeModule then keeps the pool |
| src/OptimizeRecompute.fs | `selectRecomputeModule/flatten` | 4 | 3 | spine -- splits the spine into lets and tail; default (lets, t) = "end of the spine", safe because processSpine adds the tail to the readers and to the interval the write check audits |
| src/OptimizeRowDest.fs | `rowCopyNest/go` | 17 | 3 | whitelist -- the desugar's full row-copy nest, outermost loop in; default None = "not a row copy", safe because the copy is then emitted as written |
| src/OptimizeRowDest.fs | `planRowDest/apart` | 15 | 3 | whitelist -- rows the zero-history guard selects, names down to their values, values that name no alias; default false = "may be row n", safe because the plan declines and the copy stays |
| src/OptimizeRowDest.fs | `planRowDest/walk` | 26 | 2 | generic descent |
| src/OptimizeRowDest.fs | `planRowDest/atCall` | 5 | 3 | spine -- the step value's lets down to its call; default = "no call at the end", safe because the copy then stays |
| src/OptimizeRowDest.fs | `storeStackedRowsModule/chainOf` | 6 | 3 | spine -- a loop body's let chain down to its value; default = "end of the chain", safe because takeApart looks for a stack among the lets and otherwise returns the body unchanged |
| src/OptimizeRowDest.fs | `storeStackedRowsModule/reads` | 7 | 2 | generic descent |
| src/OptimizeRowDest.fs | `storeStackedRowsModule/rw` | 8 | 2 | generic descent |
| src/OptimizeSiblingFolds.fs | `sfWalk/go` | 31 | 3 | whitelist -- finds folds and calls in unconditional, once-evaluated positions; default e = "not a candidate position", returned unchanged, safe because discovery and rewrite share sfWalk's ordinals, so an unlisted fold is neither joined nor moved |
| src/OptimizeSiblingFolds.fs | `sfProcessRegion/structural` | 6 | finding | K10b-F3 |
| src/OptimizeSiblingFolds.fs | `shareSiblingFoldsModule/sfTotal` | 48 | finding | K10b-F4 |
| src/OptimizeSiblingFolds.fs | `shareSiblingFoldsModule/leavesOf` | 4 | 3 | spine -- splits an IRFusion tree into its leaves; default [x] = "one leaf", safe because sfAdmit and foldTotal accept only IRApplyCombinator plain leaves and decline any other leaf |
| src/OptimizeSiblingFolds.fs | `shareSiblingFoldsModule/noteFunctionUses` | 5 | 2 | generic descent |
| src/OptimizeSiblingFolds.fs | `shareSiblingFoldsModule/unrollSpine` | 6 | 3 | spine -- splits a let spine into (lets, final); default ([], e) = "end of the spine", safe because sfProcessRegion adds the final value as a statement and inlineJudge judges it with inlineValueOk |
| src/OptimizeSiblingMaps.fs | `planSiblingMaps/spine` | 4 | 3 | spine -- collects a function body's let spine as statements; default tail = "end of the spine", safe because planSiblingMaps' laterReaders reads the tail's references (reachRefs) |
| src/OptimizeSliceWrites.fs | `fuseSliceWritesModule/go` | 103 | 3 | evaluator -- expands a row slice to one cell expression (maps, lets, pointwise calls); default fail "the slice is not pointwise" = refusal, safe because the slice-write fusion then declines and keeps the row copy |
| src/OptimizeSliceWrites.fs | `fuseSliceWritesModule/isDeferredForm` | 7 | finding | K10b-F5 |
| src/OptimizeSliceWrites.fs | `fuseSliceWritesModule/moduleReadable` | 5 | 2 | exhaustive (no default arm) |
| src/OptimizeSliceWrites.fs | `fuseSliceWritesModule/rw` | 171 | 2 | generic descent |
| src/OptimizeSliceWrites.fs | `fuseSliceWritesModule/outsideOk` | 21 | 2 | exhaustive (no default arm) |
| src/OptimizeSliceWrites.fs | `fuseSliceWritesModule/walk` | 15 | 2 | generic descent |
| src/OptimizeSliceWrites.fs | `fuseSliceWritesModule/rwInner` | 8 | 2 | generic descent |
| src/OptimizeSliceWrites.fs | `storeLiteralRowsModule/literalTail` | 5 | 3 | spine -- a step value's lets down to its literal; default None = "no literal at the end", safe because the copy loop then stays |
| src/OptimizeSliceWrites.fs | `fuseRowFoldsModule/walk` | 10 | 2 | generic descent |
| src/OptimizeSliceWrites.fs | `fuseRowFoldsModule/chainOf` | 4 | 3 | spine -- splits a let chain into (statements, final value); default ([], e) = "end of the chain", safe because tryAt matches the final value and the last statement's shape (a buffer var, a for-range) or declines |
| src/OptimizeSliceWrites.fs | `fuseRowFoldsModule/unitTail` | 5 | 3 | whitelist -- admits a let chain ending in the unit literal; default false = "may stop early or yield a value", safe because tryAt's admission then declines the row-fold fusion |
| src/OptimizeSliceWrites.fs | `fuseRowFoldsModule/withUpdate` | 4 | 3 | spine -- follows the step's let chain to its tail and puts the fold update before it; default = the tail itself, safe because tryAt admits only a body whose unitTail is the unit literal |
| src/OptimizeSliceWrites.fs | `fuseRowFoldsModule/rw` | 15 | 2 | exhaustive (no default arm) |
| src/OptimizeSliceWrites.fs | `fuseRowFoldsModule/rwInner` | 5 | 2 | generic descent |
| src/OptimizeSmallStorage.fs | `decideSmallStorage/carrierOf` | 5 | 3 | spine -- a stored member down to the name that holds it; default None = "no name", an element store, which moves no pointer of the name |
| src/OptimizeSort.fs | `planSortForms/valueDeferred` | 10 | finding | K10b-F6 |
| src/OptimizeStorage.fs | `storedArrayProof/storageOf` | 29 | 3 | whitelist -- storedArrayProof itself: admits literal, compute, compound, eager set op, call result, matrix product, provider read, through earlier aliases; default Error = "not proved stored", every caller then declines |
| src/OptimizeStorage.fs | `evaluatedAtBinding/value` | 32 | 3 | whitelist -- a top-level value whose cells exist once its statement has run; default false = "not proved", safe because the private memo then keeps the slot lazy or locked |
| src/OptimizeStorage.fs | `builtToType/go` | 20 | 3 | whitelist -- a top-level array whose static extents are its cells' by construction; default false = "not proved", safe because the array-level and unnamed-slot proofs of IRTotality.auditModuleMap then refuse |
| src/OptimizeStorage.fs | `lengthSources/fixedExtent` | 7 | 3 | whitelist -- an extent whose value is the same at every evaluation (literals, names never bound again, their extents, arithmetic); default false = "may change", safe because two ranges then share no length source |
| src/OptimizeStorage.fs | `lengthSources/operandSource` | 5 | 3 | spine -- an operand to what fixes its length, through names (sourceOf) and ranges; default None = "no length source", safe because the lengths are then not proved equal and the map may fail |
| src/OptimizeStorage.fs | `runTimeLengths/axisOf` | 8 | 3 | whitelist -- a scalar bound to one axis's length, through aliases; default None = "some other number", safe because a range up to it is then not proved inside the array |
| src/OptimizeStorage.fs | `totalScalarOver/go` | 14 | 3 | whitelist -- admits parameters, literals, non-trapping binary ops, neg / not, if; default false = "not judged total", safe because compaction fusion's predicate admission and the hash equijoin's kernel admission then decline |
| src/OptimizeStorage.fs | `allocFreeScalar/go` | 16 | 3 | whitelist -- admits real / Bool literals, okVar names, non-trapping binary ops, neg / not, if; default false = "not allocation-free", safe because the certificate's callers then decline |
| src/OptimizeStreaming.fs | `planKeyedCellProjection/root` | 5 | 3 | spine -- follows an assignment target to its named root; default false = "root is not the read", safe because planKeyedCellProjection's census still counts that target's IRVar as a non-keyed use and kpKeyedOnly declines |
| src/OptimizeTranspose.fs | `freshRootForm` | 13 | 3 | whitelist -- admits array literals and fresh-pool forms (isFreshPoolFormWith) through a let prelude; default None = "not proved fresh", safe because freshStoredChain then declines and aliasPlanChain tries callRoot or declines |
| src/OptimizeTranspose.fs | `freshStoredChain/go` | 24 | 3 | whitelist -- follows earlier top-level aliases to a fresh root or provider read; defaults Error = "not proved fresh", safe because aliasPlanChain then tries callRoot, else declines (the copy stays) |
| src/OptimizeTranspose.fs | `aliasAnalysis/resolveId` | 8 | 2 | exhaustive (no default arm) |
| src/OptimizeTranspose.fs | `aliasAnalysis/codeIsNamed` | 13 | 2 | generic descent |
| src/OptimizeTranspose.fs | `tnfPeel/go` | 6 | 3 | spine -- peels transpose / negate / conjugate nodes off a chain; default (ops, b) = "the chain's base", safe because tnfRebuild puts the normal form back over that same base untouched |
| src/OptimizeTranspose.fs | `normalizeTransposesModule/visit` | 14 | 2 | generic descent |
| src/OptimizeTranspose.fs | `normalizeTransposesModule/scan` | 7 | 2 | generic descent |
| src/OptimizeTranspose.fs | `normalizeTransposesModule/go` | 155 | 2 | generic descent |
| src/OptimizeTranspose.fs | `aliasPlanChain/callRoot` | 40 | 3 | whitelist -- follows aliases to a call of a module callable or a non-fresh compute and computes its fail-closed reach; default None = "not admitted", safe because aliasPlanChain then returns freshStoredChain's Error (the copy stays) |
| src/OptimizeTranspose.fs | `aliasPlanChain/preludeBody` | 4 | 3 | spine -- follows let preludes to the value's own form; any other node is that form, which the match below admits only as a named call or a compute |
| src/OptimizeTranspose.fs | `planAliasElision/chainLets` | 4 | 3 | spine -- collects a binding's top-level let chain; default [] = "end of the chain", safe because planAliasElision plans only lets it lists, and an unlisted let keeps its copy-on-bind |
| src/OptimizeWrapSplit.fs | `affineOf` | 23 | 3 | evaluator -- the affine form of an integer expression; default None = "has none", safe because the site that asked then stays as written |
| src/OptimizeWrapSplit.fs | `specialize/go` | 53 | 2 | generic descent |
| src/OrbitFold.fs | `pureScalarBody` | 25 | 3 | whitelist -- admits a pure scalar function of the read (lit, read var, bound/scalar names, ops, if, let, fma); default Some reason = refusal, so the orbit-class fold declines |
| src/OrbitFold.fs | `parityOf` | 30 | 2 | generic descent |
| src/OrbitFold.fs | `recogniseWalk/collect` | 12 | 3 | spine -- follows nested level folds; default (List.rev acc, body) = "innermost body", which pureScalarBody / strictWalk then audit in full |
| src/OrbitFold.fs | `readsEveryCell` | 10 | 3 | whitelist -- the read on a path every evaluation takes; default false = "maybe not read", safe because the walk is then kept as written |
| src/OrbitFold.fs | `walkKernels` | 7 | 3 | spine -- follows the nested level folds recogniseWalk accepted; default [] = "no kernel here", safe because a lane that finds no served kernel keeps the logical walk |
| src/OrbitFold.fs | `readBackHelpers/back` | 6 | 2 | generic descent |
| src/OrbitFold.fs | `strictWalk` | 35 | 3 | whitelist -- structural scatter whitelist collecting free scalars; default Some reason = refusal, so the strict plan declines (no unlisted node reaches emission uncollected) |
| src/PackedBlocks.fs | `flatRead/named` | 9 | 3 | rule -- a coordinate that is no name, literal or key tuple; default = a let holds it whole, safe because nothing in it is skipped or read twice |
| src/PackedBlocks.fs | `rewrite` | 29 | 2 | generic descent |
| src/SameCellReturn.fs | `certify/spine` | 6 | 3 | spine -- follows cl.Body's IRLet chain; default ([], tail) = "end of chain", safe because certify admits only one computed same-cell map tail, else `require false` |
| src/SameCellReturn.fs | `certify/scalar` | 6 | 3 | whitelist -- admits float literals, Float64 vars in scope and + - *; default false = "not closed scalar", safe because kernel and the observation check in certify then fail the certificate |
| src/StructuralReplay.fs | `peel/loop` | 6 | 3 | spine -- stop at the first non-transform and check the leaf independently. |
| src/TileKey.fs | `expr` | 72 | 2 | exhaustive (no default arm) |
| src/TransposeReplay.fs | `project/walk` | 26 | 3 | spine -- reject anything other than transposes ending at a dense variable. |
| src/TransposeReplay.fs | `payloadSide/walk` | 15 | 3 | spine -- recognize just the stored payload actions for this representation. |

<!-- END GENERATED -->

## Converted (state 1)

| file | function | was | now | note |
|---|---|---|---|---|
| src/IR.fs | `betaReduceFunctorWrapper/subst` | 12 hand-written arms, `\| _ -> expr` | `rewriteTopDown` | finding K10-F1: a `<$>` stage whose lambda body holds the parameter under an unlisted node (a `match`) left it unbound, BL9002 (tests/corpus/stage-zero/125) |
| src/Lowering.fs | `forceEffectfulModuleLets/spine` | the statement spine (let / if / for / match), `\| _ -> e` | generic descent (state 2) | finding K10-F5: a writing map bound in a block in an expression position at module level stayed deferred (G45), BL9002 in C++ (tests/corpus/loops/946) |
| src/Lowering.fs | `forceBareCombinatorLetsExcept` | the statement spine (let / if / for / match), `\| _ -> expr` | generic descent (state 2) | finding K10-F11: a writing map bound in a block in a fold seed of a function body ran once per read in the interpreter (probes in the K10 scratch notes); the C++ lane's refusal of that program is F13 |
