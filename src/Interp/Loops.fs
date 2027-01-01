// Blade tree-walking interpreter: loop-nest interpreter (Milestone M2).
//
// The heart of M2: turns the deferred/force combinator algebra and the dense
// loop-nest / reduction machinery into runtime Values that byte-match the
// compiled C++ (the differential gate). Anti-drift invariant: this module
// consumes the same `LoopNestCodeGen` structure CodeGen renders, built by
// calling `IRStorage.buildLoopNestCodeGen` directly (never re-derived), so
// iteration order, bound formulas (Extent - SumDeps - Strict), per-level
// element peeling, and reduction seed/order/empty semantics cannot diverge
// from the compiled binary.
//
// Ground truth (line refs to the scout-time tree): genApplyCombinator
// (CodeGen.fs:5427), genLoopNestStreamed (3599), genElementBindingNew (2944),
// genForLoopHeader/genLoopBoundExpr (3381/3344), genComputeBinding +
// resolveComputation + applyFunctorWrappers (7473/7480/7534),
// genReduceBinding (8619), genReduceComputeBinding (8714), genParallelTree
// (6749), buildLoopNestCodeGen (IR.fs:2824).
//
// AsyncLocal DOES flow into Runtime.runOnLargeStack's worker thread
// (ExecutionContext capture on Thread.Start), and a set on the worker is
// visible within that worker synchronously. `withCallablesContext` installs
// the module's callables table via IR.setCallablesContext; Run.fs wraps the
// whole run in it on the worker thread, so buildLoopNestCodeGen's
// resolveKernel always resolves.
//
// Compiled after Interp/Core.fs (Core.evalExpr, InterpState, InterpHooks)
// and Interp/ArrayOps.fs (dense storage primitives), before Interp/Print.fs.
// Run.fs installs { EvalArrayNode = evalArrayNode; Force = force;
// ForceCell = forceCell } into InterpState.Hooks.
module Blade.Interp.Loops

open System.Collections.Generic
open Blade.Types
open Blade.IR
open Blade.IRLoopStructure
open Blade.IRStorage
open Blade.IRLift
open Blade.IRMono
open Blade.IRPrint
open Blade.IRValidate
open Blade.Interp.Value
open Blade.Interp.Core

module N = Blade.Interp.Numerics
module A = Blade.Interp.ArrayOps

// AnalysisContext install (buildLoopNestCodeGen's resolveKernel dependency).

/// Install the module's callables table into the AsyncLocal AnalysisContext for
/// the duration of `f`, restoring the prior context afterward. MUST wrap every
/// entry point that reaches buildLoopNestCodeGen (resolveKernel reads the table).
/// Run.fs calls this once around the whole run on the large-stack worker thread.
let withCallablesContext (modul: IRModule) (f: unit -> 'a) : 'a =
    let table = buildCallablesTableForModule modul
    let prev = setCallablesContext table
    try f ()
    finally restoreAnalysisContext prev

// Small value coercions (local mirrors of Core's private ones).

let private toI64 (v: Value) : int64 =
    match v with
    | VInt n -> n | VInt32 n -> int64 n | VNat64 n -> int64 n
    | VFloat f -> int64 f | VFloat32 f -> int64 (float f)
    | VBool b -> (if b then 1L else 0L)
    | VChar c -> int64 (int c)
    | _ -> 0L

/// C++ truthiness of a kernel value for `<|>` (choice) and guard: `x != 0`.
let private isNonZero (v: Value) : bool =
    match v with
    | VBool b -> b
    | VInt n -> n <> 0L
    | VInt32 n -> n <> 0
    | VNat32 n -> n <> 0u
    | VNat64 n -> n <> 0UL
    | VFloat f -> f <> 0.0
    | VFloat32 f -> f <> 0.0f
    | VComplex (r, i) -> r <> 0.0 || i <> 0.0
    | VComplex64 (r, i) -> r <> 0.0f || i <> 0.0f
    | _ -> false

/// The zero seed of a scalar element type -- mirrors `T name = 0;` (the scalar
/// accumulator declaration in genApplyCombinator's IRTScalar branch). At the
/// element's WIDTH: a Float32 accumulator seeded with a double zero would run
/// its whole chain in double.
let private zeroOfElem (et: ElemType) : Value =
    match et with
    | ETInt64 -> VInt 0L
    | ETInt32 -> VInt32 0
    | ETNat32 -> VNat32 0u
    | ETNat64 -> VNat64 0UL
    | ETBool -> VBool false
    | ETComplex128 -> VComplex (0.0, 0.0)
    | ETComplex64 -> VComplex64 (0.0f, 0.0f)
    | ETFloat32 -> VFloat32 0.0f
    | _ -> VFloat 0.0

let private nodeCase (e: IRExpr) : string =
    let case, _ = Microsoft.FSharp.Reflection.FSharpValue.GetUnionFields(e, typeof<IRExpr>)
    case.Name

/// Count the fully-flattened tuple leaves of a Value (mirrors Core.countLeaves /
/// IR.flattenTupleLeaves: only VTuple recurses; every other value is one leaf).
let rec private countLeaves (v: Value) : int =
    match v with
    | VTuple els -> els |> Array.sumBy countLeaves
    | _ -> 1

/// Project element `i` from a (forced) tuple value -- structural (get<i>) or
/// flat (leaf of the fully-flattened tuple). Mirrors Core.projectStruct / projectFlat.
let rec private projectValue (v: Value) (i: int) (isFlat: bool) : Value =
    if not isFlat then
        match v with
        | VTuple els when i >= 0 && i < els.Length -> els[i]
        | _ -> raise (InterpUnsupported "tuple projection of a non-tuple (deferred tuple did not force to a VTuple)")
    else
        match v with
        | VTuple els ->
            let mutable offset = 0
            let mutable result = None
            let mutable k = 0
            while result.IsNone && k < els.Length do
                let c = countLeaves (els[k])
                if i < offset + c then
                    match els[k] with
                    | VTuple _ -> result <- Some (projectValue (els[k]) (i - offset) true)
                    | leaf -> result <- Some leaf
                offset <- offset + c
                k <- k + 1
            match result with
            | Some r -> r
            | None -> raise (InterpUnsupported "flat tuple projection index out of range")
        | leaf -> leaf

// Nest input sources + output sinks.

/// A resolved input to a nest, keyed by ArrayPosition. Virtual sources carry no
/// store: their element values are computed from the loop index at peel time.
type private ArraySource =
    | SReal of BladeArray
    | SVirtual

/// Output sink for interpretNest: dense cell writes (array output) OR a scalar
/// fold accumulator (scalar-output apply, or a reduce-over-computation leaf).
type private OutTarget =
    | OutArray of BladeArray
    | OutFold of acc: ValueRef * wrapper: (Value -> Value -> Value)
    /// ARRAY-VALUED KERNEL RETURN (stage S3, manifestation M-C): the kernel
    /// produces a whole ROW per iterated cell, so the output's rank exceeds the
    /// nest depth and each store writes `rowRank` trailing coordinates at once.
    /// The compiled twin copies the returned pool into the output row; here the
    /// row's own cells are written through the same `writeCell` path, so the two
    /// lanes agree cell for cell rather than by construction.
    | OutArrayRows of BladeArray

// applyFunctorWrappers: the twin of CodeGenBinding.genComputeBinding's -- both
// run IR.composeFunctorWrappers (map fusion; over a Reynolds kernel the stack
// is the post-sum stage of an envelope, R20), registering the synthetic
// callables in the AnalysisContext the interpreter's own resolveKernel reads.
// Uses st.Builder for FreshId.

let private applyFunctorWrappers (st: InterpState) (info: ApplyInfo) (wrappers: IRExpr list) : ApplyInfo =
    if List.isEmpty wrappers then info
    else
        let (wrappedKernel, outputType) =
            composeFunctorWrappers (fun () -> st.Builder.FreshId()) info.Kernel info.OutputType wrappers
        { info with Kernel = wrappedKernel; OutputType = outputType }

// Input gating: mirrors CodeGen's ragged/grouped/compound/mpi refusals so
// the differential gate SKIP-UNSUPPORTEDs the exact categories CodeGen also gates.

let private raggedFamilyOrCompound (ix: IRIndexType) : bool =
    match ix.IxKind with
    | IxKRagged | IxKRaggedInline | IxKRaggedOpaque
    | IxKDep | IxKDepInner | IxKDepOuter
    | IxKGroupOuter | IxKGroupMember
    | IxKCompound | IxKCompoundDynamic | IxKSparse -> true
    | _ -> false

/// An axis whose extent varies PER ROW -- the storage hazard the gate exists
/// for (a placeholder inner extent the dense nest would read as a bound).
let private variesPerRow (ix: IRIndexType) : bool =
    match ix.IxKind with
    | IxKRagged | IxKRaggedInline | IxKRaggedOpaque | IxKGroupMember -> true
    | _ -> false

/// Is this operand index one the dense nest cannot iterate?
///
/// `IxKGroupOuter` is admitted when it appears ALONE in its operand, exactly as
/// CodeGen's `raggedStandardNestOperand` admits it: a group-DERIVED result
/// (`method_for(zip(ga, gb)) <@> <row-consuming kernel>`, its array-valued
/// sibling, `extents(gk)`) carries the group-outer provenance tag on axis 0 but
/// is a flat, rectangular array -- every extent real, no per-row length to
/// know about -- and both lanes iterate it as an ordinary dense operand. A
/// genuine `group_by` result always carries an `IxKGroupMember` inner axis
/// alongside, so it stays gated here (the peels take it before this point).
let private gatedInputIndex (at: IRArrayType) (ix: IRIndexType) : bool =
    match ix.IxKind with
    | IxKGroupOuter -> at.IndexTypes |> List.exists variesPerRow
    | _ -> raggedFamilyOrCompound ix

let private gateInputs (info: ApplyInfo) : unit =
    if info.ArrayTypes |> List.exists (fun at -> at.IndexTypes |> List.exists (gatedInputIndex at)) then
        raise (InterpUnsupported "apply over ragged/grouped/compound input (M2.7)")

/// THE CO-ITERATION EXTENT GUARD (BL8011) -- the interpreter twin of
/// CodeGenCuda.coIterationGuardLines, shared by the dense MAP arm and every
/// FOLD leg (gap G249): every REAL operand peeled at a co-iteration level must
/// have the level's extent (the first operand's) on the axis it is peeled
/// along, or the walk reads the shorter one past its end. Checked ONCE, after
/// the operands are resolved and the captures forced, before the first cell
/// (a fold: before its seed -- the operands are the fold's first stage).
/// G265 (c): a VIRTUAL RANGE operand takes part too, in any position, by its
/// extent `rangeExtent e` (the caller's: the map arm's per-application cache or
/// the literal; a fold leg only the literal -- a run-time range's fold holder
/// is G209's), so `zip(0..n, b)` and `zip(b, 0..n)` are compared like arrays.
let private coIterationGuard (bindings: LoopIndexBinding list) (inputs: Dictionary<int, ArraySource>)
                             (levelExtent: LoopIndexBinding -> int64 option)
                             (rangeExtent: ElementBinding -> int64 option) : unit =
    for b in bindings do
        match b.FusedRank, b.Elements with
        | None, e0 :: rest when not rest.IsEmpty ->
          let first =
              match e0.Virtual with
              | RealArray -> levelExtent b
              | VirtualRange _ -> rangeExtent e0
              | _ -> None
          match first with
          | None -> ()
          | Some bound ->
            for e in rest do
                match e.Virtual, inputs.TryGetValue e.ArrayPosition with
                | RealArray, (true, SReal a) when e.DimIndex < a.Extents.Length && a.Extents[e.DimIndex] <> bound ->
                    raise (InterpPanic ("BL8011", "co-iteration extent mismatch", None, 0))
                | VirtualRange _, _ ->
                    (match rangeExtent e with
                     | Some n when n <> bound -> raise (InterpPanic ("BL8011", "co-iteration extent mismatch", None, 0))
                     | _ -> ())
                | _ -> ()
        | _ -> ()

/// The LITERAL extent of a plain rank-1-slot range operand on an element's
/// axis (a halo window is excluded: it has its own guard).
let private rangeLiteralExtent (info: ApplyInfo) (e: ElementBinding) : int64 option =
    match List.tryItem e.ArrayPosition info.Arrays with
    | Some (IRRange (ixs, _)) when ixs |> List.forall (fun ix ->
                                    ix.IxKind = IxKPlain && ix.Rank = 1
                                    && (match ix.Tag with Some t -> not (t.StartsWith haloWinTagPrefix) | None -> true)) ->
        (match List.tryItem e.DimIndex ixs with
         | Some { Extent = IRLit (IRLitInt n) } -> Some n
         | _ -> None)
    | _ -> None

/// Does a range operand have a RUN-TIME bound (an extent or a start that is
/// not a literal) over plain rank-1 slots?
let private runtimeRangeOperand (ixs: IRIndexType list) (offset: IRExpr option) : bool =
    ixs |> List.forall (fun ix -> ix.Rank = 1)
    && (ixs |> List.exists (fun ix -> match ix.Extent with IRLit _ -> false | _ -> true)
        || offset |> Option.exists (fun o -> match o with IRLit _ -> false | _ -> true))

/// The nest read a range operand's start PER CELL from its expression; after
/// the operand stage evaluated it (evalRangeBounds), every element of that
/// operand reads the value.
let private patchRangeOffsets (cg: LoopNestCodeGen) (offs: Dictionary<int, int64>) : LoopNestCodeGen =
    if offs.Count = 0 then cg
    else
        { cg with
            Bindings =
                cg.Bindings |> List.map (fun b ->
                    { b with
                        Elements =
                            b.Elements |> List.map (fun e ->
                                match e.Virtual, offs.TryGetValue e.ArrayPosition with
                                | VirtualRange (Some _), (true, o) -> { e with Virtual = VirtualRange (Some (IRLit (IRLitInt o))) }
                                | _ -> e) }) }

// Binary fold resolution (reduce kernels / choice sections lower to callables).

/// The fold kernel of a `reduce` / `<&!>` leg, as a binary closure.
///
/// The SITE ENV is threaded for the same reason `resolveUnaryKernel` threads it:
/// `callCallable` passes NO captures and `evalCall` chains a callable's frame to
/// the module-global scope only, so a capture bound in an enclosing FUNCTION
/// frame is invisible. `function wsum(xs) = { let w = 2.0; reduce(xs, lambda(p,
/// q) -> p + w * q) }` captures `w` that way -- the compiled lane forwards it
/// through the kernel's capture list, and without this the interpreter died on
/// the unbound id (BL8004) while the compiled lane printed the answer. Kernels
/// that capture nothing bind an empty map and behave exactly as before.
let private resolveBinaryFold (st: InterpState) (env: Env) (kernel: IRExpr) : (Value -> Value -> Value) =
    match resolveKernel kernel with
    | Some rk when rk.Callable.Params.Length = 2 ->
        let callable = rk.Callable
        let caps =
            callable.Captures
            |> List.choose (fun c -> envTryFind env c.Id |> Option.map (fun cell -> (c.Id, cell)))
            |> Map.ofList
        (fun a b -> Core.evalCall st callable caps [a; b])
    // G260, round 4 wave 10: a kernel that is a FUNCTION VALUE no resolution
    // reaches (a closure held by a binding) is evaluated once and applied as
    // that value -- the compiled lane's fold over a closure-valued kernel
    | None when (match stripUnits (typeOf kernel) with FuncElem _ -> true | _ -> false) ->
        let fv = Core.evalExpr st env kernel
        (fun a b -> Core.applyValue st fv [a; b])
    | _ -> raise (InterpUnsupported "reduce/fold kernel does not resolve to a binary callable")

// Array literal -> dense BladeArray (Core.evalArrayLitNamed, which compares a
// computed row's lengths with the declared ones). Ragged/DepIdx literals gated.

let private evalArrayLit (st: InterpState) (env: Env) (elems: IRExpr list) (arrType: IRArrayType) : Value =
    if arrType.IndexTypes |> List.exists raggedFamilyOrCompound then
        raise (InterpUnsupported "ragged/depidx array literal (M2.7)")
    Core.evalArrayLitNamed st env "an array literal" elems arrType

// Forward declarations resolved via the recursive block below.

/// Public Force hook: drive a possibly-deferred Value to a concrete one.
let rec force (st: InterpState) (_env: Env) (v: Value) : Value = forceAt st false v

/// The ForceCell hook (Core's IRIndex with a scalar result): `force`, except
/// that a private-memo slot is read in place -- the read keeps nothing of it.
and forceCell (st: InterpState) (_env: Env) (v: Value) : Value = forceAt st true v

and private forceAt (st: InterpState) (cellRead: bool) (v: Value) : Value =
    match v with
    // READING B (BLADE_INTERP_READING=use): a suspension is evaluated afresh
    // at each use from the current inputs and never kept in its cell. Two uses
    // with no assignment between them read the same inputs, so the value of
    // the first is reused at the same write count (InterpState.ReadMemo) --
    // unless its own evaluation wrote, in which case each use re-runs it.
    | VDeferred (expr, denv) when st.Reading = ReadingAtUse ->
        (match st.ReadMemo.TryGetValue v with
         | true, struct (epoch, fv) when epoch = st.WriteEpoch -> fv
         | _ ->
            let epoch = st.WriteEpoch
            let fv =
                match st.DeferredBindingIndex.TryGetValue expr with
                | true, _ when st.FunctionCallDepth > 0 -> forceExpr st denv expr
                | true, _ ->
                    (match expr with
                     // a deferred alias: its source's value (evaluated afresh,
                     // the same rule), copied as the alias holds a copy
                     | IRVar (srcId, ty) when (match Blade.IR.stripUnits ty with ArrayElem _ -> true | _ -> false) ->
                         (match st.Global |> Option.bind (fun g -> envTryFind g srcId) with
                          | Some srcCell ->
                              (match force st denv srcCell.V with
                               | VArray ba -> VArray (copyBladeArray ba)
                               | VCompound cv -> VCompound { cv with Data = copyStore cv.Data }
                               | other -> other)
                          | None -> forceExpr st denv expr)
                     | _ -> forceExpr st denv expr)
                | _ -> forceExpr st denv expr
            if st.WriteEpoch = epoch then st.ReadMemo[v] <- struct (epoch, fv)
            fv)
    | VDeferred (expr, denv) ->
        // Forced-on-read auto-print parity: a payload that is a module-level
        // binding's Value node (hit in DeferredBindingIndex) means this force
        // materializes that binding "under its own name" -- the value-space
        // twin of CodeGen's forceDeferredArrayInput IRVar arm. Record the id
        // (Print adds it to the render list) and memoize into the root cell
        // so later consumers, and Print, see the materialized value, as the
        // C++ names the materialized array once. Sub-expression VDeferreds
        // miss the index and force as before; resolveComp/forceTreeShaped
        // peel through root VDeferreds without calling force, mirroring
        // resolveComputation's inline resolution (also non-materializing).
        (match st.DeferredBindingIndex.TryGetValue expr with
         // Inside a CALLABLE BODY -- a call or a kernel cell, of any callable
         // (gap G75, formalism 10.2; rule (c), L18): the compiled lanes
         // evaluate a module-level deferred map a function body forces
         // privately, inside the body -- block-scoped, never stored under its
         // own name, so never printed. The same here: no root-cell memo, no
         // registration; re-evaluated at each use unless the private memo
         // holds the map (privateEval).
         | true, id when st.FunctionCallDepth > 0 -> privateEval st denv expr id cellRead
         | true, id ->
             let fv =
                 match expr with
                 // A DEFERRED ALIAS (`let g2 = g`, gap G60): the same deferred
                 // value as its source, so the source is forced under ITS own
                 // name first (registered and memoized by this very function,
                 // recursively along a chain of aliases; one already forced is
                 // simply read), and the alias then holds an assignable COPY of
                 // those cells (CodeGen's genVarAliasBinding deep copy), so an
                 // element write through one name is not seen through the
                 // other. Both names print.
                 | IRVar (srcId, ty) when (match Blade.IR.stripUnits ty with ArrayElem _ -> true | _ -> false) ->
                     (match st.Global |> Option.bind (fun g -> envTryFind g srcId) with
                      | Some srcCell ->
                          (match force st denv srcCell.V with
                           | VArray ba -> VArray (copyBladeArray ba)
                           | VCompound cv -> VCompound { cv with Data = copyStore cv.Data }
                           | other -> other)
                      | None -> forceExpr st denv expr)
                 // the module-level force of a map a private use already holds
                 // in the memo takes the slot's value (EMISSION.md section 2:
                 // one slot, bound to the name; the print set is this force's)
                 | _ ->
                     match takeMemoSlot st id with
                     | Some held -> held
                     | None -> forceExpr st denv expr
             st.ForcedDeferred.Add id |> ignore
             (match st.Global with
              | Some g ->
                  (match envTryFind g id with
                   | Some cell -> cell.V <- fv
                   | None -> ())
              | None -> ())
             fv
         | _ -> forceExpr st denv expr)
    | other -> other

/// A PRIVATE USE of module map `id` (a forcing read inside a callable body):
/// evaluated afresh, as a named function body always evaluates it, unless the
/// private memo holds the map (InterpState.MemoPlans: the planner admitted
/// it). Then the first executed use fills the slot -- a failing fill raises
/// here, in this statement, and leaves no slot -- and a later use at the same
/// write count reads it: in place for one cell read, as a copy otherwise (a
/// whole value can be bound, returned, stored or written by its receiver, and
/// the slot must stay the map's value). EVERY array kind is kept (lead ruling
/// L25): a dense, compact (Sym / Antisym / Hermitian), wreath or ragged pool
/// (`copyBladeArray` copies the store whole, packed cells and signs as they
/// are), a compound or a sparse value (its cells copied; its index structure
/// -- mask, rank table, keys -- is built once and never written, so the copy
/// shares it). An evaluation that wrote, or a value that is not an array, is
/// not kept.
and private privateEval (st: InterpState) (denv: Env) (expr: IRExpr) (id: IRId) (cellRead: bool) : Value =
    if not (st.MemoPlans.Contains id) then forceExpr st denv expr
    else
        let handOut (held: Value) =
            if cellRead then held
            else
                match held with
                | VArray ba -> VArray (copyBladeArray ba)
                | VCompound cv -> VCompound { cv with Data = copyStore cv.Data }
                | VSparse sv -> VSparse { sv with Data = copyStore sv.Data }
                | held -> held
        match st.MemoSlots.TryGetValue id with
        | true, struct (filledAt, held) when filledAt = st.WriteEpoch -> handOut held
        | _ ->
            let before = st.WriteEpoch
            match forceExpr st denv expr with
            | (VArray _ | VCompound _ | VSparse _) as fv when st.WriteEpoch = before ->
                st.MemoSlots[id] <- struct (before, fv)
                handOut fv
            | fv -> fv

/// The module-level force of map `id` takes the private memo's slot when a
/// private use filled it at the current write count: the slot leaves the memo
/// and becomes the root cell's value (one evaluation, as the compiled lanes'
/// one slot; a later private use reads the stored cell). Nothing else holds
/// the slot's storage: a private use read it in place only for one cell.
and private takeMemoSlot (st: InterpState) (id: IRId) : Value option =
    if not (st.MemoPlans.Contains id) then None
    else
        match st.MemoSlots.TryGetValue id with
        | true, struct (filledAt, held) when filledAt = st.WriteEpoch ->
            st.MemoSlots.Remove id |> ignore
            Some held
        | _ -> None

/// A KERNEL BODY IS A FUNCTION BODY (the owner's "Read privately", lead
/// rulings L18, L22): a body the traversals evaluate inline, per cell, runs
/// with FunctionCallDepth raised, exactly as a call of it would (evalCall), so
/// a deferred module map it reads -- through a capture marker or by name -- is
/// evaluated privately where the cell executes the read, never forced under
/// its own name and never printed because of the kernel. Nothing is forced
/// at the traversal's prelude: a map read only in an untaken arm, or by a
/// traversal over zero cells, is never evaluated.
and private evalKernelBody (st: InterpState) (kenv: Env) (body: IRExpr) : Value =
    st.FunctionCallDepth <- st.FunctionCallDepth + 1
    try force st kenv (Core.evalExpr st kenv body)
    finally st.FunctionCallDepth <- st.FunctionCallDepth - 1

// ----------------------------------------------------------------------------
// resolveComputation (CodeGen.fs:7480) in value space: peel IRCompute /
// IRFunctorMap (collecting wrappers innermost-first) / IRVar-through-deferred /
// IRGuard (re-wrap) / IRComposeMeth (extract right's kernel as a wrapper).
// Threads the env so a var bound to a VDeferred with its OWN captured env
// resolves that env's captures correctly.
// ----------------------------------------------------------------------------
// WALKER: spine -- peels compute / `<$>` / deferred vars / guard / `@>>` (resolveComputation twin); default (expr, wrappers, env) = "this is the base", safe because forceExpr then dispatches on the base and refuses an unknown one
and private resolveComp (st: InterpState) (env: Env) (expr: IRExpr) (wrappers: IRExpr list) : IRExpr * IRExpr list * Env =
    match expr with
    | IRVar (id, _) ->
        match envTryFind env id with
        | Some cell ->
            match cell.V with
            | VDeferred (e2, env2) -> resolveComp st env2 e2 wrappers
            | _ -> (expr, wrappers, env)
        | None -> (expr, wrappers, env)
    | IRCompute inner -> resolveComp st env inner wrappers
    // a composed stage applies its stages in order (lane x3; the C++ lane's
    // CodeGenState.expandStage): `f >> g` is f then g, through a binding of a
    // composition (`let nd = neg >> dbl`, a VDeferred IRCompose) too
    | IRFunctorMap (f, inner) -> resolveComp st env inner (expandStageIn env Set.empty f @ wrappers)
    | IRGuard (cond, body) ->
        let (r, w, e) = resolveComp st env body wrappers
        (IRGuard (cond, r), w, e)
    | IRComposeMeth (left, right) ->
        match extractInlinableKernel st env right with
        | Some k -> resolveComp st env left (k :: wrappers)
        | None -> (expr, wrappers, env)
    | _ -> (expr, wrappers, env)

/// A `<$>` stage as the stages it applies, innermost first: a composition
/// `f >> g` is f then g, inline or bound to a name, nested to any depth; any
/// other stage is itself.
// WALKER: spine -- expands a `>>` composition (inline or named) into its stages; default [f] = "a single stage", safe because applyWrappersToValue / resolveComp then resolve it via resolveUnaryKernel, which refuses an unresolvable kernel
and private expandStageIn (env: Env) (seen: Set<IRId>) (f: IRExpr) : IRExpr list =
    match f with
    | IRCompose (a, b) -> expandStageIn env seen a @ expandStageIn env seen b
    | IRVar (id, _) when not (seen.Contains id) ->
        (match envTryFind env id with
         | Some cell ->
             (match cell.V with
              | VDeferred ((IRCompose _ as c), _) -> expandStageIn env (seen.Add id) c
              | _ -> [ f ])
         | None -> [ f ])
    | _ -> [ f ]

/// Mirror resolveComputation's IRComposeMeth kernel extraction (7509): reach the
/// right operand's inline kernel through deferred vars / functor-map composition.
// WALKER: spine -- follows deferred vars / `<$>` to the `@>>` right operand's kernel; default None = "no inline kernel", safe because resolveComp keeps the IRComposeMeth whole and forceComposeMeth raises InterpUnsupported
and private extractInlinableKernel (st: InterpState) (env: Env) (e: IRExpr) : IRExpr option =
    match e with
    | IRVar (id, _) ->
        match envTryFind env id with
        | Some cell -> (match cell.V with VDeferred (e2, env2) -> extractInlinableKernel st env2 e2 | _ -> None)
        | None -> None
    | IRApplyCombinator info ->
        match resolveCallable info.Kernel with Some _ -> Some info.Kernel | None -> None
    | IRFunctorMap (f, inner) ->
        match extractInlinableKernel st env inner with
        | Some k -> Some (IRCompose (k, f))
        | None -> None
    | _ -> None

/// Apply resolveComp-collected functor / compose wrappers (innermost-first) to
/// a concrete value -- the value-space twin of applyFunctorWrappers for a base
/// that bottomed out at a CONCRETE array (or scalar), e.g. `f <$> A` over a
/// plain array. Mirrors materializeComposeApply's wrapAll fold (IRCompose(k,f)
/// = f.k) so the result matches `method_for(A) <@> f |> compute` byte-for-byte.
///
/// `staticElem`: the element type of the forced expression's static IR type,
/// when the caller has that expression (forceExpr): the first source of the
/// result's element type (stageResultElem).
and private applyWrappersToValue (st: InterpState) (env: Env) (staticElem: IRType option) (wrappers: IRExpr list) (v: Value) : Value =
    if List.isEmpty wrappers then v else
    // WALKER: spine -- splits IRCompose(k, f) into f.k; default resolveUnaryKernel w = "a single kernel", safe because applyWrappersToValue then runs it, and resolveUnaryKernel refuses an unresolvable one
    let rec wrapperFn (w: IRExpr) : (Value -> Value) =
        match w with
        | IRCompose (k, f) -> let kf = wrapperFn k in let ff = wrapperFn f in (fun x -> ff (kf x))
        | _ -> resolveUnaryKernel st env w
    let wrapAll = wrappers |> List.fold (fun acc w -> let wf = wrapperFn w in (fun x -> wf (acc x))) id
    match v with
    | VArray a ->
        // Stored with the STAGE's element type, never the input's:
        // `positive <$> (c <|> c)` over Float64 cells is a Bool array, as the
        // compiled lanes allocate it (borrow round, lane o: the input's type
        // stored true as 1.0 and printed it false).
        VArray (stageWalk a staticElem wrappers wrapAll)
    | scalar -> wrapAll scalar

/// One stage pass over a concrete array: the kernel runs once per cell, in
/// ascending storage order, and writes straight into the output, which is
/// allocated at the FIRST cell (stageResultElem may need that cell's value);
/// an empty input allocates from the static or declared type alone.
and private stageWalk (a: BladeArray) (staticElem: IRType option) (wrappers: IRExpr list) (cellFn: Value -> Value) : BladeArray =
    match a.Data with
    | SRagged (rows, lens, offsets) ->
        // each row has its own length (the inner extent is a placeholder), so the
        // stage runs row by row; the result keeps the lengths and the grouping
        let outRows = Array.init rows.Length (fun g ->
                match A.peelDim a (int64 g) with
                | VArray row -> stageWalk row staticElem wrappers cellFn
                | _ -> raise (InterpUnsupported "a stage over a ragged array whose row is no array"))
        let elemTy =
            match outRows |> Array.tryFind (fun r -> r.Extents |> Array.forall (fun n -> n > 0L)) with
            | Some r -> r.ElemType
            | None -> stageResultElem staticElem wrappers a.ElemType None
        { ElemType = elemTy
          IndexTypes = a.IndexTypes
          Extents = Array.copy a.Extents
          Data = SRagged (outRows |> Array.map _.Data, Array.copy lens, offsets) }
    | _ ->
    let rank = a.Extents.Length
    let out : BladeArray option ref = ref None
    let rec walk (level: int) (acc: int64 list) =
        if level = rank then
            let coords = List.rev acc
            let value = cellFn (A.readCell a coords)
            let o =
                match out.Value with
                | Some o -> o
                | None ->
                    let o = A.allocDense (stageResultElem staticElem wrappers a.ElemType (Some value)) a.IndexTypes a.Extents
                    out.Value <- Some o
                    o
            A.writeCell o coords value
        else
            for i in 0L .. a.Extents[level] - 1L do walk (level + 1) (i :: acc)
    walk 0 []
    match out.Value with
    | Some o -> o
    | None -> A.allocDense (stageResultElem staticElem wrappers a.ElemType None) a.IndexTypes a.Extents

/// The element type a stage stack stores (applyWrappersToValue,
/// forceComposeMeth), first source that answers: the STATIC type of the
/// forced expression (a cell type, units included; IR.typeOf types
/// a staged node `f <$> c` by f's return type, an alias by its binding's
/// array type); the declared cell return type of the LAST kernel applied
/// (the stack is innermost-first; a composition `IRCompose (k, f)` ends with
/// f); the kind of the first computed cell when it differs from the input's
/// (a generic kernel); else the input's element type.
and private stageResultElem (staticElem: IRType option) (wrappers: IRExpr list) (inputElem: IRType) (firstCell: Value option) : IRType =
    // (a tuple or a struct is a cell too, G651: stored under the input's type,
    // the pair a stage makes of a number was written into a store of numbers)
    match staticElem with
    | Some s when isClosedCellType s -> s
    | _ ->
    // WALKER: spine -- follows IRCompose to the last stage's declared scalar return; default typeOf/resolveKernel or None = "unknown", safe because stageResultElem then falls back to the first cell's kind, then the input's element type
    let rec declaredRet (w: IRExpr) : IRType option =
        match w with
        | IRCompose (_, f) -> declaredRet f
        | _ ->
            match (try Some (typeOf w) with _ -> None) with
            | Some (FuncElem (_, ret)) when isClosedCellType ret -> Some ret
            | _ ->
                match resolveKernel w with
                | Some rk when isClosedCellType rk.Callable.RetType -> Some rk.Callable.RetType
                | _ -> None
    match wrappers |> List.tryLast |> Option.bind declaredRet with
    | Some ret -> ret
    | None ->
    let kindOf (v: Value) =
        match v with
        | VBool _ -> Some ETBool
        | VInt _ -> Some ETInt64
        | VInt32 _ -> Some ETInt32
        | VNat32 _ -> Some ETNat32
        | VNat64 _ -> Some ETNat64
        | VFloat _ -> Some ETFloat64
        | VFloat32 _ -> Some ETFloat32
        | VComplex _ -> Some ETComplex128
        | VComplex64 _ -> Some ETComplex64
        | _ -> None
    match firstCell |> Option.bind kindOf, A.elemThrough inputElem with
    | Some k, Some ik when k <> ik -> IRTScalar k
    | _ -> inputElem

/// The element type of an expression's static IR type, for stageResultElem:
/// an array type's element, a cell type itself; None when typeOf cannot
/// answer.
and private staticElemOf (expr: IRExpr) : IRType option =
    match (try Some (typeOf expr) with _ -> None) with
    | Some t ->
        (match stripUnits t with
         | ArrayElem at -> Some at.ElemType
         | _ when isClosedCellType t -> Some t
         | _ -> None)
    | None -> None

/// Force an IRExpr (the deferred payload) to a concrete Value. Mirrors
/// genComputeBinding's resolveComputation + dispatch.
and private forceExpr (st: InterpState) (env: Env) (expr: IRExpr) : Value =
    let (resolved, wrappers, renv) = resolveComp st env expr []
    // read only when a stage stack applies to a concrete value
    let staticElem () = if List.isEmpty wrappers then None else staticElemOf expr
    match resolved with
    | IRApplyCombinator info -> materializeApply st renv info wrappers
    | IRParallel _ | IRFusion _ -> forceParallelTree st renv resolved wrappers
    | IRChoice (left, right) -> forceChoice st renv left right wrappers
    | IRFallback (a, b) -> forceFallback st renv a b wrappers
    | IRGuard (cond, body) -> forceGuard st renv cond body wrappers
    | IRSequence elems -> forceSequence st renv elems wrappers
    | IRBind (comp, cont) -> forceBind st renv comp cont wrappers
    | IRComposeMeth (left, right) -> applyWrappersToValue st renv (staticElem ()) wrappers (forceComposeMeth st renv left right)
    | IRComposeApply cinfo -> materializeComposeApply st renv cinfo wrappers
    | IRComposeObj _ -> raise (InterpUnsupported "IRComposeObj force")
    // A projection of a deferred tuple (`(c1,c2) = <combinator producing a tuple>`,
    // tuple-of-deferred 4): force the inner to a VTuple, project element i, then
    // force the projected element (itself possibly a deferred computation).
    | IRTupleProj (inner, i, isFlat) ->
        // the tuple itself, its members left waiting: only the one read is evaluated
        // (a chain of tuples that repeat one name has one value along 8^n paths)
        let tv =
            match resolveComp st renv inner [] with
            | (IRTuple _ as t, [], tenv) -> Core.evalExpr st tenv t
            | (IRVar (id, _), [], tenv) when (match envTryFind tenv id with Some c -> c.V.IsVTuple | None -> false) -> (envTryFind tenv id).Value.V
            | _ -> forceExpr st renv inner
        (match projectValue tv i isFlat with
         // a deferred member takes the stage INSIDE (it may be a choice or a
         // guard, whose laws test the stage's cells)
         | VDeferred (e, denv) when not (List.isEmpty wrappers) && not e.IsIRCompose ->
             forceExpr st denv (wrappers |> List.fold (fun acc w -> IRFunctorMap (w, acc)) e)
         | mv -> applyWrappersToValue st renv (staticElem ()) wrappers (force st renv mv))
    // A tuple of waiting members (`t |> compute`, gap G962): every member's value,
    // each a copy, as a tuple's construction evaluates them (formalism 10.2). The
    // members' own names stay waiting.
    | IRTuple _ when wrappers.IsEmpty -> Core.forceTupleMember st (Core.evalExpr st renv resolved)
    | IRVar (id, _) ->
        // A base that bottomed out at a CONCRETE array/scalar (resolveComp already
        // followed any VDeferred alias); apply the trailing functor wrappers here:
        // `f <$> A` over a plain array A.
        match envTryFind renv id with
        | Some cell ->
            (match force st renv cell.V with
             // (a block's or a body's own tuple holds its waiting members itself)
             | VTuple _ as members when wrappers.IsEmpty -> Core.forceTupleMember st members
             | v -> applyWrappersToValue st renv (staticElem ()) wrappers v)
        | None -> raise (InterpUnsupported "force of unbound var")
    // A BARE range forced as a value (`let xs = 0..n` via evalBinding's eager
    // force, `reduce(0..n, (+))`, `0..n |> compute`): materialize the iota,
    // x[i] = offset + i -- the differential twin of genRangeBinding /
    // materializeRangeForm. Nest inputs never come here (resolveArraySource
    // keeps ranges SVirtual). Without this arm the fallback below re-defers
    // (Core.evalExpr's IRRange arm answers VDeferred) and the force is a
    // no-op. Same single-slot plain dense scope as the compiled side;
    // everything else stays a gate SKIP.
    | IRRange (ixs, offset) ->
        (match ixs with
         | [ ix ] when ix.IxKind = IxKPlain && ix.Rank = 1
                       && (match ix.Tag with
                           | Some t -> not (t.StartsWith haloWinTagPrefix)
                           | None -> true) ->
             let evalInt (e: IRExpr) (what: string) =
                 match Core.evalExpr st renv e with
                 | VInt n -> n
                 | VInt32 n -> int64 n
                 | VNat32 n -> int64 n
                 | VNat64 n -> int64 n
                 | _ -> raise (InterpUnsupported $"range {what} did not evaluate to an integer")
             // G209: the bounds ONCE, lo before hi (evalRangeBounds)
             let (n, off) =
                 match Core.evalRangeBounds st renv [ ix ] offset with
                 | ([ n ], off) -> (n, defaultArg off 0L)
                 | _ -> (evalInt ix.Extent "extent", (match offset with Some o -> evalInt o "offset" | None -> 0L))
             let cells = SInt (Array.init (A.cellCount n) (fun i -> off + int64 i))
             applyWrappersToValue st renv (staticElem ()) wrappers (VArray (A.mkDenseArray (IRTScalar ETInt64) [ ix ] [| n |] cells))
         | _ -> raise (InterpUnsupported "force of a compound/sparse/halo or multi-slot range"))
    | other ->
        match Core.evalExpr st renv other with
        // (a let chain that ends in a map: the map is forced where its lets are bound)
        | VDeferred (e, denv) when not (obj.ReferenceEquals (e, other)) ->
            forceExpr st denv (wrappers |> List.fold (fun acc w -> IRFunctorMap (w, acc)) e)
        | v -> applyWrappersToValue st renv (staticElem ()) wrappers v

// ----------------------------------------------------------------------------
// Parallel / fusion: collect leaves (flatten <&>/<&!>, resolve deferred vars),
// materialize each independently (pillar (c): each leaf its own nest / order),
// and assemble a FLAT tuple in left-to-right leaf order (matching genParallelTree
// and genFusionTree's make_tuple convention consumed by tuple destructuring).
// ----------------------------------------------------------------------------
and private forceParallelTree (st: InterpState) (env: Env) (expr: IRExpr) (wrappers: IRExpr list) : Value =
    if not (List.isEmpty wrappers) then
        // CodeGen's IRParallel/IRFusion arms drop functor wrappers; rather than
        // silently reproduce a possibly-latent drop, gate (gate SKIPs).
        raise (InterpUnsupported "functor-map wrapper over a parallel/fusion tree")
    forceTreeShaped st env expr

/// Force a parallel/fusion tree to the FLAT tuple of its legs (owner ruling
/// 2026-12-20, IR.joinTupleType): `a <&> b <&> c` is (a, b, c), and a leg
/// whose TYPE is a tuple -- a named join joined again -- contributes its
/// components. CodeGen emits the same flat make_tuple.
and private forceTreeShaped (st: InterpState) (env: Env) (e: IRExpr) : Value =
    match e with
    | IRParallel (l, r, _) | IRFusion (l, r) ->
        let legs (x: IRExpr) =
            let v = forceTreeShaped st env x
            match Blade.IR.typeOf x, v with
            | IRTTuple _, VTuple els -> List.ofArray els
            | _ -> [ v ]
        VTuple (Array.ofList (legs l @ legs r))
    | IRVar (id, _) ->
        (match envTryFind env id with
         | Some cell ->
             (match cell.V with
              | VDeferred (e2, env2) -> forceTreeShaped st env2 e2
              | v -> v)                      // already-forced (memoized) leaf
         | None -> forceLeaf st env e)
    | leaf -> forceLeaf st env leaf

and private forceLeaf (st: InterpState) (env: Env) (leaf: IRExpr) : Value =
    match leaf with
    | IRApplyCombinator info -> materializeApply st env info []
    | _ -> forceExpr st env leaf

// ----------------------------------------------------------------------------
// Choice `<|>` (genChoiceBinding 8997 + choice force 7788): materialize both
// sides, elementwise `(lhs != 0) ? lhs : rhs`. Scalar sides use the same rule.
// ----------------------------------------------------------------------------
and private forceChoice (st: InterpState) (env: Env) (left: IRExpr) (right: IRExpr) (wrappers: IRExpr list) : Value =
    let wrapSide s = wrappers |> List.fold (fun acc w -> IRFunctorMap (w, acc)) s
    let lv = forceExpr st env (wrapSide left)
    let rv = forceExpr st env (wrapSide right)
    match lv, rv with
    | VArray la, VArray ra -> VArray (choiceArray la ra)
    | _ -> if isNonZero lv then lv else rv

and private choiceArray (la: BladeArray) (ra: BladeArray) : BladeArray =
    let out = A.allocDense la.ElemType la.IndexTypes la.Extents
    let rank = la.Extents.Length
    let rec walk (level: int) (acc: int64 list) =
        if level = rank then
            let coords = List.rev acc
            let lval = A.readCell la coords
            A.writeCell out coords (if isNonZero lval then lval else A.readCell ra coords)
        else
            for i in 0L .. la.Extents[level] - 1L do walk (level + 1) (i :: acc)
    walk 0 []
    out

// ----------------------------------------------------------------------------
// Fallback `<|:>` (genFallbackBinding always-defers + genFallbackMaterialize
// 9368). ALLOCATION-keyed, unlike value-keyed `<|>`. Two regimes on the LEFT
// operand type: dense-left = fallback_copy (A fully allocated, so
// `A <|:> B = A`); compound-left = SQL sparse overlay (M2.7 compound-index
// representation, gated like compound-halo / apply-over-compound). RIGHT is
// unused (and NOT forced) in the dense-left regime -- arrays are pure, so
// forcing it could spuriously raise for an otherwise-fine program.
// ----------------------------------------------------------------------------
and private forceFallback (st: InterpState) (env: Env) (a: IRExpr) (b: IRExpr) (wrappers: IRExpr list) : Value =
    if not (List.isEmpty wrappers) then
        raise (InterpUnsupported "functor-map wrapper over a fallback (<$> over <|:> is steered to error in CodeGen)")
    match forceExpr st env a with
    | VArray la ->
        VArray (A.fallbackDense la)
    | VCompound cvS ->
        // Compound-left `S <|:> D`: the SQL sparse overlay. Here the RIGHT
        // operand IS needed (D fills the absent leading cells), so force it --
        // it resolves to a plain dense array (a nested `S2 <|:> D` inner already
        // forced to dense).
        (match forceExpr st env b with
         | VArray d -> VArray (A.fallbackCompoundLeft cvS d)
         | _ -> raise (InterpUnsupported "compound-left <|:>: right operand did not force to a dense array"))
    | _ ->
        raise (InterpUnsupported "apply over ragged/grouped/compound input (M2.7)")

// ----------------------------------------------------------------------------
// Guard `guard(cond, comp)` (genGuardBinding 8862): fold the predicate into the
// kernel body (lambda args -> cond ? body : 0) via a synthetic callable, then
// materialize -- an allocated array filled with zeros where the guard is false.
// ----------------------------------------------------------------------------
//
// A STAGE over a guard obeys left distribution (formalism 10.4):
// `f <$> guard(p, c) = guard(p, f <$> c)` -- the stage's cells where p holds,
// the zero of the STAGE's result type where it does not, never f applied to a
// zero cell. So the stage goes INSIDE: composed into the kernel before the
// guard is folded in (an apply body), or pushed into the body as a functor map
// that the body's own force distributes further (a choice, a nested guard, a
// sequence, a stored or computed array).
and private forceGuard (st: InterpState) (env: Env) (cond: IRExpr) (body: IRExpr) (wrappers: IRExpr list) : Value =
    let (resolved, innerWrappers, renv) = resolveComp st env body []
    // innermost first: the body's own stages, then the ones around the guard
    let allWrappers = innerWrappers @ wrappers
    // THE CONDITION IS ONE VALUE, read before the body it selects (G762, the C++
    // lane's genComputeGuardBinding): folded into the kernel it would be read
    // once per cell, so where it or the body may write it is evaluated here. A
    // guard directly under this one is `guard(p && q, c)` (formalism 10.4).
    let nested = resolved.IsIRGuard
    if (nested || not cond.IsIRLit) && Core.guardMayWrite renv cond resolved then
        let p = isNonZero (Core.evalExpr st env cond)
        match resolved with
        | IRGuard (q, c) -> forceGuard st renv (if p then q else IRLit (IRLitBool false)) c allWrappers
        | _ -> forceGuard st env (IRLit (IRLitBool p)) body wrappers
    else
    match resolved with
    | IRApplyCombinator info0 ->
        // a non-Reynolds kernel takes the stage stack first (the guard's zero
        // is then the stage's result type's); a Reynolds kernel keeps the
        // as-written order (its stage is the post-sum envelope, which the
        // guard's per-term fold cannot wrap: OPEN, rows-o.md)
        let (_, rdesc) = peelReynolds info0.Kernel
        let (info, after) =
            if rdesc.HasReynolds || List.isEmpty allWrappers then (info0, allWrappers)
            else (applyFunctorWrappers st info0 allWrappers, [])
        let zeroForReturnType (retTy: IRType) =
            match retTy with
            | t when (Core.guardZero st t).IsSome -> (Core.guardZero st t).Value
            | IRTScalar ETBool -> IRLit (IRLitBool false)
            | IRTScalar ETInt64 | IRTScalar ETInt32 -> IRLit (IRLitInt 0L)
            | IRTScalar ETNat32 -> IRUnaryOp (IRCast (ETNat32, SrcLoc.Nowhere), IRLit (IRLitInt 0L))
            | IRTScalar ETNat64 -> IRUnaryOp (IRCast (ETNat64, SrcLoc.Nowhere), IRLit (IRLitInt 0L))
            | IRTIdxTagged (IRTScalar (ETInt64 | ETInt32), _) -> IRLit (IRLitInt 0L)
            | IRTScalar ETFloat32 -> IRLit (IRLitFloat32 0.0f)
            | _ -> IRLit (IRLitFloat 0.0)
        let buildGuarded (c: IRCallable) : IRExpr =
            let synthetic = { c with Id = st.Builder.FreshId(); Body = IRIf (cond, c.Body, zeroForReturnType c.RetType) }
            registerSyntheticCallable synthetic
        let wrappedKernel = mapKernelInner buildGuarded info.Kernel
        materializeApply st renv { info with Kernel = wrappedKernel } after
    | IRParallel _ | IRFusion _ ->
        raise (InterpUnsupported "guard over a parallel/fusion computation")
    | _ ->
        // guard over a CONCRETE array / scalar (or choice/sequence) body: the
        // predicate is a scalar here (it cannot reference per-cell values without a
        // kernel), so evaluate it once: true -> the materialized body with the
        // stage pushed inside it (a choice tests the STAGE's cells, as
        // `(f <$> a) <|> (f <$> b)`), false -> a zero array/scalar of the
        // same shape and of the stage's type. Mirrors CodeGen's non-apply guard
        // materialization.
        let staged = allWrappers |> List.fold (fun acc w -> IRFunctorMap (w, acc)) resolved
        // A body of STATIC shape runs only where the condition holds (G790, the C++
        // lane's genTakenGuard); the deferred names it forces are forced either way.
        let resultType =
            match Blade.IR.stripUnits (typeOf resolved), List.tryLast allWrappers with
            | t, None -> Some t
            | ArrayElem at, Some last ->
                resolveCallable last |> Option.map (fun c -> mkArrayLike { at with ElemType = c.RetType })
            | _ -> None
        match resultType |> Option.bind Blade.IRLift.staticGuardShape with
        | Some (at, axes) ->
            let taken = isNonZero (Core.evalExpr st env cond)
            let valueOf (id: IRId) =
                match envTryFind renv id with
                | Some { V = VDeferred (e, _) } -> Some e
                | _ -> None
            for id in Blade.IRLift.guardNamedInputs valueOf staged do
                match envTryFind renv id with
                | Some { V = VDeferred _ as d } -> force st renv d |> ignore
                | _ -> ()
            if taken then forceExpr st renv staged
            else VArray (A.allocDense at.ElemType at.IndexTypes (Array.ofList axes))
        | _ ->
        let bodyVal = forceExpr st renv staged
        if isNonZero (Core.evalExpr st env cond) then bodyVal
        else
            match bodyVal, resultType |> Option.bind (Core.guardZero st) with
            | (VArray _ | VCompound _ | VSparse _), _ -> Core.guardZeroCells st renv bodyVal
            | _, Some z -> Core.evalExpr st renv z
            | _ ->
            match bodyVal with
            | VFloat _ -> VFloat 0.0
            | VFloat32 _ -> VFloat32 0.0f
            | VInt _ -> VInt 0L
            | VInt32 _ -> VInt32 0
            | VNat32 _ -> VNat32 0u
            | VNat64 _ -> VNat64 0UL
            | VComplex _ -> VComplex (0.0, 0.0)
            | VComplex64 _ -> VComplex64 (0.0f, 0.0f)
            | VBool _ -> VBool false
            | other -> other

// ----------------------------------------------------------------------------
// Sequence (genSequenceBinding 7928): n children of same shape stacked into a
// rank-added array [N, child_extents...]; `out[i] = child_i`.
// ----------------------------------------------------------------------------
and private forceSequence (st: InterpState) (env: Env) (elems: IRExpr list) (wrappers: IRExpr list) : Value =
    let wrap s = wrappers |> List.fold (fun acc w -> IRFunctorMap (w, acc)) s
    let childVals = elems |> List.map (fun e -> forceExpr st env (wrap e))
    match childVals with
    | (VArray first) :: _ when childVals |> List.forall _.IsVArray ->
        // Stack child rows into a rank-added array [N, child_extents...]. Built
        // as an SNested record directly (mkDenseArray reshapes a FLAT store; the
        // rows are already nested stores). Printing keys off the binding type, so
        // the extra outer Idx<N> need not be reflected in IndexTypes here.
        // Each row is a COPY of its child (G240 (5) / G60, round 4 wave 10;
        // formalism copy-on-bind): the compiled lanes assemble a sequence into
        // fresh cells, so a later write to a member array must not show through
        // the sequence -- the rows used to SHARE the members' stores. Every
        // representation is copied cell for cell (copyStore: dense, nested and
        // ragged stores alike; a compact child's cells are its store), so
        // `sequence(a, a)` holds two independent rows (Codex probe G, wave 9).
        let rows = childVals |> List.map (function VArray a -> copyStore a.Data | _ -> Blade.Failure.unreachable "interpreter" "a sequence member its guard excluded") |> Array.ofList
        let outExtents = Array.append [| int64 elems.Length |] first.Extents
        VArray { ElemType = first.ElemType; IndexTypes = first.IndexTypes; Extents = outExtents; Data = SNested rows }
    | _ ->
        // Scalar children: rank-1 array of the child values (via storeOfValues).
        // The cells' own element type (G494: every type but Int64 was stored as Float64, so an Int32 or Bool
        // `replicate(n, c) |> compute` read back as a float and printed 0 / false).
        // (a tuple's or a struct's cells by the member's type)
        let cell =
            match childVals |> List.tryHead |> Option.bind N.scalarElem, elems with
            | Some et, _ -> IRTScalar et
            | None, e :: _ -> stripUnits (typeOf e)
            | None, [] -> IRTScalar ETFloat64
        VArray (A.mkDenseArray cell [] [| int64 elems.Length |] (A.storeOfValues cell (Array.ofList childVals)))

// ----------------------------------------------------------------------------
// Bind (genBindChainBinding / IRBind force 7724): materialize comp as s1, bind
// the continuation's parameter to s1's value, force the continuation body.
// ----------------------------------------------------------------------------
///
/// `wrappers`: a stage stack around the bind goes into the continuation's
/// result (formalism 10.1: `f <$> (c >>= k) = c >>= (\x. f <$> k x)`); it used
/// to be dropped.
and private forceBind (st: InterpState) (env: Env) (comp: IRExpr) (cont: IRExpr) (wrappers: IRExpr list) : Value =
    let s1 = forceExpr st env comp
    match resolveCallable (resolveContRef st env cont) with
    | Some lInfo when lInfo.Params.Length >= 1 ->
        let benv = envChild env
        envBind benv (lInfo.Params[0].VarId) s1 |> ignore
        for c in lInfo.Captures do
            match envTryFind env c.Id with Some cell -> envBindRef benv c.Id cell | None -> ()
        // The continuation body is itself a computation (IRCompute-wrapped),
        // and a lambda body: a function body (rule (c), L12), so a deferred
        // module map it reads is evaluated privately
        st.FunctionCallDepth <- st.FunctionCallDepth + 1
        try forceExpr st benv (wrappers |> List.fold (fun acc w -> IRFunctorMap (w, acc)) lInfo.Body)
        finally st.FunctionCallDepth <- st.FunctionCallDepth - 1
    | _ -> raise (InterpUnsupported "bind continuation does not resolve to a callable")

// WALKER: spine -- follows deferred vars to a bind continuation; default e = "end of chain", safe because forceBind then needs resolveCallable to succeed, else raises InterpUnsupported
and private resolveContRef (st: InterpState) (env: Env) (e: IRExpr) : IRExpr =
    match e with
    | IRVar (id, _) ->
        match envTryFind env id with
        | Some cell -> (match cell.V with VDeferred (e2, env2) -> resolveContRef st env2 e2 | _ -> e)
        | None -> e
    | _ -> e

// ----------------------------------------------------------------------------
// Method composition @>> (IRComposeMeth force 7662): materialize left as s1,
// then apply right's kernel elementwise over s1.
// ----------------------------------------------------------------------------
and private forceComposeMeth (st: InterpState) (env: Env) (left: IRExpr) (right: IRExpr) : Value =
    let s1 = forceExpr st env left
    match s1 with
    | VArray a ->
        match extractInlinableKernel st env right with
        | Some kernelRef ->
            match resolveKernel kernelRef with
            | Some rk when rk.Callable.Params.Length = 1 ->
                let callable = rk.Callable
                // Captures from the SITE env, exactly as resolveUnaryKernel
                // binds them: `callCallable` passes none and `evalCall` chains
                // only to module-global, so an `@>>` right kernel that reads a
                // binding of the enclosing FUNCTION frame would otherwise throw
                // on the unbound id while the compiled lane forwards it.
                let caps =
                    callable.Captures
                    |> List.choose (fun c -> envTryFind env c.Id |> Option.map (fun cell -> (c.Id, cell)))
                    |> Map.ofList
                // stored with the right kernel's own element type, not the
                // input's (stageResultElem, as applyWrappersToValue)
                VArray (stageWalk a None [ kernelRef ] (fun x -> Core.evalCall st callable caps [ x ]))
            | _ -> raise (InterpUnsupported "compose-meth right kernel arity != 1")
        | None -> raise (InterpUnsupported "compose-meth right kernel not resolvable")
    | _ -> raise (InterpUnsupported "compose-meth left side is not an array")

// ----------------------------------------------------------------------------
// Compose-object apply `(object_for(k1) >>@ object_for(k2)) <@> A`
// (IRComposeApply; genComposeApply, CodeGen.fs:6653): the SLOT-INVERTED apply.
// Two SEPARATE elementwise stages over the (single, rank-1 in corpus) input:
//   s1[i] = k1(A[i]);   out[i] = k2(s1[i])   so   out[i] = k2(k1(A[i])).
// CodeGen allocates BOTH s1 and the output with the INPUT array's element type
// (not the kernels' return types), so writeCell's coercion reproduces the
// compiled store exactly. Composition resolves through deferred vars to
// IRComposeObj; each object's kernel is IRObjectFor.Kernel (or a bare kernel
// expr). Returns a plain VArray so forceTreeShaped wraps a parallel/fusion
// leaf correctly (046/047).
//
// `wrappers` are trailing functor-map / @>>-extracted kernels resolveComp
// collected around this node (innermost-first): `p @>> q` reaches here with
// q's kernel as ONE wrapper (loops/048), applied as a final elementwise stage
// `out[i] = wrapAll(k2(k1(A[i])))`, folding left-to-right like
// applyFunctorWrappers.
// ----------------------------------------------------------------------------
// WALKER: evaluator -- evaluates `>>@` compose-apply; its defaults raise InterpUnsupported or keep the flowing element type, safe because unknown shapes then are refused
and private materializeComposeApply (st: InterpState) (env: Env) (cinfo: ComposeApplyInfo) (wrappers: IRExpr list) : Value =
    // WALKER: spine -- follows deferred vars / let-bound loop objects to the composition; default (e, en) = "end of chain", safe because materializeComposeApply then requires IRComposeObj, else raises InterpUnsupported
    let rec resolveDef (e: IRExpr) (en: Env) : IRExpr * Env =
        match e with
        | IRVar (id, _) ->
            match envTryFind en id with
            | Some cell ->
                match cell.V with
                | VDeferred (e2, en2) -> resolveDef e2 en2
                // A let-bound object (`let o = object_for(f)`) is a VLoopObj, not
                // a VDeferred; unwrap to its IRObjectFor provenance so kernelOf can
                // reach `.Kernel`. Mirrors the codegen ObjectLoopBindings chase.
                | VLoopObj lo -> resolveDef lo.Provenance lo.Captured
                | _ -> (e, en)
            | None -> (e, en)
        | _ -> (e, en)
    let (comp, cenv) = resolveDef cinfo.Composition env
    match comp with
    | IRComposeObj (o1, o2) ->
        let kernelOf (o: IRExpr) : IRExpr =
            let (ro, _) = resolveDef o cenv
            match ro with IRObjectFor lo -> lo.Kernel | _ -> ro
        let call1 = resolveUnaryKernel st cenv (kernelOf o1)
        let call2 = resolveUnaryKernel st cenv (kernelOf o2)
        // A wrapper is a unary transform; an extracted IRCompose(k,f) means
        // f.k (applyValue's compose convention). Fold all wrappers innermost-
        // first onto stage 2's result.
        // WALKER: spine -- splits IRCompose(k, f) into f.k; default resolveUnaryKernel w = "a single kernel", safe because materializeComposeApply then runs it, and resolveUnaryKernel refuses an unresolvable one
        let rec wrapperFn (w: IRExpr) : (Value -> Value) =
            match w with
            | IRCompose (k, f) -> let kf = wrapperFn k in let ff = wrapperFn f in (fun v -> ff (kf v))
            | _ -> resolveUnaryKernel st cenv w
        let wrapAll = wrappers |> List.fold (fun acc w -> let wf = wrapperFn w in (fun v -> wf (acc v))) id
        match cinfo.InputArrays with
        | [ arrExpr ] ->
            let a = forceInputArray st env arrExpr
            let rank = a.Extents.Length
            let rec walk (src: BladeArray) (dst: BladeArray) (call: Value -> Value) (level: int) (acc: int64 list) =
                if level = rank then
                    let coords = List.rev acc
                    A.writeCell dst coords (call (A.readCell src coords))
                else
                    for i in 0L .. src.Extents[level] - 1L do walk src dst call (level + 1) (i :: acc)
            // Stage 1 then stage 2, each its own pass (matching CodeGen's two
            // loops). Each store carries ITS STAGE'S result type -- the twin
            // of genComposeApply's `stageElemOf`: an Int64 input through
            // `half(Int64) -> Float64` used to allocate the intermediate as
            // Int64 and truncate every cell (`[0, 2, 2]` for `[1, 2, 3]`).
            // A stage that does not resolve, or returns an array, keeps the
            // element type flowing into it, as the compiled lane does.
            let stageElemOf (k: IRExpr) (fallback: IRType) : IRType =
                match resolveKernel k with
                | Some rk ->
                    let ret =
                        match rk.Callable.RetType with
                        | IRTInfer _ -> typeOf rk.Callable.Body
                        | t -> t
                    (match ret with
                     | ArrayElem _ | IRTUnit | IRTInfer _ -> fallback
                     | t -> t)
                | None -> fallback
            // ROW-MAP STAGES -- genComposeApply's twin. A stage kernel over a
            // ROW (`center(x: T^1)`) is not a cell kernel: the walk below
            // handed it single cells. Each stage runs instead as the direct
            // `object_for(k) <@> X` apply it is, from the SAME ApplyInfo the
            // compiled lane emits (buildComposeStageApplyInfo), and the
            // trailing wrappers stay a final cellwise pass over the result, as
            // they are on the compiled side.
            let r1 = composeStageInputRank (kernelOf o1)
            let r2 = composeStageInputRank (kernelOf o2)
            // (two scalar stages over a RAGGED array too, gap G628: the walk below
            // reads one inner extent, and each row has its own)
            let raggedInput =
                match a.Data with
                | SRagged _ -> true
                | _ -> false
            if raggedInput && not wrappers.IsEmpty then
                raise (InterpUnsupported "functor-map wrapper over a ragged pipeline")
            if r1 > 0 || r2 > 0 || raggedInput then
                let fail (what: string) : 'a = raise (InterpUnsupported $"staged `>>@` over {what}")
                let srcAt =
                    match typeOf arrExpr with
                    | ArrayElem at -> at
                    | _ -> fail "a non-array input"
                let finalOut =
                    match cinfo.OutputType with
                    | ArrayElem _ -> Some cinfo.OutputType
                    | _ -> None
                let s1Id = st.Builder.FreshId()
                let i1 =
                    match buildComposeStageApplyInfo arrExpr srcAt (kernelOf o1) r1 None with
                    | Ok i -> i
                    | Error what -> fail what
                let s1At =
                    match i1.OutputType with
                    | ArrayElem at -> at
                    | _ -> fail "a first stage that reduces its input to a scalar"
                let i2 =
                    match buildComposeStageApplyInfo (IRVar (s1Id, i1.OutputType)) s1At (kernelOf o2) r2 finalOut with
                    | Ok i -> i
                    | Error what -> fail what
                let s1 = materializeApply st env i1 []
                let env2 = envChild env
                envBind env2 s1Id s1 |> ignore
                match wrappers, materializeApply st env2 i2 [] with
                | [], out -> out
                | _, VArray o ->
                    // the wrapper pass is its own stage (G242); its kernels read
                    // privately per cell, nothing is forced before it (L18)
                    let outElem =
                        wrappers |> List.fold (fun acc w ->
                            match w with
                            | IRCompose _ -> acc
                            | _ -> stageElemOf w acc) o.ElemType
                    let wrapped = A.allocDense outElem o.IndexTypes o.Extents
                    let oRank = o.Extents.Length
                    let rec walkOut (level: int) (acc: int64 list) =
                        if level = oRank then
                            let coords = List.rev acc
                            A.writeCell wrapped coords (wrapAll (A.readCell o coords))
                        else
                            for i in 0L .. o.Extents[level] - 1L do walkOut (level + 1) (i :: acc)
                    walkOut 0 []
                    VArray wrapped
                | _ -> fail "a stage that returned no array"
            else
            let s1Elem = stageElemOf (kernelOf o1) a.ElemType
            let s2Elem = stageElemOf (kernelOf o2) s1Elem
            // The trailing wrappers run after stage 2 into the same store.
            let outElem =
                wrappers |> List.fold (fun acc w ->
                    match w with
                    | IRCompose _ -> acc
                    | _ -> stageElemOf w acc) s2Elem
            let s1 = A.allocDense s1Elem a.IndexTypes a.Extents
            // each stage is its own traversal (G242); a stage kernel is a
            // function body (lead ruling L18): a deferred map it reads is
            // evaluated privately where a cell executes the read, never forced
            // at the stage's start (G115's prelude force is gone)
            walk a s1 call1 0 []
            if wrappers.IsEmpty then
                let out = A.allocDense outElem a.IndexTypes a.Extents
                walk s1 out call2 0 []
                VArray out
            else
                // the trailing WRAPPERS are their own stage after the composition
                // (the compiled stage-on-stage form): stage 2 over every cell,
                // then the wrapper pass (Codex diff review 03cfa2dd, finding 3;
                // G242)
                let s2 = A.allocDense s2Elem a.IndexTypes a.Extents
                walk s1 s2 call2 0 []
                let out = A.allocDense outElem a.IndexTypes a.Extents
                walk s2 out wrapAll 0 []
                VArray out
        | _ -> raise (InterpUnsupported "compose-apply with multiple input arrays (M2.3)")
    | _ -> raise (InterpUnsupported "IRComposeApply: composition did not resolve to IRComposeObj")

/// Force an eager-op / compose-apply INPUT expr to a concrete BladeArray,
/// memoizing a deferred IRVar cell (resolveArraySource's double-consumer rule,
/// 0.3) so a second consumer of the same binding sees the already-materialized
/// array -- the value-space twin of forceDeferredArrayInput. A bare virtual
/// source fed directly to an eager op is not in the corpus (CodeGen's eager ops
/// index a materialized `.extents[0]`), so it gates.
// WALKER: evaluator -- forces an eager-op input to a stored array; default raises InterpUnsupported = "bare virtual source", safe because every eager-op caller then is refused (skip), never a wrong value
and private forceInputArray (st: InterpState) (env: Env) (arrExpr: IRExpr) : BladeArray =
    match resolveArraySource st env arrExpr with
    | SReal a -> a
    | SVirtual ->
        // A BARE single-slot plain range fed to an eager op (`sort(range<I>,
        // key)`, `sort(lo..hi, key)`, round 4 wave 4 D1): its iota, offset +
        // i, through the same force arm `let xs = 0..n` takes -- the twin of
        // the C++ lane's materialized / identity range source. Every other
        // virtual source still gates.
        match arrExpr with
        | IRRange _ ->
            (match forceExpr st env arrExpr with
             | VArray a -> a
             | _ -> raise (InterpUnsupported "eager op over a bare virtual source (materialize first)"))
        | _ -> raise (InterpUnsupported "eager op over a bare virtual source (materialize first)")

/// Resolve a sort key / mask predicate / compose-apply stage expr to a unary
/// Value->Value closure via resolveKernel (peels Reynolds, resolves through the
/// callables + synthetic table). Captures are bound from the site env, the same
/// way `resolveBinaryFold` and `forceComposeMeth` bind theirs; module-level
/// kernels additionally reach theirs via st.Global.
and private resolveUnaryKernel (st: InterpState) (env: Env) (kernel: IRExpr) : (Value -> Value) =
    match resolveKernel kernel with
    | Some rk when rk.Callable.Params.Length = 1 ->
        // Bind the kernel's declared captures from the SITE env, for exactly
        // the reason materializeObjectForApp does: `callCallable` passes no
        // captures and `evalCall` chains to the module-global scope only, so
        // a capture bound in an enclosing FUNCTION frame is invisible. A sort
        // key that reads the array being keyed on -- `sort(idxs, lambda(i: I)
        // -> a(i))`, the AD permutation route -- captures `a` that way, and
        // without this the key throws mid-comparison and the failure surfaces
        // as List.sortWith's opaque "failed to compare two elements".
        let caps =
            rk.Callable.Captures
            |> List.choose (fun c -> envTryFind env c.Id |> Option.map (fun cell -> (c.Id, cell)))
            |> Map.ofList
        (fun v -> Core.evalCall st rk.Callable caps [ v ])
    // a kernel that is a FUNCTION VALUE no resolution reaches (a closure held
    // by a binding) is evaluated once and applied as that value, as
    // resolveBinaryFold does (G260; round K, lane k10b: the compiled sort form)
    | None when (match stripUnits (typeOf kernel) with FuncElem _ -> true | _ -> false) ->
        let fv = Core.evalExpr st env kernel
        (fun v -> Core.applyValue st fv [ v ])
    | _ -> raise (InterpUnsupported "sort/mask kernel does not resolve to a unary callable")

/// Inline object_for application: `A [op] B` (bracketed OUTER product) and its
/// elementwise / single-array-broadcast siblings. Mirrors genObjectForApplication
/// (CodeGen.fs:6537): force each input array, resolve the (1- or 2-param) kernel
/// callable, allocate a fresh DENSE output of the carried type, and fill by
/// invoking the kernel per output cell. `objInfo.InputRanks` selects the shape
/// ([1;1] = outer m x p, [0;0] = elementwise m, [0] = single-array map). (The
/// two-array ELEMENTWISE binop `A + B` is re-synthesized by the checker as
/// `compute(zip <@> lambda)` and never reaches here.) The kernel's return type
/// IS the output element type (a comparison `[<]` produces bool), carried by
/// the output array type, so writeCell coerces the VBool cell.
and private materializeObjectForApp
        (st: InterpState) (env: Env) (outType: IRType) (objInfo: ObjectForInfo) (arrays: IRExpr list) : Value =
    let arrs = arrays |> List.map (forceInputArray st env)
    let kernel =
        match resolveKernel objInfo.Kernel with
        | Some rk -> rk.Callable
        | None -> raise (InterpUnsupported "object_for application: kernel does not resolve to a callable")
    // Bind the kernel's declared captures from the SITE env (makeClosure's
    // snapshot, done here because the kernel arrives as a raw callable, not a
    // closure value). evalCall chains frames to the module-global scope only,
    // so a capture bound in an enclosing FUNCTION frame -- e.g. the hoisted
    // scalar of a broadcast (`a - mymean(a)`) inside a function body -- is
    // invisible without this; the compiled backend forwards the same capture
    // via captureForwardName.
    let kernelCaptures =
        kernel.Captures
        |> List.choose (fun c ->
            match envTryFind env c.Id with
            | Some cell -> Some (c.Id, cell)
            | None -> None)
        |> Map.ofList
    let call (vs: Value list) : Value = Core.evalCall st kernel kernelCaptures vs
    // Output element type + dense index slots. genObjectForApplication derives
    // the element type from the KERNEL's return type (a comparison/logical op
    // produces bool) and IGNORES the IRApp's carried result type, which for
    // bool-returning OUTER forms the checker collapses to a bare scalar (the
    // compiled binary then prints such a binding's raw Array data POINTER,
    // masked to 0xPTR; the interp still materializes the true bool array so a
    // pointer-aware Print emitter can render the matching token). Prefer the
    // carried array type when present; else rebuild dense slots from the inputs.
    let outElem, srcIdxTys =
        match outType with
        | ArrayElem outArr -> outArr.ElemType, outArr.IndexTypes
        | _ ->
            let firstIdx (arr: BladeArray) = match arr.IndexTypes with ix :: _ -> [ix] | [] -> []
            kernel.RetType, (arrs |> List.collect firstIdx)
    match objInfo.InputRanks, arrs with
    | [1; 1], [ a; b ] ->
        // Outer product: out[i][j] = kernel(A[i], B[j]); dense m x p.
        let m = a.Extents[0]
        let p = b.Extents[0]
        let out = A.allocDense outElem srcIdxTys [| m; p |]
        for i in 0L .. m - 1L do
            for j in 0L .. p - 1L do
                A.writeCell out [ i; j ] (call [ A.peelDim a i; A.peelDim b j ])
        VArray out
    | ([0; 0] | [0]), a :: _ ->
        // Elementwise, or the single-array broadcast map: out[i, j, ..] =
        // kernel(A[i, j, ..], B[i, j, ..]) over a dense array of any rank.
        let extents = a.Extents
        if extents.Length > 1 && a.IndexTypes |> List.exists (fun ix -> ix.Symmetry <> SymNone || ix.IxKind <> IxKPlain) then
            raise (InterpUnsupported "object_for application: compact or keyed storage of several axes")
        let out = A.allocDense outElem srcIdxTys (Array.copy extents)
        let cellOf (idxs: int64 list) (x: BladeArray) =
            match List.splitAt (idxs.Length - 1) idxs with
            | rows, [ last ] ->
                let row =
                    rows |> List.fold (fun (r: BladeArray) i ->
                        match A.peelDim r i with
                        | VArray r' -> r'
                        | _ -> Blade.Failure.internalError "interpreter" "object_for application: a row that is no array") x
                A.peelDim row last
            | _ -> Blade.Failure.internalError "interpreter" "object_for application: an array without axes"
        let rec walk (d: int) (prefix: int64 list) =
            if d = extents.Length then
                let idxs = List.rev prefix
                A.writeCell out idxs (call (arrs |> List.map (cellOf idxs)))
            else for i in 0L .. extents[d] - 1L do walk (d + 1) (i :: prefix)
        walk 0 []
        VArray out
    | _ -> raise (InterpUnsupported "object_for application: unsupported input-rank configuration")

// materializeApply: the standard dense/co-iteration path (genApplyCombinator).

and private materializeApply (st: InterpState) (env: Env) (info0: ApplyInfo) (wrappers: IRExpr list) : Value =
    match tryCompoundHaloMap info0 with
    | Some (maskExpr, leadRank, tag) -> materializeCompoundHaloMap st env info0 wrappers maskExpr leadRank tag
    | None ->
    match tryCompoundRangeMap info0 with
    | Some (maskExpr, leadRank) -> materializeCompoundRangeMap st env info0 wrappers maskExpr leadRank
    | None ->
    match trySparseRangeMap info0 with
    | Some (src, leadRank) -> materializeSparseRangeMap st env info0 wrappers src leadRank
    | None ->
    if tryRowPeelMap info0 then materializeRowPeelMap st env info0 wrappers
    elif tryGroupedZipPeel info0 then materializeGroupedZipPeel st env info0 wrappers
    else
    match tryWreathApply info0 with
    | Some tie -> materializeWreathApply st env info0 wrappers tie
    | None ->
    if tryCompoundValueMap info0 then materializeCompoundValueMap st env info0 wrappers
    elif tryTabulatedBlockMap info0 then materializeTabulatedBlockMap st env info0 wrappers
    elif tryCompoundOuterMap info0 then materializeCompoundOuterMap st env info0 wrappers
    else
    gateInputs info0
    let info = applyFunctorWrappers st info0 wrappers
    let arrayNames = info.Arrays |> List.mapi (fun i _ -> $"a{i}")
    let cg = buildLoopNestCodeGen info arrayNames "out" st.Builder
    // Symmetric/antisymmetric/Hermitian output storage (compact) and Reynolds
    // kernels (permutation sum) are interpreted -- see the ArrayElem arm's
    // compact allocation and interpretNest's Reynolds path. Fused-joint output
    // levels (one loop level spanning d plain-dense source dims -- joint
    // symmetry over the compound axis) are materialized by interpretNest's
    // fused-peel arm (per-dim coordinate decode, mirrors CodeGen.fs:3087).
    // Resolve input array values by position.
    let inputs = Dictionary<int, ArraySource>()
    // G207: the compiled genComputeBinding order -- the NAMED operands first
    // (a deferred one is forced under its own name), then the INLINE operand
    // forms, which the compiled lanes materialize inside the map's own
    // emission. The kernel's deferred captures are not forced here: the
    // kernel reads them privately, per cell (lead ruling L18)
    info.Arrays |> List.iteri (fun i arr ->
        match arr with
        | IRVar _ -> inputs[i] <- resolveArraySource st env arr
        | _ -> ())
    // G207 (i): a RUNTIME range operand's extent is evaluated at its operand
    // position among the inline forms, ONCE per application (the compiled
    // lanes' operand order: `method_for(0..(100 / z), mask(d, ..))` divides
    // before the mask runs), and every later read of the level extent --
    // the output shape, each outer iteration of the nest -- reads the cache
    // (keyed by OPERAND POSITION and axis, never by the expression: two equal
    // extent expressions at two positions are two evaluations -- a mask
    // between them may change what they read; Codex diff review round 1)
    let rangeExtents = Dictionary<int * int, int64>()
    // G209: the start too, ONCE, lo before hi (evalRangeBounds) -- the nest
    // read it per cell
    let rangeOffsets = Dictionary<int, int64>()
    info.Arrays |> List.iteri (fun i arr ->
        match arr with
        | IRVar _ -> ()
        | IRRange (ixs, offset) ->
            if runtimeRangeOperand ixs offset then
                let (exts, off) = Core.evalRangeBounds st env ixs offset
                List.iteri2 (fun k (ix: IRIndexType) n ->
                    match ix.Extent with
                    | IRLit _ -> ()
                    | _ -> rangeExtents[(i, k)] <- n) ixs exts
                (match offset, off with
                 | Some o, Some v when (match o with IRLit _ -> false | _ -> true) -> rangeOffsets[i] <- v
                 | _ -> ())
            inputs[i] <- resolveArraySource st env arr
        | _ -> inputs[i] <- resolveArraySource st env arr)
    let cg = patchRangeOffsets cg rangeOffsets
    // G207 (3): the halo extent guard runs AFTER the capture prelude, as
    // genApplyCombinator's guard does after genComputeBinding's forces
    // HALO-EXTENT RUNTIME GUARD (BL8009) -- the interpreter twin of
    // genApplyCombinator's haloExtentGuards, checked ONCE before the nest.
    // A dense halo slot's declared inner extent is a literal; any array read
    // through the window (`IRBinOp(IRAdd, w, off)` with `w` typed by the
    // "__halowin|d:" tag) must have exactly that extent on the indexed slot.
    // Unresolvable targets are skipped (fail-open), matching the compiled
    // side's not-in-VarNames rule.
    (let haloDecl =
        info.Arrays
        |> List.collect (fun a -> match a with IRRange (ixs, _) -> ixs | _ -> [])
        |> List.choose (fun ix ->
            match ix.Tag with
            | Some tag when tag.StartsWith (haloWinTagPrefix + "d:") ->
                (match ix.Extent, haloAccessOfTag tag with
                 | IRLit (IRLitInt shrunk), Some h -> Some (tag, snd (haloDemand h (0L, shrunk)))
                 | _ -> None)
            | _ -> None)
        // Same-tag ambiguity rule as the compiled guard: equal-offset anonymous
        // halos with different extents collide on one tag -- drop it.
        |> List.groupBy fst
        |> List.choose (fun (tag, entries) ->
            match entries |> List.map snd |> List.distinct with
            | [ n ] -> Some (tag, n)
            | _ -> None)
        |> Map.ofList
     if not (Map.isEmpty haloDecl) then
        // The same shared scan the compiled guard consumes
        // (IRAccess.windowReadsOf): one matcher, two callers.
        for r in Blade.IRAccess.windowReadsOf (fun wv -> (Blade.IRAccess.denseHaloTagOf wv).IsSome) cg.KernelExpr do
            match Blade.IRAccess.denseHaloTagOf r.Window |> Option.bind (fun t -> Map.tryFind t haloDecl) with
            | Some declared ->
                (match envTryFind env r.ArrayId with
                 | Some cell ->
                     (match force st env cell.V with
                      | VArray a when r.Dim < a.Extents.Length && a.Extents[r.Dim] <> declared ->
                          raise (InterpPanic ("BL8009", "halo extent mismatch", None, 0))
                      | _ -> ())
                 | None -> ())
            | None -> ())
    let realAt (pos: int) =
        match inputs.TryGetValue pos with
        | true, SReal a -> a
        | _ -> raise (InterpUnsupported $"expected a materialized array at position {pos}")
    // Loop-level extent (mirror genLoopBoundExpr's EXTENT, pre-subtraction). A
    // fused-joint level's extent is the PRODUCT of the array's first d plain-dense
    // extents (the compound-axis cardinality), not a single dim.
    let levelExtent (b: LoopIndexBinding) : int64 =
        match b.FusedRank with
        | Some d ->
            let pos = match b.Elements with e :: _ -> e.ArrayPosition | [] -> 0
            let a = realAt pos
            [ 0 .. d - 1 ] |> List.fold (fun acc j -> acc * a.Extents[j]) 1L
        | None ->
        match b.Extent with
        | IRLit (IRLitInt n) -> n
        | IRCompoundMask _ -> raise (InterpUnsupported "compound-index loop level (M2.7)")
        | _ ->
            let pos = match b.Elements with e :: _ -> e.ArrayPosition | [] -> 0
            match inputs.TryGetValue pos with
            | true, SReal a -> a.Extents[b.ExtentDimRef]
            | _ ->
                let cached =
                    b.Elements |> List.tryPick (fun e ->
                        match e.Virtual, rangeExtents.TryGetValue ((e.ArrayPosition, e.DimIndex)) with
                        | (VirtualRange _ | VirtualReverse), (true, n) -> Some n
                        | _ -> None)
                match cached with
                | Some n -> n
                | None -> toI64 (Core.evalExpr st env b.Extent)
    // CO-ITERATION EXTENT GUARD (BL8011) -- the interpreter twin of
    // genApplyCombinator's guard, checked ONCE before the nest: every REAL
    // operand peeled at a co-iteration level must have the level's extent
    // (the first operand's) on the axis it is peeled along, or the walk
    // reads the shorter one past its end.
    coIterationGuard cg.Bindings inputs (levelExtent >> Some) (fun e ->
        match rangeExtents.TryGetValue ((e.ArrayPosition, e.DimIndex)) with
        | true, n -> Some n
        | _ -> rangeLiteralExtent info e)
    match cg.OutputType with
    | IRTScalar et ->
        let acc = { V = zeroOfElem et }
        interpretNest st env cg inputs realAt levelExtent (OutFold (acc, (fun a b -> N.evalBinOp IRAdd a b)))
        acc.V
    | ArrayElem arr ->
        // Outer extents come from the loop bindings; when the kernel returns an
        // ARRAY the output type carries its T-dimensions after them (stage S3,
        // manifestation M-C), so the allocation needs those trailing extents too
        // -- the interpreter's version of the short extents table that made the
        // compiled lane print `[[], []]`.
        // COUNTED BY RANK, NOT BY ENTRY -- the twin of the same correction in
        // CodeGen's extents table. A comm-licensed application over one identity
        // group gives the output a COMPOUND leading index (`SymIdx<2, I>` is ONE
        // entry of Rank 2), so comparing `IndexTypes.Length` against the loop-
        // level count made a rank-3 compact output look like it had no trailing
        // T-dimension at all: the allocation came out one axis short and the row
        // write ran off the end of the pool. Flat rank on both sides, and the
        // trailing ENTRIES peeled off the end until their ranks account for the
        // missing dims. Identical to the old `List.skip` on an all-rank-1
        // output, so the dense path is untouched.
        let outerExtents = cg.Bindings |> List.map levelExtent
        // A T-dim whose extent names no value -- a compiler-minted placeholder
        // or an abstract annotation axis (`A: T<u>^2`'s unknown, carrying an
        // identity: IR.mkAbstractAxisExtent) -- is read from the operand axis
        // carrying the SAME extent, at run time. The twin of CodeGenCuda's
        // `operandAxisCarrying`; evaluating the bare `?` was unsupported.
        let operandAxisExtent (extent: IRExpr) : int64 option =
            match extent with
            | IRParam (pn, _, _) ->
                // (an index name a signature takes as it comes tags its axis: `like J, K`)
                let minted = (pn.StartsWith "__" && pn.Contains "_inferred_n") || isAbstractAxisExtent extent
                info.ArrayTypes
                |> List.mapi (fun i at -> (i, at))
                |> List.tryPick (fun (i, at) ->
                    if at.IndexTypes |> List.exists (fun ix -> ix.Rank <> 1) then None
                    else
                        at.IndexTypes
                        |> List.tryFindIndex (fun ix -> ix.Extent = extent && (minted || ix.Tag = Some pn))
                        |> Option.bind (fun d ->
                            match inputs.TryGetValue i with
                            | true, SReal a when d < a.Extents.Length -> Some (a.Extents[d])
                            | _ -> None))
                |> Option.orElseWith (fun () ->
                    if not minted then None else
                    resolveKernel info.Kernel |> Option.bind (fun rk ->
                        capturedAxisCarrying rk.Callable extent |> Option.map (fun read -> toI64 (Core.evalExpr st env read))))
            | _ -> None
        let trailingExtents =
            let flatRank = arr.IndexTypes |> List.sumBy _.Rank
            let missing = flatRank - outerExtents.Length
            if missing <= 0 then []
            else
                let rec peel (acc: IRIndexType list) (taken: int)
                             (remaining: IRIndexType list) : IRIndexType list option =
                    if taken = missing then Some acc
                    elif taken > missing then None
                    else
                        match remaining with
                        | [] -> None
                        | ix :: rest -> peel (ix :: acc) (taken + ix.Rank) rest
                match peel [] 0 (List.rev arr.IndexTypes) with
                | Some tDimEntries ->
                    tDimEntries |> List.map (fun (ix: IRIndexType) ->
                        match operandAxisExtent ix.Extent with
                        | Some n -> n
                        | None -> toI64 (Core.evalExpr st env ix.Extent))
                // Boundary falls INSIDE a compound index: not a shape this
                // describes, so leave the allocation as it was.
                | None -> []
        let rowShaped = not (List.isEmpty trailingExtents)
        let extents = (outerExtents @ trailingExtents) |> Array.ofList
        st.Cells <- st.Cells + (extents |> Array.fold (*) 1L)
        // Compact storage iff the OUTPUT index type carries a real symmetry
        // group (adjacent-equal storage group). buildSymmVecWithStrict groups
        // sym/herm/antisym together, so hasRealSymmetry on ITS vec detects ALL
        // three compact classes; the strict vec drives the antisym diagonal drop.
        let (osym, ostrict) = buildSymmVecWithStrict cg.OutputType
        let outArr =
            if hasRealSymmetry osym then
                A.allocCompact arr.ElemType arr.IndexTypes extents (Array.ofList osym) (Array.ofList ostrict)
            else
                A.allocDense arr.ElemType arr.IndexTypes extents
        interpretNest st env cg inputs realAt levelExtent
            (if rowShaped then OutArrayRows outArr else OutArray outArr)
        VArray outArr
    | other -> raise (InterpUnsupported $"apply output type {nodeTypeName other}")

and private nodeTypeName (ty: IRType) : string =
    let case, _ = Microsoft.FSharp.Reflection.FSharpValue.GetUnionFields(ty, typeof<IRType>)
    case.Name

// Deduced OrbIdx (iterated-wreath) output: the interpreter's traversal nest
// (docs/plan-orbit-index-types.md 9 step 4; plan-orbidx-bijections.md 2).
//
// The interpreter's twin of CodeGen.genWreathApply, and must produce the same
// cells in the same order -- the corpus harness diffs the two. Both are
// driven by the verified reference emitter rather than a hand-rolled peeled
// nest: C++ instantiates `orb_visit<Levels...>`, this walks
// `OrbRank.visitStream`, and `blade test orbwreath` diffs the two
// cell-for-cell on every run -- two independent hand-written nests is the
// one thing this feature must not have. Like the compiled path, it bypasses
// `buildLoopNestCodeGen` entirely: that builder refuses a wreath input and
// has no concept of segment peeling for the depth-2 shape.

/// Is this application a deduced wreath tie? Same predicate, same arguments as
/// `deduceOutputType`'s and codegen's, so all three agree by construction.
and private tryWreathApply (info: ApplyInfo) : WreathTie option =
    match resolveKernel info.Kernel with
    | Some rk ->
        match deduceWreathTie info.ArrayTypes info.Identities
                              (rk.Callable.CommGroups @ rk.Callable.AntisymGroups)
                              (if info.HasReynolds then [] else rk.Callable.AntisymGroups)
                              info.KernelTDims
                              (info.KernelInputRanks |> List.exists (fun r -> r > 0))
                              info.HasReynolds
                              rk.Callable.SignParities with
        | WreathTied t -> Some t
        | WreathNoTie -> None
        | WreathKernelNotOdd (argPos, _, _) ->
            // Unreachable: the typecheck seam runs the same call with the same
            // arguments (SignParities is the summary it recorded) and refuses
            // the program before interpretation starts. Loud, not a fallback.
            Blade.Failure.internalError "interpreter" (sprintf "interpreter reached a wreath tie whose kernel is not \
provably sign-odd in tied argument %d; typecheck should have refused this application" argPos)
    | None -> None

/// Read one tied argument at a CANONICAL sub-key of the traversal stream.
/// Depth-1 inner classes go through `readCompact` (the same canonical reader
/// every SymIdx/AntisymIdx read uses, so the value comes from exactly the
/// cell the compiled `arr[c0][c1-c0]` subscript names); a wreath inner class
/// (depth >= 3) goes through `orbRank` on the pool. Neither is the mirrored
/// read: the sub-key is canonical by construction, so nothing folds.
and private wreathArgValue (arr: BladeArray) (innerLevels: (int * bool) list)
                           (n: int64) (subKey: int list) : Value =
    if List.length innerLevels >= 2 then
        A.wreathReadCanonical arr innerLevels n subKey
    else
        A.readCompact arr (subKey |> List.map int64)

// WALKER: evaluator -- evaluates an OrbIdx wreath apply; every default raises InterpUnsupported = "not interpreted", safe because test interp then skips the program
and private materializeWreathApply
        (st: InterpState) (env: Env) (info0: ApplyInfo) (wrappers: IRExpr list)
        (tie: WreathTie) : Value =
    if not (List.isEmpty wrappers) then
        raise (InterpUnsupported "functor-map wrapper over an OrbIdx (iterated-wreath) application")
    gateInputs info0
    match resolveKernel info0.Kernel with
    | None -> raise (InterpUnsupported "OrbIdx application: the kernel does not resolve to a callable")
    | Some rk ->
    let (elemTy, outIdxTys) =
        match info0.OutputType with
        | ArrayElem arr -> (arr.ElemType, arr.IndexTypes)
        | other -> raise (InterpUnsupported $"OrbIdx application output type {nodeTypeName other}")
    let n =
        match tie.BaseExtent with
        | IRLit (IRLitInt v) -> v
        | _ -> raise (InterpUnsupported "OrbIdx application: a wreath class needs a compile-time extent")
    // Every tied position holds the SAME object (that is what earned the tie),
    // so one resolve serves them all; resolving per position would force a
    // deferred source k times.
    let src =
        match resolveArraySource st env (List.head info0.Arrays) with
        | SReal a -> a
        | _ -> raise (InterpUnsupported "OrbIdx application: the tied argument is not a materialized array")
    let out = A.allocWreath elemTy outIdxTys tie.OutputLevels n
    // Kernel env: captures by reference + one reusable cell per param, exactly
    // as interpretNest builds them.
    let kenv = envChild env
    for c in rk.Callable.Captures do
        match envTryFind env c.Id with Some cell -> envBindRef kenv c.Id cell | None -> ()
    let paramCells = Dictionary<IRId, ValueRef>()
    for p in rk.Callable.Params do
        let cell = { V = VUnit }
        paramCells[p.VarId] <- cell
        envBindRef kenv p.VarId cell
    let innerAxes = tie.InnerLevels |> List.fold (fun a (r, _) -> a * r) 1
    let k = List.length tie.Positions
    let stream =
        match Blade.OrbRank.visitStreamChecked (orbRankLevels tie.OutputLevels) (int n) with
        | Ok s -> s
        | Error detail ->
            raise (InterpUnsupported ($"OrbIdx{(ppOrbitLevels tie.OutputLevels)} at extent {n}: {detail}"))
    let mutable pos = 0L
    for tuple in stream do
        let t = List.toArray tuple
        for j in 0 .. k - 1 do
            let subKey = [ for a in 0 .. innerAxes - 1 -> t[j * innerAxes + a] ]
            let v = wreathArgValue src tie.InnerLevels n subKey
            let p = tie.Positions[j]
            if p < rk.Callable.Params.Length then
                match paramCells.TryGetValue (rk.Callable.Params[p].VarId) with
                | true, cell -> cell.V <- v
                | _ -> ()
        A.wreathWriteAt out pos (evalKernelBody st kenv rk.Callable.Body)
        pos <- pos + 1L
    // The stream length and the (4) fold are INDEPENDENT computations of the
    // same number; pin them against each other, as the emitted C++ pins
    // `orb_cell_count`: a short stream leaves the pool tail zero-initialized
    // (plausible-looking data), and a long one would already have thrown.
    if pos <> int64 (A.wreathCellCount out) then
        Blade.Failure.internalError "interpreter" $"OrbIdx{(ppOrbitLevels tie.OutputLevels)} at extent {n}: the traversal visited {pos} cells but the class's fold says {(A.wreathCellCount out)}"
    st.Cells <- st.Cells + pos
    VArray out

/// Detect a `method_for(range<CompoundIdx<m>>) <@> kernel` map: the sole input
/// is a range whose sole index type is a compound mask. Returns (maskExpr,
/// leadRank). This is the ONE supported compound-range form (a compound slot
/// cannot mix with other index types -- CodeGen.fs:5971).
and private tryCompoundRangeMap (info: ApplyInfo) : (IRExpr * int) option =
    match info.Arrays with
    | [ IRRange (idxTys, _) ] ->
        (match idxTys with
         // A halo<CompoundIdx<m>, [..]> slot ALSO has IxKCompound + IRCompoundMask
         // but carries a "__halowin|" tag and reads via IRHaloUnhash (window
         // pointer into the table) -- a different peel. Exclude it (it stays a
         // clean skip rather than being mis-driven as a plain coordinate map).
         | [ ix ] when ix.IxKind = IxKCompound
                       && (match ix.Tag with Some t when t.StartsWith "__halowin|" -> false | _ -> true) ->
             (match ix.Extent with IRCompoundMask (m, _) -> Some (m, ix.Rank) | _ -> None)
         | _ -> None)
    | _ -> None

/// Materialize a range<CompoundIdx<m>> map to a Compound VALUE: iterate the
/// present cells (lex rank order), binding each kernel param to its tuple
/// COORDINATE via the index's O(1) unhash, storing the kernel result into the
/// compact buffer at that rank (CodeGen.fs:3054-3064 / 3696-3704). The output
/// shares the range's mask/index (same present tuples), trailing_stride 1.
and private materializeCompoundRangeMap
        (st: InterpState) (env: Env) (info0: ApplyInfo) (wrappers: IRExpr list)
        (maskExpr: IRExpr) (leadRank: int) : Value =
    if not (List.isEmpty wrappers) then
        raise (InterpUnsupported "functor-map wrapper over a range<CompoundIdx> map")
    let maskArr =
        match force st env (Core.evalExpr st env maskExpr) with
        | VArray a -> a
        // a mask over a compound (G128): its bits over the compound's
        // present cells, the flat view the C++ lane's range driver reads
        | VCompound cv -> A.compoundToDense cv
        | _ -> raise (InterpUnsupported "range<CompoundIdx>: mask is not an array")
    let leadExtents = maskArr.Extents
    let maskBits = A.maskToBits maskArr
    let (table, rankOf, card) = A.buildCompoundIndex leadExtents maskBits
    // Kernel + per-coordinate param plan from the SAME loop-nest builder CodeGen
    // uses (so the kernel body + param identities cannot drift).
    let arrayNames = info0.Arrays |> List.mapi (fun i _ -> $"a{i}")
    let cg = buildLoopNestCodeGen info0 arrayNames "out" st.Builder
    let (elemTy, outIdxTys) =
        match cg.OutputType with
        | ArrayElem arr -> (arr.ElemType, arr.IndexTypes)
        | other -> raise (InterpUnsupported $"range<CompoundIdx> map output type {nodeTypeName other}")
    // Kernel env: captures + reusable param cells (as interpretNest builds them).
    let kenv = envChild env
    bindKernelCaptures st env kenv cg.Captures cg.KernelExpr
    let paramCells = Dictionary<IRId, ValueRef>()
    for p in cg.KernelParams do
        let cell = { V = VUnit }
        paramCells[p.VarId] <- cell
        envBindRef kenv p.VarId cell
    // (paramVarId, coordinate index rc): the compound level's element bindings,
    // each `int64 <param> = <cidx>->unhash(r)[rc]`.
    let paramCoord =
        cg.Bindings |> List.collect (fun b -> b.Elements |> List.map (fun e -> (e.ParamVarId, e.RankComponent)))
    st.Cells <- st.Cells + card
    let results = Array.create (A.cellCount card) VUnit
    for r in 0 .. int card - 1 do
        let tuple = table[r]
        for (pv, rc) in paramCoord do
            match paramCells.TryGetValue pv with
            | true, cell -> cell.V <- VInt (tuple[rc])
            | _ -> ()
        results[r] <- evalKernelBody st kenv cg.KernelExpr
    VCompound
        { ElemType = elemTy
          IndexTypes = outIdxTys
          LeadRank = leadRank
          LeadExtents = leadExtents
          Mask = maskBits
          Table = table
          RankOf = rankOf
          Cardinality = card
          TrailingExtents = [||]
          Data = A.storeOfValues elemTy results }

/// Detect a `method_for(range<SparseIdx<keys>>) <@> kernel` map: the sole
/// input is a range whose sole index type is a sparse key set. Returns
/// (keys source, leadRank) -- the sparse twin of tryCompoundRangeMap.
and private trySparseRangeMap (info: ApplyInfo) : (SparseKeysSource * int) option =
    match info.Arrays with
    | [ IRRange (idxTys, _) ] ->
        (match idxTys with
         | [ ix ] when ix.IxKind = IxKSparse ->
             (match ix.Extent with IRSparseKeys src -> Some (src, ix.Rank) | _ -> None)
         | _ -> None)
    | _ -> None

/// Resolve a SparseKeysSource to its concrete key list (given order):
/// SkStatic entries are baked; SkRuntime forces the keys array and unpacks
/// its tuple elements (or bare integers for a rank-1 sparse).
and private resolveSparseKeys (st: InterpState) (env: Env) (src: SparseKeysSource) (leadRank: int) : int64[][] =
    match src with
    | SkStatic entries ->
        entries |> List.map Array.ofList |> Array.ofList
    // the closed-form domain: the same plan the C++ key builder walks,
    // enumerated here in F# (docs/plans/structural/06)
    | SkDomain plan -> enumerateDomain plan |> Array.ofList
    | SkRuntime (keysExpr, labels) ->
        // a coordinate held as text is its label's position (the C++ lane's label_positions)
        let positions =
            labels |> List.map (Option.map (fun (tag, texts) -> (tag, texts |> List.mapi (fun i s -> (s, int64 i)) |> dict))) |> Array.ofList
        let coordinate (c: int) (v: Value) : int64 =
            match v, Array.tryItem c positions |> Option.flatten with
            | VString s, Some (tag, at) ->
                (match at.TryGetValue s with
                 | true, p -> p
                 | _ -> raise (InterpPanic ("BL8006", $"index out of bounds: a key that is not a label of {tag}", None, 0)))
            | _ -> toI64 v
        let keysArr =
            match force st env (Core.evalExpr st env keysExpr) with
            | VArray a -> a
            | _ -> raise (InterpUnsupported "SparseIdx: keys operand is not an array")
        if keysArr.Extents.Length <> 1 then
            raise (InterpUnsupported "SparseIdx: keys array is not rank 1")
        Array.init (int (keysArr.Extents[0])) (fun i ->
            match A.readCell keysArr [ int64 i ] with
            | VTuple comps -> comps |> Array.mapi coordinate
            | scalar when leadRank = 1 -> [| coordinate 0 scalar |]
            | _ -> raise (InterpUnsupported "SparseIdx: keys array elements are not tuples"))

/// Materialize a range<SparseIdx<keys>> map to a Sparse VALUE: iterate the
/// keys IN GIVEN ORDER, binding each kernel param to its tuple COORDINATE, and
/// store the kernel result into the compact buffer at that rank -- the sparse
/// twin of materializeCompoundRangeMap (same param plan; the only differences
/// are the key source and the absence of a mask/grid).
and private materializeSparseRangeMap
        (st: InterpState) (env: Env) (info0: ApplyInfo) (wrappers: IRExpr list)
        (src: SparseKeysSource) (leadRank: int) : Value =
    if not (List.isEmpty wrappers) then
        raise (InterpUnsupported "functor-map wrapper over a range<SparseIdx> map")
    let keys = resolveSparseKeys st env src leadRank
    let (rankOf, card) = A.buildSparseIndex keys
    let arrayNames = info0.Arrays |> List.mapi (fun i _ -> $"a{i}")
    let cg = buildLoopNestCodeGen info0 arrayNames "out" st.Builder
    let (elemTy, outIdxTys) =
        match cg.OutputType with
        | ArrayElem arr -> (arr.ElemType, arr.IndexTypes)
        | other -> raise (InterpUnsupported $"range<SparseIdx> map output type {nodeTypeName other}")
    let kenv = envChild env
    bindKernelCaptures st env kenv cg.Captures cg.KernelExpr
    let paramCells = Dictionary<IRId, ValueRef>()
    for p in cg.KernelParams do
        let cell = { V = VUnit }
        paramCells[p.VarId] <- cell
        envBindRef kenv p.VarId cell
    let paramCoord =
        cg.Bindings |> List.collect (fun b -> b.Elements |> List.map (fun e -> (e.ParamVarId, e.RankComponent)))
    st.Cells <- st.Cells + card
    let results = Array.create (A.cellCount card) VUnit
    for r in 0 .. int card - 1 do
        let key = keys[r]
        for (pv, rc) in paramCoord do
            match paramCells.TryGetValue pv with
            | true, cell -> cell.V <- VInt (key[rc])
            | _ -> ()
        results[r] <- evalKernelBody st kenv cg.KernelExpr
    VSparse
        { ElemType = elemTy
          IndexTypes = outIdxTys
          LeadRank = leadRank
          Keys = keys
          RankOf = rankOf
          Cardinality = card
          TrailingExtents = [||]
          Data = A.storeOfValues elemTy results }

/// Detect a `method_for(halo<CompoundIdx<m>, [..]>) <@> lambda(w) -> ...` map:
/// the sole input is a range whose sole index is a compound mask carrying a
/// "__halowin|" tag. Returns (maskExpr, leadRank, haloTag).
and private tryCompoundHaloMap (info: ApplyInfo) : (IRExpr * int * string) option =
    match info.Arrays with
    | [ IRRange (idxTys, _) ] ->
        (match idxTys with
         | [ ix ] when ix.IxKind = IxKCompound ->
             (match ix.Tag, ix.Extent with
              | Some tag, IRCompoundMask (m, _) when tag.StartsWith "__halowin|" -> Some (m, ix.Rank, tag)
              | _ -> None)
         | _ -> None)
    | _ -> None

/// Materialize a compound-halo map: the ordinals walk the PRESENT cells, so
/// the window `w` at ordinal c exposes `w(o)` = the COORDINATE of the (c+o)-th
/// present cell (IRHaloUnhash over rank_to_tuple). The loop shrinks by the
/// halo's interior loss (runtime-cardinality bound minus window span,
/// IR.fs:3109-3120); each `w` binds to (coordinate column, center ordinal) so
/// IRHaloUnhash reads col[center+o]. Output: dense rank-1 over the shrunk axis.
and private materializeCompoundHaloMap
        (st: InterpState) (env: Env) (info: ApplyInfo) (wrappers: IRExpr list)
        (maskExpr: IRExpr) (leadRank: int) (tag: string) : Value =
    if not (List.isEmpty wrappers) then
        raise (InterpUnsupported "functor-map wrapper over a compound-halo map")
    if leadRank <> 1 then
        raise (InterpUnsupported "compound-halo over a rank>1 mask (rank-1 only)")
    let maskArr =
        match force st env (Core.evalExpr st env maskExpr) with
        | VArray a -> a
        | _ -> raise (InterpUnsupported "compound-halo: mask is not an array")
    let (table, _, card) = A.buildCompoundIndex maskArr.Extents (A.maskToBits maskArr)
    let start = Blade.Types.haloStartOffsetOfTag tag |> Option.defaultValue 0L
    let shrink = Blade.Types.haloShrinkOfTag tag |> Option.defaultValue 0L
    let outLen = card - shrink
    // Coordinate column: coordinate 0 of each present tuple, in rank order.
    let coordCol =
        VArray
            { ElemType = IRTScalar ETInt64
              IndexTypes = []
              Extents = [| card |]
              Data = SInt (Array.init (int card) (fun r -> table[r][0])) }
    let arrayNames = info.Arrays |> List.mapi (fun i _ -> $"a{i}")
    let cg = buildLoopNestCodeGen info arrayNames "out" st.Builder
    let elemTy =
        match cg.OutputType with
        | ArrayElem arr -> arr.ElemType
        | IRTScalar et -> IRTScalar et
        | other -> raise (InterpUnsupported $"compound-halo map output type {nodeTypeName other}")
    let param =
        match cg.KernelParams with
        | [ p ] -> p
        | _ -> raise (InterpUnsupported "compound-halo map: kernel is not single-parameter")
    let kenv = envChild env
    bindKernelCaptures st env kenv cg.Captures cg.KernelExpr
    let cell = { V = VUnit }
    envBindRef kenv param.VarId cell
    st.Cells <- st.Cells + (if outLen > 0L then outLen else 0L)
    let n = if outLen > 0L then int outLen else 0
    let results =
        Array.init n (fun c ->
            cell.V <- VTuple [| coordCol; VInt (int64 c + start) |]
            evalKernelBody st kenv cg.KernelExpr)
    VArray (A.mkDenseArray elemTy [] [| int64 n |] (A.storeOfValues elemTy results))

/// Detect a `method_for(x) <@> lambda(g) -> ...` ROW-PEEL map: the sole input
/// is a group_by result (first index IxKGroupOuter) or a ragged/DepIdx array
/// (some non-first index is ragged-family or IxKDepInner). Deliberately the
/// SAME predicate CodeGen's `tryRaggedPeel` gates on, so the two lanes agree
/// about which applies take the peel; the kernel receives each row as `g`.
///
/// "group_by result" means the outer tag WITH the per-row `IxKGroupMember`
/// axis `group_by` always types its result with. `tryRaggedPeel` only peels
/// an operand whose name resolves in `ctx.GroupedArrays` (a real `group_by`
/// binding); a group-DERIVED dense grid (a grouped co-iteration's array-valued
/// result) keeps the outer tag but not the member axis, misses that lookup,
/// and is iterated cell by cell in the ordinary nest -- so `grid <@> twice`
/// binds ELEMENTS there (loops/150), and must here too.
and private tryRowPeelMap (info: ApplyInfo) : bool =
    match info.ArrayTypes with
    | [ at ] ->
        let groupedOuter =
            match at.IndexTypes with
            | h :: rest -> h.IxKind = IxKGroupOuter && rest |> List.exists (fun ix -> ix.IxKind = IxKGroupMember)
            | [] -> false
        let raggedInner =
            at.IndexTypes.Length >= 2 &&
            at.IndexTypes |> List.skip 1 |> List.exists (fun ix ->
                isRaggedFamilyKind ix.IxKind || ix.IxKind = IxKDepInner)
        groupedOuter || raggedInner
    | _ -> false

/// Materialize a ROW-PEEL map (CodeGen's `tryRaggedPeel` in value space):
/// iterate the outer axis, bind the kernel's single param, and build the
/// output in whichever of the three shapes the OUTPUT TYPE calls for --
/// keyed on the output exactly as the emitter is, so the two lanes cannot
/// disagree about which shape an apply has:
///
///   * ELEMENTWISE (output keeps a ragged-family inner slot): the param binds
///     each ELEMENT and the result is shape-preserving ragged.
///   * ARRAY-VALUED ROWS (output rank >= 2, dense trailing): the param binds
///     the ROW and the kernel hands back a whole dense row.
///   * CONSUMING (output rank 1): the param binds the ROW and the kernel
///     collapses it to a scalar.
///
/// The input is a group_by result or a ragged/DepIdx array; `A.peelDim`
/// serves both from one SRagged store (per-row `lens`, not the parent's
/// placeholder inner extent), so `g(0)`, `reduce(g, +)` and `extents(g)` in
/// the body all see an ordinary rank-1 row.
and private materializeRowPeelMap (st: InterpState) (env: Env) (info: ApplyInfo) (wrappers: IRExpr list) : Value =
    // a `<$>` stage is composed into the kernel, as the compiled lane does
    // before its peel. A kernel that returns a whole ROW is left out: the stage
    // is a function of one cell.
    let returnsRow =
        match info.OutputType with
        | ArrayElem at ->
            at.IndexTypes.Length >= 2 && at.IndexTypes |> List.skip 1 |> List.forall (fun ix -> ix.IxKind = IxKPlain)
        | _ -> false
    if returnsRow && not wrappers.IsEmpty then
        raise (InterpUnsupported "functor-map wrapper over a row-peel map of whole rows")
    let info = applyFunctorWrappers st info wrappers
    let grouped =
        match resolveArraySource st env (info.Arrays[0]) with
        | SReal a -> a
        | _ -> raise (InterpUnsupported "row-peel map: input is not a materialized array")
    let arrayNames = info.Arrays |> List.mapi (fun i _ -> $"a{i}")
    let cg = buildLoopNestCodeGen info arrayNames "out" st.Builder
    let elemTy =
        match cg.OutputType with
        | ArrayElem arr -> arr.ElemType
        | IRTScalar et -> IRTScalar et
        | other -> raise (InterpUnsupported $"row-peel map output type {nodeTypeName other}")
    let param =
        match cg.KernelParams with
        | [ p ] -> p
        | _ -> raise (InterpUnsupported "row-peel map: kernel is not single-parameter")
    let kenv = envChild env
    bindKernelCaptures st env kenv cg.Captures cg.KernelExpr
    let cell = { V = VUnit }
    envBindRef kenv param.VarId cell
    let ngroups = int (grouped.Extents[0])
    let outIdxTys =
        match cg.OutputType with
        | ArrayElem arr -> arr.IndexTypes
        | _ -> []
    let outputIsRaggedShaped =
        outIdxTys.Length >= 2 &&
        (outIdxTys |> List.skip 1 |> List.exists (fun ix ->
            isRaggedFamilyKind ix.IxKind || ix.IxKind = IxKDepInner))
    let denseTrailingRows =
        not outputIsRaggedShaped &&
        outIdxTys.Length >= 2 &&
        (outIdxTys |> List.skip 1 |> List.forall (fun ix -> ix.IxKind = IxKPlain))
    let outputIsGroupShaped =
        outIdxTys.Length >= 2 && (outIdxTys |> List.skip 1 |> List.exists (fun ix -> ix.IxKind = IxKGroupMember))
    if outputIsGroupShaped then
        // PER-GROUP MAP over a group_by result (G90, group-rowmap v1; the C++
        // twin is tryRaggedPeel's group-shaped arm). The type checker admitted
        // it only as length-preserving, so the result is a grouped value over
        // the SAME grouping: the operand's row lengths, and its offsets array
        // BY REFERENCE -- the interpreter identifies a grouping by that
        // reference (the grouped co-iteration's same-keys test), and the C++
        // lane registers the map under the operand's grouping. Groups run
        // ascending; the kernel binds one ELEMENT (input rank 0) or the ROW
        // (rank 1), dispatched on the kernel input rank as the emitter is.
        let (rowStores, lens, offsets) =
            match grouped.Data with
            | SRagged (rows, lens, offs) -> (rows, lens, offs)
            | _ -> raise (InterpUnsupported "per-group map: input is not a CSR grouped store")
        let isElement =
            match info.KernelInputRanks with
            | [ 0 ] -> true
            | [ 1 ] -> false
            | _ -> raise (InterpUnsupported "per-group map: the kernel binds neither one element nor one row")
        st.Cells <- st.Cells + (lens |> Array.fold (+) 0L)
        let outRows =
            rowStores
            |> Array.mapi (fun g rowStore ->
                let rlen = if g < lens.Length then lens[g] else 0L
                let vals =
                    if isElement then
                        let rowArr =
                            { ElemType = grouped.ElemType
                              IndexTypes = (match grouped.IndexTypes with _ :: t -> t | [] -> [])
                              Extents = [| rlen |]
                              Data = rowStore }
                        Array.init (int rlen) (fun k ->
                            cell.V <- A.readCell rowArr [ int64 k ]
                            evalKernelBody st kenv cg.KernelExpr)
                    else
                        cell.V <- A.peelDim grouped (int64 g)
                        match evalKernelBody st kenv cg.KernelExpr with
                        | VArray row when row.Extents.Length = 1 && row.Extents[0] = rlen ->
                            Array.init (int rlen) (fun k -> A.readCell row [ int64 k ])
                        | VArray _ -> raise (InterpUnsupported "per-group map: a row kernel returned a row of another length (the type checker's grammar should have refused it)")
                        | _ -> raise (InterpUnsupported "per-group map: a row kernel returned a non-array")
                A.storeOfValues elemTy vals)
        VArray { ElemType = elemTy
                 IndexTypes = outIdxTys
                 Extents = Array.copy grouped.Extents
                 Data = SRagged (outRows, lens, offsets) }
    elif outputIsRaggedShaped then
        // ELEMENTWISE over a ragged array: shape-preserving. The param binds
        // each ELEMENT (not the row), and the result keeps the input's row
        // lengths -- the value-space twin of the emitter's fresh pool over
        // the parent's shared extents/lens/offsets.
        //
        // Grouped inputs never reach here: codegen refuses an elementwise map
        // over a group_by result outright (its output would need a grouped
        // type nothing downstream resolves lengths for), so such a program is
        // rejected before either lane runs it.
        let (rowStores, lens, offsets) =
            match grouped.Data with
            | SRagged (rows, lens, offs) -> (rows, lens, offs)
            | _ -> raise (InterpUnsupported "elementwise map over a ragged array: input is not a CSR ragged store")
        st.Cells <- st.Cells + (lens |> Array.fold (+) 0L)
        let outRows =
            rowStores
            |> Array.mapi (fun g rowStore ->
                // `lens` is the authority on a row's length (the parent's
                // inner extent is the max-row placeholder), same rule
                // A.peelDim follows.
                let rlen = if g < lens.Length then lens[g] else 0L
                let rowArr =
                    { ElemType = grouped.ElemType
                      IndexTypes = (match grouped.IndexTypes with _ :: t -> t | [] -> [])
                      Extents = [| rlen |]
                      Data = rowStore }
                let vals =
                    Array.init (int rlen) (fun k ->
                        cell.V <- A.readCell rowArr [ int64 k ]
                        evalKernelBody st kenv cg.KernelExpr)
                A.storeOfValues elemTy vals)
        VArray { ElemType = elemTy
                 IndexTypes = outIdxTys
                 Extents = Array.copy grouped.Extents
                 Data = SRagged (outRows, Array.copy lens, Array.copy offsets) }
    elif denseTrailingRows then
        let rows =
            Array.init ngroups (fun g ->
                cell.V <- A.peelDim grouped (int64 g)
                match evalKernelBody st kenv cg.KernelExpr with
                | VArray row -> row
                | _ -> raise (InterpUnsupported "row-peel map: array-valued kernel return produced a non-array row"))
        assembleArrayValuedRows st elemTy outIdxTys rows
    else
    st.Cells <- st.Cells + int64 ngroups
    let results =
        Array.init ngroups (fun g ->
            cell.V <- A.peelDim grouped (int64 g)
            evalKernelBody st kenv cg.KernelExpr)
    VArray (A.mkDenseArray elemTy [] [| int64 ngroups |] (A.storeOfValues elemTy results))

/// ARRAY-VALUED KERNEL ROWS over a peeled outer axis: one dense row per outer
/// cell, assembled into an [outer] x [kernel T-dims] array. SHARED BY BOTH
/// PEELS (the single-operand row peel and the grouped co-iteration), as
/// CodeGen's `emitRowValuedPeel` is shared by `tryRaggedPeel` and
/// `tryGroupedZipPeel` -- so the two cannot drift apart on the shape rule.
///
/// Trailing extents come off the FIRST row (self-describing, the compiled
/// size-on-first-row form). With no rows at all the compiled lane sizes the
/// trailing slots from the output type when the static evaluator settles them
/// and leaves them 0 otherwise (`emitRowValuedPeel`'s two sizing forms), and
/// so does this.
and private assembleArrayValuedRows
        (st: InterpState) (elemTy: IRType) (outIdxTys: IRIndexType list) (rows: BladeArray[]) : Value =
    let ngroups = rows.Length
    let trailing =
        match rows |> Array.tryHead with
        | Some row -> row.Extents
        | None ->
            outIdxTys
            |> List.skip 1
            |> List.map (fun ix -> defaultArg (tryEvalIntIR ix.Extent) 0L)
            |> Array.ofList
    let extents = Array.append [| int64 ngroups |] trailing
    st.Cells <- st.Cells + (extents |> Array.fold (*) 1L)
    let out = A.allocDense elemTy outIdxTys extents
    rows |> Array.iteri (fun g row ->
        let rec walk (dim: int) (acc: int64 list) =
            if dim = row.Extents.Length then
                A.writeCell out (int64 g :: List.rev acc) (A.readCell row (List.rev acc))
            else
                for j in 0L .. row.Extents[dim] - 1L do walk (dim + 1) (j :: acc)
        walk 0 [])
    VArray out

/// Detect a SAME-KEYS GROUPED CO-ITERATION, `method_for(zip(g1, ..., gk)) <@>
/// lambda(r1, ..., rk) -> ...` with every operand a `group_by` result -- the
/// interpreter twin of CodeGen's `tryGroupedZipPeel`. A grouped operand is one
/// whose outer axis is `IxKGroupOuter` AND which carries the per-row
/// `IxKGroupMember` axis: that pair is what `group_by` (and the structural
/// `segments` grouping) produce, and what the compiled lane's
/// `ctx.GroupedArrays` lookup admits. A group-DERIVED dense result shares the
/// outer tag but has no member axis; codegen's peel declines it (its name is
/// not in GroupedArrays) and iterates it in the ordinary nest, so it must not
/// be taken here either (`zip(sums, extents(gk))`, sql-group-by/044).
/// TypeCheck has already refused operands grouped by different keys; the
/// materializer still checks the row lengths agree before trusting that.
and private tryGroupedZipPeel (info: ApplyInfo) : bool =
    info.Arrays.Length >= 2
    && info.Arrays.Length = info.ArrayTypes.Length
    && info.ArrayTypes |> List.forall (fun at ->
        match at.IndexTypes with
        | outer :: rest ->
            outer.IxKind = IxKGroupOuter
            && rest |> List.exists (fun ix -> ix.IxKind = IxKGroupMember)
        | [] -> false)

/// Materialize a SAME-KEYS GROUPED CO-ITERATION (CodeGen `tryGroupedZipPeel`
/// in value space): ONE outer walk over the shared partition, every operand's
/// group `g` peeled at the same `g` and bound to its own row parameter, the
/// kernel collapsing the rows to a scalar (rank-1 output) or a whole dense row
/// (rank >= 2 output, the array-valued form shared with the single-operand
/// peel). The kernel ALWAYS receives rows here -- there is no element reading
/// of a co-iteration, exactly as the compiled peel binds a `RaggedRow` /
/// `Array<T,1>` per parameter whatever its annotation.
///
/// The kernel is invoked as the lifted callable (`Core.evalCall`), its
/// captures bound from the SITE env -- the compiled peel's `peelBodyExpr`
/// either inlines the same body or calls the same lifted callable, and the
/// value is the same either way. A row-SHAPED output is refused on the
/// compiled side before either lane runs it; it is declined here with the
/// same reason rather than given a meaning codegen does not have.
and private materializeGroupedZipPeel (st: InterpState) (env: Env) (info: ApplyInfo) (wrappers: IRExpr list) : Value =
    if not (List.isEmpty wrappers) then
        raise (InterpUnsupported "functor-map wrapper over a grouped co-iteration")
    let arrs =
        info.Arrays |> List.map (fun a ->
            match resolveArraySource st env a with
            | SReal x -> x
            | _ -> raise (InterpUnsupported "grouped co-iteration: operand is not a materialized array"))
    // ONE grouping, by identity: codegen peels only when every operand's name
    // resolves to the SAME group_keys emission (ctx.GroupedArrays); two
    // equal-valued groupings are two names and it refuses. `A.buildGroupBy`
    // shares the VGroupKeys value's own `Offsets` array into every result's
    // SRagged store, so reference identity of that array is the grouping's
    // identity here -- equal row lengths are not enough (a `let Z = zip(ga,
    // gb)` alias over two equal-keyed group_keys passes the typechecker).
    let offsetsOf (a: BladeArray) =
        match a.Data with
        | SRagged (_, _, offs) -> offs
        | _ -> raise (InterpUnsupported "grouped co-iteration: operand is not a CSR grouped store")
    let offs0 = offsetsOf arrs.Head
    if arrs.Tail |> List.exists (fun a -> not (obj.ReferenceEquals (offsetsOf a, offs0))) then
        raise (InterpUnsupported "grouped co-iteration: operands are not grouped by one group_keys binding (refused by codegen)")
    let callable =
        match resolveKernel info.Kernel with
        | Some rk when rk.Callable.Params.Length = arrs.Length -> rk.Callable
        | _ -> raise (InterpUnsupported "grouped co-iteration: kernel arity does not match the operand count")
    let outIdxTys =
        match info.OutputType with
        | ArrayElem a -> a.IndexTypes
        | _ -> []
    let outputIsRowShaped =
        outIdxTys.Length >= 2
        && outIdxTys |> List.skip 1 |> List.exists (fun ix ->
            isRaggedFamilyKind ix.IxKind || ix.IxKind = IxKGroupMember || ix.IxKind = IxKDepInner)
    if outputIsRowShaped then
        raise (InterpUnsupported "grouped co-iteration with a row-shaped result (refused by codegen: only row-consuming kernels)")
    // Output element type: codegen's chain -- the carried output type, else
    // the kernel's own return, else the first operand's element type.
    let outElem =
        match info.OutputType with
        | ArrayElem a -> a.ElemType
        | IRTScalar _ as t -> t
        | _ ->
            match callable.RetType with
            | IRTScalar _ as t -> t
            | ArrayElem a -> a.ElemType
            | _ -> arrs.Head.ElemType
    let outRank =
        match info.OutputType with
        | ArrayElem a -> a.IndexTypes |> List.sumBy _.Rank
        | _ -> 1
    let caps = bindCallCaptures st env callable
    let ngroups = int (arrs.Head.Extents[0])
    let rowAt (g: int) : Value =
        let args = arrs |> List.map (fun a -> A.peelDim a (int64 g))
        force st env (Core.evalCall st callable caps args)
    if outRank >= 2 then
        let rows =
            Array.init ngroups (fun g ->
                match rowAt g with
                | VArray row -> row
                | _ -> raise (InterpUnsupported "grouped co-iteration: array-valued kernel return produced a non-array row"))
        assembleArrayValuedRows st outElem outIdxTys rows
    else
    st.Cells <- st.Cells + int64 ngroups
    let results = Array.init ngroups rowAt
    VArray (A.mkDenseArray outElem [] [| int64 ngroups |] (A.storeOfValues outElem results))

/// Detect an elementwise map over a single compound VALUE whose output is a
/// compound of the same index (`(tk <@> lambda(x) -> floor(x)) |> compute`,
/// sql-group-by/027). CodeGen serves it in the general nest: the compound
/// level walks the present cells (`for r < tk.idx->cardinality`, element
/// `tk.data[r]`) and the output is a fresh compact buffer SHARING the input's
/// idx and trailing_stride (genApplyCombinator's compound-output arm). Only
/// the no-trailing-dims form is taken here -- the operand's whole type is the
/// one compound index -- so the walk is exactly "map the compact buffer";
/// anything wider keeps the gate.
and private tryCompoundValueMap (info: ApplyInfo) : bool =
    let isCompoundIx (ix: IRIndexType) =
        ix.IxKind = IxKCompound || ix.IxKind = IxKCompoundDynamic || ix.IxKind = IxKSparse
    // One operand (`method_for(y) <@> f`) or several co-iterated over the
    // same compound (`y * y`, an elementwise binop over compounds): every
    // operand a named compound with no trailing dims, the output the same.
    // Sparse arrays are taken alike: their keys, in their order, are the cells.
    // The compiled lanes key the output on the FIRST operand's index and
    // read cell r of each operand (CodeGen's shared-idx output; EmitLlvm's
    // compound value map, which refuses operands of different compounds);
    // materializeCompoundValueMap checks the masks agree at run time.
    // Behind a compound a named dense operand of one plain axis pairs with its
    // cells by position (decision G1091; the checker admits an unnamed axis only).
    let plain (ix: IRIndexType) = ix.IxKind = IxKPlain && ix.Symmetry = SymNone && ix.Rank <= 1
    match info.OutputType with
    | ArrayElem outAt when not info.Arrays.IsEmpty
                           && info.Arrays.Length = info.ArrayTypes.Length ->
        (match outAt.IndexTypes with
         | [ oix ] when isCompoundIx oix ->
             List.forall2 (fun a (at: IRArrayType) ->
                 (match a with IRVar _ -> true | _ -> false)
                 && (match at.IndexTypes with [ ix ] -> isCompoundIx ix || (plain ix && not at.IsVirtual) | _ -> false))
                 info.Arrays info.ArrayTypes
             && (match info.ArrayTypes.Head.IndexTypes with [ ix ] -> isCompoundIx ix | _ -> false)
         | _ -> false)
    | _ -> false

/// A map over ONE compound or sparse value with trailing axes, whose kernel takes
/// a cell or the innermost axes as a row (`method_for(B) <@> lambda(row) -> ..`):
/// the axes it leaves are the output's, over the operand's index. A sparse value without
/// trailing axes is taken here too, cell by cell (a compound's is tryCompoundValueMap).
and private tryTabulatedBlockMap (info: ApplyInfo) : bool =
    let plain (ix: IRIndexType) = ix.IxKind = IxKPlain && ix.Rank = 1 && ix.Symmetry = SymNone
    let tabulated (ix: IRIndexType) = ix.IxKind = IxKCompound || ix.IxKind = IxKCompoundDynamic || ix.IxKind = IxKSparse
    match info.Arrays, info.ArrayTypes, stripUnits info.OutputType with
    | [ IRVar _ | IRApp _ ], [ { IndexTypes = head :: tail } ], ArrayElem { IndexTypes = outHead :: outTail } ->
        tabulated head && (not tail.IsEmpty || head.IxKind = IxKSparse) && outHead.IxKind = head.IxKind && List.forall plain tail && List.forall plain outTail
        && outTail.Length <= tail.Length && info.KernelOutputRank = 0
        && not (snd (peelReynolds info.Kernel)).HasReynolds
        && (match resolveKernel info.Kernel with
            | Some { Callable = { Params = [ p ] } } ->
                (match stripUnits p.Type with
                 | ArrayElem row -> row.IndexTypes.Length = tail.Length - outTail.Length
                 | _ -> outTail.Length = tail.Length)
            | _ -> false)
    | _ -> false

and private materializeTabulatedBlockMap (st: InterpState) (env: Env) (info0: ApplyInfo) (wrappers: IRExpr list) : Value =
    let info = applyFunctorWrappers st info0 wrappers
    let source = force st env (Core.evalExpr st env info.Arrays.Head)
    let count, trailing, block =
        match A.tabulatedBlocks source with
        | Some b -> b
        | None -> raise (InterpUnsupported "tabulated block map: operand did not evaluate to a compound or sparse value")
    let callable =
        match resolveKernel info.Kernel with
        | Some rk -> rk.Callable
        | None -> raise (InterpUnsupported "tabulated block map: kernel does not resolve")
    let outAt =
        match stripUnits info.OutputType with
        | ArrayElem a -> a
        | _ -> raise (InterpUnsupported "tabulated block map: output is not an array")
    let caps = bindCallCaptures st env callable
    let kept = Array.truncate (outAt.IndexTypes.Length - 1) trailing
    let results = ResizeArray<Value>()
    // present cells in compact order, each block's kept axes row-major: the C++ nest
    let rec walk (depth: int) (v: Value) =
        match v with
        | VArray a when depth < kept.Length -> for i in 0L .. kept[depth] - 1L do walk (depth + 1) (A.peelDim a i)
        | v -> results.Add (force st env (Core.evalCall st callable caps [ v ]))
    for r in 0 .. count - 1 do
        match source with
        | VSparse sv when trailing.Length = 0 -> walk 0 (A.sparseCompactCell sv r)
        | _ -> walk 0 (VArray (block r))
    st.Cells <- st.Cells + int64 results.Count
    let data = A.storeOfValues outAt.ElemType (results.ToArray()) |> A.tabulatedStore kept
    match source with
    | VCompound cv -> VCompound { cv with ElemType = outAt.ElemType; IndexTypes = outAt.IndexTypes; TrailingExtents = kept; Data = data }
    | VSparse sv -> VSparse { sv with ElemType = outAt.ElemType; IndexTypes = outAt.IndexTypes; TrailingExtents = kept; Data = data }
    | v -> v

/// A compound first operand beside plain dense operands, all consumed as
/// cells. Co-iteration, compact symmetry and array-valued kernels retain their
/// existing paths. The output retains the first operand's index (G511 witness).
and private tryCompoundOuterMap (info: ApplyInfo) : bool =
    let plain (ix: IRIndexType) =
        ix.IxKind = IxKPlain && ix.Rank = 1 && ix.Symmetry = SymNone
    let compound (ix: IRIndexType) =
        ix.IxKind = IxKCompound || ix.IxKind = IxKCompoundDynamic
    match info.ArrayTypes, stripUnits info.OutputType with
    | first :: rest, ArrayElem output when not rest.IsEmpty ->
        not info.IsCoIteration && info.KernelOutputRank = 0
        && not (snd (peelReynolds info.Kernel)).HasReynolds
        && info.Arrays.Length = info.ArrayTypes.Length
        && (info.Arrays |> List.forall (function IRVar _ -> true | _ -> false))
        && (match first.IndexTypes, output.IndexTypes with
            | h :: tail, o :: ot -> compound h && compound o
                                   && List.forall plain tail && List.forall plain ot
            | _ -> false)
        && (rest |> List.forall (fun a -> not a.IndexTypes.IsEmpty && List.forall plain a.IndexTypes))
        && (match resolveKernel info.Kernel with
            | Some rk -> rk.Callable.Params.Length = info.Arrays.Length
                         && (rk.Callable.Params |> List.forall (fun p ->
                             match stripUnits p.Type with ArrayElem _ -> false | _ -> true))
            | None -> false)
    | _ -> false

and private materializeCompoundOuterMap (st: InterpState) (env: Env) (info0: ApplyInfo) (wrappers: IRExpr list) : Value =
    let info = applyFunctorWrappers st info0 wrappers
    let operands = info.Arrays |> List.map (fun a -> force st env (Core.evalExpr st env a))
    let cv =
        match operands.Head with
        | VCompound c -> c
        | _ -> raise (InterpUnsupported "compound outer map: first operand is not compound")
    let dense = operands.Tail |> List.map (function
        | VArray a -> a
        | _ -> raise (InterpUnsupported "compound outer map: trailing operand is not dense"))
    let callable =
        match resolveKernel info.Kernel with
        | Some rk -> rk.Callable
        | None -> raise (InterpUnsupported "compound outer map: kernel does not resolve")
    let outAt =
        match stripUnits info.OutputType with
        | ArrayElem a -> a
        | _ -> raise (InterpUnsupported "compound outer map: output is not an array")
    let caps = bindCallCaptures st env callable
    let trailing = Array.append cv.TrailingExtents (dense |> Seq.collect _.Extents |> Array.ofSeq)
    let stride = Array.fold (*) 1L trailing
    let count = cv.Cardinality * stride
    st.Cells <- st.Cells + count
    let results = Array.zeroCreate<Value> (A.cellCount count)
    let mutable next = 0
    // Compact-leading ordinal, its trailing coordinates, then the Cartesian
    // coordinates of each dense operand: the C++ nest's storage order.
    let rec operandsAt (arrays: BladeArray list) revArgs =
        match arrays with
        | [] ->
            results[next] <- force st env (Core.evalCall st callable caps (List.rev revArgs))
            next <- next + 1
        | a :: rest ->
            let rec cellsAt dim revCoords =
                if dim = a.Extents.Length then
                    operandsAt rest (A.readCell a (List.rev revCoords) :: revArgs)
                else
                    for i in 0L .. a.Extents[dim] - 1L do cellsAt (dim + 1) (i :: revCoords)
            cellsAt 0 []
    for i in 0 .. A.compoundCompactCount cv - 1 do
        operandsAt dense [ A.compoundCompactCell cv i ]
    VCompound { cv with ElemType = outAt.ElemType
                        IndexTypes = outAt.IndexTypes
                        TrailingExtents = trailing
                        Data = A.storeOfValues outAt.ElemType results |> A.tabulatedStore trailing }

/// Materialize the compound-value map (see tryCompoundValueMap): the kernel
/// binds each present cell's VALUE, in compact (rank) order, and the result is
/// a Compound VALUE over the SAME present cells -- the interpreter's twin of
/// the shared-idx output buffer.
and private materializeCompoundValueMap (st: InterpState) (env: Env) (info: ApplyInfo) (wrappers: IRExpr list) : Value =
    if not (List.isEmpty wrappers) then
        raise (InterpUnsupported "functor-map wrapper over a compound-value map")
    let values = info.Arrays |> List.map (fun a -> force st env (Core.evalExpr st env a))
    let cardinality, trailingStride =
        let part (ofCompound: CompoundValue -> int64) (ofSparse: SparseValue -> int64) (v: Value) =
            match v with
            | VCompound cv -> ofCompound cv
            | VSparse sv -> ofSparse sv
            | _ -> raise (InterpUnsupported "compound-value map: operand did not evaluate to a compound or sparse value")
        part _.Cardinality _.Cardinality, part _.TrailingStride _.TrailingStride
    let first =
        match values with
        | (VCompound _ | VSparse _ as v) :: _ -> v
        | _ -> raise (InterpUnsupported "compound-value map: the first operand did not evaluate to a compound or sparse value")
    let n = int (cardinality first)
    let isFiltered (v: Value) = match v with VCompound _ | VSparse _ -> true | _ -> false
    for o in values do
        if isFiltered o && trailingStride o <> 1L then
            raise (InterpUnsupported "compound-value map with trailing dims (only the rank-1 compact view is interpreted)")
    // Co-iterated filtered operands must be cells of ONE index: the same present tuples in the
    // same order (a shared table, an equal mask, an equal key list). Anything else is the
    // co-iteration mismatch (BL8011), the compiled lanes' `same_cells`, checked after the
    // kernel captures (forced by the compiled genComputeBinding before the map) and before
    // the first cell (gaps G249, G1467). A dense array of one axis beside a compound has a
    // cell for each kept one, or it is the same mismatch.
    let sameCells (a: Value) (b: Value) =
        match a, b with
        | VCompound x, VCompound y -> obj.ReferenceEquals (x.Table, y.Table) || (x.LeadExtents = y.LeadExtents && x.Mask = y.Mask)
        | VSparse x, VSparse y -> obj.ReferenceEquals (x.Keys, y.Keys) || x.Keys = y.Keys
        | _ -> false
    for o in values do
        let agrees =
            match first, o with
            | VCompound _, VArray d when d.Extents.Length = 1 -> d.Extents[0] = cardinality first
            | _, (VCompound _ | VSparse _) -> sameCells first o
            | _ -> raise (InterpUnsupported "compound-value map: an operand is neither a filtered array nor a dense array of one axis beside a compound")
        if not agrees then
            raise (InterpPanic ("BL8011", "co-iteration extent mismatch", None, 0))
    let callable =
        match resolveKernel info.Kernel with
        | Some rk when rk.Callable.Params.Length = values.Length -> rk.Callable
        | _ -> raise (InterpUnsupported "compound-value map: kernel arity differs from the operand count")
    let outAt =
        match info.OutputType with
        | ArrayElem a -> a
        | _ -> raise (InterpUnsupported "compound-value map: output is not an array type")
    // G173 (2): the kernel's deferred captures, after the inputs, before the
    // first cell -- forced above, ahead of the G249 cardinality guard
    let caps = bindCallCaptures st env callable
    let denses =
        values |> List.map (function
            | VSparse sv -> A.sparseToDense sv
            | VCompound cv -> A.compoundToDense cv
            | VArray d -> d
            | _ -> raise (InterpUnsupported "compound-value map: operand"))
    st.Cells <- st.Cells + int64 n
    let results =
        Array.init n (fun r ->
            let args = denses |> List.map (fun d -> A.readCell d [ int64 r ])
            force st env (Core.evalCall st callable caps args))
    let data = A.storeOfValues outAt.ElemType results
    match first with
    | VSparse sv -> VSparse { sv with ElemType = outAt.ElemType; IndexTypes = outAt.IndexTypes; Data = data }
    | VCompound cv -> VCompound { cv with ElemType = outAt.ElemType; IndexTypes = outAt.IndexTypes; Data = data }
    | v -> v

/// The binding an IRFiltered node stands for.
and private filteredBinding (ty: IRType) : IRBinding =
    { Id = 0; Name = ""; Type = ty; Value = IRLit IRLitUnit; IsConst = true; IsMutable = false }

/// Build a Compound VALUE for a `let B = compound(dense, mask)` binding (recorded
/// in IRModule.CompoundInits). Run.fs intercepts the binding at its position in
/// the sequence -- like RandomInits -- and calls this with the lowered dense/mask
/// exprs; both are forced to concrete arrays here, then bundled via the pure
/// ArrayOps builder. Mirrors CodeGen.genCompoundInitBinding (CodeGen.fs:8581).
and materializeCompoundBinding
        (st: InterpState) (env: Env) (binding: IRBinding) (denseExpr: IRExpr) (maskExpr: IRExpr) : Value =
    let forceArr (e: IRExpr) (what: string) : BladeArray =
        match force st env (Core.evalExpr st env e) with
        | VArray a -> a
        // A compound operand (`compound(J, mask(J, p))`, G128): its present
        // cells in lex order, the flat view the mask over it was built on --
        // the C++ lane's gather by position over J's compact buffer.
        | VCompound cv -> A.compoundToDense cv
        | _ -> raise (InterpUnsupported $"compound() {what} operand is not an array")
    match binding.Type with
    | ArrayElem arrTy ->
        let dense = forceArr denseExpr "dense"
        let mask = forceArr maskExpr "mask"
        // G283: the constructor's extent guard (BL8011), the compiled lanes'
        // check before the index build -- the mask's leading extents against
        // the dense operand's (the scatter walks the mask's grid)
        for d in 0 .. mask.Extents.Length - 1 do
            if d >= dense.Extents.Length || dense.Extents[d] <> mask.Extents[d] then
                raise (InterpPanic ("BL8011", "co-iteration extent mismatch", None, 0))
        let cv = A.buildCompound arrTy dense mask
        st.Cells <- st.Cells + cv.Cardinality * cv.TrailingStride
        VCompound cv
    | _ -> raise (InterpUnsupported "compound() binding is not an array type")

/// Build a Sparse VALUE for a `let S = sparse(values, keys)` binding (recorded
/// in IRModule.SparseInits). The keys source rides the binding TYPE's
/// IRSparseKeys extent; the values' LEADING dim is the key axis and any
/// remaining dims fold into the trailing stride (buildSparse), copied straight
/// into the compact buffer in key order -- no scatter. A |values| != |keys|
/// mismatch panics (BL8001), mirroring genSparseInitBinding's runtime guard.
and materializeSparseBinding
        (st: InterpState) (env: Env) (binding: IRBinding) (valuesExpr: IRExpr) : Value =
    match binding.Type with
    | ArrayElem arrTy ->
        let sparseIx =
            arrTy.IndexTypes
            |> List.tryFind (fun ix -> ix.IxKind = IxKSparse)
            |> Option.defaultWith (fun () -> raise (InterpUnsupported "sparse() binding is not a SparseIdx array type"))
        let src =
            match sparseIx.Extent with
            | IRSparseKeys src -> src
            | _ -> raise (InterpUnsupported "sparse() binding: keys source is not a SparseIdx extent")
        let keys = resolveSparseKeys st env src sparseIx.Rank
        let (rankOf, card) = A.buildSparseIndex keys
        let values =
            match force st env (Core.evalExpr st env valuesExpr) with
            | VArray a -> a
            | _ -> raise (InterpUnsupported "sparse() values operand is not an array")
        let sv = A.buildSparse arrTy values keys rankOf card
        st.Cells <- st.Cells + sv.Cardinality * sv.TrailingStride
        VSparse sv
    | _ -> raise (InterpUnsupported "sparse() binding is not an array type")

/// Resolve one `info.Arrays.[pos]` to an ArraySource. Virtual sources
/// (range/reverse/blocked) carry no store. A deferred `IRVar` input is forced
/// AND its cell overwritten with the materialized array (forceDeferredArrayInput's
/// double-consumer memoization, 0.3).
and private resolveArraySource (st: InterpState) (env: Env) (arr: IRExpr) : ArraySource =
    match arr with
    | IRRange _ | IRVirtualReverse _ -> SVirtual
    | IRVar (id, _) ->
        match envTryFind env id with
        | Some cell ->
            match cell.V with
            | VArray a -> SReal a
            // A compound/sparse operand of an eager op (sort/reduce/set-op)
            // walks its compact present-cell buffer as a plain dense rank-1
            // array (4.1 compound-operand path; sparse in key order).
            | VCompound cv -> SReal (A.compoundToDense cv)
            | VSparse sv -> SReal (A.sparseToDense sv)
            // G243: an EARLIER private operand of the fold being evaluated,
            // read by a later one: its private value (the C++ temporary),
            // never forced under its own name
            | VDeferred _ when st.PrivateOperandVals.ContainsKey id -> SReal (st.PrivateOperandVals[id])
            | VDeferred (dexpr, _) as d ->
                let fv = force st env d
                // memoize once (a second consumer sees the array) -- except a
                // MODULE map read inside a function call: its evaluation there
                // is private, per reading statement, never stored under the
                // module name (G75; gap G257: `force` already skips the memo)
                // -- and never under reading B, which keeps nothing in a cell
                if st.Reading <> ReadingAtUse
                   && not (st.FunctionCallDepth > 0 && st.DeferredBindingIndex.ContainsKey dexpr) then
                    cell.V <- fv
                (match fv with
                 | VArray a -> SReal a
                 | VCompound cv -> SReal (A.compoundToDense cv)
                 | VSparse sv -> SReal (A.sparseToDense sv)
                 | _ -> raise (InterpUnsupported "deferred array input did not force to an array"))
            | other ->
                (match other with
                 | VArray a -> SReal a
                 | VCompound cv -> SReal (A.compoundToDense cv)
                 | VSparse sv -> SReal (A.sparseToDense sv)
                 | _ -> raise (InterpUnsupported "array input var is not an array"))
        | None ->
            match Core.evalExpr st env arr with
            | VArray a -> SReal a
            | VCompound cv -> SReal (A.compoundToDense cv)
            | VSparse sv -> SReal (A.sparseToDense sv)
            | _ -> raise (InterpUnsupported "array input var unbound")
    | _ ->
        match force st env (Core.evalExpr st env arr) with
        | VArray a -> SReal a
        | VCompound cv -> SReal (A.compoundToDense cv)
        | VSparse sv -> SReal (A.sparseToDense sv)
        | _ -> raise (InterpUnsupported "array input expression is not an array")

// Bind a kernel's capture cells into `kenv`. A capture id absent from the
// environment AND from the callables table cannot be resolved -- if the
// kernel expression actually READS it, evaluation is guaranteed to panic
// BL8004 (unbound variable) mid-kernel. That is an interpreter LIMIT, not a
// program error: the compiled side resolves such captures by NAME
// (captureForwardName's source-name fallback), e.g. an HM-cloned nested
// kernel slot whose capture ids still point at the original function's
// params. Classify it as unsupported so the harness reports
// SKIP-UNSUPPORTED instead of a crash-red.
//
// The reference check matters: capture analysis deliberately OVER-reports
// free vars (safe on the emit side, where buildCaptures filters), so a dead
// capture that the kernel never reads must keep the silent-skip behavior --
// refusing on it would demote passing diffs to skips. A miss that IS in the
// callables table also stays silent: evalExpr's IRVar arm reifies it as a
// closure.
/// The capture map for invoking a kernel as its LIFTED CALLABLE
/// (`Core.evalCall`), under exactly `bindKernelCaptures`' policy: captures
/// bound from the site env, and a capture that is unresolvable by id AND read
/// by the body is an interpreter limit (InterpUnsupported -> skip), never a
/// mid-kernel BL8004 that would read as a fault in the program.
and private bindCallCaptures (st: InterpState) (env: Env) (callable: IRCallable) : Map<IRId, ValueRef> =
    let kenv = envChild env
    bindKernelCaptures st env kenv callable.Captures callable.Body
    callable.Captures
    |> List.choose (fun c -> envTryFind env c.Id |> Option.map (fun cell -> (c.Id, cell)))
    |> Map.ofList

and private bindKernelCaptures (st: InterpState) (env: Env) (kenv: Env) (caps: CaptureInfo list) (kernelExpr: IRExpr) : unit =
    let mutable referenced = Unchecked.defaultof<Set<IRId>>
    let mutable referencedComputed = false
    for c in caps do
        match envTryFind env c.Id with
        | Some cell -> envBindRef kenv c.Id cell
        | None ->
            if not (st.Callables.ContainsKey c.Id) then
                if not referencedComputed then
                    referenced <- collectVarRefsIR kernelExpr
                    referencedComputed <- true
                if Set.contains c.Id referenced then
                    raise (InterpUnsupported
                               $"kernel capture '{c.Name}' not resolvable by id (nested HM-specialized kernel)")

// interpretNest: the nest interpreter (analog of genLoopNest). Outermost-first
// recursion; bound = Extent - SumBoundDependencies - StrictOffset; per-level
// element peeling arm-for-arm; innermost kernel via Core.evalExpr.

and private interpretNest
        (st: InterpState) (env: Env) (cg: LoopNestCodeGen)
        (inputs: Dictionary<int, ArraySource>) (realAt: int -> BladeArray)
        (levelExtent: LoopIndexBinding -> int64) (out: OutTarget) : unit =
    let bindings = cg.Bindings |> Array.ofList
    let n = bindings.Length
    let idxVals : int64[] = Array.zeroCreate n
    // Kernel env: child of the deferred env (so module bindings + enclosing
    // locals remain reachable), with capture cells + reusable param cells.
    let kenv = envChild env
    bindKernelCaptures st env kenv cg.Captures cg.KernelExpr
    let paramCells = Dictionary<IRId, ValueRef>()
    for p in cg.KernelParams do
        let cell = { V = VUnit }
        paramCells[p.VarId] <- cell
        envBindRef kenv p.VarId cell
    // A zero-level nest passes whole operands to its kernel. No peel runs
    // to fill the parameter cells (e.g. a fused partial fold specialized to
    // a rank-one row), so bind the resolved arrays directly. This mirrors
    // genLoopNestStreamed's zero-level parameter-name initialization.
    if n = 0 && cg.KernelParams.Length = cg.InputArrayNames.Length then
        cg.KernelParams |> List.iteri (fun pos p ->
            paramCells[p.VarId].V <- VArray (realAt pos))

    // Reynolds term plan (precomputed once per nest; iteration-invariant). The
    // kernel is summed over the surviving parameter permutations exactly as
    // CodeGen.genKernelExprWithReynolds renders it (CodeGen.fs:3531). buildKey
    // REUSES CodeGen.canonicalKey with a synthetic per-index name map -- a
    // consistent bijective renaming of CodeGen's peeled C++ names -- so the
    // dedup / coefficient / first-occurrence ordering are IDENTICAL to the
    // compiled binary by construction.
    // A `<$>` / `@>>` stack over the map is the envelope's POST stage, applied
    // to the sum (IR.composeFunctorWrappers, R20); the permutations sum the TERM.
    let (reynoldsTerm, reynoldsPost) =
        if cg.HasReynolds && cg.KernelParams.Length >= 2 then splitReynoldsPost cg.KernelExpr
        else (cg.KernelExpr, None)
    let reynoldsPlan : (ValueRef[] * Blade.ReynoldsCore.ReynoldsTermPlan) option =
        if cg.HasReynolds && cg.KernelParams.Length >= 2 then
            let n = cg.KernelParams.Length
            let paramNames = Array.init n (fun i -> $"__rp{i}")
            let permNameMap (perm: int list) : Map<int, string> =
                cg.KernelParams
                |> List.mapi (fun i p -> (p.VarId, paramNames[perm[i]]))
                |> List.fold (fun acc (vid, nm) -> Map.add vid nm acc) Map.empty
            let plan =
                Blade.ReynoldsCore.reynoldsTermPlan n cg.IsAntisymmetric
                    (fun perm -> Blade.CodeGen.canonicalKey (permNameMap perm) reynoldsTerm)
            let pcells = cg.KernelParams |> List.map (fun p -> paramCells[p.VarId]) |> Array.ofList
            Some (pcells, plan)
        else None

    // Evaluate the Reynolds permutation sum for the CURRENT peeled param values,
    // mirroring genKernelExprWithReynolds's formatTerm/sumExpr semantics:
    //   symmetric : sum_i (coeff_i==1 ? v_i : coeff_i * v_i)   [coeffs > 0]
    //   antisym   : first term signed; later negative terms SUBTRACTED
    //               (acc - |c|*v), positive ADDED (acc + c*v); |c|==1 drops
    //               the multiply. Empty plan -> 0.0.
    let scaleCoeff (c: int) (v: Value) : Value = N.evalBinOp IRMul (VFloat (float c)) v
    let evalReynolds (pcells: ValueRef[]) (plan: Blade.ReynoldsCore.ReynoldsTermPlan) : Value =
        let origVals = pcells |> Array.map _.V
        let evalPerm (perm: int list) : Value =
            perm |> List.iteri (fun i src -> pcells[i].V <- origVals[src])
            evalKernelBody st kenv reynoldsTerm
        let sum =
            match plan.Terms with
            | [] -> VFloat 0.0
            | (coeff0, perm0) :: rest ->
                let v0 = evalPerm perm0
                let mutable acc =
                    if cg.IsAntisymmetric then
                        if abs coeff0 = 1 then (if coeff0 > 0 then v0 else N.evalUnaryOp IRNeg v0)
                        else scaleCoeff coeff0 v0
                    else
                        if coeff0 = 1 then v0 else scaleCoeff coeff0 v0
                for (coeff, perm) in rest do
                    let v = evalPerm perm
                    if cg.IsAntisymmetric && coeff < 0 then
                        let part = if abs coeff = 1 then v else scaleCoeff (abs coeff) v
                        acc <- N.evalBinOp IRSub acc part
                    else
                        let part = if coeff = 1 then v else scaleCoeff coeff v
                        acc <- N.evalBinOp IRAdd acc part
                acc
        // Restore the peeled values so the next output cell starts clean.
        Array.iteri (fun i (c: ValueRef) -> c.V <- origVals[i]) pcells
        // ...then the post stage, once, on the summed value.
        match reynoldsPost with
        | None -> sum
        | Some p ->
            let penv = envChild kenv
            envBind penv p.Params.Head.VarId sum |> ignore
            evalKernelBody st penv p.Body

    // Peel one element at `level` given the current per-position peeled arrays
    // (immutable Map threaded down the recursion -- sibling iterations don't see
    // each other's peels) and the "sliced?" set (positions peeled at an ancestor
    // level). Returns the updated (curArrays, slicedSet). Mirrors
    // genElementBindingNew arm-for-arm in value space.
    let peelElement (b: LoopIndexBinding) (elem: ElementBinding) (extent: int64)
                    (curArrays: Map<int, BladeArray>) (sliced: Set<int>) : Map<int, BladeArray> * Set<int> =
        let i = idxVals[b.Level]
        match elem.Virtual with
        // range<I>: the param is the ABSOLUTE coordinate -- the loop counter
        // plus the levels it is measured from plus the strict step (plus a
        // literal offset). For a plain level that is the counter; for a level
        // of range<SymIdx<r,N>> / range<AntisymIdx<r,N>> it is the canonical
        // index (docs/formalism.md 7.3). CodeGen's VirtualRange arm and
        // EmitLlvm.applyToArr bind the same value.
        | VirtualRange off ->
            let canonical = i + (b.BoundDependencies |> List.sumBy (fun d -> idxVals[d])) + int64 b.StrictOffset
            let offV = match off with Some o -> toI64 (Core.evalExpr st kenv o) | None -> 0L
            paramCells[elem.ParamVarId].V <- VInt (canonical + offV)
            (curArrays, sliced)
        | VirtualReverse ->
            paramCells[elem.ParamVarId].V <- VInt (extent - 1L - i)
            (curArrays, sliced)
        | RealArray when b.FusedRank.IsSome ->
            // Arc-1 fused JOINT level (IRLoopStructure.fuseJointSLevels; genElementBinding
            // CodeGen.fs:3087): spans the array's whole d-dim plain-dense S-block.
            // The loop var is a left-justified compound coordinate; component 0
            // shifts it to the ABSOLUTE compound coord p (bound deps + strict
            // offset), then component rc decodes its per-dim coordinate
            //   coord_rc = (p / prod_{j>rc} n_j) % n_rc
            // (row-major lex) and peels ONE dim of the progressively-sliced array.
            // The d components chain through curArrays[pos]; the final (rc = d-1)
            // peel binds the kernel param.
            let d = b.FusedRank.Value
            let rc = elem.RankComponent
            let pos = elem.ArrayPosition
            let baseArr = realAt pos
            let pAbs =
                i + (b.BoundDependencies |> List.sumBy (fun dd -> idxVals[dd])) + int64 b.StrictOffset
            let extAt j = baseArr.Extents[j]
            let strideAfter k =
                if k >= d - 1 then 1L
                else [ k + 1 .. d - 1 ] |> List.fold (fun acc j -> acc * extAt j) 1L
            let coordRc =
                if d = 1 then pAbs
                elif rc = 0 then pAbs / (strideAfter 0)
                elif rc = d - 1 then pAbs % (extAt rc)
                else (pAbs / (strideAfter rc)) % (extAt rc)
            let currentArr = Map.tryFind pos curArrays |> Option.defaultValue baseArr
            let peeled = A.peelDim currentArr coordRc
            paramCells[elem.ParamVarId].V <- peeled
            match peeled with
            | VArray sub -> (Map.add pos sub curArrays, Set.add pos sliced)
            | _ -> (curArrays, sliced)
        | RealArray ->
            let pos = elem.ArrayPosition
            let baseArr = realAt pos
            let currentArr = Map.tryFind pos curArrays |> Option.defaultValue baseArr
            let isSliced = Set.contains pos sliced
            // Absolute flat coordinate: local loop var + bound-deps + strict if
            // reading the ORIGINAL array. Once peeled at an outer level, the
            // slice IS the storage row (allocCompact already shortened and
            // seeded it past the diagonal), so the 0-based loop var is the slot
            // and BOTH shifts drop (mirrors genElementBindingNew RealArray arm).
            let index =
                if isSliced then i
                else (b.BoundDependencies |> List.sumBy (fun d -> idxVals[d])) + int64 b.StrictOffset + i
            let peeled = A.peelDim currentArr index
            paramCells[elem.ParamVarId].V <- peeled
            match peeled with
            | VArray sub -> (Map.add pos sub curArrays, Set.add pos sliced)
            | _ -> (curArrays, sliced)

    let evalKernelAndStore () =
        // Force the kernel result: Core.fs defers some sub-expression forms
        // (e.g. a kernel-embedded `<|>`/guard -> VDeferred) rather than routing
        // them to this backend, so a raw Core.evalExpr can hand back a
        // VDeferred that must be resolved before it is stored. A Reynolds
        // kernel instead sums over its surviving parameter permutations.
        let v =
            match reynoldsPlan with
            | Some (pcells, plan) -> evalReynolds pcells plan
            | None -> evalKernelBody st kenv cg.KernelExpr
        match out with
        | OutArray a ->
            let coords = [ for lvl in 0 .. n - 1 -> idxVals[lvl] ]
            A.writeCell a coords v
        | OutArrayRows a ->
            // The kernel value IS the row. Walk the row's own coordinate space
            // and write each cell at (outer coords ++ inner coords); the row's
            // extents come from the row, so a shorter/longer row than the
            // output's trailing axes would raise the coordinate/shape mismatch
            // rather than silently truncate.
            let outer = [ for lvl in 0 .. n - 1 -> idxVals[lvl] ]
            (match v with
             | VArray row ->
                 let rec walk (dim: int) (acc: int64 list) =
                     if dim = row.Extents.Length then
                         A.writeCell a (outer @ List.rev acc) (A.readCell row (List.rev acc))
                     else
                         for j in 0L .. row.Extents[dim] - 1L do walk (dim + 1) (j :: acc)
                 walk 0 []
             | _ -> raise (InterpUnsupported "array-valued kernel return produced a non-array row"))
        | OutFold (acc, wrapper) ->
            acc.V <- wrapper acc.V v

    let rec loop (lvl: int) (curArrays: Map<int, BladeArray>) (sliced: Set<int>) =
        if lvl = n then evalKernelAndStore ()
        else
            let b = bindings[lvl]
            let extent = levelExtent b
            let sub = (b.BoundDependencies |> List.sumBy (fun d -> idxVals[d])) + int64 b.StrictOffset
            let bound = extent - sub
            let mutable i = 0L
            while i < bound do
                idxVals[lvl] <- i
                let mutable ca = curArrays
                let mutable sl = sliced
                for elem in b.Elements do
                    let (ca', sl') = peelElement b elem extent ca sl
                    ca <- ca'
                    sl <- sl'
                loop (lvl + 1) ca sl
                i <- i + 1L

    // Base current-arrays: each real position starts at its base array.
    let baseMap =
        inputs
        |> Seq.choose (fun kv -> match kv.Value with SReal a -> Some (kv.Key, a) | _ -> None)
        |> Map.ofSeq
    loop 0 baseMap Set.empty

/// `resolveArraySource` for a FUSED operand -- the legs of a reduction join.
///
/// A join does not MATERIALIZE its operands. Codegen fuses each leg's map into
/// the joint nest and binds it to a per-iteration `const`; that is the whole
/// point loops/141 pins ("exactly one `std::cos` ... not five"). So a deferred
/// binding read only by a join is never built as an array, never joins the
/// auto-print list, and prints nothing -- loops/129's `d` states the same rule
/// from the other side.
///
/// The ordinary resolver forces such a binding through `force`, which is what
/// registers it in `ForcedDeferred` "under its own name". That is exactly right
/// for an EAGER consumer -- sort/set-op/reduce over a real array, whose codegen
/// twin is `forceDeferredArrayInput`, which likewise materializes it and adds it
/// to `forcedDeferredIdsCell` -- and exactly wrong here. It is why the two lanes
/// disagreed on loops/141: the interpreter printed `ct` as a materialized array
/// where the compiled binary printed nothing for it and went straight to `j_pc`.
///
/// Deliberately does NOT memoize into the cell either. The compiled lane
/// recomputes the map inside the nest and materializes SEPARATELY for any eager
/// consumer, so leaving the cell deferred keeps a later eager read on the
/// registering path. Memoizing would make that read find a plain `VArray`,
/// skip registration, and swallow a print the compiled lane does emit --
/// trading this drift for its mirror image.
let private resolveFusedArraySource (st: InterpState) (env: Env) (arr: IRExpr) : ArraySource =
    match arr with
    | IRVar (id, _) ->
        (match envTryFind env id with
         | Some cell ->
             (match cell.V with
              | VDeferred _ when st.PrivateOperandVals.ContainsKey id -> SReal (st.PrivateOperandVals[id])
              | VDeferred (dexpr0, denv0) ->
                  // G266: an ALIAS chain of a deferred map (`let a = e`) is
                  // evaluated as its ROOT map's private copy -- the C++ alias
                  // entry carries the copied apply -- so neither the alias
                  // nor the root is forced under its own name; the operand
                  // reads this private value
                  // WALKER: spine -- follows a deferred alias chain to its root map (G266); default (e, eEnv, chain) = "root reached", safe because resolveFusedArraySource then forces that root privately and refuses a non-array
                  let rec rootOf (seen: Set<IRId>) (chain: IRId list) (e: IRExpr) (eEnv: Env) =
                      match e with
                      | IRVar (rid, _) when not (seen.Contains rid) && not (st.PrivateOperandVals.ContainsKey rid) ->
                          (match envTryFind eEnv rid with
                           | Some rc ->
                               (match rc.V with
                                | VDeferred (e2, env2) -> rootOf (seen.Add rid) (rid :: chain) e2 env2
                                | _ -> (e, eEnv, chain))
                           | None -> (e, eEnv, chain))
                      | _ -> (e, eEnv, chain)
                  let (dexpr, denv, chain) = rootOf (Set.singleton id) [] dexpr0 denv0
                  // G243: recorded as this fold's private value, so a later
                  // private operand reading it reads this value (the C++
                  // temporary) instead of forcing it under its own name
                  let a =
                      match forceExpr st denv dexpr with
                      | VArray a -> a
                      | VCompound cv -> A.compoundToDense cv
                      | VSparse sv -> A.sparseToDense sv
                      | _ -> raise (InterpUnsupported "deferred array input did not force to an array")
                  // (only the operand itself: a later operand reading the ROOT
                  // by its own name forces it there, as the C++ lane does --
                  // the alias entry's private copy is not the root's)
                  ignore chain
                  st.PrivateOperandVals <- Map.add id a st.PrivateOperandVals
                  SReal a
              | _ -> resolveArraySource st env arr)
         | None -> resolveArraySource st env arr)
    | _ -> resolveArraySource st env arr

/// reduce over a deferred computation (genReduceComputeBinding 8714): fold
/// every cell of each leaf apply into a per-leaf scalar accumulator (all
/// seeded with `seed`), through the fold kernel wrapper -- one nest per leaf
/// (value-identical to CodeGen's staggered merged nest, since leaves don't
/// interact). Single leaf = scalar; fusion tree = a structured tuple
/// mirroring the tree shape (same rationale as forceTreeShaped).
/// The cell counters of one GUARDED fold (design-finding note 4): which legs
/// carry the guard, and one counter per guarded leg's fold kernel.
type private FoldCellCounts = { Guarded: int -> bool; Counts: System.Collections.Generic.List<int64 ref> }

/// `cells`: the cell counters of a GUARDED fold (an `IRNonEmptySeed` seed,
/// design-finding note 4): each leg whose seed is guarded gets its own
/// counter, every application of that leg's fold kernel counts one cell, and
/// the caller refuses the fold when a guarded leg folded none (BL8003). An
/// explicitly seeded leg of a join is not counted.
let rec private forceReduceCompute (st: InterpState) (env: Env) (comp: IRExpr) (kernel: IRExpr) (seedReadIds: Set<IRId>) (seedF: unit -> Value) (cells: FoldCellCounts option) : Value =
    // G243: this fold's private operands are its own (a fold nested in a
    // kernel opens its own scope; the enclosing fold's are restored after)
    let saved = st.PrivateOperandVals
    st.PrivateOperandVals <- Map.empty
    try forceReduceComputeBody st env comp kernel seedReadIds seedF cells
    finally st.PrivateOperandVals <- saved

and private forceReduceComputeBody (st: InterpState) (env: Env) (comp: IRExpr) (kernel: IRExpr) (seedReadIds: Set<IRId>) (seedF: unit -> Value) (cells: FoldCellCounts option) : Value =
    // G207: the SEED is evaluated where the compiled lanes initialize the
    // accumulators -- after the capture prelude and (one leg) the deferred
    // operand forcing, before the traversal; once (memoized)
    let seedL = lazy (seedF ())
    // leg `leg`'s fold kernel, counting the cells it folds when that leg is
    // guarded (its own counter)
    let foldOfLeg (leg: int) (k: IRExpr) : Value -> Value -> Value =
        let f = resolveBinaryFold st env k
        match cells with
        | Some c when c.Guarded leg ->
            let n = ref 0L
            c.Counts.Add n
            fun acc v -> n.Value <- n.Value + 1L; f acc v
        | _ -> f
    // HOISTED-OPERAND PRELUDE -- the twin of CodeGen.genReduceComputeBinding's.
    // The lift pass pulls a synthesized loop application out of the
    // combinator's `Arrays` slot into its own let, so a deferred computation
    // whose operand is a broadcast (`reduce(exp <@> (i * w * ts), (+))`, i.e.
    // units/065's kernel body) arrives here as
    // `IRLet(v, IRApp(IRObjectFor ...), IRApplyCombinator ...)`. The leaf check
    // below then saw an IRLet, not an apply, and raised InterpUnsupported for a
    // well-formed fold the compiled lane now evaluates.
    //
    // Bind the hoisted values into the (flat, SSA-keyed) env exactly as Core's
    // IRLet arm does -- the combinator underneath then resolves its operand by
    // id -- and fold over that. Only ever turns an InterpUnsupported into a
    // value: an IRLet-wrapped computation had no other outcome here.
    // WALKER: spine -- binds a hoisted let chain around a fold's computation; default e = "the computation", safe because forceReduceComputeBody then dispatches on it and refuses an unknown leaf
    let rec peelCompLets e =
        match e with
        | IRLet (id, value, body) ->
            let v = force st env (Core.evalExpr st env value)
            envBind env id v |> ignore
            peelCompLets body
        | _ -> e
    let comp = peelCompLets comp
    // a KEPT SPINE NAME the SEED reads by cell (G248 residual, round 4 wave 9;
    // TypedAst.markKeptSpine): forced under its own name at the operand
    // position, before the seed runs -- the compiled lanes' statement
    // pre-pass -- so the fold reads that snapshot (storedRoot below)
    (match comp with
     | IRVar (id, _) when seedReadIds.Contains id ->
         (match envTryFind env id with
          | Some cell when cell.V.IsVDeferred -> force st env (Core.evalExpr st env comp) |> ignore
          | _ -> ())
     | _ -> ())
    // WALKER: spine -- follows deferred vars to their expression; default e = "end of chain", safe because collect / assemble / collectIds then treat it as one leaf
    let rec resolveDeferred e =
        match e with
        | IRVar (id, _) -> (match envTryFind env id with Some cell -> (match cell.V with VDeferred (e2, _) -> resolveDeferred e2 | _ -> e) | None -> e)
        | _ -> e
    // WALKER: spine -- flattens a `<&!>` fusion tree into leaves; default [other] = "one leaf", safe because forceReduceComputeBody then admits only apply leaves and refuses others
    let rec collect e =
        match resolveDeferred e with
        | IRFusion (l, r) -> collect l @ collect r
        | other -> [ other ]
    let leaves = collect comp
    // a KEPT SPINE NAME (gap G235 (a), TypedAst.markKeptSpine) already
    // stored on entry (an earlier statement forced it): the stored snapshot
    // folded (the C++ rootStored route)
    let storedRoot =
        match comp, leaves, kernel with
        | IRVar _, [ IRVar _ ], IRTuple _ -> false
        | IRVar _, [ IRVar _ ], _ -> true
        | _ -> false
    // G233 (round 4 wave 10): a leaf naming a STORED array folds through its
    // stored-leaf traversal (the identity map over the snapshot) -- the
    // rebuilt computation re-enters this body
    let storedLeafRewrite () =
        let isStored (id: IRId) =
            match envTryFind env id with
            | Some cell -> not cell.V.IsVDeferred
            | None -> false
        match Blade.IRStorage.rewriteStoredLeaves st.Builder isStored comp with
        | Some (rewritten, true) -> Some rewritten
        | _ -> None
    if storedRoot then
        match force st env (Core.evalExpr st env comp) with
        | VArray a when a.Extents.Length = 1 ->
            A.reduceArray a (foldOfLeg 0 kernel) (Some (seedL.Force()))
        | _ ->
            match storedLeafRewrite () with
            | Some rewritten -> forceReduceComputeBody st env rewritten kernel seedReadIds (fun () -> seedL.Force()) cells
            | None -> raise (InterpUnsupported "reduce over a stored spine that is not a plain dense array (gap G233)")
    else
    let infos = leaves |> List.choose (function IRApplyCombinator i -> Some i | _ -> None)
    if infos.IsEmpty || infos.Length <> leaves.Length then
        // a leaf stored ON ENTRY (an earlier statement forced it; its kernel
        // is never run, so it has no capture-prelude position): its stored-
        // leaf traversal (G233), the C++ lane's reroute of a stored leaf
        match storedLeafRewrite () with
        | Some rewritten -> forceReduceComputeBody st env rewritten kernel seedReadIds seedF cells
        | None -> raise (InterpUnsupported "reduce over a deferred computation with non-apply leaves")
    else
    // JOIN ENCODING (IR.fs, IRReduceCompute): per-leg kernels and seeds. The
    // interpreter needs no shared-value machinery -- sharing a named deferred
    // map is a per-iteration CSE of a pure map, so the values are identical
    // either way, and each leg gets its own nest here as it always has.
    // lazy: a rewritten re-entry below registers its own counters
    let legFoldsL =
        lazy (match kernel with
              | IRTuple ks when ks.Length = infos.Length -> ks |> List.mapi foldOfLeg
              | _ -> infos |> List.mapi (fun i _ -> foldOfLeg i kernel))
    let legSeed (li: int) : Value =
        match seedL.Force() with
        | VTuple ss when ss.Length = infos.Length -> ss[li]
        | seed -> seed
    // A CLOSED-FORM DOMAIN leaf (`range<R>` over a static struct with linear
    // conjuncts, docs/plans/structural/06) folds its solutions in LEX order --
    // `enumerateDomain`, the same walk the C++ affine nest and the LLVM lane's
    // emitDomainNest make -- with no array in between, the twin of the
    // compiled lanes' streamed fold.
    let domainLeaf (info: ApplyInfo) : DomainPlan option =
        match info.Arrays with
        | [ IRRange ([ ix ], _) ] ->
            (match ix.Extent with IRSparseKeys (SkDomain plan) -> Some plan | _ -> None)
        | _ -> None
    let foldDomainLeaf (info: ApplyInfo) (plan: DomainPlan) (fold: Value -> Value -> Value) (seed0: Value) : Value =
        let cg = buildLoopNestCodeGen info [ "a0" ] "acc" st.Builder
        let kenv = envChild env
        bindKernelCaptures st env kenv cg.Captures cg.KernelExpr
        let paramCells = Dictionary<IRId, ValueRef>()
        for p in cg.KernelParams do
            let cell = { V = VUnit }
            paramCells[p.VarId] <- cell
            envBindRef kenv p.VarId cell
        let paramCoord =
            cg.Bindings |> List.collect (fun b -> b.Elements |> List.map (fun e -> (e.ParamVarId, e.RankComponent)))
        st.Cells <- st.Cells + plan.Card
        let mutable acc = seed0
        for key in enumerateDomain plan do
            for (pv, rc) in paramCoord do
                match paramCells.TryGetValue pv with
                | true, cell -> cell.V <- VInt (key[rc])
                | _ -> ()
            acc <- fold acc (evalKernelBody st kenv cg.KernelExpr)
        acc
    // One leg's fold over its own nest. `started` marks the end of the leg's
    // pre-traversal work (input gates and forcing) for the join's failure
    // order below.
    let runLegFrom (seedOf: unit -> Value) (info: ApplyInfo) (fold: Value -> Value -> Value) (started: unit -> unit) : Value =
            match domainLeaf info with
            | Some plan -> let seed0 = seedOf () in started (); foldDomainLeaf info plan fold seed0
            | None ->
            gateInputs info
            let names = info.Arrays |> List.mapi (fun i _ -> $"a{i}")
            let cg = buildLoopNestCodeGen info names "acc" st.Builder
            if hasRealSymmetry cg.OutputSymmVec || cg.HasReynolds || (cg.Bindings |> List.exists _.FusedRank.IsSome) then
                raise (InterpUnsupported "reduce over symmetric/Reynolds/fused computation (M2.5)")
            let inputs = Dictionary<int, ArraySource>()
            // G209: a RANGE operand's bounds evaluated ONCE at its operand
            // position (lo before hi), before the guard and the seed -- the
            // nest read the extent at its entry (per outer cell for an inner
            // level of an outer product) and the start per cell
            let rangeExtents = Dictionary<int * int, int64>()
            let rangeOffsets = Dictionary<int, int64>()
            // FUSED, not materialized: see resolveFusedArraySource. A deferred
            // binding read only by these legs must not join the print list.
            info.Arrays |> List.iteri (fun i arr ->
                (match arr with
                 | IRVar (id, _) when seedReadIds.Contains id -> force st env (Core.evalExpr st env arr) |> ignore
                 | IRRange (ixs, offset) when runtimeRangeOperand ixs offset ->
                     let (exts, off) = Core.evalRangeBounds st env ixs offset
                     List.iteri2 (fun k (ix: IRIndexType) n ->
                         match ix.Extent with
                         | IRLit _ -> ()
                         | _ -> rangeExtents[(i, k)] <- n) ixs exts
                     (match offset, off with
                      | Some o, Some v when (match o with IRLit _ -> false | _ -> true) -> rangeOffsets[i] <- v
                      | _ -> ())
                 | _ -> ())
                inputs[i] <- resolveFusedArraySource st env arr)
            let cg = patchRangeOffsets cg rangeOffsets
            let realAt (pos: int) = match inputs.TryGetValue pos with | true, SReal a -> a | _ -> raise (InterpUnsupported "reduce-compute: virtual position needs no realAt")
            let levelExtent (b: LoopIndexBinding) : int64 =
                match b.Extent with
                | IRLit (IRLitInt n) -> n
                | IRCompoundMask _ -> raise (InterpUnsupported "compound-index loop level (M2.7)")
                | _ ->
                    let pos = match b.Elements with e :: _ -> e.ArrayPosition | [] -> 0
                    match inputs.TryGetValue pos with
                    | true, SReal a -> a.Extents[b.ExtentDimRef]
                    | _ ->
                        let cached =
                            b.Elements |> List.tryPick (fun e ->
                                match e.Virtual, rangeExtents.TryGetValue ((e.ArrayPosition, e.DimIndex)) with
                                | VirtualRange _, (true, n) -> Some n
                                | _ -> None)
                        match cached with
                        | Some n -> n
                        | None -> toI64 (Core.evalExpr st env b.Extent)
            // G249: the leg's co-iteration extent guard, after its operands
            // and before its seed (the compiled lanes' order)
            coIterationGuard cg.Bindings inputs (levelExtent >> Some) (fun e ->
                match rangeExtents.TryGetValue ((e.ArrayPosition, e.DimIndex)) with
                | true, n -> Some n
                | _ -> rangeLiteralExtent info e)
            let acc = { V = seedOf () }
            started ()
            interpretNest st env cg inputs realAt levelExtent (OutFold (acc, fold))
            acc.V
    let runLeg (li: int) (info: ApplyInfo) (fold: Value -> Value -> Value) (started: unit -> unit) : Value =
        runLegFrom (fun () -> legSeed li) info fold started
    // THE JOIN'S FAILURE ORDER (gap G101; formalism 10.2): the legs share ONE
    // traversal, cell by cell in ascending order; within a cell the SHARED
    // named producers run first (a leaf several legs spell, and every leg's
    // deferred operand -- the compiled lanes' per-iteration share locals, in
    // first-use order), then the legs in leg order. So the first failure is the
    // EARLIEST failing cell's, a share's ahead of a leg's, leg order breaking a
    // tie -- what both compiled lanes' joint nest does. The interpreter still
    // runs each leg as its own nest (the legs write nothing, BL4005, so the
    // extra evaluation is unobservable), counting each leg's completed cells;
    // when a leg panics, each share is probed the same way, and the panic
    // raised is the one with the least (cell, share-before-leg, order) -- a
    // failure before the traversal (an input's own forcing) at cell -1.
    // THE SAME share rule as CodeGenBinding's join emitter (`sharedIds`): a
    // name bound to an unforced apply (an ALIAS of one counts under its own
    // name: the C++ registration copies the apply into the alias entry, the
    // interpreter keeps `VDeferred (IRVar ..)`, so the chain is followed);
    // per leg in order, its own leaf when the join spells that name at least
    // twice (as a leaf or an operand slot), then its operand slots (a slot
    // operand is always a share); distinct, in first-use order. ONLY the
    // reduction-join encoding (tuple kernel) has shares (CodeGenBinding's
    // per-leg join); a fused tree `reduce(p <&!> q, op)` runs its leaves in
    // order (Codex review round 2).
    let isJoinEncoding = match kernel with IRTuple _ -> true | _ -> false
    let directApply (id: IRId) =
        match envTryFind env id with
        | Some cell ->
            (match cell.V with
             | VDeferred _ ->
                 (match resolveDeferred (IRVar (id, IRTUnit)) with
                  | IRApplyCombinator di -> Some di
                  | _ -> None)
             | _ -> None)
        | None -> None
    let slotShareIds (info: ApplyInfo) =
        if not isJoinEncoding then []
        else info.Arrays |> List.choose (function IRVar (id, _) when (directApply id).IsSome -> Some id | _ -> None)
    let rec shareOrder () : ApplyInfo list = shareOrderIds () |> List.map snd
    // G207 (1): THE JOINT TRAVERSAL itself, for a reduction join that has
    // shares: one walk over the joint index space, ascending (row-major); per
    // cell every share's kernel in first-use order, memoized for the cell, then
    // each leg's kernel (a slot share read from the memo, a leg whose leaf is a
    // share folding the memo) and its fold, in leg order -- formalism 10.2's
    // order, executed, so the first failure (or divergence) is the compiled
    // lanes' by construction. The per-leg nests with a failure-order probe
    // below could not see a leg failing inside a share that, forced whole,
    // fails at a later cell (`let p = method_for(e) <@> ..` over a shared `e`,
    // loops/750). Admitted when every leg and share is a plain rectangular nest
    // of one shape (no bound dependencies, strict offsets, fused levels,
    // Reynolds, closed-form domains) and every slot share is read cell by cell
    // at the nest coordinates (one element per level, its own dimension);
    // anything else keeps the per-leg nests and the probe.
    // WALKER: evaluator -- one shared nest for a join with shared operands; every admission default is None = "not admitted", safe because the caller then keeps the per-leg nests and the failure-order probe
    and jointTraversal () : Value list option =
        if not isJoinEncoding then None else
        let shares = shareOrderIds ()
        if shares.IsEmpty then None else
        let shareIds = shares |> List.map fst |> Set.ofList
        let leafIdOf =
            // WALKER: spine -- fusion-tree leaf ids; default Some id for a var leaf else None = "no share", safe because jointTraversal then folds that leg on its own nest (a length mismatch disables all shares)
            let rec collectIds e =
                match resolveDeferred e with
                | IRFusion (l, r) -> collectIds l @ collectIds r
                | _ -> [ (match e with IRVar (id, _) -> Some id | _ -> None) ]
            let ids = collectIds comp
            if ids.Length = infos.Length then ids |> Array.ofList else Array.create infos.Length None
        // pure admission: the nest of `info`, with `lazyPos` read from shares
        let prepare (info: ApplyInfo) (lazyPos: Map<int, IRId>) =
            match domainLeaf info with
            | Some _ -> None
            | None ->
            let names = info.Arrays |> List.mapi (fun i _ -> $"a{i}")
            let cg = buildLoopNestCodeGen info names "acc" st.Builder
            let bindings = cg.Bindings |> Array.ofList
            let plainLevel (b: LoopIndexBinding) =
                b.FusedRank.IsNone && b.BoundDependencies.IsEmpty && b.StrictOffset = 0
                && (match b.Extent with IRCompoundMask _ -> false | _ -> true)
            let lazyOk =
                lazyPos |> Map.forall (fun pos _ ->
                    bindings |> Array.forall (fun b ->
                        match b.Elements |> List.filter (fun e -> e.ArrayPosition = pos) with
                        | [ e ] -> e.DimIndex = b.Level && (match e.Virtual with RealArray -> true | _ -> false)
                        | _ -> false))
            if bindings.Length = 0 || hasRealSymmetry cg.OutputSymmVec || cg.HasReynolds
               || not (Array.forall plainLevel bindings) || not lazyOk then None
            else Some (info, cg, bindings, lazyPos)
        let legLazy (info: ApplyInfo) =
            info.Arrays
            |> List.mapi (fun i arr -> (i, arr))
            |> List.choose (fun (i, arr) ->
                match arr with
                | IRVar (id, _) when shareIds.Contains id -> Some (i, id)
                | _ -> None)
            |> Map.ofList
        let sharePlans = shares |> List.map (fun (id, di) -> (id, prepare di Map.empty))
        let legPlans =
            infos |> List.mapi (fun li info ->
                match leafIdOf[li] with
                | Some id when shareIds.Contains id -> Some None   // folds the share's memo
                | _ -> prepare info (legLazy info) |> Option.map Some)
        if sharePlans |> List.exists (fun (_, p) -> p.IsNone) || legPlans |> List.exists Option.isNone then None else
        let memo = Dictionary<IRId, Value>()
        // the effects: inputs resolved, captures bound -- shares first (a
        // pre-traversal share failure ranks ahead of a leg's), then the legs
        let start (info: ApplyInfo, cg: LoopNestCodeGen, bindings: LoopIndexBinding[], lazyPos: Map<int, IRId>)
                  (lazyExtents: int64[] option) =
            gateInputs info
            let inputs = Dictionary<int, ArraySource>()
            info.Arrays |> List.iteri (fun i arr ->
                if not (lazyPos.ContainsKey i) then inputs[i] <- resolveFusedArraySource st env arr)
            let realAt (pos: int) =
                match inputs.TryGetValue pos with
                | true, SReal a -> a
                | _ -> raise (InterpUnsupported "reduce-compute join: virtual position needs no realAt")
            let extents =
                bindings |> Array.map (fun b ->
                    match b.Extent with
                    | IRLit (IRLitInt n) -> n
                    | _ ->
                        let real =
                            b.Elements |> List.tryPick (fun e ->
                                match e.Virtual, inputs.TryGetValue e.ArrayPosition with
                                | RealArray, (true, SReal a) -> Some (a.Extents[e.DimIndex])
                                | _ -> None)
                        match real, lazyExtents with
                        | Some n, _ -> n
                        | None, Some le when b.Level < le.Length && (b.Elements |> List.exists (fun e -> lazyPos.ContainsKey e.ArrayPosition)) -> le[b.Level]
                        | _ -> toI64 (Core.evalExpr st env b.Extent))
            let kenv = envChild env
            bindKernelCaptures st env kenv cg.Captures cg.KernelExpr
            let paramCells = Dictionary<IRId, ValueRef>()
            for p in cg.KernelParams do
                let cell = { V = VUnit }
                paramCells[p.VarId] <- cell
                envBindRef kenv p.VarId cell
            let setParam (vid: IRId) (v: Value) =
                match paramCells.TryGetValue vid with
                | true, cell -> cell.V <- v
                | _ -> ()
            let last = bindings.Length - 1
            let evalAt (coords: int64[]) : Value =
                let cur = Dictionary<int, BladeArray>()
                for lvl in 0 .. last do
                    let b = bindings[lvl]
                    let i = coords[lvl]
                    for elem in b.Elements do
                        match elem.Virtual with
                        | VirtualRange (Some off) -> setParam elem.ParamVarId (VInt (i + toI64 (Core.evalExpr st kenv off)))
                        | VirtualRange None -> setParam elem.ParamVarId (VInt i)
                        | VirtualReverse -> setParam elem.ParamVarId (VInt (extents[lvl] - 1L - i))
                        | RealArray ->
                            match Map.tryFind elem.ArrayPosition lazyPos with
                            | Some sid -> if lvl = last then setParam elem.ParamVarId (memo[sid])
                            | None ->
                                let pos = elem.ArrayPosition
                                let arr = match cur.TryGetValue pos with | true, a -> a | _ -> realAt pos
                                let peeled = A.peelDim arr i
                                setParam elem.ParamVarId peeled
                                match peeled with
                                | VArray sub -> cur[pos] <- sub
                                | _ -> ()
                evalKernelBody st kenv cg.KernelExpr
            (extents, evalAt)
        let shareEvals = sharePlans |> List.map (fun (id, p) -> (id, start p.Value None))
        let jointExtents = match shareEvals with (_, (ex, _)) :: _ -> ex | [] -> [||]
        if shareEvals |> List.exists (fun (_, (ex, _)) -> ex <> jointExtents) then None else
        let legEvals =
            legPlans |> List.mapi (fun li p ->
                match p with
                | Some (Some plan) -> Choice1Of2 (start plan (Some jointExtents))
                | _ -> Choice2Of2 (leafIdOf[li].Value))
        if legEvals |> List.exists (function Choice1Of2 (ex, _) -> ex <> jointExtents | _ -> false) then None else
        let accs = Array.init infos.Length legSeed
        let rank = jointExtents.Length
        let coords : int64[] = Array.zeroCreate rank
        let rec walk (lvl: int) =
            if lvl = rank then
                memo.Clear()
                for (id, (_, ev)) in shareEvals do memo[id] <- ev coords
                legEvals |> List.iteri (fun li le ->
                    let v = match le with Choice1Of2 (_, ev) -> ev coords | Choice2Of2 sid -> memo[sid]
                    accs[li] <- legFoldsL.Value[li] (accs[li]) v)
            else
                let mutable i = 0L
                while i < jointExtents[lvl] do
                    coords[lvl] <- i
                    walk (lvl + 1)
                    i <- i + 1L
        walk 0
        Some (List.ofArray accs)
    and shareOrderIds () : (IRId * ApplyInfo) list =
        if not isJoinEncoding then [] else
        // WALKER: spine -- fusion-tree leaf ids; default Some id for a var leaf else None = "no share", safe because shareOrderIds then names no share for that leg and jointTraversal declines
        let rec collectIds e =
            match resolveDeferred e with
            | IRFusion (l, r) -> collectIds l @ collectIds r
            | _ -> [ (match e with IRVar (id, _) -> Some id | _ -> None) ]
        let leafIds =
            let ids = collectIds comp
            if ids.Length = infos.Length then ids else List.replicate infos.Length None
        let leafShares = leafIds |> List.choose (fun v -> v |> Option.filter (fun id -> (directApply id).IsSome))
        let slotShares = infos |> List.collect slotShareIds
        let spelled (id: IRId) =
            (leafShares |> List.filter ((=) id) |> List.length) + (slotShares |> List.filter ((=) id) |> List.length)
        List.zip leafIds infos
        |> List.collect (fun (lv, info) ->
            (match lv with Some id when (directApply id).IsSome && spelled id >= 2 -> [ id ] | _ -> [])
            @ slotShareIds info)
        |> List.distinct
        |> List.choose (fun id -> directApply id |> Option.map (fun di -> (id, di)))
    // No capture prelude (lead ruling L18, G115's prelude force is gone): a
    // leg, share or fold kernel reads a deferred map privately where a cell
    // executes the read, never forced under its own name before the traversal.
    // G244 LIFTED (the lead's ruling on L18, wave 3): a JOIN SHARE that itself
    // reads a deferred map reads it as a private operand of this statement
    // (resolveFusedArraySource: evaluated once here, never stored or printed
    // under its own name; a failing inner map fails at the join), as the C++
    // lane evaluates it privately at the join statement
    let leavesAfter = collect comp
    if leavesAfter |> List.exists (function IRApplyCombinator _ -> false | _ -> true) then
        // a captured SPINE was forced by the prelude: fold the stored snapshot
        // (the C++ lane's genReduceBinding over the forced operand), a
        // single rank-1 operand only (the compiled lanes' limit, gap G233)
        let single1 =
            match leavesAfter with
            | [ _ ] ->
                (match force st env (Core.evalExpr st env comp) with
                 | VArray a when a.Extents.Length = 1 -> Some a
                 | _ -> None)
            | _ -> None
        match single1 with
        | Some a -> A.reduceArray a (foldOfLeg 0 kernel) (Some (seedL.Force()))
        | None ->
            match storedLeafRewrite () with
            | Some rewritten -> forceReduceComputeBody st env rewritten kernel seedReadIds (fun () -> seedL.Force()) cells
            | None -> raise (InterpUnsupported "reduce over a fusion tree whose kernel captures one of its leaves, a leaf that is not a plain dense array (gap G233)")
    else
    // G233 (Codex design review: the forcing closure includes captures
    // reached through PRIVATE operands): a fused TREE resolves its legs'
    // named deferred operands first (below, before the seed); one whose
    // kernel captures a named LEAF of this tree stores that leaf under its
    // own name, so the leaf folds its stored-leaf traversal. The operands
    // are resolved here once (memoized as this fold's private values, so the
    // pass below re-reads them, nothing evaluated twice), then the tree is
    // rebuilt and re-entered.
    let privateStoredRewrite =
        if isJoinEncoding || infos.Length < 2 then None
        else
            for info in infos do
                for arr in info.Arrays do
                    match arr with
                    | IRVar (id, _) when seedReadIds.Contains id -> force st env (Core.evalExpr st env arr) |> ignore
                    | IRVar _ -> resolveFusedArraySource st env arr |> ignore
                    | _ -> ()
            storedLeafRewrite ()
    match privateStoredRewrite with
    | Some rewritten -> forceReduceComputeBody st env rewritten kernel seedReadIds (fun () -> seedL.Force()) cells
    | None ->
    let accVals =
        match infos with
        | [ info ] -> [ runLeg 0 info (legFoldsL.Value[0]) ignore ]
        | _ ->
            // a reduction JOIN forces no operand up front (per-cell shares):
            // its seeds are initialized right after the capture prelude; a
            // fused TREE (`reduce(p <&!> q, ..)`) first forces every leg's
            // named deferred operand, as the compiled prelude does, and then
            // initializes the seed (Codex review round 2)
            let privateVals = Dictionary<IRId, BladeArray>()
            if not isJoinEncoding then
                for info in infos do
                    for arr in info.Arrays do
                        match arr with
                        // an operand the seed reads is forced under its
                        // own name here, before the seed (G214, Codex round 2)
                        | IRVar (id, _) when seedReadIds.Contains id -> force st env (Core.evalExpr st env arr) |> ignore
                        | IRVar (id, _) ->
                            (match resolveFusedArraySource st env arr with
                             | SReal a -> privateVals[id] <- a
                             | _ -> ())
                        | _ -> ()
            // G249: THE FOLD'S CO-ITERATION EXTENT GUARDS (BL8011), before
            // the seeds -- the compiled prelude's order: the operands, the
            // guards, then the accumulators. Over STORED arrays only (a
            // deferred cell is never evaluated here): every leg's own
            // co-iteration; every SHARE (a deferred operand slot, read per
            // cell) its own, the leg slot read through it taken from the
            // share's leading source array; and ACROSS the shared traversal,
            // each level's extent against the first leg's.
            (let storedOf (e: IRExpr) : BladeArray option =
                match e with
                | IRVar (id, _) ->
                    (match envTryFind env id with
                     | Some cell ->
                         (match cell.V with
                          | VArray a -> Some a
                          | _ -> (match privateVals.TryGetValue id with | true, a -> Some a | _ -> None))
                     | None -> None)
                | _ -> None
             let deferredSlot (e: IRExpr) : (IRId * ApplyInfo) option =
                match e with
                | IRVar (id, _) when not (privateVals.ContainsKey id) -> directApply id |> Option.map (fun di -> (id, di))
                | _ -> None
             let repointed (info: ApplyInfo) =
                { info with
                    Arrays = info.Arrays |> List.map (fun a ->
                        match deferredSlot a with
                        | Some (_, di) -> (match di.Arrays with h :: _ -> h | [] -> a)
                        | None -> a) }
             let shares =
                infos
                |> List.collect (fun info -> info.Arrays |> List.choose deferredSlot)
                |> List.distinctBy fst
                |> List.map snd
             let units =
                (infos @ shares)
                |> List.filter (fun info -> (domainLeaf info).IsNone)
                |> List.map (fun info ->
                    let info = repointed info
                    let cg = buildLoopNestCodeGen info (info.Arrays |> List.mapi (fun i _ -> $"a{i}")) "acc" st.Builder
                    let stored = Dictionary<int, ArraySource>()
                    info.Arrays |> List.iteri (fun i arr ->
                        match storedOf arr with
                        | Some a -> stored[i] <- SReal a
                        | None -> ())
                    (cg, stored, info))
             let firstExtent (stored: Dictionary<int, ArraySource>) (b: LoopIndexBinding) =
                match b.FusedRank with
                | Some _ -> None
                | None ->
                match b.Elements |> List.tryFind (fun e -> (match e.Virtual with RealArray -> true | _ -> false)) with
                | Some e0 ->
                    (match stored.TryGetValue e0.ArrayPosition with
                     | true, SReal a when e0.DimIndex < a.Extents.Length -> Some (a.Extents[e0.DimIndex])
                     | _ -> None)
                | None ->
                    match b.Extent with
                    | IRLit (IRLitInt n) -> Some n
                    // (a bound of a run-time range: the lift gave it a name, decision G601)
                    | bound when units.Length > 1 && not (existsIRExpr (function IRApp _ | IRAssign _ -> true | _ -> false) bound) ->
                        Some (max 0L (toI64 (Core.evalExpr st env bound)))
                    | _ -> None
             for (cg, stored, uinfo) in units do
                 coIterationGuard cg.Bindings stored (fun b ->
                     match b.Elements with
                     | e0 :: _ -> (match stored.TryGetValue e0.ArrayPosition with
                                   | true, SReal a when e0.DimIndex < a.Extents.Length -> Some (a.Extents[e0.DimIndex])
                                   | _ -> None)
                     | [] -> None) (rangeLiteralExtent uinfo)
             match units with
             | (cg0, s0, _) :: rest ->
                 let ext0 = cg0.Bindings |> List.map (firstExtent s0)
                 for (cg, s, _) in rest do
                     let ext = cg.Bindings |> List.map (firstExtent s)
                     if ext.Length = ext0.Length then
                         List.iter2 (fun (a: int64 option) (b: int64 option) ->
                             match a, b with
                             | Some x, Some y when x <> y -> raise (InterpPanic ("BL8011", "co-iteration extent mismatch", None, 0))
                             | _ -> ()) ext0 ext
             | [] -> ())
            seedL.Force() |> ignore
            match jointTraversal () with
            | Some vs -> vs
            | None ->
            let outcomes =
                infos |> List.mapi (fun li info ->
                    let cells = ref -1L
                    let fold (a: Value) (v: Value) =
                        let r = legFoldsL.Value[li] a v
                        cells.Value <- cells.Value + 1L
                        r
                    try Ok (runLeg li info fold (fun () -> cells.Value <- 0L))
                    with InterpPanic _ as ex -> Error (cells.Value, li, ex))
            match outcomes |> List.choose (function Error f -> Some f | Ok _ -> None) with
            | [] -> outcomes |> List.map (function Ok v -> v | Error _ -> VUnit)
            | fails ->
                // A leg whose deferred operand slot was forced WHOLE before its
                // traversal (resolveFusedArraySource) and failed there carries
                // no cell of its own: the compiled lanes evaluate that operand
                // as a share, cell by cell -- its probe below has the true
                // cell -- so the leg's pre-traversal failure is not a
                // candidate. (Its own kernel failing at a cell before the
                // operand fails is not seen then: gap G115.)
                let legFails =
                    fails
                    |> List.filter (fun (c, l, _) -> not (c < 0L && not (slotShareIds (infos[l])).IsEmpty))
                    |> List.map (fun (c, l, ex) -> (c, 1, l, ex))
                let shareFails =
                    shareOrder () |> List.mapi (fun si di ->
                        let cells = ref -1L
                        let count (a: Value) (_: Value) =
                            cells.Value <- cells.Value + 1L
                            a
                        try runLegFrom (fun () -> VUnit) di count (fun () -> cells.Value <- 0L) |> ignore; None
                        with InterpPanic _ as ex -> Some (cells.Value, 0, si, ex))
                    |> List.choose id
                match shareFails @ legFails with
                | [] -> let (_, _, ex) = fails.Head in raise ex
                | cands ->
                    let (_, _, _, ex) = cands |> List.minBy (fun (c, r, o, _) -> (c, r, o))
                    raise ex
    match accVals with
    | [ single ] -> single
    // JOIN: a FLAT Tuple<k>, matching typeOf's shape for the join encoding and
    // codegen's flat `make_tuple` (IR.fs, IRReduceCompute). The chain below
    // nests because `<&!>` between two maps is a binary operator; a join is
    // k-ary, and assembling it into pairs made every projection past index 1
    // fail with BL8003 "tuple projection index out of range".
    | _ when (match kernel with
              | IRTuple ks -> ks.Length = accVals.Length
              | _ -> false) ->
        VTuple (Array.ofList accVals)
    | _ ->
        // A fused fold of k leaves is the FLAT k-tuple of their accumulators
        // (IR.typeOf's IRReduceCompute arm, owner ruling 2026-12-20); one leaf
        // is its accumulator.
        match accVals with
        | [ a ] -> a
        | [] -> raise (InterpUnsupported "reduce-compute: no accumulator")
        | _ -> VTuple (Array.ofList accVals)

// Standalone virtual-array materialization (rare: a bare printed range/reverse).

let private materializeVirtual (st: InterpState) (env: Env) (idxTys: IRIndexType list) (kind: VirtualKind) : Value =
    match idxTys with
    | [ ix ] ->
        // G209: a range's bounds ONCE, lo before hi (evalRangeBounds)
        let (n, rangeOff) =
            match kind with
            | VirtualRange off ->
                (match Core.evalRangeBounds st env [ ix ] off with
                 | ([ n ], o) -> (n, o)
                 | _ -> (0L, None))
            | _ -> ((match ix.Extent with IRLit (IRLitInt n) -> n | e -> toI64 (Core.evalExpr st env e)), None)
        let cells = A.cellCount n
        let data =
            match kind, rangeOff with
            | VirtualReverse, _ -> SInt (Array.init cells (fun i -> n - 1L - int64 i))
            | VirtualRange _, Some o -> SInt (Array.init cells (fun i -> int64 i + o))
            | VirtualRange _, None -> SInt (Array.init cells (fun i -> int64 i))
            | RealArray, _ -> raise (InterpUnsupported "materializeVirtual: RealArray")
        VArray (A.mkDenseArray (IRTScalar ETInt64) idxTys [| n |] data)
    | _ -> raise (InterpUnsupported "standalone multi-index virtual array")

// evalArrayNode: Core's array/loop/combinator fallthrough hook.

let rec evalArrayNode (st: InterpState) (env: Env) (expr: IRExpr) : Value =
    match expr with
    // -- Loop objects: pure provenance (the <@> apply reads the baked ApplyInfo).
    | IRMethodFor _ | IRObjectFor _ -> VLoopObj { Provenance = expr; Captured = env }

    // -- Deferred combinator forms: hold the unevaluated expr + its env.
    | IRApplyCombinator _ | IRComposeApply _
    | IRParallel _ | IRFusion _ | IRFunctorMap _
    | IRGuard _ | IRSequence _ | IRBind _
    | IRComposeObj _ | IRComposeMeth _
    | IRFallback _ -> VDeferred (expr, env)

    // -- Choice `<|>`: DEFER only when an operand is itself a computation
    //    (mirrors computeDeferredIds' isDeferred -- the printability oracle);
    //    otherwise it materializes NOW. A SCALAR choice (both operands scalar,
    //    incl. one embedded in a kernel body, 039) is `(l != 0) ? l : r` with
    //    `l` evaluated once -- the exprToCpp(IRChoice) ternary.
    | IRChoice (left, right) ->
        let isChoiceComp (e: IRExpr) =
            match e with
            | IRChoice _ when Blade.IRLift.isScalarChoice e -> false
            | IRApplyCombinator _ | IRComposeApply _ | IRParallel _ | IRFusion _
            | IRFunctorMap _ | IRChoice _ | IRComposeObj _ | IRComposeMeth _
            | IRBind _ | IRGuard _ | IRSequence _ | IRZip _ -> true
            | IRVar (id, _) ->
                (match envTryFind env id with
                 | Some c -> c.V.IsVDeferred
                 | None -> false)
            | _ -> false
        if isChoiceComp left || isChoiceComp right then VDeferred (expr, env)
        else
            let lv = Core.evalExpr st env left
            if isNonZero lv then lv else Core.evalExpr st env right

    // -- Zip in kernel position: a value tuple. (A bare top-level zip binding is
    //    tuple-typed and prints nothing; consumed forms are absorbed into
    //    co-iteration ApplyInfo, never reaching here.)
    | IRZip elems -> VTuple (elems |> List.map (Core.evalExpr st env) |> Array.ofList)

    // -- The force point.
    | IRCompute inner -> forceExpr st env inner

    // -- Materialized array producers.
    | IRArrayLit (elems, arrType) -> evalArrayLit st env elems arrType
    | IRReduce (arrExpr, kernel, init) ->
        // a fold kernel reads a captured deferred map privately, per step
        // (lead ruling L18): nothing is forced before the traversal
        let av = force st env (Core.evalExpr st env arrExpr)
        let initV = init |> Option.map (Core.evalExpr st env)
        match av with
        | VArray a ->
            if a.Extents.Length <> 1 then raise (InterpUnsupported "reduce over rank>1 array (M2.7)")
            A.reduceArray a (resolveBinaryFold st env kernel) initV
        | VCompound cv ->
            // reduce over a compound walks its compact present-cell buffer
            // (genReduceBinding compound arm, CodeGen.fs:1934-1938).
            A.compoundReduce cv (resolveBinaryFold st env kernel) initV
        | VSparse sv ->
            // reduce over a sparse walks its compact buffer in key order.
            A.sparseReduce sv (resolveBinaryFold st env kernel) initV
        | _ -> raise (InterpUnsupported "reduce over a non-array value")
    | IRReduceCompute (comp, kernel, seedExpr) ->
        // G214 (Codex diff review round 1): an operand the SEED reads by cell
        // (directly or through a deferred alias) is forced under its own name
        // at its operand position -- the C++ lane's order -- not first at the
        // seed; an extent read with a static extent is no cell read (G218)
        let seedReadIds =
            let ids = System.Collections.Generic.HashSet<IRId>()
            let rec addChain (seen: Set<IRId>) (id: IRId) =
                if ids.Add id then
                    match envTryFind env id with
                    | Some cell ->
                        (match cell.V with
                         | VDeferred (IRVar (r, _), _) when not (seen.Contains r) -> addChain (seen.Add r) r
                         | _ -> ())
                    | None -> ()
            iterIRExpr (fun e ->
                match e with
                | IndexOfNamed (id, _, _, _) | IRCurry (IRVar (id, _), _, _) | IRContains (IRVar (id, _), _) -> addChain (Set.singleton id) id
                | IRExtent ((IRVar (id, _) as a), dim) when (Core.deferredStaticExtent (VDeferred (a, env)) a dim).IsNone -> addChain (Set.singleton id) id
                | IRApp (_, args, _) | IRProdSum args -> args |> List.iter (function IRVar (id, _) -> addChain (Set.singleton id) id | _ -> ())
                | _ -> ()) seedExpr
            Set.ofSeq ids
        // A GUARDED fold (an `IRNonEmptySeed` seed, or one per join leg;
        // design-finding note 4): no starting value, and no proof that the
        // computation has a cell, so a fold that folded no cell fails BL8003
        // here, after its (empty) traversal -- the compiled lanes' test of
        // the nest's extents.
        let guarded =
            match seedExpr with
            | IRNonEmptySeed _ -> true
            | IRTuple ss -> ss |> List.exists (function IRNonEmptySeed _ -> true | _ -> false)
            | _ -> false
        if not guarded then
            forceReduceCompute st env comp kernel seedReadIds (fun () -> Core.evalExpr st env seedExpr) None
        else
            let guardedLeg =
                match seedExpr with
                | IRTuple ss -> fun (i: int) -> (match List.tryItem i ss with Some (IRNonEmptySeed _) -> true | _ -> false)
                | _ -> fun _ -> true
            let counts = { Guarded = guardedLeg; Counts = System.Collections.Generic.List<int64 ref>() }
            let v = forceReduceCompute st env comp kernel seedReadIds (fun () -> Core.evalExpr st env seedExpr) (Some counts)
            // no guarded leg's fold was even built (a path that ran no
            // traversal at all) is no cells too
            if counts.Counts.Count = 0 || counts.Counts |> Seq.exists (fun n -> n.Value = 0L) then
                raise (InterpPanic ("BL8003", "reduce: empty array, no reduction possible", None, 0))
            v
    | IRProdSum args ->
        let arrs = args |> List.map (fun e -> match force st env (Core.evalExpr st env e) with VArray a -> a | _ -> raise (InterpUnsupported "prodsum over non-array"))
        // G249: the co-iteration extent guard (BL8011), the compiled IIFE's
        // twin -- every operand has the first one's extent, before the first product
        (match arrs with
         | first :: rest when first.Extents.Length >= 1 ->
             for a in rest do
                 if a.Extents.Length >= 1 && a.Extents[0] <> first.Extents[0] then
                     raise (InterpPanic ("BL8011", "co-iteration extent mismatch", None, 0))
         | _ -> ())
        A.prodSum arrs

    // -- group_by(vals, gk): gather each CSR group's values into a ragged array
    //    (genGroupByBinding). `gk` is a VGroupKeys (built at group_keys binding
    //    time); `vals` is forced (double-consumer memoized) so a deferred/computed
    //    values array is materialized once before the gather (013/022).
    | IRGroupBy (valsExpr, gkExpr) ->
        let gk =
            match Core.evalExpr st env gkExpr with
            | VGroupKeys g -> g
            | _ -> raise (InterpUnsupported "group_by: grouping operand is not a group_keys value")
        let vals = forceInputArray st env valsExpr
        // G283: the values against the grouping's source rows (BL8011), the
        // compiled lanes' check before the gather (a tile grouping addresses
        // the rank-2 values by coordinates over type-checked static axes)
        if gk.Coords.IsNone && (vals.Extents.Length = 0 || vals.Extents[0] <> int64 gk.Members.Length) then
            raise (InterpPanic ("BL8011", "co-iteration extent mismatch", None, 0))
        let idxTys = match typeOf expr with ArrayElem at -> at.IndexTypes | _ -> []
        VArray (A.buildGroupBy idxTys gk vals)

    // -- ungroup(G): the rows of a segment-grouped array written back over the
    //    source axis (genUngroupBinding's twin).
    | IRUngroup (gExpr, src) ->
        let g = forceInputArray st env gExpr
        (match g.Data with
         | SRagged (rows, lens, _) ->
             let cells =
                 [| for r in 0 .. rows.Length - 1 do
                        for k in 0L .. lens[r] - 1L do
                            yield A.readCell g [ int64 r; k ] |]
             VArray { ElemType = g.ElemType
                      IndexTypes = [ src ]
                      Extents = [| int64 cells.Length |]
                      Data = A.storeOfValues g.ElemType cells }
         | _ -> raise (InterpUnsupported "ungroup: operand is not a ragged (grouped) array"))

    // -- ungroup(G) of a tile grouping: tiles back over the two axes
    //    (genUngroupGridBinding's twin).
    | IRUngroupGrid (gExpr, srcs, bounds) ->
        let g = forceInputArray st env gExpr
        let b0, b1 = Array.ofList (bounds[0]), Array.ofList (bounds[1])
        let n0, n1 = int (b0[b0.Length - 1]), int (b1[b1.Length - 1])
        let g1 = b1.Length - 1
        let cells : Value[] = Array.zeroCreate (A.cellCountOf [| int64 n0; int64 n1 |])
        (match g.Data with
         | SRagged (rows, _, _) ->
             for t in 0 .. rows.Length - 1 do
                 let t0, t1 = t / g1, t % g1
                 let lo0, hi0 = int (b0[t0]), int (b0[t0 + 1])
                 let lo1, hi1 = int (b1[t1]), int (b1[t1 + 1])
                 let w = hi1 - lo1
                 for i in lo0 .. hi0 - 1 do
                     for j in lo1 .. hi1 - 1 do
                         cells[i * n1 + j] <- A.readCell g [ int64 t; int64 ((i - lo0) * w + (j - lo1)) ]
         | _ -> raise (InterpUnsupported "ungroup: operand is not a ragged (grouped) array"))
        // a rank-2 dense value is NESTED rows in the interpreter (peelDim's
        // view contract), not a flat pool
        let rows = Array.init n0 (fun i -> A.storeOfValues g.ElemType (cells[i * n1 .. i * n1 + n1 - 1]))
        VArray { ElemType = g.ElemType
                 IndexTypes = srcs
                 Extents = [| int64 n0; int64 n1 |]
                 Data = SNested rows }

    // -- ungroup([r1..rF], A): per-file arrays assembled over the tiled axis
    //    (genUngroupRowsBinding's twin).
    | IRUngroupRows (rowExprs, _, src) ->
        let rows = rowExprs |> List.map (forceInputArray st env)
        (match rows with
         | [] -> raise (InterpUnsupported "ungroup: no rows")
         | first :: _ ->
             let cells =
                 rows |> List.toArray |> Array.collect (fun r ->
                     Array.init (int (r.Extents[0])) (fun k -> A.readCell r [ int64 k ]))
             VArray { ElemType = first.ElemType
                      IndexTypes = [ src ]
                      Extents = [| int64 cells.Length |]
                      Data = A.storeOfValues first.ElemType cells })

    // -- group_bucket(gk): the CSR pair inverted into a dense row -> bucket map
    //    (genGroupBucketBinding). Same VGroupKeys operand as group_by; typecheck
    //    has already refused anything but a bare gk name.
    | IRGroupBucket gkExpr ->
        let gk =
            match Core.evalExpr st env gkExpr with
            | VGroupKeys g -> g
            | _ -> raise (InterpUnsupported "group_bucket: operand is not a group_keys value")
        let idxTys = match typeOf expr with ArrayElem at -> at.IndexTypes | _ -> []
        VArray (A.buildGroupBucket idxTys gk)

    // -- extents(gk): per-group sizes off the CSR offsets, no gather
    //    (genGroupSizesBinding).
    | IRGroupSizes gkExpr ->
        let gk =
            match Core.evalExpr st env gkExpr with
            | VGroupKeys g -> g
            | _ -> raise (InterpUnsupported "extents(gk): operand is not a group_keys value")
        let idxTys = match typeOf expr with ArrayElem at -> at.IndexTypes | _ -> []
        VArray (A.buildGroupSizes idxTys gk)

    // -- Virtual arrays (standalone materialization; usually consumed as inputs).
    | IRRange (idxTys, offset) -> materializeVirtual st env idxTys (VirtualRange offset)
    | IRVirtualReverse ix -> materializeVirtual st env [ ix ] VirtualReverse

    // -- Array expression ops.
    | IRIndex (arrExpr, idxExprs, _) ->
        // a read whose result is a scalar keeps nothing of a compound or
        // sparse value either: a private-memo slot serves it in place (Core's
        // IRIndex arm, which routes these kinds here, takes the same rule)
        let cellRead =
            match (try Some (stripUnits (typeOf expr)) with ex when not (Blade.Failure.mustSurface ex) -> None) with
            | Some (ArrayElem _) | None -> false
            | Some _ -> true
        (match forceAt st cellRead (Core.evalExpr st env arrExpr) with
         | VArray a -> A.indexArray a (idxExprs |> List.map (Core.evalExpr st env))
         | VCompound cv -> Core.evalTabulatedIndex st env (VCompound cv) idxExprs
         | VSparse sv -> Core.evalTabulatedIndex st env (VSparse sv) idxExprs
         | _ -> raise (InterpUnsupported "IRIndex on non-array value"))
    | IRCurry (arrExpr, idxExpr, _) ->
        (match force st env (Core.evalExpr st env arrExpr) with
         | VArray a -> A.curryArray a (toI64 (Core.evalExpr st env idxExpr))
         | _ -> raise (InterpUnsupported "curry of non-array"))
    | IRPolyIndex (packExpr, idxExpr) ->
        A.polyIndex (force st env (Core.evalExpr st env packExpr)) (toI64 (Core.evalExpr st env idxExpr))
    | IRContains (arrExpr, valExpr) ->
        // THE ONE target-evaluation contract (docs/features/sql.md section 5;
        // the compiled lanes' IRContains arms): the set operand is evaluated
        // FIRST and kept as the set itself -- a dense array, or a compound /
        // sparse DESCRIPTOR, never a copy of its cells -- then the target
        // exactly once, and only then are the cells read, in place, so a
        // target that writes the set is seen by the scan (corpus
        // sql-unique-contains/023-024). A compound operand walks its compact
        // present-cell buffer (contains over an empty compound -> false, 006).
        let setV = force st env (Core.evalExpr st env arrExpr)
        (match setV with
         | VArray _ | VCompound _ | VSparse _ -> ()
         | _ -> raise (InterpUnsupported "contains over non-array"))
        let target = Core.evalExpr st env valExpr
        let scanCompact (count: int) (cell: int -> Value) =
            let mutable found = false
            let mutable i = 0
            while not found && i < count do
                if valuesEqual (cell i) target then found <- true
                i <- i + 1
            VBool found
        (match setV with
         | VArray a ->
            let rank = a.Extents.Length
            let mutable found = false
            let rec walk lvl acc =
                if found then ()
                elif lvl = rank then
                    let cell = A.readCell a (List.rev acc)
                    if valuesEqual cell target then found <- true
                else for i in 0L .. a.Extents[lvl] - 1L do (if not found then walk (lvl + 1) (i :: acc))
            walk 0 []
            VBool found
         | VCompound cv -> scanCompact (A.compoundCompactCount cv) (A.compoundCompactCell cv)
         | VSparse sv -> scanCompact (A.sparseCompactCount sv) (A.sparseCompactCell sv)
         | _ -> raise (InterpUnsupported "contains over non-array"))

    | IRReplicate (countExpr, bodyExpr) ->
        let count = toI64 (Core.evalExpr st env countExpr)
        A.replicateArray count (force st env (Core.evalExpr st env bodyExpr))

    // -- M4 wave-1 eager set/reshape ops. Each FORCES its input(s) first (the
    //    double-consumer memoization via forceInputArray), then materializes a
    //    fresh dense rank-1 array (transpose: any rank). Semantics pinned to the
    //    CodeGen materialize*Form emitters (byte-verified):
    //      mask  = Bool PRESENCE array `m[i]=pred(A[i])`, source index space,
    //              NO compaction (maskPresence, NOT the deprecated maskArray);
    //      sort  = stable ascending by key; unique/intersect/union =
    //              first-occurrence order; transpose = hard swap of two
    //              arity-1 axes into a fresh pool.
    | IRFiltered (source, selector, ty) ->
        (match Blade.IR.filteredBuild ty selector with
         | Blade.IR.BuildsCompound ty -> materializeCompoundBinding st env (filteredBinding ty) source selector
         | Blade.IR.BuildsSparse ty -> materializeSparseBinding st env (filteredBinding ty) source)
    | IRMask (arrExpr, predExpr) ->
        // A mask over an ALL-DIMS compound (`mask(J, p)`, G128) keeps J's
        // compound index: a Bool compound over J's present cells in lex
        // order, the C++ lane's `Compound<bool, R>` sharing J's index.
        // the operand forced by this probe, kept for the dense path below: a
        // private module map is not memoized (G258) and must not be evaluated
        // a second time for the same mask (Codex round 4)
        let mutable forcedHere : Value option = None
        let compoundSrc =
            match arrExpr with
            | IRVar (id, _) ->
                (match envTryFind env id with
                 | Some cell ->
                     (match cell.V with
                      | VDeferred (dexpr, _) as d ->
                          let fv = force st env d
                          // memoize, as resolveArraySource does -- never a module
                          // map forced inside a function call (G75, gap G257), and
                          // never under reading B (BLADE_INTERP_READING=use)
                          if st.Reading <> ReadingAtUse
                             && not (st.FunctionCallDepth > 0 && st.DeferredBindingIndex.ContainsKey dexpr) then
                              cell.V <- fv
                          forcedHere <- Some fv
                          (match fv with VCompound cv -> Some cv | _ -> None)
                      | VCompound cv -> Some cv
                      | _ -> None)
                 | None -> None)
            | _ -> None
        match compoundSrc with
        // G146 (1): with TRAILING dims too -- the Bool compound keeps the
        // source's index and trailing stride, its bits the compact buffer's
        // cardinality x stride cells in storage order (the C++ arm's walk).
        // It used to fall to the dense path and flatten.
        | Some cv ->
            let bits = A.maskPresence (A.compoundToDense cv) (resolveUnaryKernel st env predExpr)
            let ixs = match typeOf expr with ArrayElem t -> t.IndexTypes | _ -> cv.IndexTypes
            VCompound { cv with ElemType = IRTScalar ETBool; IndexTypes = ixs
                                Data = A.tabulatedStore cv.TrailingExtents bits.Data }
        | _ ->
        let a =
            match forcedHere with
            | Some (VArray fa) -> fa
            | _ -> forceInputArray st env arrExpr
        VArray (A.maskPresence a (resolveUnaryKernel st env predExpr))
    | IRSort (arrExpr, keyExpr) ->
        let a = forceInputArray st env arrExpr
        VArray (A.sortArray a (resolveUnaryKernel st env keyExpr))
    | IRUnique arrExpr ->
        VArray (A.uniqueArray (forceInputArray st env arrExpr))
    | IRIntersect (aExpr, bExpr) ->
        let a = forceInputArray st env aExpr
        let b = forceInputArray st env bExpr
        VArray (A.intersectArray a b)
    | IRUnion (aExpr, bExpr) ->
        let a = forceInputArray st env aExpr
        let b = forceInputArray st env bExpr
        VArray (A.unionArray a b)
    | IRTranspose (arrExpr, d1, d2) ->
        VArray (A.transposeArray (forceInputArray st env arrExpr) d1 d2)

    // -- Rank-changing assembly (formalism 2.6). Each operand is FORCED first
    //    (a deferred producer materializes once), then copied into a fresh
    //    dense pool: stack adds a leading selector axis, join concatenates
    //    along dim d. Pinned to CodeGen's materialize{Stack,Join}Form.
    | IRStack arrs ->
        VArray (A.stackArrays (arrs |> List.map (forceInputArray st env)))
    | IRSubset (arrExpr, dim, lo, hi) ->
        let arr = forceInputArray st env arrExpr
        let bound (e: IRExpr) = A.toI64v (Core.evalExpr st env e)
        let l = bound lo
        VArray (A.subsetArray arr dim l (bound hi) (subsetRange lo hi))
    | IRJoin (arrs, dim) ->
        VArray (A.joinArrays (arrs |> List.map (forceInputArray st env)) dim)

    // -- Symmetry producers. Each FORCES its input(s) first (so a deferred
    //    reynolds/gram source materializes once -- 109/110/066), then materializes
    //    a fresh output. `typeOf expr` carries the fission/gram/preserved output
    //    type (shape + symmetry), driving storage class and print routing:
    //    decompact = value-equivalent group fission (readCompact per output
    //    cell); gram = A.B^H into Sym/Hermitian-compact (same) or dense
    //    (distinct); negate/conjugate = shape-preserving pool transform.
    | IRDecompact (arrExpr, _) ->
        VArray (A.decompactArray (forceInputArray st env arrExpr) (typeOf expr))
    | IRGram (lExpr, rExpr, _) ->
        let l = forceInputArray st env lExpr
        let r = forceInputArray st env rExpr
        VArray (A.gramArray l r (typeOf expr))
    | IRGramApply (lExpr, rExpr, xExpr) ->
        // gram_apply = the action A (B^H x). Same FORCE-then-materialize
        // shape as gram; two ascending folds, twin of materializeGramApplyForm.
        let l = forceInputArray st env lExpr
        let r = forceInputArray st env rExpr
        let x = forceInputArray st env xExpr
        VArray (A.gramApplyArray l r x (typeOf expr))
    | IRMatmul (lExpr, rExpr) ->
        // matmul = the dense A.B product. Same FORCE-then-materialize
        // shape as gram; the naive i/j/t-ascending fold mirrors the shim's
        // native fallback so the compiled/interpreted differential is exact.
        let l = forceInputArray st env lExpr
        let r = forceInputArray st env rExpr
        VArray (A.matmulArray l r (typeOf expr))
    | IREigh operandExpr ->
        // eigh = the one linalg node whose value is a TUPLE, so it cannot go
        // through `VArray`. Same FORCE-then-materialize shape as gram/matmul
        // otherwise. See `A.eighArrays` for why this is a deliberate copy of the
        // BladeMath oracle rather than a call into it, and why it only ever runs
        // with the LAPACK gate ON.
        let s = forceInputArray st env operandExpr
        let (q, lam) = A.eighArrays s (typeOf expr)
        VTuple [| VArray q; VArray lam |]
    | IRLu mExpr ->
        // lu = the factorization kept: a TUPLE (LU, piv), like eigh's shape;
        // `A.luArrays` is the operation-for-operation twin of
        // materializeLuForm's native arm.
        let m = forceInputArray st env mExpr
        let (lu, piv) = A.luArrays m (typeOf expr)
        VTuple [| VArray lu; VArray piv |]
    | IRLuSolve (lExpr, pExpr, rExpr, transposed) ->
        let l = forceInputArray st env lExpr
        let p = forceInputArray st env pExpr
        let r = forceInputArray st env rExpr
        VArray (A.luSolveArray l p r transposed (typeOf expr))
    | IRSolve (mExpr, rExpr) ->
        // solve = the dense LU linear solve. Same FORCE-then-materialize shape
        // as gram/matmul, and like matmul (and unlike eigh) it is the twin of
        // code an ORDINARY build runs -- `A.solveArray` mirrors
        // `materializeSolveForm`'s emitted loop nest operation for operation,
        // so the compiled/interpreted differential is exact.
        let m = forceInputArray st env mExpr
        let r = forceInputArray st env rExpr
        VArray (A.solveArray m r (typeOf expr))
    | IRArrayNegate arrExpr ->
        VArray (A.negateConjugateArray false (forceInputArray st env arrExpr))
    | IRArrayConjugate arrExpr ->
        VArray (A.negateConjugateArray true (forceInputArray st env arrExpr))

    // -- Inline object_for application: `A [op] B` outer product (and its
    //    elementwise / single-array-broadcast siblings). CodeGen.fs:7388 peels
    //    the array list out of the single tuple argument the same way.
    | IRApp (IRObjectFor objInfo, args, _) ->
        let arrays = match args with [ IRTuple elems ] -> elems | _ -> args
        materializeObjectForApp st env (typeOf expr) objInfo arrays

    | other -> raise (InterpUnsupported (nodeCase other))

/// Structural value equality for `contains` (numeric-aware).
and private valuesEqual (a: Value) (b: Value) : bool =
    match a, b with
    | VTuple xs, VTuple ys ->
        Blade.StackGuard.check "tuple membership" Blade.Ast.noSpan
        xs.Length = ys.Length && Array.forall2 valuesEqual xs ys
    | VInt x, VInt y -> x = y
    | VFloat x, VFloat y -> x = y
    | VInt x, VFloat y | VFloat y, VInt x -> float x = y
    | VBool x, VBool y -> x = y
    | VString x, VString y -> System.String.Equals(x, y, System.StringComparison.Ordinal)
    | VComplex (r1, i1), VComplex (r2, i2) -> r1 = r2 && i1 = i2
    | VFloat32 x, VFloat32 y -> x = y
    | VInt32 x, VInt32 y -> x = y
    | VNat32 x, VNat32 y -> x = y
    | VNat64 x, VNat64 y -> x = y
    | VComplex64 (r1, i1), VComplex64 (r2, i2) -> r1 = r2 && i1 = i2
    | _ -> false
