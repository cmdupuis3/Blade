// Per-binding-kind statement emission: one rec-chain from genBinding
// through the ~40 genXBinding emitters (compute, provider read/write,
// group-by family, sort/transpose/stack/join, reduce family, guard/
// sequence/let-chain). Atomic by mutual recursion -- do not split further.
module Blade.CodeGenBinding

open Blade.IR
open Blade.IRLoopStructure
open Blade.IRStorage
open Blade.IRLift
open Blade.IRMono
open Blade.IRPrint
open Blade.IRValidate
open Blade.Types
open Blade.EmitCpp
open Blade.ReynoldsCore
open Blade.CodeGenState
open Blade.CodeGenExprSupport
open Blade.CodeGenExpr
open Blade.CodeGenLoopNest
open Blade.CodeGenCuda
open Blade.CodeGenFusion

// ---- G35: threaded complete-row folds under the repro build --------------
//
// Under BLADE_FP_REPRO=1 every Path B chunk form is dead (its per-thread
// partials reassociate the fold). What the `where omp` request can still buy
// without touching any chain is CONCURRENT EVALUATION OF INDEPENDENT COMPLETE
// ROWS: when the outer level's value at index i is ONE complete scalar fold
// (its own seed, its own serial chain), thread t evaluates the rows it owns
// whole into `__rslot[i]`, and the outer chain then runs serially, ascending
// from its seed, over the slots. Every chain is the serial walk's own; the
// licence's reorder half stays unspent (ChunkRowSlots in IRStorage.fs).
//
// THE ADMISSION is a CLOSED whitelist, because the threads evaluate rows
// concurrently: `blade_rt::panic` is first-arriving-thread-wins
// (blade_runtime.hpp), so a body that can panic would report a racy failing
// coordinate, and a body that writes anything would race outright. Admitted:
// literals; level coordinates; immutable scalar and array reads; float
// `+ - * /` (IEEE, total) and integer `+ - *` (wrapping, total, formalism
// section 2.4); comparisons and `&&`/`||`; negation; libm intrinsics other
// than lgamma/digamma; `atan2`/`log_base`; casts other than float -> int;
// `if`, `let`, fma; subscripts PROVEN in range (every coordinate a level
// coordinate of exactly the subscripted index type -- a compact pool's group
// or a dense dimension); nested folds over `range<I>` sweeps of static extent;
// calls of resolved callables whose bodies pass the same whitelist. Anything
// else -- integer `/` `%`, a possibly negative integer `^`, a float -> int
// cast, lgamma/digamma, an unproven subscript, a write, an unresolved call,
// any array-level form -- declines with its name.

// The whitelist itself lives in Blade.IRTotality (lane-neutral), so the
// optimizer's sibling-fold pass applies the SAME predicate before it builds a
// join whose team this emitter would otherwise refuse (G7). The aliases keep
// this file's spelling.

let private rowSlotScalarElem = Blade.IRTotality.scalarElem
let private rowSlotRangeIx = Blade.IRTotality.rangeIx
let private rowSlotMul = Blade.IRTotality.mulSat

/// The whitelist walk (Blade.IRTotality.walk) with this lane's resolver and
/// deferred-computation table: Ok (inner fold steps) or Error (first refusal).
/// `internal` so the omp-pragma block can drive it on hand-built IR (names
/// the front end never produces must decline too).
let internal rowSlotWalk (deferred: Map<IRId, IRExpr>) (levels: Map<IRId, IRIndexType>) (levelNames: Map<string, IRIndexType>)
                         (bound: Set<IRId>) (boundNames: Set<string>) (visiting: Set<IRId>) (e: IRExpr) : Result<int64, string> =
    Blade.IRTotality.walk resolveCallable (fun id -> Map.tryFind id deferred) (fun id -> Map.containsKey id deferred)
        levels levelNames bound boundNames visiting e

/// G51: the stored base of a ROW-VIEW inner fold -- the row kernel's value
/// (after its leading lets) is `reduce(u(i), op[, s])` over a row view of a
/// named array -- with the fold's kernel and seed. The whitelist walk
/// (IRTotality's IRReduce arm) owns the detailed proof (stored, dense rank 2,
/// index identity, static extent, total kernel and seed); this only spots the
/// shape, for the admission's write audit and its record.
let private rowViewFoldOf (rowBody: IRExpr) : (IRId * IRType * IRExpr * IRExpr option) option =
    // WALKER: spine -- follows a row body's IRLet chain to its value; default = "the value", safe because rowViewFoldOf then admits only IRReduce over a row view and returns None (no row-view record) for anything else
    let rec spine (e: IRExpr) =
        match e with
        | IRLet (_, _, b) -> spine b
        | other -> other
    match spine rowBody with
    | IRReduce (IndexOfNamed (u, uty, [ _ ], _), k, s) -> Some (u, uty, k, s)
    | _ -> None

/// G51, the licensed arm: the row-view fold a Path B chunk folds with
/// `blade_fold::sum` per row -- the base array (an IRVar), the row subscript
/// (the level coordinate), the inner seed, and the row's static cell count.
type private RowViewSumPlan =
    { Base: IRExpr
      Subscript: IRExpr
      Seed: IRExpr option
      Cells: int64 }

/// G51: the `blade plan` lines of an admitted row-view fold -- what each row
/// is, and the five-party matrix as audited. `form` names the threaded form
/// (the repro row slots, or the licensed vector helper).
let private rowViewFoldMatrix (form: string) (seedHandling: string) : string =
    "five-party audit (shared transitive write analysis + the IRTotality closed whitelist): "
    + "producer = the stored base (not deferred, non-virtual, dense rank 2; no producer evaluation moves) -- no write; "
    + "consumer = the row callable incl. its leading lets and the inner fold callable -- total, no write; "
    + "outer kernel = total (the closed whitelist, its parameters bound as plain values), no write, an explicit omp request on the fold kernel or the outer map level; "
    + $"seeds = {seedHandling}; "
    + $"intervening = none (no cross-binding motion: only this fold's row evaluations move before its outer-kernel applications, every one write-free); form: {form}"

/// The seed party, as both arms audit it.
let private rowViewSeedParty =
    "the inner seed (evaluated once per row in the row's own scope; total, no write) and the outer seed (evaluated once, before the team, in its original scope as written; no write)"

let private rowViewFoldRecord (baseName: string) (seeded: bool) : string list =
    let seedWord =
        if seeded then "its explicit seed, evaluated once per row in the row's own scope"
        else "unseeded: head-peeled from the row's first cell (a statically non-empty row, so no BL8003 can fire)"
    [ $"row-view folds (G51): each row's value is reduce over a ROW VIEW {baseName}(i) of the stored dense rank-2 array {baseName} (rows contiguous; the subscript is the level coordinate of the base's first index type), {seedWord}; each row's chain ascending over the base's second axis on one thread, then the outer chain ascending from its seed: bitwise the serial walk under BLADE_FP_REPRO=1 BLADE_FP_CONTRACT=off"
      rowViewFoldMatrix "threaded complete rows (repro), the ascending outer combination kept" rowViewSeedParty ]

/// G35 admission for the single-leaf Path B fold nest: Ok (rows, cells, the
/// G51 row-view record lines when the row value is a row-view fold) or Error
/// (the first failed condition, for the `fold-form` decline record). Called
/// only for a `chunkable` plan in a repro build.
///
/// THE FIVE-PARTY WRITE AUDIT (preamble rule 4; the shared transitive write
/// analysis, `exprMayWriteIn` / `callableMayWrite` = Optimize.exprMayWriteWith
/// over the codegen resolver, the deferred table and the program callback
/// table, an unresolved callee counting as a write), applied AFTER the closed
/// totality walk so a refusal keeps the walk's own name for it:
///   producer   -- the stored base of a row view (or the stored arrays a row
///                 reads): never deferred (the walk refuses a deferred read),
///                 so no producer evaluation moves;
///   consumer   -- the whole row callable, its leading lets and (row view) the
///                 inner fold's kernel callable and seed;
///   outer      -- the outer fold kernel (its own explicit request is the
///                 `chunkable` gate; the ascending outer chain is unchanged);
///   seeds      -- the inner seed (inside the row callable) and the OUTER seed,
///                 evaluated once before the team in its original scope;
///   intervening -- nothing outside this fold moves (no cross-binding motion);
///                 inside it, every row's evaluation moves before every outer-
///                 kernel application, and those are the parties above.
/// A writing party declines (the serial walk, as written).
let private rowSlotAdmission (deferred: Map<IRId, IRExpr>) (baseName: IRId -> string) (info: ApplyInfo) (foldCl: IRCallable) (seedExpr: IRExpr) (bindings: LoopIndexBinding list) : Result<int64 * int64 * string list option, string> =
    if not (foldRowSlotsEnabled ()) then Error "disabled by BLADE_FOLD_ROW_SLOTS=0"
    elif not (ompThreadEmissionEnabled ()) then Error (ompThreadsSuppressedReason ())
    elif bindings.Length <> 1 then
        Error "not one complete fold per outer index (a multi-level nest continues ONE chain across the rows)"
    else
    match info.Arrays |> List.map rowSlotRangeIx with
    | [ Some outerIx ] when not info.HasReynolds && not info.IsCoIteration ->
        (match resolveCallable info.Kernel with
         | Some rowCl when rowCl.Params.Length = 1 ->
             // WALKER: spine -- follows the row callable's IRLet chain to its value; default = "the value", safe because isCompleteFold admits only IRReduceCompute / row-view IRReduce and rowSlotAdmission otherwise returns Error (serial walk)
             let rec spine (e: IRExpr) =
                 match e with
                 | IRLet (_, _, b) -> spine b
                 | other -> other
             let rowView = rowViewFoldOf rowCl.Body
             let isCompleteFold =
                 match spine rowCl.Body with
                 | IRReduceCompute (_, k, s) -> (match k, s with IRTuple _, _ | _, IRTuple _ -> false | _ -> true)
                 // G51: a complete fold over a row view of a stored array
                 // (the walk below proves the rest, or declines with why)
                 | IRReduce (_, IRTuple _, _) -> false
                 | IRReduce _ -> rowView.IsSome
                 | _ -> false
             match rowSlotScalarElem rowCl.RetType with
             | None -> Error "not one complete fold per outer index (the row value is not a scalar)"
             | Some _ when not isCompleteFold ->
                 Error "not one complete fold per outer index (the row value is not a fold)"
             | Some _ ->
                 let p = rowCl.Params.Head
                 let levels = Map.ofList [ (p.VarId, outerIx) ]
                 let names = Map.ofList [ (p.Name, outerIx) ]
                 // THE OUTER FOLD KERNEL, audited by the same closed whitelist
                 // (its two parameters bound as plain values): the slots move
                 // EVERY row evaluation before EVERY outer-kernel application,
                 // so a kernel that writes anything a row reads (a captured
                 // array cell; a `comm`-declared serial kernel may, the front
                 // end's write ban covers only parallel bodies) or that has an
                 // unaudited effect would change the operands. A reorder
                 // licence is not a purity certificate.
                 let foldBound = foldCl.Params |> List.map _.VarId |> Set.ofList
                 let foldNames = foldCl.Params |> List.map _.Name |> Set.ofList
                 match rowSlotWalk deferred levels names Set.empty Set.empty (Set.singleton rowCl.Id) rowCl.Body,
                       rowSlotWalk deferred Map.empty Map.empty foldBound foldNames (Set.singleton foldCl.Id) foldCl.Body with
                 | Error why, _ -> Error why
                 | _, Error why -> Error $"the outer fold kernel is outside the row-slot whitelist ({why}): its applications cannot move behind every row"
                 | Ok perRow, Ok _ ->
                     // The five-party write audit (see the header), each party
                     // by the shared transitive analysis.
                     let innerKernelWrites =
                         match rowView with
                         | Some (_, _, k, _) ->
                             (match resolveCallable k with
                              | Some cl -> callableMayWrite cl
                              | None -> true)
                         | None -> false
                     if exprMayWriteIn deferred rowCl.Body then
                         Error "the row kernel may write (shared transitive write analysis; an unresolved callee counts as a write): its evaluations cannot move before the outer chain"
                     elif innerKernelWrites then
                         Error "the inner fold's kernel may write (shared transitive write analysis): its applications are ordered side effects"
                     elif callableMayWrite foldCl then
                         Error "the outer fold kernel may write (shared transitive write analysis): its applications cannot move behind every row"
                     elif exprMayWriteIn deferred seedExpr then
                         Error "the outer fold's seed may write (shared transitive write analysis)"
                     else
                     let rows = defaultArg (tryEvalIntIR outerIx.Extent) 0L
                     let cells = rowSlotMul rows perRow
                     let gate = rowSlotsMin ()
                     if cells < gate then
                         Error $"{rows} row(s) x {perRow} fold step(s) = {cells} below rowslots_min = {gate} (BLADE_TILE_TUNE; provisional gate)"
                     else
                     // G51: the row-view record lines -- what the row is, and
                     // the five-party matrix as audited.
                     let rowViewLines =
                         rowView |> Option.map (fun (u, _, _, s) -> rowViewFoldRecord (baseName u) s.IsSome)
                     Ok (rows, cells, rowViewLines)
         | _ -> Error "the row kernel is not a resolved one-parameter callable")
    | _ -> Error "the outer level is not a plain range<I> sweep of static extent (v1 slots range-driven rows)"

/// G7 (the threaded reduction join): the shared traversal's bodies -- every
/// leaf map kernel, every shared-producer kernel, every fold kernel -- audited
/// by the SAME closed purity/totality whitelist the row-slot form uses
/// (`rowSlotWalk`, each callable's parameters bound as plain values). A team
/// moves every cell's evaluation onto some worker and changes which failure
/// arrives first, so an effect (a captured write: the front end's write ban
/// covers only PARALLEL bodies, and a serial map beside an omp fold kernel is
/// not one), a possible panic, an unaudited call or a subscript not proven in
/// range declines the team; the serial join keeps today's semantics. A
/// request is not a purity certificate. Ok () or the first failure.
let private joinThreadAudit (deferred: Map<IRId, IRExpr>) (maps: (string * ApplyInfo) list) (folds: (string * IRCallable) list) : Result<unit, string> =
    // THE SAME predicate the sibling-fold pass applies before it synthesizes a
    // threaded join (Blade.IRTotality.auditApply / auditCallable): a map
    // kernel's parameters bound to a plain `range<I>` operand carry that index
    // type, so a subscript by them into that index space is proven in range.
    let res = resolveCallable
    let dOf (id: IRId) = Map.tryFind id deferred
    let isD (id: IRId) = Map.containsKey id deferred
    let wrap (what: string) (r: Result<unit, string>) =
        match r with
        | Ok () -> Ok ()
        | Error why -> Error $"{what} is outside the closed purity/totality whitelist a team requires ({why}); the serial join keeps its semantics"
    let checks =
        (maps |> List.map (fun (what, info) () -> wrap what (Blade.IRTotality.auditApply res dOf isD info)))
        @ (folds |> List.map (fun (what, cl) () -> wrap what (Blade.IRTotality.auditCallable res dOf isD cl [])))
    checks |> List.fold (fun acc f -> match acc with Ok () -> f () | e -> e) (Ok ())

/// THE REASSOCIATED FOLD'S TOTALITY (decision 6, lead ruling L3; S4's G51 (b)):
/// None when a licensed fold may take a reassociated form (K lanes, Path B
/// chunks, a threaded partial combine), Some why when it keeps the serial
/// chain because its kernel may fail (the seed is not audited: every form
/// evaluates it once, before the sweep, as the serial chain does) -- the shared analysis
/// (Blade.IRTotality.foldReassocAudit) with this lane's resolver and deferred
/// table. Every fold emitter that chooses a reassociated form for a
/// non-builtin kernel reads it, and only in a build that reorders
/// (`fpReassocEnabled`): the reproducible build already keeps every chain
/// serial, so its emission is untouched.
let private foldReassocRefusal (deferred: Map<IRId, IRExpr>) (kernel: IRCallable) : string option =
    match Blade.IRTotality.foldReassocAudit resolveCallable (fun id -> Map.tryFind id deferred) (fun id -> Map.containsKey id deferred) kernel with
    | Ok () -> None
    | Error why -> Some why

/// The `blade plan` fold-form text of a licensed fold `foldReassocRefusal`
/// keeps serial (`serial (...)`: recordFoldForm records it declined).
let private foldReassocSerialForm (why: string) : string =
    $"serial ({why}: a reassociated form would apply the kernel to operand pairs the serial chain never forms, and a reorder licence reorders values, not failures)"

/// The census reason of an `omp` request such a fold drops.
let private foldReassocOmpReason (why: string) : string =
    $"{why}: a thread team's per-thread partials would apply the kernel to operand pairs the serial chain never forms (a reorder licence reorders values, not failures)"

/// Gaps G41 / G43 at the BACKEND: the observable-write gate of a joined
/// traversal, applied to its vectorized (serial simd) form AND its team. A
/// leaf map, a shared producer or a fold kernel that writes storage outside
/// itself gives the join no form but the ordered serial chains -- lowering
/// already refuses such a join (BL4005, Lowering.refuseWritingJoinLegs); this
/// keeps the emitter sound on its own (and for synthesized joins), and the
/// totality audit (joinThreadAudit) is additional evidence, not a substitute.
let private joinEffectAudit (deferred: Map<IRId, IRExpr>) (maps: (string * ApplyInfo) list) (folds: (string * IRCallable) list) : Result<unit, string> =
    match maps |> List.tryFind (fun (_, info) -> exprMayWriteIn deferred (IRApplyCombinator info)) with
    | Some (what, _) ->
        Error $"{what} writes a captured binding: a joined traversal never reorders, threads or vectorizes an observable write (gaps G41 / G43)"
    | None ->
    match folds |> List.tryFind (fun (_, cl) -> callableMayWrite cl) with
    | Some (what, _) ->
        Error $"{what} writes a captured binding: a joined traversal never reorders, threads or vectorizes an observable write (gaps G41 / G43)"
    | None -> Ok ()
/// THE ROW-OWNED PULL SCATTER's admission (round 3, D-P3; Blade.OrbitFold's
/// pull header and blade_orbit_scatter.hpp leaf3_pull carry the proof),
/// called only for a walk the strict scatter admitted (`sp`, planStrict: rank,
/// symmetry, the closed total whitelist over f and every level's kernel and
/// seed, capture dominance) at the G35 request / depth gate in a threaded
/// strict build. Ok (the record's five-party matrix) or Error (the first
/// failed condition, for the decline record). The parties:
///   * the planner's audit (Optimize.planOrbitPull: the shared transitive
///     write analysis over the module for the pool's producer, the walk, the
///     outer kernel, the outer seed and every intervening binding by its
///     payload) -- a walk it recorded nothing for declines (unknown = refuse);
///   * the TEAM'S BODIES, by the callback-aware codegen analysis
///     (`exprMayWriteIn` / `callableMayWrite`: the program callback table, an
///     unresolved callee a write): the walk, the cell function, every level's
///     fold kernel and seed.
let private orbitPullAdmission (deferred: Map<IRId, IRExpr>) (consumerId: IRId) (sp: Blade.OrbitFold.StrictPlan) (compExpr: IRExpr) : Result<string list, string> =
    let s = sp.Shape
    let (slice, pulls, _) = Blade.OrbitFold.pullCounts sp
    let gate = Blade.OrbitFold.pullMin ()
    if s.Rank <> 3 then Error $"rank {s.Rank}: v1 pulls the rank-3 leaf chains only"
    elif not (Blade.OrbitFold.orbitPullEnabled ()) then Error "disabled by BLADE_ORBIT_PULL=0"
    elif slice + pulls < gate then
        Error $"{slice} slice cells + {pulls} pulls = {slice + pulls} pool reads below pull_min = {gate} (BLADE_TILE_TUNE; provisional gate)"
    else
    match Blade.Optimize.OrbitPullTable.tryAudit consumerId s.SourceId with
    | None ->
        Error $"no five-party audit recorded for this walk over `{s.SourceName}` (the pool is not bound in the fold's own let chain, a parameter of its function, or a top-level binding ahead of the enclosing one): unknown declines"
    | Some (Error why) -> Error why
    | Some (Ok planner) ->
    let level (k: int) = $"level {k + 1}'s"
    let kernelWrites = s.Levels |> List.tryFindIndex (fun l -> callableMayWrite l.Fold)
    let seedWrites = s.Levels |> List.tryFindIndex (fun l -> exprMayWriteIn deferred l.Seed)
    if exprMayWriteIn deferred compExpr then
        Error "the walk may write (callback-aware analysis of the team's bodies; an unresolved callee counts as a write)"
    elif exprMayWriteIn deferred s.Body then
        Error "the cell function may write (callback-aware analysis of the team's bodies)"
    elif kernelWrites.IsSome then
        Error $"{level kernelWrites.Value} fold kernel may write (callback-aware analysis of the team's bodies)"
    elif seedWrites.IsSome then
        Error $"{level seedWrites.Value} seed may write (callback-aware analysis of the team's bodies)"
    else
    Ok (planner
        @ [ "team bodies (the callback-aware codegen write analysis, the program callback table, an unresolved callee a write): the walk, the cell function, every level's fold kernel and seed -- no write; "
            + "totality and purity: planStrict's closed whitelist (Blade.IRTotality) over f, every fold kernel and every seed -- no panic, so no failure can arrive in a different order; "
            + "request: the outer level's (the G35 request / depth gate), threads emitted, every fold strict in this build" ])

/// S2: bridge ONE rank-1 provider to an existing named shared scalar producer
/// and two seeded scalar terminals. This owns no resident allocation: every
/// producer here was already deferred. Admission finishes before any block is
/// emitted, and an unsupported streamed region is a loud complete refusal.
let private tryGenRank1StreamJoin (ctx: CodeGenContext) (binding: IRBinding)
                                 (infos: ApplyInfo list) (sharedIds: (IRId * ApplyInfo) list)
                                 (leafVarIds: IRId option list) (folds: IRCallable list)
                                 (seeds: IRExpr list) (allCgs: LoopNestCodeGen list)
                                 : Result<string list, string> option =
    let streams =
        allCgs |> List.collect (fun cg -> cg.Bindings |> List.collect (_.Elements))
        |> List.map (_.ArrayName) |> List.distinct
        |> List.choose (fun n -> Map.tryFind n ctx.StreamedArrays |> Option.map (fun s -> n, s))
    if not (streams |> List.exists (fun (_, s) -> s.VarType.IndexTypes.Length = 1)) then None
    else
    let refuse why = Some (Error why)
    let scalar64 ty = ty = IRTScalar ETFloat64
    // A deliberately smaller set than the general totality whitelist: literal
    // coefficients, closed scalar +/-/* and nonrecursive closed calls. No
    // captured state, subscripts, effects, runtime casts or array expressions.
    // WALKER: whitelist -- admits closed Float64 literals, bound names, + - * , negation, lets and closed nonrecursive calls; default false = "not admitted", safe because closedKernel fails and tryGenRank1StreamJoin refuses the route
    let rec arithmetic (ids: Set<IRId>) (names: Set<string>) (visiting: Set<IRId>) e =
        let go = arithmetic ids names visiting
        match e with
        | IRLit (IRLitFloat _) -> true
        | IRVar (id, ty) -> ids.Contains id && scalar64 ty
        | IRParam (nm, _, ty) -> names.Contains nm && scalar64 ty
        | IRBinOp (_, (IRAdd | IRSub | IRMul), a, b, _) -> go a && go b
        | IRUnaryOp (IRNeg, a) -> go a
        | IRLet (id, v, body) -> go v && arithmetic (ids.Add id) names visiting body
        | IRApp (f, args, _) ->
            match resolveCallable f with
            | Some cl when not (visiting.Contains cl.Id) && cl.Captures.IsEmpty
                           && cl.Params.Length = args.Length && scalar64 cl.RetType
                           && (cl.Params |> List.forall (fun p -> scalar64 p.Type)) ->
                (args |> List.forall go)
                && arithmetic (cl.Params |> List.map (_.VarId) |> Set.ofList)
                              (cl.Params |> List.map (_.Name) |> Set.ofList)
                              (visiting.Add cl.Id) cl.Body
            | _ -> false
        | _ -> false
    let closedKernel (info: ApplyInfo) =
        match resolveCallable info.Kernel with
        | Some cl when cl.Captures.IsEmpty && scalar64 cl.RetType
                       && (cl.Params |> List.forall (fun p -> scalar64 p.Type)) ->
            arithmetic (cl.Params |> List.map (_.VarId) |> Set.ofList)
                       (cl.Params |> List.map (_.Name) |> Set.ofList) (Set.singleton cl.Id) cl.Body
            && (Blade.IRTotality.auditApply resolveCallable (fun id -> Map.tryFind id ctx.DeferredComputations) (fun id -> Map.containsKey id ctx.DeferredComputations) info = Ok ())
        | _ -> false
    if streams.Length <> 1 || infos.Length <> 2 || folds.Length <> 2 || sharedIds.Length <> 1 then
        refuse "requires one rank-1 source, one named shared producer and two seeded Float64 legs"
    elif folds |> List.exists (fun cl -> not (scalar64 cl.RetType) || not cl.Captures.IsEmpty
                                        || cl.IsCudaKernel || cl.IsMpiParallel || cl.IsOmpParallel
                                        || not (cl.Params |> List.forall (fun p -> scalar64 p.Type))
                                        || foldKernelBuiltinOp cl <> Some IRAdd) then
        refuse "requires two independently seeded Float64 addition chains"
    elif fpReassocEnabled () && (folds |> List.exists foldReorderLicensed) then
        refuse "a licensed fold requires BLADE_FP_REPRO=1 for the scalar block route: each block feeds ONE ascending chain per leg, while a licensed build folds the resident join with its simd / lane tree -- a different association; v1 does not trade the licensed tree for the bounded window (gap G108 (3): the build-independent arm is unmeasured)"
    elif seeds |> List.exists (function IRLit (IRLitFloat _) | IRUnaryOp (IRNeg, IRLit (IRLitFloat _)) -> false | _ -> true) then
        refuse "requires literal Float64 seeds (no moved seed effects or failures)"
    elif (infos @ (sharedIds |> List.map snd)) |> List.exists (fun i -> not (closedKernel i) || classifyLeafBackend i <> BkSerial) then
        refuse "requires closed pure total Float64 scalar arithmetic on the serial host"
    else
    let sourceName, spec = streams.Head
    match Blade.ZarrProvider.CppZarr.rank1TerminalChunk spec, ctx.StreamTerminalModule with
    | Error why, _ -> refuse why
    | _, None -> refuse "whole-module demand facts are unavailable"
    | Ok (block, diskBytes), Some modul ->
    let srcId = ctx.ProviderReads |> Map.toList |> List.tryPick (fun (id, s) ->
                    if s = spec && Map.tryFind id ctx.VarNames = Some sourceName then Some id else None)
    match srcId with
    | None -> refuse "the source binding/version is not known in this context"
    | Some sourceId ->
    let owned = Set.ofList (sourceId :: ((sharedIds |> List.map fst) @ (leafVarIds |> List.choose id)))
    let region = owned.Add binding.Id
    let refs e =
        Set.union (collectVarRefsIR e)
            (Blade.Optimize.embeddedExtentExprs e |> List.map collectVarRefsIR |> Set.unionMany)
    let typeRefs ty = Blade.Optimize.irTypeExtentExprs ty |> List.map refs |> Set.unionMany
    let demanded ids = not (Set.intersect owned ids).IsEmpty
    let ownedNames = modul.Bindings |> List.filter (fun b -> owned.Contains b.Id) |> List.map (_.Name) |> Set.ofList
    // The shared census includes declared types and their embedded extents.
    let escaped =
        Blade.Optimize.compactionRoots modul.Functions modul |> List.exists (function
            | Blade.Optimize.CompactionRoot.RootBindingValue b -> not (region.Contains b.Id) && demanded (refs b.Value)
            | Blade.Optimize.CompactionRoot.RootSideOperand (_, _, e) -> demanded (refs e)
            | Blade.Optimize.CompactionRoot.RootFunctionBody f -> demanded (refs f.Body) || (f.Captures |> List.exists (fun c -> owned.Contains c.Id))
            | Blade.Optimize.CompactionRoot.RootType (_, ty) -> demanded (typeRefs ty)
            | Blade.Optimize.CompactionRoot.RootSourceRef (_, id) -> owned.Contains id
            | Blade.Optimize.CompactionRoot.RootNameRef (_, nm) -> ownedNames.Contains nm)
    let explicitlyPrinted =
        match printSelection () with
        | None -> false // deferred producers and streams have no default printed form
        | Some names -> modul.Bindings |> List.exists (fun b -> owned.Contains b.Id && names.Contains b.Name)
    let overlaps =
        (region |> Set.exists (fun id ->
            (Blade.Optimize.HotRowTable.tryProducer id).IsSome || (Blade.Optimize.HotRowTable.tryConsumer id).IsSome
            || (Blade.Optimize.CompactionTable.tryFoldMap id).IsSome
            || (Blade.Optimize.CompactRowTable.tryProducer id).IsSome || (Blade.Optimize.CompactRowTable.tryConsumer id).IsSome))
        || (Blade.OptimizePlans.PoolReuseTable.donors () |> Map.exists (fun k v -> region.Contains k || region.Contains v))
    let n = match spec.VarType.IndexTypes.Head.Extent with IRLit (IRLitInt n) -> n | _ -> -1L
    let shapeOk =
        allCgs |> List.forall (fun cg ->
            not cg.HasReynolds && not cg.IsAntisymmetric && not cg.MpiSlab && not cg.OmpRequested
            && cg.Captures.IsEmpty && cg.FoldChunk.IsNone && cg.RowEpilogue.IsNone
            && cg.FlatEpilogue.IsNone && cg.CompactRowEpilogue.IsNone
            && (match cg.Bindings with
                | [ b ] -> b.BoundDependencies.IsEmpty && b.StrictOffset = 0 && b.FusedRank.IsNone
                           && b.Extent = IRLit (IRLitInt n) && not b.Elements.IsEmpty
                           && (b.Elements |> List.forall (fun el -> el.ArrayName = sourceName && el.ArrayRank = 1
                                                                  && el.RankComponent = 0 && el.DimIndex = 0
                                                                  && el.Virtual = RealArray && scalar64 el.ArrayElemType))
                | _ -> false))
    // Hidden payload tables are rejected outright, rather than relying on an
    // expression walk that would miss their source IDs and extent demands.
    let hidden = modul.ProviderReads.Count <> 1 || not modul.ProviderWrites.IsEmpty
                 || not modul.RandomInits.IsEmpty || not modul.CompoundInits.IsEmpty
                 || not modul.SparseInits.IsEmpty || not modul.MutableArrayLets.IsEmpty
                 || not ctx.TilePlans.IsEmpty || not ctx.TileReads.IsEmpty
    // No fallible/effectful statement can move across the original read's
    // validation boundary in a corresponding .read program.
    let sourcePosition = modul.Bindings |> List.tryFindIndex (fun b -> b.Id = sourceId)
    let terminalPosition = modul.Bindings |> List.tryFindIndex (fun b -> b.Id = binding.Id)
    let dominates = match sourcePosition, terminalPosition with Some s, Some t -> s < t | _ -> false
    let barrier =
        modul.Bindings |> List.indexed |> List.exists (fun (position, b) ->
            (match sourcePosition, terminalPosition with Some s, Some t -> s < position && position < t | _ -> true)
            && not (region.Contains b.Id)
            && (match resolveCallable b.Value with
                | Some cl when cl.Captures.IsEmpty -> false
                | _ ->
                    match Blade.IRTotality.walk resolveCallable (fun id -> Map.tryFind id ctx.DeferredComputations) (fun id -> Map.containsKey id ctx.DeferredComputations)
                              Map.empty Map.empty Set.empty Set.empty Set.empty b.Value with
                    | Ok _ -> false | Error _ -> true))
    if not dominates || not ctx.ParamIds.IsEmpty then
        refuse "only a dominated top-level terminal has a whole-program source/demand boundary"
    elif escaped || explicitlyPrinted then refuse "the source or a deferred producer has a surviving print, escape, capture, index or extent demand"
    elif hidden then refuse "additional provider/hidden operands, mutation or tile ownership is present"
    elif overlaps then refuse "an existing storage planner already owns a member of the region"
    elif barrier then refuse "an intervening statement has no purity/totality certificate"
    elif not shapeOk then refuse "requires one plain rank-1 scalar traversal and no other scheduling owner"
    else
    let outerInd = indentStr ctx
    let ind = outerInd + "    "
    let i1, i2 = ind + "    ", ind + "        "
    let tag = bindingCppName binding
    let buf, lo, len, hi, q = $"{tag}__input", $"{tag}__lo", $"{tag}__len", $"{tag}__hi", $"{tag}__q"
    let tally = $"{tag}__read"
    let cell = $"{buf}[{q}]"
    let cellLines =
        allCgs |> List.collect (fun cg ->
            let b = cg.Bindings.Head
            let pfn = b.Elements |> List.map (fun el -> el.ParamVarId, cell) |> Map.ofList
            let names = pfn |> Map.fold (fun acc k v -> Map.add k v acc) ctx.VarNames
            // ReynoldsResult consists of CppExpr and two statistics only; it
            // carries no discarded prelude/statements. HasReynolds was refused.
            let rr = genKernelExprWithReynolds cg.KernelExpr cg.KernelParams false false names pfn
            let assignment =
                match cg.ShareDecl, cg.FoldWrapper with
                | Some ty, _ -> $"const {ty} {cg.OutputName} = {rr.CppExpr};"
                | None, Some wrap -> $"{cg.OutputName} = {wrap}({cg.OutputName}, {rr.CppExpr});"
                | _ -> Blade.Failure.internalError "C++ generator" "rank-1 stream join: admitted leaf has no scalar consumer"
            [ i2 + assignment ])
    let rule = Blade.ZarrProvider.missingRuleOf spec.FilePath spec.VarName
    let read = Blade.ZarrProvider.CppZarr.genStreamRowsTerminal spec sourceName buf lo hi tally
               |> List.map (fun s -> i1 + s)
    recordCodegenDecision "stream-terminal" binding.Name Blade.Effects.Applied
        [ "rank1-zarr-joined-scalars: two independent seeded ascending chains; shared scalar producer"
          $"workspace: {block * 8L} converted input bytes + {block * int64 diskBytes} padded disk chunk bytes + constant cursor/validation/fold state; no run table or resident map"
          "provider I/O paths/iostream bookkeeping are outside the payload byte model; missing-value report completes before scalar publication" ]
    Some (Ok (
        [ $"{outerInd}{{"
          $"{ind}// rank1-zarr-joined-scalars: bounded input, shared producer, original ascending seeded chains"
          $"{ind}std::vector<double> {buf}({block}UL);" ]
        @ (Blade.ProviderRegistry.tallyDeclCpp rule tally |> List.map (fun s -> ind + s))
        @ [ $"{ind}for (size_t {lo} = 0; {lo} < {n}UL; ) {{"
            $"{i1}const size_t {len} = std::min((size_t){block}UL, (size_t){n}UL - {lo});"
            $"{i1}const size_t {hi} = {lo} + {len};" ]
        @ read
        @ [ $"{i1}for (size_t {q} = 0; {q} < {len}; ++{q}) {{"
            $"{i2}const size_t {allCgs.Head.Bindings.Head.IndexName} = {lo} + {q};" ]
        @ cellLines
        @ [ $"{i1}}}"; $"{i1}{lo} += {len};"; $"{ind}}}" ]
        @ (Blade.ProviderRegistry.tallyReportCpp rule tally spec.VarName spec.FilePath [ $"{n}UL" ]
           |> List.map (fun s -> ind + s))
        @ [ $"{outerInd}}}" ]))

/// PRINT REPLAY admission (rec-print-replay v1, round 4 wave 4 B1; C++ lane).
/// The typechecker placed `__replay_<x>` (x's ring sweep, one IRReplayRow per
/// completed row) and `__snap_<p>_<x> = x(p)` bindings beside a module-level
/// `let rec x`. ADMITTED, x is never stored: the sweep is one lambda, run at
/// its slot (filling the snapshots; a failing step fails there, before any
/// print) and again at x's print slot (printing each row) -- the same machine
/// code both times (blade_rt::replay_sweep). Fail closed: any failed
/// condition keeps x and its snapshots as written (x stored in full) and the
/// replay binding emits nothing. The interpreter and the LLVM lane always run
/// the program as written (IR.isRecReplayBinding).
let planRecPrintReplays (modul: IRModule) : unit =
    let cell = recReplayPlansCell ()
    cell.Value <- []
    let replays = modul.Bindings |> List.filter IR.isRecReplayBinding
    if not replays.IsEmpty then
        let deferred = IRLift.computeDeferredIds modul.Bindings
        let bindingIds = modul.Bindings |> List.map _.Id |> Set.ofList
        let funcs = modul.Functions |> List.map (fun f -> (f.Id, f)) |> Map.ofList
        let mayWrite = Blade.Optimize.scheduleMayWriteIn [] modul
        let stripRows (e: IRExpr) =
            IR.mapIRExpr (function IRReplayRow _ -> IRLit IRLitUnit | x -> x) e
        let refsOf (e: IRExpr) =
            Set.union (collectVarRefsIR e)
                (Blade.Optimize.embeddedExtentExprs e |> List.map collectVarRefsIR |> Set.unionMany)
        // Assigned anywhere: the root of every IRAssign target in the program;
        // a target of any other shape counts every name it reads (fails closed,
        // as Lowering's assignedIds does).
        let assigned =
            let acc = System.Collections.Generic.HashSet<int>()
            let rec root (t: IRExpr) =
                match t with
                | IRIndex (b, _, _) | IRFieldAccess (b, _) | IRTupleProj (b, _, _) -> root b
                | IRVar (id, _) -> acc.Add id |> ignore
                | other -> collectVarRefsIR other |> Set.iter (acc.Add >> ignore)
            let note e = iterIRExpr (function IRAssign (t, _) -> root t | _ -> ()) e
            for b in modul.Bindings do note b.Value
            for f in modul.Functions do note f.Body
            Set.ofSeq acc
        for rb in replays do
            let subject = rb.Name.Substring IR.recReplayBindingPrefix.Length
            let decline (why: string) =
                recordCodegenDecision "rec-print-replay" subject (Blade.Effects.Declined why) []
            let targets =
                let acc = System.Collections.Generic.HashSet<int>()
                iterIRExpr (function IRReplayRow (t, _) -> acc.Add t |> ignore | _ -> ()) rb.Value
                List.ofSeq acc
            let xb =
                match targets with
                | [ t ] -> modul.Bindings |> List.tryFind (fun b -> b.Id = t)
                | _ -> None
            if not (Blade.Optimize.recReplayEnabled ()) then decline "disabled by BLADE_REC_REPLAY"
            elif mpiProgramOn () || moduleUsesMpi modul then decline "an MPI program prints on rank 0 only (the replay would run the sweep on one rank)"
            else
            match xb with
            | None -> decline "the replay rows do not name exactly one module binding"
            | Some xb ->
            let shape =
                match IR.stripUnits xb.Type with
                | ArrayElem at ->
                    let elemOk =
                        match IR.stripUnits at.ElemType with
                        | IRTScalar (ETFloat64 | ETFloat32 | ETInt64 | ETInt32 | ETNat32 | ETNat64) -> true
                        | _ -> false
                    let lits =
                        at.IndexTypes |> List.map (fun ix ->
                            match ix.Extent with
                            | IRLit (IRLitInt n) when ix.IxKind = IxKPlain && ix.Symmetry = SymNone && ix.Rank = 1
                                                      && ix.Dependencies.IsEmpty && n > 0L -> Some n
                            | _ -> None)
                    if elemOk && not lits.IsEmpty && lits |> List.forall Option.isSome && not at.IsVirtual then
                        Some (elemTypeToCpp at.ElemType, lits |> List.map Option.get)
                    else None
                | _ -> None
            match shape with
            | None -> decline $"`{xb.Name}` is not a dense array of a plain numeric element over plain static axes"
            | Some (elemCpp, extents) ->
            let rank = extents.Length
            // Every other reader of x must be a snapshot binding `x(p)`.
            let snapOf (b: IRBinding) =
                match b.Value with
                | IndexOfNamed (v, _, [ IRLit (IRLitInt p) ], _) when v = xb.Id && p >= 0L && p < extents.Head -> Some p
                | _ -> None
            let others =
                modul.Bindings |> List.filter (fun b -> b.Id <> xb.Id && b.Id <> rb.Id)
            let snaps = others |> List.choose (fun b -> snapOf b |> Option.map (fun p -> (p, b)))
            let snapIds = snaps |> List.map (fun (_, b) -> b.Id) |> Set.ofList
            let strayBinding =
                others |> List.tryFind (fun b ->
                    not (snapIds.Contains b.Id)
                    && (refsOf (Blade.Optimize.bindingPayloadExpr modul b)).Contains xb.Id)
            let strayFunction = modul.Functions |> List.tryFind (fun f -> (refsOf f.Body).Contains xb.Id)
            let posOf (id: int) = modul.Bindings |> List.findIndex (fun b -> b.Id = id)
            let xPos = posOf xb.Id
            let rPos = posOf rb.Id
            let snapBefore = snaps |> List.exists (fun (_, b) -> posOf b.Id < rPos)
            let sweep = stripRows rb.Value
            let reads = refsOf sweep
            let moduleReads = reads |> Set.filter (fun id -> bindingIds.Contains id && id <> rb.Id)
            // Every other free name: the sweep's own binders and the callables
            // are known; anything else (a value of another module this one
            // does not carry) is not judged by the checks below -- fail closed.
            let localBinders =
                let acc = System.Collections.Generic.HashSet<int>()
                iterIRExpr (function
                    | IRLet (id, _, _) -> acc.Add id |> ignore
                    | IRForRange (id, _, _, _) -> acc.Add id |> ignore
                    | _ -> ()) sweep
                acc
            let unjudged =
                reads |> Set.filter (fun id ->
                    not (bindingIds.Contains id) && not (funcs.ContainsKey id) && not (localBinders.Contains id))
            // Callables the sweep can run, transitively.
            let reach =
                let seen = System.Collections.Generic.HashSet<int>()
                let rec go (e: IRExpr) =
                    for id in collectVarRefsIR e do
                        match Map.tryFind id funcs with
                        | Some f when seen.Add f.Id -> go f.Body
                        | _ -> ()
                go sweep
                seen |> Seq.choose (fun id -> Map.tryFind id funcs) |> List.ofSeq
            let display =
                let mutable hit = false
                let look e = iterIRExpr (function IRDisplayEmit _ -> hit <- true | _ -> ()) e
                look sweep
                for f in reach do look f.Body
                hit
            let parallelFn =
                reach |> List.tryFind (fun f ->
                    f.IsCudaKernel || f.IsMpiParallel
                    || (not f.Parallelism.IsEmpty && not f.IsOmpParallel))
            // An OpenMP MAP owns disjoint cells within one step. Its implicit
            // join completes before the serial sweep reuses a ring slot. A
            // reduction is different: replay may get another team size and
            // hence another association. Keep those, and opaque calls, out.
            let hasOmp = reach |> List.exists _.IsOmpParallel
            // An explicitly unselected trajectory is evaluated only once: its
            // snapshots are kept, but genPrintStatements never invokes its sweep.
            let singleSweepFold =
                match printSelection () with
                | Some names when not (names.Contains xb.Name) ->
                    let bodies = sweep :: (reach |> List.map _.Body)
                    let fold = bodies |> List.exists (existsIRExpr (function
                        | IRReduce _ | IRReduceCompute _ | IRProdSum _
                        | IRGram _ | IRGramApply _ | IRMatmul _ -> true
                        | _ -> false))
                    let opaque = bodies |> List.exists (existsIRExpr (function
                        | IRApp (IRVar (id, _), _, _) -> not (funcs.ContainsKey id)
                        | IRApp _ -> true
                        | _ -> false))
                    hasOmp && fold && not opaque
                | _ -> false
            let replayTeamHazard =
                hasOmp && (sweep :: (reach |> List.map _.Body)
                    |> List.exists (existsIRExpr (function
                        | IRReduce _ | IRReduceCompute _ | IRProdSum _
                        | IRGram _ | IRGramApply _ | IRMatmul _ -> true
                        | IRApp (IRVar (id, _), _, _) -> not (funcs.ContainsKey id)
                        | IRApp _ -> true
                        | _ -> false)))
            // A long step keeps its persistent team only if slice-write fusion
            // proved the replay ring's fixed-column ownership too.
            let onePersistentTeam =
                existsIRExpr (function
                    | IRForRange (v, _, _, _) -> (Blade.Optimize.RecStepTable.tryStep v).IsSome
                    | _ -> false)
            let persistentReplay = onePersistentTeam rb.Value
            // Where the stored loop opens a team per step as well, the ring gives
            // up nothing, and storing every row costs a page fault per page of the
            // trajectory: 201 steps of 600,011 cells took 3.4 times the serial
            // build's time at one thread.
            let persistentStore = onePersistentTeam xb.Value
            let longStep =
                hasOmp && ompThreadEmissionEnabled ()
                && (let cells = Blade.OrbRank.cellsOrMax extents.Tail
                    let bodies = reach |> List.filter _.IsOmpParallel |> List.map _.Body
                    match Blade.LoopLength.perIteration Set.empty resolveCallable (fun _ -> None) bodies with
                    | Some (perCell, _) -> perCell * float cells >= float (Blade.Knobs.ompMinLengthValue ())
                    | None -> true)
            let laterWriter =
                modul.Bindings |> List.skip (rPos + 1)
                |> List.tryFind (fun b -> mayWrite (Blade.Optimize.bindingPayloadExpr modul b))
            if rPos <> xPos + 1 then decline "the replay sweep is not the binding right after its trajectory (its first run must take the trajectory's slot)"
            elif snapBefore then decline "a snapshot binding precedes the replay sweep"
            elif strayBinding.IsSome then decline $"`{strayBinding.Value.Name}` reads `{xb.Name}` other than as a fixed-row snapshot"
            elif strayFunction.IsSome then decline $"function `{strayFunction.Value.Name}` reads `{xb.Name}`"
            elif moduleReads.Contains xb.Id then decline $"the sweep reads `{xb.Name}` itself"
            elif not unjudged.IsEmpty then decline "the sweep reads a value this module's bindings do not carry (another module's: not judged)"
            elif moduleReads |> Set.exists deferred.Contains then
                decline "the sweep reads a deferred module value (its forcing would run again at the print)"
            elif moduleReads |> Set.exists modul.ProviderReads.ContainsKey then
                decline "the sweep reads a provider value (a replay would read the store again)"
            elif moduleReads |> Set.exists assigned.Contains then
                decline "the sweep reads a module binding the program assigns (the print-time replay could see a later value)"
            elif display then decline "the sweep reaches display.emit (an effect a replay would repeat)"
            elif parallelFn.IsSome then decline $"the sweep runs `{parallelFn.Value.Name}`, which requests a device / ranks or an unclassified parallel strategy"
            elif replayTeamHazard && not singleSweepFold then decline ("an OpenMP sweep reaches a fold or unresolved call (replay may change the team and the association): every printed row is stored"
                             + (if hasOmp && printSelection () |> Option.forall (fun names -> names.Contains xb.Name) then $"; where `{xb.Name}` need not be printed, a --print list without it keeps only the ring" else ""))
            elif longStep && persistentStore && not persistentReplay && not singleSweepFold then decline "one step is long enough for a thread team (BLADE_OMP_MIN_LENGTH): the stored trajectory keeps one team for every step"
            elif mayWrite sweep then decline "the sweep may write storage outside its own ring (the shared write analysis)"
            elif laterWriter.IsSome then decline $"a later binding (`{laterWriter.Value.Name}`) may write storage (the print-time replay must read the inputs the first run read)"
            else
                let plan =
                    { TargetId = xb.Id; TargetName = xb.Name; ReplayId = rb.Id
                      Sweep = $"{sanitizeCppName rb.Name}__sweep"
                      Rank = rank; ElemCpp = elemCpp; Extents = extents
                      Snapshots = snaps |> List.map (fun (p, b) -> (p, b.Id, bindingCppName b)) }
                cell.Value <- cell.Value @ [ plan ]
                let n = extents.Head
                let rowCells = Blade.OrbRank.cellsOrMax extents.Tail
                let snapText =
                    if snaps.IsEmpty then ""
                    else " (filling the snapshots of rows " + (snaps |> List.map (fst >> string) |> String.concat ", ") + ")"
                recordCodegenDecision "rec-print-replay" subject Blade.Effects.Applied
                    [ $"`{xb.Name}` ({n} rows of {rowCells} cells) is never stored: its ring sweep runs at its slot{snapText}" + (if singleSweepFold then "" else " and again at its print, printing each row")
                      (if singleSweepFold then "one compiled sweep body run once: --print leaves the trajectory out, so nothing is replayed and its licensed folds keep their ordinary association"
                       else "one compiled sweep body run twice (blade_rt::replay_sweep, never inlined or cloned): the printed rows are the bits the first run computed; a failing step fails in the first run, before any print")
                      "inputs: stored, never-assigned, non-deferred, non-provider module values; the sweep and every later binding write nothing (scheduleMayWriteIn); no device, ranks or display effect is reachable; a replayed OpenMP sweep contains maps only, with no fold or unresolved call, and its step is short or has a proved persistent-team ring"
                      "the print-time sweep runs after the `completed in` timing line" ]

/// G283: an operand's extent on axis `d` as a TRUSTED literal -- a literal
/// extent of a dense (non-compound, non-sparse) array that is not a function
/// parameter (shape monomorphization copies one argument's literal onto
/// another: coIterationGuardLines' rule). Two equal trusted literals are the
/// checker's business and the allocation's truth, so a guard folds away.
let trustedLiteralExtent (ctx: CodeGenContext) (e: IRExpr) (d: int) : int64 option =
    match e with
    | IRVar (id, _) when Set.contains id ctx.ParamIds -> None
    | _ ->
        match inferExprType e with
        | ArrayElem a when not (isCompoundArrayType a) && not (isSparseArrayType a) -> literalExtentOfArray a d
        | _ -> None

/// G283: ONE run-time extent comparison of two operands a constructor walks
/// together (BL8011, the co-iteration guard's code and text), emitted before
/// the first cell is read.
let extentAgreementGuard (ind: string) (what: string) (lhsLabel: string) (lhs: string) (rhsLabel: string) (rhs: string) : string list =
    [ $$"""{{ind}}if ((int64_t)({{lhs}}) != (int64_t)({{rhs}})) {"""
      $"{ind}    std::cerr << \"Blade runtime: {what} needs equal extents, but {lhsLabel} has \" << ({lhs}) << \" and {rhsLabel} has \" << ({rhs}) << \" -- the walk is bounded by one of them, so the shorter one would be read past its end\" << std::endl;"
      $"{ind}    blade_rt::panic(\"BL8011\", \"co-iteration extent mismatch\", {(declPanicArgs ())});"
      $"{ind}}}" ]

/// THE ARRAY TYPE OF A STAGED VALUE (lane x3). `f <$> c` over an array-valued
/// computation c (a stored or computed array, a map, a choice, a guard, another
/// stage, under any `|> compute`) is an array of c's shape whose cells are what
/// the outermost stage returns (formalism 10.4). IR.typeOf answers the STAGE's
/// return type for it, a scalar, and a binding the lowering lifts out of an
/// expression (`method_for(toC <$> (a <|> b) |> compute) <@> k` binds the
/// operand first) carries that scalar type: the choice was emitted as two
/// scalar folds and the loop read `.data` of a scalar (BL9002). A binding the
/// type checker typed keeps its type; a scalar-typed one whose value is such a
/// stage takes the array type. None when the value is no stage over an array.
let internal stagedArrayType (ctx: CodeGenContext) (value: IRExpr) : IRType option =
    // WALKER: evaluator -- the array type of a staged value through compute / stage / choice / guard; default = the node's own inferExprType when an array, else None, safe because stagedArrayType then keeps the binding's checked type
    let rec arrayOf (e: IRExpr) : IRType option =
        match e with
        | IRCompute x -> arrayOf x
        | IRFunctorMap (f, c) ->
            let cellTy =
                match expandStage ctx f |> List.tryLast |> Option.bind functorWrapperRetType with
                | Some t -> Some t
                | None -> (match inferExprType f with FuncElem (_, r) -> Some r | _ -> None)
            match arrayOf c, cellTy with
            | Some (ArrayElem arr), Some t when isClosedCellType t ->
                Some (mkArrayLike { arr with ElemType = t })
            | Some (ArrayElem _ as at), _ -> Some at
            | _ -> None
        | IRChoice (l, _) -> arrayOf l
        | IRGuard (_, b) -> arrayOf b
        | _ -> (match stripUnits (inferExprType e) with ArrayElem _ as t -> Some t | _ -> None)
    match Blade.IRLift.stripComputes value with
    | IRFunctorMap _ as stage -> arrayOf stage
    | _ -> None

/// The type a computed member is bound at: a name's own, and a `<$>` stage's
/// ARRAY type, which `inferExprType` does not answer (gap G590).
let internal computedMemberType (ctx: CodeGenContext) (c: IRExpr) : IRType =
    match c with
    | IRVar (_, t) -> t
    | _ ->
        match stagedArrayType ctx c with
        | Some t -> t
        | None -> inferExprType c

/// Read a name at its own position of an ordered emission
/// (CodeGenExprSupport.nameReadBeforeLaterWrite): `auto <tmp> = <name>;` and
/// the temporary's name in its place. Not the `let` path, which may copy a
/// stored array's cells: an element write through a later `mut` argument must
/// still reach the storage the call receives -- `auto` copies the wrapper only
/// (the old storage, its cells shared), a scalar's value, a function value's
/// closure.
let private readNameAtPosition (ctx: CodeGenContext) (builder: IRBuilder) (tmpName: string) (name: IRExpr) (ty: IRType) : string * CodeGenContext * IRExpr =
    let tmpId = builder.FreshId()
    let ctx' = addVarName tmpId tmpName ctx
    let cppName = ctx'.VarNames[tmpId]
    ($"{indentStr ctx}auto {cppName} = {exprToCppCtx ctx name};", ctx', IRVar (tmpId, ty))

/// Is this deferred fold's seed GUARDED (an `IRNonEmptySeed`, design-finding note 4)?
let private reduceSeedIsGuarded (seed: IRExpr) : bool = isGuardedFoldSeed seed

/// THE EMPTY-FOLD TEST of a GUARDED deferred fold (design-finding note 4,
/// ruled 2026-12-19: a fold with no starting value over no cells fails
/// BL8003, stored or deferred). Emitted AFTER the fold's code: a fold over no
/// cells ran no kernel and evaluated only its seed, so the test placed after
/// it reports what a test before it would, and it reads the nest's bounds as
/// the `for` headers read them (`genLoopBoundExpr`: an operand's `.extents`, a
/// range holder's extent, a literal), never re-evaluating a range bound's
/// expression. One condition per rectangular level of every leaf's nest (a
/// level bounded by an outer index has no bound to read outside the nest; the
/// deferred fold refuses those inputs). A leaf it cannot read is a coded
/// refusal, never a fold that returns its seed over nothing.
let private reduceNonEmptyTest (ctx: CodeGenContext) (builder: IRBuilder) (ind: string) (compExpr: IRExpr) : Result<string list, string> =
    // WALKER: spine -- follows a fold's computation to its leaf applies; default Error = "no readable leaf", safe because the guard then refuses the fold (coded) instead of dropping the test
    let rec leaves (seen: Set<IRId>) (e: IRExpr) : Result<string list, string> =
        match e with
        | IRLet (_, _, body) -> leaves seen body
        | IRFusion (l, r) ->
            (match leaves seen l, leaves seen r with
             | Ok a, Ok b -> Ok (a @ b)
             | Error w, _ | _, Error w -> Error w)
        | IRVar (id, ty) when not (seen.Contains id) ->
            (match Map.tryFind id ctx.DeferredComputations with
             | Some d -> leaves (seen.Add id) d
             | None ->
                 // a leaf stored before the fold: its own extents
                 match Map.tryFind id ctx.VarNames, stripUnits ty with
                 | Some n, ArrayElem at when not at.IndexTypes.IsEmpty ->
                     Ok [ for d in 0 .. (at.IndexTypes |> List.sumBy (fun ix -> max 1 ix.Rank)) - 1 -> $"{n}.extents[{d}]" ]
                 | _ -> Error "a stored leaf with no name in scope")
        | IRApplyCombinator info ->
            let names =
                info.Arrays |> List.mapi (fun i arr ->
                    match arr with
                    | IRVar (id, _) -> Map.tryFind id ctx.VarNames
                    | IRRange _ -> Some (reduceRangeName i arr)
                    | IRVirtualReverse _ -> Some $"__rev{i}"
                    | _ -> None)
            if names |> List.exists Option.isNone then Error "an operand with no name in scope"
            else
                let cg = buildLoopNestCodeGen info (names |> List.map Option.get) "acc" builder
                let compound = compoundArrayNamesOf cg.Bindings
                // an operand that is a still-DEFERRED map (a join share, a
                // named producer the fold reads through) has no stored
                // `.extents`: its level reads a stored or range element of the
                // same level, or -- every element deferred, under an
                // elementwise kernel, whose levels are the operand's own --
                // the operand's own leaves
                let deferredAt (pos: int) =
                    match List.tryItem pos info.Arrays with
                    | Some (IRVar (id, _)) when ctx.DeferredComputations.ContainsKey id -> Some id
                    | _ -> None
                let elementwise = info.KernelInputRanks |> List.forall ((=) 0)
                let levelConds (b: LoopIndexBinding) : Result<string list, string> =
                    match domainPlanOfLevel b with
                    // a closed-form domain level: its static count decides
                    // (an empty domain is BL3040 at its declaration; fail closed)
                    | Some plan -> if plan.Card >= 1L then Ok [] else Ok [ "0" ]
                    | None ->
                    // a level bounded by an outer index has no bound to read
                    // outside the nest: no proof of a cell, so fail closed
                    if not (b.BoundDependencies.IsEmpty && b.StrictOffset = 0) then
                        Error "a level bounded by an outer index (its count is not readable before the nest)"
                    else
                    match b.Extent with
                    | IRLit (IRLitInt n) when n >= 1L -> Ok []
                    | _ ->
                        match b.Elements |> List.tryFind (fun el -> (deferredAt el.ArrayPosition).IsNone) with
                        | Some el when el.ArrayName = b.ExtentArrayRef || b.Elements.Length = 1 -> Ok [ genLoopBoundExpr compound b ]
                        | Some el -> Ok [ genLoopBoundExpr compound { b with ExtentArrayRef = el.ArrayName; ExtentDimRef = el.DimIndex } ]
                        | None when b.Elements.IsEmpty -> Ok [ genLoopBoundExpr compound b ]
                        | None when elementwise ->
                            b.Elements
                            |> List.choose (fun el -> deferredAt el.ArrayPosition)
                            |> List.distinct
                            |> List.map (fun id -> leaves seen (IRVar (id, IRTUnit)))
                            |> List.fold (fun acc r ->
                                match acc, r with
                                | Ok a, Ok c -> Ok (a @ c)
                                | Error w, _ | _, Error w -> Error w) (Ok [])
                        | None -> Error "a level over a deferred operand the kernel consumes by rows"
                cg.Bindings
                |> List.map levelConds
                |> List.fold (fun acc r ->
                    match acc, r with
                    | Ok a, Ok c -> Ok (a @ c)
                    | Error w, _ | _, Error w -> Error w) (Ok [])
        | _ -> Error "a leaf that is not a map application"
    match leaves Set.empty compExpr with
    | Ok [] -> Ok []
    | Ok conds ->
        let test = conds |> List.distinct |> List.map (fun c -> $"({c}) == 0") |> String.concat " || "
        Ok [ $"{ind}if ({test}) {{ blade_rt::panic(\"BL8003\", \"reduce: empty array, no reduction possible\", {declPanicArgs ()}); }}" ]
    | Error why -> Error why

/// reduceNonEmptyTest for a fold that runs its own pass: a leaf it cannot read
/// is the coded refusal.
let private reduceNonEmptyGuard (ctx: CodeGenContext) (builder: IRBuilder) (ind: string) (compExpr: IRExpr) (_kernelExpr: IRExpr) : string list =
    match reduceNonEmptyTest ctx builder ind compExpr with
    | Ok lines -> lines
    | Error why ->
        codegenError ctx ind $"the unseeded fold over a computation that may have no cell cannot read its extents here ({why}); give the fold a starting value, `reduce(c, op, seed)` (design-finding note 4)"

/// The group count of a grouping by position, `Idx<N>` keys: one entry per
/// position in each of its tables, so a count that no table can hold is refused
/// here. It used to wrap to 32 bits, and a legal key was then out of bounds
/// (gap G736).
let private groupCount (n: int64) : int64 =
    if n > int64 System.Int32.MaxValue then
        Blade.Failure.unsupported $"group_keys over an index type of {n} positions is not supported: the grouping keeps one entry per position, and at most {System.Int32.MaxValue}"
    n

/// A per-group table of a grouping whose count is static: on the stack while it
/// is small, else from the heap as the discovered groupings' tables are -- three
/// tables of a million groups overflowed the stack (gap G991).
let private groupTable (ind: string) (name: string) (table: string) (cells: int64) (zeroed: bool) : string =
    if cells <= 4097L then
        let init = if zeroed then " = {0}" else ""
        $"{ind}size_t {name}__{table}[{cells}]{init};"
    else
        let init = if zeroed then "()" else ""
        $"{ind}size_t* {name}__{table} = new size_t[{cells}]{init};"

/// `<name>__bucket`: an EnumIdx key's position in its value list (the first one of
/// a value listed twice). The index is `static const` at the enclosing function
/// scope: built once, reused by every evaluation of the site. An unknown key ABORTS
/// (BL8006, the interpreter's twin in ArrayOps.buildGroupKeys): a key column can
/// come from a provider, and it belongs to no group.
let private enumBucketDecls (ind: string) (name: string) (keyCpp: string) (values: string list) : string list =
    let distinct = List.distinct values
    let entries = String.concat ", " distinct
    let (posDecl, answer) =
        if distinct.Length = values.Length then ([], "__b")
        else
            let places = distinct |> List.map (fun v -> string (List.findIndex ((=) v) values)) |> String.concat ", "
            ([ $"{ind}static const size_t {name}__bucket_pos[] = {{{places}}};" ], $"{name}__bucket_pos[__b]")
    [ $"{ind}static const blade_rt::first_index<{keyCpp}> {name}__bucket_map = {{{entries}}};" ]
    @ posDecl
    @ [ $$"""{{ind}}auto {{name}}__bucket = [](const {{keyCpp}}& __v) -> size_t { const size_t __b = {{name}}__bucket_map.find(__v); if (__b == {{name}}__bucket_map.npos) blade_rt::panic("BL8006", "index out of bounds: a group_keys key outside its EnumIdx", {{declPanicArgs ()}}); return {{answer}}; };""" ]

/// DYNAMIC GROUP DISCOVERY, one key or several: `<name>__ngroups`, `<name>__offsets`
/// and `<name>__perm` (genGroupKeysBinding's ABI) from one pass that asks the
/// first-occurrence index (blade_rt::first_index) once a row and keeps the row's
/// group number; the CSR tables then come from the numbers alone. `prologue` runs
/// at the top of a row and leaves it with `continue` when a negative key drops it.
let private genGroupDiscovery (ind: string) (name: string) (rows: string) (keyCpp: string) (prologue: string list) (key: string) : string list =
    // Group numbers are below the row count, so four bytes do when that is known to be small.
    let number =
        match System.UInt32.TryParse (rows.TrimEnd([| 'U'; 'L' |])) with
        | true, n when n < System.UInt32.MaxValue -> "uint32_t"
        | _ -> "size_t"
    [ $"{ind}blade_rt::first_index<{keyCpp}> {name}__lookup;"
      $"{ind}{number}* {name}__group = new {number}[{rows}];"
      $$"""{{ind}}for (size_t __ki = 0; __ki < {{rows}}; __ki++) {"""
      $"{ind}    {name}__group[__ki] = ({number})-1;" ]
    @ prologue
    @ [ $"{ind}    {name}__group[__ki] = ({number}){name}__lookup.insert({key});"
        $"{ind}}}"
        $"{ind}size_t {name}__ngroups = {name}__lookup.size();"
        $"{ind}size_t* {name}__offsets = new size_t[{name}__ngroups + 1];"
        $"{ind}size_t* {name}__perm = new size_t[{rows}];"
        $"{ind}blade_rt::group_rows({name}__group, {rows}, {name}__ngroups, {name}__offsets, {name}__perm);"
        $"{ind}delete[] {name}__group;"
        $"{ind}size_t {name}__nsrc = {rows}; // source rows (>= offsets[ngroups]; negative keys drop)"
        $"{ind}size_t {name}_extents[1] = {{{name}__ngroups}};"
        $"{ind}auto {name}__at = [&](size_t __p) {{ return {name}__perm[__p]; }};" ]

/// An `if` arm that is a block, through nested `if`s: `{ let q = 1.0; y }`.
// WALKER: spine -- a block arm through nested `if` arms; default false = "not a block", safe because the arm then keeps the emission it had
let rec private armIsBlock (e: IRExpr) : bool =
    match e with
    | IRLet _ -> true
    | IRIf (_, t, f) -> armIsBlock t || armIsBlock f
    | _ -> false

/// Emit the array a guard reads its cells from: freed with the frame when the result
/// keeps nothing of it (a plain dense pool under a table of its own).
let private guardSource (result: IRType) (builder: IRBuilder) (emit: unit -> 'T) : 'T =
    if isPlainDensePool result then asTemporaries builder emit else emit ()

let rec genBinding (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) : string list * CodeGenContext =
    // TAILCALLS-OFF: grows with the nesting of blocks and lets inside a binding's value; guarded by
    // StackGuard, at the binding's declaration when it has one.
    if not (StackGuard.sufficient ()) then StackGuard.trip "binding" "C++ generation" (Blade.IR.declSpanOf binding.Name)
    let binding =
        match stripUnits binding.Type, stagedArrayType ctx binding.Value with
        | ArrayElem _, _ | _, None -> binding
        | _, Some t -> { binding with Type = t }
    // (`let v = t[0]` itself is genTupleProjBinding's)
    let (ctx, binding) =
        if binding.Value.IsIRTupleProj then (ctx, binding)
        else
            let (named, value) = nameProjectedMembers ctx builder binding.Value
            (named, { binding with Value = value })
    let (startCode, ctx, binding) = forceStatementStart ctx binding builder
    let (code, ctx') =
        withLoopLength (fun id -> Map.tryFind id ctx.DeferredComputations) binding.Value (fun () ->
            blockedMapBegin binding.Id (bindingCppName binding)
            blockedJoin binding.Id (fun () -> genBindingDispatch ctx binding builder))
    let code = if startCode.IsEmpty then code else startCode @ code
    // Gap G42: a binding whose own C++ name gained TupleChildren holds a FLAT
    // tuple (every emitter that registers children for its own name builds
    // `std::make_tuple(<leaves>)` or aliases one). Record its id so an inline
    // projection of it (a function's return, a nested `t[0][1]`) renders by
    // flat leaf position, not by walking the nested IR type.
    (match IR.stripUnits binding.Type with
     | IRTTuple _ as tt when (match Map.tryFind (bindingCppName binding) ctx'.TupleChildren with
                              | Some leaves -> leaves.Length = (IR.flattenTupleLeaves tt).Length
                              | None -> false) ->
         let cell = flatTupleIdsCell ()
         cell.Value <- Set.add binding.Id cell.Value
     | _ -> ())
    (code, ctx')

/// A member of a deferred tuple IS that computation (formalism 10.2), and the tuple has no
/// C++ object: a projection inside a value (`t[0] |> compute`, `reduce(t[1], (+))`) reads
/// the member by its name. A member written in place gets one here, at its first such use.
/// Asked at module level (genBinding) and of every statement of a body (genFuncBodyScoped).
and nameProjectedMembers (ctx: CodeGenContext) (builder: IRBuilder) (value: IRExpr) : CodeGenContext * IRExpr =
    if not (ctx.DeferredComputations |> Map.exists (fun _ d -> d.IsIRTuple)) then (ctx, value)
    else
    let isTuple (e: IRExpr) = match stripUnits (typeOf e) with IRTTuple _ -> true | _ -> false
    let memberOf (ctx: CodeGenContext) (e: IRExpr) =
        match e with
        | IRTupleProj (IRVar (id, _), i, isFlat) ->
            (match Map.tryFind id ctx.DeferredComputations with
             | Some (IRTuple es) when i < es.Length && not (isFlat && List.exists isTuple es) -> Some (id, es, i)
             | _ -> None)
        | _ -> None
    let mutable named = ctx
    iterIRExpr (fun e ->
        match memberOf named e with
        | Some (id, es, i) when not es[i].IsIRVar ->
            let (fresh, ty) = (builder.FreshId(), typeOf es[i])
            let tuple = Map.tryFind id named.VarNames |> Option.defaultValue (localVarName id)
            let withName = addVarName fresh $"{tuple}__{i}_{fresh}" named
            named <-
                { withName with
                    DeferredComputations =
                        withName.DeferredComputations
                        |> Map.add fresh es[i]
                        |> Map.add id (IRTuple (es |> List.mapi (fun j e -> if j = i then IRVar (fresh, ty) else e))) }
        | _ -> ()) value
    let ctx = named
    (ctx, value |> mapIRExpr (fun e ->
        match memberOf ctx e with
        | Some (_, es, i) -> es[i]
        | None -> e))

/// THE STATEMENT PRE-PASS OF THE WHOLE-VALUE FORMS. Every emitter of
/// genBindingDispatch that renders a part of its value through exprToCpp names
/// the arrays that part reads, so a deferred map read there by position (`[d(0,
/// 1), d(1, 0)]`, `P { x = g(0) }`, `sort(d(1), k)`, `0..e(1)`, a fold's seed)
/// must be stored before the statement (formalism 10.2: a positional read forces
/// the map where the statement executes it). The scalar path
/// (genScalarExprBinding) always ran that pre-pass; each whole-value arm ran its
/// own or none, and the map reached the C++ undeclared (BL9002). It runs HERE,
/// once, for every such form (startReadsOf lists them), before the form's own
/// emitter:
///   1. an ARRAY member of a literal that is a computation with no name of its
///      own is evaluated into a temporary (materializeLiteralMembers);
///   2. a named `m |> compute` in a by-name slot (`[e |> compute, a]`) is
///      evaluated into a temporary (hoistNamedComputeSlots);
///   3. every other deferred map the form reads by name is forced under its own
///      name (it prints).
/// A form that orders its own evaluation (a tuple, a call, an `if`, a let chain,
/// a loop, a fused fold) is not listed and forces its reads where it always did.
/// Nothing deferred in scope: only a literal's unnamed maps are evaluated.
and forceStatementStart (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) : string list * CodeGenContext * IRBinding =
    let name = bindingCppName binding
    let (memberCode, ctx, value) = materializeLiteralMembers ctx builder name binding.Value
    if Map.isEmpty ctx.DeferredComputations then (memberCode, ctx, { binding with Value = value }) else
    match startReadsOf ctx value with
    | None -> ([], ctx, binding)
    | Some _ ->
        let reads (c: CodeGenContext) (v: IRExpr) = startReadsOf c v |> Option.defaultValue []
        let (hoistCode, ctx, value) =
            match hoistNamedComputeSlots ctx builder name (forcedAliasClosure ctx (reads ctx value)) value with
            | Ok None -> ([], ctx, value)
            | Ok (Some (code, ctxH, value')) -> (code, ctxH, value')
            | Error why -> (codegenError ctx (indentStr ctx) why, ctx, value)
        let (forceCode, ctx) = forceDeferredBindingIds ctx builder ($"{name}__def") (reads ctx value)
        (memberCode @ hoistCode @ forceCode, ctx, { binding with Value = value })

/// The deferred maps the statement `value` reads by name, for the forms whose
/// reads genBinding forces at the statement's start (forceStatementStart). None:
/// the form's own emitter forces its reads -- safe because the forms left out
/// (scalars, tuples, calls, `if`s, let chains, assignments, loops,
/// computations, fused folds) each run a pre-pass of their own.
and startReadsOf (ctx: CodeGenContext) (value: IRExpr) : IRId list option =
    match value with
    // a fold's kernel captures are its own emitter's (genReduceBinding)
    | IRReduce (arr, _, init) ->
        Some (arr :: Option.toList init |> List.collect (collectDeferredPositionalReads ctx) |> List.distinct)
    | IRArrayLit _ | IRStructLit _ | IRConstraintCheck _ | IRRange _ | IRProdSum _
    | IRMask _ | IRFiltered _ | IRSort _ | IRUnique _ | IRIntersect _ | IRUnion _
    | IRGroupKeys _ | IRGroupBy _ | IRUngroupGrid _ | IRUngroup _ | IRUngroupRows _
    | IRTranspose _ | IRDecompact _ | IRStack _ | IRJoin _ | IRSubset _ | IRArrayNegate _ | IRArrayConjugate _
    | IRGram _ | IRGramApply _ | IRMatmul _ | IREigh _ | IRSolve _ | IRLu _ | IRLuSolve _ ->
        Some (collectDeferredPositionalReads ctx value)
    | _ -> None

/// THE ARRAY MEMBERS OF A LITERAL that are computations with no name of their own
/// to be stored under: `[L <@> k |> compute, a]`, `P { v = L <@> k }`. Each is
/// evaluated into a temporary the literal reads. A named `e |> compute` is a
/// by-name slot's (hoistNamedComputeSlots). A BARE deferred name (`[e, a]`, `P {
/// v = e }`) is an eager use of `e`, forced under its own name
/// (collectDeferredPositionalReads), except inside a tuple member, which
/// evaluates a copy as every tuple does.
and materializeLiteralMembers (ctx: CodeGenContext) (builder: IRBuilder) (name: string) (value: IRExpr) : string list * CodeGenContext * IRExpr =
    let mutable accCtx = ctx
    let mutable k = 0
    let code = System.Collections.Generic.List<string>()
    let bindTemp (c: IRExpr) (ty: IRType) =
        let tmp : IRBinding =
            { Id = builder.FreshId(); Name = $"{name}__row{k}"; Type = ty; Value = IRCompute c; IsConst = true; IsMutable = false }
        k <- k + 1
        let (lines, ctx') = genBinding accCtx tmp builder
        code.AddRange lines
        accCtx <- ctx'
        IRVar (tmp.Id, ty)
    // WALKER: spine -- follows literal nesting (array, struct, tuple); default = the member judgment, safe because any other member renders its own reads by name and startReadsOf forces those
    let rec go (inTuple: bool) (e: IRExpr) =
        match e with
        | IRArrayLit (es, ty) -> IRArrayLit (List.map (go inTuple) es, ty)
        | IRStructLit (n, fields) -> IRStructLit (n, fields |> List.map (fun (f, x) -> (f, go inTuple x)))
        | IRTuple es -> IRTuple (List.map (go true) es)
        | IRVar _ | IRCompute (IRVar _) when not inTuple -> e
        | leaf ->
            match explicitComputeTupleMember accCtx leaf with
            | Some c -> bindTemp c (computedMemberType accCtx c)
            | None when bareDeferredTupleMember accCtx leaf -> bindTemp leaf (computedMemberType accCtx leaf)
            | None -> leaf
    match value with
    | IRArrayLit _ | IRStructLit _ ->
        let value' = go false value
        if k = 0 then ([], ctx, value) else (List.ofSeq code, accCtx, value')
    | _ -> ([], ctx, value)

// WALKER: evaluator -- emits a binding by its value's form; default = recordUnhandledIRNode + codegenError (a coded refusal), safe because an unlisted form is never emitted as something it is not
and genBindingDispatch (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) : string list * CodeGenContext =
    let ind = indentStr ctx
    let name = bindingCppName binding

    let replayPlans = (recReplayPlansCell ()).Value
    match binding.Value with
    // PRINT REPLAY (rec-print-replay v1, planRecPrintReplays): an admitted
    // trajectory and its snapshot bindings emit nothing here -- the sweep at
    // the replay binding's slot fills the snapshots, x prints by replaying it.
    | _ when replayPlans |> List.exists (fun p -> p.TargetId = binding.Id) ->
        ([ $"{ind}// {name}: never stored -- its ring sweep replays it at its print (rec-print-replay v1)" ],
         addVarName binding.Id name ctx)
    | _ when replayPlans |> List.exists (fun p -> p.Snapshots |> List.exists (fun (_, s, _) -> s = binding.Id)) ->
        ([ $"{ind}// {name}: filled by its trajectory's ring sweep (rec-print-replay v1)" ],
         addVarName binding.Id name ctx)
    | _ when replayPlans |> List.exists (fun p -> p.ReplayId = binding.Id) ->
        genRecReplaySweep ctx binding builder (replayPlans |> List.find (fun p -> p.ReplayId = binding.Id))
    | _ when IR.isRecReplayBinding binding ->
        ([ $"{ind}// {name}: print replay declined -- the trajectory is stored in full (blade plan: rec-print-replay)" ],
         addVarName binding.Id name ctx)
    | IRReplayRow (_, row) ->
        (genReplayRowStmt ctx row, addVarName binding.Id name ctx)
    | IRBeginPoolScope call ->
        ([ $"{ind}// A01: begin inline pool scope: {call}" ], addVarName binding.Id name ctx)
    | IRReleasePools (_, pools, call) ->
        (releaseInlinePools ind ctx.VarNames pools call, addVarName binding.Id name ctx)
    | _ when Map.containsKey binding.Id ctx.ProviderReads ->
        genProviderReadBinding ctx binding builder
    | _ when Map.containsKey binding.Id ctx.ProviderWrites ->
        genProviderWriteBinding ctx binding builder
    // provider-sink-stream v1 (Blade.Optimize.planProviderSinkStream, D1 / gap
    // G91): a map whose only consumer is one Zarr write is never stored -- the
    // write produces it block by block. Renderability is re-checked HERE (the
    // write site streams only a plan taken at this site), so a decline keeps
    // the ordinary emission of both bindings.
    | IRCompute (IRApplyCombinator _) | IRApplyCombinator _
        when (Blade.Optimize.SinkStreamTable.tryProducer binding.Id).IsSome ->
        genSinkStreamProducerBinding ctx binding builder ind name
    // join-aggregate v1 (Blade.OptimizeJoinAgg, round 4 wave 4 D2): a fold of
    // an unstored equijoin walks its probe here.
    // (a fold over a SELECTION -- `compound(J, mask(J, p))`, H1 / ST15 -- is
    // planned on J too: its operand is the selection, its join is the plan's)
    | IRReduce (IRVar _, kernel, seed)
        when (match Blade.OptimizeJoinAgg.JoinAggTable.tryFold binding.Id with
              | Some p -> Blade.Optimize.EquiJoinTable.tryCompound p.JoinId |> Option.exists _.EmittedCpp.Value
              | None -> false) ->
        let p = (Blade.OptimizeJoinAgg.JoinAggTable.tryFold binding.Id).Value
        genJoinAggFold ctx binding p p.JoinId kernel seed
    // stream-group-aggregate v1 (Blade.OptimizeStreamGroup, H2 / ST08): a
    // per-group fold of an unstored streamed grouping adopts its state array
    | _ when (match Blade.OptimizeStreamGroup.StreamGroupAggTable.tryFold binding.Id with
              | Some (p, _) -> Blade.OptimizeStreamGroup.StreamGroupAggTable.emitted p.GroupById
              | None -> false) ->
        genStreamGroupAggFoldBinding ctx binding
    // ... and the selection's mask and compound are never built
    | _ when (match Blade.OptimizeJoinAgg.JoinAggTable.elidedBy binding.Id with
              | Some p -> Blade.Optimize.EquiJoinTable.tryCompound p.JoinId |> Option.exists _.EmittedCpp.Value
              | None -> false) ->
        let p = (Blade.OptimizeJoinAgg.JoinAggTable.elidedBy binding.Id).Value
        let name = bindingCppName binding
        recordCodegenDecision "join-aggregate" name Blade.Effects.Applied
            [ $"c++ lane: `{name}` (a mask over `{p.JoinName}` or the compound over it) is never built; the folds over it walk the probe" ]
        ([ $"{indentStr ctx}// join-aggregate v1 (ST15): `{name}` is not built -- the folds over the selection walk `{p.JoinName}`'s probe" ],
         addVarName binding.Id name ctx)
    // assembly-dest v1 (Blade.Optimize.planAssemblyDest, F2 / PM26): a
    // private cellwise map whose only observer is a transpose / stack / join is
    // never stored -- the assembly computes each cell into its destination.
    // Renderability is re-checked HERE (the assembly fuses only a plan taken at
    // this site), so a decline keeps the ordinary emission of both bindings.
    | IRCompute (IRApplyCombinator _) | IRApplyCombinator _
        when (Blade.Optimize.AssemblyDestTable.tryProducer binding.Id).IsSome ->
        genAssemblyDestProducerBinding ctx binding builder ind name
    | _ when Map.containsKey binding.Id ctx.RandomInits ->
        match ctx.RandomInits[binding.Id] with
        | RandGen _ -> genRandGenBinding ctx binding builder
        | FillModulus _ -> genRandomInitBinding ctx binding builder
    | _ when Map.containsKey binding.Id ctx.CompoundInits ->
        genCompoundInitBinding ctx binding builder
    | _ when Map.containsKey binding.Id ctx.SparseInits ->
        genSparseInitBinding ctx binding builder
    // Compaction fusion (Blade.Optimize.planCompactionFusion, B4a): the lifted
    // `y * y` whose one reader is a planned fold is never materialized -- the
    // fold (renderCompactionFold) reads `y`'s compact buffer itself.
    | IRCompute (IRApplyCombinator _) when (Blade.Optimize.CompactionTable.tryFoldMap binding.Id).IsSome ->
        let plan = (Blade.Optimize.CompactionTable.tryFoldMap binding.Id).Value
        ([ $"{ind}// {name}: `{plan.CompoundName} * {plan.CompoundName}` is folded straight over `{plan.CompoundName}`'s compact buffer by `{plan.HostName}` (compaction fusion) -- no square pool" ],
         addVarName binding.Id name ctx)
    | IRMask (arrExpr, predExpr) ->
        genMaskBinding ctx binding builder arrExpr predExpr
    // (the module's own are recorded beside it, above; this one is a function's: decision D2.5)
    | IRFiltered (source, selector, ty) ->
        (match filteredBuild ty selector with
         | BuildsCompound ty ->
             genCompoundInitBinding { ctx with CompoundInits = Map.add binding.Id (source, selector) ctx.CompoundInits } { binding with Type = ty } builder
         | BuildsSparse ty ->
             genSparseInitBinding { ctx with SparseInits = Map.add binding.Id source ctx.SparseInits } { binding with Type = ty } builder)
    | IRIntersect (aExpr, bExpr) ->
        genIntersectBinding ctx binding builder aExpr bExpr
    | IRUnion (aExpr, bExpr) ->
        genUnionBinding ctx binding builder aExpr bExpr
    | IRUnique arrExpr ->
        genUniqueBinding ctx binding builder arrExpr
    | IRRange _ ->
        genRangeBinding ctx binding
    | IRGroupKeys keys ->
        genGroupKeysBinding ctx binding builder keys
    | IRSegments (offsets, _) ->
        genSegmentsBinding ctx binding offsets
    | IRSegmentsGrid bounds ->
        genSegmentsGridBinding ctx binding bounds
    | IRUngroupGrid (g, srcs, bounds) ->
        genUngroupGridBinding ctx binding g srcs bounds
    | IRUngroup (g, src) ->
        genUngroupBinding ctx binding builder g src
    | IRUngroupRows (rows, offsets, src) ->
        genUngroupRowsBinding ctx binding rows offsets src
    | IRGroupBy (vals, gk) ->
        let (code, ctx') = genGroupByBinding ctx binding builder vals gk
        // Every arm registers name -> grouping in GroupedArrays; the printer
        // needs the same fact by binding id (groupedBindingsCell).
        let name = bindingCppName binding
        (match Map.tryFind name ctx'.GroupedArrays with
         | Some gkName -> noteGroupedBinding binding.Id name gkName
         | None -> ())
        (code, ctx')
    | IRGroupBucket gk ->
        genGroupBucketBinding ctx binding builder gk
    | IRGroupSizes gk ->
        genGroupSizesBinding ctx binding builder gk
    | IRSort (arrExpr, keyExpr) ->
        genSortBinding ctx binding builder arrExpr keyExpr
    | IRTranspose (arrExpr, d1, d2) ->
        genTransposeBinding ctx binding builder arrExpr d1 d2
    | IRStack arrs ->
        genStackJoinBinding ctx binding builder arrs None
    | IRJoin (arrs, dim) ->
        genStackJoinBinding ctx binding builder arrs (Some dim)
    | IRSubset (arrExpr, dim, lo, hi) ->
        genSubsetBinding ctx binding builder arrExpr dim lo hi
    | IRDecompact (arrExpr, d) ->
        genDecompactBinding ctx binding builder arrExpr d
    | IRArrayNegate arrExpr | IRArrayConjugate arrExpr ->
        genArrayNegateConjugateBinding ctx binding builder arrExpr
    | IRGram (_, _, _) ->
        genGramBinding ctx binding builder
    | IRGramApply (_, _, _) ->
        genGramApplyBinding ctx binding builder
    | IRMatmul (_, _) ->
        genMatmulBinding ctx binding builder
    | IREigh _ ->
        genEighBinding ctx binding builder
    | IRSolve (_, _) ->
        genSolveBinding ctx binding builder
    | IRLu _ ->
        genLuBinding ctx binding builder
    | IRLuSolve _ ->
        genLuSolveBinding ctx binding builder
    | IRReduce (arrExpr, kernelExpr, initExpr) when isDeferredWrapperOperand ctx arrExpr ->
        // A named deferred choice / fallback as the fold operand (gap G48):
        // genReduceBinding spells it by name, so materialize it first.
        let (forceCode, ctx, arrExpr') = forceDeferredArrayInput ctx builder ($"{bindingCppName binding}__arr") arrExpr
        let (code, ctx') = genReduceBinding ctx binding builder arrExpr' kernelExpr initExpr
        (forceCode @ code, ctx')
    | IRReduce (arrExpr, kernelExpr, initExpr) ->
        genReduceBinding ctx binding builder arrExpr kernelExpr initExpr
    | IRReduceCompute (compExpr, kernelExpr, seedExpr) ->
        let (code, ctx') = genReduceComputeDispatch ctx binding builder ind name compExpr kernelExpr seedExpr
        (nanDeferredFold ind name binding.Type compExpr kernelExpr seedExpr code, ctx')
    | IRProdSum _ ->
        // Scalar result; the expression renderer emits the fused-loop IIFE.
        // That IIFE subscripts every operand BY NAME; a still-deferred one was
        // materialized at the statement's start (forceStatementStart).
        let code = genScalarBinding ctx name binding.Value binding.Type
        let ctx' = addVarName binding.Id name ctx
        (code, ctx')
    | IRArrayLit (elements, arrType) ->
        let code = genArrayLiteral ctx name binding.Name (letLeavesItsFrame binding.Id) elements arrType
        let ctx' = addVarName binding.Id name ctx
        (code, ctx')
    | IRUninit _ ->
        // The let-rec buffer whose zero fill was proved dead (IR.IRUninit):
        // the extents table and the allocation, registered for freeing like
        // any materialized pool -- and no fill nest.
        let matStmts =
            match materializeInlineForm emptySubst ctx.VarNames name (lazy "") binding.Value with
            | Some (s, allocs) -> registerMaterializedAllocs allocs; s
            | None ->
                raise (Blade.Diagnostics.BladeDiagnosticException
                        (Blade.Diagnostics.Codes.iceCodegen
                            "internal: an unfilled recursive-array buffer (IRUninit) of a shape the C++ lane cannot allocate -- the desugar admits only dense, statically shaped buffers"))
        let ctx' = addVarName binding.Id name ctx
        (matStmts |> List.map (fun s -> ind + s), ctx')

    | IRApplyCombinator _ ->
        // Defer: computation not materialized until |> compute or combinator forces it
        let ctx' = addVarName binding.Id name ctx
        noteDeferredUnstored binding.Id name
        let ctx' = { ctx' with DeferredComputations = Map.add binding.Id binding.Value ctx'.DeferredComputations }
        ([$"{ind}// {name} = <deferred computation>"], ctx')

    | IRComposeApply _ ->
        // Defer: compose-apply is also a lazy computation; materialized
        // when |> compute reaches it (or a combinator forces it).
        let ctx' = addVarName binding.Id name ctx
        noteDeferredUnstored binding.Id name
        let ctx' = { ctx' with DeferredComputations = Map.add binding.Id binding.Value ctx'.DeferredComputations }
        ([$"{ind}// {name} = <deferred compose-apply>"], ctx')

    | IRParallel _ | IRFusion _ ->
        // Defer: computation combinator not materialized until |> compute
        let ctx' = addVarName binding.Id name ctx
        let ctx' = { ctx' with DeferredComputations = Map.add binding.Id binding.Value ctx'.DeferredComputations }
        ([$"{ind}// {name} = <deferred computation combinator>"], ctx')

    | IRFunctorMap _ ->
        // Defer: functor map not materialized until |> compute
        let ctx' = addVarName binding.Id name ctx
        noteDeferredUnstored binding.Id name
        let ctx' = { ctx' with DeferredComputations = Map.add binding.Id binding.Value ctx'.DeferredComputations }
        ([$"{ind}// {name} = <deferred functor map>"], ctx')

    | IRZip _ ->
        // Defer: zip is a lazy array combinator, absorbed by method_for or materialized by |> compute
        let ctx' = addVarName binding.Id name ctx
        let ctx' = { ctx' with DeferredComputations = Map.add binding.Id binding.Value ctx'.DeferredComputations }
        ([$"{ind}// {name} = <deferred zip>"], ctx')

    | IRChoice (left, right) ->
        genChoiceBinding ctx binding builder left right
    | IRFallback (left, right) ->
        genFallbackBinding ctx binding builder left right
    | IRGuard (_, body) ->
        genGuardBinding ctx binding builder body
    | IRSequence elems ->
        genSequenceBinding ctx binding builder elems
    // `|> compute` on an ALREADY-EAGER whole-array form is the identity: each
    // of these materializes a fresh pool by construction, so there is nothing
    // deferred left to force. genComputeBinding's dispatch has no arm for any
    // of them and its fall-through treats the value as a SCALAR, so they died
    // on the unsupported-node sentinel -- `let n = -A` worked while
    // `let n = -A |> compute` did not, and `decompact(S, 0) |> compute` was
    // BL7001 at module scope even though the unwrapped spelling was fine.
    // Re-dispatch on the unwrapped form, which the arms above already handle.
    //
    // The set is `isStatementShaped` MINUS the deferring family (whose whole
    // point is that `|> compute` IS the forcing site -- peeling their wrapper
    // would route them back to the emitter that defers, and the compute would
    // become a no-op) and MINUS IRGroupKeys/IRGroupBy (a `|> compute` on a
    // grouping is not a spelling the surface produces, and genComputeBinding
    // has no arm to fall back on if this guess were wrong).
    //
    // WRITTEN AS THAT SUBTRACTION, not as the 18 constructors it works out to.
    // The hand-enumerated version said the same thing in the comment and then
    // re-derived it by hand below, so the two could drift the moment a new
    // statement-shaped node was added: `isStatementShaped` would gain it and
    // this list would not, and the miss is silent (the node falls to
    // genComputeBinding's scalar fall-through and dies on the unsupported-node
    // sentinel -- exactly the BL7001 this arm was added to stop). Both
    // subtrahends are predicates in IR.fs beside `isStatementShaped` itself.
    | IRCompute (IRRange _ as inner) ->
        // `0..n |> compute`: compute IS the forcing request, and the range's
        // own binding arm is the materializer -- re-dispatch on the unwrapped
        // range. (Not statement-shaped, so the subtraction arm below never
        // catches it, and genComputeBinding's fall-through would treat it as
        // a scalar and die on the unsupported-node sentinel.)
        genBinding ctx { binding with Value = inner } builder
    | IRCompute eager when
        isStatementShaped eager && not (isDeferringForm eager) && not (isGroupTableForm eager) ->
        genBinding ctx { binding with Value = eager } builder
    // `t |> compute` of a NAMED wholly-deferred tuple (directly, through
    // aliases), and the force of one a kernel captures: a tuple is a VALUE
    // (formalism 10.2), so it is the tuple of its members, each evaluated at
    // construction, left to right, as a copy (genMemberOrderedTupleBinding);
    // the members' own bindings are not forced. It rendered
    // `std::make_tuple(g1, g2)` over names nothing declared (BL9002).
    // A force of the tuple UNDER ITS OWN NAME (forceDeferredArrayInput: a
    // kernel or closure capturing it, a whole by-name use) is not that: the
    // reader is a callable body reading `t[k]`, whose member reads would
    // force the members themselves (formalism 10.2), not a tuple value --
    // not built in the C++ lane, a coded refusal instead of the undeclared
    // names (gap rows G58 / G326).
    | IRCompute (IRVar (tid, _) as inner) when (deferredTupleMembers ctx inner).IsSome ->
        if binding.Id = tid then
            (codegenError ctx ind
                $"the deferred tuple `{name}` (a tuple of maps with no `|> compute`) is read whole by name here -- a kernel or closure capturing it, or a use of the tuple as one value -- which the C++ lane does not build (gap G326): bind the member it reads to a `let` first (`let m = {name}[k]`) and read `m`",
             addVarName binding.Id name ctx)
        else
        genBinding ctx { binding with Value = IRTuple ((deferredTupleMembers ctx inner).Value |> List.map IRCompute) } builder
    | IRCompute inner ->
        let (code, ctx') = genComputeBinding ctx binding builder inner
        // G90: a per-group row map the ragged peel emitted as a grouped value
        // reads its row lengths through its operand's grouping; register it
        // exactly as a group_by binding registers itself.
        (match tryGroupRowMap name with
         | Some gkName when not (Map.containsKey name ctx'.GroupedArrays)
                            && (match binding.Type with
                                | ArrayElem a -> a.IndexTypes |> List.exists (fun ix -> ix.IxKind = IxKGroupMember)
                                | _ -> false) ->
             noteGroupedBinding binding.Id name gkName
             Blade.Optimize.GroupRowMapTable.noteEmitted binding.Id name
             (code, { ctx' with GroupedArrays = Map.add name gkName ctx'.GroupedArrays })
         | _ -> (code, ctx'))
    | IRMethodFor _ ->
        // method_for creates a loop object - no runtime code needed
        // Just track the variable name for later use
        let ctx' = addVarName binding.Id name ctx
        ([$"{ind}// {name} = method_for(...) [loop object]"], ctx')

    | IRObjectFor _ ->
        // object_for creates a loop object - no runtime code needed.
        // Register the provenance in ObjectLoopBindings (NOT DeferredComputations)
        // so genComposeApply can chase a composed leaf `IRVar(o)` back to this
        // IRObjectFor; without it, `(o1 >>@ o2) <@> A` over let-bound objects
        // emits the object binding name as an undeclared C++ callable.
        let ctx' = addVarName binding.Id name ctx
        let ctx' = { ctx' with ObjectLoopBindings = Map.add binding.Id binding.Value ctx'.ObjectLoopBindings }
        ([$"{ind}// {name} = object_for(...) [loop object]"], ctx')

    | IRApp (IRObjectFor objInfo, args, _) ->
        // Inline application of object_for - need to expand to loop nest
        // This handles cases like: let added = A [+] B
        // Convert to an ApplyCombinator-like structure and generate
        let arrays =
            match args with
            | [IRTuple elems] -> elems
            | _ -> args
        let code = genObjectForApplication ctx name objInfo arrays builder
        let ctx' = addVarName binding.Id name ctx
        (code, ctx')

    | IRStructLit _ ->
        // Struct construction -- where-constraint guards are separate
        // IRConstraintCheck bindings synthesized by the checker.
        let code = genScalarBinding ctx name binding.Value binding.Type
        let ctx' = addVarName binding.Id name ctx
        (code, ctx')

    | IRTupleProj (parentExpr, projIdx, isFlat) ->
        genTupleProjBinding ctx binding builder parentExpr projIdx isFlat
    | IRVar (srcId, _) ->
        genVarAliasBinding ctx binding builder srcId
    | IRBind (comp, cont) ->
        genBindChainBinding ctx binding builder comp cont
    | IRIf _ | IRMatch _ when (match binding.Type with ArrayElem at -> Blade.TypeLower.isGroupedRaggedShape at.IndexTypes | _ -> false) ->
        genGroupedChoiceBinding ctx binding builder ind name
    | IRTuple _ | IRComplex _ | IRFma _ | IRRandAt _ | IRFieldAccess _ | IRLit _ | IRBinOp _ | IRUnaryOp _ | IRIf _ | IRApp _ | IRParam _ | IRMatch _
    // display.emit is a Bool-valued scalar like the rest of this group -- the
    // frame write is a side effect of evaluating it, and it lands in main()'s
    // BODY, ahead of the timing line and the print block. That position is what
    // the interpreter mirrors (Interp/Run.fs flushes its frame buffer before
    // printBindings), which is what keeps the differential gate happy.
    | IRPure _ | IRIndex _ | IRExtent _ | IRContains _ | IRDisplayEmit _
    // json_array / json_num / json_string answer a String scalar; the same
    // scalar-binding path serves them (their C++ is a single
    // blade_display::json* call).
    | IRDisplayJson _ | IRDisplayNum _ | IRDisplayStr _ ->
        genScalarExprBinding ctx binding builder

    | IRCompose _ ->
        // Function composition: uses generic lambdas (auto... args)
        let valueStr = exprToCppCtx ctx binding.Value
        let code = [$"{ind}auto {name} = {valueStr};"]
        let ctx' = addVarName binding.Id name ctx
        // a `<$>` stage that names it applies its stages in order (expandStage)
        (code, { ctx' with StageCompositions = Map.add binding.Id binding.Value ctx'.StageCompositions })

    | IRComposeObj _ ->
        // Defer: ObjectLoop composition, materialized when applied via <@>
        let ctx' = addVarName binding.Id name ctx
        let ctx' = { ctx' with DeferredComputations = Map.add binding.Id binding.Value ctx'.DeferredComputations }
        ([$"{ind}// {name} = <deferred compose_obj>"], ctx')

    | IRComposeMeth _ ->
        // Defer: computation composition, materialized when |> compute
        let ctx' = addVarName binding.Id name ctx
        let ctx' = { ctx' with DeferredComputations = Map.add binding.Id binding.Value ctx'.DeferredComputations }
        ([$"{ind}// {name} = <deferred compose_meth>"], ctx')

    | IRLet _ ->
        genLetChainBinding ctx binding builder 
    | IRAssign _ ->
        // Assignment expression: generate as statement. A deferred map READ
        // positionally in it (`x(0) = g(1)`) is forced first, at the
        // statement, as in every other binding. (A write THROUGH a deferred
        // binding is refused at lowering, BL4005, gap G60.)
        let (forceCode, ctx) = forceDeferredPositionalReads ctx builder ($"{name}__def") (outsideStatementArms ctx.VarNames binding.Value)
        let code = [$"{ind}{(exprToCppWithArms (genStatementArm ctx builder) ctx.VarNames binding.Value)};"]
        let ctx' = addVarName binding.Id name ctx
        (forceCode @ code, ctx')

    | IRConstraintCheck (cond, blCode, message, span) ->
        // Runtime constraint guard -- the loud-failure idiom (cerr + abort).
        let code =
            [ $$"""{{ind}}if (!({{(exprToCppCtx ctx cond)}})) {"""
              $"{ind}    {checkPanic blCode message span};"
              $"{ind}}}" ]
        let ctx' = addVarName binding.Id name ctx
        (code, ctx')

    | IRBreakIf cond ->
        // Early exit from the enclosing for-range (the rec-array `while`
        // guard). The per-iteration frees accumulated SO FAR must run before
        // the break -- a naive `break` skips the bottom-of-body frees and
        // leaks whatever this iteration already materialized. Peek, don't
        // pop: the frame stays live for the non-breaking path.
        let frees = peekAllocScopeFrees (ind + "    ")
        let code =
            [ $$"""{{ind}}if ({{(exprToCppCtx ctx cond)}}) {""" ]
            @ frees
            @ [ $"{ind}    break;"
                $"{ind}}}" ]
        let ctx' = addVarName binding.Id name ctx
        (code, ctx')

    | IRForRange (vid, lo, hi, body) ->
        genForRangeBinding ctx binding builder vid lo hi body
    | other ->
        let ctx' = addVarName binding.Id name ctx
        let nodeType = other.GetType().Name
        // Same classification as exprToCpp's catch-all: no arm for this shape
        // in binding position is a back-end gap, reported as a Blade error.
        recordUnhandledIRNode ($"binding position (binding '{name}')") nodeType
        (codegenError ctx ind ($"unsupported expression for binding '{name}' (IR node: {nodeType})"), ctx')

/// genBindingDispatch's producer of a planned streamed provider sink (provider-sink-stream v1).
and private genSinkStreamProducerBinding (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) (ind: string) (name: string) : string list * CodeGenContext =
    let p = (Blade.Optimize.SinkStreamTable.tryProducer binding.Id).Value
    let operandNames = p.Apply.Arrays |> List.map (exprToCpp ctx.VarNames)
    let renderable =
        ctx.Indent = 0 && not (mpiProgramOn ())
        && operandNames |> List.forall (fun s -> s <> "" && not (s.Contains "BLADE_CODEGEN_ERROR") && not (s.Contains "("))
        && (resolveCallable p.Apply.Kernel |> Option.exists (fun c -> c.Id = p.Kernel.Id))
        && p.Kernel.Captures |> List.forall (fun cp -> ctx.VarNames.ContainsKey cp.Id)
        && (p.Apply.Arrays |> List.forall (fun a ->
                match a with
                | IRVar (oid, _) -> not (Map.containsKey oid ctx.DeferredComputations)
                | _ -> false))
    if renderable then
        p.Taken.Value <- true
        ([ $"{ind}// {name}: never stored -- produced in blocks of {p.Block} cells straight into its store by the write (provider-sink-stream v1)" ],
         addVarName binding.Id name ctx)
    else
        Blade.Optimize.recordSinkStream p.ProducerName
            (Blade.Effects.Declined "c++ lane: an operand, a capture or the kernel does not render as a stored name at the producer's site; the whole-buffer write runs")
            p.Evidence
        Blade.Optimize.SinkStreamTable.remove binding.Id
        genBindingDispatch ctx binding builder

/// genBindingDispatch's per-group fold of an unstored streamed grouping (stream-group-aggregate v1).
and private genStreamGroupAggFoldBinding (ctx: CodeGenContext) (binding: IRBinding) : string list * CodeGenContext =
    let (p, f) = (Blade.OptimizeStreamGroup.StreamGroupAggTable.tryFold binding.Id).Value
    let name = bindingCppName binding
    let ind = indentStr ctx
    // round 4 wave 7 (lane c, Codex f357ff95): the grouping's EMITTED name
    // (an imported module's binding is qualified after the plan: `Data__g`)
    let g = match Map.tryFind p.GroupById ctx.VarNames with Some n -> n | None -> sanitizeCppName p.GroupByName
    let elemStr = match binding.Type with ArrayElem a -> elemTypeToCpp a.ElemType | t -> irTypeToCpp t
    recordCodegenDecision "stream-group-aggregate" name Blade.Effects.Applied
        [ $"c++ lane: `{name}` adopts its per-group states from `{g}`'s windowed pass" ]
    // G188: the adopted state (`new T[ngroups + 1]`) and the extents table
    // are this binding's own storage -- registered like every array it
    // owns (a live frame frees both once at its exit; main's top level
    // records them in its ledger, as every module binding)
    registerMaterializedAllocs [ MatRawData (name, Some ($"{name}_extents")) ]
    ([ $"{ind}// stream-group-aggregate v1: `{name}` adopts the per-group states of `{g}`'s windowed pass"
       $"{ind}size_t* {name}_extents = new size_t[1]{{ {g}__sga_n }};"
       $$"""{{ind}}Array<{{elemStr}}, 1> {{name}} = { __sga{{f.Id}}_state, {{name}}_extents };""" ],
     addVarName binding.Id name ctx)

/// genBindingDispatch's producer of a planned assembly destination fill (assembly-dest v1).
and private genAssemblyDestProducerBinding (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) (ind: string) (name: string) : string list * CodeGenContext =
    let p = (Blade.Optimize.AssemblyDestTable.tryProducer binding.Id).Value
    let operandNames = p.Operands |> List.map (exprToCpp ctx.VarNames)
    let renderable =
        ctx.Indent = 0 && not (mpiProgramOn ())
        && operandNames |> List.forall (fun s -> s <> "" && not (s.Contains "BLADE_CODEGEN_ERROR") && not (s.Contains "("))
        && p.Kernel.Captures |> List.forall (fun cp -> ctx.VarNames.ContainsKey cp.Id)
        && (p.Operands |> List.forall (fun a ->
                match a with
                | IRVar (oid, _) -> not (Map.containsKey oid ctx.DeferredComputations)
                | _ -> false))
    if renderable then
        p.Taken.Value <- true
        ([ $"{ind}// {name}: never stored -- computed cell by cell into `{p.AssemblyName}`'s destination (assembly-dest v1)" ],
         addVarName binding.Id name ctx)
    else
        Blade.Optimize.recordAssemblyDest p.ProducerName
            (Blade.Effects.Declined "c++ lane: an operand or a capture does not render as a stored name at the producer's site; the temporary is stored")
            p.Evidence
        Blade.Optimize.AssemblyDestTable.remove binding.Id
        genBindingDispatch ctx binding builder

/// A FOLD WHOSE CELLS ARE TESTED FOR A NaN (BLADE_NAN_POISON), without a branch out of
/// its loop. The fold runs once without stopping; if it met a NaN, the statement runs
/// again as written, and that run stops at the first NaN cell in its own order.
///   * A kernel that hands a NaN on ((+), (*)): the accumulator tells, and the loop
///     holds no trace of the tests. It is a NaN too where the fold made one itself
///     (inf - inf); then the second run ends as the first did, and the value goes on.
///   * Any other: the tests set a flag. Not in a threaded fold, whose threads would
///     share it: that one keeps the stop in its loop.
/// Only where nothing else in the statement can stop or write.
and private nanDeferredFold (ind: string) (name: string) (ty: IRType) (comp: IRExpr) (kernel: IRExpr) (seed: IRExpr) (code: string list) : string list =
    let test = "blade_rt::nan_test("
    let text = String.concat "\n" code
    if not (text.Contains test) then code else
    let scalar = match scalarElemOf ty with Some (ETFloat64 | ETFloat32 | ETComplex128 | ETComplex64) -> true | _ -> false
    let mapKernel = match comp with IRApplyCombinator info -> resolveCallable info.Kernel | _ -> None
    let onlyTests =
        text.Replace(test, "").Replace("blade_rt::panic(", "").Contains "blade_rt::" |> not
        && not (exprMayWrite comp || exprMayWrite kernel || exprMayWrite seed)
    let firstStop = nanStopOf text |> Option.defaultValue ""
    let verdict, code =
        match mapKernel, resolveCallable kernel with
        | _ when not (Blade.OptimizeGates.checkReplayEnabled ()) -> Error "disabled by BLADE_CHECK_REPLAY", code
        | Some m, Some f when scalar && onlyTests && Blade.NanPoison.foldCarriesNan f && Blade.NanPoison.testsReachValue m.Body ->
            let quiet = code |> List.map (fun l -> l.Replace (test, "blade_quiet::nan_seen_later("))
            Ok "the accumulator carries a NaN of any cell: tested once behind the loop, and the fold runs again as written if it is one",
            quiet @ [ $"{ind}if (BLADE_UNLIKELY(blade_rt::is_nan({name}))) {{ // the first NaN cell, if the cells hold one"; ] @ code @ [ $"{ind}}}" ]
        | Some _, Some _ when scalar && onlyTests && not (text.Contains "BLADE_OMP_PARALLEL" || text.Contains "omp parallel") ->
            let flag = $"__nf_{name}"
            let quiet = code |> List.map (fun l -> l.Replace (test, $"blade_quiet::nan_test({flag}, "))
            Ok "the tests set a flag, read once behind the loop, and the fold runs again as written if it is set",
            [ $"{ind}int64_t {flag} = 0;" ] @ quiet @ [ $"{ind}if (BLADE_UNLIKELY({flag} != 0)) {{ // the first NaN cell" ] @ code
            // (g++ may round a cell of the second run another way, so that it meets no NaN; the first run's value was decided by one)
            @ [ $"{ind}{firstStop}"; $"{ind}}}" ]
        | _ -> Error "the fold is threaded, is no single map, or may stop or write in another way: the tests stop in its loop", code
    if Blade.Effects.Decisions.active () then
        Blade.Effects.Decisions.record
            { Rule = "nan-deferred"; Version = 1; Span = Blade.Ast.noSpan; Subject = name
              Outcome = (match verdict with Ok _ -> Blade.Effects.Applied | Error why -> Blade.Effects.Declined why)
              Evidence = (match verdict with Ok ev -> [ ev ] | Error _ -> []) }
    code

/// genBindingDispatch's fused reduction terminal: the plans that take the fold over first, then
/// genReduceComputeBinding.
and private genReduceComputeDispatch (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) (ind: string) (_name: string) (compExpr: IRExpr) (kernelExpr: IRExpr) (seedExpr: IRExpr) : string list * CodeGenContext =
    // Hot-row fold scheduling (Blade.Optimize.planHotRowFolds): when the
    // producer's nest ran this fold's row map behind each produced row,
    // the row sums sit in a materialized rank-1 array and this binding is
    // the OUTER combine over them -- the same values, folded in the same
    // order from the same seed, through the ordinary materialized-array
    // fold emitter (which applies this build's fold-form policy to it).
    // A producer whose nest did not admit the epilogue published
    // nothing, and the two-pass form below is unchanged.
    //
    // A7c (round 3, gap G69): a JOIN whose legs rode a rank-1 producer's
    // flat sweep (CodeGenCuda.attachEpilogueLegs published them): the
    // tuple is bound HERE, at the join's own statement, from the legs'
    // finished strict chains -- or, for a licensed leg, from its own
    // seed (evaluated here, as the joined pass did) combined with the
    // lane partial through the leg's wrapper. The same leaf names and
    // tuple as genReduceJoinCore, so the projections are unchanged.
    // A GUARDED fold (design-finding note 4) whose producer carried it tests
    // the extents at its own statement, ahead of the published values (gap
    // G602): what it folds is stored by then, so its nest's bounds are read
    // from the operands themselves. Where they cannot be read the publication
    // is set aside and the fold runs its own pass, which tests after it.
    let carriedTest =
        if reduceSeedIsGuarded seedExpr then reduceNonEmptyTest ctx builder ind compExpr else Ok []
    let setAside = Result.isError carriedTest
    let carriedTest = Result.defaultValue [] carriedTest
    if setAside then
        (match Blade.Optimize.EpilogueLegTable.tryJoin binding.Id with
         | Some lp -> lp.EmittedCpp.Value <- None
         | None -> ())
        (match Blade.Optimize.HotRowTable.tryConsumer binding.Id with
         | Some plan -> plan.EmittedCpp.Value <- None
         | None -> ())
    let legPlan = if setAside then None else Blade.Optimize.EpilogueLegTable.tryJoin binding.Id
    match legPlan, kernelExpr, seedExpr with
    | Some lp, IRTuple ks, IRTuple ss when lp.EmittedCpp.Value.IsSome && ks.Length = lp.Legs.Length && ss.Length = lp.Legs.Length ->
        let published = lp.EmittedCpp.Value.Value
        lp.EmittedCpp.Value <- None
        let name = bindingCppName binding
        let leafNames = lp.Legs |> List.map (fun l -> $"{name}_{l.Slot}")
        let lines =
            List.zip3 lp.Legs published (List.zip ks ss)
            |> List.collect (fun (l, (src, isPart), (k, s)) ->
                let cb =
                    match resolveCallable k with
                    | Some cb when cb.Params.Length = 2 -> cb
                    | _ ->
                        raise (Blade.Diagnostics.BladeDiagnosticException
                                (Blade.Diagnostics.Codes.iceCodegen "internal: an epilogue-leg join whose leg kernel no longer resolves"))
                let elemStr = match cb.RetType with IRTScalar et -> primTypeToCpp et | t -> irTypeToCpp t
                let leaf = $"{name}_{l.Slot}"
                if isPart then
                    let (wrapperCode, wname) = genCallableWrapper ctx.VarNames $"{name}_j{l.Slot}" cb
                    (wrapperCode |> List.map (fun x -> ind + x))
                    @ [ $"{ind}{elemStr} {leaf} = {exprToCppCtx ctx s};"
                        $"{ind}{leaf} = {wname}({leaf}, {src});   // A7c: leg {l.Name}'s lane partial, fed inside `{lp.ProducerName}`'s producer loop" ]
                else
                    [ $"{ind}{elemStr} {leaf} = {src};   // A7c: leg {l.Name}'s strict chain ran inside `{lp.ProducerName}`'s producer loop" ])
        recordFoldForm name $"producer-input legs ({lp.Legs.Length}) carried by `{lp.ProducerName}`'s producer loop (epilogue legs)" $"reduction join of {lp.Legs.Length} legs (riding the producer's sweep)"
        let tupleLine = $"""{ind}auto {name} = std::make_tuple({(leafNames |> String.concat ", ")});"""
        let ctx' = addVarName binding.Id name ctx
        let ctxOut = { ctx' with TupleChildren = Map.add name leafNames ctx'.TupleChildren }
        (carriedTest @ lines @ [ tupleLine ], ctxOut)
    | _ ->
    (match legPlan with
     | Some lp when not lp.DecidedCpp.Value ->
        lp.DecidedCpp.Value <- true
        Blade.Optimize.recordEpilogueLegs lp.Subject
            (Blade.Effects.Declined "C++ lane: the producer's sweep did not carry the legs (its cell epilogue was not placed in this build: a declined epilogue, a non-flat or dispatched nest, or a flat-path gate)")
            ([ $"""legs {(lp.Legs |> List.map (fun l -> l.Name) |> String.concat ", ")} keep their joined pass""" ]
             @ (match lp.InlinedCall with
                | Some call -> [ $"{call} stays inlined (planned for these legs under the OPT-IN BLADE_EPILOGUE_LEGS=1 arm, whose lifetime audit is incomplete, G69); its pools are still released once at the call's return-boundary event (IRReleasePools)" ]
                | None -> []))
     | _ -> ())
    match (if setAside then None else Blade.Optimize.HotRowTable.tryConsumer binding.Id) with
    // B1 (round-2 cell epilogues): the producer's flat sweep already fed
    // this fold (CodeGenLoopNest.tryGenFlatEpilogueNest published the
    // form). What remains is the CONSUMER's own part, at the consumer's
    // own site: the seed (evaluated HERE, as before -- a P1 partial is
    // seed-independent) and the combine through the fold's wrapper,
    //   lanes   seed, then F(acc, partial)               (OLD serial K-lane arm)
    //   chunks  seed, then F(acc, part[t]) for each non-empty chunk in
    //           thread order, then the partial arrays freed (OLD Path B)
    //   chain   the accumulator the chain carried (P2: the seed is a
    //           literal the producer evaluated; same chain, same order)
    | Some plan when (match plan.Form with Blade.Optimize.HotRowForm.ChunkFold -> true | _ -> false)
                     && plan.EmittedCpp.Value.IsSome ->
        let published = plan.EmittedCpp.Value.Value
        // One consumption per publication: a re-emission of the producer
        // publishes again; a stale tag must never reach a later emission.
        plan.EmittedCpp.Value <- None
        let tag = published.Substring(published.IndexOf ':' + 1)
        let formKey = published.Substring(0, published.IndexOf ':')
        let name = bindingCppName binding
        match resolveCallable kernelExpr with
        | Some callable when callable.Params.Length = 2 ->
            let elemStr =
                match callable.RetType with
                | IRTScalar et -> primTypeToCpp et
                | t -> irTypeToCpp t
            let part = $"__cep_part_{tag}"
            let code =
                match formKey with
                | "chain" ->
                    recordFoldForm name "serial (repro or unlicensed) chain interleaved into the producer's sweep (cell epilogue)" "reduce over a deferred computation (rank-1 producer epilogue)"
                    [ $"{ind}// cell epilogue: `{name}`'s ordered chain ran inside `{plan.ProducerName}`'s sweep, one step per cell behind its store (Blade.Optimize.planHotRowFolds, rank-1 arm)"
                      $"{ind}{elemStr} {name} = __cep_acc_{tag};" ]
                | _ ->
                    let (wrapperCode, wname) = genCallableWrapper ctx.VarNames name callable
                    let seedStr = exprToCppCtx ctx seedExpr
                    let decl = (wrapperCode |> List.map (fun s -> ind + s)) @ [ $"{ind}{elemStr} {name} = {seedStr};" ]
                    let kind = match plan.CellChain with Some Blade.Optimize.CellTerm.Square -> VecSq | _ -> VecSum
                    let label = if formKey.StartsWith "walk" then "simd-reduction in the shared halo walk" else foldVecLabel kind (foldVecLanes kind)
                    if formKey = "chunks" || formKey = "walkchunks" then
                        recordFoldForm name $"threaded(Path B chunks, {label} per chunk, fed behind the producer's stores)" "reduce over a deferred computation (rank-1 producer epilogue)"
                        decl
                        @ [ $"{ind}// cell epilogue: each Path B chunk's lane-tree partial was fed behind `{plan.ProducerName}`'s stores by the thread that produced it; combined here in thread order, seed first, empty chunks skipped"
                            $"{ind}for (int __rt = 0; __rt < __cep_T_{tag}; __rt++) if (__cep_had_{tag}[__rt]) {name} = {wname}({name}, {part}[__rt]);"
                            $"{ind}delete[] {part}; delete[] __cep_had_{tag};" ]
                    else
                        recordFoldForm name $"{label} stream fed behind the producer's stores (cell epilogue)" "reduce over a deferred computation (rank-1 producer epilogue)"
                        decl
                        @ [ $"{ind}// cell epilogue: the lane-tree partial was fed behind `{plan.ProducerName}`'s stores; the seed and the combine stay here"
                            $"{ind}{name} = {wname}({name}, {part});" ]
            (carriedTest @ code, addVarName binding.Id name ctx)
        | _ ->
            // Unreachable (buildFlatEpilogue resolved the same kernel);
            // loud rather than a silent two-pass over consumed partials.
            raise (Blade.Diagnostics.BladeDiagnosticException
                    (Blade.Diagnostics.Codes.iceCodegen "internal: a cell-epilogue consumer whose fold kernel no longer resolves"))
    | Some plan when (match plan.Form with Blade.Optimize.HotRowForm.RowFold -> true | _ -> false)
                     && plan.EmittedCpp.Value.IsSome ->
        let rsName = plan.EmittedCpp.Value.Value
        // This publication belongs to this producer/consumer emission.
        // A later shape specialization may take the flat producer path,
        // which creates no row-sum buffer and must use its ordinary fold.
        plan.EmittedCpp.Value <- None
        // Shape clones share the plan's let ids, so RowSumType may carry
        // a sibling clone's static row count. The published buffer owns
        // this emission's extent; fold its actual rows, not that metadata.
        let rsType =
            match plan.RowSumType with
            | ArrayElem at ->
                mkArrayLike { at with IndexTypes = at.IndexTypes |> List.map (fun ix -> { ix with Extent = IRParam ("?", 0, IRTNat None) }) }
            | ty -> ty
        let rsVar = IRVar (plan.RowSumId, rsType)
        let ctxR = { ctx with VarNames = Map.add plan.RowSumId rsName ctx.VarNames }
        let note =
            [ $"{ind}// hot-row fold: the row values of `{plan.ProducerName}`'s row map were computed behind each produced row into {rsName} (Blade.Optimize.planHotRowFolds); this is the outer combine over them, same order, same seed" ]
        let (code, ctx') = genReduceBinding ctxR binding builder rsVar kernelExpr (Some seedExpr)
        (carriedTest @ note @ code, ctx')
    | _ ->
    genReduceComputeBinding ctx binding builder compExpr kernelExpr seedExpr

// Module Generation

/// Generate a function body as a list of C++ statements.
/// Unrolls IRLet chains into sequential variable declarations with a final return.

// WALKER: evaluator -- orders tuple / if / call members, then forces positional reads; default = genScalarBinding of the whole value (the general emitter), correct for every remaining scalar form
and genScalarExprBinding (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) : string list * CodeGenContext =
    match binding.Value with
    // A tuple VALUE holding an array that is still a computation (round-3
    // W1-3) -- `(h |> compute, y |> compute)` returned from a block. Routed
    // BEFORE the whole-expression positional-read pre-pass below: that pass
    // would force a LATER member's producer ahead of an EARLIER member's
    // compute. genMemberOrderedTupleBinding evaluates the members left to
    // right instead (the order a writing member needs, R1 (e); which of two
    // failing members is reported is not specified, decision 6, and this
    // ordered path stays: the lead's L4).
    | IRTuple elems when not (isWhollyDeferredTuple ctx elems)
                         && (tupleNeedsMemberOrder ctx binding.Value || tupleHoldsArrayGuard binding.Value) ->
        genMemberOrderedTupleBinding ctx binding builder
    // An `if` whose branch is such a tuple, or an explicit compute of an
    // unforced array (gap G59): the taken branch is evaluated, member by
    // member, inside its own arm -- never both branches' producers ahead of
    // the condition.
    | IRIf _ when ifNeedsMemberOrder ctx binding.Value ->
        genMemberOrderedIfBinding ctx binding builder
    // An `if` at main's top level with an array guard, or a `<$>` stage over an
    // array (gap G590), inside an arm (`if p then tot(guard(q, a)) else 0.0`,
    // gap G331): the lift bound it to a let INSIDE the arm (an untaken arm
    // evaluates nothing), and a C++ conditional expression has no room for the
    // array it is computed into, so each arm is emitted in its own branch, as an
    // array-valued arm is.
    // (In a function body the return arm of genFuncBodyScoped does this.)
    | IRIf (_, t, f) when (currentAllocScope ()).IsNone
                          && (match stripUnits binding.Type with IRTScalar ETUnit | IRTUnit -> false | IRTScalar _ | ArrayElem _ | IRTTuple _ -> true | _ -> false)
                          && (IRLift.armNeedsStatements t || IRLift.armNeedsStatements f
                              // an ARRAY arm that is a block: its lets are statements (gap G1060)
                              || ((match stripUnits binding.Type with ArrayElem _ -> true | _ -> false) && (armIsBlock t || armIsBlock f))) ->
        genMemberOrderedIfBinding ctx binding builder
    // A call whose argument is an explicit compute of an unforced array,
    // `f(m1 |> compute, 2.0)` (gap G57): the arguments are evaluated left to
    // right into temporaries before the call.
    | IRApp (_, args, _) when args |> List.exists (fun a -> (explicitComputeTupleMember ctx a).IsSome) ->
        genOrderedCallBinding ctx binding builder
    // An ORDINARY call two or more of whose arguments may fail (gap G79, the
    // call twin of G62's tuple rule): C++17 leaves argument evaluation order
    // unspecified (g++ evaluates right to left), so the LAST failing argument
    // would report first where the interpreter and the llvm lane report the
    // first. The same ordered path binds every evaluating argument at its own
    // position. A call with at most one argument that may fail keeps its
    // single-expression emission, byte for byte.
    | IRApp (_, args, _) when callNeedsArgumentOrder ctx args ->
        genOrderedCallBinding ctx binding builder
    | _ ->
    let ind = indentStr ctx
    let name = bindingCppName binding
    // A named explicit compute below the root (T18): `h1(m |> compute) + 1`,
    // a block's tail, a tuple member's call -- evaluated into a temporary
    // before the statement when m cannot fail (hoistNamedComputeSlots). The
    // IRIndex arm below materializes a computed subscript BASE itself.
    let hoisted =
        match binding.Value with
        | IRIndex (b, _, _) when (namedComputeSlotOf ctx Set.empty b).IsSome -> Ok None
        | v -> hoistNamedComputeSlots ctx builder name (forcedAliasClosure ctx (collectDeferredPositionalReads ctx v)) v
    match hoisted with
    | Error why -> (codegenError ctx ind why, addVarName binding.Id name ctx)
    | Ok (Some (hoistCode, ctxH, value')) ->
        let (code, ctx') = genScalarExprBinding ctxH { binding with Value = value' } builder
        (hoistCode @ code, ctx')
    | Ok None ->
    // Force deferred producers read positionally inside a compound scalar
    // expression (`let x = A(0) + A(1)`, `if A(0) > 0.0 then ...`). The direct
    // single-read case (`let x = A(i)`) is handled by the dedicated IRIndex arm
    // below; this pre-pass covers reads nested in binops / ifs / calls / match.
    // After forcing, those bases are no longer in DeferredComputations, so the
    // IRIndex arm's guard falls through to the plain by-name render.
    // (An arm rendered as statements of its own forces its reads itself.)
    let (forceCode, ctx) = forceDeferredPositionalReads ctx builder ($"{name}__def") (outsideStatementArms ctx.VarNames binding.Value)
    let prepend (code, ctx') = (forceCode @ code, ctx')
    // Check if it's a tuple of deferred computations
    prepend <|
    match binding.Value with
    | IRTuple elems when isWhollyDeferredTuple ctx elems ->
        // All elements are computations -- defer the whole tuple
        let ctx' = addVarName binding.Id name ctx
        let ctx' = { ctx' with DeferredComputations = Map.add binding.Id binding.Value ctx'.DeferredComputations }
        ([$"{ind}// {name} = <deferred computation tuple>"], ctx')
    | IRFieldAccess _ when (match binding.Type with ArrayElem _ -> true | _ -> false) ->
        // Struct field of array type: the field itself is already an
        // Array<T,N> / Ragged<T> wrapper (per genStructDef field
        // rendering). Assigning it to a wrapper-typed binding copies
        // the wrapper, which carries its shape via .extents. No
        // companion alias needed.
        let dataCode = genScalarBinding ctx name binding.Value binding.Type
        let ctx' = addVarName binding.Id name ctx
        (dataCode, ctx')
    | IRIndex (arrExpr, indices, identity) when (match arrExpr with
                                                 | IRVar (id, _) -> Map.containsKey id ctx.DeferredComputations
                                                 | IRApplyCombinator _ | IRComposeApply _ | IRParallel _ | IRFusion _
                                                 | IRFunctorMap _ | IRComposeMeth _ | IRBind _ | IRCompute _ -> true
                                                 | _ -> false) ->
        // Positional read whose base array is a still-unforced computation
        // (e.g. the PPL formers' row slices `let __ppl_row_A_i = A(i)` over a
        // COMPUTED source array): the emitted C++ indexes the array by NAME
        // (`A.data[i]`), so the producer must be materialized in scope first --
        // the same contract the rearrangement combinators enforce via the
        // shared forceDeferredArrayInput helper.
        let (forceCode, ctx, arrExpr') = forceDeferredArrayInput ctx builder ($"{name}__arr") arrExpr
        let code = genScalarBinding ctx name (IRIndex (arrExpr', indices, identity)) binding.Type
        let ctx' = addVarName binding.Id name ctx
        (forceCode @ code, ctx')
    | IRIf _ | IRMatch _ when isUnitValue binding.Value && not (statementArmsOf ctx.VarNames binding.Value).IsEmpty ->
        // writes in arms that need statements (statementArmsOf)
        let code = [ indentStr ctx + renderUnitStmtsWithArms (genStatementArm ctx builder) ctx.VarNames binding.Value ]
        (code, addVarName binding.Id name ctx)
    | _ ->
        // Scalar expressions including tuples, field access, match, bind, pure
        let code = genScalarBindingWith (exprToCppWithArms (genStatementArm ctx builder) ctx.VarNames) ctx name binding.Value binding.Type
        let ctx' = addVarName binding.Id name ctx
        (code, ctx')

/// An arm of a conditional that needs statements (statementArmsOf, gap G591), as
/// a lambda called in its place: the arm's let chain through the ordinary let
/// path, then the scalar it ends in. The lets are a scope of their own, run and
/// left once: the one pass of a loop's body (genForRangeBinding), with the same
/// escape analysis and the same per-let owners, so an array the arm computes is
/// freed at the lambda's end and one that leaves it (a write to an outer name)
/// is not. (A function body renders its arms with genFuncBody instead.) An array
/// the arm ends in (a call's, gap G681) leaves it, as a function's result does.
and genStatementArm (ctx: CodeGenContext) (builder: IRBuilder) (names: Map<IRId, string>) (arm: IRExpr) : string =
    let armCtx = { ctx with VarNames = names; Indent = ctx.Indent + 1 }
    let resultTy = inferExprType arm
    let (lets, final) = unrollLetChain arm
    let resultId = builder.FreshId()
    let lets =
        lets @ [ (resultId, final) ]
        |> List.collect (fun (id, v) ->
            let (hoisted, v') = hoistFreshPoolCallArgs ctx builder v
            hoisted @ openRebindingBlock (id, v'))
    let kind =
        if Blade.Optimize.holdsNoStorage resultTy then LoopScope
        else FuncScope (Some (IRVar (resultId, resultTy)))
    let escapes = computeScopeEscapes armCtx kind lets
    let allocDepth = allocScopeDepth ()
    pushAllocScope SLoop escapes
    keepGivenUpHere lets escapes None (fun _ -> escapes)
    let frame = currentAllocScope ()
    if kind.IsLoopScope then holdHere lets (IRLit IRLitUnit)
    noteLeavingLets (literalsLeavingScope armCtx kind lets)
    try
        let (code, ctxA) =
            lets |> List.fold (fun (accCode, accCtx) (id, value) ->
                setAllocOwner (Some id)
                let mark = allocRegistrationMark ()
                let tmp : IRBinding =
                    { Id = id; Name = localVarName id; Type = (if id = resultId then resultTy else inferExprType value)
                      Value = value; IsConst = true; IsMutable = false }
                let (lines, ctx') = genBinding accCtx tmp builder
                (accCode @ lines @ holdPinned (indentStr armCtx) mark, addVarName id (localVarName id) ctx')) ([], armCtx)
        setAllocOwner None
        if not kind.IsLoopScope then spareReturnedName lets (IRVar (resultId, resultTy)) (localVarName resultId) localVarName
        let frees = popAllocScopeFrees (indentStr armCtx)
        if Map.containsKey resultId ctxA.DeferredComputations then
            exprError "unevaluated computation used as value - use |> compute"
        else
            let result = if isUnitValue final then [] else [ $"{indentStr armCtx}return {localVarName resultId};" ]
            calledLambda (statementArmType resultTy) (givenUpStores (indentStr armCtx) frame @ code @ frees @ result)
    finally truncateAllocScopeStack allocDepth

/// This emitter's view of deferred binders for the SHARED member-order
/// predicates (IRLift.DeferredView; Codex second look of W4-1, finding 4):
/// Lowering.refuseDeferredWritesAndUnorderedIfs judges the same shapes with
/// the same functions over the program's let table.
and deferredViewOf (ctx: CodeGenContext) : IRLift.DeferredView =
    { IsDeferred = (fun id -> Map.containsKey id ctx.DeferredComputations)
      ValueOf = (fun id -> Map.tryFind id ctx.DeferredComputations)
      TypeOfExpr = inferExprType }

/// Every element of a tuple value is a deferred computation (an inline map /
/// fusion, or a name bound to one): the whole tuple is deferred, not rendered.
and isWhollyDeferredTuple (ctx: CodeGenContext) (elems: IRExpr list) : bool =
    IRLift.isWhollyDeferredTupleOf (deferredViewOf ctx) elems

// WALKER: spine -- peels IRCompute wrappers; default = the node itself, safe because computedWrapperMember / genMemberOrderedTupleBinding then classify it or bind it through the general genBinding path
and stripComputeWrappers (e: IRExpr) : IRExpr =
    match e with
    | IRCompute inner -> stripComputeWrappers inner
    | e -> e

and isArrayTyped (t: IRType) : bool =
    match t with
    | ArrayElem _ -> true
    | _ -> false

/// A tuple member that EXPLICITLY computes an array still unforced at this
/// point of the emission: x |> compute over a deferred binding, or a map
/// (compose-apply, functor map, ...) written in place under its |> compute.
/// Returns the computation under the compute wrapper (IRLift, shared).
and explicitComputeTupleMember (ctx: CodeGenContext) (e: IRExpr) : IRExpr option =
    IRLift.explicitComputeMemberOf (deferredViewOf ctx) e

/// A tuple member that is a BARE unforced array -- g naming a deferred map,
/// or a map written in place, with no |> compute. A tuple is a VALUE
/// (formalism 10.2, "Deferred members of a tuple value", gap G61): such a
/// member is evaluated AT THE TUPLE'S CONSTRUCTION, at its own position, as
/// g |> compute would evaluate it -- a copy of the computation into a
/// temporary; the binding it names is not forced (it prints only if a forcing
/// use forces it). Every lane does this now: the interpreter's IRTuple arm
/// (Interp/Core.fs) forces the member there, the llvm lane always did.
and bareDeferredTupleMember (ctx: CodeGenContext) (e: IRExpr) : bool =
    IRLift.bareDeferredMemberOf (deferredViewOf ctx) e

/// A member naming a deferred TUPLE (p in let p = (m1, m2); let q = (p,
/// 1.0), gap G58; through |> compute and deferred aliases): its members.
/// A value tuple evaluates them in place, left to right, as if the deferred
/// tuple had been written there; p itself stays deferred.
and deferredTupleMembers (ctx: CodeGenContext) (e: IRExpr) : IRExpr list option =
    IRLift.deferredTupleMembersOf (deferredViewOf ctx) e

/// A member whose evaluation MAY FAIL (gap G62). Conservative in the
/// direction that matters: only forms that CANNOT panic are cleared -- names,
/// literals, a read of a stored binding, a tuple / field projection or an
/// extent of one, and `+ - * /` arithmetic, comparisons and logic over them
/// (an INTEGER `/` or `%` can divide by zero, an integer `^` can take a
/// negative exponent, a float -> int cast can be out of range: those count);
/// everything else -- a subscript (a checked index), an index cast, a call, a
/// fold, a match, a deferred read -- may fail. A member wrongly cleared would
/// only keep `std::make_tuple`'s unspecified order (the pre-W4-1 emission);
/// one wrongly flagged costs a temporary.
and memberMayFail (ctx: CodeGenContext) (e: IRExpr) : bool =
    // ONE predicate, shared with Lowering's G77 forcing regions
    IRLift.memberMayFailOf (deferredViewOf ctx) e

/// Two or more arguments of a call may fail (gap G79): its arguments must be
/// evaluated left to right, each at its own position (genOrderedCallBinding).
and callNeedsArgumentOrder (ctx: CodeGenContext) (args: IRExpr list) : bool =
    (args |> List.filter (memberMayFail ctx) |> List.length) >= 2

/// Some leaf of a (possibly nested) tuple value needs the member-ordered
/// path: an explicit compute of an unforced array, a bare one (G61), a named
/// deferred tuple (G58) -- or MORE THAN ONE leaf may fail (G62): C++17 leaves
/// the evaluation order of `std::make_tuple`'s arguments unspecified (g++
/// evaluates them right to left), so two failing members would report the
/// LAST one's failure where the interpreter and the llvm lane report the
/// first. An ordinary tuple (at most one member that can fail -- every
/// literal / name tuple among them) keeps its single `std::make_tuple` line.
and tupleNeedsMemberOrder (ctx: CodeGenContext) (value: IRExpr) : bool =
    IRLift.tupleNeedsMemberOrderOf (deferredViewOf ctx) value

/// The structural half of tupleNeedsMemberOrder: some leaf is an explicit
/// compute of an unforced array, a bare one (G61), or a named deferred tuple
/// (G58).
and memberNeedsOrder (ctx: CodeGenContext) (e: IRExpr) : bool =
    IRLift.memberNeedsOrderOf (deferredViewOf ctx) e

/// The ARRAY-valued guard written in place as a tuple member, under any
/// `|> compute` (lane x3: `(guard(false, cf), cf2)`), and the array choice or
/// fallback (`(a <|> b, 1.0)`, gap G592). A tuple evaluates its members at its
/// construction (formalism 10.2), and no expression renders such an array
/// (IRLift.isArrayWrapper), so the member is computed into a temporary at its own
/// position (genMemberOrderedTupleBinding). In a tuple of nothing but
/// computations the lift gave it a name (IRLift.isDeferredTupleMember).
and computedWrapperMember (e: IRExpr) : bool =
    IRLift.isArrayWrapper (stripComputeWrappers e)

and tupleHoldsArrayGuard (value: IRExpr) : bool =
    IRLift.tupleLeavesOf value |> List.exists computedWrapperMember

/// A module- or block-level tuple value that holds an explicit compute of an
/// unforced array (round-3 W1-3; the shape `(h |> compute, y |> compute)`
/// returned from a block). `std::make_tuple` takes every member BY NAME, and
/// a deferred member is only a `// <deferred computation>` comment in the
/// C++ (the BL9002 "'__v53' was not declared" of round-3 fixture 02).
///
/// The members are evaluated LEFT TO RIGHT, each at its own position, exactly
/// as the interpreter's IRTuple arm evaluates them:
///   - an explicit compute is emitted as `let tmp = <member> |> compute` would
///     be: genComputeBinding computes it into a temporary, forcing whatever
///     deferred producers its kernels capture under their OWN names (a compact
///     `comm` map read through a nested walk), so their stores happen and a
///     later reader sees them. A member naming a deferred binding leaves that
///     binding deferred, as `let r = y |> compute` does: the member is a copy
///     of the computation, not the binding (the interpreter prints the same
///     bindings: the deferred one stays unprinted, a capture-forced one prints);
///   - a BARE unforced array member (G61) is evaluated the same way: a tuple
///     is a value, so its members are values at its construction;
///   - a member naming a deferred TUPLE (G58) is replaced by that tuple's
///     members, evaluated here in order;
///   - EVERY other member that evaluates something -- a scalar expression, a
///     positional read of a deferred producer, an eager array op -- is bound to
///     a temporary at its own position, through the ordinary let path, so its
///     own dependencies are forced THERE (the let's positional-read pre-pass)
///     and not hoisted ahead of an earlier member. This is also what fixes the
///     order between two evaluating members: C++17 leaves the evaluation order
///     of `std::make_tuple`'s arguments unspecified (g++ evaluates them right
///     to left), so no evaluating member reaches the call;
///   - a plain name or literal evaluates nothing and stays in place.
/// FAIL CLOSED: a temporary the ordinary let path left DEFERRED (a member
/// shape no arm above evaluates) would reach `std::make_tuple` as an
/// undeclared name; the binding is refused instead (BL7004).
/// Members are judged against the THREADED context: an earlier member's
/// capture force may have materialized a later member's binding under its own
/// name, and then that member reads it by name, as the interpreter reads the
/// memoized cell. All temporaries are minted while THIS let is being
/// rendered, so they share its allocation owner: freed with the tuple, spared
/// when it escapes (setAllocOwner).
and genMemberOrderedTupleBinding (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) : string list * CodeGenContext =
    let ind = indentStr ctx
    let name = bindingCppName binding
    let pos = ref -1
    let refused = ref false
    // The leaves in the order `go` visits them, judged in the entry context:
    // a rebindable name leaf is read at its own position when a LATER leaf may
    // write (nameReadBeforeWrites; L10, reviewer N1). Should `go` meet a leaf
    // this list does not hold at its position (a deferred tuple an earlier
    // member's force resolved differently), the whole value stands in for the
    // later leaves: reading a name at its position is always the reference
    // reading, so the fallback costs only a temporary.
    // WALKER: spine -- the same tuple / named-deferred-tuple spine as `go` below; default = a leaf, safe because a leaf this list misplaces makes the judgment fall back to the whole value
    let rec leavesOf (e: IRExpr) : IRExpr list =
        match e with
        | IRTuple es -> es |> List.collect leavesOf
        | leaf when (deferredTupleMembers ctx leaf).IsSome -> leavesOf (IRTuple (deferredTupleMembers ctx leaf).Value)
        | leaf -> [ leaf ]
    let leaves = leavesOf binding.Value
    let laterThan (k: int) (leaf: IRExpr) =
        if k < leaves.Length && obj.ReferenceEquals(leaves[k], leaf) then List.skip (k + 1) leaves
        else [ binding.Value ]
    // WALKER: spine -- walks tuple structure (and named deferred tuples); default = a leaf, bound through genBinding (the general path) unless inert, and a leaf left deferred sets refused, so the binding is a coded refusal
    let rec go (accCode: string list, accCtx: CodeGenContext) (e: IRExpr) : (string list * CodeGenContext) * IRExpr =
        match e with
        | IRTuple es ->
            let (st, es') =
                es |> List.fold (fun (st, acc) m ->
                    let (st', m') = go st m
                    (st', acc @ [ m' ])) ((accCode, accCtx), [])
            (st, IRTuple es')
        | leaf when (deferredTupleMembers accCtx leaf).IsSome ->
            go (accCode, accCtx) (IRTuple (deferredTupleMembers accCtx leaf).Value)
        | leaf ->
            pos.Value <- pos.Value + 1
            let k = pos.Value
            let bindTemp (v: IRExpr) (ty: IRType) =
                let tmp : IRBinding =
                    { Id = builder.FreshId(); Name = $"{name}__m{k}"; Type = ty; Value = v
                      IsConst = true; IsMutable = false }
                let (code, ctx') = genBinding accCtx tmp builder
                if Map.containsKey tmp.Id ctx'.DeferredComputations then refused.Value <- true
                ((accCode @ code, ctx'), IRVar (tmp.Id, ty))
            match explicitComputeTupleMember accCtx leaf with
            | Some c -> bindTemp (IRCompute c) (computedMemberType accCtx c)
            | None when bareDeferredTupleMember accCtx leaf -> bindTemp (IRCompute leaf) (computedMemberType accCtx leaf)
            | None when computedWrapperMember leaf ->
                let g = stripComputeWrappers leaf
                bindTemp (IRCompute g) (inferExprType g)
            | None ->
                // A plain name or literal (under any `|> compute`, the identity
                // on a stored value) stays in place; anything else is bound as
                // written, through the path `let tmp = <member>` takes.
                match stripComputeWrappers leaf with
                | IRVar (_, ty) as nm when nameReadBeforeWrites nm (laterThan k leaf) ->
                    let (line, ctx', v) = readNameAtPosition accCtx builder ($"{name}__m{k}") nm ty
                    ((accCode @ [ line ], ctx'), v)
                | (IRVar _ | IRParam _ | IRLit _) as inert -> ((accCode, accCtx), inert)
                | _ -> bindTemp leaf (inferExprType leaf)
    let ((code, ctxF), value') = go ([], ctx) binding.Value
    if refused.Value then
        (codegenError ctx ind "unevaluated computation used as value - use |> compute",
         addVarName binding.Id name ctx)
    else
        let line = genScalarBinding ctxF name value' binding.Type
        (code @ line, addVarName binding.Id name ctxF)

/// An `if` VALUE one of whose branches (through nested `if`s) is a tuple
/// that needs the member-ordered path, or an explicit compute of an unforced
/// array (gap G59): `if c then (m1 |> compute, m2 |> compute) else (...)`.
/// The expression path rendered `c ? std::make_tuple(m1, m2) : ...` over two
/// names the C++ never declared (BL9002).
and ifNeedsMemberOrder (ctx: CodeGenContext) (value: IRExpr) : bool =
    // STRUCTURAL members only (computes / bare deferred / deferred tuples),
    // never G62's failing-member count; the ONE judgment Lowering's refusal
    // audits too (IRLift.ifNeedsOrderedArms).
    IRLift.ifNeedsOrderedArms (deferredViewOf ctx) value

/// The `if` of ifNeedsMemberOrder, as an immediately-invoked lambda: the
/// condition first (its own positional reads forced at the binding's
/// indent), then ONLY the taken arm, each arm a temporary bound through the
/// ordinary let path inside its own branch -- so a tuple arm takes the
/// member-ordered path (its members left to right) and a nested `if` arm
/// recurses. Nothing an arm materializes escapes it (the arm's context is not
/// threaded out; its forces happen at a nested indent, so they are
/// block-scoped and unprinted, as any nested-scope force), and the untaken
/// arm evaluates nothing -- the interpreter's and the llvm lane's IRIf order.
/// At main's top level the arms' pools live for the program, as every module
/// binding's do. Inside a function or loop frame the shape is REFUSED (their
/// names die with the lambda, so no frame could free them): Lowering refuses
/// it in every lane (BL6002), and this emitter fails closed besides. An arm
/// that reads a deferred computation other than as a copy member is refused at
/// lowering too (gap G59), so an arm forces nothing the print list would have
/// to follow. FAIL CLOSED: an arm the let path left deferred is refused
/// (BL7004).
and genMemberOrderedIfBinding (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) : string list * CodeGenContext =
    let ind = indentStr ctx
    let name = bindingCppName binding
    match binding.Value with
    | IRIf (cond, tb, fb) ->
        let (condForce, ctxC) = forceDeferredPositionalReads ctx builder ($"{name}__def") cond
        let armCtx = { ctxC with Indent = ctxC.Indent + 2 }
        // FAIL CLOSED inside an allocation frame (a function / loop body):
        // the arms' pools would have no owner after the branch.
        // Lowering.refuseDeferredWritesAndUnorderedIfs refuses the shape there
        // (BL6002, every lane); this is the emitter's own backstop.
        let inFrame = (currentAllocScope ()).IsSome
        let arm (k: int) (e: IRExpr) =
            // an array guard or choice is computed in its branch (gaps G331, G592)
            let e = match IRLift.arrayWrapperArmOf (deferredViewOf ctxC) e with Some w -> IRCompute w | None -> e
            let tmp : IRBinding =
                { Id = builder.FreshId(); Name = $"{name}__arm{k}"; Type = binding.Type; Value = e
                  IsConst = true; IsMutable = false }
            let (code, ctxA) = genBinding armCtx tmp builder
            (code, bindingCppName tmp, Map.containsKey tmp.Id ctxA.DeferredComputations)
        let (tCode, tName, tDeferred) = if inFrame then ([], "", true) else arm 0 tb
        let (fCode, fName, fDeferred) = if inFrame then ([], "", true) else arm 1 fb
        if inFrame then
            (codegenError ctx ind "an if value over computed arrays inside a function or loop body has no owner for the taken arm's storage (refused at lowering, BL6002)",
             addVarName binding.Id name ctx)
        elif tDeferred || fDeferred then
            (codegenError ctx ind "unevaluated computation used as value - use |> compute",
             addVarName binding.Id name ctx)
        else
            let retTy =
                match binding.Type with
                | ArrayElem arr -> cppArrayTypeStr arr
                | t -> irTypeToCpp t
            let condStr = exprToCppCtx ctxC cond
            let code =
                condForce
                @ [ $"{ind}// {name}: an `if` value, the taken arm evaluated inside its own branch (gap G59)"
                    $$"""{{ind}}{{retTy}} {{name}} = [&]() -> {{retTy}} {"""
                    $$"""{{ind}}    if ({{condStr}}) {""" ]
                @ tCode
                @ [ $"{ind}        return {tName};"
                    $$"""{{ind}}    } else {""" ]
                @ fCode
                @ [ $"{ind}        return {fName};"
                    $"{ind}    }}"
                    $"{ind}}}();" ]
            (code, addVarName binding.Id name ctxC)
    | _ -> genScalarExprBinding ctx binding builder

/// A call with an argument that EXPLICITLY computes an unforced array,
/// `f(m1 |> compute, 2.0)` (gap G57). The call renders its arguments by name,
/// and the IRCompute wrapper hid `m1` from the positional-read pre-pass's
/// direct-IRVar test (CodeGenFusion.collectDeferredPositionalReads), so the
/// C++ named an undeclared `m1`. The arguments are now evaluated LEFT TO
/// RIGHT before the call: an explicit compute into a temporary (a copy of the
/// computation, as `let tmp = m1 |> compute`: `m1` stays deferred, as in the
/// interpreter and the llvm lane); a BARE deferred array argument forced under
/// its own name at its position, exactly as the pre-pass forces the bare
/// `f(m1)`; an evaluating SCALAR argument bound to a temporary at its
/// position (C++ leaves argument evaluation order unspecified), and so is an
/// evaluating ARRAY argument (a call, an array op, a view, an inline map --
/// materialized there when the let path defers it); only a plain name, literal
/// or parameter stays in the call.
and genOrderedCallBinding (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) : string list * CodeGenContext =
    let name = bindingCppName binding
    match binding.Value with
    | IRApp (f, args, info) ->
        let (code, ctxF, args') =
            args |> List.indexed |> List.fold (fun (accCode, accCtx: CodeGenContext, acc) (k, a) ->
                let bindTemp (v: IRExpr) (ty: IRType) =
                    let tmp : IRBinding =
                        { Id = builder.FreshId(); Name = $"{name}__a{k}"; Type = ty; Value = v
                          IsConst = true; IsMutable = false }
                    let (c, ctx') = genBinding accCtx tmp builder
                    (accCode @ c, ctx', acc @ [ IRVar (tmp.Id, ty) ])
                match explicitComputeTupleMember accCtx a with
                | Some c -> bindTemp (IRCompute c) (computedMemberType accCtx c)
                | None ->
                    match a with
                    | IRVar (id, _) when Map.containsKey id accCtx.DeferredComputations ->
                        let (c, ctx', a') = forceDeferredArrayInput accCtx builder ($"{name}__a{k}") a
                        (accCode @ c, ctx', acc @ [ a' ])
                    // a rebindable name before an argument that may write is
                    // read HERE (nameReadBeforeLaterWrite: L10, reviewer N1)
                    | IRVar (_, ty) when nameReadBeforeLaterWrite args k ->
                        let (line, ctx', v) = readNameAtPosition accCtx builder ($"{name}__a{k}") a ty
                        (accCode @ [ line ], ctx', acc @ [ v ])
                    | IRVar _ | IRParam _ | IRLit _ -> (accCode, accCtx, acc @ [ a ])
                    | _ ->
                        match inferExprType a with
                        | ArrayElem _ as ty ->
                            // An EVALUATING array argument (a call, an array
                            // op, a view, an inline map) is bound at its own
                            // position too, through the path `let tmp = <arg>`
                            // takes; one the let path leaves deferred (an inline
                            // map) is then materialized there, as
                            // materializeCompoundOperand does -- so nothing is
                            // left to evaluate inside the call (Codex review of
                            // W4-1, finding 5).
                            let (c1, ctx1, a1) = bindTemp a ty
                            let tmpVar = List.last a1
                            let (c2, ctx2, tmpVar') = forceDeferredArrayInput ctx1 builder ($"{name}__a{k}f") tmpVar
                            (c1 @ c2, ctx2, (List.take (a1.Length - 1) a1) @ [ tmpVar' ])
                        | ty -> bindTemp a ty) ([], ctx, [])
        let (callCode, ctx') = genScalarExprBinding ctxF { binding with Value = IRApp (f, args', info) } builder
        (code @ callCode, ctx')
    | _ -> genScalarExprBinding ctx binding builder

/// Key arrays that are waiting maps (`let k = method_for(x) <@> f; group_keys(k)`) are
/// computed under their names first: every pass below reads them by name.
and genGroupKeysBinding (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) (keys: IRExpr list) : string list * CodeGenContext =
    let (forceCode, ctx, stored) =
        keys |> List.indexed |> List.fold (fun (code, ctx, acc) (i, key) ->
            let (pre, ctx, key) = forceDeferredArrayInput ctx builder ($"{bindingCppName binding}__key{i}") key
            (code @ pre, ctx, acc @ [ key ])) ([], ctx, [])
    let (code, ctx) = genGroupKeysOverStored ctx binding stored
    (forceCode @ code, ctx)

and genGroupKeysOverStored (ctx: CodeGenContext) (binding: IRBinding) (keys: IRExpr list) : string list * CodeGenContext =
    let ind = indentStr ctx
    let name = bindingCppName binding
    // G283: the source row count as a TRUSTED literal (every key a
    // non-parameter dense array of that literal extent), for group_by's
    // extent guard to fold away
    (let litOf (k: IRExpr) =
        match k with
        | IRVar (kid, _) when Set.contains kid ctx.ParamIds -> None
        | _ ->
            match inferExprType k with
            | ArrayElem a when not (isCompoundArrayType a) && not (isSparseArrayType a) -> literalExtentOfArray a 0
            | _ -> None
     match keys |> List.map litOf with
     | Some n :: rest when rest |> List.forall (fun r -> r = Some n) -> noteGroupingStaticRows binding.Id n
     | _ -> ())
    // group_keys: build CSR offsets + permutation from a key array. Three
    // cases, dispatched on (ngroupsOpt, enumValuesOpt) from IRTGroupKeys:
    //   Case 1 -- positional buckets (Idx<N> keys): ngroups known at compile
    //     time, keys are bucket indices in [0, N); stack-allocated counts/
    //     offsets/fill.
    //   Case 2 -- EnumIdx reverse lookup: ngroups known, plus an explicit list
    //     of admissible key values; a __bucket(__v) lambda maps each key to
    //     its position in the values list.
    //   Case 3 -- dynamic discovery: ngroups unknown; builds a key ->
    //     bucket-index map (blade_rt::first_index) in first-occurrence order.
    //     All sizing arrays heap-allocated.
    //
    // C++ ABI, all three cases (consumed by IRGroupBy codegen and method_for
    // ragged-peel paths below): `<name>__ngroups` (size_t, group count),
    // `<name>__offsets` (CSR, length ngroups+1), `<name>__perm` (permutation,
    // length input), `<name>__nsrc` (source row count = the allocated length of
    // __perm), plus case-specific transients not consumed elsewhere.
    // `<name>` itself is a void* sentinel -- state lives in these suffixed
    // symbols, read by name downstream.
    //
    // __perm is allocated at __nsrc but only FILLED to offsets[ngroups]: a row
    // whose key was negative is dropped (negativeKeyDrop) and never named. So
    // __nsrc is not recoverable from the CSR pair, and genGroupBucketBinding --
    // which must answer for every source row, dropped ones included -- needs it
    // carried explicitly.
    //
    // Compound (multi-key) mode (`keys` length >1): dispatch becomes an
    // key index over std::tuple<...> of the components, each
    // unique tuple its own bucket. Same ABI as the single-key dynamic case, so
    // downstream consumers don't need to know single- vs multi-key.
    // AGGREGATE-ONLY GROUPING (Blade.Optimize.planGroupAggregate, gap G71):
    // a planned grouping runs ONE pass that also advances every peel's state;
    // the handshake flag says to its group_by and peel emissions whether it
    // did (a regime this site does not recognize emits today's CSR instead).
    let gaPlan = Blade.Optimize.GroupAggTable.tryGk binding.Id
    (match gaPlan with Some p -> p.EmittedCpp.Value <- false | None -> ())
    let gaResult =
        match keys, gaPlan with
        | [ singleKey ], Some plan -> genGroupAggKeysBinding ctx binding singleKey plan
        | _ -> None
    match gaResult with
    | Some r -> r
    | None ->
    match keys with
    | [] ->
        let ctx' = addVarName binding.Id name ctx
        (codegenError ctx ind "group_keys with empty key list (should have been caught by typechecker)", ctx')
    | [singleKey] ->
        // Existing single-key path: three sub-cases (positional /
        // EnumIdx / dynamic), dispatched on the binding's
        // IRTGroupKeys (ngroupsOpt, enumValuesOpt).
        let keysName = exprToCppCtx ctx singleKey
        let (elemType, keysElemErrCode) = inferElemTypeStrict ctx ind singleKey "group_keys"
        let elemStr = elemTypeToCpp elemType
        // The key array may be a rank-1 COMPOUND compact view (the
        // mask -> compound -> map chain), which has no .extents / operator[].
        let (keysBound, keysAt) = compactOrDenseSource singleKey keysName
        // Negative keys drop their row from the grouping (see negativeKeyDrop).
        let dropNeg = negativeKeyDrop elemType "__k" ind
        match binding.Type with
        | IRTGroupKeys (outerIdx, _, enumValuesOpt) ->
            let ngroupsOpt =
                match outerIdx.Extent with
                | IRLit (IRLitInt n) -> Some (groupCount n)
                | _ -> None
            match ngroupsOpt, enumValuesOpt with
            | None, _ ->
                // Case 3 -- dynamic ngroups via hash discovery. Builds a key ->
                // bucket-index map in a single pass that also keeps each row's
                // bucket (genGroupDiscovery). Bucket indices are
                // assigned in first-occurrence order: the bucket for a key is
                // its position in the sequence of distinct keys as encountered
                // walking the input left-to-right. This handles sparse keys
                // (e.g. [101, 205, 307]) correctly, unlike a max-key-scan
                // (which would allocate one bucket per integer in [0..max]).
                // Users who want numeric bucket ordering instead of
                // first-occurrence order should annotate with `Idx<N>` to opt
                // into Case 1.
                // Each key pass opens the same way: read the cell into __k,
                // then (numeric keys) skip the row when the key is negative.
                let code = List.concat [
                    keysElemErrCode
                    [ $"{ind}// group_keys: dynamic ngroups (hash discovery, {elemStr} keys)" ]
                    genGroupDiscovery ind name keysBound elemStr
                        ([ $"""{ind}    {elemStr} __k = {(keysAt "__ki")};""" ] @ dropNeg) "__k"
                    [ $"{ind}void* {name} = nullptr; // gk: state in {name}__ngroups, {name}__offsets, {name}__perm" ]
                ]
                let ctx' = addVarName binding.Id name ctx
                (code, ctx')
            | Some ngroups, None ->
                // Case 1: positional bucketing. keys[i] in [0, ngroups).
                let openPass =
                    [ $$"""{{ind}}for (size_t __ki = 0; __ki < {{keysBound}}; __ki++) {"""
                      $"""{ind}    {elemStr} __k = {(keysAt "__ki")};""" ] @ dropNeg
                let code = List.concat [
                    keysElemErrCode
                    [ $"{ind}// group_keys: {ngroups} groups, positional buckets (Idx<N> keys)"
                      $"{ind}size_t {name}__ngroups = {ngroups};"
                      groupTable ind name "counts" ngroups true ]
                    openPass
                    // A key past the last bucket is not a position of the
                    // key type: abort (BL8006, the interpreter's twin in
                    // ArrayOps.buildGroupKeys) instead of writing past the
                    // counts table. Negative keys already dropped.
                    [ $$"""{{ind}}    if ((size_t)__k >= {{ngroups}}) blade_rt::panic("BL8006", "index out of bounds: a group_keys key outside 0 .. {{ngroups - 1L}}", {{declPanicArgs ()}});"""
                      $"{ind}    {name}__counts[__k]++;"
                      $"{ind}}}"
                      groupTable ind name "offsets" (ngroups + 1L) false
                      $"{ind}{name}__offsets[0] = 0;"
                      $"{ind}for (size_t __gi = 0; __gi < {ngroups}; __gi++) {name}__offsets[__gi + 1] = {name}__offsets[__gi] + {name}__counts[__gi];"
                      groupTable ind name "fill" ngroups true
                      $"{ind}size_t* {name}__perm = new size_t[{keysBound}];" ]
                    openPass
                    [ $"{ind}    size_t __g = (size_t)__k;"
                      $"{ind}    {name}__perm[{name}__offsets[__g] + {name}__fill[__g]++] = __ki;"
                      $"{ind}}}"
                      $"{ind}size_t {name}__nsrc = {keysBound}; // source rows (>= offsets[ngroups]; negative keys drop)"
                      $"{ind}size_t {name}_extents[1] = {{{name}__ngroups}};"
                      $"{ind}auto {name}__at = [&](size_t __p) {{ return {name}__perm[__p]; }};"
                      $"{ind}void* {name} = nullptr; // gk: state in {name}__ngroups, {name}__offsets, {name}__perm" ]
                ]
                let ctx' = addVarName binding.Id name ctx
                (code, ctx')
            | Some ngroups, Some values ->
                // Case 2: EnumIdx -- keys are arbitrary integers OR strings, mapped to
                // bucket indices [0, ngroups) by `<name>__bucket` (enumBucketDecls).
                let bucketDecls =
                    values
                    |> List.map (function
                        | EVInt n -> int64LiteralToCpp n
                        | EVString s -> escapeStringLit s)
                    |> enumBucketDecls ind name elemStr
                let code = keysElemErrCode @ [
                    $"{ind}// group_keys: {ngroups} groups, EnumIdx reverse lookup"
                    $"{ind}size_t {name}__ngroups = {ngroups};" ] @ bucketDecls @ [
                    groupTable ind name "counts" ngroups true
                    $$"""{{ind}}for (size_t __ki = 0; __ki < {{keysBound}}; __ki++) {"""
                    $"""{ind}    {name}__counts[{name}__bucket({(keysAt "__ki")})]++;"""
                    $"{ind}}}"
                    groupTable ind name "offsets" (ngroups + 1L) false
                    $"{ind}{name}__offsets[0] = 0;"
                    $"{ind}for (size_t __gi = 0; __gi < {ngroups}; __gi++) {name}__offsets[__gi + 1] = {name}__offsets[__gi] + {name}__counts[__gi];"
                    groupTable ind name "fill" ngroups true
                    $"{ind}size_t* {name}__perm = new size_t[{keysBound}];"
                    $$"""{{ind}}for (size_t __ki = 0; __ki < {{keysBound}}; __ki++) {"""
                    $"""{ind}    size_t __g = {name}__bucket({(keysAt "__ki")});"""
                    $"{ind}    {name}__perm[{name}__offsets[__g] + {name}__fill[__g]++] = __ki;"
                    $"{ind}}}"
                    $"{ind}size_t {name}__nsrc = {keysBound}; // source rows (EnumIdx keys never drop, so == offsets[ngroups])"
                    $"{ind}size_t {name}_extents[1] = {{{name}__ngroups}};"
                    $"{ind}auto {name}__at = [&](size_t __p) {{ return {name}__perm[__p]; }};"
                    $"{ind}void* {name} = nullptr; // gk: state in {name}__ngroups, {name}__offsets, {name}__perm"
                ]
                let ctx' = addVarName binding.Id name ctx
                (code, ctx')
        | _ ->
            let ctx' = addVarName binding.Id name ctx
            (codegenError ctx ind ($"group_keys binding '{name}' has wrong inferred type (expected IRTGroupKeys)"), ctx')
    | multipleKeys ->
        // Compound (multi-key) dispatch: a tuple-keyed index. Each
        // (k1, k2, ...) tuple discovered becomes its own bucket in
        // first-occurrence order -- the dynamic Case 3, generalized to
        // multi-component keys. Tuple type std::tuple<T1, T2, ...>: each Ti
        // must be a hashable scalar (enforced by IRTGroupKeys construction in
        // typecheck). C++ ABI is identical to single-key
        // Case 3 (`<name>__ngroups`/`__offsets`/`__perm`), so downstream IRGroupBy
        // and method_for ragged-peel paths see a normal CSR structure without
        // knowing whether grouping was compound or scalar.
        
        // Per-key data: C++ name + element type + any err lines.
        let keyData =
            multipleKeys |> List.map (fun k ->
                let kName = exprToCppCtx ctx k
                let (kElem, kErr) = inferElemTypeStrict ctx ind k "group_keys (compound key)"
                (kName, elemTypeToCpp kElem, kErr))
        let keyErrCode = keyData |> List.collect (fun (_, _, e) -> e)
        let keyNames = keyData |> List.map (fun (n, _, _) -> n)
        let tupleTypeStr =
            keyData
            |> List.map (fun (_, t, _) -> t)
            |> String.concat ", "
            |> sprintf "std::tuple<%s>"
        // Use the FIRST key array's length for outer iteration. Typecheck has
        // verified all key arrays share the outer extent. Each component reads
        // through the compound-or-dense accessor, so a compact view works here
        // too.
        let keyAccess = List.map2 (fun k n -> compactOrDenseSource k n) multipleKeys keyNames
        let outerExtent = fst (List.head keyAccess)
        // make_tuple(k1[__ki], k2[__ki], ...) expression.
        let makeTupleAt indexVar =
            keyAccess
            |> List.map (fun (_, at) -> at indexVar)
            |> String.concat ", "
            |> sprintf "std::make_tuple(%s)"
        // A tuple row is dropped when ANY numeric component is negative --
        // the componentwise reading of the negative-key sentinel (a row that
        // no family claims on any axis belongs to no group).
        let dropNegTuple =
            let tests =
                List.map2 (fun k (_, at) ->
                    let (kElem, _) = inferElemTypeStrict ctx ind k "group_keys (compound key)"
                    if List.isEmpty (negativeKeyDrop kElem "__x" ind) then None
                    else Some ($"""{(at "__ki")} < 0""")) multipleKeys keyAccess
                |> List.choose id
            if List.isEmpty tests then []
            else [$"""{ind}    if ({(String.concat " || " tests)}) continue; // negative key component: row belongs to no group"""]
        // G283: every key component as long as the first (BL8011): the passes
        // walk the first key's rows and read every component at each one
        let keyExtentGuards =
            let k0 = List.head multipleKeys
            List.zip multipleKeys keyAccess
            |> List.mapi (fun i (k, (bound, _)) -> (i, k, bound))
            |> List.tail
            |> List.collect (fun (i, k, bound) ->
                match trustedLiteralExtent ctx k0 0, trustedLiteralExtent ctx k 0 with
                | Some a, Some b when a = b -> []
                | _ -> extentAgreementGuard ind "group_keys over several key arrays" "key 1" outerExtent $"key {i + 1}" bound)
        let code = List.concat [
            keyErrCode
            keyExtentGuards
            [ $"{ind}// group_keys: compound dispatch ({multipleKeys.Length}-key tuple), dynamic ngroups via hash discovery" ]
            genGroupDiscovery ind name outerExtent tupleTypeStr dropNegTuple (makeTupleAt "__ki")
            [ $"{ind}void* {name} = nullptr; // gk: state in {name}__ngroups, {name}__offsets, {name}__perm (compound)" ]
        ]
        let ctx' = addVarName binding.Id name ctx
        (code, ctx')



// WALKER: evaluator -- materializes a computation by its resolved form; default = forced positional reads + genScalarBinding (general emitter), correct for any scalar or eager value the arms above do not own
and genComputeBinding (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) (inner: IRExpr) : string list * CodeGenContext =
    let ind = indentStr ctx
    let name = bindingCppName binding
    // Compute unwraps - handle the inner expression
    // Recursive resolver: peels IRFunctorMap wrappers, resolves IRVar through deferred,
    // and handles IRComposeMeth by extracting right's kernel as a functor wrapper.
    // Returns (innerExpr, wrapperFunctions) where wrappers are innermost-first
    // WALKER: spine -- peels deferred aliases, IRCompute, stages, guards and inlinable @>> to the form to materialize; default (expr, wrappers) = "this is the form", safe because genComputeBinding dispatches it, refusing what it cannot build
    let rec resolveComputation (expr: IRExpr) (wrappers: IRExpr list) : IRExpr * IRExpr list =
        match expr with
        | IRVar (id, _) ->
            match Map.tryFind id ctx.DeferredComputations with
            | Some deferred -> resolveComputation deferred wrappers
            | None -> (expr, wrappers)
        | IRCompute inner ->
            // An IRCompute wrap is added at lambda lift time around
            // bodies whose top form is IRApplyCombinator. The wrap is
            // semantically the identity at compute time (force evaluation,
            // which a computation already is). Peel it through here so the
            // downstream dispatch sees the unwrapped form. Without this,
            // a double-wrapped IRCompute(IRCompute(IRApplyCombinator)) --
            // produced when the bind expansion explicitly wraps an
            // already-wrapped continuation body -- would fall through to
            // the generic case below and fail to materialize.
            resolveComputation inner wrappers
        | IRFunctorMap (f, inner) ->
            // a composed stage applies its stages in order (lane x3, expandStage)
            resolveComputation inner (expandStage ctx f @ wrappers)
        | IRGuard (cond, body) ->
            // Resolve through guard: push wrappers into the body
            let (innerResolved, innerWrappers) = resolveComputation body wrappers
            (IRGuard (cond, innerResolved), innerWrappers)
        | IRComposeMeth (left, right) ->
            // @>> : c1 @>> c2 means "at each index, apply c2's kernel to c1's result"
            // The kernel resolves to a callable via the
            // CallablesTable; the returned kernel expression flows
            // into the wrappers list and gets substituted by
            // betaReduce via the same resolution.
            // WALKER: spine -- the right side of @>> as one inlinable kernel; default None = "not inlinable", safe because resolveComputation then keeps the IRComposeMeth for genComputeComposeMethBinding
            let rec extractInlinableKernel e =
                match e with
                | IRVar (id, _) ->
                    match Map.tryFind id ctx.DeferredComputations with
                    | Some d -> extractInlinableKernel d
                    | None -> None
                | IRApplyCombinator info ->
                    match resolveCallable info.Kernel with
                    | Some _ -> Some info.Kernel
                    | None -> None
                | IRFunctorMap (f, inner) ->
                    match extractInlinableKernel inner with
                    | Some k -> Some (IRCompose (k, f))
                    | None -> None
                | _ -> None
            match extractInlinableKernel right with
            | Some kernel -> resolveComputation left (kernel :: wrappers)
            | None -> (expr, wrappers)  // fallback: leave for IRComposeMeth handler
        | _ -> (expr, wrappers)

    let (resolved, functorWrappers) = resolveComputation inner []

    // Compose functor wrappers into ApplyInfo kernel if present
    // f <$> (L <@> g) -> L <@> (f . g); over a Reynolds kernel the stack is
    // applied to the permutation SUM (IR.composeFunctorWrappers, R20). The
    // interpreter's materializeApply runs the same composition.
    let applyFunctorWrappers (info: ApplyInfo) (wrappers: IRExpr list) : ApplyInfo =
        if wrappers.IsEmpty then info
        else
            let (wrappedKernel, outputType) =
                composeFunctorWrappers (fun () -> builder.FreshId()) info.Kernel info.OutputType wrappers
            { info with Kernel = wrappedKernel; OutputType = outputType }

    // THE ROW ORBIT ACTION (round 3, D-P2 / gap G73): a row action over a
    // stored SymIdx<2, n> pool, admitted (Blade.OrbitFold.orbitActionAdmissible),
    // is one pass over the pool's canonical cells filling this binding's pool.
    // Only the direct `map |> compute` spelling (no functor wrapper, no
    // deferred alias) is considered.
    let actionCode =
        match resolved, inner with
        | IRApplyCombinator info, IRApplyCombinator _ when functorWrappers.IsEmpty -> tryGenOrbitActionCpp ctx binding info
        | _ -> None
    match actionCode with
    | Some code -> (code, addVarName binding.Id name ctx)
    | None ->
    match resolved with
    | IRApplyCombinator info ->
        genComputeApplyBinding ctx binding builder name info functorWrappers applyFunctorWrappers

    | IRComposeApply info ->
        genComputeComposeApplyBinding ctx binding builder name info functorWrappers applyFunctorWrappers

    // A STAGE over a form whose arm below takes no wrappers (a method
    // composition, a bind, a tree): it was dropped silently. The form is
    // materialized first into a temporary of its own type and the stage is
    // mapped over it, once per cell (as for a guard or a choice); a
    // tuple-valued tree has no cells to map: refused.
    | (IRComposeMeth _ | IRBind _ | IRParallel _ | IRFusion _) when not functorWrappers.IsEmpty ->
        let formTy = inferExprType resolved
        match formTy with
        | ArrayElem _ ->
            let tmp : IRBinding =
                { Id = builder.FreshId(); Name = $"{name}__staged"; Type = formTy; Value = IRCompute resolved
                  IsConst = true; IsMutable = false }
            let (tmpCode, ctxT) = genBinding ctx tmp builder
            let baseInfo = buildSimpleApplyInfo [ IRVar (tmp.Id, formTy) ] (List.head functorWrappers) binding.Type
            let finalInfo = applyFunctorWrappers baseInfo (List.tail functorWrappers)
            let code = genApplyCombinator ctxT name finalInfo builder
            (tmpCode @ code, addVarName binding.Id name ctxT)
        | _ ->
            (codegenError ctx ind "a `<$>` stage over a tuple-valued computation tree is not built in the C++ lane: project the member first, or map each leg", addVarName binding.Id name ctx)

    | IRComposeMeth (left, right) ->
        genComputeComposeMethBinding ctx binding builder ind name left right

    | IRBind (comp, cont) ->
        genComputeBindBinding ctx binding builder ind name comp cont

    | IRParallel _ | IRFusion _ ->
        // A materialized TREE (`p <&!> q |> compute`, the soft `<&>`): its
        // leaves read their operands, captures and range sources BY NAME in
        // the merged nest (or in each fallback nest), exactly like a single
        // map's nest -- so a still-deferred one is forced first, here, under
        // its own name (gaps G284 / G190 (b)): it used to reach the nest
        // undeclared (BL9002). treeLeafInputForces says how.
        let (forceCode, ctx) = treeLeafInputForces ctx builder name resolved
        let (code, _, childrenMap) =
            match resolved with
            // Parallel composition: recursively generate independent loops, combine as nested pairs
            | IRParallel _ -> genParallelTree ctx name resolved builder
            // Mandatory fusion: single fused loop nest with all kernels
            | _ -> genFusionTree ctx name resolved builder
        let ctx' = addVarName binding.Id name ctx
        let ctx' = { ctx' with TupleChildren = Map.fold (fun acc k v -> Map.add k v acc) ctx'.TupleChildren childrenMap }
        (forceCode @ code, ctx')

    | IRChoice (left, right) ->
        genComputeChoiceBinding ctx binding builder ind name resolved functorWrappers left right

    | IRFallback (left, right) ->
        // <|:> allocated-fallback materialization (storage-keyed, unlike the
        // value-keyed IRChoice arm above) -- see genFallbackMaterialize.
        // Functor wrappers are not distributed over storage fallback (f <$>
        // (A <|:> B) would need f mapped over both operands' storage): reject.
        if not functorWrappers.IsEmpty then
            let code = codegenError ctx (indentStr ctx) "<$> over a <|:> fallback is not supported; materialize the fallback with |> compute first, then map"
            (code, addVarName binding.Id (bindingCppName binding) ctx)
        else
            genFallbackMaterialize ctx binding builder left right

    | IRGuard (cond, body) ->
        genComputeGuardBinding ctx binding builder inner ind name functorWrappers applyFunctorWrappers cond body

    | IRSequence elems ->
        genComputeSequenceBinding ctx binding builder ind name functorWrappers elems

    | _ when not functorWrappers.IsEmpty && (match inferExprType resolved with ArrayElem _ -> true | _ -> false) ->
        // `f <$> A` where A is a CONCRETE array (not a computation): materialize as
        // `method_for(A) <@> f` so the functor wrappers apply ELEMENTWISE instead of
        // being dropped (the historical `Array<T,N> name = A;` bug -- the wrappers
        // never reached the kernel). Same treatment `<@>` already gets, and the
        // value-space twin of the interpreter's applyWrappersToValue.
        let firstWrapper = List.head functorWrappers
        let restWrappers = List.tail functorWrappers
        // the map reads its operand by name: a call written in place under a guard or a choice
        // (`dbl <$> guard(p, half(xs))`, gap G698) is bound here, where the guard or choice computes this side
        let (operandCode, ctx, operand) =
            match resolved with
            | IRVar _ | IRParam _ -> ([], ctx, resolved)
            | _ ->
                let ty = inferExprType resolved
                let tmp : IRBinding =
                    { Id = builder.FreshId(); Name = $"{name}__operand"; Type = ty; Value = resolved
                      IsConst = true; IsMutable = false }
                let (code, ctx') = genBinding ctx tmp builder
                (code, ctx', IRVar (tmp.Id, ty))
        let baseInfo = buildSimpleApplyInfo [operand] firstWrapper binding.Type
        let finalInfo = applyFunctorWrappers baseInfo restWrappers
        let code = genApplyCombinator ctx name finalInfo builder
        let ctx' = addVarName binding.Id name ctx
        (operandCode @ code, ctx')

    | _ ->
        // Other compute expressions - treat as scalar. A CALL `|> compute`d
        // (`group_h(jd) |> compute`, gap G88) reads its deferred positional
        // arguments by name: forced first, as the bare `let h = group_h(jd)`
        // does (genScalarExprBinding's pre-pass) -- they were left undeclared
        // (BL9002).
        let (forceCode, ctx) = forceDeferredPositionalReads ctx builder ($"{name}__in") resolved
        let code = genScalarBinding ctx name resolved binding.Type
        let ctx' = addVarName binding.Id name ctx
        (forceCode @ code, ctx')

/// genComputeBinding's map application.
// WALKER: evaluator -- forces deferred-name and inline-stage operands, captures and range sources; default = operand kept as named (stored, param, range), safe because IRLift.liftLoopAppOperand hoists every other computed operand
and private genComputeApplyBinding (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) (name: string) (info: ApplyInfo) (functorWrappers: IRExpr list) (applyFunctorWrappers: ApplyInfo -> IRExpr list -> ApplyInfo) : string list * CodeGenContext =
    // info.Loop is never a composed-object chain here -- those route
    // through the IRComposeApply arm below.
    let info' = applyFunctorWrappers info functorWrappers
    // Force any DEFERRED method_for inputs first: `let llsq = ll^2` over
    // a deliberately-deferred `ll` (a bare kernel binding with no
    // |> compute) reads ll by NAME inside the emitted nest, so the
    // producer must be materialized (under its own name, dropped from
    // the deferred map) before this nest renders -- exactly what the
    // rearrangement combinators do for their inputs. Recursion through
    // genBinding handles chains: forcing k2i forces llsq/kksq first.
    // An inline STAGE written as the operand (`method_for(f <$> (a <|> b)) <@> k`,
    // lane x3) has no loop form either: the nest named it `arr<i>`, undeclared
    // (BL9002). It is computed into a temporary at its operand position, as
    // `|> compute` of it would be (a lifted `f <$> c |> compute` arrives here
    // already bound).
    let (forceCode, ctx, inlineArrays) =
        info'.Arrays
        |> List.indexed
        |> List.fold (fun (accCode, accCtx: CodeGenContext, acc) (i, arr) ->
            match arr with
            | IRVar (id, _) when Map.containsKey id accCtx.DeferredComputations ->
                let (fcode, fctx, _) = forceDeferredArrayInput accCtx builder ($"{name}__in{id}") arr
                (accCode @ fcode, fctx, acc @ [ arr ])
            | IRFunctorMap _ ->
                let (fcode, fctx, arr') = forceDeferredArrayInput accCtx builder ($"{name}__op{i}") arr
                (accCode @ fcode, fctx, acc @ [ arr' ])
            | _ -> (accCode, accCtx, acc @ [ arr ])) ([], ctx, [])
    let info' =
        if info'.Arrays |> List.exists (function IRFunctorMap _ -> true | _ -> false)
        then { info' with Arrays = inlineArrays } else info'
    // Same rule one slot over: a deferred binding the KERNEL closes over
    // is forwarded BY NAME as a capture argument at every call site, so it
    // must be materialized before the nest renders too (see
    // collectDeferredKernelCaptures). Runs after the input forcing so a
    // binding that is both an input and a capture is materialized once.
    let (capForceCode, ctx) =
        collectDeferredKernelCaptures ctx info'.Kernel
        |> forceDeferredBindingIds ctx builder ($"{name}__cap")
    // THE STRUCTURAL SOURCE of a range index (gap G225): the KEYS of a
    // `range<SparseIdx<keys>>` / the MASK of a `range<CompoundIdx<m>>`
    // that is a still-deferred map is read BY NAME by the range driver's
    // index build, so it is materialized (under its own name, as a capture
    // is) before the nest -- after the kernel captures, the interpreter's
    // order (G207 (2): captures in capture order, then the keys / mask).
    // It used to reach the driver undeclared (BL9002).
    let (srcForceCode, ctx) =
        info'.Arrays
        |> List.collect (function
            | IRRange (ixs, _) ->
                ixs |> List.choose (fun ix ->
                    match ix.Extent with
                    | IRSparseKeys (SkRuntime (IRVar (kid, _), _)) -> Some kid
                    | IRCompoundMask (IRVar (mid, _), _) -> Some mid
                    | _ -> None)
            | _ -> [])
        // ... and a deferred map a range BOUND reads (`method_for(0..e(1))`)
        |> List.append (info'.Arrays |> List.collect (function IRRange _ as r -> collectDeferredPositionalReads ctx r | _ -> []))
        |> List.distinct
        |> List.filter (fun id -> Map.containsKey id ctx.DeferredComputations)
        |> forceDeferredBindingIds ctx builder ($"{name}__src")
    let capForceCode = capForceCode @ srcForceCode
    // Hot-row fold scheduling: hand the plan to the apply emitter by the
    // output's NAME, for the duration of this one emission (the
    // function-body twin is CodeGen's IRCompute(IRApplyCombinator) arm).
    (match Blade.Optimize.HotRowTable.tryProducer binding.Id with
     | Some plan -> plan.EmittedCpp.Value <- None; (hotRowPendingCell ())[name] <- plan
     | None -> ())
    // Compact row classes (planCompactRowClasses): the same hand-over.
    (match Blade.Optimize.CompactRowTable.tryProducer binding.Id with
     | Some plan -> plan.EmittedCpp.Value <- None; plan.DeclinedCpp.Value <- false; (compactRowPendingCell ())[name] <- plan
     | None -> ())
    let code =
        try genApplyCombinator ctx name info' builder
        finally
            (hotRowPendingCell ()).Remove name |> ignore
            (compactRowPendingCell ()).Remove name |> ignore
    let ctx' = addVarName binding.Id name ctx
    (forceCode @ capForceCode @ code, ctx')

/// genComputeBinding's slot-inverted apply (`>>@`).
and private genComputeComposeApplyBinding (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) (name: string) (info: ComposeApplyInfo) (functorWrappers: IRExpr list) (applyFunctorWrappers: ApplyInfo -> IRExpr list -> ApplyInfo) : string list * CodeGenContext =
    // Slot-inverted apply: (object_for(f) >>@ object_for(g)) <@> A.
    //
    // If functorWrappers is non-empty (the @>> case, where
    // extractInlinableKernel of the right operand surfaced its
    // kernel as a wrapper to apply to the left's result),
    // materialize the compose-apply into a temporary and then
    // emit a separate element-wise stage that applies the
    // wrapped kernel chain. For canonical IRApplyCombinator
    // this is handled by applyFunctorWrappers folding the
    // wrappers into the kernel body; for compose-apply that
    // doesn't apply (no single kernel slot), so we use the
    // stage-on-stage form instead.
    // G242, round 4 wave 9: every STAGE kernel runs when the composition
    // is applied, so a deferred binding a stage kernel captures is forced
    // here, before the traversal, in stage order -- the capture prelude
    // of the canonical arm above (it used to reach the stage's lifted
    // lambda as an undeclared name, BL9002)
    let (capForceCode, ctx) =
        composeStagesForcedAtPrelude ctx info.Composition
        |> List.collect (collectDeferredKernelCaptures ctx)
        |> List.distinct
        |> forceDeferredBindingIds ctx builder ($"{name}__cap")
    // (the per-stage prelude of a later stage: G242, round 4 wave 10)
    let stageForce = Some (fun (c: CodeGenContext) (tmp: string) (ids: IRId list) -> forceDeferredBindingIds c builder tmp ids)
    if functorWrappers.IsEmpty then
        let (code, ctx') = genComposeApply ctx name info info.OutputType builder stageForce
        let ctx'' = addVarName binding.Id name ctx'
        (capForceCode @ code, ctx'')
    else
        let s1Name = $"{name}__wrap_s1"
        let s1Id = builder.FreshId()
        let s1Type = info.OutputType
        let (code1, ctx1) = genComposeApply ctx s1Name info s1Type builder stageForce
        let ctx1' = addVarName s1Id s1Name ctx1
        // G242, round 4 wave 10: a FUNCTOR WRAPPER is its own stage after the
        // composition, so its kernels' deferred captures are forced here, at
        // that stage's start (they reached the wrapper's lifted lambda as
        // undeclared names)
        let (wrapForce, ctx1') =
            functorWrappers
            |> List.collect (collectDeferredKernelCaptures ctx1')
            |> List.distinct
            |> forceDeferredBindingIds ctx1' builder ($"{name}__wcap")
        // Build an ApplyInfo whose kernel is the innermost
        // wrapper, then fold the rest on top via the existing
        // wrapper-composition machinery.
        let firstWrapper = List.head functorWrappers
        let restWrappers = List.tail functorWrappers
        let baseInfo = buildSimpleApplyInfo [IRVar(s1Id, s1Type)] firstWrapper binding.Type
        let finalInfo = applyFunctorWrappers baseInfo restWrappers
        let code2 = genApplyCombinator ctx1' name finalInfo builder
        let ctx2 = addVarName binding.Id name ctx1'
        (capForceCode @ code1 @ [""] @ wrapForce @ code2, ctx2)

/// genComputeBinding's sequential composition (`@>>`).
and private genComputeComposeMethBinding (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) (ind: string) (name: string) (left: IRExpr) (right: IRExpr) : string list * CodeGenContext =
    // @>> : sequential composition -- compute left, feed result to right's kernel
    // Stage 1: materialize left computation
    let s1Name = $"{name}__s1"
    let s1Id = builder.FreshId()

    // Resolve left through deferred
    // WALKER: spine -- follows a deferred-alias chain; default = the node, safe because genComputeComposeMethBinding materializes it through genBinding (IRCompute) whatever it is
    let rec resolveDeferred e =
        match e with
        | IRVar (id, _) -> 
            match Map.tryFind id ctx.DeferredComputations with
            | Some d -> resolveDeferred d
            | None -> e
        | _ -> e
    let resolvedLeft = resolveDeferred left
    let resolvedRight = resolveDeferred right

    // Extract right's kernel
    let rightKernel = 
        match resolvedRight with 
        | IRApplyCombinator info -> info.Kernel 
        | _ -> resolvedRight
    let rightKernelName = 
        match rightKernel with 
        | IRVar (id, _) -> Map.tryFind id ctx.VarNames 
        | _ -> None

    // Materialize left as stage 1
    let s1Type = inferExprType resolvedLeft
    let s1Binding = { Id = s1Id; Name = s1Name; Type = s1Type; Value = IRCompute resolvedLeft; IsConst = true; IsMutable = false }
    let (code1, ctx1) = genBinding ctx s1Binding builder

    match rightKernelName with
    | Some kName ->
        // Right kernel is a named function -- generate element-wise function-call loop
        let arrRank = match s1Type with ArrayElem arr -> arrayRank arr | _ -> 1
        // s1Type comes from the upstream binding; it MUST be an
        // array at this point or the composition is malformed.
        // No `double` fallback: a non-array s1Type indicates a
        // real upstream bug worth diagnosing, not papering over.
        let (elemType, elemTypeErrCode) =
            match s1Type with
            | ArrayElem arr -> (elemTypeToCpp arr.ElemType, [])
            | t ->
                (elemTypeToCpp (IRTScalar ETFloat64),
                 codegenError ctx ind (sprintf "method composition: left side has non-array type %s (typechecker or IR bug)" (Blade.IRPrint.ppIRType t)))
        // Deterministic deallocation, site 5a: `@>>` stage 2. Dense/nullptr,
        // with extents borrowed from stage 1, so nothing is owned here. Stage 1
        // was emitted (and registered on its own path) above, so this lands
        // SECOND and is therefore freed FIRST -- which is exactly what keeps the
        // borrowed `.extents` pointer live across this free.
        (match binding.Type with
         | ArrayElem at when isFreeableDenseArrayType at ->
             registerPoolAlloc AllocDense elemType arrRank "nullptr" (name + "_extents") name None
         | _ -> ())
        // Stage 2 sweeps stage 1's shape; stage 1's own type is what says
        // whether that shape is statically pinned.
        let s2Bound =
            match s1Type with
            | ArrayElem at -> literalOrRuntimeExtentOfArray at s1Name 0
            | _ -> $"{s1Name}.extents[0]"
        let (boundDecls, bounds) = readBoundsOnce (kernelMayWrite rightKernel) [ s2Bound ]
        let s2Code = [
            $"{ind}const size_t* {name}_extents = {s1Name}.extents;"
            denseDecl ind elemType arrRank name (name + "_extents")
            yield! boundDecls |> List.map (fun l -> ind + l)
            $$"""{{ind}}for (size_t __i0 = 0; __i0 < {{bounds[0]}}; __i0++) {"""
            $"{ind}    {name}[__i0] = {kName}({s1Name}[__i0]);"
            $"{ind}}}"
        ]
        let ctx2 = addVarName binding.Id name ctx1
        (code1 @ [""] @ elemTypeErrCode @ s2Code, ctx2)
    | None ->
        // Right kernel is inline lambda -- use buildSimpleApplyInfo path
        let s2Info = buildSimpleApplyInfo [IRVar(s1Id, s1Type)] rightKernel binding.Type
        let code2 = genApplyCombinator ctx1 name s2Info builder
        let ctx2 = addVarName binding.Id name ctx1
        (code1 @ [""] @ code2, ctx2)

/// genComputeBinding's monadic bind (`>>=`).
and private genComputeBindBinding (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) (ind: string) (name: string) (comp: IRExpr) (cont: IRExpr) : string list * CodeGenContext =
    // Monadic bind: c >>= k
    // Stage 1: materialize comp
    let s1Name = $"{name}__s1"
    let s1Id = builder.FreshId()

    // Resolve comp through deferred
    // WALKER: spine -- follows a deferred-alias chain; default = the node, safe because genComputeBindBinding materializes it through genBinding (IRCompute) / resolveCallable, falling back to a refusal
    let rec resolveDeferred e =
        match e with
        | IRVar (id, _) -> 
            match Map.tryFind id ctx.DeferredComputations with
            | Some d -> resolveDeferred d
            | None -> e
        | _ -> e
    let resolvedComp = resolveDeferred comp

    let s1Type = inferExprType resolvedComp
    let s1Binding = { Id = s1Id; Name = s1Name; Type = s1Type; Value = IRCompute resolvedComp; IsConst = true; IsMutable = false }
    let (code1, ctx1) = genBinding ctx s1Binding builder

    // Resolve continuation to its underlying callable. Post-3c.4
    // the continuation arrives as IRVar(callableId, _) for any
    // let-bound or inline continuation; resolveCallable handles
    // both the CallablesTable and the synthetic registry.
    let resolvedCont = resolveDeferred cont
    // A continuation whose body names a deferred value -- a marker capture, or a
    // module deferred map main has not stored -- is a CALLABLE BODY (decision 6,
    // L12 / L18): the map is evaluated privately in the call, never forced at
    // main's statement under its own name (where it printed: a different print
    // set, R3). It is called, as the fallback below calls an unresolved one; the
    // body of one naming nothing deferred is still inlined.
    let namesDeferred (c: IRCallable) =
        c.Captures |> List.exists (fun cap -> isDeferredCaptureMarker cap.Id || Map.containsKey cap.Id ctx1.DeferredComputations)
        || collectVarRefsIR c.Body |> Set.exists (fun r -> Map.containsKey r ctx1.DeferredComputations)
    match resolveCallable resolvedCont with
    | Some lInfo when lInfo.Params.Length = 1 && namesDeferred lInfo && (resolveCallable cont).IsSome ->
        let callBinding = { Id = binding.Id; Name = name; Type = binding.Type; Value = IRApp (cont, [ IRVar (s1Id, s1Type) ], binding.Type); IsConst = true; IsMutable = false }
        let (code2, ctx3) = genBinding (addVarName s1Id s1Name ctx1) callBinding builder
        (code1 @ [""] @ code2, ctx3)
    | Some lInfo when lInfo.Params.Length >= 1 ->
        // Bind lambda parameter to stage 1 result
        let param = lInfo.Params[0]
        let ctx2 = addVarName param.VarId s1Name ctx1

        // Generate code for lambda body as a computation
        let bodyBinding = { Id = binding.Id; Name = name; Type = binding.Type; Value = IRCompute lInfo.Body; IsConst = true; IsMutable = false }
        let (code2, ctx3) = genBinding ctx2 bodyBinding builder
        (code1 @ [""] @ code2, ctx3)
    | _ ->
        // Fallback: continuation not resolvable to callable --
        // generate a function call against whatever cont
        // reference we have.
        let contName = match cont with IRVar (id, _) -> Map.tryFind id ctx.VarNames | _ -> None
        match contName with
        | Some kName ->
            let code = [$"{ind}auto {name} = {kName}({s1Name});"]
            let ctx' = addVarName binding.Id name ctx1
            (code1 @ [""] @ code, ctx')
        | None ->
            let code = genScalarBinding ctx1 name (IRApp(cont, [IRVar(s1Id, s1Type)], binding.Type)) binding.Type
            let ctx' = addVarName binding.Id name ctx1
            (code1 @ [""] @ code, ctx')

/// genComputeBinding's computation-level choice (`<|>`).
and private genComputeChoiceBinding (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) (_ind: string) (name: string) (_resolved: IRExpr) (functorWrappers: IRExpr list) (left: IRExpr) (right: IRExpr) : string list * CodeGenContext =
    // Computation-level choice: materialize both sides, element-wise combine
    // result[i] = (lhs[i] != 0) ? lhs[i] : rhs[i]
    // If functor wrappers present: f <$> (c1 <|> c2) == (f <$> c1) <|> (f <$> c2)
    // (formalism 10.4, left distribution: the cell test is on the stage's RESULT)
    let wrapSide side =
        if functorWrappers.IsEmpty then side
        else functorWrappers |> List.fold (fun acc w -> IRFunctorMap(w, acc)) side
    let left' = wrapSide left
    let right' = wrapSide right
    let nameL = $"{name}__lhs"
    let nameR = $"{name}__rhs"
    let idL = builder.FreshId()
    let idR = builder.FreshId()
    let bindingL = { Id = idL; Name = nameL; Type = binding.Type; Value = IRCompute left'; IsConst = true; IsMutable = false }
    let bindingR = { Id = idR; Name = nameR; Type = binding.Type; Value = IRCompute right'; IsConst = true; IsMutable = false }
    let ind = indentStr ctx
    let rank = match binding.Type with ArrayElem arr -> arrayRank arr | _ -> 0
    // the two sides of an ARRAY choice are read cell by cell below and are nobody
    // else's: they belong to this statement, not to the name it binds
    let side (f: unit -> string list * CodeGenContext) = if rank = 0 then f () else asTemporaries builder f
    let (codeL, ctxL) = side (fun () -> genBinding ctx bindingL builder)
    // A SCALAR choice evaluates its right operand only when the left one does
    // not supply the value (formalism 10.4: first non-zero; the interpreter's
    // reading). The right side's statements run inside the else-branch, in an
    // allocation scope of their own (whatever they allocate is freed there:
    // only the scalar leaves), and their names stay inside it (ctxL continues).
    // Evaluating them unconditionally reported a failure no admissible
    // evaluation reaches (`k <|> 1 / z` with k = 3 failed BL8013; RULING.md R3).
    if rank = 0 then
        let (elemType, elemTypeErrCode) =
            match stripUnits binding.Type with
            | IRTScalar et -> (primTypeToCpp et, [])
            | t ->
                (elemTypeToCpp (IRTScalar ETFloat64),
                 codegenError ctx ind (sprintf "<|>: binding type is neither array nor scalar (got %s) -- likely a typechecker or IR bug" (Blade.IRPrint.ppIRType t)))
        let zeroOf = if isComplexType binding.Type then $"{elemType}(0)" else "0"
        // a scalar right operand that is not a computation (a fold, a block, a
        // read) is bound as the value it is, through genBinding's own forms
        let bindingR =
            match right' with
            | IRApplyCombinator _ | IRComposeApply _ | IRParallel _ | IRFusion _ | IRFunctorMap _ | IRChoice _
            | IRFallback _ | IRComposeObj _ | IRComposeMeth _ | IRBind _ | IRGuard _ | IRSequence _ -> bindingR
            | _ -> { bindingR with Value = right' }
        let allocDepth = allocScopeDepth ()
        pushAllocScope SLoop Set.empty
        let codeR =
            try
                let (codeR, _) = genBinding { ctxL with Indent = ctxL.Indent + 1 } bindingR builder
                codeR @ [ $"{ind}    {name} = {nameR};" ] @ popAllocScopeFrees (ind + "    ")
            finally
                truncateAllocScopeStack allocDepth
        let code =
            elemTypeErrCode
            @ [ $"{ind}{elemType} {name} = {nameL};"
                $"{ind}if ({name} == {zeroOf}) {{" ]
            @ codeR
            @ [ $"{ind}}}" ]
        (codeL @ [""] @ code, addVarName binding.Id name ctxL)
    else
    let (codeR, ctxR) = side (fun () -> genBinding ctxL bindingR builder)
    // The ARRAY choice (rank >= 1; the scalar one returned above). A type
    // that is not an array here is an upstream typechecker bug.
    let (elemType, elemTypeErrCode) =
        match binding.Type with
        | ArrayElem arr -> (elemTypeToCpp arr.ElemType, [])
        | t ->
            (elemTypeToCpp (IRTScalar ETFloat64),
             codegenError ctx ind (sprintf "<|>: an array choice whose binding type is not an array (got %s) -- likely a typechecker or IR bug" (Blade.IRPrint.ppIRType t)))

    // the cell test is against the zero of the RESULT's element type: a
    // complex cell compares with the complex zero (G318: `!= 0` does not
    // compile for std::complex); every other type keeps its literal 0
    let zeroOf =
        let elemIsComplex = match binding.Type with ArrayElem arr -> isComplexType arr.ElemType | _ -> false
        if elemIsComplex then $"{elemType}(0)" else "0"
    // Array choice: allocate result, element-wise combine.
    // The result has a table of lengths of its own (ownTableLike), so it outlives
    // both sides (forcedChoiceOwnsItsPool). The
    // choice of two same-shaped arrays is rectangular at this layer;
    // pass nullptr for SYMM (a symmetric <|> would need the operand's
    // hoisted symm name, which isn't threaded here -- out of scope and
    // not currently produced). This avoids referencing a nonexistent
    // function-local `nameL_symm` after the symm-hoist refactor.
    let (extentsDecl, ownedExtents) = ownTableLike ind name rank binding.Type nameL
    let allocDecl = denseDecl ind elemType rank name ($"{name}_extents")
    // Deterministic deallocation, site 5b: `<|>` array result. rank > 0
    // here (the scalar arm returned above).
    (match binding.Type with
     | ArrayElem at when isFreeableDenseArrayType at ->
         registerPoolAlloc AllocDense elemType rank "nullptr" (name + "_extents") name ownedExtents
     | _ -> ())

    // Generate nested loops for element-wise choice
    // The result's own declared type carries the pinned extents; `name` is the
    // just-allocated output, so its records are the binding's. The loop calls
    // nothing: both operands are stored.
    let (boundDecls, bounds) =
        readBoundsOnce false
            [ for i in 0 .. rank - 1 ->
                match binding.Type with
                | ArrayElem at -> literalOrRuntimeExtentOfArray at name i
                | _ -> $"{name}.extents[{i}]" ]
    let mutable loopLines = boundDecls |> List.map (fun l -> ind + l)
    let mutable depth = ctx.Indent
    let indD d = String.replicate d "    "
    for i in 0 .. rank - 1 do
        loopLines <- loopLines @ [$$"""{{(indD depth)}}for (size_t __i{{i}} = 0; __i{{i}} < {{bounds[i]}}; __i{{i}}++) {"""]
        depth <- depth + 1

    let idxStr = [for i in 0 .. rank - 1 -> $"[__i{i}]"] |> String.concat ""
    let lhsElem = $"{nameL}{idxStr}"
    let rhsElem = $"{nameR}{idxStr}"
    loopLines <- loopLines @ [$"{(indD depth)}{name}{idxStr} = ({lhsElem} != {zeroOf}) ? {lhsElem} : {rhsElem};"]

    for _ in 0 .. rank - 1 do
        depth <- depth - 1
        loopLines <- loopLines @ [$"{(indD depth)}}}"]

    let ctx' = addVarName binding.Id name ctxR
    (codeL @ [""] @ codeR @ [""] @ elemTypeErrCode @ extentsDecl @ [allocDecl; ""] @ loopLines, ctx')

/// genComputeBinding's guard (`guard(p, c) |> compute`).
///
/// THE CONDITION IS ONE VALUE (formalism 10.4: `p` is one Bool, `c` if p), read
/// before the computation it selects (2.4). The kernel wrap below spells it in
/// the kernel, so every cell evaluated it: a condition that writes (`first()`
/// counting its calls) wrote once per cell, and a kernel that writes what the
/// condition reads changed its value halfway (G762). When either may write, the
/// condition is bound here, once, ahead of the computation; a guard in which
/// nothing writes has the same value at every cell and keeps its form.
/// A guard directly under a guard is `guard(p && q, c)` (10.4), so `q` is read
/// only where p holds, and before c runs.
and private genComputeGuardBinding (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) (inner: IRExpr) (ind: string) (name: string) (functorWrappers: IRExpr list) (applyFunctorWrappers: ApplyInfo -> IRExpr list -> ApplyInfo) (cond: IRExpr) (body: IRExpr) : string list * CodeGenContext =
    let isArray (t: IRType) = (match stripUnits t with ArrayElem _ -> true | _ -> false)
    // WALKER: spine -- joins the conditions of guards nested directly (inline or a deferred name); default (cond, body) = "the guarded computation", safe because genGuardedComputation then judges it
    let rec joined (cond: IRExpr) (body: IRExpr) : IRExpr * IRExpr =
        let form =
            match body with
            | IRVar (id, _) -> (match Map.tryFind id ctx.DeferredComputations with Some (IRGuard _ as g) -> g | _ -> body)
            | _ -> body
        match form with
        | IRGuard (q, c) -> joined (IRBinOp (IRElementwise, IRAnd, cond, q, SrcLoc.Nowhere)) c
        | _ -> (cond, body)
    let (whole, guarded) = joined cond body
    let mayWrite () = exprMayWriteIn ctx.DeferredComputations whole || exprMayWriteIn ctx.DeferredComputations guarded
    if not whole.IsIRLit && (isArray binding.Type || isArray (inferExprType guarded) || guarded.IsIRApplyCombinator) && mayWrite () then
        let once : IRBinding =
            { Id = builder.FreshId(); Name = $"{name}__gonce"; Type = IRTScalar ETBool; Value = whole
              IsConst = true; IsMutable = false }
        let (onceCode, ctx) = genBinding ctx once builder
        let (code, ctx') = genGuardedComputation ctx binding builder inner ind name functorWrappers applyFunctorWrappers (IRVar (once.Id, once.Type)) guarded
        (onceCode @ code, ctx')
    else genGuardedComputation ctx binding builder inner ind name functorWrappers applyFunctorWrappers cond body

/// genComputeGuardBinding's computation, under a condition whose value does not change while it runs.
// WALKER: evaluator -- guards a computation (kernel wrap for one map, else materialize then guard per cell); default (isComputation false) = the concrete-array arm, which computes the body via genBinding, same cells
and private genGuardedComputation (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) (inner: IRExpr) (ind: string) (name: string) (functorWrappers: IRExpr list) (applyFunctorWrappers: ApplyInfo -> IRExpr list -> ApplyInfo) (cond: IRExpr) (body: IRExpr) : string list * CodeGenContext =
    // guard(p, c) |> compute: conditionally execute computation
    // Strategy: wrap the kernel body with the guard condition
    // guard(cond, L <@> f) -> L <@> (lambdaargs -> cond ? f(args) : 0)
    // This allocates the array always but fills with zeros when false
    let isComputation =
        match body with
        | IRApplyCombinator _ | IRComposeApply _ | IRParallel _ | IRFusion _ | IRFunctorMap _ | IRChoice _ | IRFallback _ -> true
        | IRVar (id, _) -> Map.containsKey id ctx.DeferredComputations
        | _ -> false
    let resolvedApply =
        match body with
        | IRApplyCombinator _ -> true
        | IRVar (id, _) -> (match Map.tryFind id ctx.DeferredComputations with Some (IRApplyCombinator _) -> true | _ -> false)
        | _ -> false
    // A STAGE over a guard whose body is not one map application (a stored or
    // computed array, a choice, a deferred choice binder, ...) takes the law's
    // form (formalism 10.1 `f <$> c = c >>= pure . f`, 10.4 left zero):
    // `f <$> guard(p, c)` IS `guard(p, f <$> c)` -- the staged body's cells
    // where p holds, the zero of the RESULT's element type where it does not
    // (f is never applied to a zero cell). The staged body is a computation,
    // materialized below into a temporary of its own (the result's) type and
    // guarded cell by cell. The concrete-body arm used to ignore the stage
    // wrappers -- a same-type stage was silently dropped (`dbl <$> guard(true,
    // cf)` printed cf) and a type-changing one named a temporary of the RESULT
    // type over the body (BL9002, G317). That arm evaluates its body BEFORE the
    // condition, so a stage that may fail is admitted only under the literal
    // `true` (otherwise a false guard would run it: formalism 10.2, R6);
    // anything else stays a coded refusal. A guard over ONE map application
    // keeps the kernel wrap below, which composes the stage into the guarded
    // kernel.
    //
    // A body of STATIC shape runs only where the condition holds (G790), its stage
    // with it: the zeros need no run of it.
    let inert = (match body with IRVar (id, _) -> not (Map.containsKey id ctx.DeferredComputations) | IRParam _ -> true | _ -> false)
    let packed = (match classifyOutputStorage binding.Type with AllocSymmetric | AllocAntisymmetric | AllocPerGroupStrict _ -> true | _ -> false)
    let alwaysTaken = (match cond with IRLit (IRLitBool true) -> true | _ -> false)
    if not resolvedApply && not alwaysTaken && not (inert && functorWrappers.IsEmpty && not packed) && (IRLift.staticGuardShape binding.Type).IsSome then
        let staged (e: IRExpr) = functorWrappers |> List.fold (fun acc w -> IRFunctorMap (w, acc)) e
        // (a stage reads its array by name: a call, a view or a literal under one is bound first)
        let (lets, tail) = IRLift.peelLetChain body
        let guarded =
            match tail with
            | IRVar _ -> body |> staged
            | _ when functorWrappers.IsEmpty || isComputation -> body |> staged
            | IRApplyCombinator _ | IRComposeApply _ | IRChoice _ | IRFallback _ | IRFunctorMap _ | IRGuard _ | IRSequence _ -> IRLift.wrapLets lets (staged tail)
            | _ ->
                let id, ty = builder.FreshId(), inferExprType tail
                IRLift.wrapLets (lets @ [ (id, ty, tail) ]) (staged (IRVar (id, ty)))
        genTakenGuard ctx binding builder ind name cond guarded
    elif not functorWrappers.IsEmpty && not resolvedApply then
        let staged = functorWrappers |> List.fold (fun acc w -> IRFunctorMap (w, acc)) body
        let stageTotal (w: IRExpr) =
            match resolveCallable w with
            | Some cl ->
                Blade.IRTotality.auditCallable resolveCallable (fun i -> Map.tryFind i ctx.DeferredComputations)
                    (fun i -> Map.containsKey i ctx.DeferredComputations) cl [] = Ok ()
            | None -> false
        let condIsTrue = (match cond with IRLit (IRLitBool true) -> true | _ -> false)
        if condIsTrue || List.forall stageTotal functorWrappers then
            // the staged body has the RESULT's type (a guard keeps its body's)
            let tmp : IRBinding =
                { Id = builder.FreshId(); Name = $"{name}__staged"; Type = binding.Type; Value = IRCompute staged
                  IsConst = true; IsMutable = false }
            let (tmpCode, ctxT) = guardSource binding.Type builder (fun () -> genBinding ctx tmp builder)
            let (code, ctx') = genGuardedComputation ctxT binding builder inner ind name [] applyFunctorWrappers cond (IRVar (tmp.Id, binding.Type))
            (tmpCode @ code, ctx')
        else
            (codegenError ctx ind "a `<$>` stage that may fail over a guard of a non-map body is not built in the C++ lane: its cells would be evaluated before the guard's condition, which evaluates the stage only where the condition holds (formalism 10.2 / 10.4): map the stage over a computed array under an `if` instead",
             addVarName binding.Id name ctx)
    elif isComputation then
        // Resolve the inner computation
        let resolvedBody =
            match body with
            | IRVar (id, _) -> Map.tryFind id ctx.DeferredComputations |> Option.defaultValue body
            | _ -> body
        match resolvedBody with
        | IRApplyCombinator info ->
            // Wrap kernel: lambdaparams -> cond ? kernel_body : 0
            //
            // Resolves the kernel through resolveCallable and
            // routes through the synthetic registry: a fresh
            // callable with a new builder-allocated id holds
            // the conditional-wrapped body, gets registered,
            // and is referenced via IRVar. The original
            // callable in module.Functions is unchanged -- the
            // guard wrap is per-use-site.
            let zeroForReturnType (retTy: IRType) =
                match retTy with
                | t when (IR.guardZeroOf t).IsSome -> (IR.guardZeroOf t).Value
                | IRTScalar ETBool -> IRLit (IRLitBool false)
                | IRTScalar ETInt64 | IRTScalar ETInt32 -> IRLit (IRLitInt 0L)
                | IRTScalar (ETNat32 | ETNat64 as et) -> IRUnaryOp (IRCast (et, SrcLoc.Nowhere), IRLit (IRLitInt 0L))
                | IRTIdxTagged (IRTScalar (ETInt64 | ETInt32), _) -> IRLit (IRLitInt 0L)
                | t when scalarElemOf t = Some ETFloat32 -> IRLit (IRLitFloat32 0.0f)
                | _ -> IRLit (IRLitFloat 0.0)
            // A STAGE over the guard of ONE map application obeys left
            // distribution (formalism 10.1 `f <$> c = c >>= pure . f`, 10.4
            // left zero): `f <$> guard(p, L <@> k)` IS `guard(p, L <@> (f . k))`
            // -- the stage composes into the kernel FIRST and the composed
            // kernel is guarded, so a cell where p is false is the zero of
            // the STAGE's result type, never f applied to a zero cell (the
            // reverse order printed `inc <$> guard(false, m)` as f(0) = 1.0
            // per cell). A Reynolds kernel keeps the as-written order (its
            // stage is the post-sum envelope, which the per-term guard cannot
            // wrap), as the interpreter's forceGuard does: OPEN in rows-x.md.
            let (_, rdesc) = peelReynolds info.Kernel
            let composeFirst = not functorWrappers.IsEmpty && not rdesc.HasReynolds
            let (info, afterWrappers) =
                if composeFirst then (applyFunctorWrappers info functorWrappers, [])
                else (info, functorWrappers)
            // the composed callable keeps the kernel's RetType: the zero is
            // the outermost stage's result type's
            let zeroType (c: IRCallable) =
                if composeFirst then
                    functorWrapperRetType (List.last functorWrappers) |> Option.defaultValue c.RetType
                else c.RetType
            // A kernel whose body is not one C++ expression is CALLED from the
            // nest (kernelBodyNeedsCall), and the guarded wrapper is a callable
            // of this use site with no emitted definition: the call named it
            // undeclared (`__v1073741824`, gap G423). The wrapper calls the
            // lifted kernel instead, in its taken arm. A stage composed first
            // is itself such a wrapper, so it keeps the old form.
            // (a kernel that names a deferred module value is called for the same
            // reason: its lifted body evaluates the map privately, so the
            // wrapper drops that capture marker)
            let isCalled (c: IRCallable) =
                not composeFirst && not rdesc.HasReynolds && not c.Params.IsEmpty
                && (kernelBodyNeedsCall c.Body || c.Captures |> List.exists (fun cap -> isDeferredCaptureMarker cap.Id))
            let bodyOf (c: IRCallable) : IRExpr =
                let args = c.Params |> List.map (fun p -> IRVar (p.VarId, p.Type))
                IRApp (IRVar (c.Id, mkFuncArrow (c.Params |> List.map _.Type) c.RetType), args, c.RetType)
            let buildGuarded (c: IRCallable) : IRExpr =
                let zeroVal = zeroForReturnType (zeroType c)
                let synthetic =
                    if isCalled c then
                        { c with Id = builder.FreshId()
                                 Captures = c.Captures |> List.filter (fun cap -> not (isDeferredCaptureMarker cap.Id))
                                 Body = IRIf (cond, bodyOf c, zeroVal) }
                    else
                        { c with Id = builder.FreshId()
                                 Body = IRIf (cond, c.Body, zeroVal) }
                registerSyntheticCallable synthetic
            // `mapKernelInner` peels any `IRReynolds` wrapper,
            // applies `buildGuarded` to the inner callable, and
            // re-wraps with Reynolds (preserving isAntisymmetric)
            // if it was present. Before this consolidation the
            // peel was open-coded as `resolveCallable info.Kernel`
            // which returns None on Reynolds-wrapped kernels,
            // silently dropping the guard predicate.
            let wrappedKernel = mapKernelInner buildGuarded info.Kernel
            let guardedInfo = { info with Kernel = wrappedKernel }
            // a Reynolds kernel's stage stack, after the guard
            let finalInfo = applyFunctorWrappers guardedInfo afterWrappers
            // the guarded map's nest reads its operands, captures and range
            // sources by name, as the canonical arm's does: a deferred one
            // is forced first (floor round F9: `guard(c, method_for(dd) <@>
            // k) |> compute` left dd undeclared, BL9002)
            let (forceCode, ctx) = treeLeafInputForces ctx builder name (IRApplyCombinator finalInfo)
            let code = genApplyCombinator ctx name finalInfo builder
            let ctx' = addVarName binding.Id name ctx
            (forceCode @ code, ctx')
        // An ARRAY body that is another deferred form (a choice, a fallback, a
        // staged map, a composition): materialized first into a temporary of
        // its own type, then guarded cell by cell as a concrete array (the arm
        // below). The scalar ternary it fell to named an array where a scalar
        // goes (`guard(true, a <|> b) |> compute`: BL9002).
        | _ when (match binding.Type with ArrayElem _ -> true | _ -> false)
                 && (match inferExprType body with ArrayElem _ -> true | _ -> false) ->
            let bodyTy = inferExprType body
            let tmp : IRBinding =
                { Id = builder.FreshId(); Name = $"{name}__gsrc"; Type = bodyTy; Value = IRCompute body
                  IsConst = true; IsMutable = false }
            let (tmpCode, ctxT) = guardSource binding.Type builder (fun () -> genBinding ctx tmp builder)
            let (code, ctx') = genGuardedComputation ctxT binding builder inner ind name functorWrappers applyFunctorWrappers cond (IRVar (tmp.Id, bodyTy))
            (tmpCode @ code, ctx')
        | _ ->
            // Non-apply computation (parallel, fusion, etc.) -- fall back to scalar guard
            let guardExpr = IRGuard (cond, body)
            let code = genScalarBinding ctx name guardExpr binding.Type
            let ctx' = addVarName binding.Id name ctx
            (code, ctx')
    else
        // guard over a NON-computation body. An ARRAY-typed body (a CONCRETE
        // array) gets an element-wise array guard `name[idx] = cond ? body[idx]
        // : 0` -- the predicate is a scalar here (no kernel params), so it holds
        // for every cell; this mirrors the interpreter's guard-over-concrete
        // (cond ? A : zeros). A scalar body keeps the exprToCpp ternary (the
        // historical `(cond ? A : 0.0)` emission was a type error over arrays).
        match binding.Type with
        // a `group_by` result: its rows live in its grouping's offsets, so the copy is made
        // from the grouped array itself, then its rows are zeroed
        | ArrayElem arr when Blade.TypeLower.isGroupedRaggedShape arr.IndexTypes ->
            let held = match body with IRVar _ | IRGroupBy _ -> body | _ -> IRCompute body
            let once : IRBinding =
                { Id = builder.FreshId(); Name = $"{name}__gcond"; Type = inferExprType cond; Value = cond; IsConst = true; IsMutable = false }
            let (codeC, ctxC) = genBinding ctx once builder
            let zeroCell =
                match IR.guardZeroOf arr.ElemType with
                | Some z -> $"{elemTypeToCpp arr.ElemType}({exprToCppCtx ctxC z})"
                | None -> $"{elemTypeToCpp arr.ElemType}(0)"
            let (copyCode, ctxR) = genBinding ctxC { binding with Value = held; IsMutable = true } builder
            (match Map.tryFind name ctxR.GroupedArrays with
             | Some gk ->
                (codeC @ copyCode
                 @ [ $"{ind}if (!{once.Name}) for (size_t __r = 0; __r < {gk}__ngroups; __r++) std::fill_n(&{name}[__r][0], {gk}__offsets[__r + 1] - {gk}__offsets[__r], {zeroCell});" ], ctxR)
             | None ->
                (codegenError ctx ind "a guard over a `group_by` result whose grouping has no name here: bind the grouped array to a name of its own first", ctxR))
        | ArrayElem arr ->
            let bodyName = $"{name}__gbody"
            let bodyId = builder.FreshId()
            let bodyBinding = { Id = bodyId; Name = bodyName; Type = binding.Type; Value = IRCompute body; IsConst = true; IsMutable = false }
            let ownsTable = isPlainDensePool binding.Type
            let (codeB, ctxB) = guardSource binding.Type builder (fun () -> genBinding ctx bodyBinding builder)
            // Materialize the scalar predicate once into its own temp.
            let condName = $"{name}__gcond"
            let condId = builder.FreshId()
            let condBinding = { Id = condId; Name = condName; Type = inferExprType cond; Value = cond; IsConst = true; IsMutable = false }
            let (codeC, ctxC) = genBinding ctxB condBinding builder
            let elemType = elemTypeToCpp arr.ElemType
            let rank = arrayRank arr
            // (the zero as a value of the cells' own type, for the stores filled whole)
            let zeroCell =
                match IR.guardZeroOf arr.ElemType with
                | Some z -> $"{elemType}({exprToCppCtx ctxC z})"
                | None -> $"{elemType}(0)"
            let zeroStr =
                match arr.ElemType with
                | t when (IR.guardZeroOf t).IsSome -> zeroCell
                | IRTScalar ETBool -> "false"
                | t when scalarElemOf t = Some ETInt32 -> "0"
                | t when scalarElemOf t = Some ETInt64 -> "0LL"
                | t when scalarElemOf t = Some ETNat32 -> "0U"
                | t when scalarElemOf t = Some ETNat64 -> "0ULL"
                | t when scalarElemOf t = Some ETFloat32 -> "0.0f"
                | _ -> "0.0"
            let extentsAlias = $"{ind}const size_t* {name}_extents = {bodyName}.extents;"
            let allocDecl = denseDecl ind elemType rank name (name + "_extents")
            // Deterministic deallocation, site 5c: `guard` over a CONCRETE
            // array. A plain dense result has a table of lengths of its own; a packed
            // one borrows `<name>__gbody`'s, which registered above via genBinding, so
            // reverse order frees this result first.
            if packed then
                // a packed pool holds only its canonical cells: the pool is copied, or
                // zeroed, whole (a loop over every (i, j) ran past its end, gap G1005)
                let (spec, symmArg, allocRhs, countExpr) = poolLike name elemType rank (name + "_extents") binding.Type
                registerMaterializedAllocs [ MatPoolSpec (name, spec, elemType, rank, symmArg, name + "_extents", None) ]
                let ctx' = addVarName binding.Id name ctxC
                (codeB @ codeC @ [ ""; extentsAlias; $"{ind}{allocatedType spec elemType rank symmArg} {name} = {allocRhs};"
                                   $"{ind}if ({condName}) std::copy_n(nested_array_utilities::pool_base({bodyName}.data), {countExpr}, nested_array_utilities::pool_base({name}.data));"
                                   $"{ind}else std::fill_n(nested_array_utilities::pool_base({name}.data), {countExpr}, {zeroCell});" ], ctx')
            elif isCompoundArrayType arr || isSparseArrayType arr then
                // the kept cells copied over the shared key table (formalism 2.7), then zeroed
                let (copyCode, ctxR) = genBinding ctxC { binding with Value = IRVar (bodyId, binding.Type); IsMutable = true } builder
                (codeB @ codeC @ copyCode @ [ $"{ind}if (!{condName}) std::fill_n({name}.data, {name}.size(), {zeroCell});" ], ctxR)
            elif isRaggedArrayType arr || isDepIdxArrayType arr then
                // the rows copied at their own lengths (formalism 2.7), then zeroed
                let (copyCode, ctxR) = genBinding ctxC { binding with Value = IRVar (bodyId, binding.Type); IsMutable = true } builder
                let zeroed =
                    if declaresAsRaggedRow arr then $"std::fill_n({name}.data, {name}.len, {zeroCell});"
                    else $"for (size_t __r = 0; __r < {name}.extents[0]; __r++) std::fill_n({name}.data[__r], {name}.lens[__r], {zeroCell});"
                (codeB @ codeC @ copyCode @ [ $"{ind}if (!{condName}) {zeroed}" ], ctxR)
            else
            let (extentsDecl, ownedExtents) =
                if ownsTable then ownTableLike ind name rank binding.Type bodyName else ([ extentsAlias ], None)
            if isFreeableDenseArrayType arr then
                registerPoolAlloc AllocDense elemType rank "nullptr" (name + "_extents") name ownedExtents
            // `arr` is the guarded array's type; the result borrows its shape
            // wholesale (aliased extents, same rank). The loop calls nothing: the
            // condition and the body are stored.
            let (boundDecls, bounds) =
                readBoundsOnce false [ for i in 0 .. rank - 1 -> literalOrRuntimeExtentOfArray arr name i ]
            let mutable loopLines = boundDecls |> List.map (fun l -> ind + l)
            let mutable depth = ctx.Indent
            let indD d = String.replicate d "    "
            for i in 0 .. rank - 1 do
                loopLines <- loopLines @ [$$"""{{(indD depth)}}for (size_t __i{{i}} = 0; __i{{i}} < {{bounds[i]}}; __i{{i}}++) {"""]
                depth <- depth + 1
            let idxStr = [for i in 0 .. rank - 1 -> $"[__i{i}]"] |> String.concat ""
            loopLines <- loopLines @ [$"{(indD depth)}{name}{idxStr} = ({condName}) ? {bodyName}{idxStr} : {zeroStr};"]
            for _ in 0 .. rank - 1 do
                depth <- depth - 1
                loopLines <- loopLines @ [$"{(indD depth)}}}"]
            let ctx' = addVarName binding.Id name ctxC
            (codeB @ codeC @ [""] @ extentsDecl @ [allocDecl; ""] @ loopLines, ctx')
        | _ ->
            let guardExpr = IRGuard (cond, body)
            let code = genScalarBinding ctx name guardExpr binding.Type
            let ctx' = addVarName binding.Id name ctx
            (code, ctx')

/// A choice of `group_by` results. A grouped array's row lengths live in its grouping, not in the value, so
/// the arms are named arrays of ONE grouping; the binding owns a copy of the rows chosen.
and private genGroupedChoiceBinding (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) (ind: string) (name: string) : string list * CodeGenContext =
    // WALKER: spine -- the arms of a choice, each to the grouping of the array it names; default [ None ] = "no grouping known here", safe because the choice is then refused
    let rec groupings (e: IRExpr) =
        match e with
        | IRIf (_, t, f) -> groupings t @ groupings f
        | IRMatch (_, cases) -> cases |> List.collect (fun c -> groupings c.Body)
        | IRVar (id, _) -> [ Map.tryFind id ctx.VarNames |> Option.bind (fun n -> Map.tryFind n ctx.GroupedArrays) ]
        | _ -> [ None ]
    match groupings binding.Value |> List.distinct with
    | [ Some gk ] ->
        let chosen = $"{name}__copy_source"
        let chosenId = builder.FreshId()
        let ctxC = addVarName chosenId chosen ctx
        let ctxC = { ctxC with GroupedArrays = Map.add chosen gk ctxC.GroupedArrays }
        let (code, ctx') = genBinding ctxC { binding with Value = IRVar (chosenId, binding.Type); IsMutable = true } builder
        ($"{ind}auto {chosen} = {exprToCppCtx ctx binding.Value};" :: code, ctx')
    | _ ->
        (codegenError ctx ind "an `if` or `match` between `group_by` results that are not named arrays of one grouping: the row lengths live in the grouping. Group the chosen values instead (`group_by(if c then a else b, gk)`), or fold the rows before the branch",
         addVarName binding.Id name ctx)

/// A guard whose body runs only where its condition holds (formalism 10.4, G790): the
/// result's array, then the condition, then the body in a branch of its own, its cells
/// copied out before the branch's arrays are freed, or zeros. The deferred names the
/// body forces are forced ahead of the branch (IRLift.guardNamedInputs says why).
and private genTakenGuard (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) (ind: string) (name: string) (cond: IRExpr) (body: IRExpr) : string list * CodeGenContext =
    let (elemType, axes) =
        match IRLift.staticGuardShape binding.Type with
        | Some (at, axes) -> (elemTypeToCpp at.ElemType, axes)
        | None -> Blade.Failure.unreachable "C++ generator (guard)" "genTakenGuard: a guard of a shape only its body tells"
    let extentsName = $"{name}_extents"
    let (extentsDecl, ownedExtents) = emitExtentsTable ind extentsName axes.Length (axes |> List.map (fun n -> (string n, true)))
    let (spec, symmArg, allocRhs, countExpr) = poolLike name elemType axes.Length extentsName binding.Type
    let cells = if spec = AllocDense then string (Blade.OrbRank.cellsOrMax axes) else countExpr
    // `let t = f(x) in <map>`, an operand the lift bound: the map is what is computed
    let (lets, tail) = IRLift.peelLetChain body
    let value = IRLift.wrapLets lets (match tail with IRCompute _ -> tail | _ -> IRCompute tail)
    let bodyName = $"{name}__gbody"
    // (its cells are copied into `name`, and it is freed in the branch)
    (emission ()).Tables.ScratchArrays.Add bodyName |> ignore
    let branch (ctx: CodeGenContext) =
        let tmp : IRBinding =
            { Id = builder.FreshId(); Name = bodyName; Type = binding.Type; Value = value; IsConst = true; IsMutable = false }
        let allocDepth = allocScopeDepth ()
        pushAllocScope SLoop Set.empty
        try
            let (code, inner) = genBinding { ctx with Indent = ctx.Indent + 1 } tmp builder
            let copied = $"{ind}    std::copy_n(nested_array_utilities::pool_base({bodyName}.data), {cells}, nested_array_utilities::pool_base({name}.data));"
            let left = ctx.DeferredComputations |> Map.toList |> List.map fst |> List.filter (fun id -> not (inner.DeferredComputations.ContainsKey id))
            (code @ [ copied ] @ popAllocScopeFrees (ind + "    "), left)
        finally truncateAllocScopeStack allocDepth
    // (a name the body still forced inside the branch is forced ahead of it, and the branch rendered again)
    let rec settled (ctx: CodeGenContext) (forced: IRId list) (accCode: string list) =
        let (code, ctx) = forceDeferredBindingIds ctx builder ($"{name}__def") forced
        match branch ctx with
        | (lines, []) -> (accCode @ code, lines, ctx)
        | (_, left) -> settled ctx left (accCode @ code)
    let allocated = extentsDecl @ [ $"{ind}{allocatedType spec elemType axes.Length symmArg} {name} = {allocRhs};" ]
    registerMaterializedAllocs [ MatPoolSpec (name, spec, elemType, axes.Length, symmArg, extentsName, ownedExtents) ]
    let once : IRBinding =
        { Id = builder.FreshId(); Name = $"{name}__gcond"; Type = IRTScalar ETBool; Value = cond; IsConst = true; IsMutable = false }
    let (condCode, ctx) = genBinding ctx once builder
    let (forceCode, taken, ctx) = settled ctx (IRLift.guardNamedInputs (fun id -> Map.tryFind id ctx.DeferredComputations) body) []
    (allocated @ condCode @ forceCode
     @ [ $"{ind}if ({name}__gcond) {{   // {name}: the guarded computation runs only where its condition holds" ]
     @ taken
     @ [ $"{ind}}} else std::fill_n(nested_array_utilities::pool_base({name}.data), {cells}, {elemType}(0));" ],
     addVarName binding.Id name ctx)

/// genComputeBinding's homogeneous n-ary sequence.
and private genComputeSequenceBinding (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) (ind: string) (name: string) (functorWrappers: IRExpr list) (elems: IRExpr list) : string list * CodeGenContext =
    // Homogeneous n-ary parallel: each child produces same type
    // Result is array indexed by Idx<N> containing the child results
    // IMPORTANT: each child generates against the original ctx, not accumulated,
    // to prevent one child's output from contaminating another's array resolution.
    // A deferred map the members read by POSITION (`sequence(d(0), d(1))`, a
    // replicate of `e(1)`) is forced once, before the first member: each child
    // forced its own, under the one name (a redeclaration, BL9002).
    let (forceCode, ctx) = forceDeferredPositionalReads ctx builder ($"{name}__def") (IRSequence elems)
    let n = elems.Length
    let childNames = elems |> List.mapi (fun i _ -> $"{name}_{i}")
    // The type each child BINDING is emitted with. Shared with the copy nest
    // below, which needs the type of the array that actually exists under
    // `<name>_i` to bake its loop bounds -- deriving it a second time from
    // `elems` would let the nest and the emission disagree.
    let childTypeOf (elem: IRExpr) =
        let wrappedElem =
            if functorWrappers.IsEmpty then elem
            else functorWrappers |> List.fold (fun acc w -> IRFunctorMap(w, acc)) elem
        let ty =
            match wrappedElem with
            | IRApplyCombinator info -> info.OutputType
            | IRComposeApply info -> info.OutputType
            | _ -> inferExprType wrappedElem
        (wrappedElem, ty)
    let childTypes = elems |> List.map (childTypeOf >> snd)
    let (allCode, mergedVarNames) =
        (elems, childNames) ||> List.map2 (fun elem childName ->
            let (wrappedElem, childType) = childTypeOf elem
            let childBinding = { Id = builder.FreshId(); Name = childName; Type = childType; Value = IRCompute wrappedElem; IsConst = true; IsMutable = false }
            asTemporaries builder (fun () -> genBinding ctx childBinding builder))
        |> List.fold (fun (accCode, accNames) (code, newCtx) ->
            (accCode @ code @ [""], Map.fold (fun a k v -> Map.add k v a) accNames newCtx.VarNames)
        ) ([], ctx.VarNames)
    // Determine child element type and rank
    let childType = inferExprType (List.head elems)
    let (childElemType, childRank, childTypeErrCode) =
        match childType with
        | ArrayElem arr -> (elemTypeToCpp arr.ElemType, arrayRank arr, [])
        | IRTScalar _ | IRTUnitAnnotated _ | IRTIdxTagged _ | IRTNat _ | IRTTuple _ | IRTNamed _ -> (elemTypeToCpp childType, 0, [])
        | t ->
            (elemTypeToCpp (IRTScalar ETFloat64), 0,
             codegenError ctx ind $"a `sequence` or `replicate` whose members are neither arrays nor cells (their type is {Blade.IRPrint.ppIRType t})")
    let outerRank = childRank + 1
    // Build extents array: [N, child_extents...].
    //
    // Return-extent ABI (commit 7905b36). This was a frame-local
    // `size_t <name>_extents[R]`, which is fine for a binding consumed in
    // the frame that built it -- the only way an IRSequence could be
    // reached until the unified statement-shaped return arm let one be
    // RETURNED. `Array<T,R>` stores only a POINTER to its extents, so the
    // returned wrapper's shape dangled the instant the frame died, and the
    // auto-printer's first `.extents[0]` read segfaulted. `emitExtentsTable`
    // is the same helper the materialize*Form builders were moved onto:
    // `static constexpr` when every dim is literal (the SCALAR-child case,
    // where the sole extent is the child count) and `new size_t[R]`
    // otherwise -- both outlive the frame.
    //
    // The pool below is this binding's alone and is registered for freeing; the
    // children are read by the copy and are the frame's (asTemporaries), so a
    // sequence that leaves the frame leaves without them (gap G963).
    let extentsName = name + "_extents"
    let extentsDims =
        (string n, true)
        :: [ for d in 0 .. childRank - 1 ->
                match List.head childTypes with
                | ArrayElem st -> extentDimOfArray st (List.head childNames) d
                | _ -> ($"{(List.head childNames)}.extents[{d}]", false) ]
    let (extentsDeclLines, ownedExtents) = emitExtentsTable ind extentsName outerRank extentsDims
    // ARRAY children: one dense pool of this binding's OWN plus a per-child
    // copy nest -- the same fresh-pool discipline materializeStackForm uses,
    // and for the same two reasons it was moved onto it.
    //
    // The pointer-aliasing assembly this replaces (`out[k] = <name>_k`, one
    // `new T*[n]` skeleton whose cells point into the CHILDREN's pools) is
    // not one contiguous pool, so it violated the invariant `pool_base`
    // documents and every consumer that reads an array through it walked off
    // the end of child 0's pool into uninitialized memory. The reachable
    // case was the assignable-let deep copy (`let b = <a sequence>`, which
    // includes the `__exprN` desugar of a bare top-level expression) and the
    // negate/conjugate transform; BLAS, CUDA and MPI streaming read the same
    // way. Copying also makes the combinator a VALUE: `let` bindings are
    // assignable in Blade, so an aliased sequence would see later writes to
    // any child.
    //
    // It was also the reason `sequence`/`replicate` were rank-1-only -- the
    // skeleton was emitted with exactly one `*` whatever the child rank, so
    // a rank-2 child failed to compile as C++ (`new double*[2]` for an
    // `Array<double,3>`). The nest below carries any child rank.
    //
    // SCALAR children fill the one row of such a pool by assignment.
    let allocDecl =
        arrayAlloc { Ind = ind; Elem = childElemType; Rank = outerRank; Name = name
                     Symm = "nullptr"; Strict = None; Extents = extentsName }
    registerMaterializedAllocs [ MatPool (name, childElemType, outerRank, "nullptr", None, ownedExtents) ]
    let assignLines =
        if childRank = 0 then
            childNames |> List.mapi (fun i cn ->
                $"{ind}{name}[{i}] = {cn};")
        else
            // One nest per child. Loop variables are declared in each `for`
            // init, so sibling nests at the same level reuse the names.
            // Each nest reads its OWN child's extents (TypeCheck has proven
            // the children share a shape at runtime, but not that shape
            // monomorphization pinned them all to literals), so a child that
            // knows its own trip count bakes it whatever its siblings got.
            let loopVar d = $"__sq{name}_{d}"
            (childNames, childTypes)
            ||> List.mapi2 (fun k cn cty ->
                let boundAt d =
                    match cty with
                    | ArrayElem st -> literalOrRuntimeExtentOfArray st cn d
                    | _ -> $"{cn}.extents[{d}]"
                let (boundDecls, bounds) = readBoundsOnce false [ for d in 0 .. childRank - 1 -> boundAt d ]
                let opens =
                    (boundDecls |> List.map (fun l -> ind + l))
                    @ [ for d in 0 .. childRank - 1 ->
                        $"""{ind}{(String.replicate d "    ")}for (size_t {(loopVar d)} = 0; {(loopVar d)} < {bounds[d]}; {(loopVar d)}++) {{""" ]
                let sub =
                    [ for d in 0 .. childRank - 1 -> $"[{(loopVar d)}]" ] |> String.concat ""
                let body =
                    [ $"""{ind}{(String.replicate childRank "    ")}{name}[{k}]{sub} = {cn}{sub};""" ]
                let closes =
                    [ for d in childRank - 1 .. -1 .. 0 -> $"""{ind}{(String.replicate d "    ")}}}""" ]
                opens @ body @ closes)
            |> List.concat
    let ctx' = { ctx with VarNames = Map.add binding.Id name mergedVarNames }
    (forceCode @ allCode @ childTypeErrCode @ extentsDeclLines @ [allocDecl] @ assignLines, ctx')



and genProviderReadBinding (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) : string list * CodeGenContext =
    // The masked read's hidden raw half (`alias.read_present` / `.present`,
    // ProviderDesugar) is the one read exempt from the provider boundary
    // rule: every emitter it reaches consults ProviderRegistry.MissingPolicy.
    if ctx.ProviderReads[binding.Id].AllowMissing then
        Blade.ProviderRegistry.MissingPolicy.allowing (fun () -> genProviderReadBindingRuled ctx binding builder)
    else genProviderReadBindingRuled ctx binding builder

and genProviderReadBindingRuled (ctx: CodeGenContext) (binding: IRBinding) (_builder: IRBuilder) : string list * CodeGenContext =
    let ind = indentStr ctx
    let name = bindingCppName binding
    // Deferred provider read materialized at the `|> alias.read` force point
    // (approach (b)): emit the provider's reader producing `name`, dispatched
    // through the registry on the spec's provider name. A compound
    // (load_compound) read carries a mask; a plain dense read does not.
    let spec = ctx.ProviderReads[binding.Id]
    let pspec =
        match Blade.ProviderRegistry.tryFind spec.Provider with
        | Some p -> p
        | None -> raise (Blade.Diagnostics.BladeDiagnosticException (Blade.Diagnostics.Codes.backendLimit Blade.Ast.noSpan ($"provider '{spec.Provider}' is not registered -- was ProviderStatics.install () run?")))
    if spec.Streamed then
        // Streamed read: emit only the provider's hoisted stream prologue
        // (open handles, fiber extents vector). Consuming nests inline the
        // per-fiber reads via ctx.StreamedArrays; nothing named `name`
        // exists as an array, so any non-nest consumer fails to compile --
        // and the eligible-shape checks in the nest fail loudly first.
        // A RANK-1 stream has no fiber to read by site: it streams per
        // SEGMENT under a structural grouping (docs/plans/structural/07
        // §3.4), through the provider's rows prologue.
        let rank1 = spec.VarType.IndexTypes.Length = 1
        let opener =
            if rank1 then
                match pspec.GenStreamRowsOpen with
                | Some g -> Some g
                | None -> None
            else pspec.GenStreamOpen
        match opener with
        | None ->
            raise (Blade.Diagnostics.BladeDiagnosticException (Blade.Diagnostics.Codes.backendLimit Blade.Ast.noSpan (
                if rank1 then $"provider '{spec.Provider}' does not support per-segment streamed reads of a rank-1 variable ('{spec.VarName}' -- bind with .read)"
                else $"provider '{spec.Provider}' does not support streamed reads (variable '{spec.VarName}' -- bind with .read)")))
        | Some gen ->
            let code = gen spec.FilePath spec.VarName name spec.VarType
            let ctx' = addVarName binding.Id name ctx
            let ctx' = { ctx' with StreamedArrays = Map.add name spec ctx'.StreamedArrays }
            // Nothing named `name` exists: a render of this binding as a
            // value from here on is refused, not handed to g++.
            noteStreamedBinding binding.Id name
            (code |> List.map (fun s -> ind + s), ctx')
    else
    // A wreath group passes the `Symmetry <> SymNone && Rank >= 2` packed test
    // (correctly -- it IS packed) but must NOT take the Array<T,N> + pool-copy
    // materialization below: a wreath array's in-memory storage is a bare flat
    // `T*` of orb_cell_count cells (IRStorage.classifyOutputStorage's AllocWreath, the
    // same shape genWreathApply allocates), not a skeleton-backed Array. It gets
    // its own arm, and a provider that does not store wreath pools
    // (ReadWreathPool = None -- csv, netcdf) still refuses here.
    match spec.VarType.IndexTypes |> List.tryFind (fun ix -> ix.Symmetry = SymWreath) with
    | Some ix when pspec.ReadWreathPool.IsNone ->
        Blade.Failure.unsupported (orbitStorageUnsupported
                                 ($"provider read of '{spec.VarName}' (provider '{spec.Provider}' stores no OrbIdx pools)")
                                 (orbitLevelsOf ix))
    | Some ix ->
        // The store's pool IS the storage, so the whole read is: assemble the
        // chunks into `<name>_flat` (the provider's ordinary flat walk, which
        // knows nothing about wreaths -- the layout attribute already pinned
        // the class at metadata parse) and adopt that buffer as the array.
        // No copy, no unlinearize, no reorder: spec_version 2 defines exactly
        // one on-disk order and it is the one the pool is in.
        if spec.Window.IsSome then
            raise (Blade.Diagnostics.BladeDiagnosticException (Blade.Diagnostics.Codes.backendLimit Blade.Ast.noSpan ($"z.read_window over an OrbIdx (iterated-wreath) pool ('{spec.VarName}') is not supported: a wreath class has no translated sub-class to window into")))
        match classifyOutputStorage binding.Type, pspec.GenReadPacked with
        | AllocWreath (levels, n, cells), Some gen ->
            let elemCpp =
                match binding.Type with
                | ArrayElem at -> elemTypeToCpp at.ElemType
                | _ -> raise (Blade.Diagnostics.BladeDiagnosticException (Blade.Diagnostics.Codes.iceCodegen ($"wreath provider read '{spec.VarName}': binding is not array-typed")))
            let opts : Blade.ProviderRegistry.PackedReadOpts = { Distribute = false; Window = None }
            let assemble = gen spec.FilePath spec.VarName name spec.VarType opts
            // Same runtime pin genWreathApply emits: the C++ section 4 fold and the
            // F# one (OrbRank.cellCountChecked, which is also what validated
            // the store's pool length at metadata parse) are independent
            // implementations, and a disagreement is a wrong-sized pool that
            // nothing on the value side could notice.
            let pin =
                [ $"if (orbit_wreath_utilities::orb_cell_count<{(orbLevelArgs levels)}>({n}) != {cells}LL) {{ blade_rt::panic(\"BL8004\", \"OrbIdx pool size disagreement: orb_cell_count vs the store's declared cardinality\", nullptr, 0); }}" ]
            registerAlloc (RawAlloc (name, None))
            let adopt =
                [ $"// OrbIdx{(ppOrbitLevels levels)} over extent {n}: {cells} pool cells adopted from the store (ascending-lex canonical order)"
                  $"{elemCpp}* {name} = {name}_flat;" ]
            ((assemble @ pin @ adopt) |> List.map (fun s -> ind + s), addVarName binding.Id name ctx)
        | AllocWreath _, None ->
            Blade.Failure.unsupported (orbitStorageUnsupported
                                     ($"provider read of '{spec.VarName}' (provider '{spec.Provider}' emits no packed reader)")
                                     (orbitLevelsOf ix))
        | spec_, _ ->
            Blade.Failure.unsupported (orbitStorageUnsupported
                                     (sprintf "provider read of '%s' (%s)" spec.VarName (Blade.StableKey.text spec_)) (orbitLevelsOf ix))
    | None ->
    let isPackedVar =
        spec.VarType.IndexTypes |> List.exists (fun ix -> ix.Symmetry <> SymNone && ix.Rank >= 2)
    if isPackedVar then
        // Packed (SymIdx/AntisymIdx) read: the provider assembles the store's
        // canonical flat pool into `<name>_flat`; the materialization lives
        // HERE because the SYMM template argument must be hoisted to
        // namespace scope (hoistSymmDecl), which a provider string generator
        // cannot reach. The pool copy is linear: the allocator's flat pool
        // holds exactly the canonical cells in ascending-lex order (the same
        // pinned order the store uses), so no per-cell unlinearize is needed.
        if spec.MaskName.IsSome then
            raise (Blade.Diagnostics.BladeDiagnosticException (Blade.Diagnostics.Codes.backendLimit Blade.Ast.noSpan ($"provider '{spec.Provider}': load_compound over a packed variable ('{spec.VarName}') is not supported")))
        match pspec.GenReadPacked with
        | None ->
            raise (Blade.Diagnostics.BladeDiagnosticException (Blade.Diagnostics.Codes.backendLimit Blade.Ast.noSpan ($"provider '{spec.Provider}' does not support packed (symmetric/antisymmetric) variables (variable '{spec.VarName}')")))
        | Some gen ->
            (match binding.Type with
             | ArrayElem arrTy ->
                 // Distribute only whole-variable reads, and only when the
                 // program has MPI scaffolding (windows are small and local).
                 let opts : Blade.ProviderRegistry.PackedReadOpts =
                     { Distribute = mpiProgramOn () && spec.Window.IsNone
                       Window = spec.Window }
                 let assemble = gen spec.FilePath spec.VarName name spec.VarType opts
                 let elemCpp = elemTypeToCpp arrTy.ElemType
                 let componentExtents =
                     arrTy.IndexTypes |> List.collect (fun idx -> List.replicate idx.Rank idx.Extent)
                 let rank = componentExtents.Length
                 let extentTerms =
                     componentExtents |> List.map (fun e ->
                         match e with
                         | IRLit (IRLitInt n) -> string n
                         | _ -> raise (Blade.Diagnostics.BladeDiagnosticException (Blade.Diagnostics.Codes.backendLimit Blade.Ast.noSpan ($"packed provider read of '{spec.VarName}' requires literal extents"))))
                 let extentsName = $"{name}_extents"
                 let extentsArr = $$"""size_t {{extentsName}}[] = { {{(String.concat ", " extentTerms)}} };"""
                 let symmVec = buildSymmVec binding.Type
                 let symmArg =
                     if hasRealSymmetry symmVec then hoistSymmDecl ($"{name}_symm") symmVec
                     else "nullptr"
                 let allocLine =
                     match emitAllocRhs (classifyOutputStorage binding.Type) elemCpp rank symmArg extentsName with
                     | Ok rhs -> $"{allocatedType (classifyOutputStorage binding.Type) elemCpp rank symmArg} {name} = {rhs};"
                     | Error msg -> raise (Blade.Diagnostics.BladeDiagnosticException (Blade.Diagnostics.Codes.backendLimit Blade.Ast.noSpan ($"packed provider read '{spec.VarName}': {msg}")))
                 let copy = genPackedPoolCopy arrTy name name spec.VarName false
                 ((assemble @ [extentsArr; allocLine] @ copy @ [$"delete[] {name}_flat;"])
                  |> List.map (fun s -> ind + s),
                  addVarName binding.Id name ctx)
             | _ -> raise (Blade.Diagnostics.BladeDiagnosticException (Blade.Diagnostics.Codes.iceCodegen ($"packed provider read '{spec.VarName}': binding is not array-typed"))))
    else
    match Map.tryFind binding.Id ctx.TileReads with
    | Some plan ->
        // Revision reuse (docs/plans/structural/04, 3.4): this read feeds a
        // tiled binding whose probe is hoisted here. The FIRST of the plan's
        // inputs (by emission order) carries the probe; each input's phase-1
        // read assembles only the chunks the unhit tiles need. The remainder
        // is read after the tiled binding (tileLoopLines).
        (tilesUsedCell ()).Value <- true
        let ip = plan.Inputs |> List.find (fun i -> i.ReadId = binding.Id)
        let first = plan.Inputs |> List.minBy _.ReadId
        let lines = (if first.ReadId = binding.Id then tileProbeLines plan else []) @ ip.Phase1
        (lines |> List.map (fun s -> ind + s), addVarName binding.Id name ctx)
    | None ->
    // PM44 (Blade.Optimize.planKeyedCellProjection, lane G item G6): a read
    // whose only uses are literal keyed reads keeps its whole validating
    // sweep and retains only the demanded cells (each `A(k)` renders as its
    // scalar, published through the table).
    let projected =
        match Blade.Optimize.KeyedProjectionTable.tryRead binding.Id with
        | Some plan ->
            let cells = plan.Cells |> List.map (fun k -> (k, $"{name}__cell{k}"))
            let lines =
                if ctx.TopLevelProviderRead = Some binding.Id && not (mpiProgramOn ()) then
                    Blade.ZarrProvider.CppZarr.tryGenReadVarRetainCells spec name cells
                else None
            match lines with
            | Some ls ->
                plan.Emitted.Value <- Map.ofList cells
                Blade.Optimize.recordKeyedProjection binding.Name Blade.Effects.Applied plan.Evidence
                Some ls
            | None ->
                Blade.Optimize.recordKeyedProjection binding.Name
                    (Blade.Effects.Declined "C++ lane: not a module-level ordinary dense rank-1 Zarr read of the declared element type (or an MPI program); the resident read stays") plan.Evidence
                None
        | None -> None
    match projected with
    | Some ls -> (ls |> List.map (fun s -> ind + s), addVarName binding.Id name ctx)
    | None ->
    let readCode =
        (match spec.MaskName, spec.MaskType with
         | Some maskName, Some maskType ->
             (match pspec.GenReadCompoundVar with
              | Some gen -> denseProviderText (gen spec.FilePath spec.VarName maskName name spec.VarType maskType)
              | None -> raise (Blade.Diagnostics.BladeDiagnosticException (Blade.Diagnostics.Codes.backendLimit Blade.Ast.noSpan ($"provider '{spec.Provider}' does not support load_compound (variable '{spec.VarName}')"))))
         | _ ->
             let direct =
                 if ctx.TopLevelProviderRead = Some binding.Id && not (mpiProgramOn ()) then
                     Blade.ZarrProvider.CppZarr.tryGenReadVarIntoFinal spec name
                 else None
             match direct with
             | Some lines ->
                 recordCodegenDecision "provider-resident-destination" binding.Name Blade.Effects.Applied
                     [ "zarr-rank1-direct-destination: module-level ordinary dense read, final pool allocated by the existing allocator"
                       "one required resident payload plus padded disk chunk; original missing tally and short-read/fill failure order; no full flat staging/copy"
                       "allocation-failure timing and process RSS are not claimed identical" ]
                 lines
             | None -> denseProviderText (pspec.GenReadVar spec.FilePath spec.VarName name spec.VarType))
    (readCode |> List.map (fun s -> ind + s), addVarName binding.Id name ctx)

and genProviderWriteBinding (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) : string list * CodeGenContext =
    let spec = ctx.ProviderWrites[binding.Id]
    match Blade.Optimize.SinkStreamTable.tryWrite binding.Id with
    | Some p when p.Taken.Value -> genSinkStreamWrite ctx binding spec p
    | _ ->
    // Gap G104 (round 4 wave 3, lane D): a DEFERRED source (`let y =
    // method_for(x) <@> f`, no `|> compute`) reached the writer below as a
    // name that was never declared (`pool_base(y.data)`: g++ refused it,
    // BL9002). It is forced first, by the house helper every by-name consumer
    // uses (under its own name at main's top level, so it joins the
    // auto-print list like any forced deferred binding).
    let (forceCode, ctxF, _) =
        if Map.containsKey spec.SourceId ctx.DeferredComputations then
            forceDeferredArrayInput ctx builder $"__wsrc{int binding.Id}" (IRVar (spec.SourceId, mkArrayLike spec.SourceType))
        else ([], ctx, IRLit IRLitUnit)
    let (code, ctx') = genProviderWriteBindingCore ctxF binding builder
    (forceCode @ code, ctx')

/// provider-sink-stream v1 (Blade.Optimize.planProviderSinkStream; D1 / gap
/// G91): the write of a producer the plan never stored. A VALIDATION pass
/// (Float elements) recomputes the cells block by block into a bounded buffer
/// and tallies the non-finite ones -- the BL8015 report of the whole-buffer
/// scan, same count, same first flat cell, before any file effect -- then the
/// writer's metadata and its one chunk, produced block by block by the SAME
/// fill loop into a bounded buffer and written. The write pass re-checks each
/// block: a cell that is not finite there means the two passes disagreed (an
/// internal invariant, BL9001), never a written non-finite cell.
and genSinkStreamWrite (ctx: CodeGenContext) (binding: IRBinding) (spec: ProviderWriteSpec) (p: Blade.Optimize.SinkStreamPlan) : string list * CodeGenContext =
    let ind = indentStr ctx
    let srcCpp =
        match Map.tryFind spec.SourceId ctx.VarNames with
        | Some n -> n
        | None -> sanitizeCppName spec.VarName
    let b = $"{srcCpp}_wr{int binding.Id}"
    let arrTy = spec.SourceType
    let elemCpp = elemTypeToCpp arrTy.ElemType
    let esc (t: string) = t.Replace("\\", "\\\\").Replace("\"", "\\\"")
    let opNames = p.Apply.Arrays |> List.map (exprToCpp ctx.VarNames)
    let (wrapperCode, wname) = genCallableWrapper ctx.VarNames $"{b}__k" p.Kernel
    let pools =
        opNames |> List.mapi (fun i n ->
            $"const auto* BLADE_RESTRICT {b}__x{i} = nested_array_utilities::pool_base({n}.data);")
    let n = p.Extent
    let blk = p.Block
    // ONE fill body for both passes: a lambda compiled ONCE (BLADE_ONE_BODY:
    // noinline, noclone), so g++'s per-context FP contraction cannot evaluate
    // a cell differently in the validation pass and the write pass -- the same
    // machine code on the same inputs; the write pass's BL9001 re-check is then
    // the invariant it states. Both passes fill ONE block buffer.
    let fillFn = $"{b}__fill"
    let bufName = $"{b}__buf"
    let fillDecl =
        let args = opNames |> List.mapi (fun i _ -> $"{b}__x{i}[__lo + __q]") |> String.concat ", "
        [ $"std::vector<{elemCpp}> {b}__bufv((size_t){p.Block}); {elemCpp}* {bufName} = {b}__bufv.data();"
          $"auto {fillFn} = [&](size_t __lo, size_t __len, {elemCpp}* __out) BLADE_ONE_BODY {{ for (size_t __q = 0; __q < __len; __q++) __out[__q] = {wname}({args}); }};" ]
    let fill (buf: string) (lo: string) (len: string) =
        [ $"{fillFn}({lo}, {len}, {buf});" ]
    let recheck (buf: string) (len: string) =
        if p.Validate then
            [ $"for (size_t {b}__r = 0; {b}__r < {len}; {b}__r++) if (!std::isfinite((double){buf}[{b}__r])) blade_rt::panic(\"BL9001\", \"provider-sink-stream: the one block filler returned a non-finite cell in the write pass although the validation pass found it finite (internal invariant)\", nullptr, 0);" ]
        else []
    let validation =
        if not p.Validate then []
        else
            [ "{ // provider-sink-stream v1: the BL8015 validation over the recomputed cells, before any file effect"
              "    blade_rt::missing_tally " + b + "__t;"
              $"    {elemCpp}* {b}__vb = {bufName};"
              $"    for (size_t {b}__vlo = 0; {b}__vlo < (size_t){n}; ) {{"
              $"        const size_t {b}__vlen = std::min((size_t){blk}, (size_t){n} - {b}__vlo);" ]
            @ (fill $"{b}__vb" $"{b}__vlo" $"{b}__vlen" |> List.map (fun s -> "        " + s))
            @ [ $"        for (size_t {b}__r = 0; {b}__r < {b}__vlen; {b}__r++) if (!std::isfinite((double){b}__vb[{b}__r])) {b}__t.note({b}__vlo + {b}__r);"
                $"        {b}__vlo += {b}__vlen;"
                "    }"
                $"    blade_rt::refuse_nonfinite_report({b}__t, \"{esc spec.VarName}\", \"{esc spec.FilePath}\");"
                "}" ]
    let writeCode =
        Blade.ZarrProvider.CppZarr.genWriteVarStreamed blk bufName (fun buf lo len -> fill buf lo len @ recheck buf len)
            spec.FilePath spec.VarName b arrTy spec.DimNames
    Blade.Optimize.recordSinkStream p.ProducerName Blade.Effects.Applied p.Evidence
    let lines =
        [ $"// Write {spec.VarName} to {spec.FilePath} (provider-sink-stream v1: `{p.ProducerName}` produced in blocks of {blk} cells, never stored)" ]
        @ pools @ wrapperCode @ fillDecl @ validation @ writeCode
    (guardProviderWrite ind lines, ctx)

and genProviderWriteBindingCore (ctx: CodeGenContext) (binding: IRBinding) (_builder: IRBuilder) : string list * CodeGenContext =
    let ind = indentStr ctx
    // Deferred provider write (`alias.write("path", A)`): flatten the source
    // array into `<base>_flat` (row-major Horner, the inverse of genReadVar's
    // materialization copy), hand the provider's writer that buffer, then
    // release it. `base` is the write binding's own cpp name suffixed over
    // the source's, so two writes of one array cannot collide.
    let spec = ctx.ProviderWrites[binding.Id]
    let pspec =
        match Blade.ProviderRegistry.tryFind spec.Provider with
        | Some p -> p
        | None -> raise (Blade.Diagnostics.BladeDiagnosticException (Blade.Diagnostics.Codes.backendLimit Blade.Ast.noSpan ($"provider '{spec.Provider}' is not registered -- was ProviderStatics.install () run?")))
    let srcCpp =
        match Map.tryFind spec.SourceId ctx.VarNames with
        | Some n -> n
        | None -> sanitizeCppName spec.VarName
    let baseName = $"{srcCpp}_wr{int binding.Id}"
    let arrTy = spec.SourceType
    let elemCpp = elemTypeToCpp arrTy.ElemType
    // The write side of the provider boundary rule (BL8015): a floating cell
    // that is NaN or infinite is not written -- every reader of the store
    // would refuse it. One scan of the flat buffer the writer is handed, for
    // every provider (CSV, NetCDF, Zarr, Icechunk) and every storage arm.
    let refuseNonFinite (count: string) =
        if elemCpp = "double" || elemCpp = "float" then
            let esc (t: string) = t.Replace("\\", "\\\\").Replace("\"", "\\\"")
            [ $"blade_rt::refuse_nonfinite_write({baseName}_flat, (size_t)({count}), \"{esc spec.VarName}\", \"{esc spec.FilePath}\");" ]
        else []
    // The wreath arm runs BEFORE the component-extent fold below: a wreath
    // record's Extent is the IROrbitClass marker, not an IRLit, so the literal
    // check would fire first and report "requires literal extents" for a class
    // whose extent is perfectly literal one level down.
    match arrTy.IndexTypes |> List.tryFind (fun ix -> ix.Symmetry = SymWreath) with
    | Some ix when pspec.ReadWreathPool.IsNone ->
        Blade.Failure.unsupported (orbitStorageUnsupported
                                 ($"provider write of '{spec.VarName}' (provider '{spec.Provider}' stores no OrbIdx pools)")
                                 (orbitLevelsOf ix))
    | Some ix ->
        // The source array IS the flat pool in ascending-lex canonical order,
        // so the "flatten" is a straight element copy into a buffer the writer
        // owns -- the depth-1 packed path's linear pool_base copy, minus the
        // skeleton indirection (a wreath array has no skeleton). The copy is not
        // elided: the writer's cleanup deletes the buffer it was handed, and
        // that must not be the array.
        (match classifyOutputStorage (mkArrayLike arrTy) with
         | AllocWreath (levels, n, cells) when Blade.Optimize.sinkAliasEnabled () ->
             // PROVIDER SINK DESTINATION PASSING (provider-sink v1): the source
             // IS the flat pool the copy below reproduced cell for cell, so the
             // writer reads it in place through a CONST pointer (the writers and
             // the BL8015 scan only read; const makes that a compile-time fact),
             // and nothing is deleted: the pool stays the array's. The BL8004
             // pin, the BL8015 scan before any file effect and the writer's own
             // commit order are unchanged.
             let pin =
                 $"if (orbit_wreath_utilities::orb_cell_count<{(orbLevelArgs levels)}>({n}) != {cells}LL) {{ blade_rt::panic(\"BL8004\", \"OrbIdx pool size disagreement: orb_cell_count vs the compiler's iterated-binomial fold\", nullptr, 0); }}"
             let alias =
                 [ $"// Write {spec.VarName} (OrbIdx{(ppOrbitLevels levels)} pool, {cells} cells) to {spec.FilePath} (provider-sink v1: the writer reads the pool in place)"
                   pin
                   $"const {elemCpp}* {baseName}_flat = &({srcCpp}[0]);" ]
             let writeCode = pspec.GenWriteVar spec.FilePath spec.VarName baseName arrTy spec.DimNames
             Blade.Optimize.recordProviderSink binding.Name Blade.Effects.Applied
                 [ $"provider '{spec.Provider}' write of `{spec.VarName}` from the OrbIdx pool of `{srcCpp}` ({cells} cells): no flatten buffer, no copy, no delete"
                   "legality: the removed copy was a linear copy of exactly these cells in this order; the writer and the BL8015 scan read the buffer through a const pointer; validation (BL8004, BL8015) still precedes every file effect" ]
             (guardProviderWrite ind (alias @ refuseNonFinite (string cells) @ writeCode), ctx)
         | AllocWreath (levels, n, cells) ->
             Blade.Optimize.recordProviderSink binding.Name (Blade.Effects.Declined "disabled by BLADE_SINK_ALIAS")
                 [ $"provider '{spec.Provider}' write of `{spec.VarName}`: the OrbIdx pool is copied into a flatten buffer" ]
             let pin =
                 $"if (orbit_wreath_utilities::orb_cell_count<{(orbLevelArgs levels)}>({n}) != {cells}LL) {{ blade_rt::panic(\"BL8004\", \"OrbIdx pool size disagreement: orb_cell_count vs the compiler's iterated-binomial fold\", nullptr, 0); }}"
             let flatten =
                 [ $"// Write {spec.VarName} (OrbIdx{(ppOrbitLevels levels)} pool, {cells} cells) to {spec.FilePath}"
                   pin
                   $"{elemCpp}* {baseName}_flat = new {elemCpp}[{cells}];"
                   $$"""for (size_t __ow_i = 0; __ow_i < {{cells}}; __ow_i++) { {{baseName}}_flat[__ow_i] = {{srcCpp}}[__ow_i]; }""" ]
             let writeCode = pspec.GenWriteVar spec.FilePath spec.VarName baseName arrTy spec.DimNames
             let cleanup = [ $"delete[] {baseName}_flat;" ]
             (guardProviderWrite ind (flatten @ refuseNonFinite (string cells) @ writeCode @ cleanup), ctx)
         | other ->
             Blade.Failure.unsupported (orbitStorageUnsupported
                                      (sprintf "provider write of '%s' (%s)" spec.VarName (Blade.StableKey.text other)) (orbitLevelsOf ix)))
    | None ->
    let componentExtents =
        arrTy.IndexTypes |> List.collect (fun idx -> List.replicate idx.Rank idx.Extent)
    let rank = componentExtents.Length
    let extentTerms =
        componentExtents |> List.map (fun e ->
            match e with
            | IRLit (IRLitInt n) -> string n
            | _ -> raise (Blade.Diagnostics.BladeDiagnosticException (Blade.Diagnostics.Codes.backendLimit Blade.Ast.noSpan ($"provider write of '{spec.VarName}' requires literal extents"))))
    let isPacked =
        arrTy.IndexTypes |> List.exists (fun idx -> idx.Symmetry <> SymNone && idx.Rank >= 2)
    if isPacked then
        // Packed (SymIdx/AntisymIdx) source: the flatten is a LINEAR pool
        // copy -- the allocator's flat pool holds exactly the canonical
        // cells in ascending-lex order, which is the store's pool order.
        // GenReadPacked presence is the provider's packed-layout capability
        // flag (read and write go together: both are pool-order I/O).
        if pspec.GenReadPacked.IsNone then
            raise (Blade.Diagnostics.BladeDiagnosticException (Blade.Diagnostics.Codes.backendLimit Blade.Ast.noSpan ($"provider '{spec.Provider}' does not support packed (symmetric/antisymmetric) writes (variable '{spec.VarName}')")))
        let poolCount =
            deviceBufferCardinality (deviceBufferTypeOfArray arrTy) |> exprToCpp ctx.VarNames
        if Blade.Optimize.sinkAliasEnabled () then
            // PROVIDER SINK DESTINATION PASSING (provider-sink v1): the flatten
            // below is a LINEAR copy of pool_base(src.data)[0 .. total), so the
            // writer reads that pool in place, through a const pointer, with
            // nothing deleted. `packedPoolTotal` raises the copy's refusals
            // (shape, literal extents, symmetry class) exactly as before.
            let total = packedPoolTotal arrTy spec.VarName
            // An EMPTY pool is not traversed: `pool_base` descends through
            // row 0 of the skeleton, which an empty interior row does not
            // have (Codex review of D2, finding 1); zero cells need no base.
            let baseExpr =
                if total = 0L then "nullptr"
                else $"nested_array_utilities::pool_base({srcCpp}.data)"
            let alias =
                [ $"// Write {spec.VarName} (packed pool, {total} cells) to {spec.FilePath} (provider-sink v1: the writer reads the pool in place)"
                  $"const {elemCpp}* {baseName}_flat = {baseExpr};" ]
            let writeCode = pspec.GenWriteVar spec.FilePath spec.VarName baseName arrTy spec.DimNames
            Blade.Optimize.recordProviderSink binding.Name Blade.Effects.Applied
                [ $"provider '{spec.Provider}' write of `{spec.VarName}` from the packed pool of `{srcCpp}` ({total} cells): no flatten buffer, no copy, no delete"
                  "legality: the removed copy was a linear copy of exactly these cells in this order; the writer and the BL8015 scan read the buffer through a const pointer; validation (BL8015) still precedes every file effect" ]
            (guardProviderWrite ind (alias @ refuseNonFinite poolCount @ writeCode), ctx)
        else
        Blade.Optimize.recordProviderSink binding.Name (Blade.Effects.Declined "disabled by BLADE_SINK_ALIAS")
            [ $"provider '{spec.Provider}' write of `{spec.VarName}`: the packed pool is copied into a flatten buffer" ]
        let flatten =
            [ $"// Write {spec.VarName} (packed pool) to {spec.FilePath}"
              $"{elemCpp}* {baseName}_flat = new {elemCpp}[{poolCount}];" ]
            @ genPackedPoolCopy arrTy srcCpp baseName spec.VarName true
        let writeCode = pspec.GenWriteVar spec.FilePath spec.VarName baseName arrTy spec.DimNames
        let cleanup = [ $"delete[] {baseName}_flat;" ]
        (guardProviderWrite ind (flatten @ refuseNonFinite poolCount @ writeCode @ cleanup), ctx)
    else
    // DESTINATION PASSING, gate 1 (plan-fortran-killer-2.md section 4): a
    // plain dense source already IS the flat buffer the writer wants.
    // allocate<> places every scalar of a nested Array in ONE contiguous pool
    // in DFS order -- row-major, which is exactly the Horner index the copy
    // loop below used to compute -- so `<base>_flat` aliases
    // pool_base(src.data): no allocation, no copy, no delete, one full-array
    // temporary fewer at the pipeline's terminal. The copy stays for every
    // storage pool_base is not defined on (compound / sparse tabulated
    // records, ragged rows, group records) and for the packed and wreath
    // arms above, whose pool order is not the store's dense order.
    let plainDense =
        rank > 0
        && arrTy.IndexTypes |> List.forall (fun ix -> ix.IxKind = IxKPlain && ix.Symmetry = SymNone)
    if plainDense then
        let alias =
            [ $"// Write {spec.VarName} to {spec.FilePath} (destination passing: the pool is the row-major buffer)"
              $"{elemCpp}* {baseName}_flat = pool_base({srcCpp}.data);" ]
        let writeCode = pspec.GenWriteVar spec.FilePath spec.VarName baseName arrTy spec.DimNames
        (guardProviderWrite ind (alias @ refuseNonFinite (String.concat " * " extentTerms) @ writeCode), ctx)
    else
    let extentNames = extentTerms |> List.mapi (fun i _ -> $"{baseName}_ext{i}")
    let extentDecls =
        List.zip extentNames extentTerms
        |> List.map (fun (n, t) -> $"size_t {n} = {t};")
    let idxVars = [ for i in 0 .. rank - 1 -> $"{baseName}_i{i}" ]
    let openLoops =
        idxVars |> List.mapi (fun d iv ->
            let indl = String.replicate d "    "
            $$"""{{indl}}for (size_t {{iv}} = 0; {{iv}} < {{extentNames[d]}}; {{iv}}++) {""")
    let nestedSub = idxVars |> List.map (sprintf "[%s]") |> String.concat ""
    let flatIdx =
        match idxVars with
        | [] -> "0"
        | first :: _ ->
            let mutable acc = first
            for i in 1 .. rank - 1 do
                acc <- $"({acc}) * {extentNames[i]} + {idxVars[i]}"
            acc
    let bodyInd = String.replicate rank "    "
    let flatten =
        [ $"// Write {spec.VarName} to {spec.FilePath}" ]
        @ extentDecls
        @ [ $"""{elemCpp}* {baseName}_flat = new {elemCpp}[{(String.concat " * " extentNames)}];""" ]
        @ openLoops
        @ [ $"{bodyInd}{baseName}_flat[{flatIdx}] = {srcCpp}{nestedSub};" ]
        @ [ for d in rank - 1 .. -1 .. 0 -> $"""{(String.replicate d "    ")}}}""" ]
    let writeCode = pspec.GenWriteVar spec.FilePath spec.VarName baseName arrTy spec.DimNames
    let cleanup = [ $"delete[] {baseName}_flat;" ]
    (guardProviderWrite ind (flatten @ refuseNonFinite (String.concat " * " extentNames) @ writeCode @ cleanup), ctx)


/// rand.<fam>(key, params.., shape): allocate the dense array (self-typed from
/// the shape) and fill its flat contiguous pool with `card` deterministic draws
/// keyed by `key`, via the blade_rand runtime. All rand arrays are dense
/// SymNone, so pool_base gives the full pool and the draw count is the product
/// of extents. Mirrors the fill_random dense path but uses a flat pool fill.
///
/// The pool's C++ type is whatever `elemTypeToCpp` makes of the binding's
/// ElemType, which is how `categorical` gets an `int64_t` pool (and every other
/// family a `double` one) without a second allocation arm here: the checker
/// picked the element type, this code was already generic in it.
///
/// The family's runtime Float64 parameters follow the key as trailing
/// `(double)`-cast arguments, in surface order; a zero-parameter family
/// (uniform/normal) emits the original three-argument call unchanged, so this
/// extension is byte-compatible with the pre-existing emission for those two.
/// The array parameter channel (categorical's weights) emits in the same
/// position as a POINTER-plus-LENGTH pair, `pool_base(W.data), (size_t)k`.
and genRandGenBinding (ctx: CodeGenContext) (binding: IRBinding) (_builder: IRBuilder) : string list * CodeGenContext =
    let ind = indentStr ctx
    let name = bindingCppName binding
    let kind, keyExpr, parExprs, weightsExpr, addressExpr =
        match ctx.RandomInits[binding.Id] with
        | RandGen (k, key, pars, weights, address) -> k, key, pars, weights, address
        | FillModulus _ -> "uniform", IRLit (IRLitInt 0L), [], None, None  // unreachable: dispatch guards this
    match binding.Type with
    | ArrayElem arrTy ->
        let elemCpp = elemTypeToCpp arrTy.ElemType
        let extents = arrTy.IndexTypes |> List.collect (fun idx -> List.replicate idx.Rank idx.Extent)
        let rank = extents.Length
        let nonLiteral = extents |> List.exists (fun e -> match e with IRLit (IRLitInt _) -> false | _ -> true)
        if nonLiteral then
            ([refusalErrorLine ind ($"rand binding '{name}' requires literal extents")], addVarName binding.Id name ctx)
        else
            let extentTerms = extents |> List.map (fun e -> match e with IRLit (IRLitInt n) -> string n | _ -> "0")
            let extentsName = $"{name}_extents"
            let extentsArr = $$"""{{ind}}size_t {{extentsName}}[] = { {{(String.concat ", " extentTerms)}} };"""
            let card = extents |> List.fold (fun acc e -> match e with IRLit (IRLitInt n) -> acc * n | _ -> acc) 1L
            let allocLine =
                denseDecl ind elemCpp rank name extentsName
            // Array parameter first (surface order puts weights before any
            // scalar par), then the scalar pars.
            let weightsArgs =
                match weightsExpr with
                | None -> ""
                | Some (wExpr, k) ->
                    $", nested_array_utilities::pool_base({(exprToCpp ctx.VarNames wExpr)}.data), (size_t){k}LL"
            // Scalar parameters with a DOMAIN (Rand.Elaborate.paramGuards) are
            // bound to locals and checked before the fill, in the emitted
            // text for the same shadow-frame reason as the address guards
            // below; the interpreter mirror raises the identical BL8001. A
            // family with no guarded parameter keeps the inline casts.
            let guards = Blade.Rand.Elaborate.paramGuards kind
            let parLines, parArgs =
                if guards.IsEmpty then
                    [],
                    (parExprs
                     |> List.map (fun p -> $", (double)({(exprToCpp ctx.VarNames p)})")
                     |> String.concat "")
                else
                    let parName i = $"{name}__par{i}"
                    let binds =
                        parExprs |> List.mapi (fun i p ->
                            $"{ind}const double {parName i} = (double)({(exprToCpp ctx.VarNames p)});")
                    let checks =
                        guards |> List.collect (fun (i, pname, dom) ->
                            let msg = Blade.Rand.Elaborate.paramGuardMessage kind pname dom
                            [ $"{ind}if (!({Blade.Rand.Elaborate.paramDomainCpp dom (parName i)})) {{"
                              $"{ind}    std::cerr << \"Blade runtime: {msg} (got \" << {parName i} << \")\" << std::endl;"
                              $"{ind}    blade_rt::panic(\"BL8001\", \"{msg}\", {(declPanicArgs ())});"
                              $"{ind}}}" ])
                    binds @ checks,
                    (parExprs |> List.mapi (fun i _ -> $", {parName i}") |> String.concat "")
            // The `_at` address channel sits right after the key: the stream
            // key and the sample offset, both int64, before the weights/pars.
            // Bound to locals and RANGE-CHECKED HERE, in the emitted text --
            // the stream key occupies one 32-bit counter word, the offset is
            // an unsigned sample id -- because a runtime header must never
            // reach blade_rt::panic on its own (codegen elides the shadow
            // frame of a body whose text cannot panic; Test_Diagnostics pins
            // that rule). The interpreter mirror carries the same two guards.
            let addressLines, addressArgs =
                match addressExpr with
                | None -> [], ""
                | Some (sExpr, oExpr) ->
                    let sName = $"{name}__stream"
                    let oName = $"{name}__offset"
                    ([ $"{ind}const int64_t {sName} = (int64_t)({(exprToCpp ctx.VarNames sExpr)});"
                       $"{ind}const int64_t {oName} = (int64_t)({(exprToCpp ctx.VarNames oExpr)});"
                       $$"""{{ind}}if ({{sName}} < 0 || (((uint64_t){{sName}}) >> 32) != 0) {"""
                       $"{ind}    std::cerr << \"Blade runtime: rand: the stream key of an _at family must be in [0, 2^32) (got \" << {sName} << \")\" << std::endl;"
                       $"{ind}    blade_rt::panic(\"BL8001\", \"rand stream key out of range\", {(declPanicArgs ())});"
                       $"{ind}}}"
                       $$"""{{ind}}if ({{oName}} < 0) {"""
                       $"{ind}    std::cerr << \"Blade runtime: rand: the sample offset of an _at family must be non-negative (got \" << {oName} << \")\" << std::endl;"
                       $"{ind}    blade_rt::panic(\"BL8001\", \"rand sample offset negative\", {(declPanicArgs ())});"
                       $"{ind}}}" ],
                     $", {sName}, {oName}")
            let fillLine =
                $"{ind}blade_rand::{kind}(nested_array_utilities::pool_base({name}.data), (size_t){card}LL, (int64_t)({(exprToCpp ctx.VarNames keyExpr)}){addressArgs}{weightsArgs}{parArgs});"
            ([extentsArr; allocLine] @ addressLines @ parLines @ [fillLine], addVarName binding.Id name ctx)
    | _ ->
        ([refusalErrorLine ind ($"rand binding '{name}' is not an array type")], addVarName binding.Id name ctx)

and genRandomInitBinding (ctx: CodeGenContext) (binding: IRBinding) (_builder: IRBuilder) : string list * CodeGenContext =
    let ind = indentStr ctx
    let name = bindingCppName binding
    // Random-fill constructor (`let A: Array<..> = fill_random(mod)`):
    // allocate the nested Array (same form as a literal binding) and fill it
    // with rand() % mod via the runtime fill_random. Shape/elem come from the
    // binding's array type; the modulus from RandomInits. Rectangular, so
    // SYMM defaults to nullptr. fill_random deduces its type from the first
    // arg, so pass the raw nested pointer (.data), not the Array wrapper --
    // the wrapper would deduce as a scalar leaf and never recurse.
    let modExpr =
        match ctx.RandomInits[binding.Id] with
        | FillModulus m -> m
        | RandGen _ -> IRLit (IRLitInt 1L)  // unreachable: dispatch routes RandGen to genRandGenBinding
    (match binding.Type with
     | ArrayElem arrTy ->
         let elemCpp = elemTypeToCpp arrTy.ElemType
         let allDenseRank1 =
             arrTy.IndexTypes |> List.forall (fun idx -> idx.Rank = 1 && idx.Symmetry = SymNone)
         let hasHermitian =
             arrTy.IndexTypes |> List.exists (fun idx -> idx.Symmetry = SymHermitian)
         if allDenseRank1 then
             // Dense-rectangular path: unchanged (byte-compatible with the
             // pre-arc-3 emission -- the runtime fill_random walks the shape).
             let rank = arrayRank arrTy
             let extentNames = arrTy.IndexTypes |> List.mapi (fun i _ -> $"{name}_extent_{i}")
             let extentDecls =
                 arrTy.IndexTypes |> List.mapi (fun i idx ->
                     match idx.Extent with
                     | IRLit (IRLitInt n) -> $"{ind}size_t {name}_extent_{i} = {n};"
                     | _ -> refusalErrorLine ind ($"fill_random binding '{name}' has a non-literal extent at dim {i}"))
             let extentsArr = $$"""{{ind}}size_t {{name}}_extents[] = { {{(String.concat ", " extentNames)}} };"""
             let allocLine =
                 denseDecl ind elemCpp rank name ($"{name}_extents")
             let fillLine =
                 $"{ind}fill_random({name}.data, {name}_extents, (int)({(exprToCpp ctx.VarNames modExpr)}));"
             (extentDecls @ [extentsArr; allocLine; fillLine], addVarName binding.Id name ctx)
         elif hasHermitian then
             // Hermitian stores the full n^2 cells but they are CONSTRAINT-
             // COUPLED (A(i,j) = conj(A(j,i))): independent pool draws would
             // violate the invariant, so hermitian fill needs a canonical-
             // half fill + mirrored conjugation -- not yet emitted.
             ([refusalErrorLine ind ($"fill_random binding '{name}': HermitianIdx is not supported (stored cells are constraint-coupled)")],
              addVarName binding.Id name ctx)
         else
             // GENERALIZED fill (arc 3, formalism 3.5): one draw per STORED
             // cell. Compact storage classes (SymIdx/AntisymIdx, mixed with
             // dense axes) allocate with their SYMM vector and fill the flat
             // pool linearly -- the pool holds exactly the canonical cells, so
             // symmetry holds by construction, antisym diagonals stay
             // implicit zeros, and the draw count is the storage cardinality
             // (deviceBufferCardinality -- same closed forms as allocation).
             let componentExtents =
                 arrTy.IndexTypes |> List.collect (fun idx -> List.replicate idx.Rank idx.Extent)
             let rank = componentExtents.Length
             let nonLiteral =
                 componentExtents |> List.exists (fun e -> match e with IRLit (IRLitInt _) -> false | _ -> true)
             if nonLiteral then
                 ([refusalErrorLine ind ($"fill_random binding '{name}' requires literal extents")],
                  addVarName binding.Id name ctx)
             else
                 let extentTerms =
                     componentExtents |> List.map (fun e ->
                         match e with IRLit (IRLitInt n) -> string n | _ -> "0")
                 let extentsName = $"{name}_extents"
                 let extentsArr = $$"""{{ind}}size_t {{extentsName}}[] = { {{(String.concat ", " extentTerms)}} };"""
                 let symmVec = buildSymmVec binding.Type
                 let symmArg =
                     if hasRealSymmetry symmVec then hoistSymmDecl ($"{name}_symm") symmVec
                     else "nullptr"
                 let allocLines =
                     match emitAllocRhs (classifyOutputStorage binding.Type) elemCpp rank symmArg extentsName with
                     | Ok rhs -> [$"{ind}{allocatedType (classifyOutputStorage binding.Type) elemCpp rank symmArg} {name} = {rhs};"]
                     | Error msg -> [refusalErrorLine ind ($"fill_random '{name}': {msg}")]
                 let poolCount =
                     deviceBufferCardinality (deviceBufferTypeOfArray arrTy)
                     |> exprToCpp ctx.VarNames
                 let fillLines =
                     [ $"{ind}{{ auto* __fr_pool = nested_array_utilities::pool_base({name}.data);"
                       sprintf "%s  for (size_t __fr_i = 0; __fr_i < %s; __fr_i++) { __fr_pool[__fr_i] = static_cast<%s>(rand() %% (int)(%s)); } }"
                           ind poolCount elemCpp (exprToCpp ctx.VarNames modExpr) ]
                 (extentsArr :: allocLines @ fillLines, addVarName binding.Id name ctx)
     | _ ->
         ([refusalErrorLine ind ($"fill_random binding '{name}' is not an array type")], addVarName binding.Id name ctx))


and genCompoundInitBinding (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) : string list * CodeGenContext =
    // The hash equijoin (Blade.Optimize.planEquiJoin, round 3 W3-2): an
    // admitted inline equijoin compound never builds its N x M operands.
    let joined =
        match Blade.Optimize.EquiJoinTable.tryCompound binding.Id with
        | Some jp ->
            let r = genEquiJoinBinding ctx binding jp
            if r.IsNone then
                recordCodegenDecision "hash-join" (bindingCppName binding)
                    (Blade.Effects.Declined "c++ lane: a source or the payload kernel does not render as a stored name here; the as-written six passes run") []
            r
        | None -> None
    match joined with
    | Some emitted -> emitted
    | None ->
    let ind = indentStr ctx
    let name = bindingCppName binding
    // Compound-construction constructor (`let B = compound(dense, mask)`):
    // materialize the compound index from the bool mask (P0,
    // genCompoundIndexFromMask), then scatter the dense array's present
    // leading cells into a compact buffer and bundle a Compound<T, RANK>.
    // The mask covers a LEADING PREFIX of dense's dims (validated by
    // compoundViewType in typecheck); remaining dims fold into trailing_stride.
    //
    // dense and mask are lowered IRVar references (recorded in CompoundInits);
    // exprToCpp yields their in-scope C++ variable names. Both are Array<...>
    // wrappers, so .data is the nested pointer and pool_base flattens to the
    // contiguous row-major pool the scatter walks.
    let (denseExpr, maskExpr) = ctx.CompoundInits[binding.Id]
    // The DENSE operand may be computed in place too -- `compound(W * S, m)`,
    // an elementwise product compounded to a sub-ensemble. exprToCpp cannot
    // run that loop mid-expression (the BL7004 "array-valued elementwise
    // kernel body" refusal; the interpreter evaluated it). Emit it as the
    // binding the user would have written (`let ws = W * S`) ahead of the
    // scatter, exactly like the computed-mask arm below; a let-bound deferred
    // computation is forced the way genMaskBinding forces its source.
    let (densePre, denseName, ctx) = materializeCompoundOperand ctx builder ($"{name}__dense") denseExpr
    // The mask operand may be written INLINE inside compound(...) --
    // `compound(A, mask(A, p))` -- in which case it lowers to a bare
    // IRMask node. exprToCpp cannot render a mask inline (it needs a
    // multi-statement materialization), so it would emit the
    // BLADE_CODEGEN_ERROR sentinel as the "name". Materialize such an
    // inline mask into a Bool presence-array temp first (the same helper
    // the method_for auto-materialize path uses), then feed that temp's
    // name to the index builder. A let-bound mask
    // (`let m = mask(...); compound(A, m)`) arrives as an IRVar and skips
    // this. maskPre is prepended to the emitted lines below.
    //
    // The inline mask's SOURCE can itself be a computation written in place
    // -- `compound(V, mask(A - B, p))`, a mask over an elementwise difference.
    // materializeMaskForm renders its source with exprToCpp, which cannot run
    // a loop mid-expression (an apply in expression position is the BL7004
    // "array-valued elementwise kernel body" refusal), so the program passed
    // `blade check`, ran under the interpreter, and was refused here. Force
    // the source to a temp first, exactly as the let-bound genMaskBinding
    // does (forceDeferredArrayInput: a no-op for a plain array).
    let (maskPre, maskName, ctx) =
        match maskExpr with
        | IRMask (srcExpr, predExpr) when (streamedRank1Of ctx srcExpr).IsSome ->
            // G132 / ST06: an inline mask over a STREAMED source sweeps the
            // store into the Bool temp (not registered, as below)
            let (vn, spec, n, block) = (streamedRank1Of ctx srcExpr).Value
            let tmpName = $"{name}__masksrc"
            (match genStreamedMask ctx ind tmpName vn spec n block predExpr None with
             | Some (stmts, _) -> (stmts, tmpName, ctx)
             | None -> ([ refusalErrorLine ind (cellFunctionRefusal "mask") ], tmpName, ctx))
        | IRMask (srcExpr, predExpr) ->
            let tmpName = $"{name}__masksrc"
            let (forceCode, ctxF, srcExpr') = forceDeferredArrayInput ctx builder ($"{tmpName}__arr") srcExpr
            (match materializeInlineForm emptySubst ctxF.VarNames tmpName (lazy "bool") (IRMask (srcExpr', predExpr)) with
             // Deliberately NOT registered: this temp feeds the COMPOUND index
             // construction below, and compound storage / ownership is owned by
             // a separate workstream (the same reason isFreeableDenseArrayType
             // excludes compound types).
             | Some (stmts, _) -> (forceCode @ (stmts |> List.map (fun s -> ind + s)), tmpName, ctxF)
             | None -> (forceCode, exprToCpp ctxF.VarNames maskExpr, ctxF))
        // A let-bound mask (`let m = mask(...)`, or a Bool map
        // `let m = method_for(k) <@> lambda(v) -> v == 1` that is still
        // deferred) and a COMPUTED mask -- `compound(temp, qc_ok && warm)`, a
        // conjunction of masks, or a Bool map written in place. The index
        // build reads the mask BY NAME, so each is materialized first
        // (materializeCompoundOperand: a no-op for a stored mask).
        | _ -> materializeCompoundOperand ctx builder ($"{name}__masksrc") maskExpr
    // A mask over a COMPOUND (`compound(J, mask(J, p))`, G128) is itself a
    // `Compound<bool, R>` sharing J's index: the index builders below read a
    // mask as a flat Bool pool with `.extents[0]`, so they get a non-owning
    // rank-1 view of its bits (J's present cells in lex order); the dense
    // operand J is read by position through its compact buffer (`.data`).
    let (maskView, maskName) =
        match inferExprType maskExpr with
        | ArrayElem a when isCompoundArrayType a && a.IndexTypes.Length = 1 ->
            let v = $"{name}__maskv"
            ([ $"{ind}size_t {v}_ext[1] = {{ {maskName}.size() }};"
               $"{ind}Array<bool, 1> {v} = {{ {maskName}.data, {v}_ext }};" ], v)
        | _ -> ([], maskName)
    (match binding.Type with
     | ArrayElem arrTy when isCompoundArrayType arrTy ->
         let leadRank =
             arrTy.IndexTypes
             |> List.tryFind (fun ix -> ix.IxKind = IxKCompound)
             |> Option.map (_.Rank)
             |> Option.defaultValue 1
         // G283: THE CONSTRUCTOR'S EXTENT GUARD (BL8011). The scatter walks the
         // MASK's grid and reads the dense operand at the same leading cell, so
         // a dense operand whose leading extents differ from the mask's -- both
         // shaped at run time (`Float64(0..extents(c)) |> compute`), where the
         // checker's index identity has no literal to compare -- would be read
         // past its end. Compared once, after both operands exist and before
         // the index is built or any cell is read; a leading dim whose two
         // extents are equal LITERALS (neither a function parameter) folds
         // away here, as the co-iteration guard's trusted literals do.
         let extentGuard (denseText: int -> string) (maskText: int -> string) : string list =
             let maskSrc = match maskExpr with IRMask (s, _) -> s | other -> other
             [ for d in 0 .. leadRank - 1 do
                 match trustedLiteralExtent ctx denseExpr d, trustedLiteralExtent ctx maskSrc d with
                 | Some a, Some b when a = b -> ()
                 | _ -> yield! extentAgreementGuard ind $"compound(dense, mask) on axis {d}" "the dense operand" (denseText d) "the mask" (maskText d) ]
         let denseExtentText (d: int) =
             match inferExprType denseExpr with
             | ArrayElem a when isCompoundArrayType a -> $"{denseName}.idx->cardinality"
             | _ -> $"{denseName}.extents[{d}]"
         let maskExtentText (d: int) = $"{maskName}.extents[{d}]"
         let elemCpp = elemTypeToCpp arrTy.ElemType
         // The compound array type carries leadRank (compound) + trailing
         // slots; the number of trailing dims = arrTy.IndexTypes.Length - 1.
         let trailingDimCount = arrTy.IndexTypes.Length - 1
         let idxName = $"{name}_idx"
         let (idxLines, _) = genCompoundIndexFromMask false maskName leadRank idxName
         // trail = product of dense.extents[leadRank .. leadRank+trailingDimCount-1]
         // (a packed group of the dense operand is one axis here, over its stored cells: PackedBlocks)
         let blockAxes = arrTy.IndexTypes |> List.filter (fun ix -> ix.IxKind <> IxKCompound)
         let packedBlocks =
             match inferExprType denseExpr with
             | ArrayElem dense -> dense.IndexTypes |> List.exists (fun ix -> ix.Symmetry <> SymNone && ix.Rank >= 2)
             | _ -> false
         let trailTerms =
             [ for d in 0 .. trailingDimCount - 1 ->
                 match packedBlocks, tryEvalIntIR blockAxes[d].Extent with
                 | true, Some n -> $"{n}UL"
                 | _ -> $"{denseName}.extents[{leadRank + d}]" ]
         // The rows of a packed group may stand apart in the pool (an antisymmetric one keeps the room of the
         // cells it has none of), so its blocks are copied through the row pointers.
         let packedCopy (maskText: string) =
             let trailing = match inferExprType denseExpr with ArrayElem dense -> List.skip leadRank dense.IndexTypes | _ -> []
             let lead = [ for d in 0 .. leadRank - 1 -> $"{name}__l{d}" ]
             let extent (ix: IRIndexType) (d: int) = match tryEvalIntIR ix.Extent with Some n -> $"{n}UL" | None -> $"{denseName}.extents[{d}]"
             let bracketed (xs: string list) = xs |> List.map (fun x -> $"[{x}]") |> String.concat ""
             let rec loops (d: int) (axes: IRIndexType list) (at: string list) : string list =
                 match axes with
                 | [] -> [ $"{name}_compact[{name}__to++] = {denseName}.data{bracketed (List.rev at)};" ]
                 | ix :: rest when ix.Rank = 2 ->
                     let b, c = $"{name}__t{d}", $"{name}__t{d + 1}"
                     let first = if ix.Symmetry = SymAntisymmetric then 1 else 0
                     [ $"for (size_t {b} = 0; {b} < {extent ix d}; {b}++)"
                       $"for (size_t {c} = {b} + {first}; {c} < {extent ix d}; {c}++)" ]
                     @ loops (d + 2) rest ($"{c} - {b} - {first}" :: b :: at)
                 | ix :: rest ->
                     let i = $"{name}__t{d}"
                     $"for (size_t {i} = 0; {i} < {extent ix d}; {i}++)" :: loops (d + 1) rest (i :: at)
             let body = loops leadRank trailing (List.rev lead)
             let nest = lead |> List.mapi (fun d l -> $"for (size_t {l} = 0; {l} < {denseName}.extents[{d}]; {l}++)")
             let nest, body = String.concat " " nest, String.concat " " body
             $"{ind}{{ size_t {name}__to = 0; {nest} if ({maskText}.data{bracketed lead}) {{ {body} }} }}"
         let trailExpr = match trailTerms with | [] -> "1" | xs -> String.concat " * " xs
         // The REPRESENTATION decision, for `blade plan` (rule `compound`):
         // a rank-1 mask is the compaction (kept-position table, gather by
         // position, no hash), a rank-k mask its own bits with a count per word.
         let rank1 = (leadRank = 1)
         // Compaction fusion (Blade.Optimize.planCompactionFusion): the mask
         // pass counted (its emitter published the count's name), so the
         // position fill and the value gather are ONE pass here. Every fold
         // planned over this compound resets its handshake first, so a fold
         // reads an accumulator only when THIS emission fed it.
         let folds = Blade.Optimize.CompactionTable.foldsOf binding.Id
         let planHere =
             match Blade.Optimize.CompactionTable.tryCompound binding.Id, maskExpr with
             | Some p, IRVar (mId, _) when mId = p.MaskId && rank1 && trailingDimCount = 0 && maskPre.IsEmpty -> Some p
             | _ -> None
         // G132 / ST06 (lane G item G3): the DENSE operand is a STREAMED
         // rank-1 variable. The mask is stored (its own sweep, above or at its
         // binding); the value gather is one more storage-order sweep of the
         // store, branchless at the cursor exactly as the stored gather: the
         // kept cells land in source order, and no array of the source's
         // values exists. A rank-k mask or trailing dims keep the refusal.
         // stream-mask-replay v1: the mask site skipped the storage, so the
         // replay form is MANDATORY here (a stored-mask fallback would read an
         // undeclared array): anything else is a codegen error
         let replayed =
             match Blade.Optimize.MaskReplayTable.tryCompound binding.Id with
             | Some rp -> rp.Replayed.Value
             | None -> None
         let replayBroken =
             match replayed with
             | Some (cnt, _) ->
                 not (rank1 && trailingDimCount = 0) || (streamedRank1Of ctx denseExpr).IsNone
                 || (planHere |> Option.bind _.CountCpp.Value) <> Some cnt
             | None -> false
         if replayBroken then
             (codegenError ctx ind $"stream-mask-replay: the mask of compound '{name}' was not stored but its compound cannot take the replay form (internal)", addVarName binding.Id name ctx)
         else
         match streamedRank1Of ctx denseExpr with
         | Some (vn, spec, n, block) ->
             if not (rank1 && trailingDimCount = 0) then
                 ([ refusalErrorLine ind $"compound() over the streamed variable '{spec.VarName}' streams a rank-1 compaction with no trailing dims only -- bind it with .read" ], addVarName binding.Id name ctx)
             else
             for f in folds do f.EmittedCpp.Value <- None
             let fused = planHere |> Option.bind _.CountCpp.Value
             let positions = planHere |> Option.forall _.PositionsNeeded
             let pos = if fused.IsSome && positions then Some $"{name}_pos" else None
             let cardExpr = match fused with Some c -> c | None -> $"{idxName}->cardinality"
             let gather (v: string) (i: string) =
                 match replayed with
                 | Some (_, fn) ->
                     // the predicate replayed on the cell; the cursor clamped
                     // to the slack cell, so a store that changed between the
                     // sweeps stays memory-safe until the BL9001 check below
                     [ $"const {elemCpp} {name}_v = {v};"
                       $"const size_t {name}_w = {name}_q < {cardExpr} ? {name}_q : {cardExpr};"
                       $"{name}_compact[{name}_w] = {name}_v;" ]
                     @ (pos |> Option.map (fun p -> [ $"{p}[{name}_w][0] = {i};" ]) |> Option.defaultValue [])
                     @ [ $"{name}_q += (size_t){fn}({name}_v);" ]
                 | None ->
                 [ $"const {elemCpp} {name}_v = {v};"
                   $"{name}_compact[{name}_q] = {name}_v;" ]
                 @ (pos |> Option.map (fun p -> [ $"{p}[{name}_q][0] = {i};" ]) |> Option.defaultValue [])
                 @ [ $"{name}_q += (size_t){name}__mp[{i}];" ]
             let head =
                 match fused, replayed with
                 | Some _, Some _ -> [ $"{ind}size_t {idxName}_grid = {n}UL;" ]
                 | Some _, None -> [ $"{ind}size_t {idxName}_grid = {maskName}.extents[0];" ]
                 | None, _ -> maskPre @ (idxLines |> List.map (fun l -> ind + l))
             let (representation, idxDecl) =
                 match fused, pos with
                 | Some c, Some p ->
                     ("rank-1 compaction (counted in the mask's sweep; kept positions filled in the gather sweep -- compaction fusion; keyed reads by binary search over the kept positions)",
                      [ $"{ind}compound_index_t<1>* {idxName} = new compound_index_t<1>(\"{idxName}\", {idxName}_grid, {c}, {p}); // rank-1 compaction over a stream" ])
                 | Some c, None ->
                     ("rank-1 compaction (counted in the mask's sweep, gathered in one sweep -- compaction fusion; positions elided: the demand census found no consumer that reads them)",
                      [ $"{ind}compound_index_t<1>* {idxName} = new compound_index_t<1>(\"{idxName}\", {idxName}_grid, {c}, compound_index_t<1>::positions_elided); // rank-1 compaction over a stream, positions elided" ])
                 | None, _ -> ("rank-1 compaction (the index built from the stored mask; the values gathered in one sweep of the store)", [])
             let maskWord = if replayed.IsSome then "the mask is NOT stored: the gather replays its predicate (stream-mask-replay v1), its count re-checked (BL9001)" else "the mask is stored (1 byte per cell)"
             recordCodegenDecision "compound" name Blade.Effects.Applied
                 [ $"representation: {representation}"
                   $"the dense operand is the STREAMED variable '{spec.VarName}': the gather is one storage-order sweep of the store ({block} cells per block), branchless at the cursor; {maskWord}; no array of the source's values exists" ]
             let lines =
                 densePre
                 @ [ $"{ind}// compound over the STREAMED variable '{spec.VarName}' (G132 / ST06): the kept cells gathered in one storage-order sweep of the store; the source's values never exist as an array" ]
                 @ head
                 @ (if replayed.IsSome then [] else extentGuard (fun _ -> $"{n}") maskExtentText)
                 @ [ $"{ind}size_t {name}_trail = 1;" ]
                 @ (if replayed.IsSome then [] else [ $"{ind}const bool* {name}__mp = nested_array_utilities::pool_base({maskName}.data);" ])
                 @ (pos |> Option.map (fun p -> [ $"{ind}compound_index_t<1>::IDX* {p} = new compound_index_t<1>::IDX[{cardExpr} + 1];" ]) |> Option.defaultValue [])
                 @ [ $"{ind}{elemCpp}* {name}_compact = new {elemCpp}[{cardExpr} + 1];"
                     $"{ind}size_t {name}_q = 0;" ]
                 @ genStreamedSweep ind name vn spec n block gather
                 @ (if replayed.IsSome then
                        [ $"{ind}if ({name}_q != {cardExpr}) blade_rt::panic(\"BL9001\", \"stream-mask-replay: the gather sweep kept a different number of cells than the count sweep (the streamed store changed during the run; internal invariant)\", nullptr, 0);" ]
                    else [])
                 @ idxDecl
                 @ [ $$"""{{ind}}nested_array_utilities::Compound<{{elemCpp}}, 1> {{name}} { {{name}}_compact, {{idxName}}, {{name}}_trail };""" ]
             registerShapedAlloc name "deallocate_compound" name
             (lines, addVarName binding.Id name ctx)
         | None ->
         // T4c: a companion of a shared selection -- the first one runs the
         // selection's one joint pass and builds the shared index, the others
         // adopt it (their chains were fed there: no reset here).
         let sharedLines =
             match planHere with
             | Some p when p.Shared.IsSome -> genSharedCompanion ctx ind binding name elemCpp denseName maskName p p.Shared.Value
             | _ -> None
         match sharedLines with
         | Some lines -> (densePre @ maskView @ extentGuard denseExtentText maskExtentText @ lines, addVarName binding.Id name ctx)
         | None ->
         // T4a: the mask's pass already gathered (and fed the folds it
         // published); otherwise the folds' handshakes start clean here.
         let gathered = planHere |> Option.bind _.GatherCpp.Value
         if gathered.IsNone then
             for f in folds do f.EmittedCpp.Value <- None
         let fusedCount = planHere |> Option.bind _.CountCpp.Value
         match fusedCount with
         | Some cnt ->
             let positions = planHere |> Option.forall _.PositionsNeeded
             let lines = genFusedCompaction ctx ind name elemCpp denseName maskName cnt folds positions gathered
             registerShapedAlloc name "deallocate_compound" name
             (densePre @ maskView @ extentGuard denseExtentText maskExtentText @ lines, addVarName binding.Id name ctx)
         | None ->
         recordCompoundRepresentation name leadRank trailingDimCount
         let lines =
             densePre
             @ maskPre @ maskView
             @ extentGuard denseExtentText maskExtentText
             @ (idxLines |> List.map (fun l -> ind + l))
             @ [ $"{ind}size_t {name}_trail = {trailExpr};"
                 $"{ind}{elemCpp}* {name}_densepool = nested_array_utilities::pool_base({denseName}.data);"
                 // The `+ 1` is REQUIRED BY the rank >= 2 branchless scatter
                 // and only by it: that form stores unconditionally and lets
                 // the cursor sit at `cardinality` after the last selected
                 // cell, so a trailing unselected cell writes one past the
                 // logical end. One element of slack, never read, is the price
                 // of deleting a branch that mispredicts once per grid cell.
                 // The rank-1 gather by position moves exactly `cardinality *
                 // trail` cells and needs no slack.
                 (if trailTerms.IsEmpty && not rank1 then
                     $"{ind}{elemCpp}* {name}_compact = new {elemCpp}[{idxName}->cardinality * {name}_trail + 1];"
                  else
                     $"{ind}{elemCpp}* {name}_compact = new {elemCpp}[{idxName}->cardinality * {name}_trail];")
                 // rank 1: gather by kept position; rank >= 2: scatter present
                 // leading cells (row-major prefix-popcount)
                 (if packedBlocks then packedCopy maskName
                  else compactScatter { Ind = ind; Name = name; IdxName = idxName; ScalarTrail = trailTerms.IsEmpty; Rank1 = rank1 })
                 $$"""{{ind}}nested_array_utilities::Compound<{{elemCpp}}, {{leadRank}}{{tabulatedTrailArg trailingDimCount}}> {{name}} { {{name}}_compact, {{idxName}}, {{name}}_trail{{tabulatedTrailInit trailTerms}} };""" ]
         // Owns BOTH the compact buffer and the freshly built index. (BL6002
         // restricts compound() to top-level lets today, where the empty
         // scope stack makes this a no-op -- registered anyway so a future
         // lifting of BL6002 inherits correct frees. The idx's grid/pool
         // locals alias the mask; only data + idx are owned.)
         registerShapedAlloc name "deallocate_compound" name
         (lines, addVarName binding.Id name ctx)
     | _ ->
         ([refusalErrorLine ind ($"compound() binding '{name}' is not a CompoundIdx array type")], addVarName binding.Id name ctx))

/// THE HASH EQUIJOIN (Blade.Optimize.planEquiJoin, round 3 W3-2, item T2;
/// plan rule `hash-join v1`): `J = compound(method_for(a1, b1) <@> pk,
/// mask(method_for(a0, b0) <@> lambda(l, r) -> l == r, lambda(e) -> e))`
/// over four stored sources, emitted as
///   1. the CSR over the right keys b0 (blade_join_build_i64, blade_member.h:
///      a counting sort for a small span / a positional key, else the
///      open-addressing key -> bucket map; bucket rows filled FORWARD, so
///      every bucket lists its right rows j ascending);
///   2. the COUNTING pass: each left key's bucket (or -1) kept per row, |J| =
///      the sum of the bucket sizes -- J sized before any store;
///   3. the PROBE: i ascending, every row of the bucket ascending,
///      `compact[q++] = pk(a1[i], b1[j])` -- left-major / right-minor, the
///      compound's lex order;
///   4. J bundled over a CARDINALITY-ONLY compound_index_t<2> (dense extents
///      N x M, cardinality |J|; no tuple table, reverse hash or mask).
/// The N x M payload / Bool / identity-mask pools, the bit vector and the
/// hashed enumeration are never built; J's consumers read its stored buffer.
/// None when a source does not render as a stored name (the as-written
/// passes then run, and the caller records the C++ lane's decline).
and genEquiJoinBinding (ctx: CodeGenContext) (binding: IRBinding) (jp: Blade.Optimize.EquiJoinPlan) : (string list * CodeGenContext) option =
    let ind = indentStr ctx
    let name = bindingCppName binding
    match binding.Type, resolveCallable jp.PayloadKernel with
    | ArrayElem arrTy, Some pk when isCompoundArrayType arrTy && arrTy.IndexTypes.Length = 1 && pk.Captures.IsEmpty ->
        let src (e: IRExpr) = exprToCpp ctx.VarNames e
        let lk, rk, la, ra = src jp.LeftKey, src jp.RightKey, src jp.LeftPay, src jp.RightPay
        let bad (s: string) = s = "" || s.Contains "BLADE_CODEGEN_ERROR" || s.Contains "("
        if bad lk || bad rk || bad la || bad ra then None
        else
        let elemCpp = elemTypeToCpp arrTy.ElemType
        let (wrapperCode, wname) = genCallableWrapper ctx.VarNames $"{name}__pk" pk
        // D3 (ST15): a conjunctive key kernel is re-evaluated on each matched pair.
        let (keyCode, keyTest) =
            match jp.Residual |> Option.bind resolveCallable with
            | Some kc ->
                let (code, kw) = genCallableWrapper ctx.VarNames $"{name}__key" kc
                (code, Some kw)
            | None -> ([], None)
        let positional = match jp.KeyRegime with Blade.Optimize.EquiJoinKeyRegime.JoinPositional _ -> 1 | Blade.Optimize.EquiJoinKeyRegime.JoinDynamic -> 0
        let regime =
            match jp.KeyRegime with
            | Blade.Optimize.EquiJoinKeyRegime.JoinPositional k -> $"positional right keys (Idx<{k}>): counting sort"
            | Blade.Optimize.EquiJoinKeyRegime.JoinDynamic -> "dynamic right keys: counting sort for a small span, else hash (chosen at run time)"
        let i1 = ind + "    "
        let i2 = i1 + "    "
        let i3 = i2 + "    "
        // The `[join] ...` build report (blade_join_note_i64, stderr) is
        // EMITTED only under the COMPILE-TIME instrumentation gate
        // BLADE_JOIN_REPORT (Optimize.joinReportEnabled), and then printed
        // unconditionally by the executable: a run-time switch would be a
        // getenv, whose first call builds the CRT's narrow environment (~4 us
        // measured at the pilot) inside the timed region. BLADE_MEMBER_VERBOSE
        // (the membership builds' run-time switch) is not read here.
        // Emission-only (the exe cache keys on the text); the suite clears it.
        let verbose = Blade.Optimize.joinReportEnabled ()
        // join-aggregate v1: the folds this pass feeds beside the count, each with
        // its own accumulator (`<J>__f<k>`), in J's lex order.
        let sharedFolds =
            match Blade.OptimizeJoinAgg.JoinAggTable.tryJoin binding.Id with
            | None -> []
            | Some plan ->
                plan.Shared |> List.mapi (fun k (id, kernel, seed, ty) ->
                    let acc = $"{name}__f{k}"
                    let t = irTypeToCpp ty
                    let kCode, kw =
                        match resolveCallable kernel with
                        | Some kc -> genCallableWrapper ctx.VarNames acc kc
                        | None -> [ $"#error \"join-aggregate: a fold kernel does not resolve (internal)\"" ], "0"
                    let selCode, sel =
                        match Map.tryFind id plan.Filtered |> Option.bind resolveCallable with
                        | Some pc -> let (c, w) = genCallableWrapper ctx.VarNames $"{acc}__sel" pc in (c, Some w)
                        | None -> ([], None)
                    let decl =
                        match seed with
                        | Some s -> $"{t} {acc} = {exprToCpp ctx.VarNames s};"
                        | None -> $"{t} {acc}{{}}; bool {acc}_first = true;"
                    let step =
                        match seed with
                        | Some _ -> $"{acc} = {kw}({acc}, {name}__v);"
                        | None -> $"if ({acc}_first) {{ {acc} = {name}__v; {acc}_first = false; }} else {acc} = {kw}({acc}, {name}__v);"
                    (kCode @ selCode @ [ decl ], (match sel with Some w -> $"if ({w}({name}__v)) {{ {step} }}" | None -> step)))
        // D3 (ST15): the counting pass counts the matched pairs the residual
        // key kernel keeps (a plain `l == r` adds each bucket's length).
        let feed (deep: string) =
            if sharedFolds.IsEmpty then []
            else
                $"{deep}const {elemCpp} {name}__v = {wname}({name}__la[{name}__i], {name}__pay[{name}__t]);"
                :: (sharedFolds |> List.map (fun (_, step) -> deep + step))
        let countLines =
            match keyTest with
            | None ->
                [ $"{i1}const size_t {name}__len = (size_t)({name}__csr.off[{name}__b + 1] - {name}__csr.off[{name}__b]);"
                  $"{i1}if ({name}__len > {name}__cap - {name}__card) throw std::length_error(\"hash join `{name}`: the relation's cardinality exceeds the largest allocatable buffer\");"
                  $"{i1}{name}__card += {name}__len;" ]
                @ (if sharedFolds.IsEmpty then []
                   else
                       [ $"{i1}const int64_t {name}__hi = {name}__csr.off[{name}__b + 1];"
                         $"{i1}for (int64_t {name}__t = {name}__csr.off[{name}__b]; {name}__t < {name}__hi; {name}__t++) {{" ]
                       @ feed (i1 + "    ") @ [ $"{i1}}}" ])
            | Some kw ->
                [ $"{i1}for (int64_t {name}__t = {name}__csr.off[{name}__b]; {name}__t < {name}__csr.off[{name}__b + 1]; {name}__t++) {{"
                  $"{i1}    if (!{kw}({name}__lk[{name}__i], {name}__rk[{name}__csr.perm[{name}__t]])) continue;"
                  $"{i1}    if ({name}__card == {name}__cap) throw std::length_error(\"hash join `{name}`: the relation's cardinality exceeds the largest allocatable buffer\");"
                  $"{i1}    {name}__card++;" ]
                @ feed (i1 + "    ")
                @ [ $"{i1}}}" ]
        let everyFoldShared =
            match Blade.OptimizeJoinAgg.JoinAggTable.tryJoin binding.Id with
            | Some plan -> plan.Shared.Length = plan.Folds.Length
            | None -> false
        // the right payload in bucket order: the walk reads it straight through
        let feedPrelude =
            if sharedFolds.IsEmpty then []
            else
                [ $"{ind}auto* {name}__pay = new std::remove_cv_t<std::remove_pointer_t<decltype({name}__ra)>>[{name}__m > 0 ? {name}__m : 1];"
                  $"{ind}for (size_t {name}__t = 0; {name}__t < {name}__m; {name}__t++) {name}__pay[{name}__t] = {name}__ra[{name}__csr.perm[{name}__t]];" ]
                @ (sharedFolds |> List.collect fst |> List.map (fun l -> ind + l))
        let storeTest =
            match keyTest with
            | Some kw -> [ $"{i3}if (!{kw}({name}__lk[{name}__i], {name}__rk[{name}__csr.perm[{name}__t]])) continue;" ]
            | None -> []
        let relationLines =
            if (Blade.OptimizeJoinAgg.JoinAggTable.tryJoin binding.Id).IsSome then
                // join-aggregate v1 (Blade.OptimizeJoinAgg, round 4 wave 4 D2): J is
                // never stored -- its folds walk the probe at their own sites, so the
                // CSR stays alive (freed after the last fold) and J is the
                // cardinality-only index over NO buffer (extents(J) reads it).
                [ $"{ind}// join-aggregate v1: `{name}` is never stored -- the counting pass fed {sharedFolds.Length} of its folds, any other walks the probe at its own site"
                  $$"""{{ind}}std::array<size_t, 2> {{name}}_idx_extents = { {{name}}__n, {{name}}__m };"""
                  $"{ind}compound_index_t<2>* {name}_idx = new compound_index_t<2>(\"{name}_idx\", {name}_idx_extents, {name}__card, compound_index_t<2>::cardinality_only); // join-aggregate v1: no relation buffer"
                  $$"""{{ind}}nested_array_utilities::Compound<{{elemCpp}}, 2> {{name}} { nullptr, {{name}}_idx, 1 };""" ]
            else
                [ $"{ind}{elemCpp}* {name}_compact = new {elemCpp}[{name}__card + 1];"
                  $"{ind}{{"
                  $"{i1}size_t {name}__q = 0;"
                  $"{i1}for (size_t {name}__i = 0; {name}__i < {name}__n; {name}__i++) {{"
                  $"{i2}const int64_t {name}__b = blade_join_lookup_i64(&{name}__csr, {name}__lk[{name}__i]);"
                  $"{i2}if ({name}__b < 0) continue;"
                  $"{i2}const int64_t {name}__hi = {name}__csr.off[{name}__b + 1];"
                  $"{i2}for (int64_t {name}__t = {name}__csr.off[{name}__b]; {name}__t < {name}__hi; {name}__t++) {{" ]
                @ storeTest
                @ [ $"{i3}{name}_compact[{name}__q++] = {wname}({name}__la[{name}__i], {name}__ra[{name}__csr.perm[{name}__t]]);"
                    $"{i2}}}"
                    $"{i1}}}"
                    $"{ind}}}"
                    $"{ind}blade_join_free_i64(&{name}__csr);"
                    $$"""{{ind}}std::array<size_t, 2> {{name}}_idx_extents = { {{name}}__n, {{name}}__m };"""
                    $"{ind}compound_index_t<2>* {name}_idx = new compound_index_t<2>(\"{name}_idx\", {name}_idx_extents, {name}__card, compound_index_t<2>::cardinality_only); // hash-join v1: cardinality-only (no tuple table, reverse hash or mask)"
                    $$"""{{ind}}nested_array_utilities::Compound<{{elemCpp}}, 2> {{name}} { {{name}}_compact, {{name}}_idx, 1 };""" ]
        let lines =
            [ $"{ind}// hash-join v1 (Blade.Optimize.planEquiJoin): `{name}` = the equijoin of `{jp.LeftKeyName}` and `{jp.RightKeyName}` -- a stable CSR over the right keys ({regime}), a counting pass sizing the relation, then the left-major / right-minor probe (the compound's lex order); no N x M pool is built"
              $"{ind}const size_t {name}__n = {lk}.extents[0];"
              $"{ind}const size_t {name}__m = {rk}.extents[0];"
              $"{ind}const int64_t* {name}__lk = (const int64_t*)nested_array_utilities::pool_base({lk}.data);"
              $"{ind}const int64_t* {name}__rk = (const int64_t*)nested_array_utilities::pool_base({rk}.data);"
              $"{ind}const auto* {name}__la = nested_array_utilities::pool_base({la}.data);"
              $"{ind}const auto* {name}__ra = nested_array_utilities::pool_base({ra}.data);" ]
            @ (wrapperCode |> List.map (fun l -> ind + l))
            @ (keyCode |> List.map (fun l -> ind + l))
            // The dense extents product N x M the index retains is checked
            // FIRST, ahead of the CSR build (it depends on nothing else).
            @ [ $"{ind}if ({name}__m != 0 && {name}__n > SIZE_MAX / {name}__m) throw std::length_error(\"hash join `{name}`: the dense extents N x M overflow size_t\");"
                $"{ind}blade_join_csr_i64 {name}__csr;"
                $"{ind}if (blade_join_build_i64(&{name}__csr, {name}__rk, (int64_t){name}__m, {positional}) != 0) throw std::bad_alloc();"
                // the COUNTING pass: |J| before any store (the probe looks each
                // left key up again -- no per-row bucket array to allocate).
                // CHECKED: every bucket length is added against the largest
                // element count `new T[card + 1]` can allocate (PTRDIFF_MAX
                // bytes, the slack cell included); an overflow throws
                // std::length_error BEFORE the RELATION's allocation and stores
                // (the program's ordinary BL8005 runtime failure, never UB; the
                // CSR, built just above, is the only allocation before it). The
                // probe stores exactly the counted cells.
                $"{ind}const size_t {name}__cap = (size_t)PTRDIFF_MAX / sizeof({elemCpp}) - 1;"
                $"{ind}size_t {name}__card = 0;" ]
            @ feedPrelude
            @ [ $"{ind}for (size_t {name}__i = 0; {name}__i < {name}__n; {name}__i++) {{"
                $"{i1}const int64_t {name}__b = blade_join_lookup_i64(&{name}__csr, {name}__lk[{name}__i]);"
                $"{i1}if ({name}__b < 0) continue;" ]
            @ countLines
            @ [ $"{ind}}}" ]
            @ (if sharedFolds.IsEmpty then [] else [ $"{ind}delete[] {name}__pay;" ])
            @ (if everyFoldShared then [ $"{ind}blade_join_free_i64(&{name}__csr); // join-aggregate v1: this pass fed every fold of `{name}`" ] else [])
            @ (if verbose then [ $"{ind}blade_join_note_i64(&{name}__csr, \"{name}\", \"{jp.RightKeyName}\", (int64_t){name}__n, (int64_t){name}__card);" ] else [])
            @ relationLines
        (memberUsedCell ()).Value <- true
        jp.EmittedCpp.Value <- true
        if (Blade.OptimizeJoinAgg.JoinAggTable.tryJoin binding.Id).IsSome then
            recordCodegenDecision "join-aggregate" name Blade.Effects.Applied
                [ $"c++ lane: CSR + counting pass at J's site, no relation buffer; that pass feeds {sharedFolds.Length} fold(s), any other walks the probe at its own site" ]
            Some (lines, addVarName binding.Id name ctx)
        else
        recordCodegenDecision "compound" name Blade.Effects.Applied
            [ "representation: the equijoin relation (hash-join v1) -- the compact buffer in lex order over a cardinality-only compound_index_t<2>; no tuple table, no reverse hash, no mask"
              "rank-2 relation over (left row, right row); no trailing dims" ]
        registerShapedAlloc name "deallocate_compound" name
        Some (lines, addVarName binding.Id name ctx)
    | _ -> None

/// A FOLD OF AN UNSTORED EQUIJOIN (join-aggregate v1, Blade.OptimizeJoinAgg,
/// round 4 wave 4 D2): `let s = reduce(J, k[, seed])` walks J's probe at its
/// own site -- i ascending, every row of the left key's bucket ascending
/// (J's lex order) -- feeding `pk(a1[i], b1[j])` into k's chain exactly as the
/// stored J's serial fold did: seeded, from the seed; unseeded, from the first
/// pair's value, BL8003 here when |J| = 0. The planner admitted only folds that
/// keep the serial chain in this build. The last fold frees the CSR.
and genJoinAggFold (ctx: CodeGenContext) (binding: IRBinding) (plan: Blade.OptimizePlans.JoinAggPlan) (jid: IRId) (kernel: IRExpr) (seed: IRExpr option) : string list * CodeGenContext =
    let ind = indentStr ctx
    let name = bindingCppName binding
    match plan.Shared |> List.tryFindIndex (fun (id, _, _, _) -> id = binding.Id), Map.tryFind jid ctx.VarNames with
    | Some k, Some j ->
        let empty = if Map.containsKey binding.Id plan.Filtered then $"{j}__f{k}_first" else $"{j}__card == 0"
        recordCodegenDecision "join-aggregate" name Blade.Effects.Applied [ $"c++ lane: fed by the counting pass of `{j}`" ]
        ([ $"{ind}// join-aggregate v1: `{name}` was folded over the unstored equijoin `{j}` by its counting pass (J's lex order, the serial chain)" ]
         @ (if seed.IsSome then []
            else [ $"{ind}if ({empty}) {{ blade_rt::panic(\"BL8003\", \"reduce: empty array, no reduction possible\", {declPanicArgs ()}); }}" ])
         @ [ $"{ind}{irTypeToCpp binding.Type} {name} = {j}__f{k};" ],
         addVarName binding.Id name ctx)
    | _ ->
    match Blade.Optimize.EquiJoinTable.tryCompound jid, Map.tryFind jid ctx.VarNames, resolveCallable kernel with
    | Some jp, Some j, Some kc ->
        (match resolveCallable jp.PayloadKernel with
         | None -> [ refusalErrorLine ind $"join-aggregate: the payload kernel of `{j}` does not resolve" ], addVarName binding.Id name ctx
         | Some pk ->
             let (_, pkw) = genCallableWrapper ctx.VarNames $"{j}__pk" pk
             let (kCode, kw) = genCallableWrapper ctx.VarNames name kc
             let t = irTypeToCpp binding.Type
             let i1 = ind + "    "
             let i2 = i1 + "    "
             let i3 = i2 + "    "
             let isLast = (plan.Folds |> List.filter (fun id -> plan.Shared |> List.forall (fun (s, _, _, _) -> s <> id)) |> List.last) = binding.Id
             let pair = $"{pkw}({j}__la[{j}__i], {j}__ra[{j}__csr.perm[{j}__t]])"
             let residual =
                 match jp.Residual |> Option.bind resolveCallable with
                 | Some kc ->
                     let (_, kw) = genCallableWrapper ctx.VarNames $"{j}__key" kc
                     [ $"{i3}if (!{kw}({j}__lk[{j}__i], {j}__rk[{j}__csr.perm[{j}__t]])) continue;" ]
                 | None -> []
             // H1 / ST15: a fold over a SELECTION of J feeds only the pairs
             // whose payload the selection's predicate keeps (the stored
             // selection's cells, in J's lex order); its empty test is the
             // selection's, after the walk.
             let filter =
                 match Map.tryFind binding.Id plan.Filtered |> Option.bind resolveCallable with
                 | Some pc ->
                     let (pCode, pw) = genCallableWrapper ctx.VarNames $"{name}__sel" pc
                     Some (pCode, pw)
                 | None -> None
             let (pair, filterLines) =
                 match filter with
                 | Some (_, pw) -> ("__pv", [ $"{i3}const auto __pv = {pair};"; $"{i3}if (!{pw}(__pv)) continue;" ])
                 | None -> (pair, [])
             let (start, step, finish) =
                 match seed with
                 | Some s ->
                     ([ $"{i1}{t} __acc = {exprToCpp ctx.VarNames s};" ], [ $"{i3}__acc = {kw}(__acc, {pair});" ], [])
                 | None when filter.IsSome ->
                     ([ $"{i1}{t} __acc{{}}; bool __first = true;" ],
                      [ $"{i3}if (__first) {{ __acc = {pair}; __first = false; }} else __acc = {kw}(__acc, {pair});" ],
                      [ $"{i1}if (__first) {{ blade_rt::panic(\"BL8003\", \"reduce: empty array, no reduction possible\", {declPanicArgs ()}); }}" ])
                 | None ->
                     ([ $"{i1}if ({j}__card == 0) {{ blade_rt::panic(\"BL8003\", \"reduce: empty array, no reduction possible\", {declPanicArgs ()}); }}"
                        $"{i1}{t} __acc{{}}; bool __first = true;" ],
                      [ $"{i3}if (__first) {{ __acc = {pair}; __first = false; }} else __acc = {kw}(__acc, {pair});" ], [])
             let lines =
                 [ $"{ind}// join-aggregate v1: `{name}` folds the unstored equijoin `{j}` straight from its probe (J's lex order, the serial chain)" ]
                 @ (kCode |> List.map (fun l -> ind + l))
                 @ (match filter with Some (pCode, _) -> pCode |> List.map (fun l -> ind + l) | None -> [])
                 @ [ $"{ind}{t} {name} = [&]() -> {t} {{" ]
                 @ start
                 @ [ $"{i1}for (size_t {j}__i = 0; {j}__i < {j}__n; {j}__i++) {{"
                     $"{i2}const int64_t {j}__b = blade_join_lookup_i64(&{j}__csr, {j}__lk[{j}__i]);"
                     $"{i2}if ({j}__b < 0) continue;"
                     $"{i2}const int64_t {j}__hi = {j}__csr.off[{j}__b + 1];"
                     $"{i2}for (int64_t {j}__t = {j}__csr.off[{j}__b]; {j}__t < {j}__hi; {j}__t++) {{" ]
                 @ residual
                 @ filterLines
                 @ step
                 @ [ $"{i2}}}"
                     $"{i1}}}" ]
                 @ finish
                 @ [ $"{i1}return __acc;"
                     $"{ind}}}();" ]
                 @ (if isLast then [ $"{ind}blade_join_free_i64(&{j}__csr); // join-aggregate v1: the last fold of `{j}`" ] else [])
             recordCodegenDecision "join-aggregate" name Blade.Effects.Applied
                 [ $"c++ lane: the fold walks `{j}`'s probe at its own site" + (if isLast then "; the CSR is freed after it" else "") ]
             (lines, addVarName binding.Id name ctx))
    | _ ->
        ([ refusalErrorLine ind $"join-aggregate: the fold `{name}` lost its join plan (internal)" ], addVarName binding.Id name ctx)

/// The FUSED rank-1 compaction (Blade.Optimize.planCompactionFusion, B4b/c):
/// `cnt` (the mask pass's count) sizes both buffers at m + 1 -- the last cell
/// is the slack the unconditional store needs after the last kept cell, never
/// exposed -- and ONE branchless pass `v = x[i]; y[q] = v; pos[q] = i;
/// q += keep[i]` gathers the values and fills the kept positions, ascending
/// and stable. The index adopts the filled table (dense extent n, cardinality
/// m, the kept positions), so keyed reads, `unhash`, `present` and
/// `prefix_range` see the table the counting constructor built.
///
/// B4c: a planned fold over `y * y` whose form here is the SERIAL chain
/// (BLADE_FP_REPRO=1, or no reorder licence) is fed inside the pass: after
/// every 256-cell block of x, the chain advances over the newly completed
/// cells (index < q -- never the slack cell), the first kept square peeled
/// as the chain's start. Same terms, same order, same operations as the fold
/// over a materialized `y * y` (each product rounded before its add, as a
/// stored product is); the fold's empty check stays at its own declaration.
/// The licensed lane form is not fed here (the fold reads `y.data` at its
/// site); its streaming twin is the cell-epilogue lane state's follow-up.
///
/// Round 3 (compaction fusion v2):
///   * `positions = false` (T4b, the demand census certified no reader): no
///     position buffer and no `pos[q] = i` store; the index is built
///     cardinality-only (dense extent n, cardinality m; every lookup through
///     the absent table is BL9002).
///   * `gathered = Some g` (T4a): the mask's pass already gathered into g's
///     n + 1 buffers (and fed the in-pass chains); this site only adopts
///     them -- unless g carries a run-time guard, when it first runs the B4
///     pass itself while the guard is false (n over the selectivity cap),
///     into the same buffer variables and the same chain accumulators.
and genFusedCompaction (ctx: CodeGenContext) (ind: string) (name: string) (elemCpp: string) (denseName: string) (maskName: string) (cnt: string) (folds: Blade.Optimize.CompactionFoldPlan list) (positions: bool) (gathered: Blade.Optimize.CompactionGatherCpp option) : string list =
    let idxName = $"{name}_idx"
    let i1 = ind + "    "
    // The B4 pass into `compact` / `pos`, feeding `feeds` (accumulator, wrapper).
    let b4Pass (ind: string) (compact: string) (pos: string option) (feeds: (string * string) list) =
        let cell (body: string) =
            [ $"{body}const {elemCpp} {name}_v = {name}_densepool[{name}_i];"
              $"{body}{compact}[{name}_q] = {name}_v;" ]
            @ (pos |> Option.map (fun p -> [ $"{body}{p}[{name}_q][0] = {name}_i;" ]) |> Option.defaultValue [])
            @ [ $"{body}{name}_q += (size_t){idxName}_pool[{name}_i];" ]
        [ $"{ind}{{"
          $"{ind}    size_t {name}_q = 0;" ]
        @ compactionPassLoop (ind + "    ") name $"{name}_i" $"{idxName}_grid" elemCpp compact $"{name}_q" feeds cell
        @ [ $"{ind}}}" ]
    let adopt (compact: string) (pos: string option) (how: string) =
        [ (match pos with
           | Some p -> $"{ind}compound_index_t<1>* {idxName} = new compound_index_t<1>(\"{idxName}\", {idxName}_grid, {cnt}, {p}); // rank-1 compaction, fused: {how}"
           | None -> $"{ind}compound_index_t<1>* {idxName} = new compound_index_t<1>(\"{idxName}\", {idxName}_grid, {cnt}, compound_index_t<1>::positions_elided); // rank-1 compaction, fused, positions elided (no consumer reads them): {how}")
          $$"""{{ind}}nested_array_utilities::Compound<{{elemCpp}}, 1> {{name}} { {{compact}}, {{idxName}}, {{name}}_trail };""" ]
    let posNote = if positions then "keyed reads by binary search over the kept positions" else "positions elided: the demand census found no consumer that reads them"
    match gathered with
    | Some g ->
        let fallback =
            match g.Guard with
            | None -> []
            | Some guard ->
                [ $"{ind}if (!{guard}) {{"
                  $"{i1}// n is over the selectivity cap (BLADE_TILE_TUNE sel_cap): the two-pass form, m + 1 cells per buffer"
                  $"{i1}bool* {idxName}_pool = nested_array_utilities::pool_base({maskName}.data);"
                  $"{i1}{elemCpp}* {name}_densepool = nested_array_utilities::pool_base({denseName}.data);" ]
                @ (g.Pos |> Option.map (fun p -> [ $"{i1}{p} = new compound_index_t<1>::IDX[{cnt} + 1];" ]) |> Option.defaultValue [])
                @ [ $"{i1}{g.Compact} = new {elemCpp}[{cnt} + 1];" ]
                @ b4Pass i1 g.Compact g.Pos g.Feeds
                @ [ $"{ind}}}" ]
        let guardNote = match g.Guard with Some _ -> " while n is within the selectivity cap (else one fill+gather pass at the compound)" | None -> ""
        let feedNote = if g.Feeds.IsEmpty then "" else $"; the serial chain of {g.Feeds.Length} fold(s) over `{name} * {name}` fed per 256-cell block in that pass"
        recordCodegenDecision "compound" name Blade.Effects.Applied
            [ $"representation: rank-1 compaction (counted and gathered in the mask pass -- compaction fusion v2; no hash table; {posNote})"
              $"rank-1 mask over one dense axis; no trailing dims; `{maskName}`'s pass sweeps the source once (per 256-cell block: the predicate, then the gather){guardNote}{feedNote}" ]
        [ $"{ind}// compaction fusion v2 (Blade.Optimize.planCompactionFusion, T4a): `{maskName}`'s own pass counted AND gathered `{name}` (n + 1 private cells per buffer, m + 1 touched); this site adopts them"
          $"{ind}size_t {idxName}_grid = {maskName}.extents[0];"
          $"{ind}size_t {name}_trail = 1;" ]
        @ fallback
        @ adopt g.Compact g.Pos "the buffers the mask pass filled"
    | None ->
    let feeds =
        folds |> List.choose (fun f ->
            if not f.InPass then None
            else
            match resolveCallable f.FoldKernel with
            | Some cl when cl.Params.Length = 2 && not (fpReassocEnabled () && foldReorderLicensed cl) ->
                Some (f, cl)
            | _ -> None)
        |> List.mapi (fun k (f, cl) ->
            let (wrapperCode, wname) = genCallableWrapper ctx.VarNames $"{name}__fold{k}" cl
            (f, $"{name}__fold{k}", wrapperCode, wname))
    if not feeds.IsEmpty then (foldLanesUsedCell ()).Value <- true
    for (f, acc, _, _) in feeds do f.EmittedCpp.Value <- Some acc
    let feedNote =
        if feeds.IsEmpty then "" else $"; the serial chain of {feeds.Length} fold(s) over `{name} * {name}` fed per 256-cell block"
    let pos = if positions then Some $"{name}_pos" else None
    recordCodegenDecision "compound" name Blade.Effects.Applied
        [ (if positions then "representation: rank-1 compaction (kept positions counted in the mask pass and filled in the gather pass -- compaction fusion; no hash table; keyed reads by binary search over the kept positions)"
           else $"representation: rank-1 compaction (counted in the mask pass, gathered in one pass -- compaction fusion; no hash table; {posNote})")
          $"rank-1 mask over one dense axis; no trailing dims; one fill+gather pass{feedNote}" ]
    let what =
        if positions then "gathers the values and fills the kept positions (m + 1 cells each, the slack never exposed)"
        else "gathers the values (m + 1 cells, the slack never exposed; positions elided)"
    [ $"{ind}// compaction fusion (Blade.Optimize.planCompactionFusion): `{maskName}` was counted in its own mask pass; ONE branchless pass {what}"
      $"{ind}size_t {idxName}_grid = {maskName}.extents[0];"
      $"{ind}bool* {idxName}_pool = nested_array_utilities::pool_base({maskName}.data);"
      $"{ind}size_t {name}_trail = 1;"
      $"{ind}{elemCpp}* {name}_densepool = nested_array_utilities::pool_base({denseName}.data);" ]
    @ (pos |> Option.map (fun p -> [ $"{ind}compound_index_t<1>::IDX* {p} = new compound_index_t<1>::IDX[{cnt} + 1];" ]) |> Option.defaultValue [])
    @ [ $"{ind}{elemCpp}* {name}_compact = new {elemCpp}[{cnt} + 1];" ]
    @ (feeds |> List.collect (fun (_, acc, wrapperCode, _) ->
        (wrapperCode |> List.map (fun s -> ind + s)) @ [ $"{ind}{elemCpp} {acc} = {elemCpp}(0);" ]))
    @ b4Pass ind $"{name}_compact" pos (feeds |> List.map (fun (_, acc, _, wn) -> (acc, wn)))
    @ adopt $"{name}_compact" pos "the table this pass filled"

/// A companion of a SHARED SELECTION (Blade.Optimize.planCompactionFusion,
/// T4c): every `y_j = compound(c_j, keep)` over one mask shares ONE
/// `compound_index_t<1>` (`<keep>__sel`) owned by the plan.
///   * the FIRST companion completes the selection: ONE branchless pass over
///     the source axis gathers every companion (`b = keep[i]; v_j[q] =
///     c_j[i]; [pos[q] = i;] q += b`, m + 1 cells per buffer, the slack never
///     exposed) and feeds each companion's in-pass serial chains (B4c) --
///     unless `keep`'s own pass already gathered (T4a, `gather`), when it
///     only runs that pass itself while the run-time cap guard is false --
///     then builds the index from the mask pass's count and the positions
///     (or cardinality-only, positions elided by every companion's census);
///   * every companion's wrapper borrows the index and owns only its own
///     compact data store (`deallocate_compound_shared_index`); in a scoped
///     frame the ONE index-only free would be registered with the last
///     companion -- the plan covers top-level compounds only, and
///     registerShapedAlloc is a no-op at main's top level, so no registration
///     and no free is executed: every planned compound keeps program lifetime.
/// None: the selection is not available here (the mask did not count, a
/// source has no name in scope, or the first companion fell back), and the
/// caller takes its ordinary path -- correct by itself, one index of its own.
and genSharedCompanion (ctx: CodeGenContext) (ind: string) (binding: IRBinding) (name: string) (elemCpp: string) (denseName: string) (maskName: string) (p: Blade.Optimize.CompactionPlan) (s: Blade.Optimize.SharedSelection) : string list option =
    let idx = $"{maskName}__sel"
    let (firstId, _, _) = List.head s.Members
    let (lastId, _, _) = List.last s.Members
    let isLast = binding.Id = lastId
    let companions = s.Members |> List.map (fun (_, n, _) -> $"`{n}`") |> String.concat ", "
    let posNote = if s.PositionsNeeded then "keyed reads by binary search over the shared kept positions" else "positions elided: no companion's census found a reader"
    let wrap (compact: string) (how: string) =
        registerShapedAlloc name "deallocate_compound_shared_index" name
        if isLast then registerShapedAlloc idx "deallocate_compound_index_only" idx
        recordCodegenDecision "compound" name Blade.Effects.Applied
            [ $"representation: rank-1 compaction sharing `{maskName}`'s ONE selection index with {s.Members.Length} companions ({companions}) -- compaction fusion v2, T4c; no hash table; {posNote}"
              $"{how}; `{name}` owns its compact data store only; the index is the plan's (no companion frees it; at main's top level no free is executed: program lifetime)" ]
        [ $"{ind}size_t {name}_trail = 1;"
          $"{ind}compound_index_t<1>* {name}_idx = {idx}; // the shared selection's index: owned by the plan, borrowed by `{name}`"
          $$"""{{ind}}nested_array_utilities::Compound<{{elemCpp}}, 1> {{name}} { {{compact}}, {{idx}}, {{name}}_trail };""" ]
        @ (if isLast then
               [ $"{ind}// T4c lifetime: `{idx}` is owned by the plan, never by a companion (each owns only its own data: deallocate_compound_shared_index); in a scoped frame its ONE index-only free (deallocate_compound_index_only({idx})) would be registered here, with the last companion `{name}` -- the plan covers top-level compounds only, and main's top level has no scope, so no registration and no free is executed: program lifetime" ]
           else [])
    if binding.Id <> firstId then
        match s.BuiltCpp.Value with
        | Some b when b.Index.IsSome && b.Compacts.ContainsKey binding.Id ->
            Some ([ $"{ind}// compaction fusion v2, shared selection (T4c): `{name}`'s cells were gathered by the selection's one pass; its wrapper adopts its own buffer and the shared index" ]
                  @ wrap (b.Compacts[binding.Id]) "gathered by the shared selection's one pass (complete before the first companion was bound)")
        | _ -> None
    else
    match p.CountCpp.Value with
    | None -> None
    | Some cnt ->
    let srcs =
        s.Members |> List.mapi (fun j (cid, _, src) ->
            let srcName = if cid = binding.Id then Some denseName else Map.tryFind src ctx.VarNames
            (cid, j, srcName, elemTypeToCpp (s.ElemTypes[cid])))
    // FAIL CLOSED: the joint pass reads every source's pool BY NAME here, so
    // a source this emission still holds as a deferred computation (a name
    // with no pool behind it) takes the ordinary per-compound path instead --
    // never forcing a later companion's operand early (its producer may fail).
    // The planner's storage proof makes this unreachable; it is checked anyway.
    if srcs |> List.exists (fun (_, _, n, _) -> n.IsNone)
       || s.Members |> List.exists (fun (_, _, src) -> ctx.DeferredComputations.ContainsKey src) then None
    else
    let built = s.BuiltCpp.Value |> Option.filter _.AtMask
    let bufOf (cid: IRId) (j: int) =
        match built with
        | Some b when b.Compacts.ContainsKey cid -> b.Compacts[cid]
        | _ -> $"{idx}_v{j}"
    let pos =
        match built with
        | Some b -> b.Pos
        | None -> if s.PositionsNeeded then Some $"{idx}_pos" else None
    let i1 = ind + "    "
    // The joint pass into the given buffers (declared or not), feeding `feeds`.
    let jointPass (ind: string) (declare: bool) (feeds: (string * string * string) list) =
        let i1 = ind + "    "
        let posTy = if declare then "compound_index_t<1>::IDX* " else ""
        let tyOf (e: string) = if declare then e + "* " else ""
        [ $"{ind}bool* {idx}_pool = nested_array_utilities::pool_base({maskName}.data);" ]
        @ (srcs |> List.map (fun (_, j, n, e) -> $"{ind}{e}* {idx}_d{j} = nested_array_utilities::pool_base({n.Value}.data);"))
        @ (pos |> Option.map (fun pv -> [ $"{ind}{posTy}{pv} = new compound_index_t<1>::IDX[{cnt} + 1];" ]) |> Option.defaultValue [])
        @ (srcs |> List.map (fun (cid, j, _, e) -> $"{ind}{tyOf e}{bufOf cid j} = new {e}[{cnt} + 1];"))
        @ [ $"{ind}{{"
            $"{i1}size_t {idx}_q = 0;" ]
        @ compactionPassLoopMulti i1 idx $"{idx}_i" $"{idx}_grid" $"{idx}_q" feeds (fun body ->
            (srcs |> List.map (fun (cid, j, _, _) -> $"{body}{bufOf cid j}[{idx}_q] = {idx}_d{j}[{idx}_i];"))
            @ (pos |> Option.map (fun pv -> [ $"{body}{pv}[{idx}_q][0] = {idx}_i;" ]) |> Option.defaultValue [])
            @ [ $"{body}{idx}_q += (size_t){idx}_pool[{idx}_i];" ])
        @ [ $"{ind}}}" ]
    let passLines, how =
        match built with
        | Some b ->
            let fallback =
                match b.Guard with
                | None -> []
                | Some guard ->
                    [ $"{ind}if (!{guard}) {{"
                      $"{i1}// n is over the selectivity cap (BLADE_TILE_TUNE sel_cap): the joint pass here, m + 1 cells per buffer" ]
                    @ jointPass i1 false b.Feeds
                    @ [ $"{ind}}}" ]
            ([ $"{ind}// compaction fusion v2, shared selection (T4c + T4a): `{maskName}`'s own pass counted AND gathered the {s.Members.Length} companions; the first companion completes the shared index"
               $"{ind}size_t {idx}_grid = {maskName}.extents[0];" ]
             @ fallback,
             (match b.Guard with
              | Some _ -> $"gathered in `{maskName}`'s mask pass (T4a) while n is within the selectivity cap, else by the joint pass at `{name}`"
              | None -> $"gathered in `{maskName}`'s mask pass (T4a)"))
        | None ->
            // every companion's in-pass serial chains (B4c), each over its own buffer
            let feeds =
                srcs |> List.collect (fun (cid, j, _, _) ->
                    Blade.Optimize.CompactionTable.foldsOf cid |> List.choose (fun f ->
                        if not f.InPass then None
                        else
                        match resolveCallable f.FoldKernel with
                        | Some cl when cl.Params.Length = 2 && not (fpReassocEnabled () && foldReorderLicensed cl) -> Some (f, cl, bufOf cid j)
                        | _ -> None))
                |> List.mapi (fun k (f, cl, buf) ->
                    let (wrapperCode, wname) = genCallableWrapper ctx.VarNames $"{idx}__fold{k}" cl
                    (f, $"{idx}__fold{k}", wrapperCode, wname, buf))
            if not feeds.IsEmpty then (foldLanesUsedCell ()).Value <- true
            for (f, acc, _, _, _) in feeds do f.EmittedCpp.Value <- Some acc
            let feedNote = if feeds.IsEmpty then "" else $"; the serial chain of {feeds.Length} fold(s) fed per 256-cell block"
            let posWhat = if pos.IsSome then " and fills the shared kept positions" else " (positions elided)"
            ([ $"{ind}// compaction fusion v2, shared selection (T4c): `{maskName}` was counted in its own mask pass; ONE branchless pass gathers its {s.Members.Length} companions ({companions}){posWhat}, m + 1 cells per buffer, the slack never exposed"
               $"{ind}size_t {idx}_grid = {maskName}.extents[0];" ]
             @ (feeds |> List.collect (fun (_, acc, wrapperCode, _, _) ->
                    (wrapperCode |> List.map (fun l -> ind + l)) @ [ $"{ind}double {acc} = double(0);" ]))
             @ jointPass ind true (feeds |> List.map (fun (_, acc, _, wn, buf) -> (acc, wn, buf))),
             $"gathered by the shared selection's one joint pass at `{name}`{feedNote}")
    let idxLine =
        match pos with
        | Some pv -> $"{ind}compound_index_t<1>* {idx} = new compound_index_t<1>(\"{idx}\", {idx}_grid, {cnt}, {pv}); // the SHARED selection index (T4c): one build for {s.Members.Length} companions, owned by the plan"
        | None -> $"{ind}compound_index_t<1>* {idx} = new compound_index_t<1>(\"{idx}\", {idx}_grid, {cnt}, compound_index_t<1>::positions_elided); // the SHARED selection index (T4c), positions elided: one build for {s.Members.Length} companions, owned by the plan"
    s.BuiltCpp.Value <-
        Some { Blade.Optimize.SharedSelectionCpp.Index = Some idx
               Blade.Optimize.SharedSelectionCpp.Compacts = srcs |> List.map (fun (cid, j, _, _) -> (cid, bufOf cid j)) |> Map.ofList
               Blade.Optimize.SharedSelectionCpp.Pos = pos
               Blade.Optimize.SharedSelectionCpp.Guard = (match built with Some b -> b.Guard | None -> None)
               Blade.Optimize.SharedSelectionCpp.Feeds = (match built with Some b -> b.Feeds | None -> [])
               Blade.Optimize.SharedSelectionCpp.AtMask = built.IsSome }
    Some (passLines @ [ idxLine ] @ wrap (bufOf binding.Id (srcs |> List.findIndex (fun (cid, _, _, _) -> cid = binding.Id))) how)

and genSparseInitBinding (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) : string list * CodeGenContext =
    let ind = indentStr ctx
    let name = bindingCppName binding
    // Sparse-construction constructor (`let S = sparse(values, keys)`):
    // materialize the sparse index from the keys source (genSparseIndexFromKeys
    // -- static literal table or runtime tuple-array loop), then copy the values
    // buffer straight into a compact pool. NO scatter: the values arrive
    // already in key order -- that is the builder's contract, and the reason
    // this is a flat pool copy where genCompoundInitBinding needs compactScatter.
    //
    // Trailing dims (values rank > 1, mirroring the compound builder's
    // leading-prefix rule): values.extents[0] is the key axis and the REMAINING
    // extents fold into trailing_stride, so each key owns a contiguous block of
    // `trail` elements. The copy walks the flattened pool (pool_base), which is
    // exactly the key-major layout the Sparse wrapper indexes.
    // A |values| != |keys| mismatch panics at runtime (BL8001).
    let valuesExpr = ctx.SparseInits[binding.Id]
    // values that are a waiting map, named or written in place, are computed first, as a compound's are
    let (valuesPre, valuesName, ctx) = materializeCompoundOperand ctx builder ($"{name}__values") valuesExpr
    // and so are keys that are a named waiting map
    let (keysPre, ctx) =
        match binding.Type with
        | ArrayElem arrTy ->
            arrTy.IndexTypes
            |> List.choose (fun ix -> match ix.Extent with IRSparseKeys (SkRuntime (IRVar (kid, _), _)) -> Some kid | _ -> None)
            |> forceDeferredBindingIds ctx builder ($"{name}__keys")
        | _ -> ([], ctx)
    (match binding.Type with
     | ArrayElem arrTy when isSparseArrayType arrTy ->
         let sparseIx = arrTy.IndexTypes |> List.find (fun ix -> ix.IxKind = IxKSparse)
         let leadRank = sparseIx.Rank
         let elemCpp = elemTypeToCpp arrTy.ElemType
         // Trailing dim count = slots after the sparse head (the key axis
         // consumed values dim 0, so these are values dims 1..).
         let trailingDimCount = arrTy.IndexTypes.Length - 1
         let idxName = $"{name}_idx"
         let idxLines =
             match sparseIx.Extent with
             | IRSparseKeys ((SkStatic _ | SkDomain _) as src) -> genSparseIndexFromKeys src None leadRank idxName
             | IRSparseKeys (SkRuntime (IRVar (kid, _), _) as src) ->
                 genSparseIndexFromKeys src (Map.tryFind kid ctx.VarNames) leadRank idxName
             | _ -> [ refusalErrorLine "" ($"sparse() binding '{name}': keys source is not a SparseIdx extent") ]
         let trailTerms =
             [ for d in 1 .. trailingDimCount -> $"{valuesName}.extents[{d}]" ]
         let trailExpr = match trailTerms with | [] -> "1" | xs -> String.concat " * " xs
         let lines =
             (idxLines |> List.map (fun l -> ind + l))
             @ [ $"{ind}if ({valuesName}.extents[0] != {idxName}->cardinality) {{ blade_rt::panic(\"BL8001\", \"sparse(values, keys): values length does not match key count\", {(declPanicArgs ())}); }}"
                 $"{ind}size_t {name}_trail = {trailExpr};"
                 $"{ind}{elemCpp}* {name}_valpool = nested_array_utilities::pool_base({valuesName}.data);"
                 $"{ind}{elemCpp}* {name}_compact = new {elemCpp}[{idxName}->cardinality * {name}_trail];"
                 $"{ind}for (size_t __r = 0; __r < {idxName}->cardinality * {name}_trail; __r++) {name}_compact[__r] = {name}_valpool[__r];"
                 $$"""{{ind}}nested_array_utilities::Sparse<{{elemCpp}}, {{leadRank}}{{tabulatedTrailArg trailingDimCount}}> {{name}} { {{name}}_compact, {{idxName}}, {{name}}_trail{{tabulatedTrailInit trailTerms}} };""" ]
         // Owns BOTH the compact buffer and the freshly built index.
         registerShapedAlloc name "deallocate_sparse" name
         (valuesPre @ keysPre @ lines, addVarName binding.Id name ctx)
     | _ ->
         ([refusalErrorLine ind ($"sparse() binding '{name}' is not a SparseIdx array type")], addVarName binding.Id name ctx))


/// Rearrangement combinators (group_by, sort, mask, transpose, decompact,
/// intersect, union, unique, array negate/conjugate) index their array
/// inputs by NAME in the emitted C++, so they need a MATERIALIZED input.
/// An input that is still an unforced computation -- a deferred binding
/// (only a "<deferred computation>" comment in the C++), or an inline
/// computation node -- is forced here first, exactly as |> compute would
/// force it. Returns (forceCode, ctx', expr') where expr' names the
/// materialized array; callers rebuild their form node from expr' before
/// rendering. `tmpBase` names the synthetic temporary when the input is an
/// inline computation (and is the fallback name for a deferred binding
/// missing from VarNames); pass a distinct base per input slot.
/// The C++ holder name of a force of a deferred binding (G190 (b)): inside a
/// function body (bodyForceNamesCell non-empty) a name an earlier force of
/// THIS body already declared takes a fresh holder, so a map the body
/// re-evaluates per reading statement (G75) never redeclares its holder; the
/// first force keeps the plain name, a re-force takes `__bfh<id>_<name>`. At
/// main's top level the name is kept.
and bodyForceHolderName (builder: IRBuilder) (name: string) : string =
    match (bodyForceNamesCell ()).Value with
    | top :: _ ->
        // a compiler-reserved `__bfh<id>_` stem: the bare `<name>__p<id>`
        // could be a user parameter's spelling (Codex design review round 2)
        let rec fresh () =
            let n = $"__bfh{builder.FreshId()}_{name}"
            if top.Contains n then fresh () else n
        let chosen = if top.Contains name then fresh () else name
        top.Add chosen |> ignore
        chosen
    | [] -> name

// WALKER: whitelist -- forces a deferred name (an alias through its source first), an inline computation or an inline deferred wrapper into storage; default = the operand is already stored (a name that is not deferred, a literal, a call result, a view of a stored array), and an inline object_for application renders through exprToCppCore, which refuses a loop object used as a value
and forceDeferredArrayInput (ctx: CodeGenContext) (builder: IRBuilder) (tmpBase: string) (expr: IRExpr) : string list * CodeGenContext * IRExpr =
    match expr with
    | IRVar (srcId, ty) when Map.containsKey srcId ctx.DeferredComputations
                             && Map.containsKey srcId ctx.DeferredAliasOf ->
        // A DEFERRED ALIAS (`let g2 = g`; gap G60): the alias is the same
        // deferred value as its source, so forcing it forces the SOURCE under
        // its own name first (recursively, for a chain of aliases; a source
        // some earlier use already forced is simply stored), then binds the
        // alias through the ordinary alias path over the now-stored source --
        // the assignable deep copy (genVarAliasBinding), so a later element
        // write through either name is not seen through the other. At main's
        // top level both join the auto-print list, as the interpreter's force
        // and the llvm lane's markForced record them.
        let rootId = ctx.DeferredAliasOf[srcId]
        let srcName = Map.tryFind srcId ctx.VarNames |> Option.defaultValue tmpBase |> bodyForceHolderName builder
        let (rootCode, ctxR, _) = forceDeferredArrayInput ctx builder ($"{tmpBase}__src") (IRVar (rootId, ty))
        noteDeferredStored srcId
        let ctxR = { ctxR with DeferredComputations = Map.remove srcId ctxR.DeferredComputations
                               DeferredAliasOf = Map.remove srcId ctxR.DeferredAliasOf }
        let aliasBinding = { Id = srcId; Name = srcName; Type = ty; Value = IRVar (rootId, ty); IsConst = false; IsMutable = true }
        let (code, ctx1) = genVarAliasBinding ctxR aliasBinding builder rootId
        if ctx.Indent = 0 then
            let cell = forcedDeferredIdsCell ()
            cell.Value <- Set.add srcId cell.Value
        (rootCode @ code @ [""], ctx1, expr)
    | IRVar (srcId, _) when Map.containsKey srcId ctx.DeferredComputations && (memoSlotServing srcId ctx.MemoCallable).IsSome ->
        // A PRIVATE force the private memo serves (decision 6, private-memo v1):
        // the slot, filled at the first executed use, read in place or copied
        memoServedForce ctx builder (memoSlotServing srcId ctx.MemoCallable).Value srcId tmpBase
    | IRVar (srcId, ty) when Map.containsKey srcId ctx.DeferredComputations ->
        // Materialize under the deferred binding's own name, then drop it
        // from the deferred map: later consumers (including a second
        // rearrangement over the same binding) must see the materialized
        // array, not re-force it into a C++ redefinition.
        let srcName = Map.tryFind srcId ctx.VarNames |> Option.defaultValue tmpBase |> bodyForceHolderName builder
        let matBinding = { Id = srcId; Name = srcName; Type = ty; Value = IRCompute (IRVar (srcId, ty)); IsConst = true; IsMutable = false }
        let (code, ctx1) = genBinding ctx matBinding builder
        let ctx1 = { ctx1 with DeferredComputations = Map.remove srcId ctx1.DeferredComputations }
        noteDeferredStored srcId
        // A module-level binding materialized here at main's top level joins
        // the auto-print list (genPrintStatements consults the cell); a
        // nested-scope force (Indent > 0) stays block-scoped and unprintable.
        if ctx.Indent = 0 then
            let cell = forcedDeferredIdsCell ()
            cell.Value <- Set.add srcId cell.Value
        // THE MODULE-LEVEL FORCE of a memoized map (private-memo v1, EMISSION.md
        // section 2): main's top level, never a callable body. It prints as
        // before; its cells also fill the slot when no private use filled it
        // first (a copy: main's binding keeps its own pool, so nothing main does
        // with the name -- a move, a reuse -- can reach the slot).
        let copyIn =
            match memoSlotOf srcId with
            | Some slot when ctx.Indent = 0 && ctx.MemoCallable.IsNone ->
                let ind = indentStr ctx
                let srcCpp = Map.tryFind srcId ctx1.VarNames |> Option.defaultValue srcName
                [ $"{ind}// private-memo v1: the module-level force of `{slot.Plan.MapName}` fills its slot" ]
                @ memoGuarded ind slot (memoStoreInto (ind + (if slot.Locked then "            " else "    ")) slot srcCpp ctx1.VarNames)
            | _ -> []
        (code @ copyIn @ [""], ctx1, expr)
    | IRApplyCombinator _ | IRComposeApply _ | IRParallel _ | IRFusion _ | IRFunctorMap _ | IRComposeMeth _ | IRBind _ | IRCompute _
    // the deferred wrappers too (round K, lane k10b): `transpose(guard(p, a),
    // [0, 1])` rendered the guard as a C++ ternary over an array (BL9002)
    | IRGuard _ | IRChoice _ | IRFallback _ | IRZip _ | IRSequence _ ->
        // Inline computation as the array argument: materialize into a
        // synthetic temporary and rearrange over that.
        let tmpId = builder.FreshId()
        // a stage over an array is an array (stagedArrayType; IR.typeOf says
        // the stage's scalar return type), and so is the temporary's reference
        let ty = match stagedArrayType ctx (IRCompute expr) with Some t -> t | None -> inferExprType expr
        let matBinding = { Id = tmpId; Name = tmpBase; Type = ty; Value = IRCompute expr; IsConst = true; IsMutable = false }
        let (code, ctx1) = genBinding ctx matBinding builder
        (code @ [""], ctx1, IRVar (tmpId, ty))
    | _ -> ([], ctx, expr)

/// THE PRIVATE MEMO'S FILL (decision 6, private-memo v1; m_scratch EMISSION.md
/// section 3), at `ctx`'s indentation: the guarded block that, the first time
/// control reaches it, evaluates deferred value `fillId` (a member of the slot's
/// alias class, deferred in `ctx`) exactly as a private force evaluates it --
/// into a temporary inside its own allocation frame, so the temporaries it makes
/// are freed at the block's end -- and copies the cells into the slot. A failing
/// producer fails inside the block, at the use that runs it, and leaves the flag
/// unset (the run ends there). Nothing of the fill's context leaves the block
/// (the maps it forces are declared inside it), so the caller's context is
/// unchanged.
and memoFillLines (ctx: CodeGenContext) (builder: IRBuilder) (slot: MemoSlot) (fillId: IRId) : string list =
    let ind = indentStr ctx
    let depth = if slot.Locked then 3 else 1
    let bodyInd = ind + String.replicate depth "    "
    let ty = slot.Type
    let tmp : IRBinding =
        { Id = builder.FreshId(); Name = $"{slot.Slot}_fill"; Type = ty; Value = IRCompute (IRVar (fillId, ty)); IsConst = true; IsMutable = false }
    let allocDepth = allocScopeDepth ()
    pushAllocScope SLoop Set.empty
    let mark = Blade.Effects.Decisions.mark ()
    // the slot outlives the function whose body fills it
    let framePools = (emission ()).Scope.FramePools
    (emission ()).Scope.FramePools <- None
    let body =
        try
            setAllocOwner (Some tmp.Id)
            // the map's own force inside its fill evaluates it (never its own slot)
            let (code, ctxF) = withMemoFilling slot (fun () -> genBinding { ctx with Indent = ctx.Indent + depth } tmp builder)
            let tmpCpp = Map.tryFind tmp.Id ctxF.VarNames |> Option.defaultValue (bindingCppName tmp)
            // A DENSE slot TAKES the fill's pool when the fill's frame tracks it as
            // the temporary's own plain dense allocation (owner, routine and
            // template arguments the slot's free uses, not spared or escaping):
            // the pool moves into the slot and is not freed here, so the cells are
            // written once and never copied. Anything else is copied (memoStoreInto).
            let densePoolArgs = $"typename promote<{slot.Elem}, {slot.Rank}>::type, nullptr"
            let movable =
                not slot.Compact
                && (match currentAllocScope () with
                    | Some frame ->
                        (match frame.Allocs |> List.filter (fun a -> trackedAllocName a = tmpCpp) with
                         | [ PoolAlloc (_, "deallocate", args, None, Some owner) ] ->
                             args = densePoolArgs && owner = tmp.Id
                             && not (frame.Escapes.Contains tmp.Id) && not (frame.SuppressNames.Contains tmpCpp)
                         | _ -> false)
                    | None -> false)
            let store =
                if movable then
                    spareReusedBacking tmpCpp
                    [ $"{bodyInd}for (size_t __blade_memo_r = 0; __blade_memo_r < {slot.Rank}; __blade_memo_r++) {slot.Ext}[__blade_memo_r] = {tmpCpp}.extents[__blade_memo_r];"
                      $"{bodyInd}{slot.Slot} = {{ {tmpCpp}.data, {slot.Ext} }};" ]
                else memoStoreInto bodyInd slot tmpCpp ctxF.VarNames
            code @ store @ popAllocScopeFrees bodyInd
        finally
            (emission ()).Scope.FramePools <- framePools
            truncateAllocScopeStack allocDepth
    memoFillDecisionsAsMap mark slot
    memoGuarded ind slot body

/// The decisions the fill recorded about the emitter's own names (the fill
/// temporary `__blade_memoN_fill`, its copy) are the map's -- its storage, its
/// BLAS route, as a private force records them -- so they are re-recorded under
/// the map's name at the map's binding (the collector keeps each decision once,
/// so a second fill of the same slot adds nothing). Decisions before `mark`, and
/// the fill's decisions about anything else, keep their place and subject.
and memoFillDecisionsAsMap (mark: int) (slot: MemoSlot) : unit =
    if Blade.Effects.Decisions.active () && Blade.Effects.Decisions.mark () > mark then
        let all = Blade.Effects.Decisions.drain ()
        all |> List.iteri (fun k d ->
            Blade.Effects.Decisions.record
                (if k >= mark && d.Subject.StartsWith (slot.Slot + "_") then
                    { d with Subject = slot.Plan.MapName; Span = slot.Plan.MapSpan }
                 else d))

/// Copy the stored array `src` (a C++ name) into the slot. A dense pool copies
/// through memoStoreLines. A COMPACT pool (lead ruling L25) is copied by the
/// stored-copy form of its own storage kind (materializeArrayCopyForm: the same
/// allocate / count_leaves / SYMM-mask choice a `let mut a = Z` copy makes, signs
/// and conjugation as the stored pool has them), and the copy's pool and extents
/// move into the slot; the first such copy records the slot's free (the routine
/// that storage kind's allocate pairs with).
and memoStoreInto (ind: string) (slot: MemoSlot) (src: string) (names: Map<IRId, string>) : string list =
    if not slot.Compact then memoStoreLines ind slot src else
    let srcRef = -1_000_000 - slot.Plan.MapId
    let copyName = slot.Slot + "_copy"
    match materializeArrayCopyForm emptySubst (Map.add srcRef src names) copyName slot.Elem (IRVar (srcRef, slot.Type)) with
    | Some (stmts, [ MatPoolSpec (_, spec, elem, rank, symm, extName, owned) ]) ->
        (if slot.Free.Value = "" then
            match deallocArgsFor spec elem rank symm extName with
            | Ok (routine, args) -> slot.Free.Value <- $"{routine}<{args}>"
            | Error why -> Blade.Failure.internalError "C++ emitter (private memo)" $"a compact slot with no free routine: {why}")
        (stmts |> List.map (fun s -> ind + s))
        @ [ $"{ind}for (size_t __blade_memo_r = 0; __blade_memo_r < {slot.Rank}; __blade_memo_r++) {slot.Ext}[__blade_memo_r] = {copyName}.extents[__blade_memo_r];"
            $"{ind}{slot.Slot} = {{ {copyName}.data, {slot.Ext} }};" ]
        @ (match owned with Some o -> [ $"{ind}delete[] {o};" ] | None -> [])
    | _ -> Blade.Failure.internalError "C++ emitter (private memo)" "a compact slot type with no stored-copy form"

/// A deep copy of a filled slot under the C++ name `name`, owned by the body.
and memoCopyLines (ctx: CodeGenContext) (builder: IRBuilder) (slot: MemoSlot) (name: string) : string list =
    let ind = indentStr ctx
    let slotRef = builder.FreshId()
    match materializeArrayCopyForm emptySubst (Map.add slotRef slot.Slot ctx.VarNames) name slot.Elem (IRVar (slotRef, slot.Type)) with
    | Some (stmts, allocs) ->
        registerMaterializedAllocs allocs
        [ $"{ind}// private-memo v1: `{slot.Plan.MapName}` read through a copy of its slot (the value escapes here)" ]
        @ (stmts |> List.map (fun s -> ind + s))
    | None -> Blade.Failure.unreachable "C++ emitter (private memo)" "a dense slot type with no copy form"

/// `let c = g |> compute` in a function the memo of g serves: the slot, filled if it is
/// not yet, copied into an array of c's own.
and memoSlotCopy (ctx: CodeGenContext) (builder: IRBuilder) (slot: MemoSlot) (srcId: IRId) (name: string) : string list =
    let fill = if slot.Eager then [] else memoFillLines ctx builder slot srcId
    let copy = memoCopyLines ctx builder slot name
    noteDeferredStored srcId
    fill @ copy

/// A PRIVATE FORCE SERVED BY THE MEMO (forceDeferredArrayInput's memo arm): the
/// slot is filled if it is not yet, then the use's holder -- under the name the
/// private force would declare -- reads it IN PLACE (a wrapper over the slot's
/// pool, never registered for a free: the slot lives to the end of main) or, when
/// the plan says a use of the map in this callable escapes or may write it
/// (`mustCopyIn`), is a DEEP COPY of the slot owned by the body like the private
/// force's array was (freed at the body's exit, spared when returned).
and memoServedForce (ctx: CodeGenContext) (builder: IRBuilder) (slot: MemoSlot) (srcId: IRId) (tmpBase: string) : string list * CodeGenContext * IRExpr =
    let ind = indentStr ctx
    let ty = slot.Type
    // an EAGER slot was filled at the map's binding: no fill path, no test
    let fill = if slot.Eager then [] else memoFillLines ctx builder slot srcId
    let srcName = Map.tryFind srcId ctx.VarNames |> Option.defaultValue tmpBase |> bodyForceHolderName builder
    // in place only for a listed callable the plan says may read it so; main's
    // statements and an unlisted callable (an eager slot serves them too) copy
    let copy =
        match ctx.MemoCallable with
        | Some c when slot.Served.Contains c -> slot.CopyIn.Contains c
        // another slot's fill reads it: that producer writes and keeps nothing
        | _ when memoFillActive () -> false
        | _ -> true
    let holder =
        if copy then
            memoCopyLines ctx builder slot srcName
        else
            [ $"{ind}{slot.CppType} {srcName} = {slot.Slot};  // private-memo v1: `{slot.Plan.MapName}` read in place from its slot" ]
    noteDeferredStored srcId
    // a module-level force at main's top level prints, as the force it replaces
    if ctx.Indent = 0 && ctx.MemoCallable.IsNone then
        let cell = forcedDeferredIdsCell ()
        cell.Value <- Set.add srcId cell.Value
    let ctx' = addVarName srcId srcName { ctx with DeferredComputations = Map.remove srcId ctx.DeferredComputations }
    (fill @ holder @ [""], ctx', IRVar (srcId, ty))

/// One operand of `compound(dense, mask)` (genCompoundInitBinding), which the
/// index build and the scatter read BY NAME. Returns (code, C++ name, ctx').
///   - a let-bound operand still DEFERRED is materialized under its own name
///     (forceDeferredArrayInput; a no-op for a stored array);
///   - an operand COMPUTED in place -- `compound(W * S, m)`, a conjunction of
///     masks, an inline map `compound(method_for(a, b) <@> k, m)` -- is
///     emitted as the binding the user would have written (`let ws = W * S`)
///     through the ordinary let path. That path DEFERS a computation-shaped
///     value (a map, a compose-apply, a zip): it emits only a
///     `// <name> = <deferred computation>` comment and records the value in
///     DeferredComputations, so the temp is then forced exactly like a
///     let-bound deferred operand. Both steps thread the context: genBinding
///     may itself have forced a deferred producer the operand reads, and a
///     later consumer must see that one materialized, not force it again.
/// The temp is local to this constructor: not a module binding, so it is not
/// printed and takes no name the program could see.
and materializeCompoundOperand (ctx: CodeGenContext) (builder: IRBuilder) (tmpName: string) (expr: IRExpr) : string list * string * CodeGenContext =
    match expr with
    | IRVar _ ->
        let (forceCode, ctxF, expr') = forceDeferredArrayInput ctx builder tmpName expr
        (forceCode, exprToCpp ctxF.VarNames expr', ctxF)
    | IRParam _ -> ([], exprToCpp ctx.VarNames expr, ctx)
    | computed ->
        let tmp : IRBinding =
            { Id = builder.FreshId()
              Name = tmpName
              Type = inferExprType computed
              Value = computed
              IsConst = true
              IsMutable = false }
        let (tmpLines, ctxT) = genBinding ctx tmp builder
        let (forceCode, ctxF, _) = forceDeferredArrayInput ctxT builder tmpName (IRVar (tmp.Id, tmp.Type))
        (tmpLines @ forceCode, bindingCppName tmp, ctxF)


/// THE LEAF-INPUT FORCES OF A MATERIALIZED TREE (`p <&!> q |> compute`, the
/// soft `<&>`; floor round F9, gaps G284 / G190 (b)). Each leaf of the tree
/// reads its deferred OPERANDS, its kernel's deferred CAPTURES (a composition
/// leaf: its stage kernels' captures, composeStagesForcedAtPrelude) and the
/// deferred STRUCTURAL SOURCES of its ranges by name -- what genComputeBinding
/// forces for one map. All of them are forced here, in leaf order and per leaf
/// in genComputeBinding's order, before the tree's nest. The interpreter
/// evaluates the leaves one after another, each forcing its own inputs at its
/// start (formalism 10.2), so a later leaf's force moves ahead of the earlier
/// leaves' cells. That is admissible (decision 6, R2: a deferred map's own
/// body against anything else the statement evaluates, two legs of a join):
/// every leaf is evaluated whenever the tree is, a leaf forces its inputs even
/// over zero cells, an input depends on nothing an earlier leaf computes, and
/// it cannot write (a writing map is stored at its definition, G45; leaf
/// kernels never write, BL4005) -- so on a run that completes the same maps
/// are forced and printed, with the same cells, and on a failing run the
/// tree's statement still fails; only which of its failures is reported may
/// differ. (It was refused, BL7004, behind an earlier leaf that may fail: gap
/// G284.) A leaf that is itself a deferred binding is the tree's own, never
/// forced here.
and treeLeafInputForces (ctx: CodeGenContext) (builder: IRBuilder) (name: string) (tree: IRExpr) : string list * CodeGenContext =
    // WALKER: spine -- the leaves of a parallel / fusion tree through deferred names; default [e] = "e is a leaf", safe because inputsOf then reads the inputs of each map leaf and a leaf of any other form forces none
    let rec leavesOf (e: IRExpr) : IRExpr list =
        match e with
        | IRParallel (l, r, _) | IRFusion (l, r) -> leavesOf l @ leavesOf r
        | IRVar (id, _) ->
            (match Map.tryFind id ctx.DeferredComputations with
             | Some d -> leavesOf d
             | None -> [ e ])
        | _ -> [ e ]
    let leaves = leavesOf tree
    let deferredIdsOf (arrs: IRExpr list) =
        arrs |> List.choose (function
            | IRVar (id, _) when Map.containsKey id ctx.DeferredComputations -> Some id
            | _ -> None)
    let inputsOf (leaf: IRExpr) : IRId list =
        match leaf with
        | IRApplyCombinator info ->
            let sources =
                info.Arrays |> List.collect (function
                    | IRRange (ixs, _) ->
                        ixs |> List.choose (fun ix ->
                            match ix.Extent with
                            | IRSparseKeys (SkRuntime (IRVar (kid, _), _)) -> Some kid
                            | IRCompoundMask (IRVar (mid, _), _) -> Some mid
                            | _ -> None)
                    | _ -> [])
                |> List.filter (fun id -> Map.containsKey id ctx.DeferredComputations)
            deferredIdsOf info.Arrays @ collectDeferredKernelCaptures ctx info.Kernel @ sources
        | IRComposeApply info ->
            deferredIdsOf info.InputArrays
            @ (composeStagesForcedAtPrelude ctx info.Composition |> List.collect (collectDeferredKernelCaptures ctx))
        | _ -> []
    let ids = leaves |> List.collect (inputsOf >> List.distinct) |> List.distinct
    forceDeferredBindingIds ctx builder ($"{name}__leafin") ids

/// Force every deferred-computation binding that `value` reads positionally
/// (see collectDeferredPositionalReads) so it is materialized in scope before
/// the by-name reads are emitted. Returns the prelude force-code plus a ctx
/// with those bindings dropped from DeferredComputations. Idempotent: a binding
/// already forced (removed from the map) is skipped by the collector, so this
/// composes cleanly with the per-input forcing the rearrangement combinators do.
and forceDeferredPositionalReads (ctx: CodeGenContext) (builder: IRBuilder) (tmpBase: string) (value: IRExpr) : string list * CodeGenContext =
    forceDeferredBindingIds ctx builder tmpBase (collectDeferredPositionalReads ctx value)

/// A deferred binder whose evaluation CANNOT FAIL (T18, borrow round): its
/// chain of deferred aliases ends at a map whose kernel passes the closed
/// totality whitelist (IRTotality.auditApply) and whose every input -- an
/// operand, a deferred kernel capture -- is a stored array, a parameter, a
/// plain range with no deferred structural source, or another such binder.
/// Forcing one has no observable effect but its cells, so it may run earlier
/// than its use; under the borrow rule (formalism 10.2) its cells are the
/// same wherever it runs. Arrays walked together must be proved equal in length
/// (coIterationAgrees). Anything else (a composition, a choice, a map over a
/// run-time keyed range, an unresolved kernel) answers false.
and deferredBinderIsTotal (ctx: CodeGenContext) (id: IRId) : bool =
    let isDef (i: IRId) = Map.containsKey i ctx.DeferredComputations
    // WALKER: whitelist -- admits alias chains to a total map over stored / param / plain-range inputs; default false = "may fail", safe because hoistNamedComputeSlots then keeps the force at its use
    let rec go (seen: Set<IRId>) (id: IRId) =
        if seen.Contains id then false else
        let seen = seen.Add id
        match Map.tryFind id ctx.DeferredComputations with
        | Some (IRVar (src, _)) -> go seen src
        | Some (IRApplyCombinator info) ->
            // THE SAME READING AS THE PLANNER AND LOWERING (lane m's routed change
            // 2): a top-level array the fill reads must be PROVED STORED (the shared
            // proof, OptimizeStorage.storedArrayProof, topLevelStored) -- a streamed
            // provider read is never materialized and fails while a map over it is
            // traversed. A name no module binds is a function body's own (a
            // parameter or a local, stored), as an IRParam operand is.
            let storedOk (aid: IRId) =
                match topLevelStored aid with
                | Some (stored, _) -> stored
                | None -> true
            let boundOk (e: IRExpr) =
                match e with
                | IRLit _ | IRParam _ -> true
                | IRVar (v, ty) -> not (isDef v) && (Blade.Optimize.holdsNoStorage ty || storedOk v)
                | _ -> false
            let rangeOk (ixs: IRIndexTypeG<IRExpr> list) (offset: IRExpr option) =
                (match offset with Some o -> boundOk o | None -> true)
                && ixs |> List.forall (fun ix ->
                    match ix.Extent with
                    | IRSparseKeys (SkRuntime (IRVar (kid, _), _)) -> not (isDef kid) && storedOk kid
                    | IRCompoundMask (IRVar (mid, _), _) -> not (isDef mid) && storedOk mid
                    | e -> boundOk e)
            let inputOk (a: IRExpr) =
                match a with
                | IRVar (aid, _) when isDef aid -> go seen aid
                | IRVar (aid, _) ->
                    match topLevelStored aid with
                    | Some (true, _) -> true
                    // a name bound to a plain range: a virtual array, its index the value
                    | Some (false, IRRange (ixs, offset)) -> rangeOk ixs offset
                    | Some (false, _) -> false
                    | None -> true
                | IRParam _ -> true
                | IRRange (ixs, offset) -> rangeOk ixs offset
                | _ -> false
            // every array the kernel captures, through the callables it captures: a
            // total deferred binder, or stored (a scalar capture is evaluated at its
            // binding)
            let rec captureOk (inCallables: Set<IRId>) (c: CaptureInfo) =
                if isDef c.Id then go seen c.Id
                else
                    match resolveCallable (IRVar (c.Id, c.Type)) with
                    | Some callee when callee.Id = c.Id -> inCallables.Contains c.Id || callee.Captures |> List.forall (captureOk (inCallables.Add c.Id))
                    | _ -> Blade.Optimize.holdsNoStorage c.Type || storedOk c.Id
            Blade.IRTotality.auditApply resolveCallable (fun i -> Map.tryFind i ctx.DeferredComputations) isDef info = Ok ()
            && coIterationAgrees ctx.ParamIds.Contains info
            && List.forall inputOk info.Arrays
            && (collectDeferredKernelCaptures ctx info.Kernel |> List.forall (go seen))
            && (match resolveCallable info.Kernel with
                | Some k -> k.Captures |> List.forall (captureOk (Set.singleton k.Id))
                | None -> false)
        | _ -> false
    go Set.empty id

/// THE NAMED EXPLICIT COMPUTES OF A STATEMENT, evaluated before it (review row
/// T18, borrow round). `m |> compute` over a deferred binder m in a by-name
/// slot (CodeGenFusion.namedComputeSlotOf: a call argument below the root
/// call, a subscript base, ...) rendered `m` by name, and nothing declared it:
/// BL9002 in a function body, a block-valued statement, a nested call. Each is
/// now evaluated into a temporary before the statement -- a copy of the
/// computation, exactly as `let c = m |> compute` (m stays deferred, unprinted)
/// -- and the slot reads the temporary. Hoisting moves the evaluation ahead of
/// the statement's other parts. On the statement's SPINE that is admissible
/// for any binder (decision 6, R2: a deferred map's own body against anything
/// else the statement evaluates): every completing evaluation computes the
/// slot, the copy depends on nothing the statement computes, and under the
/// borrow rule a write to its inputs while it is still used is refused, so its
/// cells are those of the use. In a CONDITIONAL part (visitStatementSpine: an
/// arm, a short circuit's right operand, a guard's body, a nested block's later
/// statement) the hoisted copy runs where the statement need not reach it, so
/// it is admitted only for a binder that cannot fail (deferredBinderIsTotal),
/// and a binder that may fail there is refused (BL7004) with the steer to
/// compute it in a statement of its own. `excluded`: the ids the statement's
/// own pre-pass forces (forcedAliasClosure), whose computes keep today's
/// emission. None when the statement holds no such slot (the caller's
/// emission is then unchanged, byte for byte).
and hoistNamedComputeSlots (ctx: CodeGenContext) (builder: IRBuilder) (tmpBase: string) (excluded: Set<IRId>) (value: IRExpr)
        : Result<(string list * CodeGenContext * IRExpr) option, string> =
    if List.isEmpty (namedComputeSlotsIn ctx excluded value) then Ok None else
    let conditional = conditionalPartsOf value |> List.collect (namedComputeSlotsIn ctx excluded) |> Set.ofList
    let mutable accCtx = ctx
    let code = System.Collections.Generic.List<string>()
    let refused = System.Collections.Generic.List<string>()
    let mutable k = 0
    let value' =
        value |> rewriteByNameOperands (fun a ->
            match namedComputeSlotOf accCtx excluded a with
            | Some (id, ty) when not (conditional.Contains id) || deferredBinderIsTotal accCtx id ->
                let tmp : IRBinding =
                    { Id = builder.FreshId(); Name = $"{tmpBase}__c{k}"; Type = ty; Value = IRCompute (IRVar (id, ty))
                      IsConst = true; IsMutable = false }
                k <- k + 1
                let (c, ctx') = genBinding accCtx tmp builder
                code.AddRange c
                accCtx <- ctx'
                Some (IRVar (tmp.Id, ty))
            | Some (id, _) ->
                let shown = Map.tryFind id accCtx.VarNames |> Option.defaultValue (string id)
                if not (refused.Contains shown) then refused.Add shown
                Some a
            | None -> None)
    if refused.Count > 0 then
        let who = String.concat ", " refused
        Error ($"`{who} |> compute` in a branch of a larger expression (an `if` / `match` arm, a guard's body, the right operand of a choice or a short circuit, a later statement of a nested block) would be evaluated before the statement, where the statement need not reach it, and the map may fail (review row T18, decision 6): bind `let c = {who} |> compute` in a statement of its own first and read `c`")
    else Ok (Some (List.ofSeq code, accCtx, value'))

/// Materialize each deferred binding id in `ids`, threading the ctx so a
/// binding forced by an earlier id (or already forced by the caller) is
/// skipped rather than emitted twice. Shared by the positional-read pre-pass
/// and the kernel-capture forcing in genComputeBinding.
and forceDeferredBindingIds (ctx: CodeGenContext) (builder: IRBuilder) (tmpBase: string) (ids: IRId list) : string list * CodeGenContext =
    ids |> List.fold (fun (accCode, accCtx: CodeGenContext) id ->
        if not (Map.containsKey id accCtx.DeferredComputations) then (accCode, accCtx) else
        // Recover the array type from the deferred computation so the
        // materialized binding is typed correctly (forceDeferredArrayInput's
        // IRVar arm carries the IRVar's type onto the synthesized binding).
        let ty =
            match Map.tryFind id accCtx.DeferredComputations with
            // (a `<$>` stage's is the array of its cells)
            | Some defExpr -> computedMemberType accCtx defExpr
            | None -> IRTUnit
        let (code, ctx', _) = forceDeferredArrayInput accCtx builder ($"{tmpBase}_{id}") (IRVar (id, ty))
        (accCode @ code, ctx')
    ) ([], ctx)


/// The STREAMED rank-1 provider read an expression names (`A` bound with
/// `.stream`), with its C++ key, when its provider can stream blocks of its
/// leading axis and the extent is static. By the binding's NAME (a streamed
/// operand RENDERS as the refusal sentinel).
and streamedRank1Of (ctx: CodeGenContext) (e: IRExpr) : (string * ProviderReadSpec * int64 * int64) option =
    if Map.isEmpty ctx.StreamedArrays then None else
    match e with
    | IRVar (vid, _) ->
        (match Map.tryFind vid ctx.VarNames |> Option.bind (fun vn -> Map.tryFind vn ctx.StreamedArrays |> Option.map (fun s -> (vn, s))) with
         | Some (vn, spec) when spec.VarType.IndexTypes.Length = 1 && spec.VarType.IndexTypes.Head.Rank = 1 ->
             (match (Blade.ProviderRegistry.tryFind spec.Provider) |> Option.map (fun p -> p.GenStreamRows, p.StreamRowsBlock), spec.VarType.IndexTypes.Head.Extent with
              | Some (Some _, Some blockOf), IRLit (IRLitInt n) when n >= 0L ->
                  Some (vn, spec, n, max 1L (blockOf spec.FilePath spec.VarName))
              | _ -> None)
         | _ -> None)
    | _ -> None

/// One STORAGE-ORDER sweep of a streamed rank-1 variable, one block of its
/// chunk edge at a time (the streamed fold's walk, genReduceBinding): `blk`
/// holds cells [__lo, __hi) and `cell` renders the per-cell body for the
/// cell `blk[__q]` at ordinal `__lo + __q`. Each sweep re-reads the store
/// (the per-consumer read contract of every streamed consumer).
and genStreamedSweep (ind: string) (tag: string) (vn: string) (spec: ProviderReadSpec) (n: int64) (block: int64) (cell: string -> string -> string list) : string list =
    let genRows = ((Blade.ProviderRegistry.tryFind spec.Provider).Value).GenStreamRows.Value
    let elemStr = elemTypeToCpp spec.VarType.ElemType
    let blk = $"{tag}__blk"
    // the converted block holds at most the cells one block can cover, so it
    // is clipped to the extent (Codex class review, wave 6 lane b: a padded
    // chunk far wider than the variable made the fused sweep allocate the
    // whole padded chunk where the staged route's window is clipped to N)
    let blockCells = max 1L (min block n)
    [ $"{ind}{{"
      $"{ind}    {elemStr}* {blk} = new {elemStr}[{blockCells}];"
      $$"""{{ind}}    for (size_t __lo = 0; __lo < {{n}}UL; __lo += {{block}}UL) {"""
      $"{ind}        size_t __hi = __lo + {block}UL; if (__hi > {n}UL) __hi = {n}UL;" ]
    @ (genRows spec.FilePath spec.VarName vn blk "__lo" "__hi" spec.VarType |> List.map (fun s -> ind + "        " + s))
    @ [ $"{ind}        for (size_t __q = 0; __q < __hi - __lo; __q++) {{" ]
    @ (cell $"{blk}[__q]" "(__lo + __q)" |> List.map (fun s -> ind + "            " + s))
    @ [ $"{ind}        }}"
        $"{ind}    }}"
        $"{ind}    delete[] {blk};"
        $"{ind}}}" ]

/// genStreamedSweep over a rank-1 ZARR variable with its chunk traffic counted
/// into a provider_io census site `tag` (form per-window): the same window
/// core, the same reads in the same order (genStreamRowsCounted is the window
/// core genStreamRows calls, plus the counters). Used where the staged
/// elementwise route would have reported the same reads (wave 6 lane b, m8).
and genStreamedSweepCounted (ind: string) (tag: string) (vn: string) (spec: ProviderReadSpec) (n: int64) (block: int64) (cell: string -> string -> string list) : string list =
    let elemStr = elemTypeToCpp spec.VarType.ElemType
    let blk = $"{tag}__blk"
    let io = $"{tag}__io"
    let blockCells = max 1L (min block n)
    [ $"{ind}{{"
      $"{ind}    long long {io}[4] = {{ 0, 0, 0, 0 }}; // provider_io census: fetches, fetched bytes, decoded bytes, cache hits"
      $"{ind}    {elemStr}* {blk} = new {elemStr}[{blockCells}];"
      $$"""{{ind}}    for (size_t __lo = 0; __lo < {{n}}UL; __lo += {{block}}UL) {"""
      $"{ind}        size_t __hi = __lo + {block}UL; if (__hi > {n}UL) __hi = {n}UL;" ]
    @ (Blade.ZarrProvider.CppZarr.genStreamRowsCounted io None spec.FilePath spec.VarName vn blk "__lo" "__hi" spec.VarType
       |> List.map (fun s -> ind + "        " + s))
    @ [ $"{ind}        for (size_t __q = 0; __q < __hi - __lo; __q++) {{" ]
    @ (cell $"{blk}[__q]" "(__lo + __q)" |> List.map (fun s -> ind + "            " + s))
    @ [ $"{ind}        }}"
        $"{ind}    }}"
        $"{ind}    blade_rr::note_io(\"{tag}\", \"{spec.VarName}\", \"per-window\", {io}[0], {io}[1], {io}[2], {io}[3], 0LL, 0LL);"
        $"{ind}    delete[] {blk};"
        $"{ind}}}" ]

/// mask(A, p) over a STREAMED rank-1 A (G132 / ST06, lane G item G3): the
/// Bool presence array (the mask's ordinary storage, 1 byte per cell) filled
/// by ONE storage-order sweep of the store -- p on each cell in cell order,
/// exactly the stored mask's predicate order -- with the compaction's count
/// taken in the same sweep when a plan asked for it. The source's values
/// never exist as an array. Returns the lines, the allocation and whether it
/// counted.
and genStreamedMask (ctx: CodeGenContext) (ind: string) (varName: string) (vn: string) (spec: ProviderReadSpec) (n: int64) (block: int64) (predExpr: IRExpr) (countVar: string option) : (string list * MaterializedAlloc list) option =
    match cellFunctionCall emptySubst ctx.VarNames varName predExpr with
    | Some (wrapperCode, wname, _) ->
        let (extentsDecl, owned) = emitExtentsTable "" ($"{varName}_extents") 1 [ ($"{n}", true) ]
        let body (v: string) (i: string) =
            [ $"const bool __{varName}_k = {wname}({v});"
              $"{varName}[{i}] = __{varName}_k;" ]
            @ (match countVar with Some c -> [ $"{c} += (size_t)__{varName}_k;" ] | None -> [])
        let lines =
            (wrapperCode @ extentsDecl |> List.map (fun s -> ind + s))
            @ [ $$"""{{ind}}Array<bool, 1> {{varName}} = { new bool[{{n}}UL], {{varName}}_extents };"""
                $"{ind}// mask over the STREAMED variable '{spec.VarName}': one storage-order sweep of the store, {block} cells per block; the predicate runs in cell order (the stored mask's order); no array of the source's values exists" ]
            @ (match countVar with Some c -> [ $"{ind}size_t {c} = 0;" ] | None -> [])
            @ genStreamedSweep ind varName vn spec n block body
        Some (lines, [ MatRawData (varName, owned) ])
    | _ -> None

and genMaskBinding (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) (arrExpr: IRExpr) (predExpr: IRExpr) : string list * CodeGenContext =
    let ind = indentStr ctx
    let name = bindingCppName binding
    // mask(array, pred): a Bool PRESENCE array in the SOURCE index space --
    // m[i] = pred(A[i]), same extent as A, NO compaction (compaction happens
    // downstream in compound(A, m)). See materializeMaskForm.
    // Strict elem-type inference (emits #error if unresolvable) and
    // predicate-callable validation happen here at the call site; the
    // shared `materializeInlineForm` helper just emits the C++ template.
    //
    // The predicate is any function of one cell (cellFunctionCall).
    let (forceCode, ctx, arrExpr) = forceDeferredArrayInput ctx builder ($"{name}__arr") arrExpr
    let (elemET, elemErrCode) = inferElemTypeStrict ctx ind arrExpr "mask"
    let elemStr = elemTypeToCpp elemET
    let predErrCode = if isCellFunction predExpr then [] else codegenError ctx ind (cellFunctionRefusal "mask")
    // Compaction fusion (Blade.Optimize.planCompactionFusion): a planned mask
    // also COUNTS its kept cells in this pass, and publishes the count's name
    // for the compound that consumes it (which then skips its count pass).
    // T4a: a plan whose gather runs at the mask site also gathers the
    // compound in this pass (and feeds its in-pass fold chains); every
    // handshake is reset first, so a fold reads an accumulator only when THIS
    // emission fed it.
    let plan = Blade.Optimize.CompactionTable.tryMask binding.Id
    plan |> Option.iter (fun p ->
        p.CountCpp.Value <- None
        p.GatherCpp.Value <- None
        for f in Blade.Optimize.CompactionTable.foldsOf p.CompoundId do f.EmittedCpp.Value <- None
        // T4c: the shared selection's handshake, and every companion's chains
        p.Shared |> Option.iter (fun s ->
            s.BuiltCpp.Value <- None
            for (cid, _, _) in s.Members do
                for f in Blade.Optimize.CompactionTable.foldsOf cid do f.EmittedCpp.Value <- None))
    let countVar = plan |> Option.map (fun _ -> $"{name}__count")
    // T4c: a shared selection's mask-site gather reads every companion source
    // by name -- FAIL CLOSED (count only; the first companion then declines
    // too) when one is still a deferred computation in this emission.
    let gatherPlan =
        plan |> Option.filter (fun p ->
            p.GatherAtMask
            && (match p.Shared with
                | Some s -> not (s.Members |> List.exists (fun (_, _, src) -> ctx.DeferredComputations.ContainsKey src))
                | None -> true))
    let streamedSrc = streamedRank1Of ctx arrExpr
    // stream-mask-replay v1 (Blade.Optimize.planStreamMaskReplay, D1 / G142):
    // the handshake starts clean at every emission of the mask
    let replayPlan = Blade.Optimize.MaskReplayTable.tryMask binding.Id
    replayPlan |> Option.iter (fun rp -> rp.Replayed.Value <- None)
    let matStmts =
        match streamedSrc with
        | Some (vn, spec, n, block) when replayPlan.IsSome && plan.IsSome && countVar.IsSome
                                         && (match resolveCallable predExpr with Some c -> c.Params.Length = 1 | None -> false) ->
            // the mask is never stored: one storage-order sweep COUNTS with
            // the predicate (one compiled body, which the compound's gather
            // sweep calls again); no Bool array exists
            let rp = replayPlan.Value
            let c = countVar.Value
            let callable = (resolveCallable predExpr).Value
            let (wrapperCode, wname) = genCallableWrapper ctx.VarNames name callable
            let elemStr = elemTypeToCpp spec.VarType.ElemType
            let fn = $"{name}__pred"
            let body (v: string) (_: string) = [ $"{c} += (size_t){fn}({v});" ]
            let lines =
                wrapperCode
                @ [ $"auto {fn} = [&](const {elemStr} __v) BLADE_ONE_BODY {{ return (bool){wname}(__v); }};"
                    $"// mask `{name}` over the STREAMED variable '{spec.VarName}': NEVER STORED (stream-mask-replay v1) -- one storage-order sweep of the store counts the kept cells; the compound's gather sweep calls `{fn}` again"
                    $"size_t {c} = 0;" ]
                @ genStreamedSweep "" name vn spec n block body
            plan.Value.CountCpp.Value <- Some c
            rp.Replayed.Value <- Some (c, fn)
            lines
        | Some (vn, spec, n, block) ->
            // G132 / ST06: a streamed source sweeps the store (the planner
            // never plans a mask-site gather or a shared selection over one)
            (match genStreamedMask ctx "" name vn spec n block predExpr countVar with
             | Some (s, allocs) ->
                 registerMaterializedAllocs allocs
                 (match plan, countVar with
                  | Some p, Some c -> p.CountCpp.Value <- Some c
                  | _ -> ())
                 s
             | None -> [])
        | None ->
        match materializeMaskFormCounted emptySubst ctx.VarNames name elemStr arrExpr predExpr countVar gatherPlan with
        | Some (s, allocs, counted, gathered) ->
            registerMaterializedAllocs allocs
            (match plan, countVar with
             | Some p, Some c when counted ->
                 p.CountCpp.Value <- Some c
                 p.GatherCpp.Value <- gathered
             | _ -> ())
            s
        | None -> []  // Unreachable: helper supports IRMask
    let code = forceCode @ elemErrCode @ predErrCode @ [$"{ind}// mask: count + compact"] @ (matStmts |> List.map (fun s -> ind + s))
    let ctx' = addVarName binding.Id name ctx
    (code, ctx')



and genIntersectBinding (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) (aExpr: IRExpr) (bExpr: IRExpr) : string list * CodeGenContext =
    let ind = indentStr ctx
    let name = bindingCppName binding
    // intersect(A, B): elements present in both arrays.
    let (forceCodeA, ctx, aExpr) = forceDeferredArrayInput ctx builder ($"{name}__a") aExpr
    let (forceCodeB, ctx, bExpr) = forceDeferredArrayInput ctx builder ($"{name}__b") bExpr
    let (elemET, elemErrCode) = inferElemTypeStrict ctx ind aExpr "intersect"
    let elemStr = elemTypeToCpp elemET
    let matStmts =
        match materializeInlineForm emptySubst ctx.VarNames name (lazy elemStr) (IRIntersect (aExpr, bExpr)) with
        | Some (s, allocs) -> registerMaterializedAllocs allocs; s
        | None -> []
    let code = forceCodeA @ forceCodeB @ elemErrCode @ [$"{ind}// intersect: build set from B, scan A"] @ (matStmts |> List.map (fun s -> ind + s))
    let ctx' = addVarName binding.Id name ctx
    (code, ctx')



and genUnionBinding (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) (aExpr: IRExpr) (bExpr: IRExpr) : string list * CodeGenContext =
    let ind = indentStr ctx
    let name = bindingCppName binding
    // union(A, B): all elements from A, plus elements from B not in A.
    let (forceCodeA, ctx, aExpr) = forceDeferredArrayInput ctx builder ($"{name}__a") aExpr
    let (forceCodeB, ctx, bExpr) = forceDeferredArrayInput ctx builder ($"{name}__b") bExpr
    let (elemET, elemErrCode) = inferElemTypeStrict ctx ind aExpr "union"
    let elemStr = elemTypeToCpp elemET
    let matStmts =
        match materializeInlineForm emptySubst ctx.VarNames name (lazy elemStr) (IRUnion (aExpr, bExpr)) with
        | Some (s, allocs) -> registerMaterializedAllocs allocs; s
        | None -> []
    let code = forceCodeA @ forceCodeB @ elemErrCode @ [$"{ind}// union: all of A, plus elements from B not in A"] @ (matStmts |> List.map (fun s -> ind + s))
    let ctx' = addVarName binding.Id name ctx
    (code, ctx')



and genUniqueBinding (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) (arrExpr: IRExpr) : string list * CodeGenContext =
    let ind = indentStr ctx
    let name = bindingCppName binding
    // unique(A): dedup, preserving first-occurrence order.
    let (forceCode, ctx, arrExpr) = forceDeferredArrayInput ctx builder ($"{name}__arr") arrExpr
    let (elemET, elemErrCode) = inferElemTypeStrict ctx ind arrExpr "unique"
    let elemStr = elemTypeToCpp elemET
    let matStmts =
        match materializeInlineForm emptySubst ctx.VarNames name (lazy elemStr) (IRUnique arrExpr) with
        | Some (s, allocs) -> registerMaterializedAllocs allocs; s
        | None -> []
    let code = forceCode @ elemErrCode @ [$"{ind}// unique: the distinct cells, first-occurrence order"] @ (matStmts |> List.map (fun s -> ind + s))
    let ctx' = addVarName binding.Id name ctx
    (code, ctx')



and genRangeBinding (ctx: CodeGenContext) (binding: IRBinding) : string list * CodeGenContext =
    let ind = indentStr ctx
    let name = bindingCppName binding
    // A BARE range in binding position (`let xs = 0..n`, `let r = range<I>`,
    // or either behind `|> compute`) materializes the iota it denotes. Inside
    // a combinator a range never reaches this arm -- the nest peels it as
    // induction values, which is the whole point of a virtual array. Only the
    // single-slot plain dense form has a standalone value meaning; compound/
    // sparse/halo slots enumerate coordinate sets and a multi-slot range only
    // means anything to a loop nest, so those keep a refusal.
    let matStmts =
        match materializeInlineForm emptySubst ctx.VarNames name (lazy "int64_t") binding.Value with
        | Some (s, allocs) -> registerMaterializedAllocs allocs; s
        | None ->
            codegenError ctx ind "a compound/sparse/halo or multi-slot range has no standalone value form; iterate it via method_for(range<...>)"
    let code = [$"{ind}// range: materialized iota"] @ (matStmts |> List.map (fun s -> ind + s))
    let ctx' = addVarName binding.Id name ctx
    (code, ctx')



/// The AGGREGATE-ONLY grouping's one pass (Blade.Optimize.planGroupAggregate,
/// gap G71): the grouping's own ABI (`__ngroups`, `__offsets`, `__nsrc`,
/// `_extents`, the void* sentinel) WITHOUT a permutation, plus one
/// accumulator per peel state (`<gk>__agg<j>`, G cells, adopted by the peel)
/// and the per-group row counts (`<gk>__counts`). Per row, in source order:
/// the key, the negative-key drop and the BL8006 guards exactly as the CSR's
/// first key pass (positional / EnumIdx), the group (positional: the key;
/// EnumIdx: the declared-order lookup; dynamic: ONE find-or-insert in
/// blade_member.h's key -> group map, first-occurrence numbering), then each
/// state's step -- UNSEEDED: the first value copied (no kernel call), every
/// later one `acc = k(acc, v)`; SEEDED: `acc = k(acc, v)` from the seed
/// stored once per group (before the pass for the static regimes, at the
/// group's first row for the dynamic one); PRODSUM: `acc += a * b` from 0 --
/// and the count. None when this site cannot place the plan (the regime the
/// binding's type names differs from the plan's): today's CSR follows.
and genGroupAggKeysBinding (ctx: CodeGenContext) (binding: IRBinding) (key: IRExpr) (plan: Blade.Optimize.GroupAggPlan) : (string list * CodeGenContext) option =
    let ind = indentStr ctx
    let name = bindingCppName binding
    let regimeHere =
        match binding.Type with
        | IRTGroupKeys (outer, _, ev) ->
            (match outer.Extent, ev with
             | IRLit (IRLitInt n), None -> Some (Blade.Optimize.GroupAggRegime.GaPositional n)
             | IRLit (IRLitInt _), Some vs when vs |> List.forall (function EVInt _ -> true | _ -> false) ->
                 Some (Blade.Optimize.GroupAggRegime.GaEnum (vs |> List.choose (function EVInt n -> Some n | _ -> None)))
             | IRLit _, _ -> None
             | _, None -> Some Blade.Optimize.GroupAggRegime.GaDynamic
             | _ -> None)
        | _ -> None
    if regimeHere <> Some plan.Regime then None else
    let keysName = exprToCppCtx ctx key
    let (keysBound, keysAt) = compactOrDenseSource key keysName
    let elemCpp (et: ElemType) = elemTypeToCpp (IRTScalar et)
    let dynamic = (plan.Regime = Blade.Optimize.GroupAggRegime.GaDynamic)
    // per-state lvalues: the static regimes' accumulators, the dynamic
    // regime's record slots (slot 0 the count, slot j + 1 state j)
    let accAt (j: int) (st: Blade.Optimize.GroupAggState) =
        if dynamic then (if st.Elem = ETInt64 then $"__rec[{j + 1}].i" else $"__rec[{j + 1}].d")
        else $"{name}__agg{j}[__g]"
    let cntAt = if dynamic then "__rec[0].i" else $"{name}__counts[__g]"
    let srcAt (e: IRExpr) =
        let (_, at) = compactOrDenseSource e (exprToCppCtx ctx e)
        at "__ki"
    let wrappers =
        plan.States |> List.mapi (fun j st ->
            match st.Kind with
            | Blade.Optimize.GroupAggKind.GaSeeded (fk, _) | Blade.Optimize.GroupAggKind.GaUnseeded fk ->
                (match resolveCallable fk with
                 | Some cl ->
                     let (code, wname) = genCallableWrapper ctx.VarNames $"{name}__ga{j}" cl
                     Some (code, wname)
                 | None -> None)
            | _ -> None)
    let stepLines =
        plan.States |> List.mapi (fun j st ->
            let acc = accAt j st
            match st.Kind, wrappers[j] with
            | Blade.Optimize.GroupAggKind.GaUnseeded _, Some (_, w) ->
                [ $"{ind}    {{ const {elemCpp st.Elem} __v = {srcAt (st.Sources[0])}; if ({cntAt} == 0) {acc} = __v; else {acc} = {w}({acc}, __v); }}" ]
            | Blade.Optimize.GroupAggKind.GaSeeded (_, seed), Some (_, w) ->
                (if dynamic then [ $"{ind}    if ({cntAt} == 0) {acc} = {exprToCppCtx ctx seed};" ] else [])
                @ [ $"{ind}    {acc} = {w}({acc}, {srcAt (st.Sources[0])});" ]
            | Blade.Optimize.GroupAggKind.GaProdSum, _ ->
                (if dynamic then [ $"{ind}    if ({cntAt} == 0) {acc} = 0;" ] else [])
                @ [ $"{ind}    {acc} += {srcAt (st.Sources[0])} * {srcAt (st.Sources[1])};" ]
            | Blade.Optimize.GroupAggKind.GaCount, _ -> []
            | _ -> [ "\u0000" ])
        |> List.concat
    if stepLines |> List.contains "\u0000" then None else
    // G283: the pass reads every state's SOURCE at each key row, but the
    // extent check of values against keys (BL8011) belongs to the group_by
    // statement (genGroupByBinding emits it there in every form, so a failing
    // program fails where the as-written CSR form fails). Until then a source
    // of another length must not be read: the states advance only when every
    // source's extent equals the key rows' (an unequal source leaves them
    // unread -- the group_by then raises BL8011 before any peel reads them).
    // Two equal trusted literals fold the test away.
    let sourceTests =
        plan.States
        |> List.collect _.Sources
        |> List.distinctBy (exprToCppCtx ctx)
        |> List.choose (fun s ->
            match trustedLiteralExtent ctx key 0, trustedLiteralExtent ctx s 0 with
            | Some a, Some b when a = b -> None
            | _ ->
                let (b, _) = compactOrDenseSource s (exprToCppCtx ctx s)
                Some $"(int64_t)({b}) == (int64_t)({keysBound})")
    let okName = $"{name}__ga_ok"
    let (okDecl, stepLines) =
        match sourceTests with
        | [] -> ([], stepLines)
        | tests ->
            ([ $"""{ind}const bool {okName} = {String.concat " && " tests}; // G283: every source as long as the keys (else group_by raises BL8011)""" ],
             [ $$"""{{ind}}    if ({{okName}}) {""" ] @ stepLines @ [ $"{ind}    }}" ])
    plan.EmittedCpp.Value <- true
    let stateNote =
        plan.States |> List.mapi (fun j st ->
            let k =
                match st.Kind with
                | Blade.Optimize.GroupAggKind.GaUnseeded _ -> "unseeded reduce"
                | Blade.Optimize.GroupAggKind.GaSeeded _ -> "seeded reduce"
                | Blade.Optimize.GroupAggKind.GaProdSum -> "prodsum"
                | Blade.Optimize.GroupAggKind.GaCount -> "count"
            $"{j}: `{st.PeelLabel}` {k}") |> String.concat ", "
    let header =
        [ $"{ind}// group-aggregate v1 (Blade.Optimize.planGroupAggregate): ONE pass over the rows in source order, no permutation, no gather; states [{stateNote}]" ]
    let wrapperLines = wrappers |> List.choose id |> List.collect (fun (code, _) -> code |> List.map (fun l -> ind + l))
    let dropNeg = negativeKeyDrop (IRTScalar ETInt64) "__k" ind
    let openRow =
        [ $$"""{{ind}}for (size_t __ki = 0; __ki < {{keysBound}}; __ki++) {""" ]
    let closeRow = [ $"{ind}    {cntAt}++;"; $"{ind}}}" ]
    let tail =
        [ $"{ind}size_t {name}__nsrc = {keysBound}; // source rows (>= offsets[ngroups]; negative keys drop)"
          $"{ind}size_t {name}_extents[1] = {{{name}__ngroups}};"
          $"{ind}void* {name} = nullptr; // gk: state in {name}__ngroups, {name}__offsets, {name}__agg<j> (group-aggregate: no permutation)" ]
    let code =
        match plan.Regime with
        | _ when not dynamic ->
            let ngroups =
                match plan.Regime with
                | Blade.Optimize.GroupAggRegime.GaPositional n -> groupCount n
                | Blade.Optimize.GroupAggRegime.GaEnum vs -> int64 vs.Length
                | Blade.Optimize.GroupAggRegime.GaDynamic -> 0L
            let accDecls =
                plan.States |> List.mapi (fun j st ->
                    match st.Kind with
                    | Blade.Optimize.GroupAggKind.GaCount -> []
                    | Blade.Optimize.GroupAggKind.GaSeeded (_, seed) ->
                        [ $"{ind}{elemCpp st.Elem}* {name}__agg{j} = new {elemCpp st.Elem}[{ngroups}];"
                          $"{ind}for (size_t __g = 0; __g < {ngroups}; __g++) {name}__agg{j}[__g] = {exprToCppCtx ctx seed};" ]
                    | Blade.Optimize.GroupAggKind.GaProdSum ->
                        [ $"{ind}{elemCpp st.Elem}* {name}__agg{j} = new {elemCpp st.Elem}[{ngroups}];"
                          $"{ind}for (size_t __g = 0; __g < {ngroups}; __g++) {name}__agg{j}[__g] = 0;" ]
                    | Blade.Optimize.GroupAggKind.GaUnseeded _ ->
                        [ $"{ind}{elemCpp st.Elem}* {name}__agg{j} = new {elemCpp st.Elem}[{ngroups}];" ])
                |> List.concat
            let groupOf =
                match plan.Regime with
                | Blade.Optimize.GroupAggRegime.GaEnum vs ->
                    [ $"""{ind}    size_t __g = {name}__bucket({(keysAt "__ki")});""" ],
                    enumBucketDecls ind name "int64_t" (vs |> List.map int64LiteralToCpp)
                | _ ->
                    [ $"""{ind}    int64_t __k = {(keysAt "__ki")};""" ] @ dropNeg
                    @ [ $$"""{{ind}}    if ((size_t)__k >= {{ngroups}}) blade_rt::panic("BL8006", "index out of bounds: a group_keys key outside 0 .. {{ngroups - 1L}}", {{declPanicArgs ()}});"""
                        $"{ind}    size_t __g = (size_t)__k;" ],
                    []
            let (rowGroup, enumDecls) = groupOf
            header
            @ [ $"{ind}size_t {name}__ngroups = {ngroups};"
                groupTable ind name "counts" ngroups true ]
            @ enumDecls @ accDecls @ wrapperLines @ okDecl
            @ openRow @ rowGroup @ stepLines @ closeRow
            @ [ groupTable ind name "offsets" (ngroups + 1L) false
                $"{ind}{name}__offsets[0] = 0;"
                $"{ind}for (size_t __gi = 0; __gi < {ngroups}; __gi++) {name}__offsets[__gi + 1] = {name}__offsets[__gi] + {name}__counts[__gi];" ]
            @ tail
        | _ ->
            (memberUsedCell ()).Value <- true
            let slots = plan.States.Length + 1
            let copyOut =
                plan.States |> List.mapi (fun j st ->
                    match st.Kind with
                    | Blade.Optimize.GroupAggKind.GaCount -> []
                    | _ ->
                        let fld = if st.Elem = ETInt64 then "i" else "d"
                        [ $"{ind}{elemCpp st.Elem}* {name}__agg{j} = new {elemCpp st.Elem}[{name}__ngroups > 0 ? {name}__ngroups : 1];"
                          $"{ind}for (size_t __g = 0; __g < {name}__ngroups; __g++) {name}__agg{j}[__g] = blade_gkmap_record_i64(&{name}__map, (int64_t)__g)[{j + 1}].{fld};" ])
                |> List.concat
            header
            @ [ $"{ind}blade_gkmap_i64 {name}__map;"
                $"""{ind}if (!blade_gkmap_init_i64(&{name}__map, {slots})) blade_rt::panic("BL8005", "group_keys: the key -> group map could not be allocated", {declPanicArgs ()});""" ]
            @ wrapperLines @ okDecl
            @ openRow
            @ [ $"""{ind}    int64_t __k = {(keysAt "__ki")};""" ] @ dropNeg
            @ [ $"{ind}    int64_t __gi = blade_gkmap_group_i64(&{name}__map, __k);"
                $"""{ind}    if (__gi < 0) blade_rt::panic("BL8005", "group_keys: the key -> group map could not grow", {declPanicArgs ()});"""
                $"{ind}    blade_gk_slot* __rec = blade_gkmap_record_i64(&{name}__map, __gi);" ]
            @ stepLines @ closeRow
            @ [ $"{ind}size_t {name}__ngroups = (size_t)blade_gkmap_count_i64(&{name}__map);"
                $"{ind}size_t* {name}__counts = new size_t[{name}__ngroups > 0 ? {name}__ngroups : 1];"
                $"{ind}for (size_t __g = 0; __g < {name}__ngroups; __g++) {name}__counts[__g] = (size_t)blade_gkmap_record_i64(&{name}__map, (int64_t)__g)[0].i;" ]
            @ copyOut
            @ [ $"{ind}blade_gkmap_free_i64(&{name}__map);"
                $"{ind}size_t* {name}__offsets = new size_t[{name}__ngroups + 1];"
                $"{ind}{name}__offsets[0] = 0;"
                $"{ind}for (size_t __gi = 0; __gi < {name}__ngroups; __gi++) {name}__offsets[__gi + 1] = {name}__offsets[__gi] + {name}__counts[__gi];" ]
            @ tail
    let ctx' = addVarName binding.Id name ctx
    Some (code, ctx')

/// A PEEL of an aggregate-only grouping (Blade.Optimize.planGroupAggregate):
/// the peel statement `let <name> = method_for(g) <@> <aggregate kernel> |>
/// compute` reads its state from the grouping's one pass -- still a named,
/// stored rank-1 output over the group axis (the peel's own extents ABI and
/// ownership). The COUNT reads the offsets, exactly as the peel did; an
/// UNSEEDED reduce first checks the groups in group order and raises BL8003
/// for the FIRST empty one, at this declaration, before its output exists
/// (the peel's own empty check, at its own site); every other state adopts
/// its accumulator. None when the grouping did not emit its pass (today's
/// peel follows) or this binding is no planned peel.
and genGroupAggPeelCpp (ctx: CodeGenContext) (id: IRId) (name: string) : string list option =
    match Blade.Optimize.GroupAggTable.tryPeel id with
    | Some (plan, j) when plan.EmittedCpp.Value ->
        match Map.tryFind plan.GkId ctx.VarNames with
        | None -> None
        | Some gk ->
        let ind = indentStr ctx
        let st = plan.States[j]
        let et = elemTypeToCpp (IRTScalar st.Elem)
        let ext = fst (emitExtentsTable ind (name + "_extents") 1 [ ($"{gk}__ngroups", false) ])
        let header = $"{ind}// group-aggregate v1 (Blade.Optimize.planGroupAggregate): `{st.PeelLabel}` reads state {j} of `{gk}`'s one pass"
        let body =
            match st.Kind with
            | Blade.Optimize.GroupAggKind.GaCount ->
                [ $"{ind}Array<{et}, 1> {name} = {{ new {et}[{gk}__ngroups], {name}_extents }};"
                  $"{ind}for (size_t __g = 0; __g < {gk}__ngroups; __g++) {name}[__g] = ({et})({gk}__offsets[__g + 1] - {gk}__offsets[__g]);" ]
            | Blade.Optimize.GroupAggKind.GaUnseeded _ ->
                [ $"""{ind}for (size_t __g = 0; __g < {gk}__ngroups; __g++) if ({gk}__counts[__g] == 0) blade_rt::panic("BL8003", "reduce: empty array, no reduction possible", {declPanicArgs ()});"""
                  $"{ind}Array<{et}, 1> {name} = {{ {gk}__agg{j}, {name}_extents }};" ]
            | Blade.Optimize.GroupAggKind.GaSeeded _ | Blade.Optimize.GroupAggKind.GaProdSum ->
                [ $"{ind}Array<{et}, 1> {name} = {{ {gk}__agg{j}, {name}_extents }};" ]
        // The peel's own ownership: a raw `new T[]` backing (the state's
        // accumulator, adopted) and an unowned heap extents table.
        registerAlloc (RawArrayData (name, None, None))
        Some (header :: ext @ body)
    | _ -> None

and genGroupByBinding (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) (vals: IRExpr) (gk: IRExpr) : string list * CodeGenContext =
    let ind = indentStr ctx
    let name = bindingCppName binding
    // group_by: per-group nested pointer allocation. Each grouped[g] is a
    // separately-allocated buffer of size offsets[g+1] - offsets[g], holding
    // the values for group g in the order discovered by the keys scan.
    // Layout matches normal rank-2 nested arrays so dimensional currying
    // (kernel taking a sub-array) works without touching the loop builder.
    // Outer extent = gk__ngroups; inner is ragged. Track grouped -> gk so
    // future ragged-aware iteration can recover offsets.
    //
    // The outer pointer-array is wrapped in Array<T*, 1>. The wrapper's
    // .extents points at the 2-element local size_t array {ngroups, 0};
    // .extents[0] = ngroups, .extents[1] reads 0 (placeholder for the
    // ragged inner). Element type T* keeps `grouped[g]` as a bare row
    // pointer for downstream peeling. Print does NOT use that 0: it walks
    // the rows through the grouping's offsets (genPrintStatements via
    // groupedBindingsCell), as the interpreter prints its ragged rows.
    //
    // PER-SEGMENT STREAM (docs/plans/structural/07 §3.4): the values are a
    // rank-1 variable bound with `.stream` (no array named after it exists)
    // and the grouping is structural (static run boundaries), so each row
    // is read from the store directly into its slot of the pool -- the
    // whole variable is never materialized. Any other consumer of a
    // streamed variable, and a key grouping over one, keep the standing
    // refusals.
    let streamedVals =
        match vals with
        | IRVar (vid, _) ->
            (match Map.tryFind vid ctx.VarNames with
             | Some vn -> Map.tryFind vn ctx.StreamedArrays |> Option.map (fun s -> (vn, s))
             | None -> None)
        | _ -> None
    // A structural-group-view verdict reaching an arm that keeps its pool
    // (streamed rows, a tile gather) is recorded as declined there.
    let recordViewKept (why: string) =
        match Blade.Optimize.GroupViewTable.tryGroup binding.Id with
        | Some (Error planWhy) -> Blade.Optimize.recordGroupView binding.Name (Blade.Effects.Declined planWhy) []
        | Some (Ok ev) -> Blade.Optimize.recordGroupView binding.Name (Blade.Effects.Declined ("C++ lane: " + why)) ev
        | None -> ()
    match streamedVals with
    | Some (valsName, spec) ->
        recordViewKept "the values are streamed (the pool is their only materialization)"
        let gkName = exprToCppCtx ctx gk
        if not (Set.contains gkName ctx.StructuralGroupings) then
            // A KEY grouping over a streamed rank-1 variable (round 4 wave 4
            // lane H, H2 / ST08, gap G129): windows of W cells are read from
            // the store (BLADE_TILE_TUNE group_win, a speed-only parameter),
            // and each row goes to its group's NEXT slot -- rows ascending
            // within every group, which is the CSR's stable order -- so the
            // pool is the grouped array's only copy of the values; the whole
            // variable is never buffered. The row -> group map is a SNAPSHOT of
            // the CSR (built from its offsets and permutation at this site, one
            // uint32 per source row, freed after the pass), never the live keys
            // (Codex review of ST08 (a), round 1: keys written between
            // group_keys and group_by made the scatter overrun the pool). The
            // non-finite tally runs over the WHOLE variable and is reported
            // after the last window, as a whole read reports it: a later chunk
            // failure still comes first, and the window size (speed only)
            // changes no diagnostic.
            let pspec = (Blade.ProviderRegistry.tryFind spec.Provider).Value
            let gaHere =
                match gk with
                | IRVar (gkId, _) -> Blade.Optimize.GroupAggTable.tryGk gkId |> Option.exists _.EmittedCpp.Value
                | _ -> true
            match pspec.GenStreamRows with
            | Some genRows when spec.VarType.IndexTypes.Length = 1 && not gaHere
                                && (match spec.VarType.IndexTypes.Head.Extent with IRLit (IRLitInt n) -> n >= 0L && n <= int64 System.Int32.MaxValue | _ -> false)
                                && Result.isOk (Blade.ZarrProvider.CppZarr.haloCacheGeometry spec.FilePath spec.VarName) ->
                let nVar = match spec.VarType.IndexTypes.Head.Extent with IRLit (IRLitInt n) -> n | _ -> 0L
                let elemStr = elemTypeToCpp spec.VarType.ElemType
                let win = max 1L (tileTune "group_win" 65536L)
                let extentsDecl = fst (emitGroupedExtentsTable ind (name + "_extents") gkName)
                ignore genRows
                let tally = $"{name}__read"
                let missRule = Blade.ZarrProvider.missingRuleOf spec.FilePath spec.VarName
                let windowRead =
                    Blade.ZarrProvider.CppZarr.genStreamRowsTerminal spec valsName ($"{name}__win") "__wlo" "__whi" tally
                    |> List.map (fun s -> ind + "    " + s)
                let lengthCheck = [ $"{ind}if ({gkName}__nsrc != {nVar}UL) blade_rt::panic(\"BL8011\", \"co-iteration extent mismatch: the group_keys rows and the streamed '{spec.VarName}' ({nVar} cells) differ\", {declPanicArgs ()});" ]
                let rowGroupBuild =
                    [ $"{ind}if ((uint64_t){gkName}__ngroups >= (uint64_t)0xFFFFFFFFu) throw std::length_error(\"group_by: more than 2^32 - 2 groups over a streamed variable\");"
                      $"{ind}uint32_t* {name}__rowg = new uint32_t[{gkName}__nsrc + 1];"
                      $"{ind}for (size_t __r = 0; __r < {gkName}__nsrc; __r++) {name}__rowg[__r] = 0xFFFFFFFFu; // dropped unless the CSR places it"
                      $"{ind}for (size_t __g = 0; __g < {gkName}__ngroups; __g++) for (size_t __p = {gkName}__offsets[__g], __pe = {gkName}__offsets[__g + 1]; __p < __pe; __p++) {name}__rowg[{gkName}__perm[__p]] = (uint32_t)__g;" ]
                    @ (Blade.ProviderRegistry.tallyDeclCpp missRule tally |> List.map (fun l -> ind + l))
                let rowGroupDone =
                    (Blade.ProviderRegistry.tallyReportCpp missRule tally spec.VarName spec.FilePath [ $"{nVar}UL" ] |> List.map (fun l -> ind + l))
                    @ [ $"{ind}delete[] {name}__rowg;" ]
                // stream-group-aggregate v1 (Blade.OptimizeStreamGroup, H2 /
                // ST08): no pool -- the same windowed pass advances one state
                // per group per fold, rows ascending within each group (the
                // pool's order), each chain from its seed (unseeded: the
                // group's first row; the plan admits that for dynamic keys).
                let sga =
                    match Blade.OptimizeStreamGroup.StreamGroupAggTable.tryGroupBy binding.Id with
                    | Some plan ->
                        let ks = plan.Folds |> List.map (fun f -> (f, resolveCallable f.Kernel))
                        if ks |> List.forall (fun (_, k) -> k.IsSome) then Some (ks |> List.map (fun (f, k) -> (f, k.Value))) else None
                    | None -> None
                match sga with
                | Some folds ->
                    let wrappers = folds |> List.map (fun (f, kc) -> (f, genCallableWrapper ctx.VarNames $"__sga{f.Id}_k" kc))
                    let st (f: Blade.OptimizePlans.StreamFold) = $"__sga{f.Id}_state"
                    let fs (f: Blade.OptimizePlans.StreamFold) = $"__sga{f.Id}_first"
                    let decls =
                        wrappers |> List.collect (fun (f, (wcode, _)) ->
                            (wcode |> List.map (fun l -> ind + l))
                            @ [ $"{ind}{elemStr}* {st f} = new {elemStr}[{gkName}__ngroups + 1];" ]
                            @ (match f.Seed with
                               | Some s -> [ $"{ind}for (size_t __g = 0; __g < {gkName}__ngroups; __g++) {st f}[__g] = ({elemStr})({exprToCppCtx ctx s});" ]
                               | None -> [ $"{ind}bool* {fs f} = new bool[{gkName}__ngroups + 1];"
                                           $"{ind}for (size_t __g = 0; __g < {gkName}__ngroups; __g++) {fs f}[__g] = true;" ]))
                    let updates =
                        wrappers |> List.map (fun (f, (_, wn)) ->
                            match f.Seed with
                            | Some _ -> $"{ind}        {st f}[__b] = {wn}({st f}[__b], __v);"
                            | None -> $"{ind}        if ({fs f}[__b]) {{ {st f}[__b] = __v; {fs f}[__b] = false; }} else {st f}[__b] = {wn}({st f}[__b], __v);")
                    let frees = wrappers |> List.choose (fun (f, _) -> match f.Seed with None -> Some $"{ind}delete[] {fs f};" | Some _ -> None)
                    let code =
                        lengthCheck @ [ $"{ind}// stream-group-aggregate v1: `{name}` is not stored -- ONE windowed pass over the STREAMED '{spec.VarName}' ({win} cells a window) advances {folds.Length} per-group fold state(s), rows ascending within each group" ]
                        @ decls
                        @ rowGroupBuild
                        @ [ $"{ind}{elemStr}* {name}__win = new {elemStr}[{win}];"
                            $$"""{{ind}}for (size_t __wlo = 0; __wlo < {{nVar}}UL; __wlo += {{win}}) {"""
                            $"{ind}    const size_t __whi = __wlo + {win} < {nVar}UL ? __wlo + {win} : {nVar}UL;" ]
                        @ windowRead
                        @ [ $$"""{{ind}}    for (size_t __wi = __wlo; __wi < __whi; __wi++) {"""
                            $"{ind}        const uint32_t __b = {name}__rowg[__wi];"
                            $"{ind}        if (__b == 0xFFFFFFFFu) continue;"
                            $"{ind}        const {elemStr} __v = {name}__win[__wi - __wlo];" ]
                        @ updates
                        @ [ $"{ind}    }}"
                            $"{ind}}}"
                            $"{ind}delete[] {name}__win;" ]
                        @ rowGroupDone
                        @ frees
                        @ [ $"{ind}size_t {name}__sga_n = {gkName}__ngroups; // the group count the folds adopt" ]
                    Blade.OptimizeStreamGroup.StreamGroupAggTable.markEmitted binding.Id
                    recordCodegenDecision "stream-group-aggregate" name Blade.Effects.Applied
                        [ $"c++ lane: one windowed pass, {folds.Length} state array(s) of ngroups cells; no pool" ]
                    (code, addVarName binding.Id name ctx)
                | None ->
                let code =
                    lengthCheck @ [ $"{ind}// group_by: KEY grouping over the STREAMED '{spec.VarName}' -- windows of {win} cells read from the store, each row scattered to its group's next slot (rows ascending: the CSR order); no whole-array buffer" ]
                    @ extentsDecl
                    @ [ $$"""{{ind}}Array<{{elemStr}}*, 1> {{name}} = { new {{elemStr}}*[{{gkName}}__ngroups], {{name}}_extents };"""
                        $"{ind}{elemStr}* {name}__pool = new {elemStr}[{gkName}__offsets[{gkName}__ngroups]];"
                        $"{ind}for (size_t __g = 0; __g < {gkName}__ngroups; __g++) {name}[__g] = {name}__pool + {gkName}__offsets[__g];"
                        $"{ind}size_t* {name}__cur = new size_t[{gkName}__ngroups + 1]();" ]
                    @ rowGroupBuild
                    @ [ $"{ind}{elemStr}* {name}__win = new {elemStr}[{win}];"
                        $$"""{{ind}}for (size_t __wlo = 0; __wlo < {{nVar}}UL; __wlo += {{win}}) {"""
                        $"{ind}    const size_t __whi = __wlo + {win} < {nVar}UL ? __wlo + {win} : {nVar}UL;" ]
                    @ windowRead
                    @ [ $$"""{{ind}}    for (size_t __wi = __wlo; __wi < __whi; __wi++) {"""
                        $"{ind}        const uint32_t __b = {name}__rowg[__wi];"
                        $"{ind}        if (__b == 0xFFFFFFFFu) continue;"
                        $"{ind}        {name}__pool[{gkName}__offsets[__b] + {name}__cur[__b]++] = {name}__win[__wi - __wlo];"
                        $"{ind}    }}"
                        $"{ind}}}"
                        $"{ind}delete[] {name}__win;"
                        $"{ind}delete[] {name}__cur;" ]
                    @ rowGroupDone
                registerShapedAlloc name "deallocate_ragged_storage" ($"{name}.data, {name}__pool")
                let ctx' = addVarName binding.Id name ctx
                let ctx' = { ctx' with GroupedArrays = Map.add name gkName ctx'.GroupedArrays }
                (code, ctx')
            | _ ->
            let ctx' = addVarName binding.Id name ctx
            let why =
                if gaHere then "its grouping runs the aggregate-only pass (no CSR)"
                elif (match spec.VarType.IndexTypes.Head.Extent with IRLit (IRLitInt n) -> n < 0L || n > int64 System.Int32.MaxValue | _ -> true) then "the variable's extent is not a static extent below 2^31 (the window reader's int arithmetic)"
                elif spec.VarType.IndexTypes.Length = 1 && Result.isError (Blade.ZarrProvider.CppZarr.haloCacheGeometry spec.FilePath spec.VarName) then
                    match Blade.ZarrProvider.CppZarr.haloCacheGeometry spec.FilePath spec.VarName with Error e -> $"its chunk geometry is not admitted ({e})" | Ok _ -> ""
                elif spec.VarType.IndexTypes.Length <> 1 then $"a key grouping streams rank-1 variables only (this one is rank {spec.VarType.IndexTypes.Length})"
                else $"provider '{spec.Provider}' has no windowed rank-1 stream"
            (codegenError ctx ind $"group_by over the streamed variable '{spec.VarName}' with a key grouping: {why} -- bind it with .read, or group it structurally (`segments(..)` / `files(..)`)", ctx')
        else
        let pspec = (Blade.ProviderRegistry.tryFind spec.Provider).Value
        match Map.tryFind gkName ctx.GridGroupings, pspec.GenStreamWindow with
        | Some bounds, Some genWindow when spec.VarType.IndexTypes.Length = 2 ->
            // TILE GATHER over a streamed rank-2 source (§4.1b + §3.4): each
            // tile is one rectangular window read straight into its slot of
            // the pool, row-major -- the member layout the grid grouping
            // defines. With inherited edges a tile is exactly one chunk file.
            let elemStr = elemTypeToCpp spec.VarType.ElemType
            let g1 = bounds[1].Length - 1
            let extentsDecl =
                fst (emitGroupedExtentsTable ind (name + "_extents") gkName)
            let tileRead =
                genWindow spec.FilePath spec.VarName valsName ($"{name}__pool + {gkName}__offsets[__t]")
                          [ ($"{gkName}__b0[__t0]", $"{gkName}__b0[__t0 + 1]"); ($"{gkName}__b1[__t1]", $"{gkName}__b1[__t1 + 1]") ]
                          spec.VarType
                |> List.map (fun s -> ind + "    " + s)
            let code =
                [ $"{ind}// group_by: per-tile STREAMED windows of '{spec.VarName}' -- each tile read from the store into its slot; no whole-array buffer" ]
                @ extentsDecl
                @ [ $$"""{{ind}}Array<{{elemStr}}*, 1> {{name}} = { new {{elemStr}}*[{{gkName}}__ngroups], {{name}}_extents };"""
                    $"{ind}{elemStr}* {name}__pool = new {elemStr}[{gkName}__offsets[{gkName}__ngroups]];"
                    $$"""{{ind}}for (size_t __t = 0; __t < {{gkName}}__ngroups; __t++) {"""
                    $"{ind}    size_t __t0 = __t / {g1}, __t1 = __t %% {g1};"
                    $"{ind}    {name}[__t] = {name}__pool + {gkName}__offsets[__t];" ]
                @ tileRead
                @ [ $"{ind}}}" ]
            registerShapedAlloc name "deallocate_ragged_storage" ($"{name}.data, {name}__pool")
            let ctx' = addVarName binding.Id name ctx
            let ctx' = { ctx' with GroupedArrays = Map.add name gkName ctx'.GroupedArrays }
            (code, ctx')
        | _ when spec.VarType.IndexTypes.Length <> 1 ->
            let ctx' = addVarName binding.Id name ctx
            (codegenError ctx ind $"group_by over the streamed rank-{spec.VarType.IndexTypes.Length} variable '{spec.VarName}' needs its tile grouping (`segments(C0, C1)`); bind it with .read for anything else", ctx')
        | _, _ ->
        match pspec.GenStreamRows with
        | None ->
            let ctx' = addVarName binding.Id name ctx
            (codegenError ctx ind $"provider '{spec.Provider}' does not support per-segment streamed reads ('{spec.VarName}' -- bind with .read)", ctx')
        | Some _ when (Blade.Optimize.StreamGroupFoldTable.tryGroup binding.Id).IsSome ->
            // stream-group-fold v1 (Blade.Optimize.planStreamGroupFold, G133 /
            // ST07): the grouped value's ONE reader is the next binding's fold
            // peel, which streams each run into one window and folds it there
            // -- no pool, no row table. The name and the grouping are
            // registered so the peel resolves its rows' lengths.
            let plan = (Blade.Optimize.StreamGroupFoldTable.tryGroup binding.Id).Value
            plan.Emitted.Value <- true
            plan.ExtraDone.Value <- Set.empty
            let code = [ $"{ind}// group_by `{name}` over the STREAMED '{spec.VarName}': never built (stream-group-fold v1) -- its one fold peel streams each run into a window of {plan.MaxRun} cell(s)" ]
            let ctx' = addVarName binding.Id name ctx
            let ctx' = { ctx' with GroupedArrays = Map.add name gkName ctx'.GroupedArrays }
            (code, ctx')
        | Some genRows ->
            let elemStr = elemTypeToCpp spec.VarType.ElemType
            let extentsDecl =
                fst (emitGroupedExtentsTable ind (name + "_extents") gkName)
            let rowRead =
                genRows spec.FilePath spec.VarName valsName ($"{name}__pool + __off") $"{gkName}__offsets[__g]" $"{gkName}__offsets[__g + 1]" spec.VarType
                |> List.map (fun s -> ind + "    " + s)
            let code =
                [ $"{ind}// group_by: per-segment STREAMED rows of '{spec.VarName}' -- each run read from the store into its slot; no whole-array buffer" ]
                @ extentsDecl
                @ [ $$"""{{ind}}Array<{{elemStr}}*, 1> {{name}} = { new {{elemStr}}*[{{gkName}}__ngroups], {{name}}_extents };"""
                    $"{ind}{elemStr}* {name}__pool = new {elemStr}[{gkName}__offsets[{gkName}__ngroups]];"
                    $$"""{{ind}}for (size_t __g = 0; __g < {{gkName}}__ngroups; __g++) {"""
                    $"{ind}    size_t __off = {gkName}__offsets[__g];"
                    $"{ind}    {name}[__g] = {name}__pool + __off;" ]
                @ rowRead
                @ [ $"{ind}}}" ]
            // The same layout as the per-tile branch above: a row table whose
            // rows are slices of ONE pool, so the table and the pool are freed
            // together (and no row individually).
            registerShapedAlloc name "deallocate_ragged_storage" ($"{name}.data, {name}__pool")
            let ctx' = addVarName binding.Id name ctx
            let ctx' = { ctx' with GroupedArrays = Map.add name gkName ctx'.GroupedArrays }
            (code, ctx')
    | None ->
    // group_by's copy loop indexes vals by name, so it needs a MATERIALIZED
    // input; the shared helper forces a still-deferred or inline vals first.
    let (forceCode, ctx, vals) = forceDeferredArrayInput ctx builder ($"{name}__vals") vals
    let gridGk =
        let gkName = exprToCppCtx ctx gk
        Map.tryFind gkName ctx.GridGroupings |> Option.map (fun b -> (gkName, b))
    match gridGk with
    | Some (gkName, bounds) ->
        recordViewKept "a tile grouping (a tile is a window of the row-major source, not a run)"
        // TILE GATHER (docs/plans/structural/07 §4.1b): the values are rank 2,
        // addressed by coordinates; tile t = (t / G1, t % G1) copies its
        // window row-major into its slot of the pool.
        let valsName = exprToCppCtx ctx vals
        let (elemType, elemErrCode) = inferElemTypeStrict ctx ind vals "group_by"
        let elemStr = elemTypeToCpp elemType
        let g1 = bounds[1].Length - 1
        let extentsDecl =
            fst (emitGroupedExtentsTable ind (name + "_extents") gkName)
        let code =
            elemErrCode
            @ [ $"{ind}// group_by: tile gather over a rank-2 value (grid grouping {gkName})" ]
            @ extentsDecl
            @ [ $$"""{{ind}}Array<{{elemStr}}*, 1> {{name}} = { new {{elemStr}}*[{{gkName}}__ngroups], {{name}}_extents };"""
                $"{ind}{elemStr}* {name}__pool = new {elemStr}[{gkName}__offsets[{gkName}__ngroups]];"
                $$"""{{ind}}for (size_t __t = 0; __t < {{gkName}}__ngroups; __t++) {"""
                $"{ind}    size_t __t0 = __t / {g1}, __t1 = __t %% {g1};"
                $"{ind}    size_t __lo0 = {gkName}__b0[__t0], __hi0 = {gkName}__b0[__t0 + 1];"
                $"{ind}    size_t __lo1 = {gkName}__b1[__t1], __hi1 = {gkName}__b1[__t1 + 1];"
                $"{ind}    size_t __w = __hi1 - __lo1;"
                $"{ind}    {name}[__t] = {name}__pool + {gkName}__offsets[__t];"
                $$"""{{ind}}    for (size_t __i = __lo0; __i < __hi0; __i++) for (size_t __j = __lo1; __j < __hi1; __j++) {{name}}[__t][(__i - __lo0) * __w + (__j - __lo1)] = {{valsName}}[__i][__j];"""
                $"{ind}}}" ]
        registerShapedAlloc name "deallocate_ragged_storage" ($"{name}.data, {name}__pool")
        let ctx' = addVarName binding.Id name ctx
        let ctx' = { ctx' with GroupedArrays = Map.add name gkName ctx'.GroupedArrays }
        (forceCode @ code, ctx')
    | None ->
    let valsName = exprToCppCtx ctx vals
    let gkName = exprToCppCtx ctx gk
    let (elemType, elemErrCode) = inferElemTypeStrict ctx ind vals "group_by"
    let elemStr = elemTypeToCpp elemType
    // The value array may be a rank-1 COMPOUND compact view (`group_by` over
    // the surviving cells of a mask). gk__perm indexes the same COMPACT order
    // the key scan walked, so the gather just needs the matching accessor.
    let (valsBound, valsAt) = compactOrDenseSource vals valsName
    // G283: THE VALUES' EXTENT AGAINST THE GROUPING'S SOURCE ROWS (BL8011).
    // The CSR's permutation names rows of the KEY array (`__nsrc` of them);
    // the gather reads the values at those rows, so values of another length
    // -- shaped at run time, or a literal the checker never compares with the
    // keys' -- would be read past their end (or a row lost). Checked before
    // any row is gathered, in EVERY form (gathered, viewed, elided,
    // aggregate-only: the program's outcome does not depend on the form); two
    // equal trusted literals fold it away.
    let groupExtentGuard =
        let gkRows =
            match gk with
            | IRVar (gid, _) -> Map.tryFind gid (groupingStaticRowsCell ()).Value
            | _ -> None
        match gkRows, trustedLiteralExtent ctx vals 0 with
        | Some a, Some b when a = b -> []
        | _ -> extentAgreementGuard ind "group_by(values, grouping)" "the grouping's source" $"{gkName}__nsrc" "the value array" valsBound
    // Heap extents, not a frame-local `size_t[2]`: `Array<T*,1>` stores only a
    // POINTER to the table, so a grouped array that is RETURNED (or otherwise
    // outlives this frame) would hand its consumer a dangling shape. Same
    // return-extent ABI the peel emitters follow; see emitExtentsTable.
    let extentsDecl =
        fst (emitGroupedExtentsTable ind (name + "_extents") gkName)
    // GATHER ELISION: every consumer of this binding reads only row LENGTHS
    // (computeExtentsOnlyGroupBys), which come from the gk offsets. The row
    // TABLE is still emitted -- the peel indexes it -- but the per-group
    // buffers and the O(n) copy are dead, so the rows stay
    // null. Legal because the peel reads the pointer without dereferencing it,
    // and deallocate_ragged_rows_owned's `delete[] rows[i]` no-ops on null.
    // AGGREGATE-ONLY GROUPING (Blade.Optimize.planGroupAggregate): every
    // consumer is a peel that reads its state from the grouping's one pass
    // (placed: the handshake flag), so the rows are not gathered either.
    let aggregated =
        match Blade.Optimize.GroupAggTable.tryGroupBy binding.Id with
        | Some p -> p.EmittedCpp.Value
        | None -> false
    let elideGather = aggregated || Set.contains binding.Id (extentsOnlyGroupBysCell ()).Value
    // STRUCTURAL GROUP VIEW (Blade.Optimize.planStructuralGroupView, rule
    // `structural-group-view v1`): the plan proved the source, the grouped
    // array and every value that may share their storage never written, so
    // the CSR pool -- a byte copy of the source under the identity accessor --
    // is replaced by row pointers INTO the source's storage. The emitter
    // re-checks what only it knows: the rows are gathered at all, the
    // grouping is a structural one, main's top level, no MPI program, and the
    // materialized values are a plain dense rank-1 array.
    let viewDecline : string option =
        match Blade.Optimize.GroupViewTable.tryGroup binding.Id with
        | None -> Some ""
        | Some (Error _) -> Some ""
        | Some (Ok _) ->
            if elideGather then Some "the rows are not gathered at all (every consumer reads extents or a group-aggregate state)"
            elif not (Set.contains gkName ctx.StructuralGroupings) then Some "the grouping is not a structural one at its emission"
            elif (currentAllocScope ()).IsSome then Some "not at main's top level (a scope frees its allocations)"
            elif mpiProgramOn () then Some "an MPI program (slab-distributed storage is not audited)"
            else
                match vals, inferExprType vals with
                | IRVar _, ArrayElem at when not at.IsVirtual
                                            && not (isCompoundArrayType at) && not (isSparseArrayType at)
                                            && (match at.IndexTypes with
                                                | [ ix ] -> ix.Rank = 1 && ix.IxKind = IxKPlain && ix.Symmetry = SymNone
                                                | _ -> false) -> None
                | _ -> Some "the materialized values are not a plain dense rank-1 array"
    let asView = viewDecline.IsNone
    (match Blade.Optimize.GroupViewTable.tryGroup binding.Id, viewDecline with
     | Some (Ok ev), None ->
         Blade.Optimize.GroupViewTable.noteEmitted binding.Id valsName
         Blade.Optimize.recordGroupView binding.Name Blade.Effects.Applied (ev @ [ $"C++ lane: rows of `{name}` point into `{valsName}`'s pool" ])
     | Some (Ok ev), Some why ->
         Blade.Optimize.recordGroupView binding.Name (Blade.Effects.Declined ("C++ lane: " + why)) ev
     | Some (Error why), _ ->
         Blade.Optimize.recordGroupView binding.Name (Blade.Effects.Declined why) []
     | None, _ -> ())
    let code =
        elemErrCode
        @ groupExtentGuard
        @ [ if aggregated
            then $"{ind}// group_by: rows NOT gathered -- every consumer reads its group-aggregate state (Blade.Optimize.planGroupAggregate)"
            elif elideGather
            then $"{ind}// group_by: rows NOT gathered -- every consumer reads only extents(row)"
            elif asView
            then $"{ind}// group_by: rows VIEW {valsName}'s storage -- contiguous structural runs, never written (structural-group-view v1): no pool, no copy"
            else $"{ind}// group_by: per-group nested allocation, group-contiguous via gk__perm" ]
        @ extentsDecl
        @ [ $$"""{{ind}}Array<{{elemStr}}*, 1> {{name}} = { new {{elemStr}}*[{{gkName}}__ngroups], {{name}}_extents };""" ]
        @ (if elideGather then
             [ $"{ind}for (size_t __g = 0; __g < {gkName}__ngroups; __g++) {name}[__g] = nullptr;" ]
           elif asView then
             [ $"{ind}{{ {elemStr}* __gv_base = nested_array_utilities::pool_base({valsName}.data);"
               $"{ind}  for (size_t __g = 0; __g < {gkName}__ngroups; __g++) {name}[__g] = __gv_base + {gkName}__offsets[__g]; }}" ]
           else
             // ONE CSR POOL, not one `new[]` per group. The total is already in
             // hand -- `gk__offsets[gk__ngroups]` is the CSR convention -- so the
             // per-group allocation was never buying anything, and it cost three
             // ways at once: G malloc/free pairs, G allocator headers roughly
             // doubling footprint, and the destruction of spatial locality that
             // made every later pass walk a header-interleaved heap instead of
             // one contiguous run. Measured on the segmented-reduction prototype
             // (src/microkernels/segmented_fold.c): 2.4x / 11.3x / 3.6x on
             // uniform-large / uniform-small / skewed group distributions, and
             // 62-94% of that kernel's whole recoverable win. The small-group
             // case is where it hurts most -- G mallocs for a 4-element group is
             // ~78 ns of allocator per group against a handful of ns of copy.
             //
             // Rows now SLICE the pool, so ownership changes with them: the
             // table's deallocator becomes `deallocate_ragged_storage(rows, pool)`
             // (registered below). `deallocate_ragged_rows_owned` would be
             // undefined behaviour here -- it `delete[]`s each row, and these are
             // interior pointers.
             [ $"{ind}{elemStr}* {name}__pool = new {elemStr}[{gkName}__offsets[{gkName}__ngroups]];"
               $$"""{{ind}}for (size_t __g = 0; __g < {{gkName}}__ngroups; __g++) {"""
               $"{ind}    size_t __off = {gkName}__offsets[__g];"
               $"{ind}    size_t __sz = {gkName}__offsets[__g + 1] - __off;"
               $"{ind}    {name}[__g] = {name}__pool + __off;"
               $$"""{{ind}}    for (size_t __k = 0; __k < __sz; __k++) {"""
               $"""{ind}        {name}[__g][__k] = {(valsAt (sprintf "%s__at(__off + __k)" gkName))};"""
               $$"""{{ind}}    }"""
               $"{ind}}}" ])
    // Owns the row table AND every per-group row (each a separate new[]).
    // The wrapper is Array<T*,1> whose .extents[1] is the ragged placeholder
    // 0, so the row count comes from the gk__ngroups local -- a plain size_t
    // in the same scope, guaranteed live at the scope-exit free point. The
    // gk__offsets/__perm side tables are NOT owned here (see group_keys).
    // Ownership follows the layout chosen above. The GATHERED form slices one
    // CSR pool, so the table and the pool are freed together and no row is
    // individually owned -- `deallocate_ragged_storage` is exactly that shape,
    // and its own comment already named the per-row-owned group_by layout as
    // the opposite hazard. The ELIDED form allocates no pool and leaves every
    // row null, so it keeps the per-row deallocator, which no-ops on null.
    if elideGather then
        registerShapedAlloc name "deallocate_ragged_rows_owned"
            ($"{name}.data, {gkName}__ngroups")
    elif asView then
        // The VIEW owns its row table only; the cells are the source's.
        registerShapedAlloc name "deallocate_ragged_storage"
            ($"{name}.data, static_cast<{elemStr}*>(nullptr)")
    else
        registerShapedAlloc name "deallocate_ragged_storage"
            ($"{name}.data, {name}__pool")
    let ctx' = addVarName binding.Id name ctx
    let ctx' = { ctx' with GroupedArrays = Map.add name gkName ctx'.GroupedArrays }
    (forceCode @ code, ctx')



/// segments(A): the STRUCTURAL grouping (docs/plans/structural/07 §2.2, §3.2).
/// Same name-suffix ABI as group_keys -- `__ngroups`, `__offsets`, `__nsrc`,
/// `__at` -- but NO permutation is built: the offsets are the static run
/// boundaries and `__at` is the identity, so a grouped read is a direct
/// read. `__perm` is not declared at all; every consumer goes through
/// `__at`, which is what makes the two regimes interchangeable downstream.
and genSegmentsBinding (ctx: CodeGenContext) (binding: IRBinding) (offsets: int64 list) : string list * CodeGenContext =
    let ind = indentStr ctx
    let name = bindingCppName binding
    let ngroups = offsets.Length - 1
    let n = List.last offsets
    noteGroupingStaticRows binding.Id n
    let table = offsets |> List.map (fun b -> $"{b}UL") |> String.concat ", "
    let code =
        [ $"{ind}// segments: {ngroups} runs over {n} cells, structural (static boundaries, identity permutation)"
          $"{ind}size_t {name}__ngroups = {ngroups};"
          $"{ind}const size_t {name}__offsets[{ngroups + 1}] = {{ {table} }};"
          $"{ind}size_t {name}__nsrc = {n};"
          $"{ind}auto {name}__at = [](size_t __p) {{ return __p; }};"
          $"{ind}size_t {name}_extents[1] = {{{name}__ngroups}};"
          $"{ind}void* {name} = nullptr; // gk: state in {name}__ngroups, {name}__offsets (structural: no __perm)" ]
    let ctx' = addVarName binding.Id name ctx
    let ctx' = { ctx' with StructuralGroupings = Set.add name ctx'.StructuralGroupings }
    (code, ctx')

/// segments(C0, C1): the tile grouping of two segmented slots (docs/plans/
/// structural/07 §4.1b). Same name-suffix ABI; the offsets are the
/// cumulative tile sizes, tile t = (t / G1, t % G1); the per-slot boundary
/// tables are emitted for the gather and the scatter. `__at` is the
/// identity over the tile-major member order (used by nothing today; the
/// grid gather addresses the rank-2 value by coordinates).
and genSegmentsGridBinding (ctx: CodeGenContext) (binding: IRBinding) (bounds: int64 list list) : string list * CodeGenContext =
    let ind = indentStr ctx
    let name = bindingCppName binding
    let b0, b1 = bounds[0], bounds[1]
    let g0, g1 = b0.Length - 1, b1.Length - 1
    let sizes =
        [ for i in 0 .. g0 - 1 do
            for j in 0 .. g1 - 1 ->
                (b0[i + 1] - b0[i]) * (b1[j + 1] - b1[j]) ]
    let offsets = sizes |> List.scan (+) 0L
    let table (xs: int64 list) = xs |> List.map (fun b -> $"{b}UL") |> String.concat ", "
    let code =
        [ $"{ind}// segments grid: {g0} x {g1} tiles over {List.last b0} x {List.last b1} cells, structural"
          $"{ind}size_t {name}__ngroups = {g0 * g1};"
          $"{ind}const size_t {name}__offsets[{g0 * g1 + 1}] = {{ {table offsets} }};"
          $"{ind}const size_t {name}__b0[{g0 + 1}] = {{ {table b0} }};"
          $"{ind}const size_t {name}__b1[{g1 + 1}] = {{ {table b1} }};"
          $"{ind}size_t {name}__nsrc = {List.last offsets};"
          $"{ind}auto {name}__at = [](size_t __p) {{ return __p; }};"
          $"{ind}size_t {name}_extents[1] = {{{name}__ngroups}};"
          $"{ind}void* {name} = nullptr; // gk: state in {name}__ngroups, {name}__offsets, {name}__b0/__b1 (grid)" ]
    let ctx' = addVarName binding.Id name ctx
    let ctx' = { ctx' with StructuralGroupings = Set.add name ctx'.StructuralGroupings
                           GridGroupings = Map.add name bounds ctx'.GridGroupings }
    (code, ctx')

/// ungroup(G) of a tile grouping: the tiles written back over the two
/// source axes into one dense rank-2 array.
and genUngroupGridBinding (ctx: CodeGenContext) (binding: IRBinding) (g: IRExpr) (_srcs: IRIndexType list) (bounds: int64 list list) : string list * CodeGenContext =
    let ind = indentStr ctx
    let name = bindingCppName binding
    let gName = exprToCppCtx ctx g
    let elemStr =
        match binding.Type with
        | ArrayElem at -> elemTypeToCpp at.ElemType
        | _ -> "double"
    match Map.tryFind gName ctx.GroupedArrays with
    | None ->
        let ctx' = addVarName binding.Id name ctx
        (codegenError ctx ind $"ungroup: '{gName}' is not a group_by result this emitter can trace to its grouping (bind `let G = group_by(A, segments(X, Y))` and ungroup that name)", ctx')
    | Some gkName ->
        let b0, b1 = bounds[0], bounds[1]
        let n0, n1 = List.last b0, List.last b1
        let g1 = b1.Length - 1
        let (extentsDecl, ownedExtents) =
            emitExtentsTable ind (name + "_extents") 2 [($"{n0}UL", false); ($"{n1}UL", false)]
        let code =
            [ $"{ind}// ungroup: tiles of {gName} written back over the two axes ({n0} x {n1})" ]
            @ extentsDecl
            @ [ denseDeclShort ind elemStr 2 name (name + "_extents")
                $$"""{{ind}}for (size_t __t = 0; __t < {{gkName}}__ngroups; __t++) {"""
                $"{ind}    size_t __t0 = __t / {g1}, __t1 = __t %% {g1};"
                $"{ind}    size_t __lo0 = {gkName}__b0[__t0], __hi0 = {gkName}__b0[__t0 + 1];"
                $"{ind}    size_t __lo1 = {gkName}__b1[__t1], __hi1 = {gkName}__b1[__t1 + 1];"
                $"{ind}    size_t __w = __hi1 - __lo1;"
                $$"""{{ind}}    for (size_t __i = __lo0; __i < __hi0; __i++) for (size_t __j = __lo1; __j < __hi1; __j++) {{name}}[__i][__j] = {{gName}}[__t][(__i - __lo0) * __w + (__j - __lo1)];"""
                $"{ind}}}" ]
        registerPoolAlloc AllocDense elemStr 2 "nullptr" (name + "_extents") name ownedExtents
        let ctx' = addVarName binding.Id name ctx
        (code, ctx')

/// ungroup(G): the rows of a segment-grouped array written back over the
/// source axis (§3.3). G's grouping is recovered from GroupedArrays (the
/// same registration the grouped peel uses), so the offsets are the
/// grouping's own; the destination is one dense buffer of the source
/// extent, and each row lands at its run.
and genUngroupBinding (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) (g: IRExpr) (src: IRIndexType) : string list * CodeGenContext =
    let ind = indentStr ctx
    let name = bindingCppName binding
    // A DEFERRED or inline operand (`ungroup(h |> compute, CI)`, a deferred
    // per-group map `h`) is forced first, through the binding path that
    // registers a per-group map's grouping (G90), so its rows resolve below.
    let (ungroupForce, ctx, g) = forceDeferredArrayInput ctx builder ($"{name}__src") g
    let gName = exprToCppCtx ctx g
    let elemStr =
        match binding.Type with
        | ArrayElem at -> elemTypeToCpp at.ElemType
        | _ -> "double"
    match Map.tryFind gName ctx.GroupedArrays with
    | None ->
        let ctx' = addVarName binding.Id name ctx
        (ungroupForce @ codegenError ctx ind $"ungroup: '{gName}' is not a group_by result this emitter can trace to its grouping (bind `let G = group_by(A, segments(X))` and ungroup that name)", ctx')
    | Some gkName ->
        let total =
            match src.Extent with
            | IRLit (IRLitInt n) -> $"{n}UL"
            | _ -> $"{gkName}__offsets[{gkName}__ngroups]"
        let (extentsDecl, ownedExtents) =
            emitExtentsTable ind (name + "_extents") 1 [(total, false)]
        // STRUCTURAL GROUP VIEW, D1b (rule `structural-group-view v1`): G's
        // rows were emitted as a view of the source's storage and the
        // accessor is the identity, so the reassembled array IS the source
        // cell for cell; the plan's closure holds over this binding too
        // (it names G), so it shares the source's storage: no pool, no copy.
        let shared =
            match Blade.Optimize.GroupViewTable.tryUngroup binding.Id with
            | Some (gid, Ok ev) ->
                (match Blade.Optimize.GroupViewTable.tryEmitted gid with
                 | Some srcCpp when (currentAllocScope ()).IsNone ->
                     Blade.Optimize.recordGroupView binding.Name Blade.Effects.Applied (ev @ [ $"C++ lane: `{name}` shares `{srcCpp}`'s pool" ])
                     Some srcCpp
                 | Some _ ->
                     Blade.Optimize.recordGroupView binding.Name (Blade.Effects.Declined "C++ lane: not at main's top level") ev
                     None
                 | None ->
                     Blade.Optimize.recordGroupView binding.Name (Blade.Effects.Declined ($"C++ lane: `{gName}`'s rows were not emitted as a view")) ev
                     None)
            | Some (_, Error why) ->
                Blade.Optimize.recordGroupView binding.Name (Blade.Effects.Declined why) []
                None
            | None -> None
        // GROUP ROW MAP (Blade.Optimize.planGroupRowMap, rule `group-rowmap v1`,
        // G90): G is a per-group map over a structural grouping, emitted as ONE
        // pool in group order -- the reassembled axis's order -- and the plan's
        // closure holds over G and this binding: share G's pool.
        let rowMapShared =
            match Blade.Optimize.GroupRowMapTable.tryUngroup binding.Id with
            | Some (hid, Ok ev) ->
                (match Blade.Optimize.GroupRowMapTable.tryEmitted hid with
                 | Some hCpp when (currentAllocScope ()).IsNone && hCpp = gName ->
                     Blade.Optimize.recordGroupRowMap binding.Name Blade.Effects.Applied (ev @ [ $"C++ lane: `{name}` shares `{hCpp}__pool` -- no pool, no copy" ])
                     Some hCpp
                 | Some _ ->
                     Blade.Optimize.recordGroupRowMap binding.Name (Blade.Effects.Declined "C++ lane: not at main's top level") ev
                     None
                 | None ->
                     Blade.Optimize.recordGroupRowMap binding.Name (Blade.Effects.Declined ($"C++ lane: `{gName}` was not emitted as a per-group map's grouped pool")) ev
                     None)
            | Some (_, Error why) ->
                Blade.Optimize.recordGroupRowMap binding.Name (Blade.Effects.Declined why) []
                None
            | None -> None
        match rowMapShared with
        | Some hCpp ->
            let code =
                [ $"{ind}// ungroup: the runs of per-group map {hCpp} already sit in axis order (group-rowmap v1): {name} shares its pool -- no pool, no copy" ]
                @ extentsDecl
                @ [ $$"""{{ind}}Array<{{elemStr}}, 1> {{name}} = { {{hCpp}}__pool, {{name}}_extents };""" ]
            let ctx' = addVarName binding.Id name ctx
            (ungroupForce @ code, ctx')
        | None ->
        match shared with
        | Some srcCpp ->
            let code =
                [ $"{ind}// ungroup: rows of {gName} ARE {srcCpp}'s storage (structural-group-view v1): {name} shares it -- no pool, no copy" ]
                @ extentsDecl
                @ [ $$"""{{ind}}Array<{{elemStr}}, 1> {{name}} = { {{srcCpp}}.data, {{name}}_extents };""" ]
            let ctx' = addVarName binding.Id name ctx
            (ungroupForce @ code, ctx')
        | None ->
        let code =
            [ $"{ind}// ungroup: rows of {gName} written back over the source axis ({total} cells)" ]
            @ extentsDecl
            @ [ denseDeclShort ind elemStr 1 name (name + "_extents")
                $$"""{{ind}}for (size_t __g = 0; __g < {{gkName}}__ngroups; __g++) {"""
                $"{ind}    size_t __off = {gkName}__offsets[__g];"
                $"{ind}    size_t __sz = {gkName}__offsets[__g + 1] - __off;"
                $$"""{{ind}}    for (size_t __k = 0; __k < __sz; __k++) {{name}}[{{gkName}}__at(__off + __k)] = {{gName}}[__g][__k];"""
                $"{ind}}}" ]
        registerPoolAlloc AllocDense elemStr 1 "nullptr" (name + "_extents") name ownedExtents
        let ctx' = addVarName binding.Id name ctx
        (ungroupForce @ code, ctx')

/// ungroup([r1, .., rF], A): per-file arrays copied at their file offsets
/// into one buffer over the tiled axis (§2.7). Rows are bare names by
/// construction (inferUngroupRows) and the offsets are static.
and genUngroupRowsBinding (ctx: CodeGenContext) (binding: IRBinding) (rows: IRExpr list) (offsets: int64 list) (_src: IRIndexType) : string list * CodeGenContext =
    let ind = indentStr ctx
    let name = bindingCppName binding
    let elemStr =
        match binding.Type with
        | ArrayElem at -> elemTypeToCpp at.ElemType
        | _ -> "double"
    let total = List.last offsets
    let (extentsDecl, ownedExtents) =
        emitExtentsTable ind (name + "_extents") 1 [($"{total}UL", false)]
    let copies =
        List.zip rows (List.pairwise offsets)
        |> List.collect (fun (r, (lo, hi)) ->
            let rName = exprToCppCtx ctx r
            [ $$"""{{ind}}for (size_t __k = 0; __k < {{hi - lo}}UL; __k++) {{name}}[{{lo}}UL + __k] = {{rName}}[__k];""" ])
    let code =
        [ $"{ind}// ungroup: {rows.Length} per-file array(s) assembled over the tiled axis ({total} cells)" ]
        @ extentsDecl
        @ [ denseDeclShort ind elemStr 1 name (name + "_extents") ]
        @ copies
    registerPoolAlloc AllocDense elemStr 1 "nullptr" (name + "_extents") name ownedExtents
    let ctx' = addVarName binding.Id name ctx
    (code, ctx')

and genGroupBucketBinding (ctx: CodeGenContext) (binding: IRBinding) (_builder: IRBuilder) (gk: IRExpr) : string list * CodeGenContext =
    let ind = indentStr ctx
    let name = bindingCppName binding
    let gkName = exprToCppCtx ctx gk
    // group_bucket(gk): invert the CSR (perm, offsets) pair into a dense
    // row -> bucket map over the SOURCE index space. One pass over the members:
    //
    //   for g in [0, ngroups): for p in [offsets[g], offsets[g+1]): b[perm[p]] = g
    //
    // Rows the permutation never names are exactly the rows a negative key
    // dropped (docs/features/sql.md), so the -1 prefill IS the drop marker --
    // no separate key rescan, and no dependence on which of the three bucketing
    // regimes built the table.
    //
    // Total work is offsets[ngroups] + nsrc, and the writes are a permutation
    // (each row written at most once), so no scatter conflict to serialize.
    //
    // gk is a bare name by construction (inferGroupBucket refuses anything
    // else), which is what makes the `<gk>__` suffixed reads below resolvable.
    let elemStr = "int64_t"
    let (extentsDecl, ownedExtents) =
        emitExtentsTable ind (name + "_extents") 1 [($"{gkName}__nsrc", false)]
    let code =
        [ $"{ind}// group_bucket: invert gk's perm/offsets into row -> bucket (-1 = dropped row)" ]
        @ extentsDecl
        @ [ denseDeclShort ind elemStr 1 name (name + "_extents")
            $"{ind}for (size_t __i = 0; __i < {gkName}__nsrc; __i++) {name}[__i] = -1;"
            $$"""{{ind}}for (size_t __g = 0; __g < {{gkName}}__ngroups; __g++) {"""
            $$"""{{ind}}    for (size_t __p = {{gkName}}__offsets[__g], __pe = {{gkName}}__offsets[__g + 1]; __p < __pe; __p++) {"""
            $"{ind}        {name}[{gkName}__at(__p)] = ({elemStr})__g;"
            $$"""{{ind}}    }"""
            $"{ind}}}" ]
    registerPoolAlloc AllocDense elemStr 1 "nullptr" (name + "_extents") name ownedExtents
    let ctx' = addVarName binding.Id name ctx
    (code, ctx')



and genGroupSizesBinding (ctx: CodeGenContext) (binding: IRBinding) (_builder: IRBuilder) (gk: IRExpr) : string list * CodeGenContext =
    let ind = indentStr ctx
    let name = bindingCppName binding
    let gkName = exprToCppCtx ctx gk
    // extents(gk): per-group sizes straight off the CSR row pointers,
    // sizes[g] = offsets[g+1] - offsets[g]. O(ngroups), and -- the point of the
    // spelling -- NO group_by: the values are never gathered, so a count-only
    // query stops paying for a copy of the data it ignores.
    //
    // This is the same arithmetic the ragged peel builds each row's `.len` from
    // (genGroupByBinding's RaggedRow), which is what makes `extents(gk)` and
    // `method_for(group_by(v, gk)) <@> lambda(r) -> extents(r)` the same answer.
    // Rows dropped by a negative key are absent from every group's span, so they
    // are counted nowhere -- consistent with group_bucket reading -1 for them.
    let elemStr = "int64_t"
    let (extentsDecl, ownedExtents) =
        emitExtentsTable ind (name + "_extents") 1 [($"{gkName}__ngroups", false)]
    let code =
        [ $"{ind}// extents(gk): per-group sizes from the CSR offsets (no gather)" ]
        @ extentsDecl
        @ [ denseDeclShort ind elemStr 1 name (name + "_extents")
            $$"""{{ind}}for (size_t __g = 0; __g < {{gkName}}__ngroups; __g++) {"""
            $"{ind}    {name}[__g] = ({elemStr})({gkName}__offsets[__g + 1] - {gkName}__offsets[__g]);"
            $"{ind}}}" ]
    registerPoolAlloc AllocDense elemStr 1 "nullptr" (name + "_extents") name ownedExtents
    let ctx' = addVarName binding.Id name ctx
    (code, ctx')



and genSortBinding (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) (arrExpr: IRExpr) (keyExpr: IRExpr) : string list * CodeGenContext =
    let ind = indentStr ctx
    let name = bindingCppName binding
    // sort(array, key): stable ascending sort by key.
    //
    // Current approach: eager materialization. Construct a permutation via
    // std::stable_sort with a comparator that calls the user's key function,
    // then write the permuted elements into a fresh contiguous buffer.
    //
    // A lazy chain handle -- recording (key_fn, permutation, source_pointer)
    // and deferring materialization to first access -- would let long chains
    // of sorts and other rearrangements be analyzed before any layout commits,
    // enabling sort-skip, merge-style joins, and other optimizations; not yet
    // implemented. Materialization caching would sit downstream of that
    // analysis, not as a substitute for it.
    let (forceCode, ctx, arrExpr) = forceDeferredArrayInput ctx builder ($"{name}__arr") arrExpr
    // The RESULT's element type when the binding carries one (a range operand
    // has no array type of its own to infer from: `sort(range<I>, key)`).
    let (elemET, elemErrCode) =
        match stripUnits binding.Type with
        | ArrayElem at -> (at.ElemType, [])
        | _ -> inferElemTypeStrict ctx ind arrExpr "sort"
    let elemStr = elemTypeToCpp elemET
    // (any function of one cell: cellFunctionCall)
    let keyErrCode = if isCellFunction keyExpr then [] else codegenError ctx ind (cellFunctionRefusal "sort")
    // The grant-bound external form (ST14, `external-sort v1`) when a grant
    // is present and the site is admitted; every admission failure under a
    // grant is recorded, and the ordinary resident form runs.
    let recordExternal (outcome: Blade.Effects.DecisionOutcome) (evidence: string list) =
        Blade.Effects.Decisions.record
            { Blade.Effects.Rule = "external-sort"; Version = 1; Span = decisionSpan (); Subject = name
              Outcome = outcome; Evidence = evidence }
    // sort-terminal v1 (D5 / G127): the handshake starts clean at every
    // emission of the sort (a stale accumulator name would be undeclared)
    let terminalPlan = Blade.OptimizeSort.SortTerminalTable.trySort binding.Id
    terminalPlan |> Option.iter (fun tp -> tp.Fed.Value <- None)
    let external =
        if not keyErrCode.IsEmpty || not elemErrCode.IsEmpty then None
        else
        match tryGenExternalSortBinding ctx binding arrExpr keyExpr elemStr with
        | Ok r ->
            recordExternal Blade.Effects.Applied
                [ "selection at run time: the resident cached-key stable sort when n x (key + 16) bytes is within the grant's resident allowance, else spool runs + one bounded-fan-in merge (a heuristic over the logical buffers, not a bound)"
                  "order: records (order-preserving key code, input ordinal), a total order equal to the resident stable order; every key evaluated once, ascending input order, in either branch"
                  "spool: D06 protocol (private run directory, ownership manifest, quotas, per-block CRCs, random-access replay with every block read once, cleanup); any failure is BL8016 after the owned scratch is cancelled"
                  "v1 limits: one merge pass (refused with memory_quota beyond the fan-in the allowance buys); the sorted output stays resident (its ABI); main's top level only"
                  "llvm lane: no sort arm (the program falls back to the C++ lane)" ]
            Some r
        | Error "no grant" ->
            terminalPlan |> Option.iter (fun tp ->
                Blade.OptimizeSort.recordSortTerminal name (Blade.Effects.Declined "no BLADE_PRIVATE_SPOOL grant (the terminal form rides external-sort v1; the resident sort keeps its output)") tp.Evidence)
            None
        | Error why ->
            recordExternal (Blade.Effects.Declined why) []
            terminalPlan |> Option.iter (fun tp ->
                Blade.OptimizeSort.recordSortTerminal name (Blade.Effects.Declined $"external-sort v1 declined: {why}") tp.Evidence)
            None
    match external with
    | Some (lines, ctx') -> (forceCode @ lines, ctx')
    | None ->
    let matStmts =
        match materializeInlineForm emptySubst ctx.VarNames name (lazy elemStr) (IRSort (arrExpr, keyExpr)) with
        | Some (s, allocs) -> registerMaterializedAllocs allocs; s
        | None -> []
    let code = forceCode @ elemErrCode @ keyErrCode @ [$"{ind}// sort: stable_sort under blade_rt::sort_key_less, eager materialization (sort-form v1)"] @ (matStmts |> List.map (fun s -> ind + s))
    let ctx' = addVarName binding.Id name ctx
    (code, ctx')


/// THE EXTERNAL STABLE SORT (round 4 wave 4, lane D item D1 / ST14; plan rule
/// `external-sort v1`; runtime src/cpp/blade_external_sort.hpp). Under the
/// explicit private-spool grant (BLADE_PRIVATE_SPOOL, threaded as
/// ProgramEmissionOptions -- never inferred), a main-top-level sort whose key
/// `sort-form v1` caches (closed-total, write-free, a real / integer / Bool
/// result) over a range operand or a stored dense rank-1 array is emitted with
/// a RUN-TIME selection: when the resident workspace (n x (key + ordinal +
/// merge-temp) bytes, a heuristic over the logical buffers, not a bound) is
/// within the grant's resident allowance, the resident cached-key stable sort;
/// otherwise run generation to the spool and one bounded-fan-in merge, each key
/// evaluated once in ascending input order either way, the output written in
/// the resident form's exact order (the total order (key code, ordinal) IS the
/// stable order). Any spool failure -- quota, I/O, integrity, cleanup -- is the
/// BL8016 runtime failure after the owned scratch is cancelled; never a silent
/// resident fallback. None = not admitted (the caller records why and emits
/// the ordinary form).
and tryGenExternalSortBinding (ctx: CodeGenContext) (binding: IRBinding) (arrExpr: IRExpr) (keyExpr: IRExpr) (elemStr: string) : Result<string list * CodeGenContext, string> =
    let ind = indentStr ctx
    let name = bindingCppName binding
    match (externalSortGrantCell ()).Value with
    | None -> Error "no grant"
    | Some policy ->
    match resolveCallable keyExpr with
    | Some cl when cl.Params.Length = 1 ->
        let plan = Blade.OptimizeSort.SortFormTable.tryKey cl.Id
        if ctx.Indent <> 0 then Error "not at main's top level (the spool protocol admits one serial owner per region)"
        elif not (plan |> Option.exists _.KeyCache) then
            Error "the key is not cached by sort-form v1 (a key that is not proved total and write-free keeps the resident per-comparison sort)"
        else
        let source : Result<(string -> string) * (string * bool) * string list * int, string> =
            match Blade.OptimizeSort.identityRangeIx arrExpr, arrExpr with
            | Some ix, IRRange (_, offset) when plan |> Option.exists _.Identity ->
                let boundDim =
                    match tryEvalIntIR ix.Extent with
                    | Some n -> (string n, true)
                    | None -> ($"(size_t)({exprToCpp ctx.VarNames ix.Extent})", false)
                let offStr = match offset with Some o -> $"(int64_t)({exprToCpp ctx.VarNames o})" | None -> "(int64_t)0"
                Ok ((fun i -> $"({elemStr})((int64_t)({i}) + {name}__off)"), boundDim,
                    [ $"const int64_t {name}__off = {offStr};" ], ix.Id)
            | _, IRVar _ ->
                (match inferExprType arrExpr with
                 | ArrayElem at when at.IndexTypes.Length = 1 && not (isCompoundArrayType at || isSparseArrayType at) ->
                     let arrName = exprToCpp ctx.VarNames arrExpr
                     Ok ((fun i -> $"{arrName}[{i}]"), extentDimOfArray at arrName 0, [], at.IndexTypes.Head.Id)
                 | _ -> Error "the operand is not a stored dense rank-1 array (a compound / sparse operand keeps the resident sort)")
            | _ -> Error "the operand is neither a plain range nor a stored dense rank-1 array"
        match source with
        | Error why -> Error why
        | Ok (cellAt, boundDim, prelude, axis) ->
        let (wrapperCode, w) = genCallableWrapper ctx.VarNames name cl
        let p = cl.Params.Head
        let pcpp = match p.Type with ArrayElem arr -> cppArrayTypeStr arr | _ -> irTypeToCpp p.Type
        let (extentsDecl, ownedExtents) = emitExtentsTable "" ($"{name}_extents") 1 [boundDim]
        let root = escapeStringLit policy.Root
        let i1 = ind + "    "
        let cKi = cellAt "__ki"
        let cPerm = cellAt (name + "__perm[__si]")
        let cI = cellAt "__i"
        let cO = cellAt "__o"
        // sort-terminal v1 (D5 / G127): the sorted cells feed the fold's
        // chain in sorted order; no sorted output exists
        let terminal =
            match Blade.OptimizeSort.SortTerminalTable.trySort binding.Id with
            | Some tp ->
                (match resolveCallable tp.Kernel with
                 | Some kc when kc.Params.Length = 2 && boundDim |> snd ->
                     let (kw, kname) = genCallableWrapper ctx.VarNames ($"{name}__fold") kc
                     let accT = elemTypeToCpp kc.RetType
                     let acc = $"{name}__acc"
                     let init =
                         match tp.Seed with
                         | Some s -> $"{accT} {acc} = ({accT})({exprToCpp ctx.VarNames s});"
                         | None -> $"{accT} {acc}{{}};"
                     let feed (pos: string) (cell: string) =
                         match tp.Seed with
                         | Some _ -> $"{{ const {elemStr} __tv = {cell}; {acc} = {kname}({acc}, __tv); }}"
                         | None -> $"{{ const {elemStr} __tv = {cell}; if ({pos} == 0) {acc} = ({accT})__tv; else {acc} = {kname}({acc}, __tv); }}"
                     Some (tp, kw, init, acc, feed)
                 | _ -> None)
            | None -> None
        match terminal with
        | Some (tp, kw, init, acc, feed) ->
            let feedPerm = feed "__si" cPerm
            let feedMerge = feed "__p" cO
            let lines =
                [ $"{ind}// external-sort v1 (ST14) + sort-terminal v1 (G127): `{name}` is NEVER STORED -- its sorted cells feed `{tp.FoldName}`'s fold in sorted order (resident: the permutation walk; spool: the merge's emit, positions ascending)" ]
                @ (wrapperCode |> List.map (fun l -> ind + l))
                @ (kw |> List.map (fun l -> ind + l))
                @ (prelude |> List.map (fun l -> ind + l))
                @ [ $"{ind}using {name}__K = std::decay_t<std::invoke_result_t<decltype({w})&, {pcpp}>>;"
                    $"{ind}const uint64_t {name}__n = (uint64_t)({fst boundDim});"
                    $"{ind}{init}"
                    $"{ind}if ({name}__n == 0 || {name}__n <= {policy.ResidentBytes}ULL / (sizeof({name}__K) + 16)) {{"
                    $"{i1}{name}__K* {name}__keys = new {name}__K[{name}__n];"
                    $"{i1}for (uint64_t __ki = 0; __ki < {name}__n; __ki++) {name}__keys[__ki] = {w}({cKi});"
                    $"{i1}uint64_t* {name}__perm = new uint64_t[{name}__n];"
                    $"{i1}for (uint64_t __pi = 0; __pi < {name}__n; __pi++) {name}__perm[__pi] = __pi;"
                    $"{i1}std::stable_sort({name}__perm, {name}__perm + {name}__n, [&](uint64_t __a, uint64_t __b) {{ return blade_rt::sort_key_less({name}__keys[__a], {name}__keys[__b]); }});"
                    $"{i1}for (uint64_t __si = 0; __si < {name}__n; __si++) {feedPerm}"
                    $"{i1}delete[] {name}__perm;"
                    $"{i1}delete[] {name}__keys;"
                    $"{ind}}} else {{"
                    $"{i1}namespace es = blade_external_sort;"
                    $"{i1}es::Stats {name}__st; blade_private_spool::Status {name}__clean;"
                    $"{i1}const auto {name}__s = es::sort({root}, {policy.TrackedWorkspaceBytes}ULL, {policy.LogicalDiskBytes}ULL, {axis}ULL, {name}__n,"
                    $"{i1}    [&](uint64_t __i) {{ return es::key_code({w}({cI})); }},"
                    $"{i1}    [&](uint64_t __p, uint64_t __o) {feedMerge}, {name}__st, {name}__clean);"
                    $"{i1}if (!{name}__s) {{"
                    $"{i1}    std::cerr << \"external sort `{name}` code=\" << int({name}__s.code) << \" os=\" << {name}__s.os_error << \" cleanup=\" << int({name}__clean.code) << std::endl;"
                    $"{i1}    blade_rt::panic(\"BL8016\", \"private intermediate resource or protocol failure\", {declPanicArgs ()});"
                    $"{i1}}}"
                    $"{i1}blade_rr::note_private_spool(\"{name}\", 2ULL * {name}__n, 2ULL * {name}__st.shape.block, {name}__st.plan.blocks, {name}__st.counters.payload_written, {name}__st.counters.payload_read, {name}__st.counters.logical_disk_high_water, {name}__st.plan.reserved_disk, {root}, {policy.TrackedWorkspaceBytes}ULL, {policy.LogicalDiskBytes}ULL);"
                    $"{ind}}}" ]
            Blade.OptimizeSort.recordSortTerminal name Blade.Effects.Applied tp.Evidence
            tp.Fed.Value <- Some acc
            (externalSortUsedCell ()).Value <- true
            Ok (lines, addVarName binding.Id name ctx)
        | None ->
        let lines =
            [ $"{ind}// external-sort v1 (ST14): `{name}` -- the grant-bound stable sort; resident cached-key form when n x (key + 16) bytes fits the resident allowance {policy.ResidentBytes}, else spool runs (mem {policy.TrackedWorkspaceBytes}, disk {policy.LogicalDiskBytes}) and one bounded-fan-in merge" ]
            @ (wrapperCode |> List.map (fun l -> ind + l))
            @ (prelude |> List.map (fun l -> ind + l))
            @ [ $"{ind}using {name}__K = std::decay_t<std::invoke_result_t<decltype({w})&, {pcpp}>>;"
                $"{ind}const uint64_t {name}__n = (uint64_t)({fst boundDim});"
                $"{ind}{elemStr}* {name}__buf = new {elemStr}[{name}__n];"
                $"{ind}if ({name}__n == 0 || {name}__n <= {policy.ResidentBytes}ULL / (sizeof({name}__K) + 16)) {{"
                $"{i1}{name}__K* {name}__keys = new {name}__K[{name}__n];"
                $"{i1}for (uint64_t __ki = 0; __ki < {name}__n; __ki++) {name}__keys[__ki] = {w}({cKi});"
                $"{i1}uint64_t* {name}__perm = new uint64_t[{name}__n];"
                $"{i1}for (uint64_t __pi = 0; __pi < {name}__n; __pi++) {name}__perm[__pi] = __pi;"
                $"{i1}std::stable_sort({name}__perm, {name}__perm + {name}__n, [&](uint64_t __a, uint64_t __b) {{ return blade_rt::sort_key_less({name}__keys[__a], {name}__keys[__b]); }});"
                $"{i1}for (uint64_t __si = 0; __si < {name}__n; __si++) {name}__buf[__si] = {cPerm};"
                $"{i1}delete[] {name}__perm;"
                $"{i1}delete[] {name}__keys;"
                $"{ind}}} else {{"
                $"{i1}namespace es = blade_external_sort;"
                $"{i1}es::Stats {name}__st; blade_private_spool::Status {name}__clean;"
                $"{i1}const auto {name}__s = es::sort({root}, {policy.TrackedWorkspaceBytes}ULL, {policy.LogicalDiskBytes}ULL, {axis}ULL, {name}__n,"
                $"{i1}    [&](uint64_t __i) {{ return es::key_code({w}({cI})); }},"
                $"{i1}    [&](uint64_t __p, uint64_t __o) {{ {name}__buf[__p] = {cO}; }}, {name}__st, {name}__clean);"
                $"{i1}if (!{name}__s) {{"
                $"{i1}    std::cerr << \"external sort `{name}` code=\" << int({name}__s.code) << \" os=\" << {name}__s.os_error << \" cleanup=\" << int({name}__clean.code) << std::endl;"
                $"{i1}    blade_rt::panic(\"BL8016\", \"private intermediate resource or protocol failure\", {declPanicArgs ()});"
                $"{i1}}}"
                $"{i1}blade_rr::note_private_spool(\"{name}\", 2ULL * {name}__n, 2ULL * {name}__st.shape.block, {name}__st.plan.blocks, {name}__st.counters.payload_written, {name}__st.counters.payload_read, {name}__st.counters.logical_disk_high_water, {name}__st.plan.reserved_disk, {root}, {policy.TrackedWorkspaceBytes}ULL, {policy.LogicalDiskBytes}ULL);"
                $"{ind}}}" ]
            @ (extentsDecl |> List.map (fun l -> ind + l))
            @ [ $$"""{{ind}}Array<{{elemStr}}, 1> {{name}} = { {{name}}__buf, {{name}}_extents };""" ]
        registerMaterializedAllocs [ MatRawData (name, ownedExtents) ]
        (externalSortUsedCell ()).Value <- true
        Ok (lines, addVarName binding.Id name ctx)
    | _ -> Error "the key does not resolve to a one-parameter callable"



and genTransposeBinding (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) (arrExpr: IRExpr) (d1: int) (d2: int) : string list * CodeGenContext =
    match genAssemblyDestFill ctx binding builder with
    | Some r -> r
    | None ->
    let ind = indentStr ctx
    let name = bindingCppName binding
    // transpose(array, [d1, d2]): hard transpose -- allocate a fresh pool at
    // the swapped extents and copy with axes d1/d2 exchanged. Eager
    // materialization (same phase-1 strategy as sort); the result is an
    // independent array with no aliasing back to the source. TypeCheck has
    // already verified both axes are arity-1 SymNone and in range.
    let (forceCode, ctx, arrExpr) = forceDeferredArrayInput ctx builder ($"{name}__arr") arrExpr
    let (elemET, elemErrCode) = inferElemTypeStrict ctx ind arrExpr "transpose"
    let elemStr = elemTypeToCpp elemET
    let matStmts =
        match materializeInlineForm emptySubst ctx.VarNames name (lazy elemStr) (IRTranspose (arrExpr, d1, d2)) with
        | Some (s, allocs) -> registerMaterializedAllocs allocs; s
        | None -> []
    let code = forceCode @ elemErrCode @ [$"{ind}// transpose: hard (swapped-extent alloc + axis-swapped copy)"] @ (matStmts |> List.map (fun s -> ind + s))
    let ctx' = addVarName binding.Id name ctx
    (code, ctx')



/// `let w = subset(A, d, lo..hi)`: the source forced first when it is a map still waiting, then the copy.
and genSubsetBinding (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) (arrExpr: IRExpr) (dim: int) (lo: IRExpr) (hi: IRExpr) : string list * CodeGenContext =
    let ind = indentStr ctx
    let name = bindingCppName binding
    let (forceCode, ctx, arrExpr) = forceDeferredArrayInput ctx builder ($"{name}__arr") arrExpr
    let (elemET, elemErrCode) = inferElemTypeStrict ctx ind arrExpr "subset"
    let matStmts =
        match materializeInlineForm emptySubst ctx.VarNames name (lazy (elemTypeToCpp elemET)) (IRSubset (arrExpr, dim, lo, hi)) with
        | Some (s, allocs) -> registerMaterializedAllocs allocs; s
        | None -> []
    let range = match subsetRange lo hi with Some (a, b) -> $"positions {a}..{b}" | None -> "a run-time range"
    let code = forceCode @ elemErrCode @ [$"{ind}// subset: {range} of dim {dim} (dense alloc + copy)"] @ (matStmts |> List.map (fun s -> ind + s))
    (code, addVarName binding.Id name ctx)

and genStackJoinBinding (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) (arrs: IRExpr list) (joinDim: int option) : string list * CodeGenContext =
    match genAssemblyDestFill ctx binding builder with
    | Some r -> r
    | None ->
    let ind = indentStr ctx
    let name = bindingCppName binding
    let opName = match joinDim with Some _ -> "join" | None -> "stack"
    // Eager materialization (same phase-1 strategy as transpose/decompact): a
    // fresh dense pool plus per-source copy nests. Every source is forced first
    // so a deferred producer materializes under its own name before the copy.
    let (forceCode, ctx, arrs) =
        arrs |> List.mapi (fun i a -> (i, a))
        |> List.fold (fun (accCode, accCtx, accArrs) (i, a) ->
            let (code, ctx', a') = forceDeferredArrayInput accCtx builder ($"{name}__src{i}") a
            (accCode @ code, ctx', accArrs @ [a'])) ([], ctx, [])
    let (elemET, elemErrCode) = inferElemTypeStrict ctx ind (List.head arrs) opName
    let elemStr = elemTypeToCpp elemET
    let form = match joinDim with Some d -> IRJoin (arrs, d) | None -> IRStack arrs
    let matStmts =
        match materializeInlineForm emptySubst ctx.VarNames name (lazy elemStr) form with
        | Some (s, allocs) -> registerMaterializedAllocs allocs; s
        | None -> []
    let note =
        match joinDim with
        | Some d -> $"{ind}// join: dense alloc (summed extent on dim {d}) + per-source offset copy"
        | None -> $"{ind}// stack: fresh leading axis (dense alloc + per-source copy)"
    let code = forceCode @ elemErrCode @ [note] @ (matStmts |> List.map (fun s -> ind + s))
    let ctx' = addVarName binding.Id name ctx
    (code, ctx')


/// ASSEMBLY DESTINATION FILL (Blade.Optimize.planAssemblyDest, rule
/// `assembly-dest v1`, F2 / PM26): a transpose / stack / join some of whose
/// operands are taken never-stored producers. Each producer cell is its
/// kernel on its operands' cells (`<name>__k<i>(x0[q], ..)`), evaluated where
/// the copy would have READ it; every other operand is a stored dense pool
/// copied flat. The destination is written once. A rank-2 axis swap runs in
/// 32 x 32 tiles. None when no operand's plan was taken here (the ordinary
/// emission then runs).
and genAssemblyDestFill (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) : (string list * CodeGenContext) option =
    let plans = Blade.Optimize.AssemblyDestTable.forAssembly binding.Id |> Map.filter (fun _ p -> p.Taken.Value)
    if plans.IsEmpty then None else
    let ind = indentStr ctx
    let name = bindingCppName binding
    let operands, swap, joinDim =
        match binding.Value with
        | IRTranspose (x, d1, d2) -> [ x ], Some (d1, d2), None
        | IRStack xs -> xs, None, None
        | IRJoin (xs, d) -> xs, None, Some d
        | _ -> [], None, None
    let litExts (t: IRType) : int64 list option =
        match t with
        | ArrayElem at ->
            let es = at.IndexTypes |> List.map (fun ix -> match ix.Extent with IRLit (IRLitInt n) -> Some n | _ -> None)
            if es |> List.forall Option.isSome then Some (es |> List.map Option.get) else None
        | _ -> None
    let elemStr =
        match binding.Type with
        | ArrayElem at -> elemTypeToCpp at.ElemType
        | _ -> "double"
    // Each operand: (prelude lines, per-flat-index cell expression, its extents).
    let folder (accCode, accCtx: CodeGenContext, accOps) (k: int, x: IRExpr) =
        match x with
        | IRVar (yid, yty) when plans.ContainsKey yid ->
            let p = plans[yid]
            let (wrapperCode, wname) = genCallableWrapper accCtx.VarNames $"{name}__k{k}" p.Kernel
            let pools =
                p.Operands |> List.mapi (fun i o ->
                    $"const auto* BLADE_RESTRICT {name}__x{k}_{i} = nested_array_utilities::pool_base({exprToCppCtx accCtx o}.data);")
            let cell (q: string) =
                let args = p.Operands |> List.mapi (fun i _ -> $"{name}__x{k}_{i}[{q}]") |> String.concat ", "
                $"{wname}({args})"
            Blade.Optimize.recordAssemblyDest p.ProducerName Blade.Effects.Applied
                (p.Evidence @ [ $"C++ lane: `{p.ProducerName}` is computed cell by cell into `{name}`'s destination" ])
            (accCode @ pools @ wrapperCode, accCtx, accOps @ [ (cell, litExts yty) ])
        | _ ->
            let (forceCode, ctx1, x') = forceDeferredArrayInput accCtx builder ($"{name}__src{k}") x
            let src = exprToCppCtx ctx1 x'
            let pool = [ $"const auto* BLADE_RESTRICT {name}__s{k} = nested_array_utilities::pool_base({src}.data);" ]
            let cell (q: string) = $"{name}__s{k}[{q}]"
            (accCode @ forceCode @ pool, ctx1, accOps @ [ (cell, litExts (inferExprType x')) ])
    let (pre, ctx, ops) = operands |> List.indexed |> List.fold folder ([], ctx, [])
    if ops |> List.exists (fun (_, e) -> e.IsNone) then
        Some ([ refusalErrorLine ind $"assembly-dest: an operand of `{name}` lost its literal extents at emission (internal)" ], addVarName binding.Id name ctx)
    else
    let ops = ops |> List.map (fun (c, e) -> (c, Option.get e))
    let srcExts = snd ops.Head
    let rank = srcExts.Length
    let outExts =
        match swap, joinDim with
        | Some (d1, d2), _ -> srcExts |> List.mapi (fun d _ -> if d = d1 then srcExts[d2] elif d = d2 then srcExts[d1] else srcExts[d])
        | None, Some jd -> srcExts |> List.mapi (fun d e -> if d = jd then ops |> List.sumBy (fun (_, es) -> es[jd]) else e)
        | None, None -> int64 ops.Length :: srcExts
    let outRank = outExts.Length
    let extentsName = $"{name}_extents"
    let (extentDecl, ownedExtents) =
        emitExtentsTable "" extentsName outRank [ for e in outExts -> ($"{e}UL", true) ]
    let allocDecl =
        arrayAlloc { Ind = ""; Elem = elemStr; Rank = outRank; Name = name
                     Symm = "nullptr"; Strict = None; Extents = extentsName }
    registerMaterializedAllocs [ MatPool (name, elemStr, outRank, "nullptr", None, ownedExtents) ]
    let dst = $"{name}__d"
    let dstDecl = [ $"{elemStr}* BLADE_RESTRICT {dst} = nested_array_utilities::pool_base({name}.data);" ]
    let strides (es: int64 list) = [ for d in 0 .. es.Length - 1 -> List.skip (d + 1) es |> List.fold (*) 1L ]
    let body =
        match swap, joinDim with
        | Some _, _ when rank = 2 ->
            let (cell, _) = ops.Head
            let n0, n1 = srcExts[0], srcExts[1]
            let srcAt = sprintf "__i * %dUL + __j" n1
            let cellAt = cell srcAt
            [ $"for (size_t __ib = 0; __ib < {n0}UL; __ib += 32) for (size_t __jb = 0; __jb < {n1}UL; __jb += 32) {{"
              $"    const size_t __ie = std::min(__ib + 32, (size_t){n0}UL), __je = std::min(__jb + 32, (size_t){n1}UL);"
              $"    for (size_t __i = __ib; __i < __ie; __i++) for (size_t __j = __jb; __j < __je; __j++) {dst}[__j * {n0}UL + __i] = {cellAt};"
              "}" ]
        | Some (d1, d2), _ ->
            // General rank: the source-ordered nest; each source cell lands at
            // its axis-swapped destination address.
            let (cell, _) = ops.Head
            let ss = strides srcExts
            let ds = strides outExts
            let swapDim d = if d = d1 then d2 elif d = d2 then d1 else d
            let v d = $"__t{d}"
            let opens = [ for d in 0 .. rank - 1 -> $"""{(String.replicate d "    ")}for (size_t {v d} = 0; {v d} < {srcExts[d]}UL; {v d}++) {{""" ]
            let sIdx = [ for d in 0 .. rank - 1 -> $"{v d} * {ss[d]}UL" ] |> String.concat " + "
            let dIdx = [ for d in 0 .. rank - 1 -> $"{v d} * {ds[swapDim d]}UL" ] |> String.concat " + "
            let closes = [ for d in rank - 1 .. -1 .. 0 -> $"""{(String.replicate d "    ")}}}""" ]
            opens @ [ $"""{(String.replicate rank "    ")}{dst}[{dIdx}] = {cell sIdx};""" ] @ closes
        | None, Some jd ->
            // join along jd: per source, for each outer index (axes < jd), one
            // contiguous block of its own extent along jd times the inner cells.
            let outer = srcExts |> List.take jd |> List.fold (*) 1L
            let inner = srcExts |> List.skip (jd + 1) |> List.fold (*) 1L
            let total = outExts[jd]
            let _, lines =
                ops |> List.fold (fun (off, acc) (cell, es) ->
                    let blk = es[jd] * inner
                    let cellAt = cell (sprintf "__o * %dUL + __q" blk)
                    let rowStride = total * inner
                    let offBase = off * inner
                    (off + es[jd],
                     acc @ [ $"for (size_t __o = 0; __o < {outer}UL; __o++) for (size_t __q = 0; __q < {blk}UL; __q++) {dst}[__o * {rowStride}UL + {offBase}UL + __q] = {cellAt};" ])) (0L, [])
            lines
        | None, None ->
            let cells = srcExts |> List.fold (*) 1L
            ops |> List.mapi (fun k (cell, _) ->
                let cellAt = cell "__q"
                let offBase = int64 k * cells
                $"for (size_t __q = 0; __q < {cells}UL; __q++) {dst}[{offBase}UL + __q] = {cellAt};")
    let label =
        match swap, joinDim with
        | Some _, _ -> "transpose"
        | None, Some _ -> "join"
        | None, None -> "stack"
    let code =
        (pre |> List.map (fun s -> ind + s))
        @ [ $"{ind}// {label}: never-stored operand(s) computed straight into the destination (assembly-dest v1)" ]
        @ ((extentDecl @ [ allocDecl ] @ dstDecl @ body) |> List.map (fun s -> ind + s))
    Some (code, addVarName binding.Id name ctx)

and genDecompactBinding (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) (arrExpr: IRExpr) (d: int) : string list * CodeGenContext =
    let ind = indentStr ctx
    let name = bindingCppName binding
    // decompact(array, d): pull the compact component at dim d out as a
    // free Idx. Hard materialization -- allocate a fresh dense pool and
    // scatter the canonical (triangular-packed) source elements into all
    // of the decompacted component's image positions, applying the per-
    // class transform (Sym copy / Antisym sign + zero diagonal / Hermitian
    // conj). TypeCheck has verified dim d targets a compact slot and that
    // the Antisym middle-peel case is excluded.
    let (forceCode, ctx, arrExpr) = forceDeferredArrayInput ctx builder ($"{name}__arr") arrExpr
    let (elemET, elemErrCode) = inferElemTypeStrict ctx ind arrExpr "decompact"
    let elemStr = elemTypeToCpp elemET
    let matStmts =
        match materializeInlineForm emptySubst ctx.VarNames name (lazy elemStr) (IRDecompact (arrExpr, d)) with
        | Some (s, allocs) -> registerMaterializedAllocs allocs; s
        | None -> []
    let code = forceCode @ elemErrCode @ [$"{ind}// decompact: hard (dense alloc + symmetry-expanding scatter)"] @ (matStmts |> List.map (fun s -> ind + s))
    let ctx' = addVarName binding.Id name ctx
    (code, ctx')



and genArrayNegateConjugateBinding (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) (arrExpr: IRExpr) : string list * CodeGenContext =
    let ind = indentStr ctx
    let name = bindingCppName binding
    // Whole-array eager negate/conjugate (the cheap intra-group transposes).
    // Type-preserving: same-shape alloc + flat contiguous-pool transform.
    let isConj = (binding.Value.IsIRArrayConjugate)
    let label = if isConj then "conjugate" else "negate"
    let (forceCode, ctx, arrExpr) = forceDeferredArrayInput ctx builder ($"{name}__arr") arrExpr
    let (elemET, elemErrCode) = inferElemTypeStrict ctx ind arrExpr ($"array_{label}")
    let elemStr = elemTypeToCpp elemET
    let form = if isConj then IRArrayConjugate arrExpr else IRArrayNegate arrExpr
    let matStmts =
        match materializeInlineForm emptySubst ctx.VarNames name (lazy elemStr) form with
        | Some (s, allocs) -> registerMaterializedAllocs allocs; s
        | None -> []
    let code = forceCode @ elemErrCode @ [$"{ind}// array_{label}: whole-array eager transform (same-shape alloc + pool loop)"] @ (matStmts |> List.map (fun s -> ind + s))
    let ctx' = addVarName binding.Id name ctx
    (code, ctx')



and genGramBinding (ctx: CodeGenContext) (binding: IRBinding) (_builder: IRBuilder) : string list * CodeGenContext =
    let ind = indentStr ctx
    let name = bindingCppName binding
    // gram(A, B) = A * B^H. Materialized as a triangular (same-array,
    // symmetric/Hermitian) or full (distinct, dense) scatter with an inner
    // contracted-axis reduction. The shared helper emits the statement form.
    let elemStr =
        match binding.Type with
        | ArrayElem at -> irTypeToCpp at.ElemType
        | _ -> "double"
    let matStmts =
        match materializeInlineForm emptySubst ctx.VarNames name (lazy elemStr) binding.Value with
        | Some (s, allocs) -> registerMaterializedAllocs allocs; s
        | None -> []
    let code = [$"{ind}// gram: A * B^H (Gram product)"] @ (matStmts |> List.map (fun s -> ind + s))
    let ctx' = addVarName binding.Id name ctx
    (code, ctx')


and genGramApplyBinding (ctx: CodeGenContext) (binding: IRBinding) (_builder: IRBuilder) : string list * CodeGenContext =
    // gram_apply(A, B, x) = A * (B^H * x): the action of gram(A, B) on x,
    // materialized as two rank-1 pools (B^H x, then A times it) and never the
    // m x p matrix. The shared helper emits the statement form.
    let ind = indentStr ctx
    let name = bindingCppName binding
    let elemStr =
        match binding.Type with
        | ArrayElem at -> irTypeToCpp at.ElemType
        | _ -> "double"
    let matStmts =
        match materializeInlineForm emptySubst ctx.VarNames name (lazy elemStr) binding.Value with
        | Some (s, allocs) -> registerMaterializedAllocs allocs; s
        | None -> []
    let code = [$"{ind}// gram_apply: A * (B^H * x) (Gram action, no m x p pool)"] @ (matStmts |> List.map (fun s -> ind + s))
    let ctx' = addVarName binding.Id name ctx
    (code, ctx')


and genMatmulBinding (ctx: CodeGenContext) (binding: IRBinding) (_builder: IRBuilder) : string list * CodeGenContext =
    // matmul(A, B) = A * B. Dense m x n result. Same shape as genGramBinding:
    // the shared materialize helper emits the statement form (allocation plus
    // one `blade_linalg::blade_matmul` dispatch call).
    let ind = indentStr ctx
    let name = bindingCppName binding
    let elemStr =
        match binding.Type with
        | ArrayElem at -> irTypeToCpp at.ElemType
        | _ -> "double"
    let matStmts =
        match materializeInlineForm emptySubst ctx.VarNames name (lazy elemStr) binding.Value with
        | Some (s, allocs) -> registerMaterializedAllocs allocs; s
        | None -> []
    let code = [$"{ind}// matmul: A * B (dense matrix product)"] @ (matStmts |> List.map (fun s -> ind + s))
    let ctx' = addVarName binding.Id name ctx
    (code, ctx')


and genEighBinding (ctx: CodeGenContext) (binding: IRBinding) (_builder: IRBuilder) : string list * CodeGenContext =
    // eigh(S) -> (Q, LAM). The one linalg binding whose value is a TUPLE, so
    // unlike gram/matmul there is no single element type to pass down: the
    // shared helper derives both from the operand (see materializeEighForm's
    // design note). `binding.Type` here is the `IRTTuple` inferEigh built; the
    // emitted `std::tuple<...>` spelling is derived from the operand instead, so
    // the two cannot drift apart through a stale binding type.
    let ind = indentStr ctx
    let name = bindingCppName binding
    let matStmts =
        match materializeInlineForm emptySubst ctx.VarNames name (lazy "") binding.Value with
        | Some (s, allocs) -> registerMaterializedAllocs allocs; s
        | None -> []
    let code =
        [$"{ind}// eigh: symmetric/Hermitian eigendecomposition -> (Q, LAM)"]
        @ (matStmts |> List.map (fun s -> ind + s))
    let ctx' = addVarName binding.Id name ctx
    (code, ctx')


and genLuBinding (ctx: CodeGenContext) (binding: IRBinding) (_builder: IRBuilder) : string list * CodeGenContext =
    // lu(A) -> (LU, piv): a TUPLE value like eigh's, two pools under derived
    // names bound to one make_tuple; the shared helper derives both element
    // types itself.
    let ind = indentStr ctx
    let name = bindingCppName binding
    // The column-major companion (Optimize.planLuCompanion, gap G109): main's
    // top level only, where nothing is scope-freed and the companion object
    // lives as long as the factor value.
    let companion =
        match binding.Value with
        | IRLu mExpr when Blade.Optimize.LuCompanionTable.isFactor binding.Id && (currentAllocScope ()).IsNone ->
            Some mExpr
        | _ -> None
    let matStmts =
        match companion with
        | Some mExpr ->
            (match materializeLuFormWith emptySubst ctx.VarNames name mExpr (Some (binding.Id, $"{name}__lucm")) with
             | Some (s, allocs) -> registerMaterializedAllocs allocs; s
             | None -> [])
        | None ->
        match materializeInlineForm emptySubst ctx.VarNames name (lazy "") binding.Value with
        | Some (s, allocs) -> registerMaterializedAllocs allocs; s
        | None -> []
    let code =
        [$"{ind}// lu: partial-pivoted LU factorization -> (LU, piv), kept for repeated solves"]
        @ (matStmts |> List.map (fun s -> ind + s))
    let ctx' = addVarName binding.Id name ctx
    (code, ctx')


and genLuSolveBinding (ctx: CodeGenContext) (binding: IRBinding) (_builder: IRBuilder) : string list * CodeGenContext =
    // lu_solve(LU, piv, b) -> x: one array result, genSolveBinding's shape.
    let ind = indentStr ctx
    let name = bindingCppName binding
    let elemStr =
        match binding.Type with
        | ArrayElem at -> irTypeToCpp at.ElemType
        | _ -> "double"
    // An admitted solve of a factor whose companion the routed arm built
    // (Optimize.planLuCompanion, gap G109) reads it; the plan's LAST admitted
    // solve releases it after itself (a solve emitted later answers through
    // the copy: blade_lu_solve_cm_d).
    let companion =
        match binding.Value, Blade.Optimize.LuCompanionTable.factorOfSolve binding.Id with
        | IRLuSolve (lExpr, pExpr, rExpr, transposed), Some fid when (currentAllocScope ()).IsNone ->
            luCompanionOf fid |> Option.map (fun cm -> (cm, lExpr, pExpr, rExpr, transposed, Blade.Optimize.LuCompanionTable.isLastSolve binding.Id))
        | _ -> None
    let matStmts =
        match companion with
        | Some (cm, lExpr, pExpr, rExpr, transposed, last) ->
            (match materializeLuSolveFormWith emptySubst ctx.VarNames name elemStr lExpr pExpr rExpr transposed (Some cm) with
             | Some (s, allocs) ->
                registerMaterializedAllocs allocs
                if last then s @ [ $"blade_lapack::blade_lu_cm_release({cm}); /* lu-companion: the last admitted solve */" ] else s
             | None -> [])
        | None ->
        match materializeInlineForm emptySubst ctx.VarNames name (lazy elemStr) binding.Value with
        | Some (s, allocs) -> registerMaterializedAllocs allocs; s
        | None -> []
    let code = [$"{ind}// lu_solve: apply a stored LU factorization (no refactoring)"] @ (matStmts |> List.map (fun s -> ind + s))
    let ctx' = addVarName binding.Id name ctx
    (code, ctx')


and genSolveBinding (ctx: CodeGenContext) (binding: IRBinding) (_builder: IRBuilder) : string list * CodeGenContext =
    // solve(A, b) -> x. Same shape as genMatmulBinding: one array result, one
    // element type, and the shared materialize helper emits the statement form
    // (allocation plus either the LU loop nest or one `blade_lapack::blade_solve`
    // dispatch call, per the availability gate).
    let ind = indentStr ctx
    let name = bindingCppName binding
    let elemStr =
        match binding.Type with
        | ArrayElem at -> irTypeToCpp at.ElemType
        | _ -> "double"
    let matStmts =
        match materializeInlineForm emptySubst ctx.VarNames name (lazy elemStr) binding.Value with
        | Some (s, allocs) -> registerMaterializedAllocs allocs; s
        | None -> []
    let code =
        [$"{ind}// solve: A.x = b by partial-pivoted LU -> x"]
        @ (matStmts |> List.map (fun s -> ind + s))
    let ctx' = addVarName binding.Id name ctx
    (code, ctx')



and genReduceBinding (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) (arrExpr: IRExpr) (kernelExpr: IRExpr) (initExpr: IRExpr option) : string list * CodeGenContext =
    // A FOLD KERNEL CAPTURE of a deferred map over a STORED operand
    // (`reduce(x, lambda(a, b) -> a + b + d(1), 0.0)`) is a forcing use made
    // before the traversal, under the map's own name (formalism 10.2, gap
    // G214; Codex diff review round 1): the kernel forwards `d` by name, and
    // `d` was only a deferred comment (BL9002), its failure never evaluated
    // once the interpreter stopped forcing on an extent read (G218).
    let capIds =
        (match kernelExpr with IRTuple ks -> ks | k -> [ k ])
        |> List.collect (collectDeferredKernelCaptures ctx)
        |> List.distinct
        |> List.filter (fun id ->
            match Map.tryFind id ctx.DeferredComputations with
            | Some (IRApplyCombinator _ | IRComposeApply _ | IRFunctorMap _ | IRGuard _ | IRChoice _ | IRFallback _ | IRVar _) -> true
            | _ -> false)
    let (capLines, ctx) = capIds |> forceDeferredBindingIds ctx builder ($"{bindingCppName binding}__fcap")
    let (code, ctx') = genReduceBindingInner ctx binding builder arrExpr kernelExpr initExpr
    (capLines @ code, ctx')

and genReduceBindingInner (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) (arrExpr: IRExpr) (kernelExpr: IRExpr) (initExpr: IRExpr option) : string list * CodeGenContext =
    // sort-terminal v1 (D5 / G127): the sort fed this fold in sorted order
    match Blade.OptimizeSort.SortTerminalTable.tryFold binding.Id |> Option.bind _.Fed.Value with
    | Some acc ->
        let name = bindingCppName binding
        let ty = irTypeToCpp binding.Type
        ([ $"{indentStr ctx}const {ty} {name} = {acc}; // sort-terminal v1: folded in the sort's sorted order" ], addVarName binding.Id name ctx)
    | None ->
    let sparseTerminal = Blade.Optimize.certifySparseWildcardFold ctx.StreamTerminalModule binding arrExpr kernelExpr initExpr
    match arrExpr, sparseTerminal with
    | _, Ok plan when ctx.ParamIds.IsEmpty && ctx.TilePlans.IsEmpty && ctx.TileReads.IsEmpty && ctx.StreamedArrays.IsEmpty
                      && not (ctx.DeferredComputations.ContainsKey plan.ParentId) && Map.containsKey plan.ParentId ctx.VarNames ->
        genSparseWildcardFold ctx binding plan
    | GatherTeardown routine, _ ->
        genReduceOverGather ctx binding builder arrExpr kernelExpr initExpr routine sparseTerminal
    // An inline ARRAY-RETURNING CALL as the operand: the fold below spells its
    // operand at every element read, so the call ran n + 1 times and leaked
    // every pool. Bind it once right before the fold (operand before seed, the
    // interpreter's order), fold the binding, free a caller-owned pool after
    // (the guard of CodeGenExpr.bindInlineArrayCall). Statement-level twin of
    // bindInlineArrayCall; a kept user call at statement level was already
    // bound to its own let by Optimize.elideCallsModule.
    | InlineArrayCall _, _ ->
        genReduceOverInlineCall ctx binding builder arrExpr kernelExpr initExpr
    // An inline ROW VIEW as the operand (`reduce(d(j), (+), 7 % z)`, gap G207
    // (ii)): the fold below re-evaluated the view -- and its BL8006 subscript
    // check -- at every element read, after the seed. Bound once before the
    // seed (operand before seed, the LLVM lane's and the interpreter's order),
    // a borrowed view: nothing to free.
    | InlineRowView _, _ ->
        let ind = indentStr ctx
        let vname = (bindingCppName binding) + "__view"
        let ty = inferExprType arrExpr
        let viewLine = $"{ind}auto {vname} = {exprToCppCtx ctx arrExpr};"
        let (lines, ctx') = genReduceBinding ctx binding builder (IRParam (vname, 0, ty)) kernelExpr initExpr
        ([ viewLine ] @ lines, ctx')
    // A row or a member of what a call returns (gap G1067): the call is bound once, as a
    // whole one's is, and what the caller owns of it is freed after the fold.
    | ReadOffCall (call, readOf), _ ->
        let ind = indentStr ctx
        let cname = (bindingCppName binding) + "__call"
        let fold = IRReduce (arrExpr, kernelExpr, initExpr)
        let (keep, frees) =
            if exprMayRetain fold || not (Blade.Optimize.holdsNoStorage (inferExprType fold)) then ("", "")
            else
                (emission ()).Tables.ScratchArrays.Add cname |> ignore
                callArrayFrees (exprToCppCtx ctx) call cname
        let line (text: string) = if text.Trim() = "" then [] else [ ind + text.Trim() ]
        let callLine = $"{ind}auto {cname} = {exprToCppCtx ctx call};"
        let (lines, ctx') = genReduceBinding ctx binding builder (readOf (IRParam (cname, 0, inferExprType call))) kernelExpr initExpr
        ([ callLine ] @ line keep @ lines @ line frees, ctx')
    // Compaction fusion (B4a/c): the fold of a planned `y * y` reads `y`'s
    // compact buffer (CodeGenExpr.renderCompactionFold); its map let emitted
    // only a comment.
    | IRVar (mid, _), _ when initExpr.IsNone && (Blade.Optimize.CompactionTable.tryFoldMap mid).IsSome ->
        let ind = indentStr ctx
        let name = bindingCppName binding
        let plan = (Blade.Optimize.CompactionTable.tryFoldMap mid).Value
        ([ $"{ind}double {name} = {(renderCompactionFold ctx.VarNames plan kernelExpr)};" ], addVarName binding.Id name ctx)
    | _, _ ->
    let ind = indentStr ctx
    let name = bindingCppName binding
    // reduce(array, op): T/S reduction. Consumes the innermost dim by a
    // binary kernel, producing a scalar (rank-1 input only for now).
    //
    // Empty-array handling (post-extents integration):
    //   - Static extent > 0: standard loop, no runtime check
    //     (typecheck already proved non-emptiness)
    //   - Dynamic extent: emit a runtime guard that aborts cleanly on
    //     empty rather than reading uninitialized memory from arr[0]
    //   - Static extent = 0: typecheck rejects before reaching here
    //
    // Section kernels like (+) lower to callables during Lowering
    // with properly-resolved scalar types. Resolution flows
    // through `resolveCallable`.
    let arrName = exprToCppCtx ctx arrExpr
    let (elemType, elemErrCode) = inferElemTypeStrict ctx ind arrExpr "reduce"
    let elemStr = elemTypeToCpp elemType

    // Length accessor: a rank-1 ragged-family operand (a let-bound row of
    // a ragged/DepIdx array or of a group_by result) is a RaggedRow<T>,
    // which carries its length inline as `.len` -- not `.extents[0]`.
    // Same predicate the expression-form reduce, IRExtent, and the
    // sub-view binding use, so the accessor always matches the declared
    // type. Element access `%s[%s]` works for both via operator[].
    let isRaggedRowOperand =
        match inferExprType arrExpr with
        | ArrayElem at -> isRaggedRowType at
        | _ -> false
    // A compound operand reduces over its compact buffer: bound =
    // cardinality * trailing_stride (all present values), elements via
    // .data[i]. This is what makes `reduce(compound(A, mask(A, p)), (+))`
    // -- SQL's SUM(x) WHERE p -- a one-liner. Mirrors the expression-form
    // reduce's compound handling.
    let isCompoundOperand =
        match inferExprType arrExpr with
        | ArrayElem at -> isCompoundArrayType at || isSparseArrayType at
        | _ -> false
    let boundExpr =
        if isRaggedRowOperand then $"{arrName}.len"
        elif isCompoundOperand then $"({arrName}.idx->cardinality * {arrName}.trailing_stride)"
        // Dense operand: the shared literal-or-runtime rule, exactly as the
        // expression-form reduce already does. The two forms emit the same
        // fold over the same array and must agree on its trip count.
        else
            match inferExprType arrExpr with
            | ArrayElem at -> literalOrRuntimeExtentOfArray at arrName 0
            | _ -> $"{arrName}.extents[0]"
    let elemAt (i: string) =
        if isCompoundOperand then $"{arrName}.data[{i}]"
        else $"{arrName}[{i}]"

    // Decide whether to emit a runtime extent check based on whether
    // the array's innermost-dim extent is statically known.
    let isStaticallyNonEmpty =
        match inferExprType arrExpr with
        | ArrayElem at when at.IndexTypes.Length >= 1 ->
            match tryEvalIntIR (at.IndexTypes[at.IndexTypes.Length - 1].Extent) with
            | Some n -> n > 0L
            | None -> false
        | _ -> false

    let guardLines =
        // The 3-arg (init) form defines the empty fold as init, so it never
        // needs an emptiness guard, static or dynamic.
        if isStaticallyNonEmpty || initExpr.IsSome then []
        else [
            $"{ind}// reduce: dynamic extent -- runtime non-emptiness guard"
            $"{ind}if ({boundExpr} == 0) {{ blade_rt::panic(\"BL8003\", \"reduce: empty array, no reduction possible\", {(declPanicArgs ())}); }}"
        ]

    // Comm-licensed parallel fold. `where ... omp` on the fold kernel is the
    // opt-in; the LICENCE (declared comm, or a builtin body) is what makes the
    // reorder sound (typecheck refuses the unlicensed combination, BL4016).
    // Two emitted shapes:
    //   Path A -- builtin `+`/`*` over a real arithmetic element type: one
    //     `#pragma omp parallel for simd reduction(<op>:acc)` over the flat
    //     sweep -- the serial fold up to reassociation, nothing else changes.
    //   Path B -- any other licensed kernel: manual contiguous chunks with a
    //     per-thread partial, each seeded from its OWN first element (chunk 0
    //     inherits the caller's seed via fixed-order combine), so no identity
    //     element is needed. Deterministic for a fixed OMP_NUM_THREADS.
    // Both are flat 1-D sweeps (`reduce` takes rank-1 arrays only); compound/
    // sparse operands walk their contiguous `.data` buffer of present cells.
    // The REPRO build (`fpReproEnabled`, BLADE_FP_REPRO=1) keeps the serial
    // association of every fold, the thread-level forms included: both paths
    // reassociate (Path A through the reduction clause, Path B through its
    // per-thread partials), so neither survives it. The fold then lands on the
    // serial arm below, and `pathBSuppressedNote` says why.
    // DECISION 6 (lead ruling L3; S4's G51 (b)): every reassociated form here
    // -- Path B's chunks and the K lanes below; Path A's builtin `+`/`*` passes
    // the same audit -- needs the fold kernel proved unable
    // to fail (`foldReassocRefusal`): a licence reorders VALUES, it does not
    // license a failure the serial chain does not reach. A fold refused here
    // keeps the serial chain, and the plan and the omp census say why.
    let foldFailRefusal =
        match resolveCallable kernelExpr with
        | Some c when c.Params.Length = 2 && fpReassocEnabled () && foldReorderClaimed c ->
            foldReassocRefusal ctx.DeferredComputations c
        | _ -> None
    let parallelFold =
        match resolveCallable kernelExpr with
        | Some c when c.Params.Length = 2 && c.IsOmpParallel && foldReorderLicensed c
                      && fpReassocEnabled () && foldFailRefusal.IsNone -> Some c
        | _ -> None
    // Path A additionally needs an element type OpenMP's built-in reduction
    // identities are defined for. Complex (and anything non-arithmetic) takes
    // Path B, which needs no identity.
    let pathAOp =
        match parallelFold with
        | Some c ->
            (match elemType with
             | IRTScalar (ETFloat64 | ETFloat32 | ETInt64 | ETInt32 | ETNat32 | ETNat64) ->
                foldKernelBuiltinOp c |> Option.bind (fun op ->
                    ompReductionOperator op |> Option.map (fun r -> (op, r)))
             | _ -> None)
        | None -> None
    // Hoisted sweep bound. OpenMP's canonical loop form wants a loop-invariant
    // upper bound, and the compound operand's is a two-field product through a
    // pointer -- computed once here for both parallel paths. (The serial path
    // keeps using `boundExpr` inline, byte-identical to before.)
    let rnName = $"__rn_{name}"
    // BUILD KNOB, applied ONE LEVEL ABOVE the two paths because they need
    // DIFFERENT suppressions and the difference is not arbitrary:
    //
    //   Path A is `parallel for simd reduction(op:acc)` -- TWO constructs. Only
    //     `parallel for` opens a team; `simd reduction` is vectorization the
    //     `omp` licence already paid for and the knob is not about. So Path A
    //     stays Path A, minus the team: the `BLADE_OMP_SIMD_REDUCTION` form
    //     `fpReassocSimdStmts` already emits at the BLADE_FP_REASSOC sites.
    //     REUSED rather than re-spelled, so the suppressed Path A and the knob's
    //     own simd sites cannot drift into two different summation shapes.
    //   Path B is a hand-written team (`#pragma omp parallel num_threads`,
    //     `omp_get_max_threads`, per-thread partials). There is no vector half
    //     to keep -- the whole construction IS the threading -- so it is
    //     suppressed wholesale by making `parallelFold` invisible below, which
    //     lands the fold on the SAME serial/lane arms an unlicensed kernel
    //     takes. No `omp_get_*` call survives anywhere in the output.
    //
    // See `ompThreadEmissionEnabled` for why this is a build decision.
    let ompThreadsOn = ompThreadEmissionEnabled ()
    // Census line for a Path B fold this build serialized. The arms it lands on
    // (lane / plain serial) are the ones an UNLICENSED kernel takes and emit
    // nothing about omp on their own, so without this the dropped clause would
    // be invisible -- the same silence `ompSuppressedMarker` exists to prevent
    // in the loop nests. Empty for Path A (which emits its own marker beside the
    // simd form it keeps) and for a kernel that never asked for omp.
    // A FUNCTION, called only at the arms that splice it: its census phrase is
    // also the plan's decision record (ompSuppressedPhrase), so it must not be
    // computed for an arm that emits something else (Path A with the team
    // suppressed prints its own).
    let pathBSuppressedNote () =
        if parallelFold.IsSome && not ompThreadsOn
        then [ $"{ind}// {(ompSuppressedPhrase (ompThreadsSuppressedReason ()))}" ]
        else
        // The `where repro` veto: the kernel (or the named function its eta
        // wrapper calls) demands the serial operation sequence, so
        // foldReorderLicensed said no and the fold lands on the serial arms
        // below -- which say nothing about omp on their own. Same
        // silence-prevention as the knob note above; without it a
        // comm-licensed `omp, repro` fold would drop its omp request with no
        // trace in the emitted text.
        match resolveCallable kernelExpr with
        | Some c when c.Params.Length = 2 && c.IsOmpParallel && foldKernelReproVetoed c ->
            let why = "fold kernel is `where repro` (the operation order is the contract; reorder licence vetoed)"
            [ $"{ind}// {(ompSuppressedPhrase why)}" ]
        // Decision 6 (L3): the kernel may fail, so no team.
        | Some c when c.Params.Length = 2 && c.IsOmpParallel && foldFailRefusal.IsSome ->
            [ $"{ind}// {(ompSuppressedPhrase (foldReassocOmpReason foldFailRefusal.Value))}" ]
        // G444: a `comm` licence reorders only a kernel proved associative.
        | Some c when c.Params.Length = 2 && c.IsOmpParallel && not (foldReorderLicensed c)
                      && not (callableMayWrite c) && (foldKernelBuiltinOp c).IsNone ->
            [ $"{ind}// {(ompSuppressedPhrase (foldAssocRefusal c |> Option.defaultWith (fun () -> unlicensedFoldForm c)))}" ]
        // The BUILD-WIDE twin of the veto above: BLADE_FP_REPRO=1 is `where
        // repro` on every fold kernel at once, so an `omp` request it declines
        // gets the same census line, naming the knob.
        | Some c when c.Params.Length = 2 && c.IsOmpParallel && foldReorderLicensed c && fpReproEnabled () ->
            [ $"{ind}// {(ompSuppressedPhrase (fpReproReason ()))}" ]
        | _ -> []
    // STREAMED FOLD (docs/plans/structural/07, decision D6 as read: a fold over
    // a segmented axis is the plain flat fold at the API). The operand is a
    // rank-1 variable bound with `.stream`: no array exists, so the fold walks
    // the store one block at a time -- the block is the store's own chunk
    // edge -- and folds the cells in STORAGE ORDER. That is the same operation
    // sequence as the flat fold over a materialized copy, so the two agree
    // bitwise; nothing is reassociated and no reorder licence is asked
    // (`omp` on the kernel is noted and ignored: the store is read serially).
    // Keyed by the binding's NAME, not by `arrName`: a streamed operand
    // RENDERS as the refusal sentinel (it is not materialized), which is
    // exactly right for every non-streamed path below and never matches here.
    let streamedKey =
        match arrExpr with
        | IRVar (vid, _) -> Map.tryFind vid ctx.VarNames |> Option.defaultValue arrName
        | _ -> arrName
    let streamedFold = tryGenStreamedArrayFold ctx binding kernelExpr initExpr ind name elemErrCode elemStr pathAOp streamedKey
    match streamedFold with
    | Some code -> (code, addVarName binding.Id name ctx)
    | None ->
    let fold (threads: bool) = genReduceArrayFoldCode ctx kernelExpr initExpr ind name elemErrCode elemStr boundExpr elemAt guardLines parallelFold pathAOp rnName threads pathBSuppressedNote foldFailRefusal
    let code =
        match resolveCallable kernelExpr with
        | Some c when ompThreadsOn && (pathAOp.IsSome || parallelFold.IsSome) && not (ompTestModeEnabled ()) ->
            (match runTimeCutoff [ c.Body ] with
             | Some trips ->
                 foldByLength ind name elemStr $"(size_t)({boundExpr}) >= {trips}UL" (fold true) (fun () -> inSerialArm (fun () -> fold false))
             | None -> fold true)
        | _ -> fold ompThreadsOn
    let ctx' = addVarName binding.Id name ctx
    (code, ctx')

/// genReduceBindingInner's sparse wildcard terminal (sparse-wildcard-fold v1).
and private genSparseWildcardFold (ctx: CodeGenContext) (binding: IRBinding) (plan: Blade.Optimize.SparseWildcardFoldPlan) : string list * CodeGenContext =
    let ind = indentStr ctx
    let name = bindingCppName binding
    let parent = ctx.VarNames[plan.ParentId]
    let ordinal = name + "__sparse_r"
    let (wrapper, foldName) = genCallableWrapper ctx.VarNames name plan.Fold
    recordFoldForm name (serialFoldForm ()) "sparse wildcard terminal: supplied key order, no residual gather"
    Blade.Effects.Decisions.record
        { Blade.Effects.Rule = "sparse-wildcard-fold"; Version = 1; Span = declSpanOf binding.Name
          Subject = binding.Name; Outcome = Blade.Effects.Applied
          Evidence = [ "stored sparse constructor, validation and ownership retained"
                       "one supplied-key ordinal scan; no residual ranks, copied values or extent buffer" ] }
    let lines =
        (wrapper |> List.map (fun line -> ind + line)) @
        [ $"{ind}// sparse wildcard terminal: no residual gather"
          $"{ind}double {name} = {exprToCppCtx ctx plan.Seed};"
          $$"""{{ind}}for (size_t {{ordinal}} = 0; {{ordinal}} < {{parent}}.idx->cardinality; ++{{ordinal}}) {"""
          $$"""{{ind}}    if ({{parent}}.idx->unhash({{ordinal}})[{{plan.PinAxis}}] == (size_t){{plan.Pin}}) {"""
          $"{ind}        {name} = {foldName}({name}, {parent}.data[{ordinal}]);"
          $"{ind}    }}"
          $"{ind}}}" ]
    (lines, addVarName binding.Id name ctx)

/// genReduceBindingInner over an inline partial sparse read (gathered once, folded, freed).
and private genReduceOverGather (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) (arrExpr: IRExpr) (kernelExpr: IRExpr) (initExpr: IRExpr option) (routine: string) (sparseTerminal: Result<Blade.Optimize.SparseWildcardFoldPlan, string>) : string list * CodeGenContext =
    (match sparseTerminal with
     | Error why ->
         Blade.Effects.Decisions.record
             { Blade.Effects.Rule = "sparse-wildcard-fold"; Version = 1; Span = declSpanOf binding.Name
               Subject = binding.Name; Outcome = Blade.Effects.Declined why; Evidence = [] }
     | Ok _ -> ())
    // An inline partial sparse read as the operand: the fold below spells
    // its operand at every element read, the bound and the guard, so the
    // gather ran (and leaked) once per access. Gather once into a named
    // temp, fold the temp, and free it right after: the fold's result is
    // a scalar, and nothing else names the temp. Statement-level twin of
    // CodeGenExpr.bindInlineGathers.
    let ind = indentStr ctx
    let gname = (bindingCppName binding) + "__gath"
    let gatherLine = $"{ind}auto {gname} = {exprToCppCtx ctx arrExpr};"
    let (lines, ctx') =
        genReduceBinding ctx binding builder (IRParam (gname, 0, inferExprType arrExpr)) kernelExpr initExpr
    // gap G221: a fold kernel that may RETAIN the gather keeps it alive
    let teardown =
        if exprMayRetain (IRReduce (arrExpr, kernelExpr, initExpr)) then []
        else [ $"{ind}nested_array_utilities::{routine}({gname});" ]
    ([ gatherLine ] @ lines @ teardown, ctx')

/// genReduceBindingInner over an inline array-returning call (bound once, folded, freed).
and private genReduceOverInlineCall (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) (arrExpr: IRExpr) (kernelExpr: IRExpr) (initExpr: IRExpr option) : string list * CodeGenContext =
    let ind = indentStr ctx
    let cname = (bindingCppName binding) + "__call"
    if Blade.Optimize.holdsNoStorage (inferExprType (IRReduce (arrExpr, kernelExpr, initExpr))) then (emission ()).Tables.ScratchArrays.Add cname |> ignore
    else (emission ()).Tables.PoolOwners[cname] <- Some binding.Id
    let ty = inferExprType arrExpr
    let callLine = $"{ind}auto {cname} = {exprToCppCtx ctx arrExpr};"
    let (lines, ctx') = genReduceBinding ctx binding builder (IRParam (cname, 0, ty)) kernelExpr initExpr
    // (an array the call may have handed back is told from a new one right after it,
    // gap G964)
    let (flag, mayBeNewFrees) =
        match mayBeNewCall arrExpr with
        | Some _ when not (exprMayRetain (IRReduce (arrExpr, kernelExpr, initExpr))) ->
            let (flag, frees) = callArrayFrees (exprToCppCtx ctx) arrExpr cname
            ([ ind + flag.TrimStart() ], [ ind + frees.TrimStart() ])
        | _ -> ([], [])
    let free =
        match arrExpr, stripUnits ty with
        | _ when not mayBeNewFrees.IsEmpty -> mayBeNewFrees
        | IRApp (f, _, _), ArrayElem at
                when freshReturnOf f = FreshPool && isFreeableKeyedArrayType at
                     && not (exprMayRetain (IRReduce (arrExpr, kernelExpr, initExpr))) ->
            [ $"{ind}nested_array_utilities::deallocate_sparse({cname});" ]
        // a choice between such calls (gap G1107)
        | (IRIf _ | IRMatch _), ArrayElem _ when not (exprMayRetain (IRReduce (arrExpr, kernelExpr, initExpr))) ->
            (match (snd (callArrayFrees (exprToCppCtx ctx) arrExpr cname)).Trim() with
             | "" -> []
             | free -> [ ind + free ])
        | IRApp (f, _, _), ArrayElem at
            when freshReturnOf f = FreshPool
                 && not (exprMayRetain (IRReduce (arrExpr, kernelExpr, initExpr)))
                 && isFreeableDenseArrayType at
                 && classifyOutputStorage ty = AllocDense
                 && not (hasRealSymmetry (buildSymmVec ty)) ->
            [ $"{ind}{denseFree (elemTypeToCpp at.ElemType) (arrayRank at) cname};" + (if returnsOwnTable f then "" else plainFreeMark cname) ]
            @ (if returnsOwnTable f then [ $"{ind}delete[] {cname}.extents;" ] else [])
        | _ -> []
    ([ callLine ] @ flag @ lines @ free, ctx')

/// genReduceBindingInner's STREAMED fold over a rank-1 `.stream` variable (its comment is at the call):
/// None when the operand is not streamed.
and private tryGenStreamedArrayFold (ctx: CodeGenContext) (_binding: IRBinding) (kernelExpr: IRExpr) (initExpr: IRExpr option) (ind: string) (name: string)
        (elemErrCode: string list) (elemStr: string) (pathAOp: (IRBinOp * string) option) (streamedKey: string) : string list option =
    match Map.tryFind streamedKey ctx.StreamedArrays with
    | Some spec when spec.VarType.IndexTypes.Length = 1 ->
        let pspec = (Blade.ProviderRegistry.tryFind spec.Provider).Value
        match pspec.GenStreamRows, pspec.StreamRowsBlock with
        | Some genRows, Some blockOf ->
            let n =
                match spec.VarType.IndexTypes[0].Extent with
                | IRLit (IRLitInt n) -> n
                | _ -> raise (Blade.Diagnostics.BladeDiagnosticException (Blade.Diagnostics.Codes.backendLimit Blade.Ast.noSpan ($"streamed fold over '{spec.VarName}' needs a static extent")))
            let block = max 1L (blockOf spec.FilePath spec.VarName)
            let blk = $"{name}__blk"
            let stepOf (acc: string) (cell: string) : string * string list =
                match resolveCallable kernelExpr with
                | Some callable when callable.Params.Length = 2 ->
                    (match pathAOp with
                     | Some (op, _) -> ($"{acc} {(binOpToCpp op)} {cell}", [])
                     | None ->
                         let (wrapperCode, wname) = genCallableWrapper ctx.VarNames name callable
                         ($"{wname}({acc}, {cell})", wrapperCode |> List.map (fun s -> ind + s)))
                | _ -> raise (Blade.Diagnostics.BladeDiagnosticException (Blade.Diagnostics.Codes.backendLimit Blade.Ast.noSpan ($"streamed fold over '{spec.VarName}': the kernel must be a two-argument fold kernel")))
            let (stepExpr, wrapperLines) = stepOf name $"{blk}[__q]"
            let seedLines, firstGuard =
                match initExpr with
                | Some initE -> ([ $"{ind}{elemStr} {name} = {(exprToCppCtx ctx initE)};" ], "")
                | None ->
                    if n <= 0L then
                        raise (Blade.Diagnostics.BladeDiagnosticException (Blade.Diagnostics.Codes.backendLimit Blade.Ast.noSpan ($"streamed fold over '{spec.VarName}': the variable is empty and the fold has no seed")))
                    ([ $"{ind}{elemStr} {name} = ({elemStr})0;"; $"{ind}bool {name}__first = true;" ],
                     $"if ({name}__first) {{ {name} = {blk}[__q]; {name}__first = false; }} else ")
            let ompNote =
                match resolveCallable kernelExpr with
                | Some c when c.IsOmpParallel ->
                    let why = "the operand is streamed from the store in storage order"
                    [ $"{ind}// {(ompSuppressedPhrase why)}" ]
                | _ -> []
            let rowRead =
                genRows spec.FilePath spec.VarName streamedKey blk "__lo" "__hi" spec.VarType
                |> List.map (fun s -> ind + "    " + s)
            Some (
                elemErrCode @ ompNote @ wrapperLines
                @ [ $"{ind}// reduce: STREAMED fold over '{spec.VarName}' in storage order, {block} cells per block (bitwise the flat fold)"
                    $"{ind}{elemStr}* {blk} = new {elemStr}[{block}];" ]
                @ seedLines
                @ [ $$"""{{ind}}for (size_t __lo = 0; __lo < {{n}}UL; __lo += {{block}}UL) {"""
                    $"{ind}    size_t __hi = __lo + {block}UL; if (__hi > {n}UL) __hi = {n}UL;" ]
                @ rowRead
                @ [ $"{ind}    for (size_t __q = 0; __q < __hi - __lo; __q++) {firstGuard}{name} = {stepExpr};"
                    $"{ind}}}"
                    $"{ind}delete[] {blk};" ])
        | _ ->
            Some (codegenError ctx ind $"provider '{spec.Provider}' does not support per-block streamed folds ('{spec.VarName}' -- bind with .read)")
    | _ -> None

/// genReduceBindingInner's fold of a stored operand: Path A, Path B, the lane forms or the serial chain.
and private genReduceArrayFoldCode (ctx: CodeGenContext) (kernelExpr: IRExpr) (initExpr: IRExpr option) (ind: string) (name: string)
        (elemErrCode: string list) (elemStr: string) (boundExpr: string) (elemAt: string -> string) (guardLines: string list)
        (parallelFold: IRCallable option) (pathAOp: (IRBinOp * string) option) (rnName: string) (ompThreadsOn: bool)
        (pathBSuppressedNote: unit -> string list) (foldFailRefusal: string option) : string list =
    match resolveCallable kernelExpr with
    | Some callable when callable.Params.Length = 2 ->
        // Wrapper-based emission. The fold's
        // accumulator and the wrapper agree on type -- both come
        // from the array's elem type via the inferReduce
        // unification -- so the call `__r = __wrap(__r, arr[i])`
        // type-checks without narrowing/conversion warnings.
        let (wrapperCode, wname) = genCallableWrapper ctx.VarNames name callable
        let wrapperLines = wrapperCode |> List.map (fun s -> ind + s)
        let cellsPtr = "&" + elemAt "0"
        // Seed and loop start: without init, seed = arr[0], fold from 1;
        // with init, seed = init, fold over ALL elements from 0.
        let (seedStr, loopStart) =
            match initExpr with
            | Some initE -> (exprToCppCtx ctx initE, "0")
            | None -> (elemAt "0", "1")
        match pathAOp, (if ompThreadsOn then parallelFold else None) with
        | Some (op, redOp), _ when not ompThreadsOn ->
            // Path A, THREADS SUPPRESSED. The team is gone; the vectorized
            // reduction stays, in the shared `BLADE_OMP_SIMD_REDUCTION`
            // spelling (portable to pre-4.0 OpenMP, where it expands to
            // nothing and the loop below is the plain serial chain).
            //
            // `ompApiUsedCell` is deliberately NOT set: this form calls no
            // omp_* runtime function, so the program must not acquire an
            // <omp.h> dependency it does not have -- which is also what lets
            // "serial emission contains no `omp_get_`" be checkable by
            // grepping the output.
            recordFoldForm name "simd-reduction" "reduce over a materialized array (Path A, thread team suppressed)"
            elemErrCode @ guardLines @ [
                $"{ind}// reduce: comm-licensed reduction (builtin '{(binOpToCpp op)}'), flat sweep"
                $"{ind}// {(ompSuppressedPhrase (ompThreadsSuppressedReason ()))}"
                $"{ind}const size_t {rnName} = {boundExpr};"
                $"{ind}{elemStr} {name} = {seedStr};"
            ]
            @ (fpReassocSimdStmts redOp name "__ri" loopStart rnName [] elemAt
               |> List.map (fun s -> ind + s))
        | Some (op, redOp), _ ->
            // Path A. No wrapper: the reduction clause requires the update
            // statement to have the `x = x op expr` shape, so the builtin op
            // is emitted directly (and the wrapper would be dead code).
            (ompApiUsedCell ()).Value <- true
            recordOmpConstruct name $"BLADE_OMP_PARALLEL_FOR_SIMD_REDUCTION({redOp}:{name})"
                "licensed fold with a builtin operator: OpenMP reduction over the flat sweep (Path A)"
            recordFoldForm name "threaded(parallel for simd reduction)" "reduce over a materialized array (Path A)"
            let srcName = $"__rsrc0_{name}"
            elemErrCode @ guardLines @ [
                $"{ind}// reduce: comm-licensed OpenMP reduction (builtin '{(binOpToCpp op)}'), flat sweep"
                $"{ind}const size_t {rnName} = {boundExpr};"
                $"{ind}{elemStr} {name} = {seedStr};"
                // The cells through a pointer of their own: inside the outlined region the
                // array is a struct behind another pointer, whose `.data` g++ reads again in
                // every step of an `omp simd` loop, so it GATHERS contiguous cells.
                $"""{ind}const {elemStr}* BLADE_RESTRICT {srcName} = &{(elemAt "0")};"""
                $"{ind}BLADE_OMP_PARALLEL_FOR_SIMD_REDUCTION({redOp}:{name})"
                $$"""{{ind}}for (size_t __ri = {{loopStart}}; __ri < {{rnName}}; __ri++) {"""
                $"{ind}    {name} = {name} {(binOpToCpp op)} {srcName}[__ri];"
                $"{ind}}}"
            ]
        | None, Some _ ->
            // Path B. Chunk bounds and combine order are fixed functions of
            // omp_get_max_threads(), so a fixed OMP_NUM_THREADS reproduces
            // bit-for-bit. The `__rcnt > 0` guard is load-bearing: a chunk
            // seeds from its first element, and with nothing to fold the
            // result is the seed alone (which is exactly the serial answer
            // for an empty range, init form included).
            (ompApiUsedCell ()).Value <- true
            // The partition is blade_fold::chunk_lo, the ONE function every
            // Path B site spells (review M14), so the chunks here, in the
            // deferred nest and in the threaded vector arm coincide.
            (foldLanesUsedCell ()).Value <- true
            recordFoldForm name $"threaded(Path B chunks, K-lanes({foldLaneCount}) per chunk)" "reduce over a materialized array (Path B)"
            let partName = $"__rpart_{name}"
            // K independent LANE accumulators inside each chunk. Lane l owns
            // __rlo+l, __rlo+l+K, __rlo+l+2K, ... and seeds from its own
            // first element (no identity needed); lanes fold into lane 0 in
            // fixed ascending order, so the emitted order is a fixed
            // function of (team size, K) -- determinism unchanged.
            //
            // Lanes are SEPARATE NAMED LOCALS, not an array: an array kept
            // live by the seed/tail loops can defeat scalar replacement,
            // reintroducing the load-modify-store latency the lanes exist
            // to remove. Below K elements the chunk falls back to a plain
            // serial fold, byte-identical to the lane form for len < K.
            let kLanes = foldLaneCount
            let laneName (l: int) = $"__rlane{l}"
            // [omp-coverage] (codegen test mode only, gap G55's team pin):
            // each thread marks its own slot inside the region, and the
            // team size / distinct threads are reported after it -- the
            // same line the nest emitters print.
            let covOn = ompTestModeEnabled ()
            let covDecl =
                if covOn then [ $"{ind}        /* [omp-coverage] thread observation (test mode) */ int __omp_maxth_{name} = blade_omp_get_max_threads(); bool* __omp_seen_{name} = new bool[__omp_maxth_{name} > 0 ? __omp_maxth_{name} : 1](); int* __omp_team_{name} = new int[__omp_maxth_{name} > 0 ? __omp_maxth_{name} : 1]();" ]
                else []
            let covMark =
                if covOn then [ $"{ind}            __omp_seen_{name}[__rt] = true; __omp_team_{name}[__rt] = __rnt;" ]
                else []
            let covReport =
                if covOn then [ $"{ind}        {{ int __omp_distinct = 0; int __omp_teamsz = 0; for (int __t = 0; __t < __omp_maxth_{name}; __t++) {{ if (__omp_seen_{name}[__t]) __omp_distinct++; if (__omp_team_{name}[__t] > __omp_teamsz) __omp_teamsz = __omp_team_{name}[__t]; }} std::cout << \"[omp-coverage] region={name} teamsz=\" << __omp_teamsz << \" distinct=\" << __omp_distinct << \" maxth=\" << __omp_maxth_{name} << std::endl; delete[] __omp_seen_{name}; delete[] __omp_team_{name}; }}" ]
                else []
            let laneBody =
                [ $$"""{{ind}}            if (__rhi - __rlo < (size_t){{kLanes}}) {"""
                  $"""{ind}                {elemStr} __racc = {(elemAt "__rlo")};"""
                  $$"""{{ind}}                for (size_t __ri = __rlo + 1; __ri < __rhi; __ri++) {"""
                  $"""{ind}                    __racc = {wname}(__racc, {(elemAt "__ri")});"""
                  $$"""{{ind}}                }"""
                  $"{ind}                {partName}[__rt] = __racc;"
                  $$"""{{ind}}            } else {""" ]
                @ [ for l in 0 .. kLanes - 1 ->
                      $"""{ind}                {elemStr} {(laneName l)} = {(elemAt (sprintf "__rlo + %d" l))};""" ]
                @ [ $"{ind}                size_t __ri = __rlo + {kLanes};"
                    $$"""{{ind}}                for (; __ri + {{kLanes}} <= __rhi; __ri += {{kLanes}}) {""" ]
                @ [ for l in 0 .. kLanes - 1 ->
                      $"""{ind}                    {(laneName l)} = {wname}({(laneName l)}, {(elemAt (sprintf "__ri + %d" l))});""" ]
                @ [ $$"""{{ind}}                }""" ]
                // Tail: at most K-1 elements remain, and they belong to
                // lanes 0..K-2 in order (lane K-1 can never receive one).
                @ [ for l in 0 .. kLanes - 2 ->
                      $$"""{{ind}}                if (__ri < __rhi) { {{(laneName l)}} = {{wname}}({{(laneName l)}}, {{(elemAt "__ri")}}); __ri++; }""" ]
                @ [ for l in 1 .. kLanes - 1 ->
                      $"{ind}                {(laneName 0)} = {wname}({(laneName 0)}, {(laneName l)});" ]
                @ [ $"{ind}                {partName}[__rt] = {(laneName 0)};"
                    $$"""{{ind}}            }""" ]
            elemErrCode @ guardLines @ wrapperLines @ [
                (recordOmpConstruct name "omp parallel num_threads(T) + fixed-order combine"
                    "comm-licensed fold: contiguous per-thread partials, combined in thread order (Path B)"
                 $"{ind}// reduce: comm-licensed parallel fold, contiguous chunked partials ({kLanes}-lane)")
                $"{ind}const size_t {rnName} = {boundExpr};"
                $"{ind}{elemStr} {name} = {seedStr};"
                $"{ind}{{"
                $"{ind}    const size_t __rlo0 = {loopStart};"
                $"{ind}    const size_t __rcnt = ({rnName} > __rlo0) ? ({rnName} - __rlo0) : (size_t)0;"
                $$"""{{ind}}    if (__rcnt > 0) {"""
                $"{ind}        int __rT = blade_omp_get_max_threads();"
                $"{ind}        if ((size_t)__rT > __rcnt) __rT = (int)__rcnt;"
                $"{ind}        if (__rT < 1) __rT = 1;"
                // num_threads(n) is a REQUEST, not a guarantee: dynamic
                // adjustment, or landing inside an enclosing parallel region
                // with nesting off, can hand back a SMALLER team. Splitting
                // by the requested count would then leave the tail chunks
                // uncomputed and silently drop elements, so the split reads
                // the team size the region actually got, and the combine
                // reads it back through a slot only thread 0 writes (the
                // region's implicit barrier publishes it).
                $"{ind}        int __rTact = __rT;"
                $"{ind}        {elemStr}* {partName} = new {elemStr}[__rT];"
            ] @ covDecl @ [
                $"{ind}        BLADE_OMP_PARALLEL_NUM_THREADS(__rT)"
                $$"""{{ind}}        {"""
                $"{ind}            const int __rnt = blade_omp_get_num_threads();"
                $"{ind}            const int __rt = blade_omp_get_thread_num();"
                $"{ind}            if (__rt == 0) __rTact = __rnt;"
            ] @ covMark @ [
                $"{ind}            const size_t __rlo = __rlo0 + blade_fold::chunk_lo(__rcnt, (size_t)__rt, (size_t)__rnt);"
                $"{ind}            const size_t __rhi = __rlo0 + blade_fold::chunk_lo(__rcnt, (size_t)__rt + 1, (size_t)__rnt);"
            ] @ laneBody @ [
                $$"""{{ind}}        }"""
            ] @ covReport @ [
                $"{ind}        for (int __rt = 0; __rt < __rTact; __rt++) {name} = {wname}({name}, {partName}[__rt]);"
                $"{ind}        delete[] {partName};"
                $$"""{{ind}}    }"""
                $"{ind}}}"
            ]
        // A MAXIMUM OR A MINIMUM (CodeGenExprSupport.foldKernelPick): vectors
        // with the serial chain's bits, so no licence is asked.
        | None, None when (pickFoldOf callable elemStr boundExpr).IsSome ->
            let kind = (pickFoldOf callable elemStr boundExpr).Value
            (foldLanesUsedCell ()).Value <- true
            recordFoldForm name (pickFoldLabel kind) "reduce over a materialized array"
            elemErrCode @ guardLines @ pathBSuppressedNote () @ [
                $"{ind}// reduce: {(pickFoldLabel kind)}"
                $"{ind}{elemStr} {name} = {seedStr};"
                $"""{ind}{name} = {(pickFoldCells elemStr kind name cellsPtr boundExpr)};"""
            ]
        // A licensed (+) or (*): interleaved chains from the array's first cell
        // (blade_fold::terms), one operand, no pragma, a value that depends on
        // the data and the chain count alone.
        | None, None when fpReassocEnabled () && foldReorderLicensed callable && foldFailRefusal.IsNone && (truthFoldOf callable elemStr).IsSome ->
            (foldLanesUsedCell ()).Value <- true
            recordFoldForm name truthFoldLabel "reduce over a materialized array"
            let search = truthFoldCells (truthFoldOf callable elemStr).Value (if initExpr.IsSome then Some seedStr else None) cellsPtr boundExpr
            elemErrCode @ guardLines @ pathBSuppressedNote () @ [ $"{ind}bool {name} = {search};" ]
        | None, None when fpReassocEnabled () && foldReorderLicensed callable && foldFailRefusal.IsNone
                          && (fpReassocSimdOp callable elemStr).IsSome && (termsFoldChains boundExpr).IsSome ->
            let op = (fpReassocSimdOp callable elemStr).Value
            let b = (termsFoldChains boundExpr).Value
            (foldLanesUsedCell ()).Value <- true
            recordFoldForm name (termsFoldLabel b) "reduce over a materialized array"
            let ptrName = $"__rp_{name}"
            let call = termsFoldCall elemStr elemStr op b boundExpr "__ri" [] $"{ptrName}[__ri]"
            elemErrCode @ guardLines @ (if initExpr.IsSome then wrapperLines else []) @ pathBSuppressedNote () @ [
                $"{ind}// reduce: {b} interleaved chains (licensed reorder)"
                $"{ind}const {elemStr}* {ptrName} = {cellsPtr};"
                (if initExpr.IsSome then $"{ind}{elemStr} {name} = {wname}({seedStr}, {call});"
                 else $"{ind}{elemStr} {name} = {call};")
            ]
        | None, None when fpReassocEnabled () && foldReorderLicensed callable && foldFailRefusal.IsNone ->
            // BLADE_FP_REASSOC. The user did not write `omp`, so there are
            // no threads here and none are added: this is Path B's flat
            // shape with the thread chunking removed -- ONE chunk covering
            // [loopStart, bound), swept by K lanes and combined in fixed
            // ascending order. The knob supplies the reproducibility opt-in
            // that `omp` supplies on the parallel paths; the LICENCE is the
            // ordinary `foldReorderLicensed` (a recognised builtin body, or
            // declared comm), so an unlicensed user kernel still falls to
            // the serial arm below with the knob on.
            //
            // LANES, NOT `omp simd reduction`, AND THAT IS A MEASUREMENT.
            // The simd form (`fpReassocSimdStmts`) is available here -- the
            // licence class that reaches this arm is usually a builtin `+`
            // -- and it is what sites `IRProdSum` and `genReduceComputeBinding`
            // now emit. It LOSES here, at both ends of the memory hierarchy
            // (sumred = `reduce(x, (+))`, f64, OMP_NUM_THREADS=1, medians
            // over 3 processes x 5 reps, `bench\blade`):
            //
            //     n = 10000019 (bandwidth-bound)  serial 8.02 ms
            //                                     8 lanes 2.78 ms  (2.88x)
            //                                     simd    3.10 ms  (2.59x)
            //     n = 300007 (cache-resident)     serial  223 us
            //                                     8 lanes 29.9 us  (7.45x)
            //                                     simd    56.7 us  (3.93x)
            //
            // and the cache-resident gap -- 1.9x, entirely outside the
            // spread -- is the one that says why. A ONE-STREAM add chain is
            // register-cheap, so all 8 named lanes stay in registers and GCC
            // additionally packs and unrolls them (the emitted lane form
            // itself vectorizes: 2 `vaddpd` per iteration, 8 doubles). The
            // simd form hands the compiler ONE 4-wide accumulator and it
            // stops there, so it runs 4 chains where the lanes run 8+.
            // Where the simd form wins is the shapes with more per-element
            // work, where the lanes spill instead (see the two sites above).
            //
            // DETERMINISM, on this arm, is therefore still the STRONG
            // property the knob originally promised: no omp_get_max_threads,
            // no team, no pragma at all, so the answer is a fixed function
            // of the data and K alone and reproduces across toolchains.
            // One operand stream (a materialized rank-1 array), so the
            // measured anchor applies directly -- see laneCountForStreams.
            let kLanes = foldLaneCount
            let (laneStmts, resultLane) =
                fpReassocLaneStmts kLanes elemStr "__rlane" "__ri" "__rlo" "__rhi" elemAt
                    (fun acc rhs -> $"{acc} = {wname}({acc}, {rhs});")
            recordFoldForm name $"K-lanes({kLanes})" "reduce over a materialized array"
            elemErrCode @ guardLines @ wrapperLines @ pathBSuppressedNote () @ [
                $"{ind}// reduce: accumulator loop, eager ({kLanes}-lane, licensed reorder)"
                $"{ind}{elemStr} {name} = {seedStr};"
                $"{ind}{{"
                $"{ind}    const size_t __rlo = {loopStart};"
                $"{ind}    const size_t __rhi = {boundExpr};"
                $"{ind}    const size_t __rcnt = (__rhi > __rlo) ? (__rhi - __rlo) : (size_t)0;"
                $$"""{{ind}}    if (__rcnt < (size_t){{kLanes}}) {"""
                // Below K elements there is nothing to interleave, so this
                // is the serial chain verbatim -- same order, same bits.
                $$"""{{ind}}        for (size_t __ri = __rlo; __ri < __rhi; __ri++) {"""
                $"""{ind}            {name} = {wname}({name}, {(elemAt "__ri")});"""
                $$"""{{ind}}        }"""
                $$"""{{ind}}    } else {"""
            ] @ (laneStmts |> List.map (fun s -> ind + "        " + s)) @ [
                $"{ind}        {name} = {wname}({name}, {resultLane});"
                $$"""{{ind}}    }"""
                $"{ind}}}"
            ]
        | None, None ->
        recordFoldForm name
            (match foldFailRefusal with
             | Some why -> foldReassocSerialForm why
             | None -> if foldReorderLicensed callable then serialFoldForm () else unlicensedFoldForm callable)
            "reduce over a materialized array"
        elemErrCode @ guardLines @ wrapperLines @ pathBSuppressedNote () @ [
            $"{ind}// reduce: accumulator loop, eager"
            $"{ind}{elemStr} {name} = {seedStr};"
            $$"""{{ind}}for (size_t __ri = {{loopStart}}; __ri < {{boundExpr}}; __ri++) {"""
            $"""{ind}    {name} = {wname}({name}, {(elemAt "__ri")});"""
            $"{ind}}}"
        ]
    | _ ->
        let errLines = codegenError ctx ind "reduce: kernel must resolve to a binary callable (typechecker or IR bug if not)"
        elemErrCode @ errLines

/// A fold over a deferred computation whose operands include an anonymous
/// range with a RUNTIME bound (`reduce(method_for(0..n) <@> k, op)` in a
/// function or kernel body; `0..{ let mut s = ..; bump(s) }`, gap G201; a
/// run-time start `lo..n`, a zip with a range, an outer product of ranges,
/// gap G209) read its bound off `__range<i>.extents[0]`, which nothing declared
/// (BL9002). THE RULE (the lead ruling of round 4 wave 10): a range is a VALUE
/// whose bounds are evaluated ONCE where the range expression is evaluated --
/// a fold operand, so at the fold's OPERAND STAGE, before the BL8011 guard and
/// the seed (reduce(A, k, s) evaluates its arguments left to right; G207) --
/// lo then hi (`rangeBoundLines`), a negative extent an empty range. Every
/// such operand of the leaf gets a holder (its extents and start), named
/// through the emission state's Handoffs.ReduceRangeHolders; a run-time start is read from
/// the holder (`.offset`), so a `let mut` start or a call is read ONCE, and an
/// inner level of an outer product is not re-evaluated per outer cell. The
/// declarations are placed by the unheld emitter (Handoffs.ReduceRangeHolderDecls).
/// A join or a fused tree over such ranges reads bounds the lift has put under names, in
/// the order of the legs (IRLift.orderJoinBounds, decision G601): evaluating them again
/// changes nothing, so every range of it gets its holder here, ahead of the fold.
and genReduceComputeBinding (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) (compExpr: IRExpr) (kernelExpr: IRExpr) (seedExpr: IRExpr) : string list * CodeGenContext =
    let rec valuesInScope (e: IRExpr) =
        match e with
        | IRParam _ -> false
        | ExprShape (children, _) -> children |> List.forall valuesInScope
    let holderOf (i: int) (arr: IRExpr) =
        match arr with
        | IRRange (ixs, offset)
            when not ((emission ()).Handoffs.ReduceRangeHolders.ContainsKey arr)
                 && not ixs.IsEmpty
                 && ixs |> List.forall (fun ix ->
                        ix.IxKind = IxKPlain && ix.Rank = 1
                        && (match ix.Tag with Some t -> not (t.StartsWith haloWinTagPrefix) | None -> true))
                 && (ixs |> List.exists (fun ix -> (tryEvalIntIR ix.Extent).IsNone)
                     || offset |> Option.exists (fun o -> (tryEvalIntIR o).IsNone))
                 && ixs |> List.forall (fun ix -> valuesInScope ix.Extent)
                 && offset |> Option.forall valuesInScope ->
            let rname = $"__range{i}_r{binding.Id}"
            let render (c: CodeGenContext) =
                let (boundDecls, exts, offText) = rangeBoundLines (exprToCppCtx c) $"{rname}__rb" ixs offset
                let ind = indentStr c
                (boundDecls
                 @ [ $"""const struct {{ size_t extents[{ixs.Length}]; int64_t offset; }} {rname} = {{ {{ {String.concat ", " exts} }}, (int64_t)({offText}) }};""" ])
                |> List.map (fun l -> ind + l)
            let runtimeOffset = offset |> Option.exists (fun o -> (tryEvalIntIR o).IsNone)
            let arr' =
                if runtimeOffset then IRRange (ixs, Some (IRParam ($"{rname}.offset", 0, IRTScalar ETInt64)))
                else arr
            Some (arr', rname, (i, Option.toList offset @ (ixs |> List.map _.Extent), render))
        | _ -> None
    // the apply under the hoisted-operand LET prelude (the lift pass's
    // `IRLet(v, .., apply)`; the unheld emitter emits those lets first, as the
    // interpreter's peelCompLets evaluates them first -- Codex diff review)
    // WALKER: spine -- follows the hoisted-operand IRLet prelude to an IRApplyCombinator; default None = "no single apply", safe because genReduceComputeBinding then takes no range holders (unheld path)
    let rec innerApply (e: IRExpr) =
        match e with
        | IRLet (_, _, body) -> innerApply body
        | IRApplyCombinator info -> Some info
        | _ -> None
    // WALKER: spine -- rebuilds the IRLet prelude around a new apply; default = the apply position, safe because rebuildInner runs only when innerApply proved the chain is lets then that apply
    let rec rebuildInner (e: IRExpr) (apply: IRExpr) =
        match e with
        | IRLet (id, v, body) -> IRLet (id, v, rebuildInner body apply)
        | _ -> apply
    let holders =
        match innerApply compExpr with
        | Some info ->
            let hs = info.Arrays |> List.mapi holderOf
            if hs |> List.forall Option.isNone then None
            else
                let arrays' = List.map2 (fun a h -> match h with Some (a', _, _) -> a' | None -> a) info.Arrays hs
                Some (rebuildInner compExpr (IRApplyCombinator { info with Arrays = arrays' }), hs |> List.choose id)
        | None -> None
    // THE RANGES OF A JOIN / FUSED TREE / SHARE. One whose bound is still more than names
    // (a leg the lift did not recognise) is a coded refusal, never an undeclared
    // `__range<i>` (BL9002).
    let runtimeRange (arr: IRExpr) =
        match arr with
        | IRRange (ixs, offset) ->
            ixs |> List.forall (fun ix ->
                ix.IxKind = IxKPlain && ix.Rank = 1
                && (match ix.Tag with Some t -> not (t.StartsWith haloWinTagPrefix) | None -> true))
            && (ixs |> List.exists (fun ix -> (tryEvalIntIR ix.Extent).IsNone)
                || offset |> Option.exists (fun o -> (tryEvalIntIR o).IsNone))
        | _ -> false
    let isJoinKernel = match kernelExpr with IRTuple _ -> true | _ -> false
    // WALKER: spine -- apply infos of a fused tree's leaves (and join shares); default [] = "no apply here", safe because genReduceComputeNest / genReduceJoinCore refuse any non-apply leaf (coded)
    let rec leafInfos (seen: Set<IRId>) (e: IRExpr) : ApplyInfo list =
        match e with
        | IRVar (id, _) when not (seen.Contains id) ->
            (match Map.tryFind id ctx.DeferredComputations with
             | Some d -> leafInfos (seen.Add id) d
             | None -> [])
        | IRFusion (l, r) -> leafInfos seen l @ leafInfos seen r
        | IRApplyCombinator info ->
            info :: (if isJoinKernel then
                        info.Arrays |> List.collect (function
                            | IRVar (sid, _) ->
                                (match Map.tryFind sid ctx.DeferredComputations with
                                 | Some (IRApplyCombinator di) -> [ di ]
                                 | _ -> [])
                            | _ -> [])
                     else [])
        | _ -> []
    // WALKER: spine -- counts IRFusion leaves through deferred names; default 1 = "one leaf", safe because a non-apply leaf (IRParallel too) is refused by genReduceComputeNest / genReduceJoinCore
    let rec topLeafCount (seen: Set<IRId>) (e: IRExpr) : int =
        match e with
        | IRVar (id, _) when not (seen.Contains id) ->
            (match Map.tryFind id ctx.DeferredComputations with
             | Some d -> topLeafCount (seen.Add id) d
             | None -> 1)
        | IRFusion (l, r) -> topLeafCount seen l + topLeafCount seen r
        | _ -> 1
    let joinRanges =
        if holders.IsNone && (innerApply compExpr).IsNone
           && (match kernelExpr with IRTuple _ -> true | _ -> (topLeafCount Set.empty compExpr) > 1) then
            leafInfos Set.empty compExpr |> List.collect (fun info -> info.Arrays |> List.filter runtimeRange)
            |> List.filter (fun r -> not ((emission ()).Handoffs.ReduceRangeHolders.ContainsKey r))
            |> List.fold (fun seen r -> if seen |> List.exists (fun s -> obj.ReferenceEquals (s, r)) then seen else seen @ [ r ]) []
        else []
    let fixedRange (arr: IRExpr) =
        match arr with
        | IRRange (ixs, offset) ->
            (ixs |> List.map _.Extent) @ Option.toList offset
            |> List.forall (Blade.IRLift.boundIsFixed (fun id -> not ((reboundVarIdsCell ()).Value.Contains id)))
        | _ -> false
    if joinRanges |> List.exists (fixedRange >> not) then
        (codegenError ctx (indentStr ctx) ($"the fold `{bindingCppName binding}` is a reduction join, a fused tree or a shared producer over a range with a run-time bound, in a form whose bounds are not put in order (gap G209): evaluate the range once into an array (`let r = lo..hi |> compute`) and fold over it"), ctx)
    elif not joinRanges.IsEmpty then
        let ind = indentStr ctx
        let named = joinRanges |> List.mapi (fun i r -> (r, $"__range{i}_r{binding.Id}"))
        let decls =
            named |> List.collect (fun (r, name) ->
                match r with
                | IRRange (ixs, offset) ->
                    let (bounds, exts, start) = rangeBoundLines (exprToCppCtx ctx) $"{name}__rb" ixs offset
                    bounds @ [ $"""const struct {{ size_t extents[{ixs.Length}]; int64_t offset; }} {name} = {{ {{ {String.concat ", " exts} }}, (int64_t)({start}) }};""" ]
                | _ -> [])
        // each range with its start read off the holder: a leg's nest knows the names its
        // kernel captured, not the ones a bound is written with
        let held =
            named |> List.map (fun (r, name) ->
                match r with
                | IRRange (ixs, Some start) when (tryEvalIntIR start).IsNone -> (r, name, IRRange (ixs, Some (IRParam ($"{name}.offset", 0, IRTScalar ETInt64))))
                | _ -> (r, name, r))
        // WALKER: spine -- the maps of a tree of legs; default e = "holds none of these ranges", safe because leafInfos found them all under this spine
        let rec overHolders (e: IRExpr) : IRExpr =
            match e with
            | IRApplyCombinator info when info.Arrays |> List.exists (fun a -> held |> List.exists (fun (r, _, _) -> obj.ReferenceEquals (a, r))) ->
                IRApplyCombinator { info with Arrays = info.Arrays |> List.map (fun a -> held |> List.tryPick (fun (r, _, r') -> if obj.ReferenceEquals (a, r) then Some r' else None) |> Option.defaultValue a) }
            | IRFusion (l, r) -> IRFusion (overHolders l, overHolders r)
            | IRLet (id, v, rest) -> IRLet (id, v, overHolders rest)
            | _ -> e
        for (_, name, r) in held do (emission ()).Handoffs.ReduceRangeHolders[r] <- name
        try
            let inside = { ctx with DeferredComputations = ctx.DeferredComputations |> Map.map (fun _ v -> overHolders v) }
            let (code, ctx') = genReduceComputeBinding inside binding builder (overHolders compExpr) kernelExpr seedExpr
            // (what is still waiting waits as it was)
            let waiting = ctx'.DeferredComputations |> Map.map (fun id v -> Map.tryFind id ctx.DeferredComputations |> Option.defaultValue v)
            ((decls |> List.map (fun l -> ind + l)) @ code, { ctx' with DeferredComputations = waiting })
        finally
            for (_, _, r) in held do (emission ()).Handoffs.ReduceRangeHolders.Remove r |> ignore
    else
    // A GUARDED fold (design-finding note 4): its empty test follows its
    // code, read while the range holders are still registered
    let guarded = reduceSeedIsGuarded seedExpr
    match holders with
    | None ->
        let (code, ctx', readCtx) = genReduceComputeBindingUnheld ctx binding builder compExpr kernelExpr seedExpr
        (code @ (if guarded then reduceNonEmptyGuard readCtx builder (indentStr ctx) compExpr kernelExpr else []), ctx')
    | Some (compExpr, hs) ->
        let decls = hs |> List.map (fun (_, _, plan) -> plan)
        for (a, n, _) in hs do (emission ()).Handoffs.ReduceRangeHolders[a] <- n
        (emission ()).Handoffs.ReduceRangeHolderDecls[binding.Id] <- decls
        try
            let (code, ctx', readCtx) = genReduceComputeBindingUnheld ctx binding builder compExpr kernelExpr seedExpr
            // the unheld emitter places the declarations at the operand stage
            // and consumes the entry; a route that did not (no operand stage
            // reached) is a recorded backend limit, never an undeclared name
            if (emission ()).Handoffs.ReduceRangeHolderDecls.ContainsKey binding.Id then
                raise (Blade.Diagnostics.BladeDiagnosticException
                        (Blade.Diagnostics.Codes.backendLimit Blade.Ast.noSpan
                            ($"the fold `{bindingCppName binding}` over a range with a run-time bound takes a route that does not evaluate the range at its operand stage (gap G209)")))
            (code @ (if guarded then reduceNonEmptyGuard readCtx builder (indentStr ctx) compExpr kernelExpr else []), ctx')
        finally
            (emission ()).Handoffs.ReduceRangeHolderDecls.Remove binding.Id |> ignore
            for (a, _, _) in hs do (emission ()).Handoffs.ReduceRangeHolders.Remove a |> ignore

/// The fold itself: its lines, the context after it, and the context whose names the empty-fold test
/// reads. The two differ in the operands this fold evaluated privately: deferred again after it, but
/// their extents stand in `<fold>__in<id>` (gap G982).
and genReduceComputeBindingUnheld (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) (compExpr: IRExpr) (kernelExpr: IRExpr) (seedExpr: IRExpr) : string list * CodeGenContext * CodeGenContext =
    let sameNames (code: string list, c: CodeGenContext) = (code, c, c)
    // HOISTED-OPERAND PRELUDE. The lift pass pulls a synthesized loop
    // application out of a combinator's `Arrays` slot into its own let
    // (`liftChildIncludingLoopApp`), so a deferred computation whose operand is
    // a broadcast -- `reduce(exp <@> (i * w * ts), (+))`, i.e. units/065's shape
    // once the enclosing kernel body is emitted through the lifted form -- arrives
    // here as `IRLet(v, IRApp(IRObjectFor ...), IRApplyCombinator ...)`, not as a
    // bare combinator. The leaf check below then saw an IRLet, not an apply, and
    // refused a perfectly well-formed fold.
    //
    // Emit those bindings as a statement prelude (genBinding is the same
    // statement-form dispatch a body-level let uses) and fold over the
    // combinator underneath, with the hoisted names in scope. Only ever turns a
    // refusal into code: an IRLet-wrapped computation had no other outcome.
    // WALKER: spine -- emits the hoisted-operand IRLet prelude; default = the remaining computation, safe because genReduceComputeBindingUnheld then routes it, the cores refusing a non-apply leaf
    let rec peelCompLets (accCtx: CodeGenContext) (accLines: string list) (e: IRExpr) =
        match e with
        | IRLet (id, value, body) ->
            let tempBinding = {
                Id = id; Name = (localVarName id); Type = inferExprType value
                Value = value; IsConst = false; IsMutable = true
            }
            let (code, nextCtx) = genBinding accCtx tempBinding builder
            peelCompLets nextCtx (accLines @ code) body
        | _ -> (accCtx, accLines, e)
    let (ctx, prelude, compExpr) = peelCompLets ctx [] compExpr
    // STREAMED OPERANDS (G135 item 2, lane G item G1). A leaf map whose
    // operand is a variable bound with `.stream` -- `reduce(method_for(A) <@>
    // f, (+))`, `reduce(method_for(zip(A, B)) <@> k, (+))` over
    // `A = s.vars.A |> z.stream` -- reached the fused fold nest (and the L1
    // dot dispatch), which read every operand BY NAME as `A.data`: no array
    // named `A` exists (STREAMED VALUES NEVER REACH C++, CodeGenState), so
    // g++ refused the program (BL9002). The contract for a map over a stream
    // is the STORED spelling, whose segment route reads the store one run at
    // a time: materialize the ONE rank-1 leaf map into a temporary through
    // that route (genBinding of `IRCompute leaf`, exactly what `let p = .. |>
    // compute` emits) and fold the temporary with the same kernel and seed --
    // the fused terminal's left fold from its seed, so the value is the
    // written program's (under BLADE_FP_REPRO=1 bitwise; a licensed fold
    // keeps its licence over the pool). A leaf map of rank >= 2 is staged the
    // same way (gap G1017): the fused terminal folds every cell, a stored fold
    // of a rank-2 array peels one axis, so its temporary is folded through the
    // stored-leaf traversal, the nest the same fold over a stored operand has.
    // Every other shape over a stream (a fusion tree, a compact leaf) is
    // REFUSED here, BL7004, instead of reaching g++.
    let streamedLeaf = planReduceStreamedLeaf ctx compExpr kernelExpr seedExpr
    match streamedLeaf with
    | Some (Error why) -> sameNames (prelude @ codegenError ctx (indentStr ctx) why, addVarName binding.Id (bindingCppName binding) ctx)
    | Some (Ok (leaf, leafTy)) ->
        sameNames (genReduceStreamedLeafFold ctx binding builder prelude kernelExpr seedExpr leaf leafTy)
    | None ->
    // DEFERRED OPERANDS (G12, bench llvm-acceptance-B F5). A leaf map whose
    // OPERAND is itself a still-deferred map -- `let r = method_for(x) <@>
    // half` then `reduce(method_for(r) <@> sq, (+))`, at top level or in a
    // top-level block -- reached the fold nest, which reads every operand BY
    // NAME, while `r` was only a `// <deferred computation>` comment: g++
    // rejected the program (BL9002). Materialize each such operand into a
    // TEMPORARY first and fold over it. Deliberately a temporary, NOT
    // `forceDeferredArrayInput`'s materialize-under-its-own-name: the
    // interpreter's twin (Interp/Loops.resolveFusedArraySource) forces the
    // operand without registering it, so it does not join the auto-print list
    // and a later consumer still sees it deferred. The operand is restored to
    // the deferred map after the fold for the same reason. An operand that is a
    // named GUARD, CHOICE or FALLBACK of a map (`let h = guard(p, ok)`, gap
    // G423) is the same class: it was not listed, so the nest read `h`
    // undeclared. A REDUCTION JOIN (tuple kernel + tuple seed) keeps its MAP
    // operands: its legs SHARE a named deferred map by design
    // (genReduceJoinCore's join-share leaf); a guard, choice or fallback is no
    // share leaf, so a leg's own and a share's are materialized here too. An id
    // that is itself a leaf is never forced (it must stay an unforced apply).
    let isJoin =
        match kernelExpr, joinSeedsOf seedExpr with
        | IRTuple ks, Some ss -> ks.Length = ss.Length && ks.Length >= 2
        | _ -> false
    // WALKER: spine -- follows a deferred-alias chain; default = the node, safe because dLeaves / tryReduceSpineRoute then classify it as a leaf
    let rec dResolve (dc: Map<IRId, IRExpr>) e =
        match e with
        | IRVar (id, _) -> (match Map.tryFind id dc with Some d -> dResolve dc d | None -> e)
        | _ -> e
    // WALKER: spine -- leaves of a fusion tree through deferred names; default [other] = "a leaf", safe because tryReduceSpineRoute admits only one stored IRVar leaf and otherwise rewrites stored leaves or refuses
    let rec dLeaves (dc: Map<IRId, IRExpr>) e =
        match dResolve dc e with
        | IRFusion (l, r) -> dLeaves dc l @ dLeaves dc r
        | other -> [ other ]
    let deferredOperandIds = collectReduceDeferredOperandIds ctx compExpr isJoin
    // DEFERRED CAPTURES (the G41 row's nested-kernel probe, Codex W2F-3
    // finding 13): a leaf's map kernel -- or the fold kernel -- that CLOSES
    // OVER a still-deferred binding gets it forwarded BY NAME at every call
    // site, exactly like an operand. `reduce(method_for(range<I>) <@>
    // lambda(i) -> reduce(method_for(range<I>) <@> lambda(j) -> g(j), ..), ..)`
    // over a deferred `g` passed `g` to the outer kernel while `g` was only a
    // `// <deferred computation>` comment (BL9002 "'g' was not declared").
    // genComputeBinding forces its kernel's deferred captures for the same
    // reason (collectDeferredKernelCaptures), and the same way: UNDER THE
    // BINDING'S OWN NAME (forceDeferredBindingIds), not as a temporary -- the
    // interpreter materializes a captured deferred binding into the scope, so
    // it joins the auto-print list there, and must here too.
    let deferredCaptureIds = collectReduceDeferredCaptureIds ctx compExpr kernelExpr seedExpr
    // A captured SPINE binding (the fold's own operand named by a kernel,
    // `reduce(p, lambda(a, b) -> a + b + Float64(extents(p)), 0.0)`; it was a
    // BL9001 ICE): forced under its own name with the other captures, then
    // the fold reads the stored snapshot (genReduceBinding: a full fold for a
    // rank-1 operand; a deeper one is a recorded backend limit, gap G233).
    // (a spine binding forced INDIRECTLY counts too: a captured map of the
    // spine forces it as its input, Codex diff review round 1)
    let spineIds =
        // WALKER: spine -- ids on the fold operand's spine (deferred names, fusion); default [] = "off the spine", mirroring dLeaves, safe because a non-apply leaf is refused by the fold cores
        let rec go (e: IRExpr) =
            match e with
            | IRVar (vid, _) -> vid :: (match Map.tryFind vid ctx.DeferredComputations with Some d -> go d | None -> [])
            | IRFusion (l, r) -> go l @ go r
            | _ -> []
        go compExpr |> List.filter (fun id -> Map.containsKey id ctx.DeferredComputations)
    // a SEED reading a cell of the spine forces it under its own name too
    // (gap G248: `reduce(p, (+), p(0))`), so the fold reads its snapshot
    let seedReadsSpine =
        collectDeferredPositionalReads ctx seedExpr |> List.exists (fun id -> List.contains id spineIds)
    let (capForceLines, ctx) = deferredCaptureIds |> forceDeferredBindingIds ctx builder ($"{bindingCppName binding}__cap")
    // a KEPT SPINE NAME (G235 (a), TypedAst.markKeptSpine) already stored
    // on entry (an earlier statement forced it) folds the stored array too
    let rootStored =
        match compExpr with
        | IRVar (id, _) -> not (Map.containsKey id ctx.DeferredComputations)
        | _ -> false
    let spineCaptured = rootStored || seedReadsSpine || spineIds |> List.exists (fun id -> not (Map.containsKey id ctx.DeferredComputations))
    let prelude = prelude @ capForceLines
    let fname = bindingCppName binding
    let spineRoute = tryReduceSpineRoute ctx binding builder compExpr kernelExpr seedExpr prelude spineCaptured fname dLeaves
    match spineRoute with
    | Some routed -> routed
    | None ->
    // the bindings the SEED reads by cell (`reduce(p, (+), d(1))`): a cell
    // read forces under its own name (formalism 10.2) -- an extent read does
    // not (G218) -- so an operand the seed reads is evaluated under its own
    // name AT ITS OPERAND POSITION (the interpreter's order: operands, then
    // the seed), never through the private temporary
    let seedReads = collectDeferredPositionalReads ctx seedExpr
    // through deferred ALIASES: a seed reading `e(1)`, `e = d`, reads d's
    // cells (Codex diff review round 1: forcing e copied the private temp)
    let seedReadClosure =
        let rec chain (seen: Set<IRId>) (id: IRId) =
            id :: (match Map.tryFind id ctx.DeferredAliasOf, Map.tryFind id ctx.DeferredComputations with
                   | Some r, _ when not (seen.Contains r) -> chain (seen.Add r) r
                   | _, Some (IRVar (r, _)) when not (seen.Contains r) -> chain (seen.Add r) r
                   | _ -> [])
        seedReads |> List.collect (fun id -> chain (Set.singleton id) id)
    // G209: the fold's RANGE holders (genReduceComputeBinding), by operand
    // position: a range operand is an operand, evaluated at the operand stage
    // in POSITION order with the forced operands (the interpreter's fold leg),
    // before the guard (which reads them) and the seed
    let holderPlan =
        match (emission ()).Handoffs.ReduceRangeHolderDecls.TryGetValue binding.Id with
        | true, d -> d
        | _ -> []
    let holderEmitted = System.Collections.Generic.HashSet<int>()
    // a bound's CELL read of a deferred map forces it UNDER ITS OWN NAME at the
    // range's position (formalism 10.2; an extent read does not, G218). A cell
    // read of an operand THIS fold already evaluated privately (gap G209,
    // functions/1061, 1063, 1064) restores the operand's deferred record and
    // forces it under its own name there too -- the interpreter's named
    // snapshot, a second evaluation over the same inputs, as G243's restored
    // capture does: it prints, it is stored after the fold, and its cells are
    // the private copy's (nothing between the two evaluations may write an
    // input of it: an operand map that writes is stored at its definition,
    // G45, and a seed, leaf or bound that writes one is refused by the borrow
    // rule); it cannot fail where the private evaluation did not (the same
    // inputs). It used to be a coded refusal (Codex diff review round 3).
    // Returns the operands still private.
    let holdersBefore (c: CodeGenContext) (priv: IRId list) (pos: int) : string list * CodeGenContext * IRId list =
        holderPlan |> List.fold (fun (lines: string list, c: CodeGenContext, priv: IRId list) (p, bounds: IRExpr list, render) ->
            if p < pos && holderEmitted.Add p then
                let reads = bounds |> List.collect (collectDeferredPositionalReads ctx) |> List.distinct
                // through deferred ALIASES and projections (seedReadClosure's chain)
                let rec chain (seen: Set<IRId>) (id: IRId) =
                    id :: (match Map.tryFind id ctx.DeferredAliasOf, Map.tryFind id ctx.DeferredComputations with
                           | Some r, _ when not (seen.Contains r) -> chain (seen.Add r) r
                           | _, Some (IRVar (r, _)) when not (seen.Contains r) -> chain (seen.Add r) r
                           | _ -> [])
                let closure = reads |> List.collect (fun id -> chain (Set.singleton id) id)
                let refusal (why: string) =
                    codegenError c (indentStr c) ($"the fold `{bindingCppName binding}` {why}, which is not built (gap G209): force the map with `|> compute` before the fold")
                // the forcing is HOISTED ahead of the bound's own evaluation: it
                // runs before the bound's other parts, which is admissible on the
                // bound's SPINE (decision 6, R2: a deferred map's own body against
                // anything else the statement evaluates -- a failing low bound
                // beside a failing map reports either; a forced map writes
                // nothing, G45, and a write to its inputs while it is still used
                // is refused by the borrow rule, so its cells are those of the
                // read). A read in a BRANCH of the bound (an untaken arm must not
                // force, R3; visitStatementSpine) stays refused (Codex diff
                // review round 4; functions/1066).
                let branchReads = bounds |> List.collect (conditionalPartsOf >> List.collect (collectDeferredPositionalReads ctx))
                if not branchReads.IsEmpty then
                    (lines @ refusal "evaluates a range bound that reads a deferred map in a branch (an `if` / `match` arm, a guard's body, the right operand of a choice or a short circuit, a later statement of a nested block), where the bound need not reach it", c, priv)
                else
                let restored = closure |> List.filter (fun id -> List.contains id priv) |> List.distinct
                let c =
                    restored |> List.fold (fun (c0: CodeGenContext) pid ->
                        { c0 with
                            DeferredComputations = Map.add pid (ctx.DeferredComputations[pid]) c0.DeferredComputations
                            VarNames =
                                match Map.tryFind pid ctx.VarNames with
                                | Some n -> Map.add pid n c0.VarNames
                                | None -> Map.remove pid c0.VarNames }) c
                let priv = priv |> List.filter (fun id -> not (List.contains id restored))
                let pending = reads |> List.filter (fun id -> Map.containsKey id c.DeferredComputations)
                let (code, c1) = forceDeferredBindingIds c builder ($"{bindingCppName binding}__rng") pending
                (lines @ code @ render c1, c1, priv)
            else (lines, c, priv)) ([], c, priv)
    let holderPosOf (id: IRId) : int =
        match compExpr with
        | IRApplyCombinator info ->
            (match info.Arrays |> List.tryFindIndex (function IRVar (v, _) -> v = id | _ -> false) with
             | Some k -> k
             | None -> System.Int32.MaxValue)
        | _ -> System.Int32.MaxValue
    let (ctxForced, forceLines, privateIds) =
        deferredOperandIds |> List.fold (fun (accCtx: CodeGenContext, accLines, accPriv) id ->
            // G209: the range holders of LOWER operand positions first -- the
            // operands are evaluated in position order (Codex diff review)
            let (pre, accCtx, accPriv) = holdersBefore accCtx accPriv (holderPosOf id)
            let accLines = accLines @ pre
            // a capture force above may have materialized it already (an
            // operand of a captured map; Codex design review, G214)
            if not (Map.containsKey id accCtx.DeferredComputations) then (accCtx, accLines, accPriv)
            elif List.contains id seedReadClosure then
                let (code, c1) = forceDeferredBindingIds accCtx builder ($"{fname}__seed") [ id ]
                (c1, accLines @ code, accPriv)
            else
            // G243 / G214 (Codex design review of G243): this operand's map
            // KERNEL capturing an EARLIER private operand is a capture, which
            // forces that binding once under its own name (a snapshot): it was
            // read as a private temporary only because it had left the
            // deferred map. Restored and forced here, before this operand is
            // materialized (the interpreter forces a map's captures when it
            // forms its kernel); it is no longer private.
            let capturedEarlier =
                match Map.tryFind id ctx.DeferredComputations with
                | Some (IRApplyCombinator di) ->
                    collectDeferredKernelCaptures ctx di.Kernel |> List.filter (fun pid -> List.contains pid accPriv)
                | _ -> []
            let (accCtx, accLines, accPriv) =
                capturedEarlier |> List.fold (fun (c0: CodeGenContext, ls, priv) pid ->
                    let c0 =
                        { c0 with
                            DeferredComputations = Map.add pid (ctx.DeferredComputations[pid]) c0.DeferredComputations
                            VarNames =
                                match Map.tryFind pid ctx.VarNames with
                                | Some n -> Map.add pid n c0.VarNames
                                | None -> Map.remove pid c0.VarNames }
                    let (code, c1) = forceDeferredBindingIds c0 builder ($"{fname}__cap") [ pid ]
                    (c1, ls @ code, priv |> List.filter (fun x -> x <> pid))) (accCtx, accLines, accPriv)
            let ty = inferExprType (accCtx.DeferredComputations[id])
            let tmp = $"{fname}__in{id}"
            let matBinding = { Id = id; Name = tmp; Type = ty; Value = IRCompute (IRVar (id, ty)); IsConst = true; IsMutable = false }
            let (code, c1) = genBinding accCtx matBinding builder
            ({ c1 with DeferredComputations = Map.remove id c1.DeferredComputations }, accLines @ code, accPriv @ [ id ])) (ctx, [], [])
    // the remaining cell reads of the seed (not operands): under their own
    // names, after the operands (the seed is evaluated after them)
    // G209: the fold's RANGE holders after the last forced operand's position
    // -- before the guard (which reads them) and the seed
    let (holderDecls, ctxForced, privateIds) = holdersBefore ctxForced privateIds System.Int32.MaxValue
    // G249: THE CO-ITERATION EXTENT GUARDS of the fold (BL8011), after the
    // operands and captures are forced and before the seed (the operands are
    // the fold's first stage; G207's order) -- so before the first cell,
    // whatever form the fold takes below (the dot dispatch, Path B, lanes, a
    // fused tree, a join). Three parts, every one over STORED records only (a
    // deferred cell is never evaluated here):
    //   * each leg's own co-iteration (coIterationGuardLines, the map's guard);
    //   * each SHARE -- a deferred operand slot of a leg, a join share read per
    //     cell -- its own co-iteration, and the leg slot read through it is
    //     REPOINTED at the share's leading source array (genReduceJoinCore's
    //     repoint: the nest takes that level's bound from it);
    //   * ACROSS the shared traversal: every leg and share walks the joint
    //     nest the first leg bounds, so each level's extent must equal the
    //     first leg's (two unary legs of different run-time extents).
    // (A leaf that names an array stored by now is walked as the identity map over it, so its
    // length is compared too: two stored maps of 3 and 4 cells were folded over 3, gap G1452.)
    let overStoredLeaves (c: CodeGenContext) (tree: IRExpr) =
        match Blade.IRStorage.rewriteStoredLeaves builder (fun id -> not (Map.containsKey id c.DeferredComputations)) tree with
        | Some (rewritten, true) -> rewritten
        | _ -> tree
    let compExpr = overStoredLeaves ctxForced compExpr
    let guardLines = reduceFoldCoIterationGuards ctxForced compExpr
    let (seedForceLines, ctxForced) = seedReads |> forceDeferredBindingIds ctxForced builder ($"{fname}__seed")
    // G209: the fold's RANGE holders not placed between the forced operands
    // (after the last forced operand's position) -- before the guard (which
    // reads them) and the seed
    (emission ()).Handoffs.ReduceRangeHolderDecls.Remove binding.Id |> ignore
    let forceLines = forceLines @ holderDecls @ guardLines @ seedForceLines
    if not deferredOperandIds.IsEmpty then
        let nm (id: IRId) = Map.tryFind id ctx.VarNames |> Option.defaultValue (string id)
        let named = deferredOperandIds |> List.filter (fun id -> not (List.contains id privateIds))
        recordCodegenDecision "deferred-capture-force" fname
            (if named.IsEmpty then Blade.Effects.Declined ("the deferred operand(s) " + (privateIds |> List.map nm |> String.concat ", ") + " are not forced at the statement: no kernel, seed or alias reads their cells by name here (a kernel that names them reads them privately, or only through their extents): evaluated privately for the fold (not printed, still deferred after it)")
             else Blade.Effects.Applied)
            [ if not named.IsEmpty then
                  yield "forced once under their own names (a snapshot, G214): " + (named |> List.map nm |> String.concat ", ") + " -- a kernel captures them or the seed reads their cells"
              if not privateIds.IsEmpty && not named.IsEmpty then
                  yield "evaluated privately: " + (privateIds |> List.map nm |> String.concat ", ") ]
    let deferredOperandIds = privateIds
    // G233: a private operand's materialization forces ITS kernel captures
    // under their own names; one that is a named LEAF of this tree (`r`
    // over x capturing the leaf p, `q = method_for(r) ..`) is now stored --
    // it folds through its stored-leaf traversal (Codex design review: the
    // forcing closure includes captures reached through private operands).
    // The seed's reads above may have stored one more.
    let compExpr = overStoredLeaves ctxForced compExpr
    // THE SEED STAGE of a seed holding a map (K10 finding F13, ledger G350): a
    // block seed `{ let m = xs <@> f; reduce(m, (+)) }` or a fused fold as the
    // seed has no inline rendering, so it is bound HERE, as statements through
    // the ordinary binding emitter -- after the operand stage above (operand
    // forcing, range holders, co-iteration guards, the seed's cell-read forces)
    // and before the traversal: the G207 order, the interpreter's (its seed is
    // evaluated where the accumulators are initialized) -- and the fold reads
    // its value. A seed with no map keeps its inline text (IRLift.foldSeedNeedsBinding).
    let (seedLines, ctxForced, seedExpr) =
        if IRLift.foldSeedNeedsBinding seedExpr then
            let sid = builder.FreshId()
            let sty = inferExprType seedExpr
            let sb = { Id = sid; Name = avoidUserSpelled $"{fname}__seedv"; Type = sty; Value = seedExpr; IsConst = true; IsMutable = false }
            let (code, c1) = genBinding ctxForced sb builder
            (code, c1, IRVar (sid, sty))
        else ([], ctxForced, seedExpr)
    let (code, readCtx) = genReduceComputeBindingCore ctxForced binding builder compExpr kernelExpr seedExpr
    let outCtx =
        deferredOperandIds |> List.fold (fun (c: CodeGenContext) id ->
            { c with
                DeferredComputations = Map.add id (ctx.DeferredComputations[id]) c.DeferredComputations
                VarNames =
                    match Map.tryFind id ctx.VarNames with
                    | Some n -> Map.add id n c.VarNames
                    | None -> Map.remove id c.VarNames }) readCtx
    (prelude @ forceLines @ seedLines @ code, outCtx, readCtx)

/// The streamed-operand decision of genReduceComputeBindingUnheld (its comment is at the call): None when no
/// leaf map reads a `.stream` variable, else the one leaf to stage or the refusal.
and private planReduceStreamedLeaf (ctx: CodeGenContext) (compExpr: IRExpr) (kernelExpr: IRExpr) (seedExpr: IRExpr) : Result<IRExpr * IRType, string> option =
    let streamedOperandOf (info: ApplyInfo) : string option =
        if Map.isEmpty ctx.StreamedArrays then None else
        info.Arrays |> List.tryPick (function
            | IRVar (vid, _) ->
                (match Map.tryFind vid ctx.VarNames with
                 | Some vn when Map.containsKey vn ctx.StreamedArrays -> Some (ctx.StreamedArrays[vn].VarName)
                 | _ -> None)
            | _ -> None)
    if Map.isEmpty ctx.StreamedArrays then None else
    // a REDUCTION JOIN (tuple kernel + tuple seed) has its own streamed
    // route and refusals (genReduceJoinCore's tryGenRank1StreamJoin,
    // rank1-zarr-joined-scalars): never intercepted here
    match kernelExpr, seedExpr with
    | IRTuple _, s when (joinSeedsOf s).IsSome -> None
    | _ ->
    // WALKER: spine -- follows a deferred-alias chain; default = the node, safe because leaves treats it as a leaf and planReduceStreamedLeaf stages only an IRApplyCombinator leaf
    let rec resolve e =
        match e with
        | IRVar (id, _) ->
            (match Map.tryFind id ctx.DeferredComputations with
             | Some d -> resolve d
             | None -> e)
        | _ -> e
    // WALKER: spine -- leaves of a fusion tree; default [other] = "a leaf", safe because planReduceStreamedLeaf stages only one apply leaf, refuses the rest, and the cores refuse non-apply leaves
    let rec leaves e =
        match resolve e with
        | IRFusion (l, r) -> leaves l @ leaves r
        | other -> [ other ]
    let ls = leaves compExpr
    match ls |> List.tryPick (function IRApplyCombinator info -> streamedOperandOf info | _ -> None) with
    | None -> None
    | Some var ->
        // STAGING (Codex review lane G round 1, finding 3): the written fold
        // interleaves map cell i and fold step i, the staged form runs every
        // map cell (and the store's reads) first. Every one of those
        // evaluations belongs to this ONE statement, and a fold evaluates
        // every cell on every run that completes, so the staged form computes
        // the same cells and the same fold; when the map and the fold may
        // both fail it may report another of the statement's failures, which
        // decision 6 leaves unspecified (R2: two cells of one traversal, a
        // map's own body against anything else the statement evaluates). It
        // was refused unless the fold kernel and its seed were closed-total.
        // What the staging still needs is the serial order of a WRITE against
        // the other side's reads (R1 (e)): either the fold kernel and seed are
        // closed-total (they read nothing a writing map could change: the
        // former admission, kept), or the map, the fold kernel and the seed
        // all write nothing under the shared write analysis; otherwise the
        // fold is refused, never staged.
        let foldTotal = streamedFoldTotal ctx kernelExpr seedExpr
        let writeFree (leaf: IRExpr) =
            not (exprMayWriteIn ctx.DeferredComputations seedExpr)
            && not (exprMayWriteIn ctx.DeferredComputations leaf)
            && (match resolveCallable kernelExpr with
                | Some kc when kc.Params.Length = 2 -> not (callableMayWrite kc)
                | _ -> false)
        match ls, kernelExpr, seedExpr with
        | [ IRApplyCombinator _ as leaf ], k, s when (match k, joinSeedsOf s with IRTuple _, Some _ -> false | _ -> true) ->
            (match stripUnits (inferExprType leaf) with
             | ArrayElem at when (at.IndexTypes.Length = 1 && at.IndexTypes.Head.Rank = 1) || Blade.IRStorage.hasStoredLeafTraversal at ->
                 if foldTotal || writeFree leaf then Some (Ok (leaf, inferExprType leaf))
                 else Some (Error $"reduce over a map of the streamed variable '{var}' whose map, fold kernel or seed may write is not streamed (staging the map would reorder the write against the other side's reads) -- bind the map with |> compute and reduce the array")
             | _ -> Some (Error $"reduce over a computation of the streamed variable '{var}' whose axes are not all plain and dense is not streamed (the fused terminal folds every cell) -- bind the map with |> compute and reduce the array"))
        | _ -> Some (Error $"reduce over a fused tree or join reading the streamed variable '{var}' is not streamed -- bind each map with |> compute and reduce the arrays")

/// The streamed fold's kernel and seed are CLOSED-TOTAL: a literal seed and a
/// two-parameter fold kernel the closed totality whitelist admits
/// (Blade.IRTotality.auditCallable). The staging admission accepts it (or a
/// write-free map and fold); the fused per-block fold (stream-fold-fuse v1)
/// requires it.
and private streamedFoldTotal (ctx: CodeGenContext) (kernelExpr: IRExpr) (seedExpr: IRExpr) : bool =
    let isDeferredId (id: IRId) = ctx.DeferredComputations.ContainsKey id
    let totalSeed =
        match seedExpr with
        | IRLit _ | IRUnseededSeed _ | IRUnaryOp (IRCast _, IRLit _) -> true
        | _ -> false
    totalSeed
    && (match resolveCallable kernelExpr with
        | Some kc when kc.Params.Length = 2 ->
            (match Blade.IRTotality.auditCallable resolveCallable (fun _ -> None) isDeferredId kc [] with Ok () -> true | Error _ -> false)
        | _ -> false)

// stream-fold-fuse v1 (round 4 wave 5, D4 / G145 item 2): a map of ONE
// streamed rank-1 variable folded by a total kernel and seed is folded
// per block of the store's sweep -- the map kernel and the fold step on
// each cell in cell order -- with no N-cell buffer. The fold keeps the
// stored form's association: the licensed K-lane round robin
// (fpReassocLaneStmts' lane of every cell, its tail rule and its
// ascending combine) or the serial chain; bitwise the staged form under
// BLADE_FP_CONTRACT=off (fast contraction may fuse the map's product
// into the fold's add, a last-ULP schedule difference).
// WALKER: whitelist -- admits one closed total elementwise map of one streamed rank-1 variable; default Error = "not admitted", safe because genReduceStreamedLeafFold then materializes the map and folds the array
and private admitStreamFoldFuse (ctx: CodeGenContext) (kernelExpr: IRExpr) (seedExpr: IRExpr) (leaf: IRExpr) (leafTy: IRType) : Result<IRCallable * IRCallable * string * ProviderReadSpec * int64 * int64, string> =
    if not (Blade.Optimize.streamFoldFuseEnabled ()) then Error "disabled by BLADE_STREAM_FOLD_FUSE"
    // the staging admission no longer implies it (decision 6): v1 was built
    // and recorded on a closed-total fold kernel and seed
    elif not (streamedFoldTotal ctx kernelExpr seedExpr) then Error "the fold kernel or its seed is not closed-total (v1 keeps the staging admission it was built on)"
    else
    match leaf with
    | IRApplyCombinator info ->
        (match info.Arrays, resolveCallable info.Kernel, resolveCallable kernelExpr with
         | [ src ], Some mk, Some fk when mk.Params.Length = 1 && fk.Params.Length = 2 && info.KernelInputRanks = [ 0 ] ->
             // Codex diff review D4 round 1: the stored fold's FORM must be
             // the serial chain or the global K lanes (an `omp` fold takes
             // Path A / B: declined), and the staged segment route's own
             // admission must not be bypassed -- v1 fuses only a closed
             // capture-free total map (`totalScalarOver` of its one
             // parameter) with a real output, in a non-MPI, non-CUDA build
             let realOut =
                 match stripUnits leafTy with
                 | ArrayElem at -> (match stripUnits at.ElemType with IRTScalar (ETFloat64 | ETFloat32 | ETInt64 | ETInt32 | ETNat32 | ETNat64) -> true | _ -> false)
                 | _ -> false
             if fk.IsOmpParallel || not fk.Parallelism.IsEmpty || mk.IsOmpParallel || not mk.Parallelism.IsEmpty || mk.IsCudaKernel || fk.IsCudaKernel then
                 Error "a parallel kernel (the stored fold takes Path A / B, whose association v1 does not reproduce)"
             elif not mk.Captures.IsEmpty || not (Blade.Optimize.totalScalarOver mk.Params mk.Body)
                  || not (Blade.Optimize.allocFreeScalar (fun x -> match x with IRVar (v, _) -> v = mk.Params.Head.VarId | IRParam (_, i, _) -> i = mk.Params.Head.Index | _ -> false) mk.Body) then
                 Error "the map kernel is not a closed capture-free total scalar of its cell (v1 keeps the staged segment route's admission)"
             elif not realOut then Error "the map's output is not a real scalar (the staged route's output check stays)"
             elif mpiProgramOn () then Error "an MPI build"
             else
             (match streamedRank1Of ctx src with
              | Some (vn, spec, n, block) ->
                  (match seedExpr with
                   | IRUnseededSeed _ when n <= 0L -> Error "an unseeded fold over an empty variable (its BL8003 stays with the staged form)"
                   | _ -> Ok (mk, fk, vn, spec, n, block))
              | None -> Error "the map's operand is not one streamed rank-1 variable of static extent read by blocks")
         | _ -> Error "the map is not a one-operand elementwise map with a resolved kernel, or the fold kernel is not a two-parameter callable")
    | _ -> Error "the leaf is not a map application"

/// The fused streamed fold (stream-fold-fuse v1) of genReduceStreamedLeafFold.
and private genStreamFoldFused (ctx: CodeGenContext) (binding: IRBinding) (prelude: string list) (seedExpr: IRExpr) (leafTy: IRType)
        (mk: IRCallable) (fk: IRCallable) (vn: string) (spec: ProviderReadSpec) (n: int64) (block: int64) : string list * CodeGenContext =
    let ind = indentStr ctx
    let name = bindingCppName binding
    let accT = elemTypeToCpp (match stripUnits binding.Type with IRTScalar _ as ty -> ty | ty -> ty)
    let mapT =
        match stripUnits leafTy with
        | ArrayElem at -> elemTypeToCpp at.ElemType
        | _ -> accT
    let (mw, mname) = genCallableWrapper ctx.VarNames ($"{name}__map") mk
    let (fw, fname) = genCallableWrapper ctx.VarNames ($"{name}__fold") fk
    let licensed = fpReassocEnabled () && foldReorderLicensed fk
    let kL = int64 foldLaneCount
    let laneForm = licensed && n >= kL
    let fullEnd = if laneForm then kL + ((n - kL) / kL) * kL else 0L
    let lanes = $"{name}__fl"
    let cell (v: string) (i: string) =
        [ $"const {mapT} {name}__m = {mname}({v});" ]
        @ (if laneForm then
               [ $"const size_t {name}__j = {i};"
                 $"if ({name}__j < {kL}UL) {lanes}[{name}__j] = {name}__m;"
                 $"else if ({name}__j < {fullEnd}UL) {lanes}[{name}__j %% {kL}UL] = {fname}({lanes}[{name}__j %% {kL}UL], {name}__m);"
                 $"else {lanes}[{name}__j - {fullEnd}UL] = {fname}({lanes}[{name}__j - {fullEnd}UL], {name}__m);" ]
           else [ $"{name} = {fname}({name}, {name}__m);" ])
    let form = if laneForm then $"K-lanes({kL}) round robin (the stored form's lanes, tail and ascending combine)" elif licensed then "the serial chain (n < K: the stored form's short fallback)" else "the serial chain (unlicensed or BLADE_FP_REPRO=1, as the stored form)"
    recordCodegenDecision "stream-fold-fuse" name Blade.Effects.Applied
        [ $"`{name}` folds the map of the STREAMED '{spec.VarName}' per block of the store's sweep ({block} cells per block): map kernel then fold step on each cell, in cell order; no N-cell buffer ({n} cells of {mapT} not stored)"
          $"fold form: {form}"
          "legality: the fold kernel and its seed are closed-total (the staging admission), so interleaving them with the reads and the map moves no failure; the map's failures and the reads' come in the same cell / block order as the staged form"
          "bitwise the staged form under BLADE_FP_CONTRACT=off; the fast default may contract the map's product into the fold's add (a last-ULP schedule difference)"
          "llvm lane: refuses streamed provider reads (the program falls back to C++)" ]
    let code =
        prelude
        @ [ $"{ind}// reduce over a map of the STREAMED variable '{spec.VarName}': fused per block (stream-fold-fuse v1) -- no N-cell buffer" ]
        @ (mw |> List.map (fun l -> ind + l))
        @ (fw |> List.map (fun l -> ind + l))
        @ [ $"{ind}{accT} {name} = {exprToCppCtx ctx seedExpr};" ]
        @ (if laneForm then [ $"{ind}{mapT} {lanes}[{kL}];" ] else [])
        // wave 6 lane b (Codex f9b6ecc9, m8): where the staged
        // elementwise route would count its reads into the run record's
        // provider_io census (the halo chunk cache's elementwise route,
        // a Zarr source), the fused sweep counts its own: one census site
        // `name`, form per-window (one window per chunk-edge block)
        @ (if Blade.Optimize.haloCacheElementwiseEnabled () && spec.Provider = "zarr"
           then genStreamedSweepCounted ind name vn spec n block cell
           else genStreamedSweep ind name vn spec n block cell)
        @ (if laneForm then
               [ for l in 1L .. kL - 1L -> $"{ind}{lanes}[0] = {fname}({lanes}[0], {lanes}[{l}]);" ]
               @ [ $"{ind}{name} = {fname}({name}, {lanes}[0]);" ]
           else [])
    (code, addVarName binding.Id name ctx)

/// A fold over a map of a streamed variable (genReduceComputeBindingUnheld): fused per block when
/// admitStreamFoldFuse admits it, else the map materialized through its segment route and folded.
and private genReduceStreamedLeafFold (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) (prelude: string list) (kernelExpr: IRExpr) (seedExpr: IRExpr)
        (leaf: IRExpr) (leafTy: IRType) : string list * CodeGenContext =
    let fusedArm = admitStreamFoldFuse ctx kernelExpr seedExpr leaf leafTy
    match fusedArm with
    | Ok (mk, fk, vn, spec, n, block) ->
        genStreamFoldFused ctx binding prelude seedExpr leafTy mk fk vn spec n block
    | Error why ->
    recordCodegenDecision "stream-fold-fuse" (bindingCppName binding) (Blade.Effects.Declined why) []
    let tmpId = builder.FreshId()
    let tmp = $"{bindingCppName binding}__strm"
    let matBinding = { Id = tmpId; Name = tmp; Type = leafTy; Value = IRCompute leaf; IsConst = true; IsMutable = false }
    let (matCode, c1) = genBinding ctx matBinding builder
    let stored = IRVar (tmpId, leafTy)
    let (foldCode, c2) =
        match stripUnits leafTy with
        | ArrayElem at as plainTy when at.IndexTypes |> List.sumBy _.Rank > 1 ->
            // every cell of a rank >= 2 leaf (planReduceStreamedLeaf admitted its traversal)
            (match Blade.IRStorage.storedLeafTraversal builder (IRVar (tmpId, plainTy)) with
             | Some cells ->
                 let (code, c2, _) = genReduceComputeBindingUnheld c1 binding builder cells kernelExpr seedExpr
                 (code, c2)
             | None -> Blade.Failure.internalError "genReduceStreamedLeafFold" "an admitted streamed leaf has no stored-leaf traversal")
        | _ -> genReduceBinding c1 binding builder stored kernelExpr (Some seedExpr)
    (prelude @ [ $"{indentStr ctx}// reduce over a map of a streamed variable: the map is materialized through its segment route (the stored `|> compute` contract), then folded (G135 item 2)" ] @ matCode @ foldCode, c2)

/// The leaf operands of genReduceComputeBindingUnheld that are still-deferred maps, guards, choices or
/// fallbacks, off the leaf walk's own spine (the DEFERRED OPERANDS comment is at the call). In a reduction
/// join a deferred MAP operand is a share the joint nest evaluates, so only the wrapper operands are listed:
/// a leg's, and a share's own.
and private collectReduceDeferredOperandIds (ctx: CodeGenContext) (compExpr: IRExpr) (isJoin: bool) : IRId list =
    // WALKER: spine -- follows a deferred-alias chain; default = the node, safe because leaves treats it as a leaf
    let rec resolve e =
        match e with
        | IRVar (id, _) ->
            (match Map.tryFind id ctx.DeferredComputations with
             | Some d -> resolve d
             | None -> e)
        | _ -> e
    // WALKER: spine -- leaves of a fusion tree; default [other] = "a leaf", safe because collectReduceDeferredOperandIds reads operands of apply leaves only and the cores refuse non-apply leaves
    let rec leaves e =
        match resolve e with
        | IRFusion (l, r) -> leaves l @ leaves r
        | other -> [ other ]
    let operandsOf (info: ApplyInfo) : IRId list =
        info.Arrays |> List.collect (function
            | IRVar (id, _) ->
                (match Map.tryFind id ctx.DeferredComputations with
                 | Some (IRGuard _ | IRChoice _ | IRFallback _) -> [ id ]
                 | Some (IRApplyCombinator share) when isJoin ->
                     share.Arrays |> List.choose (function
                         | IRVar (sid, _) ->
                             (match Map.tryFind sid ctx.DeferredComputations with
                              | Some (IRGuard _ | IRChoice _ | IRFallback _) -> Some sid
                              | _ -> None)
                         | _ -> None)
                 | Some (IRApplyCombinator _ | IRComposeApply _ | IRFunctorMap _) when not isJoin -> [ id ]
                 | _ -> [])
            | _ -> [])
    leaves compExpr
    |> List.collect (function
        | IRApplyCombinator info -> operandsOf info
        | _ -> [])
    |> List.distinct
    |> List.filter (fun id ->
        // The ids the leaf walk itself passes through stay deferred.
        // WALKER: spine -- is id on the leaf walk's own spine (alias chain + fusion, exactly what leaves follows); default false = "not on it", safe because the id is then a private operand the fold forces
        let rec onSpine e =
            match e with
            | IRVar (vid, _) when vid = id -> true
            | IRVar (vid, _) ->
                (match Map.tryFind vid ctx.DeferredComputations with
                 | Some d -> onSpine d
                 | None -> false)
            | IRFusion (l, r) -> onSpine l || onSpine r
            | _ -> false
        not (onSpine compExpr))

/// The deferred bindings a leaf map kernel, a join share's kernel or the fold kernel captures
/// (genReduceComputeBindingUnheld; the DEFERRED CAPTURES comment is at the call).
and private collectReduceDeferredCaptureIds (ctx: CodeGenContext) (compExpr: IRExpr) (kernelExpr: IRExpr) (seedExpr: IRExpr) : IRId list =
    // WALKER: spine -- follows a deferred-alias chain; default = the node, safe because leaves treats it as a leaf
    let rec resolve e =
        match e with
        | IRVar (id, _) ->
            (match Map.tryFind id ctx.DeferredComputations with
             | Some d -> resolve d
             | None -> e)
        | _ -> e
    // WALKER: spine -- leaves of a fusion tree; default [other] = "a leaf", safe because leafKernels reads apply leaves only and the cores refuse non-apply leaves
    let rec leaves e =
        match resolve e with
        | IRFusion (l, r) -> leaves l @ leaves r
        | other -> [ other ]
    let leafKernels =
        leaves compExpr |> List.collect (function
            | IRApplyCombinator info -> [ info.Kernel ]
            | _ -> [])
    // a JOIN SHARE's kernel (a deferred operand slot of a leg, evaluated
    // per cell in the joint nest, never materialized): its deferred
    // captures are forced in the prelude too, after the leg kernels, in
    // first-use order (Codex diff review of G249: they were never forced
    // -- an undeclared C++ name). A fold's PRIVATE operand forces its own
    // captures when it is materialized, so only the join encoding.
    let shareKernels =
        match kernelExpr, joinSeedsOf seedExpr with
        | IRTuple ks, Some ss when ks.Length = ss.Length && ks.Length >= 2 ->
            leaves compExpr
            |> List.collect (function
                | IRApplyCombinator info ->
                    info.Arrays |> List.choose (function
                        | IRVar (sid, _) ->
                            (match Map.tryFind sid ctx.DeferredComputations with
                             | Some (IRApplyCombinator di) -> Some (sid, di.Kernel)
                             | _ -> None)
                        | _ -> None)
                | _ -> [])
            |> List.distinctBy fst
            |> List.map snd
        | _ -> []
    let foldKernels = match kernelExpr with IRTuple ks -> ks | k -> [ k ]
    (leafKernels @ shareKernels @ foldKernels)
    |> List.collect (collectDeferredKernelCaptures ctx)
    |> List.distinct
    // G214 (the user decision of 2026-11-13, formalism 10.2): a kernel
    // CAPTURE of a deferred binding forces it ONCE under its own name --
    // also when the fold reads the same binding as a private OPERAND or
    // as its own spine. The private evaluation below is an optimization
    // kept only where nothing else names the operand; it used to win, so
    // `x(0) = 10.0; let w = d(0)` after the fold re-evaluated d (20.0
    // where the interpreter's snapshot reads 2.0).
    |> List.filter (fun id ->
        // a map -- or, in a FUNCTION BODY (a nested scope: the force
        // there is block-scoped and never prints), a name bound to one
        // through a chain of deferred references: a projection of a
        // wholly-deferred module tuple registers its member (`IRVar d1`),
        // gap G100, and the kernel reads `v` by name, so it is forced
        // under its own name like a direct map. At main's top level such
        // a projection is a DEFERRED ALIAS of its member (gap G111,
        // genTupleProjBinding records it): forced through the alias arm
        // of forceDeferredArrayInput, the member under its own name
        // first, then the projection as its copy -- both print, the
        // alias-class rule the interpreter applies.
        let rec isMap (seen: Set<IRId>) (id: IRId) =
            match Map.tryFind id ctx.DeferredComputations with
            | Some (IRApplyCombinator _ | IRComposeApply _ | IRFunctorMap _) -> true
            // a captured deferred GUARD / CHOICE / FALLBACK is a capture
            // too (G214 / G218, Codex diff review round 1: it used to be
            // evaluated only by the interpreter's extent force)
            | Some (IRGuard _ | IRChoice _ | IRFallback _) -> true
            // a captured deferred TUPLE reaches the force too, which refuses
            // it with its coded BL7004 (gap G326: the kernel body reads
            // `t[k]` of a tuple nothing declares -- it was BL9002)
            | Some (IRTuple _) -> true
            | Some (IRVar (r, _)) when (ctx.Indent > 0 || Map.containsKey id ctx.DeferredAliasOf)
                                      && not (seen.Contains r) -> isMap (seen.Add r) r
            | _ -> false
        isMap (Set.singleton id) id)

/// The captured-spine route of genReduceComputeBindingUnheld: the fold of the spine's stored snapshot, or
/// of its stored-leaf traversal (G233); None when nothing is captured or nothing is stored yet.
// WALKER: spine -- the captured-spine route: forces a named spine, folds one stored leaf or the stored-leaf traversal; default None / ([], ctx, compExpr) = "no spine route", safe because the ordinary fold path runs
and private tryReduceSpineRoute (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) (compExpr: IRExpr) (kernelExpr: IRExpr) (seedExpr: IRExpr)
        (prelude: string list) (spineCaptured: bool) (fname: string) (dLeaves: Map<IRId, IRExpr> -> IRExpr -> IRExpr list) : (string list * CodeGenContext * CodeGenContext) option =
    if not spineCaptured then None else
    let (spineForce, ctxS, stored) =
        match compExpr with
        | IRVar _ -> forceDeferredArrayInput ctx builder ($"{fname}__spine") compExpr
        | _ -> ([], ctx, compExpr)
    let leavesNow = dLeaves ctxS.DeferredComputations stored
    match stored, leavesNow with
    | IRVar (sid, sty), [ IRVar _ ] when not (Map.containsKey sid ctxS.DeferredComputations)
                                      && (match sty with ArrayElem at -> at.IndexTypes |> List.sumBy _.Rank = 1 | _ -> false) ->
        recordCodegenDecision "deferred-capture-force" fname Blade.Effects.Applied
            [ $"the fold operand `{Map.tryFind sid ctxS.VarNames |> Option.defaultValue (string sid)}` is captured by a kernel: forced once under its own name (a snapshot, G214), the fold reads the stored array" ]
        let (foldCode, ctxF) = genReduceBinding ctxS binding builder stored kernelExpr (Some seedExpr)
        Some (prelude @ spineForce @ foldCode, ctxF, ctxF)
    | _ ->
        // G233 (round 4 wave 10): any other stored spine or leaf -- a rank
        // >= 2 spine, a leaf of a `<&!>` tree, a join leg -- folds through
        // its STORED-LEAF TRAVERSAL (IRStorage.storedLeafTraversal: the
        // identity map over the snapshot), built after the prelude above
        // (the as-written leaves' captures in leaf order); the ordinary
        // path below then sees no stored leaf and forms the nest as always
        match Blade.IRStorage.rewriteStoredLeaves builder (fun id -> not (Map.containsKey id ctxS.DeferredComputations)) stored with
        | Some (rewritten, true) ->
            recordCodegenDecision "deferred-capture-force" fname Blade.Effects.Applied
                [ "a fold leaf is captured (or read by the seed) and forced once under its own name (a snapshot, G214): the traversal folds the stored array through the identity map over it (G233)" ]
            let (foldCode, ctxF, readCtx) = genReduceComputeBindingUnheld ctxS binding builder rewritten kernelExpr seedExpr
            Some (prelude @ spineForce @ foldCode, ctxF, readCtx)
        // NOTHING stored yet (wave-10 fable review): a kept leaf the SEED
        // reads (seedReadsSpine) that only a PRIVATE OPERAND's kernel
        // capture stores, at the operand stage below -- the ordinary path
        // forces the operands, then the seed reads, and rewrites the
        // stored leaves before the core (nothing was emitted here: no
        // spine was forced, so spineForce is empty and ctxS = ctx)
        | Some (_, false) -> None
        | None ->
        raise (Blade.Diagnostics.BladeDiagnosticException
                (Blade.Diagnostics.Codes.backendLimit Blade.Ast.noSpan
                    ($"the fold `{fname}` over a deferred computation whose kernel captures the computation itself is built only for a plain dense array leaf (gap G233)")))

/// The co-iteration extent guards of genReduceComputeBindingUnheld's fold (BL8011, G249; the comment is at the
/// call): each leg's and share's own, and across the shared traversal.
and private reduceFoldCoIterationGuards (ctxForced: CodeGenContext) (compExpr: IRExpr) : string list =
    // WALKER: spine -- follows a deferred-alias chain; default = the node, safe because leafInfos treats it as a leaf
    let rec resolve e =
        match e with
        | IRVar (id, _) ->
            (match Map.tryFind id ctxForced.DeferredComputations with
             | Some d -> resolve d
             | None -> e)
        | _ -> e
    // WALKER: spine -- apply infos of a fusion tree; default [] = "no nest leaf", safe because genReduceComputeNest / genReduceJoinCore build a nest only when every leaf is an apply (else coded refusal)
    let rec leafInfos e =
        match resolve e with
        | IRFusion (l, r) -> leafInfos l @ leafInfos r
        | IRApplyCombinator info -> [ info ]
        | _ -> []
    let ind = indentStr ctxForced
    let deferredApply (e: IRExpr) =
        match e with
        | IRVar (id, _) ->
            (match Map.tryFind id ctxForced.DeferredComputations with
             | Some (IRApplyCombinator di) -> Some (id, di)
             | _ -> None)
        | _ -> None
    let storedVar (e: IRExpr) =
        match e with
        | IRVar (id, _) ->
            not (Map.containsKey id ctxForced.DeferredComputations)
            && (match Map.tryFind id ctxForced.VarNames with
                | Some n -> not (Map.containsKey n ctxForced.StreamedArrays)
                | None -> false)
        | _ -> false
    // a deferred slot repointed at its share's leading source array
    let repointed (info: ApplyInfo) =
        let arrays =
            info.Arrays |> List.map (fun a ->
                match deferredApply a with
                | Some (_, di) -> (match di.Arrays with h :: _ -> h | [] -> a)
                | None -> a)
        let types =
            info.ArrayTypes |> List.mapi (fun pos t ->
                match List.tryItem pos info.Arrays |> Option.bind deferredApply with
                | Some (_, di) -> (match di.ArrayTypes with dt :: _ -> dt | [] -> t)
                | None -> t)
        { info with Arrays = arrays; ArrayTypes = types }
    let leaves = leafInfos compExpr
    let shares =
        leaves
        |> List.collect (fun info -> info.Arrays |> List.choose deferredApply)
        |> List.fold (fun acc (id, di) -> if acc |> List.exists (fun (i, _) -> i = id) then acc else acc @ [ (id, di) ]) []
        |> List.map snd
    let units = (leaves |> List.map repointed) @ (shares |> List.map repointed)
    let built =
        units |> List.map (fun info ->
            let names =
                info.Arrays |> List.mapi (fun i arr ->
                    match arr with
                    | IRVar (id, _) -> Map.tryFind id ctxForced.VarNames |> Option.defaultValue ($"arr{i}")
                    // G209 / G265 (c): a range holder (declared at the operand
                    // stage, before these guards) is compared like an array
                    | IRRange _ -> reduceRangeName i arr
                    | _ -> $"arr{i}")
            let stored (pos: int) =
                match List.tryItem pos info.Arrays with
                | Some (IRRange _ as arr) -> (emission ()).Handoffs.ReduceRangeHolders.ContainsKey arr
                | Some arr -> storedVar arr
                | None -> false
            (info, buildLoopNestCodeGen info names "__g249" (IRBuilder()), stored))
    let own = built |> List.collect (fun (info, cg, stored) -> coIterationGuardLines ctxForced ind info cg.Bindings stored)
    // the extent of each level as the nest bounds it: a literal, or the
    // first STORED real element's record; None when neither is known
    let levelExtents (info: ApplyInfo, cg: LoopNestCodeGen, stored: int -> bool) =
        cg.Bindings |> List.map (fun b ->
            match b.FusedRank with
            | Some _ -> None
            | None ->
            let isParam (pos: int) =
                match List.tryItem pos info.Arrays with
                | Some (IRVar (id, _)) -> Set.contains id ctxForced.ParamIds
                | _ -> false
            match b.Elements |> List.tryFind (fun e -> (match e.Virtual with RealArray -> true | _ -> false)) with
            | Some e0 when stored e0.ArrayPosition
                           && (match List.tryItem e0.ArrayPosition info.ArrayTypes with
                               | Some at -> at.IndexTypes |> List.forall (fun ix -> match ix with IxDense | IxSymmetryLike -> true | _ -> false)
                               | None -> false) ->
                let lit =
                    if isParam e0.ArrayPosition then None
                    else List.tryItem e0.ArrayPosition info.ArrayTypes |> Option.bind (fun at -> literalExtentOfArray at e0.DimIndex)
                Some (lit, $"(int64_t)({e0.ArrayName}.extents[{e0.DimIndex}])", e0.ArrayName)
            | Some _ -> None
            | None ->
                match tryEvalIntIR b.Extent, b.Elements |> List.tryFind (fun e -> e.Virtual.IsVirtualRange && stored e.ArrayPosition) with
                | Some n, _ -> Some (Some n, $"{n}LL", $"{n}")
                | None, Some e -> Some (None, $"(int64_t)({e.ArrayName}.extents[{e.DimIndex}])", "a range")
                | None, None -> None)
    let cross =
        match built with
        | first :: rest when not rest.IsEmpty ->
            let ext0 = levelExtents first
            rest |> List.collect (fun u ->
                let ext = levelExtents u
                if ext.Length <> ext0.Length then []
                else
                    List.zip ext0 ext |> List.mapi (fun k pair -> (k, pair)) |> List.collect (fun (k, pair) ->
                        match pair with
                        | Some (l0, t0, n0), Some (l, t, n) when not (l0.IsSome && l0 = l) && t0 <> t ->
                            [ $"{ind}if ({t} != {t0}) {{"
                              $"{ind}    std::cerr << \"Blade runtime: a fold traversal over '{n0}' and '{n}' needs equal extents on level {k}, but they are \" << {t0} << \" and \" << {t} << \" -- the shared walk is bounded by the first leg\" << std::endl;"
                              $"{ind}    blade_rt::panic(\"BL8011\", \"co-iteration extent mismatch\", {(declPanicArgs ())});"
                              $"{ind}}}" ]
                        | _ -> []))
        | _ -> []
    own @ cross

/// Both orbit walks use the same per-cell arithmetic. A byte-column
/// weight multiplies the complete kernel result, even for a product body.
and private orbitUpdateCpp (ctx: CodeGenContext) (p: Blade.OrbitFold.OrbitPlan)
                           mode column (xName: string) (acc: string) =
    let c = { ctx with VarNames = ctx.VarNames.Add(Blade.OrbitFold.readVarId, xName) }
    let render e = exprToCppCtx c e
    if not column then orbitProductUpdateCpp mode p.Body render acc
    elif mode = Blade.OrbitFold.WeightFma then
        $"std::fma(double(__orbit_counts[__oi++]), ({render p.Body}), {acc})"
    else $"{acc} + int64_t(__orbit_counts[__oi++]) * ({render p.Body})"

/// The orbit-class fold's C++ (Blade.OrbitFold, whose header carries the
/// regrouping proof). One pass over the packed pool in storage (lex) order:
/// the nest splits every level after the first into its EQUAL case (the
/// coordinate repeats the previous one) and its GREATER loop, so every leaf
/// has a static equality pattern -- hence a static orbit weight and a
/// static accumulator -- and the innermost greater case is a contiguous run
/// of the pool, an `omp simd` reduction into its class accumulator. The
/// class sums then combine according to the orbit arithmetic licence.
and genOrbitFoldCpp (ctx: CodeGenContext) (ind: string) (name: string) (gName: string) (p: Blade.OrbitFold.OrbitPlan) : string list =
    let accCpp = primTypeToCpp p.AccTy
    let elemCpp = primTypeToCpp p.ElemTy
    let n = p.Extent
    let r = p.Rank
    let mode = Blade.OrbitFold.cppArithmetic p
    let accName (k: int) = $"__oa{k}"
    let weightIndex (mults: int list) =
        let w = Blade.OrbitFold.orbitWeight mults
        p.Weights |> List.findIndex ((=) w)
    let update k = orbitUpdateCpp ctx p mode false "__ox" (accName k)
    let mirror = orbitUpdateCpp ctx p mode false "__oxn" (accName 1)
    let cellUpdates (mults: int list) (i2: string) : string list =
        if p.Strict then
            [ yield $"{i2}{accName 0} = {update 0};"
              if p.AccCount = 2 then
                  yield $"{i2}{{ const {elemCpp} __oxn = -__ox; {accName 1} = {mirror}; }}" ]
        else
            let k = weightIndex mults
            [ $"{i2}{accName k} = {update k};" ]
    let single (mults: int list) (i2: string) : string list =
        [ yield $"{i2}{{"
          yield $"{i2}    const {elemCpp} __ox = __opool[__oo++];"
          yield! cellUpdates mults (i2 + "    ")
          yield $"{i2}}}" ]
    let run (mults: int list) (prev: string) (i2: string) : string list =
        let accs = if p.Strict then [ 0 .. p.AccCount - 1 ] else [ weightIndex mults ]
        let red = accs |> List.map accName |> String.concat ", "
        [ yield $"{i2}{{"
          yield $"{i2}    const size_t __olen = (size_t){n} - 1 - {prev};"
          yield $"{i2}    const {elemCpp}* BLADE_RESTRICT __orow = __opool + __oo;"
          yield $"{i2}    BLADE_OMP_SIMD_REDUCTION(+:{red})"
          yield $"{i2}    for (size_t __ok = 0; __ok < __olen; __ok++) {{"
          yield $"{i2}        const {elemCpp} __ox = __orow[__ok];"
          yield! cellUpdates mults (i2 + "        ")
          yield $"{i2}    }}"
          yield $"{i2}    __oo += __olen;"
          yield $"{i2}}}" ]
    let incLast (m: int list) = List.take (m.Length - 1) m @ [ List.last m + 1 ]
    let rec gen (t: int) (prev: string) (mults: int list) (i2: string) : string list =
        if t = r then
            [ if not p.Strict then yield! single (incLast mults) i2
              yield! run (mults @ [ 1 ]) prev i2 ]
        else
            [ if not p.Strict then yield! gen (t + 1) prev (incLast mults) i2
              yield $"{i2}for (size_t __oc{t} = {prev} + 1; __oc{t} < {n}; __oc{t}++) {{"
              yield! gen (t + 1) $"__oc{t}" (mults @ [ 1 ]) (i2 + "    ")
              yield $"{i2}}}" ]
    // RUN-TIME CLASSES (OrbitFold.runTimeClasses, which carries the argument):
    // one nest instead of 2^(r-1) pattern leaves. `__om<t>` is the length of
    // the run level t's coordinate ends, `__od<t>` the product of the
    // run-length factorials through level t; a cell's class is its d. The
    // first cell of an innermost row repeats the previous coordinate and
    // updates its class accumulator directly; the rest of the row is one new
    // run of length 1, a contiguous run of the pool accumulated by an
    // `omp simd` reduction from +0 and then added to its class.
    let divisors = if Blade.OrbitFold.runTimeClasses p then Blade.OrbitFold.classDivisors p else []
    let classSwitch (d: string) (i2: string) (arm: int -> string) : string list =
        [ yield $"{i2}switch ({d}) {{"
          for (k, dv) in List.indexed divisors do
              yield $"{i2}    case {dv}ULL: {arm k} break;"
          yield $"{i2}    default: blade_rt::panic(\"BL9001\", \"orbit fold: a run with no weight class\", {(declPanicArgs ())});"
          yield $"{i2}}}" ]
    let runUpdate = orbitUpdateCpp ctx p mode false "__ox" "__orun"
    let rec genRunTime (t: int) (prev: string) (i2: string) : string list =
        if t = r then
            [ yield $"{i2}{{"
              yield $"{i2}    const {elemCpp} __ox = __opool[__oo++];"
              yield! classSwitch $"(__od{t - 1} * (__om{t - 1} + 1ULL))" (i2 + "    ") (fun k -> $"{accName k} = {update k};")
              yield $"{i2}}}"
              yield $"{i2}if ({prev} + 1 < (size_t){n}) {{"
              yield $"{i2}    const size_t __olen = (size_t){n} - 1 - {prev};"
              yield $"{i2}    const {elemCpp}* BLADE_RESTRICT __orow = __opool + __oo;"
              yield $"{i2}    {accCpp} __orun = {accCpp}(0);"
              yield $"{i2}    BLADE_OMP_SIMD_REDUCTION(+:__orun)"
              yield $"{i2}    for (size_t __ok = 0; __ok < __olen; __ok++) {{"
              yield $"{i2}        const {elemCpp} __ox = __orow[__ok];"
              yield $"{i2}        __orun = {runUpdate};"
              yield $"{i2}    }}"
              yield $"{i2}    __oo += __olen;"
              yield! classSwitch $"__od{t - 1}" (i2 + "    ") (fun k -> $"{accName k} = {accName k} + __orun;")
              yield $"{i2}}}" ]
        else
            [ yield $"{i2}for (size_t __oc{t} = {prev}; __oc{t} < {n}; __oc{t}++) {{"
              yield $"{i2}    const unsigned long long __om{t} = (__oc{t} == {prev}) ? __om{t - 1} + 1ULL : 1ULL;"
              yield $"{i2}    const unsigned long long __od{t} = __od{t - 1} * __om{t};"
              yield! genRunTime (t + 1) $"__oc{t}" (i2 + "    ")
              yield $"{i2}}}" ]
    // The body of one first-coordinate row `__oc1`, in either form.
    let genRow (i2: string) : string list =
        if Blade.OrbitFold.runTimeClasses p then
            [ yield $"{i2}const unsigned long long __om1 = 1ULL, __od1 = 1ULL;"
              yield! genRunTime 2 "__oc1" i2 ]
        else gen 2 "__oc1" [ 1 ] i2
    let i1 = ind + "    "
    let (combineLines, total) = genOrbitTotalCpp ctx i1 p
    let accDecl = [ 0 .. p.AccCount - 1 ] |> List.map (fun k -> $"{accName k} = {accCpp}(0)") |> String.concat ", "
    let group = if p.Strict then "AntisymIdx" else "SymIdx"
    // THE THREADED FORM (bench G32): a `where omp` licence on any level's
    // fold is spent as a team over the OUTERMOST class level, decided by
    // `OrbitFold.threadedForm` (the plan line says the same).
    let threaded = Blade.OrbitFold.threadedForm p
    let ompMarker =
        if Blade.OrbitFold.ompRequested p && not threaded then
            let why =
                if not (ompThreadEmissionEnabled ()) then ompThreadsSuppressedReason ()
                else "the orbit-class fold's pool has fewer than two first-coordinate rows (nothing to divide)"
            [ $"{i1}// {(ompSuppressedPhrase why)}" ]
        else []
    let strictLit = if p.Strict then "true" else "false"
    [ yield $"{ind}{accCpp} {name} = {exprToCppCtx ctx p.OuterSeed};"
      yield $"{ind}{{"
      yield $"{i1}// {Blade.OrbitFold.planFormCpp p}: the logical sum over the {group}<{r}, {n}> pool of `{p.SourceName}`, regrouped (licensed); {Blade.OrbitFold.arithmeticForm mode p}"
      yield! ompMarker
      yield $"{i1}{accCpp} {accDecl};"
      if p.PoolCells > 0L && threaded then
          // Rows i of the first coordinate are independent work items: row i
          // starts at pool offset total - canon_count(n - i) and walks its
          // own equality patterns into its own class accumulators. Rows are
          // dealt boustrophedon (block b of T rows: thread t takes row
          // bT + t, reversed on odd blocks), which balances the triangular
          // row lengths and is a fixed function of the team size; per-thread
          // class sums then join the totals in thread order. Each class total
          // is still a sum over its disjoint terms, so the whole is one more
          // association of the licensed `+` folds -- additions only, as in
          // the serial pass -- and a fixed OMP_NUM_THREADS reproduces it.
          (ompApiUsedCell ()).Value <- true
          let parts = p.AccCount
          yield $"{i1}const {elemCpp}* BLADE_RESTRICT __opool = nested_array_utilities::pool_base({gName}.data);"
          yield $"{i1}const size_t __ototal = nested_array_utilities::canon_count({n}, {r}, {strictLit});"
          yield $"{i1}int __oT = blade_omp_get_max_threads();"
          yield $"{i1}if ((size_t)__oT > (size_t){n}) __oT = (int){n};"
          yield $"{i1}if (__oT < 1) __oT = 1;"
          // num_threads is a request: the split reads the team the region
          // got, and the combine reads it back (Path B's rule).
          yield $"{i1}int __oTact = __oT;"
          yield $"{i1}{accCpp}* __opart = new {accCpp}[(size_t)__oT * {parts}];"
          yield $"{i1}BLADE_OMP_PARALLEL_NUM_THREADS(__oT)"
          yield $"{i1}{{"
          let i2 = i1 + "    "
          yield $"{i2}const size_t __ont = (size_t)blade_omp_get_num_threads();"
          yield $"{i2}const size_t __ot = (size_t)blade_omp_get_thread_num();"
          yield $"{i2}if (__ot == 0) __oTact = (int)__ont;"
          yield $"{i2}{accCpp} {accDecl};"
          yield $"{i2}for (size_t __ob = 0; __ob * __ont < (size_t){n}; __ob++) {{"
          let i3 = i2 + "    "
          yield $"{i3}const size_t __oc1 = __ob * __ont + ((__ob & 1) ? (__ont - 1 - __ot) : __ot);"
          yield $"{i3}if (__oc1 >= (size_t){n}) continue;"
          yield $"{i3}size_t __oo = __ototal - nested_array_utilities::canon_count((size_t){n} - __oc1, {r}, {strictLit});"
          yield! genRow i3
          yield $"{i2}}}"
          for k in 0 .. parts - 1 do
              yield $"{i2}__opart[__ot * {parts} + {k}] = {accName k};"
          yield $"{i1}}}"
          yield $"{i1}for (int __ot = 0; __ot < __oTact; __ot++) {{"
          for k in 0 .. parts - 1 do
              yield $"{i1}    {accName k} = {accName k} + __opart[(size_t)__ot * {parts} + {k}];"
          yield $"{i1}}}"
          yield $"{i1}delete[] __opart;"
      elif p.PoolCells > 0L then
          yield $"{i1}const {elemCpp}* BLADE_RESTRICT __opool = nested_array_utilities::pool_base({gName}.data);"
          yield $"{i1}size_t __oo = 0;"
          yield $"{i1}for (size_t __oc1 = 0; __oc1 < {n}; __oc1++) {{"
          yield! genRow (i1 + "    ")
          yield $"{i1}}}"
      yield! combineLines
      yield $"{i1}{name} = {name} + {total};"
      yield $"{ind}}}" ]

/// The shared projection nest carries only logical coordinates. Let the
/// existing index accessor handle the fixed prefix and any sign it induces.
and private genProjectionCpp (ctx: CodeGenContext) (ind: string) (name: string) (plan: Blade.OrbitProjection.Projection) =
    let p = plan.Fold
    let ty = primTypeToCpp p.AccTy
    let pos = orbitUpdateCpp ctx p plan.Arithmetic plan.Column.IsSome "__ox"
    let neg = orbitUpdateCpp ctx p plan.Arithmetic false "__on"
    let dual = p.Strict && p.Parity = Blade.OrbitFold.PUnknown
    let coord d = $"__oc{d}"
    // RUN-TIME CLASSES (OrbitProjection.runTimeNest): `__om<depth>` is the
    // length of the run this coordinate ends inside its own block and
    // `__od<depth>` the product of the run-length factorials so far, over
    // every block; `d` names the enclosing loop's product.
    let runTime = not plan.Divisors.IsEmpty
    let rec emit i (d: string) = function
        | Blade.OrbitProjection.Loop (depth,prev,gap,n,nodes) ->
            let lo = match prev with None -> "0" | Some d -> $"{coord d} + {gap}"
            let v = coord depth
            [ yield $"{i}for (int64_t {v} = {lo}; {v} < {n}LL; ++{v}) {{"
              if runTime then
                  match prev with
                  | Some q when gap = 0 ->
                      yield $"{i}    const unsigned long long __om{depth} = ({v} == {coord q}) ? __om{q} + 1ULL : 1ULL;"
                      yield $"{i}    const unsigned long long __od{depth} = {d} * __om{depth};"
                  | _ ->
                      yield $"{i}    const unsigned long long __om{depth} = 1ULL, __od{depth} = {d};"
              let inner = if runTime then $"__od{depth}" else d
              for node in nodes do yield! emit (i+"    ") inner node
              yield $"{i}}}" ]
        | Blade.OrbitProjection.Cell (levels,w) ->
            let names = List.fold2 (fun (m: Map<IRId,string>) v d -> m.Add(v,coord d)) ctx.VarNames plan.Variables levels
            let read =
                if plan.Kept = 0 then "__opool[__opos++]"
                else exprToCppCtx { ctx with VarNames = names } plan.Read
            let parts = if dual then 2 else 1
            let updates (slot: int) =
                let acc, mirror = $"__oa{slot}", $"__oa{slot+1}"
                if dual then $"{acc} = {pos acc}; {mirror} = {neg mirror};" else $"{acc} = {pos acc};"
            [ yield $"{i}{{"
              yield $"{i}    const {primTypeToCpp p.ElemTy} __ox = {read};"
              if dual then yield $"{i}    const {primTypeToCpp p.ElemTy} __on = -__ox;"
              if runTime then
                  yield $"{i}    switch ({d}) {{"
                  for (k, dv) in List.indexed plan.Divisors do
                      yield $"{i}        case {dv}ULL: {updates (k * parts)} break;"
                  yield $"{i}        default: blade_rt::panic(\"BL9001\", \"orbit fold: a cell with no weight class\", {(declPanicArgs ())});"
                  yield $"{i}    }}"
              else
                  yield $"{i}    {updates ((List.findIndex ((=) w) p.Weights) * parts)}"
              yield $"{i}}}" ]
    let i = ind + "    "
    let lines,total = genOrbitTotalCpp ctx i p
    let form = Blade.OrbitProjection.form plan
    recordFoldForm name form "licensed sum over independent index groups"
    [ yield $"{ind}{ty} {name} = {exprToCppCtx ctx p.OuterSeed};"
      yield $"{ind}{{ /* {form} */"
      if plan.Kept = 0 then
          // Independent groups are stored in this same nested lexicographic
          // order. A complete walk needs no per-cell sorting or rank formula.
          yield $"{i}const auto* __opool = nested_array_utilities::pool_base({ctx.VarNames[p.SourceId]}.data);"
          yield $"{i}size_t __opos = 0;"
      match plan.Column with
      | Some bytes ->
          let data = bytes |> Array.map string |> String.concat ","
          yield $"{i}static constexpr unsigned char __orbit_counts[] = {{{data}}};"
          yield $"{i}size_t __oi = 0;"
      | None -> ()
      for k in 0 .. p.AccCount-1 do yield $"{i}{ty} __oa{k} = {ty}(0);"
      for node in plan.Tree do yield! emit i "1ULL" node
      yield! lines
      yield $"{i}{name} += {total};"
      yield $"{ind}}}" ]

/// Combine the class accumulators by the shared rounding plan, plus the strict
/// group's `f(+0)` zero-class value: the lines (at indent `i1`) and the
/// total's name. Shared by the orbit-class pass and the compact row-class
/// consumer, so both combine the same way.
and genOrbitTotalCpp (ctx: CodeGenContext) (i1: string) (p: Blade.OrbitFold.OrbitPlan) : string list * string =
    let accCpp = primTypeToCpp p.AccTy
    let elemCpp = primTypeToCpp p.ElemTy
    let combineLines = ResizeArray<string>()
    if p.Strict && p.ZeroCells > 0L then
        let c = { ctx with VarNames = Map.add Blade.OrbitFold.readVarId "__ox" ctx.VarNames }
        combineLines.Add($"{i1}const {elemCpp} __ox = {elemCpp}(0);")
        combineLines.Add($"{i1}const {accCpp} __of0 = {(exprToCppCtx c p.Body)};")
    let mutable tmp = 0
    let fresh (value: string) =
        tmp <- tmp + 1
        let t = $"__ot{tmp}"
        combineLines.Add($"{i1}const {accCpp} {t} = {value};")
        t
    let rec emitC (e: Blade.OrbitFold.Combine) : string =
        match e with
        | Blade.OrbitFold.CAcc k -> $"__oa{k}"
        | Blade.OrbitFold.CZero -> "__of0"
        | Blade.OrbitFold.CNeg x -> fresh $"-{emitC x}"
        | Blade.OrbitFold.CAdd (a, b) ->
            let a' = emitC a
            let b' = emitC b
            fresh $"{a'} + {b'}"
        | Blade.OrbitFold.CFma (w,x,tail) ->
            let a = emitC x
            let b = emitC tail
            fresh $"std::fma({accCpp}({w}LL), {a}, {b})"
        | Blade.OrbitFold.CRep (x, w) ->
            let b = emitC x
            let mutable acc = b
            for dbl in Blade.OrbitFold.repSteps w do
                acc <- fresh (if dbl then $"{acc} + {acc}" else $"{acc} + {b}")
            acc
    let total = emitC (Blade.OrbitFold.contractedTotal (Blade.OrbitFold.cppArithmetic p) p)
    (List.ofSeq combineLines, total)

/// The compact row-class CONSUMER (Blade.Optimize.planCompactRowClasses, B3):
/// the producer's nest stored each packed row's class partials into
/// `parts` (one rank-1 array per accumulator, `n` rows); each class total is
/// their sum in ASCENDING ROW ORDER from +0, then the orbit plan's own
/// class combine and outer seed -- the same multiset, regrouped by
/// rows (licensed, as the orbit pass is), and a function of the data alone.
and genCompactRowCombineCpp (ctx: CodeGenContext) (ind: string) (name: string) (p: Blade.OrbitFold.OrbitPlan) (parts: string list) : string list =
    let accCpp = primTypeToCpp p.AccTy
    let i1 = ind + "    "
    let (combineLines, total) = genOrbitTotalCpp ctx i1 p
    let classes = parts.Length
    let method = Blade.OrbitFold.combineForm (Blade.OrbitFold.cppArithmetic p) p
    recordCodegenDecision "compact-row-classes" "" Blade.Effects.Applied
        [ $"compact row classes ({classes} classes), per-row partials, combined in row order"
          $"`{p.SourceName}`'s packed rows each stored their class partials as they were produced; no second pass over the {p.PoolCells}-cell pool; {method}; bits independent of team size" ]
    recordFoldForm "" $"compact row classes (rank {p.Rank}, {p.ClassCount} classes)"
        $"the orbit-class sums of `{p.SourceName}` (rank {p.Rank}, extent {p.Extent}) taken per packed row behind the producer, combined in row order; {method}; no pass over the pool"
    let ompMarker =
        if Blade.OrbitFold.ompRequested p then
            let phrase = ompSuppressedPhrase "compact row classes: the fold's terms were summed per row inside the producer's nest (its team, when it has one); the row combine is a serial pass over the row partials"
            [ $"{i1}// {phrase}" ]
        else []
    [ yield $"{ind}{accCpp} {name} = {exprToCppCtx ctx p.OuterSeed};"
      yield $"{ind}{{"
      yield $"{i1}// compact row classes: the class partials of each packed row of `{p.SourceName}` were stored as the row was produced; each class sums them in ascending row order, then {method}"
      yield! ompMarker
      for k in 0 .. classes - 1 do
          yield $"{i1}{accCpp} __oa{k} = {accCpp}(0);"
          yield $"{i1}for (size_t __ori = 0; __ori < (size_t){p.Extent}; __ori++) __oa{k} = __oa{k} + {parts[k]}[__ori];"
          yield $"{i1}delete[] {parts[k]};"
      yield! combineLines
      yield $"{i1}{name} = {name} + {total};"
      yield $"{ind}}}" ]

/// THE ORDERED ORBIT SCATTER's C++ (Blade.OrbitFold.planStrict, whose header
/// carries the order proof; the runtime is blade_orbit_scatter.hpp). `f` is
/// rendered ONCE as a lambda of the cell value; each level's fold kernel is
/// the builtin `acc + z` when it is exactly `p0 + p1`, else the callable's
/// own wrapper (so a `where repro` kernel keeps its BLADE_REPRO_FN body);
/// seeds are evaluated once, outer first (they are total and
/// coordinate-free). Every statement is one line with BLOCK comments only:
/// a kernel-body fold's lines may be space-joined. `ompNote`: the census
/// marker when a level asked for threads (never silent).
and genOrbitScatterCpp (ctx: CodeGenContext) (ind: string) (name: string) (gName: string)
                       (sp: Blade.OrbitFold.StrictPlan) (orbitWhy: string option) (ompNote: string option) : string list =
    let s = sp.Shape
    let accCpp = primTypeToCpp s.AccTy
    let elemCpp = primTypeToCpp s.ElemTy
    let n = s.Extent
    let tag = sanitizeCppName name
    let fLambda =
        let c = { ctx with VarNames = Map.add Blade.OrbitFold.readVarId "__sx" ctx.VarNames }
        $"[&]({elemCpp} __sx) -> {accCpp} {{ return {(exprToCppCtx c s.Body)}; }}"
    let kernels =
        s.Levels |> List.mapi (fun k (l: Blade.OrbitFold.OrbitLevel) ->
            if sp.LevelAdd[k] then
                ([ $"auto __sk{k}_{tag} = []({accCpp} __a, {accCpp} __b) -> {accCpp} {{ return __a + __b; }};" ], $"__sk{k}_{tag}")
            else
                genCallableWrapper ctx.VarNames $"{name}__sc{k}" l.Fold)
    let kName k = snd (kernels[k])
    let seed k = exprToCppCtx ctx (s.Levels[k].Seed)
    let g = sp.RowGroup
    let b = sp.ColBlock
    let vadd k = sp.LevelAdd[k] && s.AccTy = ETFloat64 && g % 4 = 0
    let lit (x: bool) = if x then "true" else "false"
    (orbitScatterUsedCell ()).Value <- true
    Blade.OrbitFold.recordScatterTaken name sp orbitWhy
    let i1 = ind + "    "
    let call =
        if s.Rank = 2 then
            $"{name} = blade_scatter::scatter2<{g}, {b}, {lit (vadd 1)}>(__spool_{tag}, (size_t){n}, {accCpp}({seed 1}), {name}, __sf_{tag}, {kName 1}, {kName 0});"
        else
            $"{name} = blade_scatter::scatter3<{g}, {b}, {lit (vadd 2)}, {lit (vadd 1)}>(__spool_{tag}, (size_t){n}, {accCpp}({seed 2}), {accCpp}({seed 1}), {name}, __sf_{tag}, {kName 2}, {kName 1}, {kName 0});"
    [ yield $"{ind}{accCpp} {name} = {seed 0};"
      yield $"{ind}{{"
      yield $"{i1}/* {Blade.OrbitFold.scatterForm sp} (strict: no licence consumed) */"
      match ompNote with
      | Some why -> yield $"{i1}/* {(ompSuppressedPhrase why)} */"
      | None -> ()
      for (code, _) in kernels do
          for line in code do yield i1 + line
      yield $"{i1}auto __sf_{tag} = {fLambda};"
      yield $"{i1}const {elemCpp}* __spool_{tag} = nested_array_utilities::pool_base({gName}.data);"
      yield i1 + call
      yield $"{ind}}}" ]

/// THE ROW-OWNED PULL SCATTER's C++ (round 3, D-P3; blade_orbit_scatter.hpp
/// pull3 / leaf3_pull, whose header carries the ownership proof): the rank-3
/// scatter's leaf chains partitioned by H row over a team of
/// `blade_omp_get_max_threads()` (pull3 clamps it to the extent), a
/// team-completion barrier, then scatter3's own serial middle / outer tail.
/// `f`, the kernels and the seeds are rendered exactly as genOrbitScatterCpp
/// renders them (one lambda of the cell value; `acc + z` for a plain `+`,
/// else the callable's wrapper; seeds once, outer first). `matrix` is the
/// admission's five-party audit; `ompNote` the census marker for a request
/// this form does not spend (an inner level's). Under omp test mode the team
/// is observed ([omp-coverage] region=<name>). Every statement one line with
/// BLOCK comments only, like the scatter's.
and genOrbitPullCpp (ctx: CodeGenContext) (ind: string) (name: string) (gName: string)
                    (sp: Blade.OrbitFold.StrictPlan) (orbitWhy: string option) (ompNote: string option) (matrix: string list) : string list =
    let s = sp.Shape
    let accCpp = primTypeToCpp s.AccTy
    let elemCpp = primTypeToCpp s.ElemTy
    let n = s.Extent
    let tag = sanitizeCppName name
    let fLambda =
        let c = { ctx with VarNames = Map.add Blade.OrbitFold.readVarId "__sx" ctx.VarNames }
        $"[&]({elemCpp} __sx) -> {accCpp} {{ return {(exprToCppCtx c s.Body)}; }}"
    let kernels =
        s.Levels |> List.mapi (fun k (l: Blade.OrbitFold.OrbitLevel) ->
            if sp.LevelAdd[k] then
                ([ $"auto __sk{k}_{tag} = []({accCpp} __a, {accCpp} __b) -> {accCpp} {{ return __a + __b; }};" ], $"__sk{k}_{tag}")
            else
                genCallableWrapper ctx.VarNames $"{name}__sc{k}" l.Fold)
    let kName k = snd (kernels[k])
    let seed k = exprToCppCtx ctx (s.Levels[k].Seed)
    let g = sp.RowGroup
    let b = sp.ColBlock
    let vadd k = sp.LevelAdd[k] && s.AccTy = ETFloat64 && g % 4 = 0
    let lit (x: bool) = if x then "true" else "false"
    (orbitScatterUsedCell ()).Value <- true
    (ompApiUsedCell ()).Value <- true
    Blade.OrbitFold.recordPullTaken name sp orbitWhy matrix
    recordOmpConstruct name "omp parallel num_threads(T) + ascending row claims + team-completion barrier"
        $"row-owned pull scatter (rank 3, extent {n}): the leaf chains' H rows claimed in ascending order by the team, each row's chains on one thread; the middle and outer chains serial after the barrier; the EXECUTED form is chosen at run time -- `row-pull` on an actual team of two or more, `serial-leaf3` on a requested or actual team of one -- and recorded per site with the requested and actual team in the run record's `forms` census (BLADE_RUN_RECORD), which this static record cannot observe"
    let i1 = ind + "    "
    let instrument = ompTestModeEnabled ()
    let maxth = $"__omp_maxth_{tag}"
    let seen = $"__omp_seen_{tag}"
    let team = $"__omp_team_{tag}"
    let observer =
        if instrument then $"[&](int __tn, int __nt) {{ {seen}[__tn] = true; {team}[__tn] = __nt; }}"
        else "blade_scatter::no_observe{}"
    // The EXECUTED form is chosen at run time (the requested and the actual
    // team; blade_orbit_scatter.hpp leaf3_pull) and recorded per site in the
    // runtime form census (the run record's `forms`), under this name.
    let runVar = $"__srun_{tag}"
    let call =
        $"{name} = blade_scatter::pull3<{g}, {b}, {lit (vadd 2)}, {lit (vadd 1)}>(__spool_{tag}, (size_t){n}, {accCpp}({seed 2}), {accCpp}({seed 1}), {name}, __sf_{tag}, {kName 2}, {kName 1}, {kName 0}, blade_omp_get_max_threads(), {observer}, \"{tag}\", &{runVar});"
    [ yield $"{ind}{accCpp} {name} = {seed 0};"
      yield $"{ind}{{"
      yield $"{i1}/* {Blade.OrbitFold.pullForm sp} (strict: no licence consumed) */"
      match ompNote with
      | Some why -> yield $"{i1}/* {(ompSuppressedPhrase why)} */"
      | None -> ()
      for (code, _) in kernels do
          for line in code do yield i1 + line
      yield $"{i1}auto __sf_{tag} = {fLambda};"
      yield $"{i1}const {elemCpp}* __spool_{tag} = nested_array_utilities::pool_base({gName}.data);"
      if instrument then
          yield $"{i1}/* [omp-coverage] thread observation (test mode) */ int {maxth} = blade_omp_get_max_threads(); bool* {seen} = new bool[{maxth} > 0 ? {maxth} : 1](); int* {team} = new int[{maxth} > 0 ? {maxth} : 1]();"
      yield $"{i1}blade_scatter::PullRun {runVar};"
      yield i1 + call
      if instrument then
          yield $"{i1}{{ int __omp_distinct = 0; int __omp_teamsz = 0; for (int __t = 0; __t < {maxth}; __t++) {{ if ({seen}[__t]) __omp_distinct++; if ({team}[__t] > __omp_teamsz) __omp_teamsz = {team}[__t]; }} std::cout << \"[omp-coverage] region={tag} teamsz=\" << __omp_teamsz << \" distinct=\" << __omp_distinct << \" maxth=\" << {maxth} << \" form=\" << {runVar}.form << \" requested=\" << {runVar}.requested << \" actual=\" << {runVar}.actual << std::endl; delete[] {seen}; delete[] {team}; }}"
      yield $"{ind}}}" ]

/// THE ROW ORBIT ACTION's C++ (round 3, D-P2 / gap G73; Blade.OrbitFold's
/// action header carries the role-term rule and the order proof, the runtime
/// is blade_orbit_scatter.hpp action2 / tri_action). Called for a `|> compute`
/// map binding before the ordinary apply emitter: Some lines when the action
/// is taken (the binding's own rank-1 pool allocated and filled by one pass
/// over the stored SymIdx<2, n> pool), None otherwise (a recognised action
/// that declines leaves its record). `f` is ONE lambda of (cell value, own,
/// partner) binding each weight's own / partner value from its stored pool;
/// the fold kernel is `acc + z` when it is exactly `p0 + p1`, else the
/// callable's wrapper (a `where repro` kernel keeps its BLADE_REPRO_FN body);
/// the seed is evaluated once (total, coordinate-free). Every statement is one
/// line with BLOCK comments only.
/// A callable resolver that reads every READ HELPER call of the body back as the
/// subscript it stands for (`__bfr(i, j)` -> `d(i, j)`, CodeGenState.readHelperMaps),
/// setting `hit` when it did. Since decision 6 a kernel's cell read of a deferred
/// map is such a call, so a recogniser of compact walks and orbit forms no longer
/// sees the array it reads and would leave the fold with no record; asked again
/// through this resolver it recognises the walk and DECLINES with its true reason
/// (the map is deferred). A form recognised only this way is taken in one case: the orbit-class fold over the map's
/// private-memo slot (memoWalkSource).
and resolveThroughReadHelpers (hit: bool ref) (e: IRExpr) : IRCallable option =
    let helpers = readHelperMaps ()
    Blade.OrbitFold.readBackHelpers (fun h -> Map.tryFind h helpers) hit resolveCallable e


and tryGenOrbitActionCpp (ctx: CodeGenContext) (binding: IRBinding) (info: ApplyInfo) : string list option =
    let ind = indentStr ctx
    let name = bindingCppName binding
    // WALKER: spine -- follows a deferred-alias chain for OrbitFold.recogniseAction; default = the node, safe because recogniseAction answers ActionNotAction and the ordinary apply emitter runs
    let rec resolveDeferred e =
        match e with
        | IRVar (id, _) ->
            (match Map.tryFind id ctx.DeferredComputations with
             | Some d -> resolveDeferred d
             | None -> e)
        | _ -> e
    let sourceName id = Map.tryFind id ctx.VarNames |> Option.defaultValue (localVarName id)
    // A cell read of a deferred map inside the kernel is a READ HELPER call since
    // decision 6 (Lowering's `__bfr`, perhaps rewritten to the kernel at the cell:
    // CodeGen.rewriteOneCellReads), so the recogniser no longer sees the weight or
    // the compact array it reads and would leave the fold with no record. It is
    // asked again with each helper call read back as the subscript it stands for:
    // a recognised action then declines with its true reason (the map is deferred:
    // no stored pool / weight in scope) and is never taken through a helper.
    let throughHelper = ref false
    let recognised =
        match Blade.OrbitFold.recogniseAction resolveDeferred resolveCallable sourceName info with
        | Blade.OrbitFold.ActionNotAction when not (readHelperMaps ()).IsEmpty ->
            Blade.OrbitFold.recogniseAction resolveDeferred (resolveThroughReadHelpers throughHelper) sourceName info
        | r -> r
    match recognised with
    | Blade.OrbitFold.ActionNotAction -> None
    | Blade.OrbitFold.ActionDeclined why ->
        Blade.OrbitFold.recordActionDeclined name why
        None
    | Blade.OrbitFold.ActionTaken p ->
    let s = p.Shape
    let decline (why: string) =
        Blade.OrbitFold.recordActionDeclined name why
        None
    let outOk =
        match IR.stripUnits binding.Type with
        | ArrayElem at when not at.IsVirtual && isFreeableDenseArrayType at ->
            (match at.IndexTypes, Blade.IRTotality.scalarElem at.ElemType with
             | [ ix ], Some et -> ix.Rank = 1 && ix.Symmetry = SymNone && tryEvalIntIR ix.Extent = Some s.Extent && et = s.AccTy
             | _ -> false)
        | _ -> false
    let reqs = Blade.OrbitFold.actionThreadRequests p
    let isDeferred (id: IRId) = ctx.DeferredComputations.ContainsKey id
    let inScope (id: IRId) = ctx.VarNames.ContainsKey id && not (isDeferred id)
    if not outOk then decline "the output is not a dense rank-1 array of the fold's accumulator type over the pool's index"
    elif (Blade.Optimize.HotRowTable.tryProducer binding.Id).IsSome || (Blade.Optimize.CompactRowTable.tryProducer binding.Id).IsSome
         || (Blade.Optimize.EpilogueLegTable.tryProducer binding.Id).IsSome then
        decline "another schedule (a hot-row fold, a cell epilogue, compact row classes or producer-input legs) owns this producer"
    elif not reqs.IsEmpty && ompThreadEmissionEnabled () then
        decline $"""a thread request on {String.concat ", " reqs}: this build emits threads and v1's action is serial -- the row walk keeps the request (each row's chain on one thread)"""
    elif isDeferred s.SourceId then decline "the compact array is a deferred computation (no stored pool; P1-style fusion is v2)"
    elif not (ctx.VarNames.ContainsKey s.SourceId) then decline "the compact array has no materialized pool in scope"
    elif s.Weights |> List.exists (fun w -> not (inScope w.ArrayId)) then
        decline "a weight is not a stored array in scope at the action (a deferred weight would run its initializer inside the action)"
    elif p.FreeIds |> Seq.exists (fun id -> not (inScope id)) then
        decline "a free scalar of the cell term, the fold kernel or the seed is not a materialized binding in scope at the action (capture dominance)"
    // recognised only with the read helpers read back: the kernel reads a deferred
    // map privately, never a stored pool or weight here (the orbit forms over a
    // deferred source are the owner's open decision)
    elif throughHelper.Value then
        decline "a weight or the compact array is a deferred map the kernel reads privately through a read helper, not a stored array in scope at the action"
    else
    match Blade.OrbitFold.orbitActionAdmissible ctx.DeferredComputations binding.Id p with
    | Error why -> decline why
    | Ok matrix ->
    let accCpp = primTypeToCpp s.AccTy
    let elemCpp = primTypeToCpp s.ElemTy
    let n = s.Extent
    let tag = sanitizeCppName name
    let names =
        s.Weights |> List.fold (fun (m: Map<IRId, string>) (w: Blade.OrbitFold.ActionWeight) ->
            m |> Map.add (Blade.OrbitFold.actionOwnId w.Index) $"__aw{w.Index}o_{tag}"
              |> Map.add (Blade.OrbitFold.actionPartnerId w.Index) $"__aw{w.Index}p_{tag}") (Map.add Blade.OrbitFold.readVarId "__sx" ctx.VarNames)
    let weightBinds =
        s.Weights |> List.collect (fun w ->
            let wCpp = primTypeToCpp w.ElemTy
            let arr = ctx.VarNames[w.ArrayId]
            [ if w.Own then yield $"const {wCpp} __aw{w.Index}o_{tag} = {arr}[__so];"
              if w.Partner then yield $"const {wCpp} __aw{w.Index}p_{tag} = {arr}[__sp];" ])
        |> String.concat " "
    let fLambda =
        let c = { ctx with VarNames = names }
        $"[&]({elemCpp} __sx, [[maybe_unused]] size_t __so, [[maybe_unused]] size_t __sp) -> {accCpp} {{ {weightBinds} return {(exprToCppCtx c s.Body)}; }}"
    let (kCode, kName) =
        if p.LevelAdd then
            ([ $"auto __ak_{tag} = []({accCpp} __a, {accCpp} __b) -> {accCpp} {{ return __a + __b; }};" ], $"__ak_{tag}")
        else genCallableWrapper ctx.VarNames $"{name}__ac" s.Level.Fold
    let seed = exprToCppCtx ctx s.Level.Seed
    let g = p.RowGroup
    let b = p.ColBlock
    let vadd = p.LevelAdd && s.AccTy = ETFloat64 && g % 4 = 0
    let ompNote =
        if reqs.IsEmpty then None
        else Some $"""[omp] requested but emitted serial: {ompThreadsSuppressedReason ()} -- v1's action is serial (requested at: {String.concat ", " reqs})"""
    (orbitScatterUsedCell ()).Value <- true
    Blade.OrbitFold.recordActionTaken name p matrix ompNote
    registerPoolAlloc AllocDense accCpp 1 "nullptr" (name + "_extents") name None
    let i1 = ind + "    "
    Some
        [ yield $"{ind}static constexpr const size_t {name}_extents[1] = {{ {n} }};"
          yield arrayAlloc { Ind = ind; Elem = accCpp; Rank = 1; Name = name; Symm = "nullptr"; Strict = None; Extents = name + "_extents" }
          yield $"{ind}{{"
          yield $"{i1}/* {Blade.OrbitFold.actionForm p} (strict: no licence consumed) */"
          if not reqs.IsEmpty then
              yield $"{i1}/* {(ompSuppressedPhrase (ompThreadsSuppressedReason ()))} */"
          for line in kCode do yield i1 + line
          yield $"{i1}auto __af_{tag} = {fLambda};"
          yield $"{i1}const {elemCpp}* __apool_{tag} = nested_array_utilities::pool_base({ctx.VarNames[s.SourceId]}.data);"
          let vaddLit = if vadd then "true" else "false"
          yield $"{i1}blade_scatter::action2<{g}, {b}, {vaddLit}>(__apool_{tag}, (size_t){n}, {accCpp}({seed}), nested_array_utilities::pool_base({name}.data), __af_{tag}, {kName});"
          yield $"{ind}}}" ]

and genReduceComputeBindingCore (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) (compExpr: IRExpr) (kernelExpr: IRExpr) (seedExpr: IRExpr) : string list * CodeGenContext =
    // THE JOIN ENCODING (IR.fs, IRReduceCompute): tuple kernel + tuple seed =
    // one fold per leg. Routed to its own emitter, because everything below
    // this line assumes ONE fold callable shared by every leaf.
    // THE CHAIN OF ATTEMPTS, in the order the forms are tried: the join encodings, then (after the
    // walk planners, whose census records keep their order) the compact-row combine, the orbit-class
    // fold, and the fold nest over the deferred computation's leaves, the fall-through.
    match tryReduceJoinEncoding ctx binding builder compExpr kernelExpr seedExpr with
    | ValueSome r -> r
    | ValueNone ->
    let ind = indentStr ctx
    let name = bindingCppName binding
    // The fused reduction terminal: reduce(deferred, op[, init]). Fold every
    // cell of a deferred computation -- a single unforced apply, or an <&!>
    // fusion tree of them -- into scalar accumulator(s) through the fold
    // kernel's wrapper, WITHOUT materializing any output array. One loop
    // nest total; a fusion tree gets one accumulator per leaf and packs a
    // flat tuple (mirroring genFusionTree's make_tuple convention, so tuple
    // destructuring projects with flat get<i> indices).
    // WALKER: spine -- follows a deferred-alias chain for the orbit planners; default = the node, safe because they answer NotOrbit / StrictNotWalk and genReduceComputeNest runs or refuses
    let rec resolveDeferred e =
        match e with
        | IRVar (id, _) ->
            (match Map.tryFind id ctx.DeferredComputations with
             | Some d -> resolveDeferred d
             | None -> e)
        | _ -> e
    let sourceName id = Map.tryFind id ctx.VarNames |> Option.defaultValue (localVarName id)
    let projection =
        match Blade.OrbitProjection.recognise (not (Blade.LinAlgPatterns.reproScopeActive ())) resolveCallable sourceName (resolveDeferred compExpr) kernelExpr seedExpr with
        | Some (Ok plan) when ctx.VarNames.ContainsKey plan.Fold.SourceId &&
                               not (ctx.DeferredComputations.ContainsKey plan.Fold.SourceId) -> Some plan
        | None -> None
        | result ->
            let why =
                match result with
                | Some (Error reason) -> reason
                | _ -> "the array is not stored in scope"
            recordCodegenDecision "fold-form" name (Blade.Effects.Declined $"orbit cardinality: {why}")
                [ "fold form: logical range retained" ]
            None
    match projection with
    | Some plan -> genProjectionCpp ctx ind name plan, addVarName binding.Id name ctx
    | None ->
    // A waiting map the private memo serves HAS a pool: its slot. The orbit-class fold sees the map as stored there and
    // is emitted behind the slot's fill; every other form keeps the context as it was (the ordered scatter over such a
    // source is gap G373).
    let ctxWalk, slotSource, slotFill = memoWalkSource ctx builder resolveDeferred compExpr kernelExpr seedExpr
    let orbitPlan, orbitWhy = planReduceOrbitFold ctxWalk slotSource name resolveDeferred compExpr kernelExpr seedExpr
    let scatterPlan = planReduceOrbitScatter ctx name resolveDeferred compExpr kernelExpr seedExpr orbitWhy
    recordReduceActionWalk ctx name resolveDeferred compExpr kernelExpr seedExpr scatterPlan orbitWhy
    let compactRows = consumeCompactRowParts binding orbitPlan
    match orbitPlan, compactRows with
    | Some (p, _), Some parts ->
        (genCompactRowCombineCpp ctx ind name p parts, addVarName binding.Id name ctx)
    | _ ->
    match orbitPlan with
    | Some (p, gName) ->
        // (`blade plan` names the map, and says which pool of it the pass walks)
        let p =
            match memoSlotOf p.SourceId with
            | Some slot when slotSource = Some p.SourceId -> { p with SourceName = $"{slot.Plan.MapName}, its private-memo slot" }
            | _ -> p
        Blade.OrbitFold.recordTaken name p
        (slotFill () @ genOrbitFoldCpp ctxWalk ind name gName p, addVarName binding.Id name ctx)
    | None ->
    genReduceComputeNest ctx binding builder ind name resolveDeferred compExpr kernelExpr seedExpr orbitWhy scatterPlan

/// The array a logical walk reads, when it is a deferred map whose compact private-memo slot the orbit-class fold may
/// walk (OrbitFold.slotServesWalk): `ctx` with the map stored under the slot's name, the map, and the lines that fill the
/// slot (none for an eager one). Otherwise `ctx`, None and no lines.
and private memoWalkSource (ctx: CodeGenContext) (builder: IRBuilder) (resolveDeferred: IRExpr -> IRExpr) (compExpr: IRExpr) (kernelExpr: IRExpr) (seedExpr: IRExpr) : CodeGenContext * IRId option * (unit -> string list) =
    let stays = (ctx, None, fun () -> [])
    if (memoSlots ()).IsEmpty then stays else
    let sourceName id = Map.tryFind id ctx.VarNames |> Option.defaultValue (localVarName id)
    match Blade.OrbitFold.recogniseWalk resolveDeferred (resolveThroughReadHelpers (ref false)) sourceName compExpr kernelExpr seedExpr with
    | Blade.OrbitFold.Walk shape when ctx.DeferredComputations.ContainsKey shape.SourceId ->
        let helpers = readHelperMaps ()
        let kernels = lazy (Blade.OrbitFold.walkKernels resolveDeferred resolveCallable compExpr)
        (match memoSlotOf shape.SourceId with
         | Some slot when slot.Compact
                          && not ((emission ()).Tables.MemoFilling.Value.Contains slot.Plan.MapId)
                          && Blade.OrbitFold.slotServesWalk slot.Eager (fun h -> Map.tryFind h helpers) (fun c -> slot.Eager || slot.Served.Contains c) (kernels.Force()) shape.Body ->
             let stored = addVarName shape.SourceId slot.Slot { ctx with DeferredComputations = Map.remove shape.SourceId ctx.DeferredComputations }
             let fill () =
                 [ $"{indentStr ctx}// private-memo v1: the fold walks the slot of `{slot.Plan.MapName}`" ]
                 @ (if slot.Eager then [] else memoFillLines ctx builder slot shape.SourceId)
             (stored, Some shape.SourceId, fill)
         | _ -> stays)
    | _ -> stays

/// The first attempt of genReduceComputeBindingCore: the join encodings, one fold per leg.
// WALKER: spine -- recognises tuple kernel + tuple / let-wrapped tuple seed; default ValueNone = "not a join", safe because genReduceComputeBindingCore's later attempts refuse a tuple kernel (coded)
and private tryReduceJoinEncoding (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) (compExpr: IRExpr) (kernelExpr: IRExpr) (seedExpr: IRExpr) : (string list * CodeGenContext) voption =
    match kernelExpr, seedExpr with
    | IRTuple kernels, IRTuple seeds when kernels.Length = seeds.Length && kernels.Length >= 2 ->
        ValueSome (genReduceJoinCore ctx binding builder compExpr kernels seeds)
    // A LIFTED SEED PACK (gap G274): a leg seed that is a block
    // (`reduce(p, (+), { x(0) = 10.0; Float64(0) })`) is lifted by IRLift into
    // a let chain AROUND the seed tuple, so the pack is no longer an IRTuple
    // and the join encoding used to be missed (the shared-fold core then saw a
    // tuple kernel: an internal-looking BL7004). The chain is evaluated ONCE,
    // here -- after the capture prelude and the operand / seed-read forces, the
    // interpreter's order (its seed is forced lazily after the prelude) --
    // into one local, and each leg's seed is its projection.
    | IRTuple kernels, (IRLet _ as seedLet) when (match joinSeedsOf seedLet with Some ss -> ss.Length = kernels.Length && kernels.Length >= 2 | None -> false) ->
        let ind = indentStr ctx
        let packId = builder.FreshId()
        let packTy = inferExprType seedLet
        let packName = avoidUserSpelled $"{bindingCppName binding}__seeds"
        let packLine = $"{ind}const auto {packName} = {exprToCppCtx ctx seedLet};"
        let ctxP = addVarName packId packName ctx
        let seeds = kernels |> List.mapi (fun i _ -> IRTupleProj (IRVar (packId, packTy), i, false))
        let (code, ctxOut) = genReduceJoinCore ctxP binding builder compExpr kernels seeds
        ValueSome (packLine :: code, { ctxOut with VarNames = Map.remove packId ctxOut.VarNames })
    | _ -> ValueNone

// THE ORBIT-CLASS FOLD (Blade.OrbitFold; bench M4): a licensed logical
// walk over a compact array's cells becomes one pass over its pool with
// orbit-class accumulators. A recognised walk the fold declines leaves a
// census line and falls through to the ordinary nest below.
// `orbitWhy`: the orbit fold's decline reason when this IS a logical walk
// over a compact array it turned away (BLADE_FP_REPRO=1, BLADE_ORBIT_FOLD=0,
// ...) -- the G35 row-slot record below names it, because what that form
// threads is then the logical walk's own rows.
// `slotSource`: the waiting map `ctx` holds stored in its private-memo slot (memoWalkSource).
and private planReduceOrbitFold (ctx: CodeGenContext) (slotSource: IRId option) (name: string) (resolveDeferred: IRExpr -> IRExpr) (compExpr: IRExpr) (kernelExpr: IRExpr) (seedExpr: IRExpr) : (Blade.OrbitFold.OrbitPlan * string) option * string option =
    let sourceName id = Map.tryFind id ctx.VarNames |> Option.defaultValue (localVarName id)
    // a walk whose reads are read-helper calls is recognised through them, and
    // taken only over a private-memo slot (resolveThroughReadHelpers)
    let throughHelper = ref false
    let recognised =
        match Blade.OrbitFold.recognise resolveDeferred resolveCallable sourceName compExpr kernelExpr seedExpr with
        | Blade.OrbitFold.NotOrbit when not (readHelperMaps ()).IsEmpty ->
            Blade.OrbitFold.recognise resolveDeferred (resolveThroughReadHelpers throughHelper) sourceName compExpr kernelExpr seedExpr
        | r -> r
    match recognised with
    | Blade.OrbitFold.Orbit p ->
        if ctx.DeferredComputations.ContainsKey p.SourceId then
            let why = "the compact array is a deferred computation (no pool to walk)"
            Blade.OrbitFold.recordDeclined name why
            None, Some why
        elif throughHelper.Value && slotSource <> Some p.SourceId then
            let why = "the walk reads a deferred map privately through a read helper (no stored pool or array in scope)"
            Blade.OrbitFold.recordDeclined name why
            None, Some why
        else
            match Map.tryFind p.SourceId ctx.VarNames with
            | Some gName -> Some (p, gName), None
            | None ->
                let why = "the compact array has no materialized pool in scope"
                Blade.OrbitFold.recordDeclined name why
                None, Some why
    | Blade.OrbitFold.Declined why ->
        Blade.OrbitFold.recordDeclined name why
        None, Some why
    | Blade.OrbitFold.NotOrbit -> None, None

// THE ORDERED ORBIT SCATTER (Blade.OrbitFold.planStrict): the same walk in
// a build where every level is strict -- one pass over the pool, every
// chain fed its source sequence. Planned only where the orbit-class fold
// DECLINED the walk (its licensed form wins when it applies; BLADE_ORBIT_FOLD=0
// declines only that form, so the scatter still serves a repro build).
// Taken below, after the G35 row-slot decision: an admitted scatter wins
// over an admitted row-slot form (round 3, W2-0a; BLADE_FOLD_ROW_SLOTS=prefer
// gives the round-2 order, the row slots first): `(plan, pool name)`.
and private planReduceOrbitScatter (ctx: CodeGenContext) (name: string) (resolveDeferred: IRExpr -> IRExpr) (compExpr: IRExpr) (kernelExpr: IRExpr) (seedExpr: IRExpr) (orbitWhy: string option) : (Blade.OrbitFold.StrictPlan * string) option =
    match orbitWhy with
    | None -> None
    | Some _ ->
        let sourceName id = Map.tryFind id ctx.VarNames |> Option.defaultValue (localVarName id)
        let throughHelper = ref false
        let recognised =
            match Blade.OrbitFold.recogniseStrict resolveDeferred resolveCallable sourceName compExpr kernelExpr seedExpr with
            | Blade.OrbitFold.StrictNotWalk when not (readHelperMaps ()).IsEmpty ->
                Blade.OrbitFold.recogniseStrict resolveDeferred (resolveThroughReadHelpers throughHelper) sourceName compExpr kernelExpr seedExpr
            | r -> r
        match recognised with
        | Blade.OrbitFold.StrictNotWalk -> None
        | Blade.OrbitFold.StrictDeclined why ->
            Blade.OrbitFold.recordScatterDeclined name why
            None
        | Blade.OrbitFold.StrictScatter sp ->
            let src = sp.Shape.SourceId
            let undominated =
                sp.FreeIds |> Seq.tryFind (fun id -> not (ctx.VarNames.ContainsKey id) || ctx.DeferredComputations.ContainsKey id)
            if ctx.DeferredComputations.ContainsKey src then
                Blade.OrbitFold.recordScatterDeclined name "the compact array is a deferred computation (no pool to walk)"
                None
            elif not (ctx.VarNames.ContainsKey src) then
                Blade.OrbitFold.recordScatterDeclined name "the compact array has no materialized pool in scope"
                None
            elif undominated.IsSome then
                Blade.OrbitFold.recordScatterDeclined name
                    "a free scalar of the cell function, a fold kernel or a seed is not a materialized binding in scope at the fold (capture dominance)"
                None
            elif throughHelper.Value then
                Blade.OrbitFold.recordScatterDeclined name "the walk reads a deferred map privately through a read helper (no stored pool or array in scope)"
                None
            else Some (sp, ctx.VarNames[src])

// THE ROW ORBIT ACTION's walk form (round 3, D-P2): a walk that FOLDS
// weighted rows over a SymIdx<2, n> pool is recognised and declined in v1
// (a mixed licence nest first; Blade.OrbitFold.recogniseActionWalk).
and private recordReduceActionWalk (ctx: CodeGenContext) (name: string) (resolveDeferred: IRExpr -> IRExpr) (compExpr: IRExpr) (kernelExpr: IRExpr) (seedExpr: IRExpr) (scatterPlan: (Blade.OrbitFold.StrictPlan * string) option) (orbitWhy: string option) : unit =
    (match scatterPlan, orbitWhy with
     | None, Some _ ->
         let sourceName id = Map.tryFind id ctx.VarNames |> Option.defaultValue (localVarName id)
         let recognised =
             match Blade.OrbitFold.recogniseActionWalk resolveDeferred resolveCallable sourceName compExpr kernelExpr seedExpr with
             | None when not (readHelperMaps ()).IsEmpty ->
                 Blade.OrbitFold.recogniseActionWalk resolveDeferred (resolveThroughReadHelpers (ref false)) sourceName compExpr kernelExpr seedExpr
             | r -> r
         match recognised with
         | Some why -> Blade.OrbitFold.recordActionDeclined name why
         | None -> ()
     | _ -> ())

// Compact row classes (Blade.Optimize.planCompactRowClasses): when the
// producer's nest stored each packed row's class partials (it published
// their arrays), the orbit pass becomes the row combine. A producer that
// placed nothing leaves the orbit pass as it was.
and private consumeCompactRowParts (binding: IRBinding) (orbitPlan: (Blade.OrbitFold.OrbitPlan * string) option) : string list option =
    match Blade.Optimize.CompactRowTable.tryConsumer binding.Id, orbitPlan with
    | Some plan, Some (p, _) when p.SourceId = plan.ProducerId ->
        (match plan.EmittedCpp.Value with
         | Some parts when parts.Length = p.AccCount -> Some parts
         | _ ->
             if not plan.DeclinedCpp.Value then
                 recordCodegenDecision "compact-row-classes" "" (Blade.Effects.Declined "the producer's nest did not place the per-row epilogue (a tile, dispatched or non-plain nest form)") [ $"orbit fold of `{plan.ProducerName}`" ]
             None)
    | _ -> None

/// A licensed fold whose length only the run knows (G430): the threaded form from the cutoff on, the serial
/// licensed form below it, around ONE accumulator. Both renderings declare and seed it in one line; it is declared
/// above the test instead. A rendering with another shape keeps the threaded form alone.
and private foldByLength (ind: string) (name: string) (elemStr: string) (test: string) (threaded: string list) (serial: unit -> string list) : string list =
    let decl = $"{ind}{elemStr} {name} = "
    let seeded (lines: string list) =
        match lines |> List.filter (fun l -> l.StartsWith(decl, System.StringComparison.Ordinal)) with
        | [ _ ] -> Some (lines |> List.map (fun l -> if l.StartsWith(decl, System.StringComparison.Ordinal) then $"{ind}{name} = " + l.Substring decl.Length else l))
        | _ -> None
    match seeded threaded with
    | None -> threaded
    | Some long ->
        match seeded (serial ()) with
        | None -> threaded
        | Some short ->
            let shift = List.map (fun (l: string) -> if l = "" then l else "    " + l)
            [ $"{ind}{elemStr} {name};"
              $"{ind}if ({test}) {{ /* long enough for a thread team (BLADE_OMP_MIN_LENGTH) */" ]
            @ shift long
            @ [ $"{ind}}} else {{" ]
            @ shift short
            @ [ $"{ind}}}" ]

/// The last attempt of genReduceComputeBindingCore: the fold nest over the deferred computation's leaves
/// (one leaf: genReduceComputeSingleLeaf; a fused tree: genReduceComputeFusedTree).
and private genReduceComputeNest (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) (ind: string) (name: string) (resolveDeferred: IRExpr -> IRExpr) (compExpr: IRExpr) (kernelExpr: IRExpr) (seedExpr: IRExpr) (orbitWhy: string option) (scatterPlan: (Blade.OrbitFold.StrictPlan * string) option) : string list * CodeGenContext =
    // WALKER: spine -- leaves of a fusion tree through deferred names; default [other] = "a leaf", safe because genReduceComputeNest refuses unless every leaf is an IRApplyCombinator
    let rec collectLeaves e =
        match resolveDeferred e with
        | IRFusion (l, r) -> collectLeaves l @ collectLeaves r
        | other -> [other]
    let leaves = collectLeaves compExpr
    let infos = leaves |> List.choose (function IRApplyCombinator i -> Some i | _ -> None)
    let ctx' = addVarName binding.Id name ctx
    if infos.IsEmpty || infos.Length <> leaves.Length then
        (codegenError ctx ind "reduce over a deferred computation requires unforced method_for/object_for applications at every leaf (typechecker or IR bug if not)", ctx')
    else
        // The fold bypasses genApplyCombinator's special input paths
        // (ragged peel, grouped, compound, CUDA) -- reject what they handle.
        //
        // EXCEPT a closed-form enumerable domain (`range<R>` over a static
        // struct whose conjuncts are linear, docs/plans/structural/06): its
        // level renders as an affine nest that needs no driver index at all
        // (genDomainLoopHeader), so the fold streams the solutions with no
        // array and no key table. A TABLE-enumerated domain (class B) and a
        // SparseIdx range still need the `_cidx` key index this path never
        // builds; they keep the refusal, worded for what they are.
        let operandPairs (info: ApplyInfo) =
            info.ArrayTypes |> List.mapi (fun i at -> (List.tryItem i info.Arrays, at))
        let isClosedFormDomainOperand (arr: IRExpr option) =
            match arr with
            | Some (IRRange ([ ix ], _)) ->
                (match ix.Extent with IRSparseKeys (SkDomain _) -> true | _ -> false)
            | _ -> false
        let unsupportedInput =
            infos |> List.exists (fun info ->
                operandPairs info |> List.exists (fun (arr, at) ->
                    at.IndexTypes |> List.exists (fun ix ->
                        isRaggedFamilyKind ix.IxKind || ix.IxKind = IxKDepInner
                        || ix.IxKind = IxKGroupOuter || ix.IxKind = IxKCompound
                        // a sparse range's driver index is declared by
                        // genApplyCombinator only; this path never builds one
                        || (ix.IxKind = IxKSparse && not (isClosedFormDomainOperand arr)))))
        let sparseInput =
            infos |> List.exists (fun info ->
                operandPairs info |> List.exists (fun (arr, at) ->
                    not (isClosedFormDomainOperand arr)
                    && at.IndexTypes |> List.exists (fun ix -> ix.IxKind = IxKSparse)))
        // Census for `blade plan`: which enumeration each domain leaf took.
        for info in infos do
            for (arr, _) in operandPairs info do
                match arr with
                | Some (IRRange ([ ix ], _)) ->
                    (match ix.Extent with
                     | IRSparseKeys (SkDomain plan) ->
                         // Which order the fold walks -- the arm below reads the
                         // SAME decision (domainFoldOrder), as does the LLVM lane.
                         let order =
                             if infos.Length <> 1 then DomainLexOrder "a fused join of several folds shares one lexicographic nest"
                             else
                                 domainFoldOrder (resolveCallable kernelExpr)
                                     (resolveCallable info.Kernel |> Option.map _.Body) plan
                         recordDomainEnum name plan.Name true
                             $"closed-form affine nest ({plan.Levels.Length} level(s): {domainPlanSummary plan}), {plan.Card} cell(s)"
                             $"consumer: streamed fold (no array, no key table); {(domainFoldOrderText plan order)}"
                     | IRSparseKeys (SkStatic entries) ->
                         recordDomainEnum name "(table)" false
                             $"table-enumerated domain or SparseIdx range ({entries.Length} baked key(s)): its conjuncts are not linear inequalities, so there is no closed-form nest to stream"
                             "consumer: fold (refused -- force the map with |> compute)"
                     | _ -> ())
                | _ -> ()
        if unsupportedInput && sparseInput then
            (codegenError ctx ind "reduce over a deferred computation is not streamed over a table-enumerated domain or a SparseIdx range: only a static struct whose conjuncts are all LINEAR inequalities on its fields (`i - j <= w`, `abs(i - j) <= w`, `i < j`, `i + j <= n`, `m1 + m2 == m_out`) enumerates in closed form -- bind the map with |> compute and reduce the array", ctx')
        elif unsupportedInput then
            (codegenError ctx ind "reduce over a deferred computation is not supported for ragged/grouped/compound inputs yet -- bind the map with |> compute and reduce the array", ctx')
        else
            match resolveCallable kernelExpr with
            | Some callable when callable.Params.Length = 2 ->
                let (wrapperCode, wname) = genCallableWrapper ctx.VarNames name callable
                let wrapperLines = wrapperCode |> List.map (fun s -> ind + s)
                // Accumulator C++ type: the fold callable's return type (the
                // checker unified it with every leaf's element type).
                let elemStr =
                    match callable.RetType with
                    | IRTScalar et -> primTypeToCpp et
                    | t -> irTypeToCpp t
                let seedStr = exprToCppCtx ctx seedExpr
                let arrayNamesOf (info: ApplyInfo) =
                    info.Arrays |> List.mapi (fun i arr ->
                        match arr with
                        | IRVar (id, _) -> Map.tryFind id ctx.VarNames |> Option.defaultValue ($"arr{i}")
                        | IRRange _ -> reduceRangeName i arr
                        | IRVirtualReverse _ -> $"__rev{i}"
                        | _ -> $"arr{i}")
                let foldCg (info: ApplyInfo) (accName: string) =
                    // S2 routing, same rule as the single-kernel site.
                    let cg =
                        routeKernelBodyThroughCall info (buildLoopNestCodeGen info (arrayNamesOf info) accName builder)
                    // G41: a WRITING fold kernel is never reorder-licensed
                    // (foldReorderLicensed), so no Path B plan is made; the
                    // nest's marker names that, not the generic reason.
                    let writes =
                        if callableMayWrite callable then
                            Some "the fold kernel writes a captured binding; a map licence does not make the fold race-safe (its applications are ordered side effects)"
                        else None
                    { cg with OutputType = callable.RetType; FoldWrapper = Some wname; FoldOmpDecline = writes }
                match infos with
                | [single] ->
                    let lines, after = genReduceComputeSingleLeaf ctx binding ind name ctx' compExpr seedExpr orbitWhy scatterPlan callable wrapperLines wname elemStr seedStr foldCg single
                    // (a fold over a halo map walks windows as the stored map does, under the same length test)
                    (applyHaloExtentGuard ctx ctx ind single [] @ lines, after)
                | _ :: _ ->
                    genReduceComputeFusedTree ctx ind name ctx' callable wrapperLines wname elemStr seedStr seedExpr foldCg infos
                | [] ->
                    (codegenError ctx ind "reduce over a deferred computation: no leaves (unreachable)", ctx')
            | _ ->
                (codegenError ctx ind "reduce over a deferred computation: fold kernel must resolve to a binary callable (typechecker or IR bug if not)", ctx')

/// One leaf of genReduceComputeNest, its forms tried in order: the row-owned pull scatter, the ordered
/// orbit scatter, the L1 BLAS dot, and the fold nest (whose lane forms genReduceLaneLines tries).
and private genReduceComputeSingleLeaf (ctx: CodeGenContext) (binding: IRBinding) (ind: string) (name: string) (ctx': CodeGenContext) (compExpr: IRExpr) (seedExpr: IRExpr) (orbitWhy: string option) (scatterPlan: (Blade.OrbitFold.StrictPlan * string) option) (callable: IRCallable) (wrapperLines: string list) (wname: string) (elemStr: string) (seedStr: string) (foldCg: ApplyInfo -> string -> LoopNestCodeGen) (single: ApplyInfo) : string list * CodeGenContext =
    let cg0 = foldCg single name
    // Path B: a comm-licensed fold kernel that asked for omp gets
    // the outermost level chunked across an explicit team. This
    // covers exactly the single-leaf case; the fused tree below
    // (one accumulator per leaf) stays serial.
    //
    // The outermost binding must be RECTANGULAR -- no bound
    // dependencies, no strict offset -- so [0, extent) really is
    // the chunked range. Inner levels may be anything, including
    // triangular: each thread runs the full inner nest for the
    // outer indices it owns, exactly as the serial nest would.
    //
    // `ompThreadEmissionEnabled` is DELIBERATELY NOT consulted
    // here. The knob suppresses this plan at its CONSUMER
    // (`genLoopNestStreamed`, which is where the team would be
    // opened), not at this producer, because `FoldChunk.IsSome`
    // is also read as a FACT by the dispatch patterns
    // (`LinAlgPatterns` L1/L2/L3 decline on it) and by the flat
    // elementwise fast path. Clearing it here would make a
    // serial-emission build take DIFFERENT ROUTES, not just emit
    // different text -- e.g. handing an omp-licensed fold to a
    // BLAS dispatch it declines today. The knob's invariant is
    // that route selection is identical in both modes.
    // The licence may sit on EITHER kernel (bench gap G27):
    //   * the FOLD kernel (`lambda(u, v) where omp -> u + v`), or
    //   * the MAP kernel, when its `omp(...)` covers the nest's
    //     OUTERMOST level (`method_for(range<I>) <@> lambda(i)
    //     where omp(i: 1) -> ..., (+)`). That level is exactly
    //     the one Path B chunks, the map's licence says its
    //     iterations are independent, and the fold's own reorder
    //     licence (a builtin `+`/`*` body, or declared comm) is
    //     what makes the per-thread partials sound. Before, this
    //     placement was accepted and DROPPED with no trace: the
    //     one-level arm below took the simd form and never
    //     reached the nest emitter whose marker would have said so.
    // A map licence that covers only an INNER level cannot be
    // chunked here; the nest emitter's marker reports it.
    let mapLicensesOuter =
        cg0.OmpRequested
        && (match cg0.Bindings with
            | head :: _ -> head.IsParallel
            | [] -> false)
    // G41, the mirror case: a `where omp` (or builtin) FOLD
    // licenses the fold's reassociation, not the MAP body's
    // concurrency. Path B runs the map body on a team, and the
    // simd arm asserts `omp simd` over it with read-only
    // restrict operands; a body that WRITES (legal: the BL4005
    // ban covers a parallel body, and this map need carry no
    // omp) would race or vectorize across its own stores. Such
    // a fold keeps the serial chain: every reordered form below
    // reads `licensedFold`, never `foldReorderLicensed` alone.
    let mapBodyWrites = exprMayWriteIn ctx.DeferredComputations cg0.KernelExpr
    let licensedByClause = foldReorderLicensed callable && not mapBodyWrites
    // DECISION 6 (lead ruling L3; S4's G51 (b)): the reassociated forms below
    // -- Path B's chunks, the threaded and one-level lane arms -- apply the
    // fold kernel to operand pairs the serial chain never forms, so they also
    // need the kernel proved unable to fail (`foldReassocRefusal`); a
    // licence reorders VALUES, not failures. Read only in a build that
    // reorders: the repro build's chunk plan and row slots are unchanged.
    let foldFailRefusal =
        // Judged against the clause licence before associativity (G444), so
        // a kernel that may fail is reported as such.
        if not (fpReassocEnabled ()) || not (foldReorderClaimed callable && not mapBodyWrites) then None
        else foldReassocRefusal ctx.DeferredComputations callable
    let licensedFold = licensedByClause && foldFailRefusal.IsNone
    // G51 (Codex diff review of W1-A2, finding 1): a team over
    // ROW-VIEW folds in the LICENSED build moves every row's fold
    // onto a worker and the outer kernel's applications into
    // per-thread chains, so the OUTER kernel must pass the same
    // closed totality whitelist the repro row slots apply to it
    // (its parameters bound as plain values): a kernel that may
    // panic would report a different failure, or none (two
    // chunks can cancel before a cast the serial chain applies).
    // A licence is not a totality certificate. Such a fold gets
    // NO team -- neither the row-view helper arm nor the general
    // Path B chunk form (whose own missing outer-kernel audit is
    // an inherited weakness, recorded in the gap register's G51
    // row) -- and the census line says why. The repro build is
    // unaffected: its row-slot admission already audits the
    // outer kernel and declines with the walk's reason.
    let rowViewOuterRefusal =
        if not (fpReassocEnabled ()) || not (callable.IsOmpParallel || mapLicensesOuter) then None
        else
        match resolveCallable single.Kernel with
        | Some rowCl when rowCl.Params.Length = 1 && (rowViewFoldOf rowCl.Body).IsSome ->
            let foldBound = callable.Params |> List.map _.VarId |> Set.ofList
            let foldNames = callable.Params |> List.map _.Name |> Set.ofList
            (match rowSlotWalk ctx.DeferredComputations Map.empty Map.empty foldBound foldNames (Set.singleton callable.Id) callable.Body with
             | Ok _ -> None
             | Error why -> Some why)
        | _ -> None
    let rowViewOuterCensus =
        rowViewOuterRefusal |> Option.map (fun why ->
            $"the outer fold kernel is outside the closed totality whitelist ({why}): a team over row-view folds -- the licensed helper arm or a Path B chunk -- would change which failure arrives first (G51)")
    (match rowViewOuterRefusal with
     | Some why when licensedByClause ->
         recordCodegenDecision "fold-form" name
             (Blade.Effects.Declined $"row-view helper arm: the outer fold kernel is outside the closed totality whitelist ({why})")
             [ "fold form: no team (the licensed row-view helper arm and the general Path B chunk form both declined; the serial chain runs: a kernel that may fail takes no reassociated form, decision 6)"
               "reduce over a deferred computation (G51 licensed row-view arm: the outer kernel's totality audit)" ]
     | _ -> ())
    let chunkable =
        (callable.IsOmpParallel || mapLicensesOuter)
        && licensedFold
        && rowViewOuterRefusal.IsNone
        && (match cg0.Bindings with
            // a closed-form domain head is a whole affine nest
            // over its fields, not a [0, extent) sweep to split
            | head :: _ -> head.BoundDependencies.IsEmpty && head.StrictOffset = 0
                           && (domainPlanOfLevel head).IsNone
            | [] -> false)
    match tryReduceOrbitPullScatter ctx binding ind name ctx' compExpr orbitWhy scatterPlan chunkable with
    | ValueSome r -> r
    | ValueNone ->
    // M14 (gap G25): how the fold runs INSIDE each thread's
    // chunk. Decided here, where the kernel is known, and read
    // by the nest emitter AND the `blade plan` census so the
    // two cannot disagree. A one-level rectangular sweep under
    // a builtin `+`/`*` takes the simd reduction per chunk (the
    // serial licensed form's own shape, per thread); the
    // dot-class one-level case is taken over entirely by the
    // threaded vector arm of `laneLines` below and never
    // reaches the nest. Everything else keeps the serial chain
    // it had, with the reason on record.
    // G35: the REPRO build's one chunk form -- threaded
    // complete rows (ChunkRowSlots). Considered only where a
    // chunk plan exists and every other form is dead at its
    // consumer (fpReassocEnabled false); a decline is
    // recorded with the first failed condition. The plan the
    // producer builds still reads only source facts, except
    // that this one form also asks whether the build opens
    // teams at all: a slot array with no team is pure cost.
    let (rowSlots, rowSlotWhy, rowSlotsYielded, rowViewLines) =
        planReduceRowSlots ctx name single callable seedExpr cg0 chunkable scatterPlan
    // An admitted scatter yields to a TAKEN row-slot form only
    // under BLADE_FOLD_ROW_SLOTS=prefer (the round-2 order):
    // by default the row slots are taken only where the
    // scatter did not admit the walk (scatterPlan None), so
    // there is nothing to yield. Everywhere else an admitted
    // scatter is the strict cell's form (and the serial LLVM
    // lane's, which has no threads).
    let scatterTaken =
        match scatterPlan with
        | Some (sp, _) when rowSlots.IsSome ->
            Blade.OrbitFold.recordScatterYieldedToRows name sp
            None
        | other -> other
    let chunkForm =
        match cg0.Bindings with
        | _ when rowSlots.IsSome -> ChunkRowSlots rowSlots.Value
        | _ when foldLanesMode () = FoldLanesOff ->
            ChunkSerial "BLADE_FOLD_LANES=0/off (A/B knob)"
        | _ when ompTestModeEnabled () ->
            ChunkSerial "omp test mode: the coverage instrumentation owns the chunk's loop"
        | [ lvl ] when not (laneableFoldLevel cg0 lvl) ->
            ChunkSerial "the chunked level is not a plain rectangular sweep"
        | [ _ ] ->
            (match fpReassocSimdOp callable elemStr with
             | Some op -> ChunkSimd op
             | None -> ChunkSerial "the fold kernel's combine is a call (comm-declared kernel), or its element type has no simd reduction")
        | _ -> ChunkSerial "multi-level nest: each chunk runs the inner nest per outer index"
    let cg =
        if chunkable then
            { cg0 with FoldChunk = Some { ElemCpp = elemStr; Tag = sanitizeCppName name; ChunkForm = chunkForm } }
        else
        // A map `omp(...)` the fold would have spent on a Path B team: the
        // nest's census marker names the decision-6 reason, not the generic one.
        match foldFailRefusal with
        | Some why when cg0.FoldOmpDecline.IsNone -> { cg0 with FoldOmpDecline = Some (foldReassocOmpReason why) }
        | _ -> cg0
    // L1 LinAlg dispatch. `reduce(<unforced zip under *>, (+))`
    // over two rank-1 f64 pools IS a dot product; the pattern owns
    // the recognition, this site only spells the call. With the
    // BLAS gate off (the default) `shimEntryPoint` yields None and
    // the fold nest below is emitted unchanged.
    //
    // PRECEDENCE, enforced by the fact passed in: an `omp`-licensed
    // fold kernel keeps the Path B chunked parallel fold. The
    // pattern declines on `FoldRequestedOmp`, so a licensed fold
    // can never be silently serialized by this route.
    //
    // Stands down in omp test mode for the same reason the flat
    // path does -- the coverage instrumentation reports on the nest
    // that ran, and a dispatched call has no nest.
    let dotCall =
        if ompTestModeEnabled () then None
        else
            let facts : Blade.LinAlgPatterns.DotFoldFacts =
                { FoldIsBuiltinAdd = (foldKernelBuiltinOp callable = Some IRAdd)
                  FoldRequestedOmp = callable.IsOmpParallel || mapLicensesOuter }
            match (0, facts, single.ArrayTypes, cg) with
            | Blade.LinAlgPatterns.BlasL1 call ->
                let entry = Blade.LinAlgPatterns.shimEntryPoint Blade.LinAlgPatterns.HostBlas call
                Blade.LinAlgPatterns.recordRoute (decisionSpan ()) name call
                    (entry |> Option.map (fun e -> (Blade.LinAlgPatterns.HostBlas, e)))
                entry |> Option.map (fun entry -> (call, entry))
            | _ -> None
    // A FUNCTION, not a value: it renders the kernel body, and the
    // BLAS-dispatch arm below emits no body at all -- computing it
    // eagerly would render (and discard) one there.
    let laneLines () : string list option =
        genReduceLaneLines ctx ind name wname elemStr callable single cg seedExpr licensedFold rowViewOuterRefusal rowViewOuterCensus
    // The fold nest as emitted today, and the lane form when the
    // knob and the gate above both admit it. Shared by both
    // non-dispatch arms so they cannot drift.
    let isDomainFold =
        match cg.Bindings with
        | head :: _ -> (domainPlanOfLevel head).IsSome
        | [] -> false
    let foldNestLines () =
        let lines () =
            genReduceFoldNestLines ctx ind name elemStr seedStr callable cg wrapperLines mapBodyWrites foldFailRefusal orbitWhy scatterPlan rowViewLines rowViewOuterCensus isDomainFold laneLines
        if cg.FoldChunk.IsNone || rowSlots.IsSome || ompTestModeEnabled () then lines ()
        else
            match nestLongEnough cg 0 [ cg.KernelExpr; callable.Body ] with
            | Some test -> foldByLength ind name elemStr test (lines ()) (fun () -> inSerialArm lines)
            | None -> lines ()
    match scatterTaken with
    | Some (sp, gName) ->
        genReduceScatterTaken ctx ind name ctx' callable mapLicensesOuter rowSlotWhy rowSlotsYielded orbitWhy sp gName
    | None ->
    let code =
        match dotCall with
        | Some (call, entry) ->
            genReduceBlasDot ind name elemStr seedStr cg call entry foldNestLines
        | None -> foldNestLines ()
    (code, ctx')

// THE ROW-OWNED PULL SCATTER (round 3, D-P3; Blade.OrbitFold's
// pull header): a rank-3 walk the strict scatter admitted,
// at EXACTLY the G35 request / depth gate (`chunkable`: an
// outer fold `where omp` or a map `omp` covering the
// outermost level, a licensed outer fold, a rectangular
// outer level) in a threaded strict build, runs its leaf
// chains on the team, row-owned -- ahead of the threaded
// complete-row form and the serial scatter (whose relative
// precedence below is untouched by it). Its admission
// (orbitPullAdmission) audits all five parties; a decline
// is recorded and the forms below decide as before.
and private tryReduceOrbitPullScatter (ctx: CodeGenContext) (binding: IRBinding) (ind: string) (name: string) (ctx': CodeGenContext) (compExpr: IRExpr) (orbitWhy: string option) (scatterPlan: (Blade.OrbitFold.StrictPlan * string) option) (chunkable: bool) : (string list * CodeGenContext) voption =
    let pullTaken =
        match scatterPlan with
        | Some (sp, gName) when sp.Shape.Rank = 3 && chunkable && not (fpReassocEnabled ()) && ompThreadEmissionEnabled () ->
            (match orbitPullAdmission ctx.DeferredComputations binding.Id sp compExpr with
             | Ok matrix -> Some (sp, gName, matrix)
             | Error why ->
                 Blade.OrbitFold.recordPullDeclined name why
                 None)
        | _ -> None
    match pullTaken with
    | Some (sp, gName, matrix) ->
        // The outer level's request (its fold kernel's, or the
        // map's covering level 1) is the one spent; any other
        // level's reaches the census -- no licence moves
        // between levels.
        let unspent =
            Blade.OrbitFold.scatterThreadRequests sp
            |> List.filter (fun r -> r <> "level 1's fold" && r <> "level 1's map")
        let ompNote =
            if unspent.IsEmpty then None
            else
                let build = if fpReproEnabled () then fpReproReason () else "the walk's folds carry no reorder licence"
                Some $"""{build}; the row-owned pull threads the leaf chains under the OUTER level's request only -- an inner level's request licenses its own chain, which stays serial and unsplit (requested at: {String.concat ", " unspent})"""
        ValueSome (genOrbitPullCpp ctx ind name gName sp orbitWhy ompNote matrix, ctx')
    | None -> ValueNone

/// The G35 row-slot decision of genReduceComputeSingleLeaf: (the slots taken, the decline reason, whether an
/// admitted form yielded to the ordered orbit scatter, the G51 row-view record lines).
and private planReduceRowSlots (ctx: CodeGenContext) (name: string) (single: ApplyInfo) (callable: IRCallable) (seedExpr: IRExpr) (cg0: LoopNestCodeGen) (chunkable: bool) (scatterPlan: (Blade.OrbitFold.StrictPlan * string) option) : (int64 * int64) option * string option * bool * string list option =
    let mutable rowSlotWhy = None
    // W2-0a: the row-slot form was ADMITTED but yielded to the
    // ordered orbit scatter (the census says so).
    let mutable rowSlotsYielded = false
    // G51: the row-view record lines of a taken row-slot form
    // whose rows are row-view folds (None otherwise).
    let mutable rowViewLines : string list option = None
    let baseNameOf (id: IRId) = Map.tryFind id ctx.VarNames |> Option.defaultValue $"#{id}"
    let rowSlots =
        if not chunkable || fpReassocEnabled () then None
        else
            match rowSlotAdmission ctx.DeferredComputations baseNameOf single callable seedExpr cg0.Bindings with
            // THE PRECEDENCE (round 3, W2-0a): both forms
            // admit the walk -- the scatter is taken (measured
            // faster under mt8 repro; Blade.OrbitFold's
            // rowSlotsYieldedToScatter has the numbers) unless
            // BLADE_FOLD_ROW_SLOTS=prefer. Both are bitwise the
            // serial walk under REPRO + CONTRACT=off, so this is
            // a speed choice only; no admission is added (the
            // scatter's is planStrict's, already passed above).
            | Ok _ when scatterPlan.IsSome && not (foldRowSlotsPreferred ()) ->
                rowSlotsYielded <- true
                recordCodegenDecision "fold-form" name
                    (Blade.Effects.Declined $"row-slot form: {Blade.OrbitFold.rowSlotsYieldedToScatter}")
                    [ Blade.OrbitFold.rowSlotsYieldedForm
                      "reduce over a deferred computation (threaded complete rows, G35)"
                      "both forms admitted this walk: the row-slot admission's five-party audit passed (shared transitive write analysis + the IRTotality closed whitelist: row callable, inner and outer fold kernels, both seeds -- no write; intervening = none), and the scatter's own admission (OrbitFold.planStrict: a stored SymIdx pool, every level strict, f / every kernel / every seed on the closed total whitelist, coordinate-free seeds) passed; the scatter moves no evaluation across a binding and keeps every chain's seed, operand order and kernel" ]
                None
            | Ok (rows, cells, rv) ->
                rowViewLines <- rv
                Some (rows, cells)
            | Error why ->
                rowSlotWhy <- Some why
                let form =
                    if scatterPlan.IsSome then Blade.OrbitFold.rowSlotsScatterFormPrefix + "declined)"
                    else "fold form: serial (repro; the threaded complete-row form declined)"
                recordCodegenDecision "fold-form" name (Blade.Effects.Declined $"row-slot form: {why}")
                    [ form
                      "reduce over a deferred computation (threaded complete rows, G35)" ]
                None
    (rowSlots, rowSlotWhy, rowSlotsYielded, rowViewLines)

// BLADE_FP_REASSOC for the reduce-over-DEFERRED-COMPUTATION
// nest -- the shape `reduce(<unforced zip>, (+))` (the dot
// benchmark) lowers through, and the last serial arm the knob
// did not reach. Same K-lane shape as every other
// `fpReassocEnabled ()` site (fpReassocLaneStmts owns it), so
// the numeric answer cannot drift between them.
//
// What is different here is the ELEMENT: the flat forms fold
// `A[__ri + l]`, a subscript; this one folds the nest's whole
// per-iteration BODY at `__ri + l`. That is only meaningful
// when the body is a PURE EXPRESSION of the level's index --
// which is exactly what the gate below establishes, and what
// makes K independent evaluations of it legitimate. The body
// is rendered ONCE into a local `[&](size_t __i0) -> T`
// lambda and the lanes call it at their own indices; the K
// copies are the inliner's, not the emitter's. Rendering once
// is not only smaller text: the kernel emitters are not all
// pure (some register collected definitions), so emitting the
// same body twice is a hazard the single render removes.
//
// DECLINED, deliberately, in v1 (each falls through to the
// unchanged serial nest below):
//   * MULTI-LEVEL nests. A lane would have to stride the
//     outermost level while re-running the whole inner nest,
//     which is a different (and much larger) unit of work
//     than a body expression -- and the inner nest may be
//     triangular, so lane l and lane l+1 do not even do equal
//     work. The comm-licensed multi-level case already has
//     its own answer (FoldChunk, Path B).
//   * Non-rectangular / fused / tabulated (compound, sparse)
//     head levels: `__ri + l` is not an element of the
//     iteration space.
//   * Reynolds bodies, MPI slabs, and halo-window slots.
//   * `FoldChunk` (an `omp`-licensed fold): threads and lanes
//     are separate opt-ins and Path B already owns that arm.
//   * The FUSED TREE (several leaves, several accumulators) --
//     handled in the branch below, which stays serial.
//
// Licence is the ordinary one: `foldReorderLicensed callable`.
// On this path `(+)` resolves to a two-parameter callable whose
// body is exactly `p0 + p1`, so `foldKernelBuiltinOp` grants it
// outright (the same fact `dotCall` reads as
// `FoldIsBuiltinAdd`); an unlicensed user fold kernel stays
// serial with the knob on.
and private genReduceLaneLines (ctx: CodeGenContext) (ind: string) (name: string) (wname: string) (elemStr: string) (callable: IRCallable) (single: ApplyInfo) (cg: LoopNestCodeGen) (seedExpr: IRExpr) (licensedFold: bool) (rowViewOuterRefusal: string option) (rowViewOuterCensus: string option) : string list option =
    let laneable (lvl: LoopIndexBinding) = laneableFoldLevel cg lvl
    let dotClass = reduceLaneDotClass callable elemStr cg
    let rowViewSum = reduceLaneRowViewSum ctx elemStr single cg seedExpr rowViewOuterRefusal
    match cg.Bindings with
    // M14 / gap G25: a THREADED dot-class fold. The Path B
    // team is opened here, and each thread's chunk is ONE
    // call of the explicit K-lane vector form over its
    // [__rlo, __rhi) -- the same tree the serial build
    // takes over the whole sweep, so a chunk's bits are a
    // function of its data and length alone. Partition by
    // blade_fold::chunk_lo (the one function every Path B
    // site spells), partials combined in job order through
    // the fold's wrapper, the caller's seed first: the
    // threaded value is deterministic for a fixed team. The
    // nest emitter is not involved (no loop is emitted), so
    // omp test mode -- whose coverage instrumentation needs
    // the nest -- stands down to the nest arm.
    | [lvl] when fpReassocEnabled () && licensedFold
                 && cg.FoldChunk.IsSome && ompThreadEmissionEnabled ()
                 && not (ompTestModeEnabled ())
                 && laneable lvl
                 && (dotClass lvl).IsSome ->
        genReduceLanesThreadedDot ind name wname elemStr cg dotClass lvl
    // G51, THE LICENSED ROW-VIEW ARM (bench stencil's input
    // checksum, `reduce(method_for(range<Y>) <@> lambda(i)
    // -> reduce(u(i), (+)[, s]), <omp fold>, s0)`): the
    // same Path B team and partition, but each row's
    // complete fold is ONE `blade_fold::sum<T, K>` call over
    // the row's contiguous cells -- not the expression
    // form's 8-scalar-lane IIFE re-spelling the row view per
    // element -- and the row loop carries NO `omp simd`
    // (its body is a complete fold: each thread's partial
    // is the ascending chain of its rows, seeded from its
    // first row's value, combined in job order from the
    // caller's seed). Licensed ONLY (rowViewSum: the INNER
    // fold's own reorder licence, builtin `+`, never under
    // `where repro` or BLADE_FP_REPRO=1, double / float,
    // BLADE_FOLD_LANES not off) -- NOT identity-preserving:
    // the helper reassociates each row. THE SEED IS
    // COMBINED EXACTLY ONCE (Codex review A, finding 4):
    // `reduce(u(i), +, s)` is `s + sum(row)`, s evaluated
    // once per row in the row's scope; the unseeded fold
    // keeps its head peel (`row[0] + sum(row[1..n))`, n = 1
    // is `row[0]` itself). SIGNED ZERO is the licensed
    // contract's: the tree's chains start at +0, so an
    // all-(-0) row that reaches the helper (a seeded row,
    // or an unseeded one of two or more cells; an unseeded
    // one-cell row is its own cell) folds to +0 -- what the
    // LLVM lane's licensed fold and the default build's
    // previous chunk form (whose `omp simd` private copies
    // start at +0) give, so the two compiled lanes print the
    // same zero (`blade test llvm`); BLADE_FP_REPRO=1 keeps
    // the -0 (and BLADE_FOLD_LANES=0's serial chunks can).
    // THE OUTER KERNEL'S TOTALITY is audited before any team
    // is planned (`rowViewOuterRefusal`; no chunk plan, so
    // this arm is unreachable for a kernel that may panic).
    | [lvl] when fpReassocEnabled () && licensedFold
                 && cg.FoldChunk.IsSome && ompThreadEmissionEnabled ()
                 && not (ompTestModeEnabled ())
                 && laneable lvl
                 && (rowViewSum lvl).IsSome ->
        genReduceLanesRowView ctx ind name wname elemStr cg rowViewSum lvl
    // `FoldChunk` (an `omp`-licensed fold) keeps Path B's
    // thread team whenever this build opens teams. When it
    // does NOT (BLADE_OMP_THREADS=1) the chunk plan is dead
    // at its consumer, and the licence `omp` carried is the
    // same reorder licence this arm spends -- so the fold
    // takes the vectorized form instead of the serial chain
    // it used to fall to ("omp implies simd", 2026-10-17;
    // the dot / composed-chain / checksum shapes of
    // bench gap G20). The census line for the dropped team
    // is emitted below (`chunkNote`), because this arm never
    // reaches genLoopNest, where it used to be printed.
    | [lvl] when fpReassocEnabled () && licensedFold
                 && (cg.FoldChunk.IsNone || not (ompThreadEmissionEnabled ()))
                 && (laneable lvl || (domainPlanOfLevel lvl).IsSome) ->
        genReduceLanesOneLevel ctx ind name wname elemStr callable cg dotClass rowViewOuterCensus single lvl
    // A maximum or a minimum needs no licence (its forms have the serial chain's bits).
    | [lvl] when (cg.FoldChunk.IsNone || not (ompThreadEmissionEnabled ()))
                 && laneable lvl
                 && not (exprMayWriteIn ctx.DeferredComputations cg.KernelExpr)
                 && ((pickFoldOf callable elemStr "n").IsSome || (pickBySearchOf ctx callable cg lvl).IsSome) ->
        genReduceLanesOneLevel ctx ind name wname elemStr callable cg dotClass rowViewOuterCensus single lvl
    | _ :: _ :: _ when (cg.FoldChunk.IsNone || not (ompThreadEmissionEnabled ()))
                       && not (ompTestModeEnabled ())
                       && not cg.OmpRequested && not callable.IsOmpParallel
                       && cg.Bindings |> List.forall laneable
                       && not (exprMayWriteIn ctx.DeferredComputations cg.KernelExpr) ->
        let licensedOp = if fpReassocEnabled () && licensedFold then fpReassocSimdOp callable elemStr else None
        genReduceNestTerms ctx ind name elemStr callable single cg licensedOp
    | _ -> None

// The dot-class recogniser (blade_fold_lanes.hpp's forms):
// a left-nested product of 1..3 rank-1 real-array peels
// of the accumulator's element type. Shared by the
// threaded arm (M14) and the serial arm (M9) below.
and private reduceLaneDotClass (callable: IRCallable) (elemStr: string) (cg: LoopNestCodeGen) (lvl: LoopIndexBinding) : (FoldVecKind * string list) option =
    // double / float only (`foldVecElem`): an integer fold
    // keeps the simd reduction -- the header has no
    // integer vector form, and GCC's own reduction is
    // exact there anyway.
    if foldLanesMode () = FoldLanesOff || not (foldVecElem elemStr)
       || fpReassocSimdOp callable elemStr <> Some "+" then None
    else
        dotClassFactors (fun t -> irTypeToCpp t = elemStr) cg.KernelExpr cg.KernelParams lvl
        |> Option.bind foldVecKind

// G51, the licensed row-view arm's recogniser: the ONE
// shape `reduce(u(i), <builtin +>[, s])` as the whole
// row kernel body, `u` a stored (non-deferred, non-
// virtual) dense rank-2 array of the accumulator's
// element type (double / float), `i` the kernel's one
// parameter, bound to a plain `range<Y>` whose index is
// EXACTLY u's first (index identity: the row read is
// proven), the folded axis u's second, of static extent
// >= 1; the INNER kernel reorder-licensed on its own
// (`foldReorderLicensed`: no `where repro`, no write)
// with a builtin `+` body; the body (seed included)
// passes the closed totality whitelist the row-slot
// form applies; no real array rides the level.
and private reduceLaneRowViewSum (ctx: CodeGenContext) (elemStr: string) (single: ApplyInfo) (cg: LoopNestCodeGen) (seedExpr: IRExpr) (rowViewOuterRefusal: string option) (lvl: LoopIndexBinding) : RowViewSumPlan option =
    let plain (ix: IRIndexType) = ix.Rank = 1 && ix.Symmetry = SymNone && ix.IxKind = IxKPlain
    if foldLanesMode () = FoldLanesOff || not (foldVecElem elemStr)
       || lvl.Elements |> List.exists (_.Virtual.IsRealArray)
       // the seed party: the outer seed is evaluated
       // once before the team either way; a writing
       // one keeps the previous form
       || exprMayWriteIn ctx.DeferredComputations seedExpr
       // the outer-kernel party's totality (no chunk
       // plan exists then; restated for the arm itself)
       || rowViewOuterRefusal.IsSome then None
    else
    match single.Arrays |> List.map rowSlotRangeIx, cg.KernelParams, cg.KernelExpr with
    | [ Some outerIx ], [ p ], IRReduce (IRIndex ((IRVar (u, uty) as uE), [ ixE ], _), k, seed)
        when not (Map.containsKey u ctx.DeferredComputations)
             && (match ixE with
                 | IRVar (id, _) -> id = p.VarId
                 | IRParam (nm, _, _) -> nm = p.Name
                 | _ -> false) ->
        (match resolveCallable k, uty with
         | Some innerCl, ArrayElem at
             when innerCl.Params.Length = 2 && foldReorderLicensed innerCl
                  && fpReassocSimdOp innerCl elemStr = Some "+"
                  && not at.IsVirtual && irTypeToCpp at.ElemType = elemStr ->
             (match at.IndexTypes with
              | [ rowIx; colIx ] when plain rowIx && plain colIx && Blade.IRTotality.sameIndex rowIx outerIx ->
                  (match tryEvalIntIR colIx.Extent with
                   | Some n when n >= 1L ->
                       let levels = Map.ofList [ (p.VarId, outerIx) ]
                       let names = Map.ofList [ (p.Name, outerIx) ]
                       (match rowSlotWalk ctx.DeferredComputations levels names Set.empty Set.empty Set.empty cg.KernelExpr with
                        | Ok _ -> Some { Base = uE; Subscript = ixE; Seed = seed; Cells = n }
                        | Error _ -> None)
                   | _ -> None)
              | _ -> None)
         | _ -> None)
    | _ -> None

/// The threaded dot-class lane form (M14 / gap G25; its comment is at its guard in genReduceLaneLines).
and private genReduceLanesThreadedDot (ind: string) (name: string) (wname: string) (elemStr: string) (cg: LoopNestCodeGen) (dotClass: LoopIndexBinding -> (FoldVecKind * string list) option) (lvl: LoopIndexBinding) : string list option =
    let (kind, ops) = (dotClass lvl).Value
    let k = foldVecLanes kind
    let label = foldVecLabel kind k
    let streamsWord = if foldVecStreams kind = 1 then "1 operand stream" else $"{(foldVecStreams kind)} operand streams"
    let boundStr = genLoopBoundExpr (compoundArrayNamesOf cg.Bindings) lvl
    let aliasNames = ops |> List.mapi (fun i _ -> $"__rsrc{i}")
    let aliasDecls =
        List.map2 (fun alias nm -> $"const {elemStr}* BLADE_RESTRICT {alias} = {nm}.data;") aliasNames ops
    let call = foldVecCall elemStr k kind (aliasNames |> List.map (fun a -> $"{a} + __rlo")) "__rhi - __rlo"
    (ompApiUsedCell ()).Value <- true
    (foldLanesUsedCell ()).Value <- true
    recordOmpConstruct name "omp parallel num_threads(T) + fixed-order combine"
        $"comm-licensed parallel fold: outer level chunked per thread (Path B), {label} per chunk"
    recordFoldForm name $"threaded(Path B chunks, {label} per chunk)" "reduce over a deferred computation (one level, Path B)"
    Some (
        // BLOCK comment: a kernel-body fold's statements
        // are space-joined into a one-line IIFE.
        [ $"{ind}/* reduce over computation: comm-licensed parallel fold, outer level chunked per thread (Path B); {label} per chunk ({streamsWord}) */"
          $"{ind}{{"
          $"{ind}    const size_t __rn = {boundStr};"
          $"{ind}    int __rT = blade_omp_get_max_threads();"
          $"{ind}    if ((size_t)__rT > __rn) __rT = (int)__rn;"
          $"{ind}    if (__rT < 1) __rT = 1;"
          $$"""{{ind}}    if (__rn > 0) {""" ]
        @ (aliasDecls |> List.map (fun d -> $"{ind}        {d}"))
        @ [ $"{ind}        {elemStr}* __rpart = new {elemStr}[__rT];"
            $"{ind}        bool* __rhad = new bool[__rT]();"
            $"{ind}        BLADE_OMP_PARALLEL_NUM_THREADS(__rT)"
            $$"""{{ind}}        {"""
            $"{ind}            const int __rnt = blade_omp_get_num_threads();"
            $"{ind}            const int __rt = blade_omp_get_thread_num();"
            $"{ind}            const size_t __rlo = blade_fold::chunk_lo(__rn, (size_t)__rt, (size_t)__rnt);"
            $"{ind}            const size_t __rhi = blade_fold::chunk_lo(__rn, (size_t)__rt + 1, (size_t)__rnt);"
            $$"""{{ind}}            if (__rhi > __rlo) { __rpart[__rt] = {{call}}; __rhad[__rt] = true; }"""
            $$"""{{ind}}        }"""
            $"{ind}        for (int __rt = 0; __rt < __rT; __rt++) if (__rhad[__rt]) {name} = {wname}({name}, __rpart[__rt]);"
            $"{ind}        delete[] __rpart; delete[] __rhad;"
            $$"""{{ind}}    }"""
            $"{ind}}}" ])

/// The licensed row-view lane form (G51; its comment is at its guard in genReduceLaneLines).
and private genReduceLanesRowView (ctx: CodeGenContext) (ind: string) (name: string) (wname: string) (elemStr: string) (cg: LoopNestCodeGen) (rowViewSum: LoopIndexBinding -> RowViewSumPlan option) (lvl: LoopIndexBinding) : string list option =
    let rv = (rowViewSum lvl).Value
    let k = foldVecLanes VecSum
    let boundStr = genLoopBoundExpr (compoundArrayNamesOf cg.Bindings) lvl
    // The level's own element peels (the range slot's
    // coordinate), declared in the row loop exactly as
    // the nest declares them.
    let mutable paramFinalNames : Map<IRId, string> = Map.empty
    let mutable peels : string list = []
    for elem in lvl.Elements do
        let (peelCode, newName) = genElementBindingPeel false lvl elem elem.ArrayName
        if not (List.contains peelCode peels) then peels <- peels @ [ peelCode ]
        match elem.Virtual with
        | VirtualRange _ | VirtualReverse ->
            paramFinalNames <- Map.add elem.ParamVarId elem.ParamName paramFinalNames
        | RealArray ->
            paramFinalNames <- Map.add elem.ParamVarId newName paramFinalNames
    let nameMap =
        paramFinalNames |> Map.fold (fun acc key v -> Map.add key v acc) ctx.VarNames
        |> withCaptureNames EnclosingNamesWin cg.Captures
    let uStr = exprToCpp nameMap rv.Base
    let ixStr = exprToCpp nameMap rv.Subscript
    // The row's helper call folds the cells after the head (unseeded) or all of
    // them (seeded); a short count is the inline chain, same bits (G678).
    let helperCells = if rv.Seed.IsSome then rv.Cells else rv.Cells - 1L
    let short = shortFoldAdmission elemStr (string helperCells)
    let sumOf (p: string) (cnt: int64) =
        match short with
        | Ok n -> shortFoldCall elemStr n VecSum [ p ]
        | Error _ -> foldVecCall elemStr k VecSum [ p ] ("(size_t)" + string cnt)
    let rowValue =
        match rv.Seed with
        | Some s ->
            let seedCpp = exprToCpp nameMap s
            let whole = sumOf "__rrow" rv.Cells
            $"({seedCpp}) + {whole}"
        | None when rv.Cells = 1L -> "__rrow[0]"
        | None ->
            let tail = sumOf "(__rrow + 1)" (rv.Cells - 1L)
            $"__rrow[0] + {tail}"
    let seedWord =
        match rv.Seed with
        | Some _ -> "its seed combined once (seed + sum(row))"
        | None when rv.Cells = 1L -> "unseeded single-cell rows: the row's one cell"
        | None -> "unseeded: head-peeled, row[0] + sum(row[1..n))"
    (ompApiUsedCell ()).Value <- true
    (foldLanesUsedCell ()).Value <- true
    // An unseeded one-cell row is its cell: no helper call.
    let noHelper = rv.Seed.IsNone && rv.Cells = 1L
    if not noHelper then recordShortFold name VecSum short "each row of a threaded row-view fold (Path B)"
    let label =
        match short with
        | _ when noHelper -> "one-cell rows, no helper call"
        | Ok n -> $"blade_fold::chain<{elemStr}, {n}> per row"
        | Error _ -> $"blade_fold::sum<{elemStr}, {k}> per row"
    let treeWord = if noHelper then "its one cell, no lane tree" elif Result.isOk short then "one inline ascending chain from +0 (the lane tree's own order at this length)" else "one vector lane tree"
    let rowPhrase =
        if noHelper then "each row's fold is its one cell"
        elif Result.isOk short then $"each row's fold one inline blade_fold::chain<{elemStr}, {helperCells}> over its contiguous cells"
        else $"each row's fold one blade_fold::sum<{elemStr}, {k}> call over its contiguous cells"
    recordOmpConstruct name "omp parallel num_threads(T) + fixed-order combine"
        $"comm-licensed parallel fold: outer level chunked per thread (Path B), licensed row-view folds: {label}, no omp simd on the row loop"
    recordCodegenDecision "fold-form" name Blade.Effects.Applied
        [ $"fold form: threaded(Path B chunks, {label}: licensed row-view folds, {seedWord}; no omp simd on the row loop)"
          "reduce over a deferred computation (one level, Path B partition)"
          $"row-view folds (G51, licensed arm, BLADE_FOLD_LANES): each row's reduce over the ROW VIEW {uStr}(i) of a stored dense rank-2 array ({rv.Cells} contiguous cells) is {treeWord} (K = {k}; BLADE_FOLD_LANES=4|8 sets K, 0/off keeps the previous chunk form: simd-reduction over rows of the lane IIFE); the inner fold's OWN reorder licence (builtin `+`), never a strict chain; {seedWord}; signed zero per the licensed contract (the tree's chains start at +0: an all-(-0) row the helper folds comes out +0, as in the LLVM lane and the default build's previous chunk form; an unseeded one-cell row is its own cell; BLADE_FP_REPRO=1 keeps -0); the outer kernel passed the closed totality whitelist before any team was planned; the row loop's omp simd dropped (a licensed-only choice: each thread's partial is the ascending chain of its rows)"
          rowViewFoldMatrix "licensed Path B team (per-thread partials combined in job order from the caller's seed)" (rowViewSeedParty + "; the inner seed combined with its row's sum exactly once") ]
    Some (
        [ $"{ind}/* reduce over computation: comm-licensed parallel fold, outer level chunked per thread (Path B); licensed row-view folds: {rowPhrase}, {seedWord}; no omp simd on the row loop */"
          $"{ind}{{"
          $"{ind}    const size_t __rn = {boundStr};"
          $"{ind}    int __rT = blade_omp_get_max_threads();"
          $"{ind}    if ((size_t)__rT > __rn) __rT = (int)__rn;"
          $"{ind}    if (__rT < 1) __rT = 1;"
          $$"""{{ind}}    if (__rn > 0) {"""
          $"{ind}        {elemStr}* __rpart = new {elemStr}[__rT];"
          $"{ind}        bool* __rhad = new bool[__rT]();"
          $"{ind}        BLADE_OMP_PARALLEL_NUM_THREADS(__rT)"
          $$"""{{ind}}        {"""
          $"{ind}            const int __rnt = blade_omp_get_num_threads();"
          $"{ind}            const int __rt = blade_omp_get_thread_num();"
          $"{ind}            const size_t __rlo = blade_fold::chunk_lo(__rn, (size_t)__rt, (size_t)__rnt);"
          $"{ind}            const size_t __rhi = blade_fold::chunk_lo(__rn, (size_t)__rt + 1, (size_t)__rnt);"
          $"{ind}            {elemStr} __racc = {elemStr}();"
          $"{ind}            bool __rhas = false;"
          $$"""{{ind}}            for (size_t {{lvl.IndexName}} = __rlo; {{lvl.IndexName}} < __rhi; {{lvl.IndexName}}++) {""" ]
        @ (peels |> List.map (fun p -> $"{ind}                {p}"))
        @ [ $"{ind}                const {elemStr}* __rrow = {uStr}.data[{ixStr}];"
            $"{ind}                const {elemStr} __rv = {rowValue};"
            $$"""{{ind}}                if (__rhas) __racc = {{wname}}(__racc, __rv); else { __racc = __rv; __rhas = true; }"""
            $$"""{{ind}}            }"""
            $$"""{{ind}}            if (__rhas) { __rpart[__rt] = __racc; __rhad[__rt] = true; }"""
            $$"""{{ind}}        }"""
            $"{ind}        for (int __rt = 0; __rt < __rT; __rt++) if (__rhad[__rt]) {name} = {wname}({name}, __rpart[__rt]);"
            $"{ind}        delete[] __rpart; delete[] __rhad;"
            $$"""{{ind}}    }"""
            $"{ind}}}" ])

/// The one-level licensed lane forms (their comment is at the guard in genReduceLaneLines), tried in order:
/// a closed-form domain, the dot-class vector form, the simd reduction, and the K-lane form.
and private genReduceLanesOneLevel (ctx: CodeGenContext) (ind: string) (name: string) (wname: string) (elemStr: string) (callable: IRCallable) (cg: LoopNestCodeGen) (dotClass: LoopIndexBinding -> (FoldVecKind * string list) option) (rowViewOuterCensus: string option) (single: ApplyInfo) (lvl: LoopIndexBinding) : string list option =
    // The nest's own element peels and kernel expression,
    // built exactly as genLoopNestStreamed builds them for
    // one level. `restrictPeelSites` is provably EMPTY for
    // a single-level nest (its chain rule needs a deeper
    // level to peel into), so `false` here is not a
    // simplification -- it is the value that site computes.
    // RESTRICT SOURCE ALIASES. The peel below would read
    // each rank-1 operand as `<name>[i]` through the
    // Array struct, and behind that subscript the
    // vectorizer cannot prove the sweep is
    // dependence-free (the pool pointers could alias the
    // accumulator's storage as far as it knows). Reading
    // through raw restrict pointers to the pool bases is
    // what lets it fire. Licence is Phase 1's: these
    // operands are READ-ONLY here (the fold writes only
    // its scalar accumulator), and read-only sharing --
    // including `zip(x, x)` binding one array to two
    // slots -- is permitted under C's restrict
    // semantics; only written-through pointers must be
    // exclusive.
    //
    // HISTORY, because it is the measurement that chose
    // the form below. These aliases were added for the
    // K-LANE form, whose independent partials live in
    // named scalars and need GCC's SLP pass to pack them
    // into vectors. With the aliases SLP did fire -- and
    // spent the entire gain marshalling the named lanes
    // through a vunpck/vpermpd permute storm, landing at
    // PARITY with the serial chain (dot shape, n = 1e7,
    // 1 thread: 8.63 ms serial vs 8.66 ms in 8 lanes).
    // The simd form asks for the partials in vector
    // registers directly, so nothing is ever marshalled;
    // the same aliases then buy the whole win.
    let mutable srcAliases : Map<string, string> = Map.empty
    let mutable aliasDecls : string list = []
    for elem in lvl.Elements do
        match elem.Virtual with
        | RealArray when elem.ArrayRank = 1
                         && not (Map.containsKey elem.ArrayName srcAliases) ->
            let alias = $"__rsrc{Map.count srcAliases}"
            srcAliases <- Map.add elem.ArrayName alias srcAliases
            aliasDecls <- aliasDecls
                @ [ $"const {(irTypeToCpp elem.ArrayElemType)}* BLADE_RESTRICT {alias} = {elem.ArrayName}.data;" ]
        | _ -> ()
    let mutable currentNames : Map<int, string> = Map.empty
    let mutable paramFinalNames : Map<IRId, string> = Map.empty
    let mutable declaredNames : Map<string, string> = Map.empty
    let mutable peels : string list = []
    for elem in lvl.Elements do
        let currentName =
            Map.tryFind elem.ArrayPosition currentNames
            |> Option.defaultValue
                   (Map.tryFind elem.ArrayName srcAliases
                    |> Option.defaultValue elem.ArrayName)
        let (peelCode, newName) = genElementBindingPeel false lvl elem currentName
        // Same dedup rule as the nest: zipping an array
        // WITH ITSELF puts two slots on one declaration.
        if Map.tryFind newName declaredNames <> Some peelCode then
            peels <- peels @ [peelCode]
        declaredNames <- Map.add newName peelCode declaredNames
        currentNames <- Map.add elem.ArrayPosition newName currentNames
        match elem.Virtual with
        | VirtualRange _ | VirtualReverse ->
            paramFinalNames <- Map.add elem.ParamVarId elem.ParamName paramFinalNames
        | RealArray ->
            paramFinalNames <- Map.add elem.ParamVarId newName paramFinalNames
    let nameMap =
        paramFinalNames
        |> Map.fold (fun acc k v -> Map.add k v acc) ctx.VarNames
    let nameMap =
        withCaptureNames EnclosingNamesWin cg.Captures nameMap
    // A closed-form domain has no operand to alias: its cells read CAPTURED arrays, through pointers bound
    // where each thread's walk starts (genDomainFoldCpp).
    // A window's cells read captured arrays too.
    let isDomain = (domainPlanOfLevel lvl).IsSome
    let isWindow = lvl.Elements |> List.exists (fun e -> match e.SlotTag with Some t -> t.StartsWith haloWinTagPrefix | None -> false)
    let cellPtrs = if isDomain || isWindow then capturedCellPointers (fun n -> not (Map.containsKey n ctx.StreamedArrays)) (cg.KernelParams |> List.map _.VarId |> Set.ofList) nameMap cg.KernelExpr None else []
    if not isDomain then aliasDecls <- aliasDecls @ (cellPtrs |> List.map (fun (_, _, decl) -> decl))
    let nameMap = cellPtrs |> List.fold (fun m (id, ptr, _) -> Map.add id ptr m) nameMap
    // A closed-form domain's cell code renders `Float64(Int64)` as the
    // vectorizable split (CodeGenExprSupport, "WHERE `Float64(x)`").
    // A stored array over the domain itself is read through a pointer to its row.
    // (The diagonal order keeps the lookups: domainFoldOrder never picks it for a
    // kernel with a keyed read.)
    let (rowReads, walkDecls) =
        match domainPlanOfLevel lvl with
        | Some plan when not (lvl.Elements |> List.exists _.Virtual.IsRealArray) -> walkedRowSubst name lvl plan cg.KernelExpr nameMap
        | _ -> (emptySubst, [])
    let bodyExpr =
        withI64SplitScope (domainPlanOfLevel lvl).IsSome (fun () ->
            if rowReads.IsEmpty then
                (genKernelExprWithReynolds cg.KernelExpr cg.KernelParams
                     false false nameMap paramFinalNames).CppExpr
            else exprToCppWithSubst rowReads nameMap cg.KernelExpr)
    // the rows it reads by this level's index, taken ahead of the loop
    let (rowDecls, bodyExpr) =
        if (domainPlanOfLevel lvl).IsSome || (memoHotBody bodyExpr).IsSome || exprMayWriteIn ctx.DeferredComputations cg.KernelExpr then ([], bodyExpr)
        else hoistRowReads "s" (rangeIndexNames lvl) (vectorsRead nameMap cg.KernelExpr) peels bodyExpr
    let aliasDecls = aliasDecls @ rowDecls
    // OPERAND STREAMS the body reads: the distinct real
    // arrays peeled at this level (a dot reads two; a
    // self-dot `zip(x, x)` reads one pointer and counts as
    // one). Virtual range/reverse slots are index
    // arithmetic, not memory streams, and are not counted.
    let streams =
        lvl.Elements
        |> List.filter (_.Virtual.IsRealArray)
        |> List.map (_.ArrayName)
        |> List.distinct
        |> List.length
    let boundStr = genLoopBoundExpr (compoundArrayNamesOf cg.Bindings) lvl
    let chunkNote =
        if cg.FoldChunk.IsSome
        then [ $"{ind}/* {(ompSuppressedPhrase (ompThreadsSuppressedReason ()))} */" ]
        // G51: the request was refused its team by the
        // outer kernel's totality audit (never silently)
        elif rowViewOuterCensus.IsSome then
            [ $"{ind}/* {(ompSuppressedPhrase rowViewOuterCensus.Value)} */" ]
        // The MAP kernel asked for omp but its licence
        // covers no level of this one-level nest (e.g.
        // `omp(i: 0)`), so no chunk plan exists. This
        // arm never reaches the nest emitter, whose
        // marker would otherwise report it.
        elif cg.OmpRequested then
            let why =
                if ompThreadEmissionEnabled () then "the omp(...) depth licenses no level of this nest"
                else ompThreadsSuppressedReason ()
            [ $"{ind}/* {(ompSuppressedPhrase why)} */" ]
        else []
    match pickBySearchOf ctx callable cg lvl with
    | Some (by, keyCpp, keyExpr) ->
        // A FOLD THAT ENDS WITH ONE CELL'S TUPLE: the place first, in vectors, then the tuple there.
        let storedKey =
            match keyExpr with
            | IRVar (v, _) ->
                lvl.Elements |> List.tryPick (fun e ->
                    if e.ParamVarId = v && e.Virtual.IsRealArray && e.ArrayRank = 1 && irTypeToCpp e.ArrayElemType = keyCpp
                    then Map.tryFind e.ArrayName srcAliases else None)
            | _ -> None
        let seedKey = $"std::get<{by.Component}>({name})"
        let search =
            let call = $"""blade_fold::pick_at<{by.Kind}, {(if by.NanFirst then "true" else "false")}>"""
            match storedKey with
            | Some p -> $"{call}::cells({seedKey}, {p}, (size_t)({boundStr}))"
            | None ->
                let key = (genKernelExprWithReynolds keyExpr cg.KernelParams false false nameMap paramFinalNames).CppExpr
                let pre = peels |> List.map (fun p -> p + " ") |> String.concat ""
                $"{call}::terms<{keyCpp}>({seedKey}, (size_t)({boundStr}), [&](size_t {lvl.IndexName}) -> {keyCpp} {{ {pre}return {key}; }})"
        (foldLanesUsedCell ()).Value <- true
        recordFoldForm name (pickByLabel by) "reduce over a deferred computation (one level); the tuple is built once, at that cell"
        let pre = peels |> List.map (fun p -> p + " ") |> String.concat ""
        Some (
            chunkNote @
            [ $"{ind}/* reduce over computation: {(pickByLabel by)} */"
              $"{ind}{{" ]
            @ (aliasDecls |> List.map (fun s -> ind + "    " + s))
            @ [ $"{ind}    const int64_t __rat = {search};"
                $"{ind}    if (__rat >= 0) {name} = [&](size_t {lvl.IndexName}) -> {elemStr} {{ {pre}return {bodyExpr}; }}((size_t)__rat);"
                $"{ind}}}" ])
    | None ->
    match domainPlanOfLevel lvl with
    | Some plan ->
        genReduceLanesDomain ind name elemStr callable cg chunkNote (cellPtrs |> List.map (fun (_, _, decl) -> decl)) walkDecls peels bodyExpr lvl plan
    | None ->
    match dotClass lvl with
    | Some (kind, ops) ->
        genReduceLanesDotVector ind name wname elemStr chunkNote aliasDecls srcAliases boundStr kind ops
    | None ->
    match pickFoldOf callable elemStr boundStr with
    | Some kind -> genReducePickTerms ind name elemStr chunkNote aliasDecls peels bodyExpr boundStr lvl kind
    | None ->
    match truthFoldOf callable elemStr with
    // `any` / `all` of a condition: the terms are evaluated until a block decides, so none may write or fail
    | Some op when not (exprMayWriteIn ctx.DeferredComputations cg.KernelExpr)
                   && Blade.IRTotality.auditApply resolveCallable (fun id -> Map.tryFind id ctx.DeferredComputations) (fun id -> Map.containsKey id ctx.DeferredComputations) single = Ok () ->
        (foldLanesUsedCell ()).Value <- true
        recordFoldForm name truthFoldLabel "reduce over a deferred computation (one level)"
        Some (
            chunkNote @ [ $"{ind}{{" ] @ (aliasDecls |> List.map (fun s -> ind + "    " + s))
            @ [ $"{ind}    {name} = {(truthFoldTerms op (truthFoldFlag lvl) name boundStr lvl.IndexName peels bodyExpr)};"
                $"{ind}}}" ])
    | _ ->
    match fpReassocSimdOp callable elemStr with
    | Some opStr when (termsFoldChains boundStr).IsSome && (memoHotBody bodyExpr).IsNone && termsSuitChains cg.KernelExpr ->
        genReduceTerms ind name elemStr chunkNote aliasDecls peels bodyExpr boundStr lvl opStr (termsFoldChains boundStr).Value
    | Some opStr ->
        let noChains =
            if (termsFoldChains boundStr).IsSome && (memoHotBody bodyExpr).IsNone then "; no chains: a term is a loop of its own" else ""
        genReduceLanesSimd ind name chunkNote aliasDecls peels bodyExpr boundStr streams lvl opStr noChains
    | None ->
    genReduceLanesKLane ind name wname elemStr chunkNote aliasDecls peels bodyExpr boundStr streams lvl

// A CLOSED-FORM DOMAIN level (docs/plans/structural/06):
// the affine nest over the struct's fields, with the
// licence spent as `omp simd reduction` on the
// INNERMOST field's run -- the contiguous, affine-
// bounded inner loop the band/triangle shapes
// vectorize on. The nest carries no cell counter
// (there is no output to address), which keeps the
// inner loop in OpenMP canonical form. A level that
// also peels a REAL array needs the counter
// (`R.data[__iL]`) and keeps the serial nest.
and private genReduceLanesDomain (ind: string) (name: string) (elemStr: string) (callable: IRCallable) (cg: LoopNestCodeGen) (chunkNote: string list) (cellPtrs: string list) (rowDecls: string list) (peels: string list) (bodyExpr: string) (lvl: LoopIndexBinding) (plan: DomainPlan) : string list option =
    let realOperand = lvl.Elements |> List.exists (_.Virtual.IsRealArray)
    match fpReassocSimdOp callable elemStr with
    | Some opStr when not realOperand ->
        // THE ORDER (domainFoldOrder, the decision the
        // plan line and the LLVM lane read): a BAND under
        // the licence walks diagonal by diagonal -- the
        // expert's `do k = -w, w; do i`, same cells, same
        // per-cell arithmetic, the licensed summation
        // order; the inner run is unit-stride in i and in
        // j = i - k, and a term depending only on i - j is
        // invariant in it, which g++ hoists once inlined.
        // Every other domain keeps the lex nest.
        let order = domainFoldOrder (Some callable) (Some cg.KernelExpr) plan
        // THREADS (bench gap G31): a `where omp` fold
        // kernel, in a build that emits teams.
        let mapSafe = domainMapKernelPure cg.KernelExpr
        let threaded = callable.IsOmpParallel && ompThreadEmissionEnabled () && mapSafe
        // Four diagonals share an inner run (genDomainFoldCpp). The cell is written once per diagonal, so
        // only a small one is: g++ inlines a function called five times only while it is short.
        let jam =
            let rec size (depth: int) (e: IRExpr) : int =
                let mutable n = 0
                iterIRExpr (fun x ->
                    n <- n + 1
                    match x with
                    | CallOfNamed (_, _, _, _) when depth < 3 ->
                        (match x with
                         | IRApp (f, _, _) -> (match resolveCallable f with Some c -> n <- n + size (depth + 1) c.Body | None -> ())
                         | _ -> ())
                    | _ -> ()) e
                n
            match order with
            | DomainDiagonalOrder _ when domainDiagonalGroups () && size 0 cg.KernelExpr <= 80 -> 4
            | _ -> 1
        let walk =
            match order with
            | DomainDiagonalOrder dg ->
                (if jam > 1 then $"{jam} diagonals to a run, " else "") +
                $"band walked by diagonal, k = {(plan.Levels[0].Field)} - {(plan.Levels[1].Field)} in [{dg.KLo}, {dg.KHi}], simd on the {(plan.Levels[0].Field)} run"
            | DomainLexOrder _ -> "affine nest, simd on the innermost field"
        let outerName =
            match order with
            | DomainDiagonalOrder _ -> "the diagonal index k"
            | DomainLexOrder _ -> $"the outermost field {(plan.Levels[0].Field)}"
        if threaded then
            recordOmpConstruct name "omp parallel num_threads(T) + fixed-order combine"
                $"closed-form domain fold ({plan.Name}): {outerName} cut into fixed per-thread blocks (each innermost run cut instead when the team outnumbers its trips)"
            recordFoldForm name $"threaded(fixed blocks over {outerName}, fixed-order combine; simd within each block)" $"reduce over a closed-form domain ({plan.Name}: {walk})"
        else
            recordFoldForm name "simd-reduction" $"reduce over a closed-form domain ({plan.Name}: {walk})"
        // The licence asked for threads this build does not
        // emit: said in the C++, never silently.
        let ompNote =
            if callable.IsOmpParallel && not threaded then
                let why =
                    if not (ompThreadEmissionEnabled ()) then ompThreadsSuppressedReason ()
                    else "the domain map's kernel may assign a capture or emit output (or calls something that may), which a thread team would race on"
                [ $"{ind}/* {(ompSuppressedPhrase why)} */" ]
            else []
        let walkNote =
            match order with
            | DomainDiagonalOrder _ -> "band walked by diagonal (k = i - j)"
            | DomainLexOrder _ -> "affine nest"
        let teamNote = if threaded then ", one team, fixed per-thread blocks, fixed-order combine" else ""
        Some (
            chunkNote @ ompNote @
            [ $"{ind}/* reduce over computation: closed-form domain {plan.Name} ({plan.Card} cells), {walkNote}, omp simd reduction on the innermost run (licensed reorder){teamNote} */" ]
            @ (genDomainFoldCpp lvl plan order jam name elemStr opStr threaded cellPtrs rowDecls peels bodyExpr
               |> List.map (fun s -> ind + s)))
    | _ -> None

// M9 (gap G26): a DOT-CLASS body takes the explicit
// K-lane vector form -- one call over the restrict
// pool aliases, K independent vector accumulators in
// the fixed tree blade_fold_lanes.hpp documents --
// in place of the one-accumulator simd reduction
// below, which GCC never interleaves. The seed is
// folded in through the wrapper, as every arm here
// does; the call's own chains start at +0.
and private genReduceLanesDotVector (ind: string) (name: string) (wname: string) (elemStr: string) (chunkNote: string list) (aliasDecls: string list) (srcAliases: Map<string, string>) (boundStr: string) (kind: FoldVecKind) (ops: string list) : string list option =
    let k = foldVecLanes kind
    let streamsWord = if foldVecStreams kind = 1 then "1 operand stream" else $"{(foldVecStreams kind)} operand streams"
    let ptrs = ops |> List.map (fun nm -> Map.tryFind nm srcAliases |> Option.defaultValue $"{nm}.data")
    let where = "reduce over a deferred computation (one level)"
    // A short literal length: the inline chain, same bits (G678).
    let short = shortFoldAdmission elemStr boundStr
    recordShortFold name kind short where
    let (call, label, shape, boundDecl) =
        match short with
        | Ok n -> (shortFoldCall elemStr n kind ptrs, $"inline chain({n}) {(foldVecKindName kind)}", "ascending from +0, the lane tree's own order at this length", [])
        | Error _ ->
            (foldVecCall elemStr k kind ptrs "__rhi", foldVecLabel kind k, "explicit vector lane tree, licensed reorder",
             [ $"{ind}    const size_t __rhi = {boundStr};" ])
    (foldLanesUsedCell ()).Value <- true
    recordFoldForm name label where
    Some (
        chunkNote @
        [ $"""{ind}/* reduce over computation: {label} ({shape}, {streamsWord}) */"""
          $"{ind}{{" ]
        @ boundDecl
        @ (aliasDecls |> List.map (fun s -> ind + "    " + s))
        @ [ $"{ind}    {name} = {wname}({name}, {call});"
            $"{ind}}}" ])

/// The search a tuple-picking fold becomes (CodeGenExprSupport.foldKernelPickBy): the map answers a tuple written in
/// place, writes nothing, its other components cannot fail (they are evaluated at one cell only), and the key is one
/// of the tuple's parts. The kind, the key's C++ type, and the key's expression.
and private pickBySearchOf (ctx: CodeGenContext) (callable: IRCallable) (cg: LoopNestCodeGen) (lvl: LoopIndexBinding) : (PickBy * string * IRExpr) option =
    match pickByFoldOf callable, cg.KernelExpr with
    | Some (by, keyCpp), IRTuple parts
        when by.Component < parts.Length && (domainPlanOfLevel lvl).IsNone && simdReducibleElem keyCpp
             && not (exprMayWriteIn ctx.DeferredComputations cg.KernelExpr)
             && parts |> List.indexed |> List.forall (fun (k, part) -> k = by.Component || cannotFail part) ->
        Some (by, keyCpp, parts[by.Component])
    | _ -> None

/// The names under which a level's kernel reads the loop's own index: the parameters of its plain ranges from 0.
and private rangeIndexNames (lvl: LoopIndexBinding) : string list =
    lvl.Elements |> List.choose (fun e ->
        match e.Virtual with
        | VirtualRange (None | Some (IRLit (IRLitInt 0L))) -> Some e.ParamName
        | _ -> None)

/// A maximum or minimum over one level's terms: evaluated in order, each once, in blocks, and picked in vectors
/// (blade_fold::pick). The serial chain's bits, so it asks for no licence.
and private genReducePickTerms (ind: string) (name: string) (elemStr: string) (chunkNote: string list) (aliasDecls: string list) (peels: string list) (bodyExpr: string) (boundStr: string) (lvl: LoopIndexBinding) (kind: int) : string list option =
    (foldLanesUsedCell ()).Value <- true
    recordFoldForm name (pickFoldLabel kind) "reduce over a deferred computation (one level)"
    Some (
        chunkNote @
        [ $"{ind}/* reduce over computation: {(pickFoldLabel kind)} */"
          $"{ind}{{" ]
        @ (aliasDecls |> List.map (fun s -> ind + "    " + s))
        @ [ $"{ind}    {name} = {(pickFoldTerms elemStr kind name boundStr lvl.IndexName peels bodyExpr)};"
            $"{ind}}}" ])

/// A licensed (+) or (*) over one level's terms in interleaved chains (blade_fold::terms).
and private genReduceTerms (ind: string) (name: string) (elemStr: string) (chunkNote: string list) (aliasDecls: string list) (peels: string list) (bodyExpr: string) (boundStr: string) (lvl: LoopIndexBinding) (opStr: string) (chains: int) : string list option =
    (foldLanesUsedCell ()).Value <- true
    recordFoldForm name (termsFoldLabel chains) "reduce over a deferred computation (one level)"
    Some (
        chunkNote @
        [ $"{ind}/* reduce over computation: {chains} interleaved chains (licensed reorder) */"
          $"{ind}{{" ]
        @ (aliasDecls |> List.map (fun s -> ind + "    " + s))
        @ [ $"{ind}    {name} = {name} {opStr} {(termsFoldCall elemStr (narrowestCell elemStr lvl) opStr chains boundStr lvl.IndexName peels bodyExpr)};"
            $"{ind}}}" ])

/// A fold over a nest whose levels are plain rectangles: over dense arrays read cell by cell, ONE sweep of their
/// pools (the flat plan of the elementwise maps, CodeGenLoopNest.flatElementwisePlanOf: the pool's order is the
/// nest's), else the outer levels as loops and the innermost as one level's terms. `licensedOp` is the operator of a
/// licensed (+) or (*); None leaves the maximum and minimum folds, whose value no form changes.
and private genReduceNestTerms (ctx: CodeGenContext) (ind: string) (name: string) (elemStr: string) (callable: IRCallable) (single: ApplyInfo) (cg: LoopNestCodeGen) (licensedOp: string option) : string list option =
    let where levels = $"reduce over a deferred computation ({levels})"
    let foldOf (nExpr: string) (idx: string) (prelude: string list) (body: string) =
        match pickFoldOf callable elemStr nExpr, licensedOp, termsFoldChains nExpr with
        | Some kind, _, _ -> Some (pickFoldLabel kind, pickFoldTerms elemStr kind name nExpr idx prelude body)
        | None, Some op, Some b when termsSuitChains cg.KernelExpr ->
            Some (termsFoldLabel b, $"{name} {op} {termsFoldCall elemStr (narrowestCell elemStr (List.last cg.Bindings)) op b nExpr idx prelude body}")
        | _ -> None
    let flat =
        match single.ArrayTypes with
        | first :: _ when cg.Bindings.Length > 1 && not cg.FoldChunk.IsSome ->
            let asMap =
                { cg with
                    FoldWrapper = None; OmpRequested = false
                    OutputType = mkArrayLike { first with ElemType = callable.RetType } }
            flatElementwisePlanOf ctx.StreamedArrays single.ArrayTypes asMap ctx.VarNames 0
            |> Option.filter (fun fp -> fp.AllDense && not fp.ProducerWrites)
        | _ -> None
    match flat with
    | Some fp ->
        let cells = string fp.Cells
        let stored = fp.OperandPools |> List.tryFind (fun p -> fp.Body = $"{p}[__fk]")
        (match pickFoldOf callable elemStr cells, stored with
         | Some kind, Some pool -> Some (pickFoldLabel kind, pickFoldCells elemStr kind name pool cells)
         | _ -> foldOf cells "__fk" [] fp.Body)
        |> Option.map (fun (label, call) ->
            (foldLanesUsedCell ()).Value <- true
            recordFoldForm name label (where $"{cg.Bindings.Length} levels as one sweep of {cells} cells")
            [ $"{ind}/* reduce over computation: {label}, {cg.Bindings.Length} levels as one sweep of the pool */"
              $"{ind}{{" ]
            @ (fp.OperandDecls |> List.map (fun d -> ind + "    " + d))
            @ [ $"{ind}    {name} = {call};"
                $"{ind}}}" ])
    | None ->
    let levels = cg.Bindings
    let inner = List.last levels
    let innerBound = genLoopBoundExpr (compoundArrayNamesOf levels) inner
    // decided before anything is rendered: some kernel emitters register what they emit
    if (foldOf innerBound "" [] "").IsNone then None
    else
    let restrictSites = restrictPeelSites levels
    let mutable currentNames : Map<int, string> = Map.empty
    let mutable paramFinalNames : Map<IRId, string> = Map.empty
    let peelsOf (levelIdx: int) (lvl: LoopIndexBinding) =
        let mutable declared : Map<string, string> = Map.empty
        [ for elem in lvl.Elements do
            let currentName = Map.tryFind elem.ArrayPosition currentNames |> Option.defaultValue elem.ArrayName
            let rawRow = Set.contains (levelIdx, elem.ArrayPosition) restrictSites
            let (peelCode, newName) = genElementBindingPeel rawRow lvl elem currentName
            if Map.tryFind newName declared <> Some peelCode then yield peelCode
            declared <- Map.add newName peelCode declared
            currentNames <- Map.add elem.ArrayPosition newName currentNames
            match elem.Virtual with
            | VirtualRange _ | VirtualReverse -> paramFinalNames <- Map.add elem.ParamVarId elem.ParamName paramFinalNames
            | RealArray -> paramFinalNames <- Map.add elem.ParamVarId newName paramFinalNames ]
    let peels = levels |> List.mapi peelsOf
    let nameMap = paramFinalNames |> Map.fold (fun acc k v -> Map.add k v acc) ctx.VarNames
    let nameMap = withCaptureNames EnclosingNamesWin cg.Captures nameMap
    let body = (genKernelExprWithReynolds cg.KernelExpr cg.KernelParams false false nameMap paramFinalNames).CppExpr
    let (rowDecls, body) = hoistRowReads "s" (rangeIndexNames inner) (vectorsRead nameMap cg.KernelExpr) (List.last peels) body
    foldOf innerBound inner.IndexName (List.last peels) body
    |> Option.map (fun (label, call) ->
        (foldLanesUsedCell ()).Value <- true
        recordFoldForm name label (where $"{levels.Length} levels, the innermost in this form")
        let outer = List.zip levels peels |> List.take (levels.Length - 1)
        let pad k = ind + String.replicate k "    "
        [ $"{ind}/* reduce over computation: {label}, on the innermost of {levels.Length} levels */" ]
        @ (outer |> List.mapi (fun k (lvl, ps) ->
               let bound = genLoopBoundExpr (compoundArrayNamesOf levels) lvl
               [ $"{pad k}for (size_t {lvl.IndexName} = 0; {lvl.IndexName} < {bound}; {lvl.IndexName}++) {{" ]
               @ (ps |> List.map (fun p -> pad (k + 1) + p))) |> List.concat)
        @ (rowDecls |> List.map (fun d -> pad outer.Length + d))
        @ [ $"{pad outer.Length}{name} = {call};" ]
        @ [ for k in outer.Length - 1 .. -1 .. 0 -> pad k + "}" ])

/// The simd-reduction form of genReduceLanesOneLevel.
and private genReduceLanesSimd (ind: string) (name: string) (chunkNote: string list) (aliasDecls: string list) (peels: string list) (bodyExpr: string) (boundStr: string) (streams: int) (lvl: LoopIndexBinding) (opStr: string) (noChains: string) : string list option =
    // SIMD FORM, and the site the two forms differ
    // most sharply at. The peels go INSIDE the
    // vectorized loop (the `prelude`), so the body
    // expression is written straight into it -- no
    // `__rbody` lambda, because there is only ONE
    // index to evaluate it at and nothing to
    // re-render.
    //
    // MEASURED (dot shape, `reduce(<unforced zip>,
    // (+))`, f64, OMP_NUM_THREADS=1, medians over 3
    // processes x 5 reps, `bench\blade`):
    //
    //   n = 10000019 (bandwidth-bound)
    //       serial 8.82 ms  8 lanes 9.32 ms (0.95x)
    //                       simd    5.38 ms (1.64x)
    //   n = 300007 (cache-resident)
    //       serial  224 us  8 lanes  229 us (0.97x)
    //                       simd    58.6 us (3.81x)
    //
    // The lanes are worth NOTHING at this shape in
    // either regime -- they are the permute storm
    // described above -- and 5.4 ms is what a
    // hand-written packed-FMA dot reaches on this
    // machine. The whole gain was sitting behind the
    // marshalling.
    //
    // NO short fallback and no `streams` count: the
    // vectorizer emits its own scalar remainder, and
    // the register-budget rule the lane count exists
    // to apply (`laneCountForStreams`) is about
    // NAMED scalar accumulators -- it has nothing to
    // say about vector-register partials, whose
    // width the compiler picks.
    recordFoldForm name "simd-reduction" ("reduce over a deferred computation (one level)" + noChains)
    Some (
        chunkNote @
        // BLOCK comments on this arm and the lane arm: a
        // kernel-body fold's statements are SPACE-JOINED
        // into a one-line IIFE (corpus loops/467), where
        // a `//` would swallow the rest of the fold.
        [ $"""{ind}/* reduce over computation: accumulator loop (omp simd reduction, licensed reorder, {streams} operand stream{(if streams = 1 then "" else "s")}) */"""
          $"{ind}{{"
          $"{ind}    const size_t __rhi = {boundStr};" ]
        @ (aliasDecls |> List.map (fun s -> ind + "    " + s))
        // the private memo's slot reads: the loop versioned on the slot flags
        // (CodeGenState.memoVersionedLoop), else as written
        @ (memoVersionedLoop (ind + "    ") "__rhi" bodyExpr (fun lo hi body -> fpReassocSimdStmts opStr name lvl.IndexName lo hi peels (fun _ -> body))
           |> Option.defaultWith (fun () ->
               fpReassocSimdStmts opStr name lvl.IndexName "0" "__rhi"
                   peels (fun _ -> bodyExpr)
               |> List.map (fun s -> ind + "    " + s)))
        @ [ $"{ind}}}" ])

/// The K-lane form of genReduceLanesOneLevel, its last.
and private genReduceLanesKLane (ind: string) (name: string) (wname: string) (elemStr: string) (chunkNote: string list) (aliasDecls: string list) (peels: string list) (bodyExpr: string) (boundStr: string) (streams: int) (lvl: LoopIndexBinding) : string list option =
    // K-LANE FORM: the fallback for a licence the simd
    // arm cannot spell (a `comm`-declared kernel, whose
    // combine is a call, or a non-scalar element type).
    // Here the body IS evaluated at K different indices,
    // so it is rendered ONCE into a local
    // `[&](size_t) -> T` lambda and the lanes call it at
    // their own indices; the K copies are the inliner's,
    // not the emitter's. Rendering once is not only
    // smaller text: the kernel emitters are not all pure
    // (some register collected definitions), so emitting
    // the same body twice is a hazard the single render
    // removes.
    let kLanes = laneCountForStreams streams
    let bodyAt (i: string) = $"__rbody({i})"
    let (laneStmts, resultLane) =
        fpReassocLaneStmts kLanes elemStr "__rlane" "__ri" "0" "__rhi" bodyAt
            (fun acc rhs -> $"{acc} = {wname}({acc}, {rhs});")
    recordFoldForm name $"K-lanes({kLanes})" "reduce over a deferred computation (one level)"
    Some (
        chunkNote @
        [ $"""{ind}/* reduce over computation: accumulator loop ({kLanes}-lane, licensed reorder, {streams} operand stream{(if streams = 1 then "" else "s")}) */"""
          $"{ind}{{"
          $"{ind}    const size_t __rhi = {boundStr};" ]
        @ (aliasDecls |> List.map (fun s -> ind + "    " + s))
        @ [ $"""{ind}    auto __rbody = [&](size_t {lvl.IndexName}) -> {elemStr} {{ {(peels |> String.concat " ")} return {bodyExpr}; }};"""
            $$"""{{ind}}    if (__rhi < (size_t){{kLanes}}) {"""
            // Below K elements there is nothing to
            // interleave: the serial chain verbatim -- the
            // same bodies, folded in the same ascending
            // order into the same seeded accumulator, hence
            // the same double the nest below produces.
            $$"""{{ind}}        for (size_t __ri = 0; __ri < __rhi; __ri++) {"""
            $"{ind}            {name} = {wname}({name}, __rbody(__ri));"
            $$"""{{ind}}        }"""
            $$"""{{ind}}    } else {""" ]
        @ (laneStmts |> List.map (fun s -> ind + "        " + s))
        @ [ $"{ind}        {name} = {wname}({name}, {resultLane});"
            $$"""{{ind}}    }"""
            $"{ind}}}" ])

/// The fold nest of genReduceComputeSingleLeaf (its foldNestLines): the lane form when one applies, else the
/// ordinary nest with its census lines.
and private genReduceFoldNestLines (ctx: CodeGenContext) (ind: string) (name: string) (elemStr: string) (seedStr: string) (callable: IRCallable) (cg: LoopNestCodeGen) (wrapperLines: string list) (mapBodyWrites: bool) (foldFailRefusal: string option) (orbitWhy: string option) (scatterPlan: (Blade.OrbitFold.StrictPlan * string) option) (rowViewLines: string list option) (rowViewOuterCensus: string option) (isDomainFold: bool) (laneLines: unit -> string list option) : string list =
    // A `where omp` fold kernel over a closed-form domain whose
    // threaded form (genDomainFoldCpp, G31, in the lane arm above)
    // declined: the thread half of the licence is dropped -- never
    // silently, and exactly once (the Path B note below stays quiet
    // for a domain nest, which is never chunked). A FUNCTION:
    // ompSuppressedPhrase records the census line as it renders.
    let domainOmpNote () =
        if callable.IsOmpParallel && isDomainFold then
            let why =
                if foldKernelReproVetoed callable then
                    "fold kernel is `where repro` (the operation order is the contract; reorder licence vetoed)"
                elif not (fpReassocEnabled ()) then fpReproReason ()
                else "a closed-form domain fold has a thread-level form only for a builtin `+`/`*` reduction of a scalar over the domain's own map (this fold's kernel, element type or operands do not qualify)"
            [ ind + "/* " + ompSuppressedPhrase why + " */" ]
        else []
    let lane = laneLines ()
    wrapperLines
    @ [$"{ind}{elemStr} {name} = {seedStr};"]
    @ (match lane with
       | Some ls -> ls
       | None ->
           let domainNote = domainOmpNote ()
           // What the ordinary nest makes of this fold, for
           // `blade plan` (the lane arm records its own).
           let rowSlotsForm =
               match cg.FoldChunk with
               | Some { ChunkForm = ChunkRowSlots (rows, _) } when ompThreadEmissionEnabled () ->
                   Some $"threaded complete rows (repro): {rows} row folds into indexed slots, the outer chain serial in ascending order from its seed"
               | _ -> None
           let form =
               if mapBodyWrites then "serial (the map kernel writes a captured binding: its evaluations are ordered side effects; no lane, simd or thread form)" elif foldFailRefusal.IsSome then foldReassocSerialForm foldFailRefusal.Value
               elif not (foldReorderLicensed callable) then unlicensedFoldForm callable
               elif rowSlotsForm.IsSome then rowSlotsForm.Value
               elif not (fpReassocEnabled ()) then "serial (repro)"
               elif cg.FoldChunk.IsSome && ompThreadEmissionEnabled () then
                   (match cg.FoldChunk.Value.ChunkForm with
                    | ChunkSimd _ -> "threaded(Path B chunks, simd-reduction within each chunk)"
                    | ChunkSerial why -> $"threaded(Path B chunks, serial within each chunk: {why})"
                    // unreachable: the producer plans rows only in a repro build
                    | ChunkRowSlots _ -> "threaded complete rows")
               elif cg.Bindings.Length <> 1 then
                   "serial (multi-level nest: no lane or simd form for a fold over a nest yet)"
               elif (domainPlanOfLevel (List.head cg.Bindings)).IsSome then
                   "serial (closed-form domain: affine nest; the fold kernel has no simd reduction operator, or a real array rides the level)"
               else "serial (head level is not a plain rectangular sweep)"
           let formWhere =
               match rowSlotsForm, cg.FoldChunk with
               | Some _, Some { ChunkForm = ChunkRowSlots (_, cells) } ->
                   // The orbit fold's own decline, when this is a
                   // logical walk over a compact array: the rows
                   // threaded here are that walk's (BLADE_ORBIT_FOLD=0
                   // keeps the walk; it does not keep it serial).
                   let walk =
                       match orbitWhy with
                       | Some why -> $"; rows of the logical walk (orbit-class fold not taken: {why})"
                       | None -> ""
                   let serialLanes = if scatterPlan.IsSome then Blade.OrbitFold.scatterServesSerialMarker else ""
                   $"reduce over a deferred computation (one level, Path B partition; {cells} inner fold steps; each row's fold is its own serial chain on one thread{walk}){serialLanes}"
               | _ -> "reduce over a deferred computation"
           match rowSlotsForm, rowViewLines with
           // G51: a taken row-slot form over row-view folds
           // carries what its rows are and the audit matrix.
           | Some _, Some extra ->
               recordCodegenDecision "fold-form" name Blade.Effects.Applied
                   ([ $"fold form: {form}"; formWhere ] @ extra)
           | _ -> recordFoldForm name form formWhere
           // A `where omp` FOLD kernel that got no chunk plan
           // (`chunkable` declined) reaches the nest with
           // nothing that says so: the nest's own marker reads
           // the MAP's request, and the FoldChunk lines need a
           // plan. Census line for exactly that case.
           let unchunkedNote =
               if callable.IsOmpParallel && cg.FoldChunk.IsNone && not isDomainFold then
                   let why =
                       if foldKernelReproVetoed callable then
                           "fold kernel is `where repro` (the operation order is the contract; reorder licence vetoed)"
                       elif mapBodyWrites then
                           "the map kernel writes a captured binding; a fold licence does not make the map's body race-safe (Path B would run it on a team)"
                       elif rowViewOuterCensus.IsSome then rowViewOuterCensus.Value
                       elif foldFailRefusal.IsSome then foldReassocOmpReason foldFailRefusal.Value
                       else
                           foldAssocRefusal callable
                           |> Option.defaultValue "the fold's outermost level is not a plain rectangular sweep, so it cannot be chunked per thread (Path B)"
                   // BLOCK form: a kernel-body fold's lines are
                   // space-joined into a one-line IIFE.
                   [ $"{ind}/* {(ompSuppressedPhrase why)} */" ]
               else []
           domainNote @ unchunkedNote
           @ withI64SplitScope isDomainFold (fun () -> genLoopNest cg ctx.VarNames ctx.Indent))

/// The ordered orbit scatter, taken by genReduceComputeSingleLeaf.
and private genReduceScatterTaken (ctx: CodeGenContext) (ind: string) (name: string) (ctx': CodeGenContext) (callable: IRCallable) (mapLicensesOuter: bool) (rowSlotWhy: string option) (rowSlotsYielded: bool) (orbitWhy: string option) (sp: Blade.OrbitFold.StrictPlan) (gName: string) : string list * CodeGenContext =
    // A thread request on the walk's fold or map is not
    // spent by the scatter (its chains thread only as a
    // wavefront): the census marker says why.
    // EVERY level's request (fold and map kernels, outer
    // and inner): the nested walk this replaces is where an
    // inner request would have been reported.
    let requests =
        let rs = Blade.OrbitFold.scatterThreadRequests sp
        if mapLicensesOuter && not (rs |> List.contains "level 1's map") then "level 1's map" :: rs else rs
    let requestedAt = $"""requested at: {String.concat ", " requests}"""
    let ompNote =
        if requests.IsEmpty then None
        elif not (ompThreadEmissionEnabled ()) then Some $"{ompThreadsSuppressedReason ()} ({requestedAt})"
        else
            let g35 =
                match rowSlotWhy with
                | _ when rowSlotsYielded -> Blade.OrbitFold.rowSlotsYieldedCensus
                | Some why -> $"the threaded complete-row form declined: {why}"
                | None -> "no threaded complete-row form applies"
            let build =
                if fpReproEnabled () then fpReproReason ()
                else "the walk's folds carry no reorder licence"
            let g35 = if callable.IsOmpParallel || mapLicensesOuter then g35 else "no outer-level request for the threaded complete-row form"
            Some $"{build}; the ordered orbit scatter runs serially (its chains thread only as a wavefront; {g35}; {requestedAt})"
    (genOrbitScatterCpp ctx ind name gName sp orbitWhy ompNote, ctx')

/// The L1 BLAS dot of genReduceComputeSingleLeaf (the fold nest when the operands are not nest arrays).
and private genReduceBlasDot (ind: string) (name: string) (elemStr: string) (seedStr: string) (cg: LoopNestCodeGen) (call: Blade.LinAlgPatterns.LinAlgCall) (entry: string) (foldNestLines: unit -> string list) : string list =
    let nameOf role =
        call.NestOperands
        |> List.tryPick (fun (r, src) ->
            if r <> role then None
            else match src with
                 | Blade.LinAlgPatterns.FromNestArray n -> Some n
                 | _ -> None)
    match nameOf Blade.LinAlgPatterns.RoleA,
          nameOf Blade.LinAlgPatterns.RoleB with
    | Some xName, Some yName ->
        (linalgUsedCell ()).Value <- true
        recordFoldForm name "blas-dot" "reduce over a deferred computation (L1 dispatch)"
        let nExtent =
            genLoopBoundExpr (compoundArrayNamesOf cg.Bindings)
                             (List.head cg.Bindings)
        // BLOCK comment -- see materializeGramForm's note.
        [ $"{ind}/* linalg dispatch: dot({xName}, {yName}) = reduce({xName} * {yName}, (+)) */ {elemStr} {name} = {entry}({nExtent}, {xName}.data, {yName}.data, {seedStr});" ]
    | _ -> foldNestLines ()

/// A fused tree of genReduceComputeNest: one merged nest, one accumulator per leaf.
and private genReduceComputeFusedTree (ctx: CodeGenContext) (ind: string) (name: string) (ctx': CodeGenContext) (callable: IRCallable) (wrapperLines: string list) (wname: string) (elemStr: string) (seedStr: string) (seedExpr: IRExpr) (foldCg: ApplyInfo -> string -> LoopNestCodeGen) (infos: ApplyInfo list) : string list * CodeGenContext =
    // Fused tree: ONE merged nest, one scalar accumulator per
    // leaf. Each leaf accumulates at its OWN depth from its
    // OWN arrays (genFusedLoopNest staggers mixed-arity
    // trees), so incompatible loop structures are a loud
    // diagnostic, never silently-shared loops.
    let leafNames = infos |> List.mapi (fun i _ -> $"{name}_{i}")
    let leafCgs = infos |> List.mapi (fun i info -> foldCg info (leafNames[i]))
    // A fused fold writes shared scalar accumulators, which race
    // under any parallel/device backend (omp reduction clauses
    // and device reductions are the future upgrade). Reject a
    // device leaf loudly; host leaves fold serially.
    let deviceLeaf = infos |> List.tryPick (fun info ->
        match classifyLeafBackend info with
        | BkCuda _ -> Some "cuda" | BkMpi -> Some "mpi" | _ -> None)
    // (legs over run-time ranges of their own have their lengths compared before the nest,
    // reduceFoldCoIterationGuards, as a reduction join's legs have)
    let mergeable =
        let overHeldRange (info: ApplyInfo) = info.Arrays |> List.exists (fun a -> a.IsIRRange && (emission ()).Handoffs.ReduceRangeHolders.ContainsKey a)
        match checkMergeCompatible leafCgs with
        | Error _ when infos |> List.forall overHeldRange -> checkJoinCompatible leafCgs
        | known -> known
    match mergeable, deviceLeaf with
    | _, Some bk ->
        (codegenError ctx ind ($"reduce over a fused computation with a {bk} leaf: device/parallel reductions over a fused tree are not supported yet -- force the leaf with |> compute and reduce the array"), ctx')
    | Error reason, _ ->
        (codegenError ctx ind ($"reduce over a fused computation: cannot fuse the leaves into one loop nest: {reason}"), ctx')
    | Ok _, None ->
        // THE SHARED SEED, ONCE (gap G277): one kernel, one seed,
        // k leaf accumulators. The seed is evaluated ONCE, here,
        // after the operand forcing and the seed-read forces, and
        // every leaf starts from that value -- the interpreter's
        // contract (forceReduceComputeBody's memoized seed). An
        // atom (`fusedSeedRepeatable`) keeps its per-leaf text:
        // nothing runs between the declarations, so its k
        // evaluations are one value, and the emission stays as it
        // was. The threaded join reads the same accumulators.
        let (seedDecl, leafSeed) =
            if fusedSeedRepeatable seedExpr then ([], seedStr)
            else
                let sn = avoidUserSpelled $"{name}__seed"
                ([ $"{ind}const {elemStr} {sn} = {seedStr};" ], sn)
        let declCode =
            seedDecl @ (leafNames |> List.map (fun ln -> $"{ind}{elemStr} {ln} = {leafSeed};"))
        let (sm, sp, sNew) = streamedNestSetup ctx.StreamedArrays ind leafCgs
        registerStreamBufDecls sNew
        // VECTORIZED FOLD form ("omp implies simd", 2026-10-17):
        // the shared kernel's licence, spent as ONE
        // `omp simd reduction` over every leaf's accumulator.
        let effects () =
            joinEffectAudit ctx.DeferredComputations
                (infos |> List.mapi (fun i info -> ($"leaf {i}'s map kernel", info)))
                [ ("the join's fold kernel", callable) ]
        let simdPlan =
            match effects () with
            | Error why -> Error why
            | Ok () -> fusedFoldSimdPlan sm leafCgs (leafNames |> List.map (fun ln -> (ln, callable, elemStr)))
        let (simdFold, form) =
            match simdPlan with
            | Ok p -> (Some p, "simd-reduction")
            | Error _ when not (fpReassocEnabled ()) ->
                (None, $"serial (repro): {leafNames.Length} ascending original chains")
            | Error why -> (None, why)
        // THE THREADED JOIN (G7): the request is the shared fold
        // kernel's `where omp`, or a leaf map's `omp(...)` that
        // covers the outer level (it selects the traversal; it
        // licenses no leg). Each leg's licence is the shared
        // kernel's own, checked per leg all the same.
        let request =
            if callable.IsOmpParallel then Some "the join's fold kernel (`where omp`)"
            elif leafCgs |> List.exists (fun cg -> cg.OmpRequested && (match cg.Bindings with h :: _ -> h.IsParallel | [] -> false)) then
                Some "a leaf map's `omp(...)` covering the outer level (it selects the traversal; it licenses no leg)"
            else None
        let joinThread =
            joinedFoldThreadPlan (sanitizeCppName name) request simdPlan
                (leafNames |> List.map (fun ln -> (ln, callable, elemStr, leafSeed, wname)))
                (fun () ->
                    match effects () with
                    | Error why -> Error why
                    | Ok () ->
                    joinThreadAudit ctx.DeferredComputations
                        (infos |> List.mapi (fun i info -> ($"leaf {i}'s map kernel", info)))
                        [ ("the join's fold kernel", callable) ])
        // One level, every leg with a form of its own: interleaved chains.
        let inChains =
            match joinThread, effects () with
            | Some (Ok _), _ | _, Error _ -> None
            | _ -> joinInChains sm leafCgs (leafNames |> List.map (fun ln -> (ln, callable, elemStr, wname))) ctx.VarNames ctx.Indent
        (match joinThread with
         | Some (Ok plan) -> recordFoldForm name (joinedFoldForm plan) $"fused fold over {leafNames.Length} leaves (one traversal, one team)"
         | _ -> recordFoldForm name (match inChains with Some (label, _) -> label | None -> form) $"fused fold over {leafNames.Length} leaves (one traversal)")
        // A `where omp` on the shared kernel that did not get the
        // team: the thread half is declined -- never silently --
        // with the first failed condition.
        let ompNote =
            match joinThread with
            | Some (Error why) when callable.IsOmpParallel ->
                [ ind + "/* " + ompSuppressedPhrase why + " */" ]
            | _ -> []
        let loopCode =
            sp @ ompNote
            @ (match inChains with
               | Some (_, lines) -> lines
               | None -> genFusedLoopNestStreamedJoined simdFold joinThread sm leafCgs ctx.VarNames ctx.Indent false None)
        let tupleLine = $"""{ind}auto {name} = std::make_tuple({(leafNames |> String.concat ", ")});"""
        // Destructure sub-bindings resolve through TupleChildren
        // straight to the accumulator names (the fusion-tree
        // convention) -- never through std::get on the nested type.
        let ctxOut = { ctx' with TupleChildren = Map.add name leafNames ctx'.TupleChildren }
        (wrapperLines @ declCode @ loopCode @ [tupleLine], ctxOut)



/// REDUCTION JOIN (docs/plan-reduction-joins.md): k reductions, one traversal,
/// a flat tuple of k accumulators. The shape is the fused tree's -- one merged
/// nest, one scalar accumulator per leaf, `make_tuple` at the end -- with two
/// things the shared-fold tree does not have:
///
///   PER-LEG FOLDS. Each leg brings its own kernel wrapper, its own seed, and
///   its own accumulator type, because a join's legs are independent
///   reductions (`prodsum` folds `(+)` from 0; `reduce(x, max, -inf)` folds a
///   lambda from a user seed) that only agree on WHERE they iterate.
///
///   SHARING BY NAMING. A leg operand that is a named DEFERRED map -- `let ct
///   = cos <@> ph`, never forced -- becomes a per-iteration `const` computed
///   ONCE in the joint nest, and every leg reading that name reads the local.
///   The declaration is the NAME: nothing is deduced about what the legs
///   compute, only that they spell the same binding. A `|> compute`d operand
///   is an array and keeps today's behavior (read from memory).
///
/// The rewrite that makes sharing work is small and local: a consumer leg's
/// deferred operand slot is repointed at the deferred map's OWN source array
/// (so the level's extent and peel name exist in C++, and dedup with the share
/// leaf's peel), and the kernel param that slot bound is substituted for a
/// reference to the deferred binding -- whose emitted name is exactly the
/// shared local's. Nothing else in the nest emitter needs to know.
and genReduceJoinCore (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder)
                      (compExpr: IRExpr) (kernelExprs: IRExpr list) (seedExprs: IRExpr list)
                      : string list * CodeGenContext =
    let ind = indentStr ctx
    let name = bindingCppName binding
    // WALKER: spine -- follows a deferred-alias chain; default = the node, safe because collectLeaves treats it as a leaf
    let rec resolveDeferred e =
        match e with
        | IRVar (id, _) ->
            (match Map.tryFind id ctx.DeferredComputations with
             | Some d -> resolveDeferred d
             | None -> e)
        | _ -> e
    // A leaf that is a NAMED deferred map keeps its id beside the resolved
    // apply: `reduce(e, (+))` next to `prodsum(e, v)` is the sharing
    // declaration read from the leg's side (docs/plans/structural/03, D2),
    // and the id is what ties this leg to the share leaf the slot declares.
    // WALKER: spine -- join leaves (named apply keeps its id); default [(other, None)] = "an unnamed leaf", safe because genReduceJoinCore refuses unless every leaf is an apply
    let rec collectLeaves e =
        match e with
        | IRVar (id, _) when Map.containsKey id ctx.DeferredComputations ->
            (match resolveDeferred e with
             | IRFusion _ as f -> collectLeaves f
             | IRApplyCombinator _ as a -> [(a, Some id)]
             | other -> [(other, None)])
        | IRFusion (l, r) -> collectLeaves l @ collectLeaves r
        | other -> [(other, None)]
    let leafPairs = collectLeaves compExpr
    let leaves = leafPairs |> List.map fst
    let leafVarIds = leafPairs |> List.map snd
    let infos = leaves |> List.choose (function IRApplyCombinator i -> Some i | _ -> None)
    let ctx' = addVarName binding.Id name ctx
    if infos.Length <> leaves.Length || infos.Length <> kernelExprs.Length then
        (codegenError ctx ind "reduction join: every leg must resolve to an unforced kernel application (typechecker or IR bug if not)", ctx')
    else
    let unsupportedInput =
        infos |> List.exists (fun info ->
            info.ArrayTypes |> List.exists (fun at ->
                at.IndexTypes |> List.exists (fun ix ->
                    isRaggedFamilyKind ix.IxKind || ix.IxKind = IxKDepInner
                    || ix.IxKind = IxKGroupOuter || ix.IxKind = IxKCompound)))
    if unsupportedInput then
        (codegenError ctx ind "reduction join over ragged/grouped/compound inputs is not supported yet -- force the legs with |> compute and reduce the arrays", ctx')
    else
    let deviceLeaf =
        infos |> List.tryPick (fun info ->
            match classifyLeafBackend info with
            | BkCuda _ -> Some "cuda" | BkMpi -> Some "mpi" | _ -> None)
    match deviceLeaf with
    | Some bk ->
        (codegenError ctx ind ($"reduction join with a {bk} leg: device/parallel reductions over a joined traversal are not supported yet -- force the leg with |> compute and reduce the array"), ctx')
    | None ->
    let callables = kernelExprs |> List.map resolveCallable
    if callables |> List.exists (fun c -> match c with Some cb -> cb.Params.Length <> 2 | None -> true) then
        (codegenError ctx ind "reduction join: every leg's fold kernel must resolve to a binary callable (typechecker or IR bug if not)", ctx')
    else
    let callables = callables |> List.map Option.get
    // ---- SHARED DEFERRED OPERANDS -----------------------------------------
    // A leg operand that resolves (through the binding) to another unforced
    // apply. Distinct ids, in first-use order: that order is the order the
    // share leaves are emitted in, and a shared value must be declared before
    // the leg that reads it.
    let deferredOperand (e: IRExpr) : (IRId * ApplyInfo) option =
        match e with
        | IRVar (id, _) ->
            (match Map.tryFind id ctx.DeferredComputations with
             | Some (IRApplyCombinator dinfo) -> Some (id, dinfo)
             | _ -> None)
        | _ -> None
    // Per leg, in traversal order: the leg's own leaf when it is a named map
    // (collectLeaves), then its operand slots. A slot operand is always a
    // share (that is how a deferred slot gets a C++ definition at all); a
    // leaf name is a share only when the join spells it at least twice -- as
    // a leaf again or as a slot -- so a leg that merely folds a named map on
    // its own keeps today's inlined nest.
    let leafDeferred (v: IRId option) : (IRId * ApplyInfo) option =
        v |> Option.bind (fun id ->
            match Map.tryFind id ctx.DeferredComputations with
            | Some (IRApplyCombinator di) -> Some (id, di)
            | _ -> None)
    let leafShares = leafVarIds |> List.choose leafDeferred
    let slotShares = infos |> List.collect (fun info -> info.Arrays |> List.choose deferredOperand)
    let spelled (id: IRId) =
        (leafShares |> List.filter (fun (i, _) -> i = id) |> List.length)
        + (slotShares |> List.filter (fun (i, _) -> i = id) |> List.length)
    let sharedIds =
        List.zip leafVarIds infos
        |> List.collect (fun (lv, info) ->
            (match leafDeferred lv with
             | Some (id, di) when spelled id >= 2 -> [(id, di)]
             | _ -> [])
            @ (info.Arrays |> List.choose deferredOperand))
        |> List.fold (fun acc (id, di) -> if acc |> List.exists (fun (i, _) -> i = id) then acc else acc @ [(id, di)]) []
    let badShare =
        sharedIds |> List.tryPick (fun (id, di) ->
            let who = Map.tryFind id ctx.VarNames |> Option.defaultValue "<anon>"
            if di.Arrays.IsEmpty then
                Some ($"shared deferred operand '{who}' has no array source to take its traversal from")
            // A deferred map OVER a deferred map: the share leaf would name an
            // operand that has no C++ definition either. One level only.
            elif di.Arrays |> List.exists (fun a -> (deferredOperand a).IsSome) then
                Some ($"shared deferred operand '{who}' reads another deferred computation; only one level of sharing is supported")
            else None)
    // A shared map OVER another deferred map (loops/773, 847: before decision 6 a kernel's
    // capture prelude had forced the inner one under its own name, L18): the inner map is
    // an OPERAND of the shared one, read whole when the join evaluates it, so it is
    // evaluated PRIVATELY here -- into a temporary the shared map's operand slot then names
    // (`inner |> compute`; the inner map stays deferred and does not print) -- and the one
    // level of sharing holds. It used to end in BL7004.
    let innerShared =
        sharedIds |> List.collect (fun (_, di) -> di.Arrays |> List.choose deferredOperand |> List.map fst) |> List.distinct
    if not innerShared.IsEmpty then
        let (tmpCode, ctxT, swap) =
            innerShared |> List.fold (fun (code, c: CodeGenContext, sw: Map<IRId, IRExpr>) iid ->
                let ty = inferExprType (IRVar (iid, inferExprType c.DeferredComputations[iid]))
                let tmp : IRBinding =
                    { Id = builder.FreshId(); Name = $"{name}__jin{iid}"; Type = ty; Value = IRCompute (IRVar (iid, ty)); IsConst = true; IsMutable = false }
                let (lines, c') = genBinding c tmp builder
                (code @ lines, c', Map.add iid (IRVar (tmp.Id, ty)) sw)) ([], ctx, Map.empty)
        let swapArr (a: IRExpr) = match a with IRVar (aid, _) when swap.ContainsKey aid -> swap[aid] | a -> a
        let ctxS =
            sharedIds |> List.fold (fun (c: CodeGenContext) (sid, di) ->
                { c with DeferredComputations = Map.add sid (IRApplyCombinator { di with Arrays = List.map swapArr di.Arrays }) c.DeferredComputations }) ctxT
        let (code, ctxR) = genReduceJoinCore ctxS binding builder compExpr kernelExprs seedExprs
        (tmpCode @ code, ctxR)
    else
    match badShare with
    | Some reason ->
        (codegenError ctx ind ($"reduction join: {reason} -- force it with |> compute and join over the array"), ctx')
    | None ->
    let sharedName (id: IRId) = Map.tryFind id ctx.VarNames |> Option.defaultValue ($"__jshr{id}")
    let arrayNamesOf (info: ApplyInfo) =
        info.Arrays |> List.mapi (fun i arr ->
            match arr with
            | IRVar (id, _) ->
                (match sharedIds |> List.tryFind (fun (sid, _) -> sid = id) with
                 // A deferred operand keeps the SOURCE array's name: the slot
                 // has already been repointed at it below.
                 | Some (_, di) ->
                    (match di.Arrays.Head with
                     | IRVar (srcId, _) -> Map.tryFind srcId ctx.VarNames |> Option.defaultValue ($"arr{i}")
                     | _ -> $"arr{i}")
                 | None -> Map.tryFind id ctx.VarNames |> Option.defaultValue ($"arr{i}"))
            | IRRange _ -> reduceRangeName i arr
            | IRVirtualReverse _ -> $"__rev{i}"
            | _ -> $"arr{i}")
    /// Repoint every deferred operand slot at the deferred map's own leading
    /// source array, so the level's bound and peel name exist in C++ (and
    /// dedup with the share leaf's identical peel). Which slots were repointed
    /// is returned, so the kernel params they bound can be substituted.
    let repoint (info: ApplyInfo) : ApplyInfo * (int * IRId) list =
        let mutable moved = []
        let arrays =
            info.Arrays |> List.mapi (fun pos a ->
                match deferredOperand a with
                | Some (id, di) ->
                    moved <- moved @ [(pos, id)]
                    di.Arrays.Head
                | None -> a)
        let arrayTypes =
            info.ArrayTypes |> List.mapi (fun pos t ->
                match List.tryItem pos info.Arrays |> Option.bind deferredOperand with
                | Some (_, di) -> (match List.tryHead di.ArrayTypes with Some dt -> dt | None -> t)
                | None -> t)
        ({ info with Arrays = arrays; ArrayTypes = arrayTypes }, moved)
    /// Replace every reference to `fromId` with `toExpr`, everywhere.
    let rec substVar (fromId: IRId) (toExpr: IRExpr) (e: IRExpr) : IRExpr =
        match e with
        | IRVar (id, _) when id = fromId -> toExpr
        | ExprShape (children, rebuild) ->
            if children.IsEmpty then e else rebuild (children |> List.map (substVar fromId toExpr))
    // ---- Share leaves ------------------------------------------------------
    let shareCgs =
        sharedIds |> List.map (fun (id, di) ->
            let shName = sanitizeCppName (sharedName id)
            let elemCpp =
                match inferExprType (IRApplyCombinator di) with
                | ArrayElem at -> elemTypeToCpp at.ElemType
                | IRTScalar et -> primTypeToCpp et
                | t -> irTypeToCpp t
            let cg = routeKernelBodyThroughCall di (buildLoopNestCodeGen di (arrayNamesOf di) shName builder)
            { cg with ShareDecl = Some elemCpp })
    // ---- Leg leaves --------------------------------------------------------
    // One wrapper per leg, never deduplicated: two legs folding the same
    // operator get two identical lambdas, which costs a line of text and keeps
    // the wrapper name a pure function of the leg index.
    let wrappers =
        callables |> List.mapi (fun i cb -> genCallableWrapper ctx.VarNames ($"{name}_j{i}") cb)
    let wnames = wrappers |> List.map snd
    let sharedElemTy (id: IRId) =
        match sharedIds |> List.tryFind (fun (sid, _) -> sid = id) with
        | Some (_, di) ->
            (match inferExprType (IRApplyCombinator di) with
             | ArrayElem at -> at.ElemType
             | t -> t)
        | None -> IRTScalar ETFloat64
    let leafNames = infos |> List.mapi (fun i _ -> $"{name}_{i}")
    // A leg whose fold kernel may write keeps the join's run-time bounds in the
    // loop header (hoistNestBounds), as a fold of its own does.
    let foldWrites (i: int) =
        if callableMayWrite callables[i] then Some "the fold kernel writes a captured binding (its applications are ordered side effects)"
        else None
    let leafCgs =
        List.mapi (fun i (info: ApplyInfo) ->
            match leafVarIds[i] |> Option.bind (fun sid -> sharedIds |> List.tryFind (fun (s, _) -> s = sid)) with
            | Some (sid, di) ->
                // This leg's traversal IS the shared map: the same nest as the
                // share leaf (its peels dedup with the share's), whose per-cell
                // value is the share local itself -- `acc = wrap(acc, <share>)`,
                // never a second spelling of the producer.
                let cg0 = routeKernelBodyThroughCall di (buildLoopNestCodeGen di (arrayNamesOf di) (leafNames[i]) builder)
                { cg0 with KernelExpr = IRVar (sid, sharedElemTy sid)
                           OutputType = callables[i].RetType
                           FoldWrapper = Some (wnames[i])
                           FoldOmpDecline = foldWrites i }
            | None ->
            let (info', moved) = repoint info
            let cg0 = routeKernelBodyThroughCall info' (buildLoopNestCodeGen info' (arrayNamesOf info') (leafNames[i]) builder)
            // Every param bound by a repointed slot now reads the SHARED local
            // instead of the source cell. The deferred binding's own id renders
            // through ctx.VarNames as exactly the share leaf's output name.
            let kernelExpr =
                moved |> List.fold (fun body (pos, sid) ->
                    let paramIds =
                        cg0.Bindings
                        |> List.collect (_.Elements)
                        |> List.filter (fun el -> el.ArrayPosition = pos)
                        |> List.map (_.ParamVarId)
                    paramIds |> List.fold (fun acc pid ->
                        substVar pid (IRVar (sid, sharedElemTy sid)) acc) body) cg0.KernelExpr
            { cg0 with KernelExpr = kernelExpr
                       OutputType = callables[i].RetType
                       FoldWrapper = Some (wnames[i])
                       FoldOmpDecline = foldWrites i })
            infos
    match checkJoinCompatible (shareCgs @ leafCgs) with
    | Error reason ->
        (codegenError ctx ind ($"reduction join: cannot fold the legs in one traversal: {reason}"), ctx')
    | Ok _ ->
        let wrapperLines = wrappers |> List.collect fst |> List.map (fun s -> ind + s)
        let elemStrs =
            callables |> List.map (fun cb ->
                match cb.RetType with
                | IRTScalar et -> primTypeToCpp et
                | t -> irTypeToCpp t)
        // Each leg's ORIGINAL seed, rendered once and evaluated once, in leg
        // order, before the traversal (and before any team).
        let seedStrs = seedExprs |> List.map (exprToCppCtx ctx)
        let declCode =
            List.mapi (fun i ln ->
                $"{ind}{elemStrs[i]} {ln} = {seedStrs[i]};") leafNames
        let allCgs = shareCgs @ leafCgs
        match tryGenRank1StreamJoin ctx binding infos sharedIds leafVarIds callables seedExprs allCgs with
        | Some (Error why) ->
            recordCodegenDecision "stream-terminal" binding.Name (Blade.Effects.Declined why)
                [ "rank1-zarr-joined-scalars: complete admission failed; no producer/storage omission" ]
            (codegenError ctx ind ($"rank-1 streamed reduction join: {why} -- bind with .read for a resident fallback"), ctx')
        | Some (Ok loopCode) ->
            recordFoldForm name "serial: independent original ascending seeded chains" "rank1-zarr-joined-scalars (one arithmetic block loop)"
            let tupleLine = $"""{ind}auto {name} = std::make_tuple({(leafNames |> String.concat ", ")});"""
            let ctxOut = { ctx' with TupleChildren = Map.add name leafNames ctx'.TupleChildren }
            (wrapperLines @ declCode @ loopCode @ [tupleLine], ctxOut)
        | None ->
        let (sm, sp, sNew) = streamedNestSetup ctx.StreamedArrays ind allCgs
        registerStreamBufDecls sNew
        // VECTORIZED FOLD form for the join ("omp implies simd", 2026-10-17):
        // every leg's licence, spent as ONE `omp simd reduction` clause over
        // all the accumulators (gate: `fusedFoldSimdPlan`).
        let effects () =
            joinEffectAudit ctx.DeferredComputations
                ((infos |> List.mapi (fun i info -> ($"leg {i}'s map kernel", info)))
                 @ (sharedIds |> List.map (fun (id, di) -> ($"shared producer '{sharedName id}'", di))))
                (callables |> List.mapi (fun i cb -> ($"leg {i}'s fold kernel", cb)))
        let simdPlan =
            match effects () with
            | Error why -> Error why
            | Ok () -> fusedFoldSimdPlan sm allCgs (List.zip3 leafNames callables elemStrs)
        let (simdFold, form) =
            match simdPlan with
            | Ok p -> (Some p, "simd-reduction")
            | Error _ when not (fpReassocEnabled ()) ->
                (None, $"serial (repro): {leafNames.Length} ascending original chains")
            | Error why -> (None, why)
        // THE THREADED JOIN (G7): the request is a leg's fold kernel `where
        // omp`, or a leaf map's (a leg's or a shared producer's) `omp(...)`
        // covering the outer level -- which selects the traversal and licenses
        // no leg. Every leg's licence is its OWN (`joinedFoldThreadPlan`).
        let request =
            match callables |> List.tryFindIndex (_.IsOmpParallel) with
            | Some i -> Some $"leg {i}'s fold kernel (`where omp`)"
            | None ->
                if allCgs |> List.exists (fun cg -> cg.OmpRequested && (match cg.Bindings with h :: _ -> h.IsParallel | [] -> false)) then
                    Some "a leaf map's `omp(...)` covering the outer level (it selects the traversal; it licenses no leg)"
                else None
        let joinThread =
            joinedFoldThreadPlan (sanitizeCppName name) request simdPlan
                (List.init leafNames.Length (fun i ->
                    (leafNames[i], callables[i], elemStrs[i], seedStrs[i], wnames[i])))
                (fun () ->
                    match effects () with
                    | Error why -> Error why
                    | Ok () ->
                    joinThreadAudit ctx.DeferredComputations
                        ((infos |> List.mapi (fun i info -> ($"leg {i}'s map kernel", info)))
                         @ (sharedIds |> List.map (fun (id, di) -> ($"shared producer '{sharedName id}'", di))))
                        (callables |> List.mapi (fun i cb -> ($"leg {i}'s fold kernel", cb))))
        // One level, every leg with a form of its own: interleaved chains.
        let inChains =
            match joinThread, effects () with
            | Some (Ok _), _ | _, Error _ -> None
            | _ -> joinInChains sm allCgs (List.zip3 leafNames callables elemStrs |> List.map2 (fun w (a, c, t) -> (a, c, t, w)) wnames) ctx.VarNames ctx.Indent
        (match joinThread with
         | Some (Ok plan) -> recordFoldForm name (joinedFoldForm plan) $"reduction join of {leafNames.Length} legs (one traversal, one team)"
         | _ -> recordFoldForm name (match inChains with Some (label, _) -> label | None -> form) $"reduction join of {leafNames.Length} legs (one traversal)")
        // `where omp` on a leg's fold kernel that did not get the team: the
        // request's thread half is declined -- with the census line and the
        // first failed condition, never silently (bench gap G7 / F4).
        let ompNote =
            match joinThread with
            | Some (Error why) when callables |> List.exists (_.IsOmpParallel) ->
                [ ind + "/* " + ompSuppressedPhrase why + " */" ]
            | _ -> []
        let loopCode =
            sp @ ompNote
            @ (match inChains with
               | Some (_, lines) -> lines
               | None -> genFusedLoopNestStreamedJoined simdFold joinThread sm allCgs ctx.VarNames ctx.Indent false None)
        let tupleLine = $"""{ind}auto {name} = std::make_tuple({(leafNames |> String.concat ", ")});"""
        let shareNote =
            if sharedIds.IsEmpty then []
            else [ sprintf "%s// reduction join: %d leg(s), sharing %s per iteration" ind leafNames.Length
                       (sharedIds |> List.map (fst >> sharedName) |> String.concat ", ") ]
        let ctxOut = { ctx' with TupleChildren = Map.add name leafNames ctx'.TupleChildren }
        (wrapperLines @ shareNote @ declCode @ loopCode @ [tupleLine], ctxOut)

and genTupleProjBinding (ctx: CodeGenContext) (binding: IRBinding) (_builder: IRBuilder) (parentExpr: IRExpr) (projIdx: int) (isFlat: bool) : string list * CodeGenContext =
    let ind = indentStr ctx
    let name = bindingCppName binding
    // Check if parent is a deferred computation tuple -- if so, project and defer
    let parentDeferred =
        match parentExpr with
        | IRVar (pid, _) -> Map.tryFind pid ctx.DeferredComputations
        | _ -> None
    match parentDeferred with
    | Some (IRTuple elems) when projIdx < elems.Length ->
        // Parent is a deferred tuple -- project out the element and defer it
        let ctx' = addVarName binding.Id name ctx
        let ctx' = { ctx' with DeferredComputations = Map.add binding.Id (elems[projIdx]) ctx'.DeferredComputations }
        // G111 (round 4 wave 5 lane c; formalism 10.2's alias rule): at
        // MAIN'S TOP LEVEL a projection of a wholly-deferred tuple whose
        // member is a NAMED deferred map (`let p = (d1, d2); let v = p[0]`)
        // is that map by substitution -- a deferred ALIAS, one alias class
        // with it. Recorded as one, so its first forcing use forces the
        // member under its own name first and binds the projection as its
        // copy, and both print (the interpreter's alias-class rule); a
        // capture by a top-level kernel is such a use (it used to leave the
        // projection undeclared: BL9002).
        let ctx' =
            match elems[projIdx], binding.Type with
            | IRVar (srcId, _), ArrayElem _
                    when ctx.Indent = 0 && not (Set.contains binding.Id ctx.MutableArrayLets)
                         && Map.containsKey srcId ctx.DeferredComputations ->
                { ctx' with DeferredAliasOf = Map.add binding.Id srcId ctx'.DeferredAliasOf }
            | _ -> ctx'
        ([$"{ind}// {name} = <deferred computation (tuple proj)>"], ctx')
    | Some (IRParallel _ | IRFusion _) ->
        // Parent is a deferred combinator -- defer the projection too
        let ctx' = addVarName binding.Id name ctx
        let ctx' = { ctx' with DeferredComputations = Map.add binding.Id binding.Value ctx'.DeferredComputations }
        ([$"{ind}// {name} = <deferred computation (proj of combinator)>"], ctx')
    | _ ->
        // Tuple projection -- resolve through TupleChildren map
        let parentName =
            match parentExpr with
            | IRVar (pid, _) -> Map.tryFind pid ctx.VarNames |> Option.defaultValue "_"
            | _ -> "_"
        let parentType = inferExprType parentExpr
        let flatChildren =
            match Map.tryFind parentName ctx.TupleChildren with
            | Some children -> children
            | None -> []

        if isFlat then
            // Flat projection: projIdx is a flat leaf index
            if projIdx < flatChildren.Length then
                let sourceName = flatChildren[projIdx]
                let code = [$"{ind}auto& {name} = {sourceName};"]
                let extentsAlias =
                    match IR.stripUnits binding.Type with
                    | ArrayElem _ ->
                        [$"{ind}const size_t* {name}_extents = {sourceName}.extents;"]
                    | _ -> []
                let ctx' = addVarName binding.Id name ctx
                let ctx' =
                    match Map.tryFind sourceName ctx'.TupleChildren with
                    | Some children -> { ctx' with TupleChildren = Map.add name children ctx'.TupleChildren }
                    | None -> ctx'
                (code @ extentsAlias, ctx')
            else
                let code = genScalarBinding ctx name binding.Value binding.Type
                let ctx' = addVarName binding.Id name ctx
                (code, ctx')
        else
            // Structural projection: projIdx is a type-level index
            let ranges = tupleLeafRanges parentType
            let (flatStart, leafCount) =
                if projIdx < ranges.Length then ranges[projIdx]
                else (projIdx, 1)

            if leafCount > 1 && flatChildren.Length > 0 && flatStart + leafCount <= flatChildren.Length then
                // Sub-tuple: synthesize from flat children range
                let subChildren = flatChildren[flatStart .. flatStart + leafCount - 1]
                let tupleLine = $"""{ind}auto {name} = std::make_tuple({(subChildren |> String.concat ", ")});"""
                let ctx' = addVarName binding.Id name ctx
                let ctx' = { ctx' with TupleChildren = Map.add name subChildren ctx'.TupleChildren }
                ([tupleLine], ctx')

            elif flatStart < flatChildren.Length then
                // Single leaf at computed position
                let sourceName = flatChildren[flatStart]
                let code = [$"{ind}auto& {name} = {sourceName};"]
                let extentsAlias =
                    match IR.stripUnits binding.Type with
                    | ArrayElem _ ->
                        [$"{ind}const size_t* {name}_extents = {sourceName}.extents;"]
                    | _ -> []
                let ctx' = addVarName binding.Id name ctx
                let ctx' =
                    match Map.tryFind sourceName ctx'.TupleChildren with
                    | Some children -> { ctx' with TupleChildren = Map.add name children ctx'.TupleChildren }
                    | None -> ctx'
                (code @ extentsAlias, ctx')

            else
                // No TupleChildren -- fall back to std::get
                let code = genScalarBinding ctx name binding.Value binding.Type
                let ctx' = addVarName binding.Id name ctx
                (code, ctx')



and genVarAliasBinding (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) (srcId: IRId) : string list * CodeGenContext =
    let (code, ctx') = genVarAliasBindingCore ctx binding builder srcId
    // An alias DECLARED under its own name at main's top level (its source
    // already stored) is a materialized binding: recorded, so the print pass's
    // alias-class rule (gap G60) prints it and does not redeclare it.
    if ctx.Indent = 0 && not (Map.containsKey binding.Id ctx'.DeferredComputations) then
        let cell = forcedDeferredIdsCell ()
        cell.Value <- Set.add binding.Id cell.Value
    (code, ctx')

and genVarAliasBindingCore (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) (srcId: IRId) : string list * CodeGenContext =
    let ind = indentStr ctx
    let name = bindingCppName binding
    // Check if source is deferred -- propagate deferral. An alias of a
    // deferred map is the SAME deferred value (gap G60, formalism 10.2
    // "Aliases and printing of deferred maps"): it evaluates nothing here.
    // It used to FORCE the source when the alias is assignable (every
    // non-static let is) and deep-copy it, which printed `g` and not `g2`
    // and moved the source's evaluation -- and its first failure -- to the
    // alias. Now an ARRAY alias records its source (DeferredAliasOf): the
    // first forcing use through the alias (forceDeferredArrayInput) forces
    // the source under its own name first, then binds the alias as an
    // assignable copy of those cells, so an element write through one name is
    // never seen through the other and both print.
    // MODULE-LEVEL aliases only (main's top level, not a block or function
    // body let -- those are the MutableArrayLets): a nested-scope assignable
    // alias stays a forcing use of its source (the copy is made at the
    // alias, block-scoped), the interpreter's IRLet arm mirroring it.
    let moduleLevel = ctx.Indent = 0 && not (Set.contains binding.Id ctx.MutableArrayLets)
    match Map.tryFind srcId ctx.DeferredComputations with
    | Some _ when not moduleLevel && (binding.IsMutable || Set.contains binding.Id ctx.MutableArrayLets) ->
        let (fcode, fctx, _) = forceDeferredArrayInput ctx builder ($"{name}__src") (IRVar (srcId, binding.Type))
        let (code, ctx') = genVarAliasBinding fctx binding builder srcId
        (fcode @ code, ctx')
    | Some deferred when moduleLevel && (match binding.Type with ArrayElem _ -> true | _ -> false) ->
        let ctx' = addVarName binding.Id name ctx
        let ctx' = { ctx' with DeferredComputations = Map.add binding.Id deferred ctx'.DeferredComputations
                               DeferredAliasOf = Map.add binding.Id srcId ctx'.DeferredAliasOf }
        ([$"{ind}// {name} = <deferred computation (alias of {(Map.tryFind srcId ctx.VarNames |> Option.defaultValue (string srcId))})>"], ctx')
    | Some deferred ->
        let ctx' = addVarName binding.Id name ctx
        let ctx' = { ctx' with DeferredComputations = Map.add binding.Id deferred ctx'.DeferredComputations }
        ([$"{ind}// {name} = <deferred computation (alias)>"], ctx')
    | None ->
        // Let-binding whose value is a reference to a lifted callable.
        // `let f = lambda(...)` lowers to `binding.Value = IRVar(callable.Id,
        // funcType)`; emit a wrapper closure bound to `f` so direct calls
        // `f(args)` work, with the wrapper's signature matching the
        // callable's regular params (captures pulled in by `[&]`, hidden from
        // the call site). Without this, genScalarBinding's fallback would emit
        // `std::function<...> f = __lambda_X;`, which fails to compile since
        // the lifted function has captures as extra positional params.
        //
        // Closure body: `return __lambda_X(regulars..., captures...);`. The
        // wrapper's declared return type defers to `auto` -- the body is a
        // trivial forwarding call, so the compiler infers it precisely from
        // the callable's signature and the user never sees the wrapper's type.
        match resolveCallable binding.Value with
        | Some callable ->
            // The wrapper forwards every capture BY NAME, so a still-DEFERRED
            // one has to be materialized first -- the same capture-boundary
            // forcing genComputeBinding does for a combinator's kernel (see
            // collectDeferredKernelCaptures). Runs before VarNames is read
            // below, since forcing can rename nothing but must be in scope.
            let (capForceCode, ctx) =
                collectDeferredKernelCaptures ctx binding.Value
                |> forceDeferredBindingIds ctx builder ($"{name}__cap")
            let safeName = sanitizeCppName callable.Name
            let paramSig =
                callable.Params
                |> List.map (fun p ->
                    match p.Type with
                    | ArrayElem arr -> $"{(cppArrayTypeStr arr)} {p.Name}"
                    | _ -> $"{(irTypeToCpp p.Type)} {p.Name}")
                |> String.concat ", "
            let regularArgs = callable.Params |> List.map (_.Name)
            let captureArgs = captureForwardArgs ctx.VarNames callable.Captures
            let allArgs = (regularArgs @ captureArgs) |> String.concat ", "
            // Wrapper type: `std::function<Ret(P1, P2, ...)>`, the one
            // type a closure used as a VALUE needs: it flows into another
            // function's capture slot (`const std::function<...>&`, which a
            // raw closure would fill through a temporary built per call), is
            // passed, returned, stored in an array or picked by a ternary
            // (two closures share no type otherwise), or is reassigned.
            // A binding the finished unit only ever calls needs none of
            // that, and is re-declared `auto` (noteBoundClosure below;
            // CodeGen.settleCallables): the parameters are spelled in the
            // closure itself, and its one `return` forwards a call whose
            // declared type is the return type spelled here.
            let paramTypes =
                callable.Params
                |> List.map (fun p ->
                    match p.Type with
                    | ArrayElem arr -> cppArrayTypeStr arr
                    | _ -> irTypeToCpp p.Type)
            let retTypeStr =
                match callable.RetType with
                | ArrayElem arr -> cppArrayTypeStr arr
                | t -> irTypeToCpp t
            let funcTypeStr =
                $"""std::function<{retTypeStr}({(String.concat ", " paramTypes)})>"""
            // The binding is a closure VALUE (it may be returned or stored),
            // so it copies its captures but the rebound ones
            // (closureValueCapture, "CLOSURE VALUES CAPTURE BY VALUE").
            let (clause, spec) = closureValueCapture ctx.VarNames allArgs callable.Captures
            // (an argument spelled like the binding is read as the closure
            // naming itself: fail closed)
            noteBoundClosure { Name = name; Erased = funcTypeStr; KeepErased = containsIdentToken allArgs name }
            let call = closureValueCall callable $"{safeName}({allArgs})"
            let code = [$$"""{{ind}}{{funcTypeStr}} {{name}} = {{clause}}({{paramSig}}){{spec}} { return {{call}}; };"""]
            let ctx' = addVarName binding.Id name ctx
            (capForceCode @ code, ctx')
        | None ->
            // Plain variable alias -- may be aliasing a tuple, propagate children
            let srcName = Map.tryFind srcId ctx.VarNames |> Option.defaultValue ""
            let hasTupleChildren = Map.containsKey srcName ctx.TupleChildren
            // An ASSIGNABLE binding of an existing DENSE array (`let a = Z` /
            // `let mut a = Z`; block-level via ctx.MutableArrayLets,
            // top-level via IsMutable -- TypeCheck marks every non-static let
            // assignable, so both spellings admit `a(i) = ...`) deep-copies
            // the storage: the wrapper-by-value alias below shares Z's data
            // pointer, so mutations through `a` would silently corrupt `Z`.
            // Compound aliases copy their compact cells and share the immutable
            // key table; ragged and dependent-index ones copy their rows over a
            // fresh pool and share the immutable length tables (formalism 2.7).
            match Map.tryFind srcName ctx.GroupedArrays with
            | Some gkName ->
                // A GROUPED array (group_by's row table over one CSR pool). Its
                // row LENGTHS live in the grouping's offsets, not in the value
                // -- the value's inner extent is the ragged placeholder 0 -- so
                // the dense deep copy below copied zero cells and left an EMPTY
                // rank-2 array: `let h = g` printed `h = [[], [], []]` beside
                // g's real rows, and a peel over h read nothing. Copy the pool
                // and rebuild the row table instead (a copy, not an alias, for
                // the reason the dense arm copies: the binding is assignable),
                // and carry the grouping so peels and print read h like g.
                // (The alias is a USE of g, so g's gather is never elided here;
                // see computeExtentsOnlyGroupBys.)
                let elemStr =
                    match binding.Type with
                    | ArrayElem at -> elemTypeToCpp at.ElemType
                    | _ -> "double"
                let extentsDecl =
                    fst (emitGroupedExtentsTable ind (name + "_extents") gkName)
                let code =
                    [ $"{ind}// {name} = {srcName}: copy of a grouped array (grouping {gkName})" ]
                    @ extentsDecl
                    @ [ $$"""{{ind}}Array<{{elemStr}}*, 1> {{name}} = { new {{elemStr}}*[{{gkName}}__ngroups], {{name}}_extents };"""
                        $"{ind}{elemStr}* {name}__pool = new {elemStr}[{gkName}__offsets[{gkName}__ngroups]];"
                        $$"""{{ind}}for (size_t __g = 0; __g < {{gkName}}__ngroups; __g++) {"""
                        $"{ind}    {name}[__g] = {name}__pool + {gkName}__offsets[__g];"
                        $"{ind}    for (size_t __k = 0, __n = {gkName}__offsets[__g + 1] - {gkName}__offsets[__g]; __k < __n; __k++) {name}[__g][__k] = {srcName}[__g][__k];"
                        $"{ind}}}" ]
                registerShapedAlloc name "deallocate_ragged_storage" ($"{name}.data, {name}__pool")
                noteGroupedBinding binding.Id name gkName
                let ctx' = addVarName binding.Id name ctx
                (code, { ctx' with GroupedArrays = Map.add name gkName ctx'.GroupedArrays })
            | None ->
            // The read-only alias plan (Optimize.planAliasElision, rule
            // `transpose-normal-form v1`): neither name is ever written, so
            // the copy is unobservable and the binding shares the source's
            // wrapper. Main's top level only (nothing is scope-freed there,
            // so the shared pool outlives every reader); anywhere else the
            // copy stays.
            let readOnlyAlias =
                Blade.Optimize.AliasElideTable.contains binding.Id && (currentAllocScope ()).IsNone
            let mutArrayCopy =
                if readOnlyAlias then None
                elif binding.IsMutable || Set.contains binding.Id ctx.MutableArrayLets then
                    match binding.Type with
                    | ArrayElem at ->
                        materializeArrayCopyForm emptySubst ctx.VarNames name (elemTypeToCpp at.ElemType) binding.Value
                    | _ -> None
                else None
            match mutArrayCopy with
            | Some (copyStmts, copyAllocs) ->
                // Deterministic deallocation, site 6: the `let (mut) a = Z` deep
                // copy. ONE registration covers BOTH mut paths -- genFuncBody's mut
                // arm routes through genBinding to here. Site 7 folded the former
                // hand-rebuilt registration into the builder's OWN descriptor:
                // materializeArrayCopyForm picks (spec, SYMM) from the SOURCE type
                // and its rank with `max 1 ix.Rank`, and now reports exactly that,
                // so the earlier dense-and-unsymmetric restriction (which existed
                // only because the consumer had to guess) is gone. Extents are a
                // STACK array here, so nothing is owned.
                registerMaterializedAllocs copyAllocs
                let ctx' = addVarName binding.Id name ctx
                (copyStmts |> List.map (fun s -> ind + s), ctx')
            | None ->
                // Use auto& when source has flat TupleChildren to avoid type mismatch
                let code =
                    if hasTupleChildren then
                        [$"{ind}auto& {name} = {srcName};"]
                    else
                        genScalarBinding ctx name binding.Value binding.Type
                let code =
                    if readOnlyAlias then [ $"{ind}// {name} = {srcName}: read-only alias, no pool copy (transpose-normal-form v1)" ] @ code
                    else code
                let ctx' = addVarName binding.Id name ctx
                let ctx' =
                    match Map.tryFind srcName ctx'.TupleChildren with
                    | Some children -> { ctx' with TupleChildren = Map.add name children ctx'.TupleChildren }
                    | None -> ctx'
                (code, ctx')



and genChoiceBinding (ctx: CodeGenContext) (binding: IRBinding) (_builder: IRBuilder) (left: IRExpr) (right: IRExpr) : string list * CodeGenContext =
    let ind = indentStr ctx
    let name = bindingCppName binding
    // Only defer when children are computation-level (not scalar)
    let isCompExpr e = match e with IRApplyCombinator _ | IRComposeApply _ | IRParallel _ | IRFusion _ | IRFunctorMap _ | IRChoice _ | IRFallback _ | IRComposeObj _ | IRComposeMeth _ | IRBind _ | IRGuard _ | IRSequence _ -> true | IRVar _ -> true | _ -> false
    // A SCALAR choice has a value, not a deferred computation: a scalar name
    // operand (`k <|> z(0)`) took the deferred arm, which declares nothing, and
    // the program's next read of `r` was a C++ error (BL9002). It takes the
    // statement form genComputeBinding gives a function body's choice (each
    // operand a binding of its own -- a fold, a block, a read of a map -- the
    // right one only when the left one is zero).
    let scalarValued = match stripUnits binding.Type with IRTScalar _ -> true | _ -> false
    if (isCompExpr left || isCompExpr right) && scalarValued then
        genComputeChoiceBinding ctx binding _builder ind name binding.Value [] left right
    elif isCompExpr left || isCompExpr right then
        let ctx' = addVarName binding.Id name ctx
        let ctx' = { ctx' with DeferredComputations = Map.add binding.Id binding.Value ctx'.DeferredComputations }
        ([$"{ind}// {name} = <deferred choice>"], ctx')
    else
        // Scalar choice: generate directly
        let code = genScalarBinding ctx name binding.Value binding.Type
        let ctx' = addVarName binding.Id name ctx
        (code, ctx')



/// `let C = A <|:> B` binding site. The operands are arrays (typecheck
/// guarantees it -- scalars steer to <|>), and the combinator is lazy like the
/// rest of its family: defer, and materialize at |> compute
/// (genFallbackMaterialize via genComputeBinding's IRFallback arm).
and genFallbackBinding (ctx: CodeGenContext) (binding: IRBinding) (_builder: IRBuilder) (_left: IRExpr) (_right: IRExpr) : string list * CodeGenContext =
    let ind = indentStr ctx
    let name = bindingCppName binding
    let ctx' = addVarName binding.Id name ctx
    let ctx' = { ctx' with DeferredComputations = Map.add binding.Id binding.Value ctx'.DeferredComputations }
    ([$"{ind}// {name} = <deferred fallback>"], ctx')

/// Materialize `A <|:> B` (allocated-fallback, formalism 2.6): read A where
/// A's STORAGE holds the cell, else B. Two storage regimes, one judgment:
///   * compound-left: the CompoundIdx mask IS the allocation record. Iterate
///     the dense underlying space (B's extents = result extents); present
///     lead-tuples read A's compact buffer (linearize * trailing_stride),
///     absent ones read B. An allocated zero survives -- the distinguisher
///     from <|>'s value-keyed zero test.
///   * dense-left: allocation = the nested-pointer chain, checked per curry
///     level by the fallback_copy<> runtime helper (nullptr-robust; compiler-
///     built arrays are fully allocated, partially-allocated ones arrive via
///     the C++-level partial-depth allocation API).
/// The result is always a fully-allocated dense array.
and genFallbackMaterialize (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) (left: IRExpr) (right: IRExpr) : string list * CodeGenContext =
    let ind = indentStr ctx
    let name = bindingCppName binding
    // Operand prep: named materialized vars pass through; anything else (a
    // deferred-computation var, an inline combinator, or a nested IRFallback
    // from the object_for(<|:>) fold) materializes into a synthetic
    // sub-binding first (the genChoiceBinding pattern).
    let prepOperand (ctxIn: CodeGenContext) (e: IRExpr) (tag: string) : string list * CodeGenContext * string * IRType =
        match e with
        | IRVar (id, ty) when Map.containsKey id ctxIn.VarNames && not (Map.containsKey id ctxIn.DeferredComputations) ->
            ([], ctxIn, Map.find id ctxIn.VarNames, ty)
        | _ ->
            let subTy = match e with IRVar (_, ty) -> ty | _ -> binding.Type
            let subName = $"{name}__{tag}"
            let subBinding = { Id = builder.FreshId(); Name = subName; Type = subTy
                               Value = IRCompute e; IsConst = true; IsMutable = false }
            let (code, ctx') = asTemporaries builder (fun () -> genBinding ctxIn subBinding builder)
            (code, ctx', subName, subTy)
    let (codeL, ctxL, nameL, tyL) = prepOperand ctx left "lhs"
    let (codeR, ctxR, nameR, _tyR) = prepOperand ctxL right "rhs"
    match binding.Type with
    | ArrayElem resArr ->
        let rank = arrayRank resArr
        let elemType = elemTypeToCpp resArr.ElemType
        let leftCompound =
            match tyL with
            | ArrayElem aL when isCompoundArrayType aL -> Some aL
            | _ -> None
        // Result extents come from the operand that spans the dense space:
        // the left array for dense-left (operands are type-unified), the
        // RIGHT array for compound-left (the left is compact storage).
        let extentsSrc = match leftCompound with Some _ -> nameR | None -> nameL
        // Return-extent ABI (commit 7905b36, extended). This used to be a bare
        // ALIAS -- `const size_t* name_extents = <operand>.extents;` -- which
        // made the result's SHAPE a pointer into an operand's table. Fine while
        // the result was consumed in the frame that built it, and dangling the
        // moment it crossed a return: the frees run in reverse order, so the
        // lender is deleted while the escaping wrapper still points at its
        // table. That was invisible until the unified statement-shaped return
        // arm made `function f(x, y) = { x <|:> y }` compile at all.
        //
        // `emitExtentsTable` is the same helper the 14 materialize*Form
        // builders use. The dims are runtime `.extents[d]` reads, never
        // literals, so it takes the `new size_t[R]` branch and hands back an
        // owned name -- which rides on the array's own descriptor via
        // registerPoolAlloc's `ownedExtents`, exactly as 7905b36 established.
        // A separately tracked table would be freed out from under the very
        // wrapper that just escaped, since the return suppression is a
        // whole-token match on the rendered return text and can only ever see
        // `<name>`, never `<name>_extents`.
        let extentsName = name + "_extents"
        let dims = [ for d in 0 .. rank - 1 -> ($"{extentsSrc}.extents[{d}]", false) ]
        let (extentsDecl, ownedExtents) = emitExtentsTable ind extentsName rank dims
        let allocDecl = denseDecl ind elemType rank name ($"{name}_extents")
        // Deterministic deallocation, site 5d: `<|:>` result. Always a
        // fully-allocated dense array, and now the owner of its own extents
        // table rather than a borrower of an operand's.
        if isFreeableDenseArrayType resArr then
            registerPoolAlloc AllocDense elemType rank "nullptr" extentsName name ownedExtents
        let indD d = String.replicate d "    "
        let idxVar i = $"__fb{i}"
        let subscript n = [for i in 0 .. n - 1 -> $"[{(idxVar i)}]"] |> String.concat ""
        let bodyLines =
            match leftCompound with
            | None ->
                // Dense-left: one nullptr-robust recursive copy.
                [$"{ind}nested_array_utilities::fallback_copy<{elemType}, {rank}>({name}.data, {nameL}.data, {nameR}.data, {name}_extents);"]
            | Some aL ->
                let leadRank =
                    aL.IndexTypes
                    |> List.tryFind (fun ix -> ix.IxKind = IxKCompound)
                    |> Option.map (_.Rank)
                    |> Option.defaultValue 1
                let trailingCount = rank - leadRank
                // Runtime shape guard: the mask's underlying extents must
                // agree with the dense right operand (statically only ranks
                // and element types are checkable -- the mask is runtime data).
                let guards =
                    [ for d in 0 .. leadRank - 1 ->
                        $"{ind}if ({nameL}.idx->extents[{d}] != {name}_extents[{d}]) {{ blade_rt::panic(\"BL8001\", \"<|:>: compound left operand's underlying extents disagree with the dense right operand's shape\", {(declPanicArgs ())}); }}" ]
                let mutable lines = guards
                let mutable depth = ctx.Indent
                for i in 0 .. leadRank - 1 do
                    lines <- lines @ [$$"""{{(indD depth)}}for (size_t {{(idxVar i)}} = 0; {{(idxVar i)}} < {{name}}_extents[{{i}}]; {{(idxVar i)}}++) {"""]
                    depth <- depth + 1
                let leadTuple =
                    [for i in 0 .. leadRank - 1 -> idxVar i] |> String.concat ", "
                lines <- lines @ [$"{(indD depth)}std::array<size_t, {leadRank}> __fb_t{{{{ {leadTuple} }}}};"]
                // Row-major flatten of the trailing coordinate inside a
                // present cell's contiguous block.
                let trailOffsetExpr =
                    if trailingCount = 0 then ""
                    else
                        [leadRank .. rank - 1]
                        |> List.fold (fun acc j ->
                            if acc = "" then idxVar j
                            else $"({acc} * {name}_extents[{j}] + {(idxVar j)})") ""
                let readCompact =
                    if trailingCount = 0 then $"{nameL}.data[{nameL}.idx->linearize(__fb_t)]"
                    else $"{nameL}.data[{nameL}.idx->linearize(__fb_t) * {nameL}.trailing_stride + {trailOffsetExpr}]"
                let emitTrailingAssign (baseDepth: int) (rhs: string) : string list =
                    let mutable ls = []
                    let mutable d = baseDepth
                    for j in leadRank .. rank - 1 do
                        ls <- ls @ [$$"""{{(indD d)}}for (size_t {{(idxVar j)}} = 0; {{(idxVar j)}} < {{name}}_extents[{{j}}]; {{(idxVar j)}}++) {"""]
                        d <- d + 1
                    ls <- ls @ [$"{(indD d)}{name}{(subscript rank)} = {rhs};"]
                    for _ in leadRank .. rank - 1 do
                        d <- d - 1
                        ls <- ls @ [$"{(indD d)}}}"]
                    ls
                lines <- lines @ [$$"""{{(indD depth)}}if ({{nameL}}.idx->present(__fb_t)) {"""]
                lines <- lines @ emitTrailingAssign (depth + 1) readCompact
                lines <- lines @ [$"{(indD depth)}}} else {{"]
                lines <- lines @ emitTrailingAssign (depth + 1) ($"{nameR}{(subscript rank)}")
                lines <- lines @ [$"{(indD depth)}}}"]
                for _ in 0 .. leadRank - 1 do
                    depth <- depth - 1
                    lines <- lines @ [$"{(indD depth)}}}"]
                lines
        let ctx' = addVarName binding.Id name ctxR
        (codeL @ codeR @ [""; $"{ind}// <|:> allocated-fallback: {nameL} where allocated, else {nameR}"] @ extentsDecl @ [allocDecl] @ bodyLines, ctx')
    | t ->
        let code = codegenError ctx ind (sprintf "<|:>: binding type is not an array (got %s) -- likely a typechecker or IR bug" (Blade.IRPrint.ppIRType t))
        (codeL @ codeR @ code, addVarName binding.Id name ctxR)

and genGuardBinding (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) (body: IRExpr) : string list * CodeGenContext =
    let ind = indentStr ctx
    let name = bindingCppName binding
    // Guard wrapping a computation: defer for later materialization via |> compute
    // Recurse through nested guards to check if the leaf body is a computation
    // WALKER: whitelist -- nested guard leaf is a deferred form; default false = "a value", safe because genGuardBinding then defers it at top level (array) or computes it at its binding via genBinding (IRCompute), same cells
    let rec leafIsComputation e =
        match e with
        | IRGuard (_, inner) -> leafIsComputation inner
        | IRChoice _ when IRLift.isScalarChoice e -> false
        | IRApplyCombinator _ | IRComposeApply _ | IRParallel _ | IRFusion _ | IRFunctorMap _ | IRChoice _ | IRFallback _ | IRComposeObj _ | IRComposeMeth _ | IRBind _ | IRSequence _ -> true
        | IRVar (id, _) -> Map.containsKey id ctx.DeferredComputations
        | _ -> false
    // An ARRAY-valued guard over a stored or computed array (lane x3) was
    // emitted as a scalar conditional, `(p ? A : 0.0)`, a g++ error. At module
    // level it is an uncomputed value like a guard of a map (formalism 10.2):
    // it defers, the rule IRLift.computeDeferredIds and the interpreter's
    // shouldDeferBinding apply (`resultIsArray`). In a block or a function body
    // the interpreter evaluates the let where it is bound (Core.evalExpr's
    // IRGuard arm: the body's cells, or zeros of its shape), so it is computed
    // here, at its binding, under its own name.
    let resultIsArray = match stripUnits binding.Type with ArrayElem _ -> true | _ -> false
    if leafIsComputation body || (resultIsArray && ctx.Indent = 0) then
        let ctx' = addVarName binding.Id name ctx
        let ctx' = { ctx' with DeferredComputations = Map.add binding.Id binding.Value ctx'.DeferredComputations }
        ([$"{ind}// {name} = <deferred guard>"], ctx')
    elif resultIsArray then
        genBinding ctx { binding with Value = IRCompute binding.Value } builder
    else
        // Scalar guard: generate directly
        let code = genScalarBinding ctx name binding.Value binding.Type
        let ctx' = addVarName binding.Id name ctx
        (code, ctx')



and genSequenceBinding (ctx: CodeGenContext) (binding: IRBinding) (_builder: IRBuilder) (elems: IRExpr list) : string list * CodeGenContext =
    let ind = indentStr ctx
    let name = bindingCppName binding
    // Defer: sequence is a flat n-ary parallel, materialized by |> compute
    let isCompExpr e = match e with IRApplyCombinator _ | IRComposeApply _ | IRParallel _ | IRFusion _ | IRFunctorMap _ | IRChoice _ | IRFallback _ | IRComposeObj _ | IRComposeMeth _ | IRBind _ | IRGuard _ | IRSequence _ -> true | IRVar _ -> true | _ -> false
    if elems |> List.exists isCompExpr then
        let ctx' = addVarName binding.Id name ctx
        let ctx' = { ctx' with DeferredComputations = Map.add binding.Id binding.Value ctx'.DeferredComputations }
        ([$"{ind}// {name} = <deferred sequence>"], ctx')
    else
        // All scalars: generate as tuple
        let code = genScalarBinding ctx name binding.Value binding.Type
        let ctx' = addVarName binding.Id name ctx
        (code, ctx')



/// THE BLOCK-LOCAL ALIASES OF A DEFERRED MAP ON A LOOP STEP'S SPINE (gap G60
/// (a), decision 6). `let b = g` inside a loop step (a `let rec` step's block)
/// is a forcing use of g (formalism 10.2) that the positional-read collector
/// does not note (a bare name in a let RHS), and the step's expression renders
/// `auto b = g;` by name: g was undeclared (BL9002). The step runs at least once
/// when the loop's bounds are static with hi > lo and no `while` guard
/// (IRBreakIf) can stop it, so an alias on the step's SPINE -- outside an `if`
/// / `match` arm, a guard's body, a choice's or a short circuit's right operand,
/// a nested loop or a kernel -- is evaluated on every completing run: forcing g
/// at the loop's statement, ahead of the loop, prints the same set and moves
/// its failure only within that statement (decision 6, R2). Anything else
/// answers [] and keeps today's emission.
and loopStepSpineAliases (ctx: CodeGenContext) (lo: IRExpr) (hi: IRExpr) (body: IRExpr) : IRId list =
    let runsOnce =
        match tryEvalIntIR lo, tryEvalIntIR hi with
        | Some l, Some h -> h > l
        | _ -> false
    if not runsOnce || existsIRExpr (function IRBreakIf _ -> true | _ -> false) body then [] else
    let found = System.Collections.Generic.List<IRId>()
    // WALKER: whitelist -- the unconditional positions of a loop step; default () = "no alias here", safe because an unlisted node then keeps today's emission (the alias is not forced ahead of the loop)
    let rec walk (e: IRExpr) =
        match e with
        | IRLet (_, IRVar (id, _), b) when Map.containsKey id ctx.DeferredComputations ->
            (if not (found.Contains id) then found.Add id)
            walk b
        | IRLet (_, v, b) -> walk v; walk b
        | IRSequence es -> List.iter walk es
        | IRAssign (t, v) -> walk t; walk v
        | IRBinOp (_, (IRAnd | IROr), l, _, _) -> walk l
        | IRBinOp (_, _, l, r, _) -> walk l; walk r
        | IRUnaryOp (_, x) -> walk x
        | IRIndex (a, idxs, _) -> walk a; List.iter walk idxs
        | IRIf (c, _, _) | IRGuard (c, _) | IRChoice (c, _) | IRFallback (c, _) -> walk c
        | IRMatch (s, _) -> walk s
        | _ -> ()
    walk body
    List.ofSeq found

and genForRangeBinding (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) (vid: IRId) (lo: IRExpr) (hi: IRExpr) (body: IRExpr) : string list * CodeGenContext =
    let ind = indentStr ctx
    let name = bindingCppName binding
    // Force any deferred producer this loop reads positionally BEFORE the loop
    // header, so the materialization is not re-run each iteration. When this
    // for-range is nested inside a block, genLetChainBinding already forced it
    // (dropped from DeferredComputations) and the collector finds nothing.
    let (forceCode, ctx) = forceDeferredPositionalReads ctx builder ($"{name}__def") body
    let (aliasForce, ctx) = forceDeferredBindingIds ctx builder ($"{name}__def") (loopStepSpineAliases ctx lo hi body)
    let forceCode = forceCode @ aliasForce
    // Imperative for-range loop. E-G5 (Blade.Optimize.RecStepTable): the
    // CELL loop of a threaded step runs the worker's chunk, whose bounds the
    // time loop's region handed over through the entry.
    let (loStr, hiStr) =
        match Blade.Optimize.RecStepTable.tryLoop vid with
        | Some entry when entry.ChunkBounds.Value.IsSome -> entry.ChunkBounds.Value.Value
        | _ -> (exprToCppCtx ctx lo, exprToCppCtx ctx hi)
    // `__kv`, not `__k`: clang predefines `__k8` / `__k8__` for the generic
    // x86-64 target, so a `__k8` counter failed every memcheck (clang64) build
    // whose var id reached 8 (g++ under -march=native defines neither).
    let varName = $"__kv{vid}"
    let innerCtx = addVarName vid varName ctx
    // Unroll the body IRLet chain into statements
    let (bodyLets, _bodyFinal) = unrollLetChain body
    // FreshPool calls in ARGUMENT position get their own lets here exactly as
    // in genFuncBody, so a per-iteration `g(f(x))` temporary is registered
    // and recycled instead of leaking once per trip.
    let bodyLets =
        bodyLets |> List.collect (fun (id, v) ->
            let (hv, v') = hoistFreshPoolCallArgs ctx builder v
            // A block that receives a tuple of arrays (`{ let (a, b) = pair(x); .. }`)
            // gives its lets to the loop body, whose frame frees the tuple's arrays.
            let inner, last =
                if v'.IsIRLet && isUnitValue v' && bindsCarrier v' then deepUnrollBody v' else ([], v')
            hv @ inner @ openRebindingBlock (id, last))
    // E-G5: the TIME loop of a threaded `let rec` step -- one persistent team
    // (or the plain loop behind a census line).
    let recStep =
        match Blade.Optimize.RecStepTable.tryStep vid with
        | Some entry -> genRecStepTimeLoop ctx binding builder entry vid loStr hiStr bodyLets _bodyFinal forceCode
        | None -> Error []
    match recStep with
    | Ok result -> result
    | Error censusLines ->
    let forceCode = forceCode @ censusLines
    let band = genFrontBandPipeline ctx binding builder vid loStr hiStr bodyLets _bodyFinal forceCode
    match band with
    | Ok result -> result
    | Error bandCensus ->
    let forceCode = forceCode @ bandCensus
    // Deterministic deallocation: ONE loop-body frame, pushed AFTER
    // forceDeferredPositionalReads above (whose materializations belong to the
    // OUTER scope and must not be freed per iteration). Registrations always land
    // on the top frame, so the frees emitted at the bottom of the body can only
    // name storage THIS iteration allocated -- structurally, with no id analysis.
    let escapes = computeScopeEscapes ctx LoopScope bodyLets
    // B2r for a recursion (round-2 cell epilogues; Blade.Optimize.CellFoldTable):
    // this loop is a row-fold-fusion step's slice-write-fused CELL loop whose
    // row is folded by `prodsum(row, row)` right after it. When the build
    // renders that prodsum as the serial IIFE (`T __ps = 0; __ps += r[t] *
    // r[t]`, CodeGenExpr's IRProdSum arm, !fpReassocEnabled), the same chain
    // advances here, one `+=` per cell right behind the cell's store
    // (register-consume: the stored local itself), and the fold let then binds
    // the chain instead of re-reading the row. The licensed build's prodsum is
    // the K-lane tree, which this chain does not reproduce: declined.
    let cellChain =
        match Blade.Optimize.CellFoldTable.tryLoop vid with
        | None -> None
        | Some entry ->
            let declined (why: string) =
                Blade.Optimize.recordCellEpilogue entry.Subject (Blade.Effects.Declined why)
                    [ "the row's prodsum runs on the finished row after the step" ]
                None
            // E-G5: inside a threaded step's team the row chain cannot
            // advance per cell across workers (the time loop's region folds
            // the row its own way); the serial fallbacks keep the chain.
            let threaded =
                match Blade.Optimize.RecStepTable.tryLoop vid with
                | Some e -> e.ChunkBounds.Value.IsSome
                | None -> false
            if threaded then
                declined "the step is threaded (rec-step-parallel): the row chain cannot advance per cell across workers; the row is folded per worker chunk inside the team or on complete rows after it"
            elif fpReassocEnabled () then
                declined (Blade.Optimize.cellEpilogueLicensedRowDecline "the finished row")
            else
                match List.tryLast bodyLets, _bodyFinal with
                | Some (_, IRAssign (IndexOfNamed (b, bufT, [ _; IRVar (k2, _) ], _), IRVar (sv, _))), IRLit IRLitUnit
                    when b = entry.BufferId && k2 = vid && sv = entry.StoredVar ->
                    (match bufT with
                     | ArrayElem at -> Some (entry, elemTypeToCpp at.ElemType)
                     | _ -> declined "the trajectory buffer's type is not an array")
                | _ -> declined "the cell loop's shape changed after planning (its last statement is not the planned store)"
    let cfcName = match cellChain with Some (e, _) -> $"__cfc_{e.FoldLetId}" | None -> ""
    let chainBlock = match cellChain with Some _ -> cellEpiBlockR () | None -> 0L
    // carriers of fresh arrays the body receives and keeps to itself (G640)
    let memberOwners = ownedReturnMembers bodyLets (IRLit IRLitUnit)
    let allocDepth = allocScopeDepth ()
    // An array this frame cannot place the last use of goes to a holder of the step's own,
    // where nothing outside the step can name it: a loop would fill the function's with one
    // array a step until the call returns, and main has none (gap G1317).
    let scope = (emission ()).Scope
    let outerPools = scope.FramePools
    let threaded = (Blade.OptimizePlans.plans ()).FrontTiles.ContainsKey vid
    let ownHolder = stepHolder threaded bodyLets
    if ownHolder.IsSome then scope.FramePools <- ownHolder.Value
    pushAllocScope SLoop escapes
    keepGivenUpHere bodyLets escapes None (fun _ -> escapes)
    let frame = currentAllocScope ()
    holdHere bodyLets (IRLit IRLitUnit)
    noteLeavingLets (literalsLeavingScope ctx LoopScope bodyLets)
    let (bodyCode, frees) =
        try
            let (code, _) =
                bodyLets |> List.fold (fun (accCode, accCtx) (id, value) ->
                    // See setAllocOwner: this let owns every allocation emitted
                    // while it renders, sub-temporaries included.
                    setAllocOwner (Some id)
                    let mark = allocRegistrationMark ()
                    let tempName = (localVarName id)
                    // B2r, the fold-let half: a planned prodsum whose cell loop
                    // (emitted just above, in this body) carried the chain.
                    match Blade.Optimize.CellFoldTable.tryFoldLet id with
                    | Some entry when entry.EmittedCpp.Value.IsSome ->
                        let acc = entry.EmittedCpp.Value.Value
                        entry.EmittedCpp.Value <- None
                        let elem =
                            match inferExprType value with
                            | IRTScalar et -> primTypeToCpp et
                            | t -> irTypeToCpp t
                        let line = $"{ind}    {elem} {tempName} = {acc};   // cell epilogue: the row's prodsum chain ran inside the cell loop"
                        (accCode @ [ line ], addVarName id tempName accCtx)
                    | _ ->
                    match Blade.OptimizeRowDest.RowDestTable.tryCopy id with
                    | Some p when p.Taken.Value -> (accCode, accCtx)   // row-dest: the step wrote the row
                    | _ ->
                    let rowDest = Blade.OptimizeRowDest.RowDestTable.trySlice id
                    rowDest |> Option.iter (fun p -> p.Taken.Value <- not p.Second && not p.Inline)
                    let tempBinding = {
                        Id = id; Name = tempName; Type = inferExprType value
                        Value = value; IsConst = true; IsMutable = false
                    }
                    let (code, ctx') =
                        withI64SplitScope (i64SplitInScope () || frontInteriorLoop vid) (fun () ->
                            genBinding { accCtx with Indent = ctx.Indent + 1 } tempBinding builder)
                    let members =
                        match Map.tryFind id memberOwners with
                        | Some made -> registerReturnedMembers (ind + "    ") ctx'.VarNames tempName value (IRVar (id, tempBinding.Type)) made
                        | None -> holdReturnedMembers (ind + "    ") ctx'.VarNames tempName id value
                    // ROW DESTINATION: the result is the trajectory's own row,
                    // nothing to free. A step function named elsewhere too is called
                    // through its second body, once its call is a line of its own.
                    let code =
                        match rowDest with
                        | Some p when p.Second ->
                            let row = exprToCpp accCtx.VarNames p.Row
                            let (code, matched) = Blade.CodeGenSmallStorage.callInto tempName (rowDestElem p) p.Cells $"({row}).data" code
                            p.Taken.Value <- matched
                            code
                        | Some p when p.Inline ->
                            let row = exprToCpp accCtx.VarNames p.Row
                            let (code, matched) = declareInRow code tempName $"({row}).data"
                            p.Taken.Value <- matched
                            code
                        | _ -> code
                    rowDest |> Option.iter (fun p ->
                        if p.Taken.Value then
                            suppressAllocName tempName
                            Blade.OptimizeRowDest.recordRowDestTaken p
                        else Blade.OptimizeRowDest.recordRowDestMissed p)
                    // B2r, the cell-loop half: right behind the planned store.
                    let chainLine =
                        match cellChain, value with
                        | Some (entry, _), IRAssign _ when (List.last bodyLets |> fst) = id ->
                            let sv = Map.tryFind entry.StoredVar ctx'.VarNames |> Option.defaultValue (localVarName entry.StoredVar)
                            let step =
                                match entry.Term with
                                | Blade.Optimize.CellTerm.Square -> $"{cfcName} += {sv} * {sv};"
                                | Blade.Optimize.CellTerm.Plain -> $"{cfcName} += {sv};"
                            [ $"{ind}    {step}" ]
                        | _ -> []
                    (accCode @ code @ chainLine @ holdPinned (ind + "    ") mark @ members, { ctx' with Indent = ctx.Indent })
                ) ([], innerCtx)
            setAllocOwner None
            let frees = popAllocScopeFrees (ind + "    ")
            (givenUpStores (ind + "    ") frame @ code, frees)
        finally
            truncateAllocScopeStack allocDepth
            scope.FramePools <- outerPools
    let bodyCode = stepHolderLines (ind + "    ") ownHolder bodyCode
    let (chainHead, loopHead, loopTail) =
        match cellChain with
        | Some (entry, elem) ->
            entry.EmittedCpp.Value <- Some cfcName
            let blocks = if chainBlock > 0L then $"mini-blocks of {chainBlock}" else "one fused loop"
            Blade.Optimize.recordCellEpilogue entry.Subject Blade.Effects.Applied
                [ $"row chain interleave ({blocks}): the step's prodsum(row, row) chain advances on each cell right behind its store (register-consume) into `{cfcName}`; the fold let binds the chain instead of re-reading the row"
                  "strict-legal: the same products of the same stored values added in the same ascending order to the same +0; the recursion and the outer fold are unchanged" ]
            let head = [ $"{ind}{elem} {cfcName} = 0;   // cell epilogue: this row's prodsum chain (Blade.Optimize.CellFoldTable)" ]
            if chainBlock > 0L then
                (head,
                 [ $"{ind}for (int64_t __cbk = {loStr}; __cbk < {hiStr}; __cbk += {chainBlock}LL) {{"
                   $"{ind}const int64_t __cbe = __cbk + {chainBlock}LL < {hiStr} ? __cbk + {chainBlock}LL : {hiStr};"
                   forLoopFrom ind varName "__cbk" "__cbe" ],
                 [ $"{ind}}}" ])
            else (head, [ forLoopFrom ind varName loStr hiStr ], [])
        | None ->
            let omp =
                match (Blade.OptimizePlans.plans ()).FrontTiles |> Map.tryFind vid with
                | Some _ when not (ompThreadEmissionEnabled ()) ->
                    [ $"{ind}// {(ompSuppressedPhrase (ompThreadsSuppressedReason ()))}" ]
                | Some _ when not (Blade.OptimizeGates.recStepOmpEnabled ()) ->
                    [ ind + "// " + ompSuppressedPhrase "disabled by BLADE_REC_STEP_OMP" ]
                | Some work ->
                    let cutoff = int64 (Blade.Knobs.ompMinLengthValue ())
                    let count = max 2L ((cutoff + work - 1L) / work)
                    recordOmpConstruct "" "omp parallel for schedule(static)" $"independent tiles of one tile front (a team from {count} tiles up)"
                    [ $"{ind}#pragma omp parallel for schedule(static) if (({hiStr}) - ({loStr}) >= {count}LL)" ]
                | None -> []
            // Independent cells: a front's interior always says so; a row written in place says so only with the width,
            // which is what it gains from (measured: the plain pragma changes nothing there).
            let simd =
                let plans = Blade.OptimizePlans.plans ()
                match Map.tryFind vid plans.FrontInteriors, Map.tryFind vid plans.SliceCells with
                | Some cells, _ -> [ ind + widenPragma (wideCellLoop "" vid cells bodyLets) "BLADE_IVDEP" ]
                | None, Some cells ->
                    (match wideCellLoop "" vid cells bodyLets with
                     | Some _ as lanes -> [ ind + widenPragma lanes "BLADE_IVDEP" ]
                     | None -> [])
                | None, None -> []
            ([], omp @ simd @ [ forLoopFrom ind varName loStr hiStr ], [])
    let loop = loopHead @ bodyCode @ frees @ [ $"{ind}}}" ] @ loopTail
    // THE WIDE FORM of a loop whose cells are independent, as a gradient's pass over its buffers is. The front end
    // refuses buffers that share storage with what the loop reads, but not on every path (gap G250), so the arrays
    // are compared here, and the loop as written runs when two of them meet.
    let loop =
        let planned = (let plans = Blade.OptimizePlans.plans () in Map.containsKey vid plans.FrontInteriors || Map.containsKey vid plans.SliceCells || Map.containsKey vid plans.FrontTiles)
        if planned || cellChain.IsSome || not frees.IsEmpty then loop else
        match tryEvalIntIR lo, tryEvalIntIR hi, independentCells vid bodyLets _bodyFinal with
        | Some l, Some h, Some (written, read) when written @ read |> List.forall ctx.VarNames.ContainsKey
                                                    && not (written @ read |> List.exists (fun a -> Map.containsKey ctx.VarNames[a] ctx.StreamedArrays || Map.containsKey a ctx.DeferredComputations)) ->
            (match wideCellLoop "" vid (h - l) bodyLets with
             | None -> loop
             | Some _ as lanes ->
                let apart (a: IRId) (b: IRId) =
                    let a, b = ctx.VarNames[a], ctx.VarNames[b]
                    $"blade_rt::disjoint({a}.data, {a}.extents[0], {b}.data, {b}.extents[0])"
                let tests =
                    [ for (i, w) in List.indexed written do
                        for other in List.skip (i + 1) written @ read do apart w other ]
                let wide = (ind + widenPragma lanes "BLADE_IVDEP") :: loop
                if tests.IsEmpty then wide else
                let allApart = String.concat " && " tests
                [ $"{ind}if ({allApart}) {{" ] @ wide @ [ $"{ind}}} else {{" ] @ loop @ [ $"{ind}}}" ])
        | _ -> loop
    let code = forceCode @ chainHead @ loop
    let ctx' = addVarName binding.Id name ctx
    (code, ctx')



/// A band plan keeps its ordinary serial nest unless the two for-ranges
/// survive exactly. The lambda body uses the usual binding emitter and owns
/// one allocation frame per tile, just as a serial loop iteration does.
and genFrontBandPipeline (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder)
                         (vid: IRId) (loStr: string) (hiStr: string)
                         (bodyLets: (IRId * IRExpr) list) (bodyFinal: IRExpr)
                         (forceCode: string list) : Result<string list * CodeGenContext, string list> =
    let ind = indentStr ctx
    let declined why = Error [ind + "// " + ompSuppressedPhrase why]
    match (Blade.OptimizePlans.plans ()).FrontBands |> Map.tryFind vid with
    | None -> Error []
    | Some _ when not (ompThreadEmissionEnabled ()) -> declined (ompThreadsSuppressedReason ())
    | Some _ when not (Blade.OptimizeGates.recStepOmpEnabled ()) -> declined "disabled by BLADE_REC_STEP_OMP"
    | Some work ->
        let shape =
            match bodyLets, bodyFinal with
            | [(_, IRForRange (av,alo,ahi,tile))], IRLit IRLitUnit
            | [], IRForRange (av,alo,ahi,tile) ->
                let depends e = existsIRExpr (function IRVar (id,_) when id = vid -> true | _ -> false) e
                if depends alo || depends ahi then None else Some (av,alo,ahi,tile)
            | _ -> None
        match shape with
        | None -> declined "band pipeline: expected one inner for-range with block-independent bounds"
        | Some (av,alo,ahi,tile) ->
            let tileLets, tileFinal = unrollLetChain tile
            if tileFinal <> IRLit IRLitUnit then
                declined "band pipeline: the tile no longer ends in unit"
            else
            let tileLets = tileLets |> List.collect (fun (id,v) ->
                let hv, v = hoistFreshPoolCallArgs ctx builder v
                hv @ openRebindingBlock (id, v))
            let jName, aName = $"__kv{vid}", $"__kv{av}"
            let tileCtx = ctx |> addVarName vid jName |> addVarName av aName
            let aloStr, ahiStr = exprToCppCtx ctx alo, exprToCppCtx ctx ahi
            let local suffix = avoidUserSpelled ($"__band_{binding.Id}_{suffix}")
            let jl, jh, al, ah = local "jl", local "jh", local "al", local "ah"
            let nj, na = local "blocks", local "bands"
            let cutoff = Blade.Knobs.ompMinLengthValue ()
            let count = max 2L (cutoff / work + (if cutoff % work = 0L then 0L else 1L))
            let escapes = computeScopeEscapes tileCtx LoopScope tileLets
            let depth = allocScopeDepth ()
            // (the tiles run on several threads, which share no holder)
            let scope = (emission ()).Scope
            let outerPools = scope.FramePools
            let ownHolder = stepHolder true tileLets
            if ownHolder.IsSome then scope.FramePools <- ownHolder.Value
            pushAllocScope SLoop escapes
            noteLeavingLets (literalsLeavingScope tileCtx LoopScope tileLets)
            let tileCode, frees =
                try
                    let code, _ =
                        tileLets |> List.fold (fun (acc, accCtx) (id,value) ->
                            setAllocOwner (Some id)
                            let tempName = localVarName id
                            let rowDest = Blade.OptimizeRowDest.RowDestTable.trySlice id |> Option.filter (fun p -> not p.Second && not p.Inline)
                            rowDest |> Option.iter (fun p -> p.Taken.Value <- true)
                            let temp = { Id = id; Name = tempName; Type = inferExprType value
                                         Value = value; IsConst = true; IsMutable = false }
                            let code, next = genBinding { accCtx with Indent = ctx.Indent + 2 } temp builder
                            rowDest |> Option.iter (fun p ->
                                suppressAllocName tempName
                                Blade.OptimizeRowDest.recordRowDestTaken p)
                            acc @ code, { next with Indent = ctx.Indent }) ([],tileCtx)
                    setAllocOwner None
                    stepHolderLines (ind + "        ") ownHolder code, popAllocScopeFrees (ind + "        ")
                finally
                    truncateAllocScopeStack depth
                    scope.FramePools <- outerPools
            recordOmpConstruct "" "omp parallel (blade_band_pipeline)"
                $"banded front ring, lead 1, one team from {count} tiles up"
            let code =
                forceCode @
                [ ind + "{"
                  $"{ind}    const int64_t {jl} = {loStr}, {jh} = {hiStr};"
                  $"{ind}    const int64_t {al} = {aloStr}, {ah} = {ahiStr};"
                  $"{ind}    const int64_t {nj} = {jh} - {jl}, {na} = {ah} - {al};"
                  // Compare the product to count without overflowing, even for
                  // an optimized bound much larger than the original constant.
                  $"{ind}    blade_band_pipeline({jl}, {jh}, {al}, {ah}, 1LL,"
                  $"{ind}        {na} > 0 && {nj} > 0 && {nj} >= ({count}LL / {na} + (({count}LL %% {na}) != 0 ? 1 : 0)),"
                  $"{ind}        [&](int64_t {jName}, int64_t {aName}) {{" ]
                @ tileCode @ frees @ [ind + "    });"; ind + "}"]
            Ok (code, addVarName binding.Id (bindingCppName binding) ctx)

/// Wave 3, E-G5 (bench gap G5; `Blade.Optimize.RecStepTable`): the TIME loop
/// of a `let rec` whose step's final map carried `where omp` -- the loop
/// whose body is `[lag row views; the slice-write-fused cell loop; (row view;
/// p = K(row); acc <- F(acc, p))?]`. Emitted as ONE team over all the steps
/// with contiguous x ownership fixed for the whole loop and NO per-step
/// synchronization: a worker writes only its own cells of row n and reads
/// only its own cells of strictly earlier rows (the optimizer's proof), so
/// its own program order is the only ordering the cells need; row 0 was
/// written before the team. A team entry or a barrier costs ~40 us on the
/// bench box (libgomp, Windows): 300 of either would be the whole budget.
///
/// The fused row fold, when present:
///   * licensed build AND K = prodsum(row, row): each worker folds its own
///     chunk of the row it just wrote (L1-hot) with the self-dot's K-lane
///     form into `part[n][t]`; after the team each row's partials are
///     combined ascending from +0 (the Path B discipline, deterministic for a
///     fixed team) and the time chain `acc <- F(acc, p_n)` runs ascending from
///     its seed -- the licence is the row's own builtin `+`;
///   * otherwise (BLADE_FP_REPRO=1, `where repro`, any other K): a strict
///     post-pass -- K applied to each COMPLETE row into an indexed slot, rows
///     in parallel, each row's chain whole and in K's own text -- then the
///     time chain over the slots in order: byte-identical to the serial
///     program for every team size (G35's row-slot discipline).
/// Ok = the emission; Error = the census lines to put before the plain loop
/// (threads suppressed, a shape the planner did not see).
and genRecStepTimeLoop (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) (entry: Blade.Optimize.RecStepEntry)
                       (vid: IRId) (loStr: string) (hiStr: string) (bodyLets: (IRId * IRExpr) list) (bodyFinal: IRExpr)
                       (forceCode: string list) : Result<string list * CodeGenContext, string list> =
    let ind = indentStr ctx
    let name = bindingCppName binding
    let subject = entry.Subject
    let serial = "the recursion's steps run on the plain serial time loop"
    entry.Decided.Value <- true
    let declined (why: string) (census: string option) =
        recordCodegenDecision "rec-step-parallel" subject (Blade.Effects.Declined why) [ serial ]
        Error (match census with Some c -> [ $"{ind}// {c}" ] | None -> [])
    if not (ompThreadEmissionEnabled ()) then
        // The request was inlined away with the map: the census line is this
        // loop's (the invariant: a dropped omp is never silent).
        declined (ompThreadsSuppressedReason ()) (Some (ompSuppressedPhrase (ompThreadsSuppressedReason ())))
    else
    // The body's shape, re-verified here (fail closed): a leading run of
    // trajectory row views, the cell loop, then the fold triple or nothing.
    let isRowView (v: IRExpr) =
        match v with
        | IndexOfNamed (b, _, [ _ ], _) when b = entry.BufferId -> true
        | _ -> false
    let rec splitLags acc (ls: (IRId * IRExpr) list) =
        match ls with
        | (id, v) :: t when isRowView v -> splitLags ((id, v) :: acc) t
        | _ -> (List.rev acc, ls)
    let lagLets, afterLags = splitLags [] bodyLets
    // A replay marker is the only additional consumer admitted here. Its
    // complete-row read must run once, between barriers, never per worker.
    let afterLags, replayRow =
        match List.rev afterLags, (recReplayActiveCell ()).Value with
        | (_, IRReplayRow (target, (IndexOfNamed (b, _, [ Blade.Optimize.RecRingOfStep vid _ ], _) as row))) :: rest,
          Some (plan, _) when target = plan.TargetId && b = entry.BufferId && entry.Fold.Value.IsNone ->
            List.rev rest, Some row
        | _ -> afterLags, None
    // The cell loop's body: scalar lets (every worker private is a scalar),
    // ending in the one store `BUF[n][k] = local` (Codex objection 7).
    let cellBodyOk (cellBody: IRExpr) =
        let (lets, fin) = unrollLetChain cellBody
        match List.tryLast lets, fin with
        | Some (_, IRAssign (IndexOfNamed (b, _, [ i0; IRVar (k2, _) ], _), IRVar (sv, _))), IRLit IRLitUnit
            when b = entry.BufferId && k2 = entry.CellLoopVar && lets |> List.exists (fun (id, _) -> id = sv)
                 && (match i0 with
                     | IRVar (n, _) -> n = vid
                     // PM35: the trajectory is a ring (rec-fold-ring): row n's slot
                     | Blade.Optimize.RecRingOfStep vid _ -> true
                     | _ -> false) ->
            lets |> List.take (lets.Length - 1)
            |> List.forall (fun (_, v) -> match inferExprType v with IRTScalar _ -> true | _ -> false)
        | _ -> false
    let shape =
        match afterLags, bodyFinal with
        | (wId, (IRForRange (kv, IRLit (IRLitInt 0L), IRLit (IRLitInt cells), cellBody) as cellLoop)) :: tail, IRLit IRLitUnit
            when kv = entry.CellLoopVar && cells = entry.Cells ->
            if not (cellBodyOk cellBody) then Error "the cell loop's body is not scalar lets ending in the planned row store" else
            (match entry.Fold.Value, tail with
             | None, [] -> Ok ((wId, cellLoop), None)
             | Some f, [ (r, rv); (p, pv); (a, av) ] when r = f.RowLetId && p = f.FoldLetId && a = f.AssignLetId && isRowView rv ->
                Ok ((wId, cellLoop), Some (f, (r, rv), (p, pv), (a, av)))
             | _ -> Error "the time loop's statements after the cell loop are not the planned row fold")
        | _ -> Error "the time loop's statements are not the planned lag views, cell loop and row fold"
    match shape with
    | Error why -> declined ("the loop's shape changed after planning: " + why) (Some (ompSuppressedPhrase ("rec-step-parallel: " + why)))
    | Ok ((wId, cellLoop), fold) ->
    // The length cutoff (G430): ONE team for the whole recursion, so its length is steps times cells.
    let tooShort =
        match System.Int64.TryParse(loStr.Replace("LL", "")), System.Int64.TryParse(hiStr.Replace("LL", "")), cellLoop with
        | (true, lo), (true, hi), IRForRange (_, _, _, cellBody) ->
            let cellLets = fst (unrollLetChain cellBody) |> List.map snd
            regionShort (float (hi - lo) * float entry.Cells) (cellLets |> List.take (cellLets.Length - 1))
        | _ -> None
    if tooShort.IsSome then declined tooShort.Value (Some (ompSuppressedPhrase tooShort.Value)) else
    let bufName = Map.tryFind entry.BufferId ctx.VarNames |> Option.defaultValue (localVarName entry.BufferId)
    let elem =
        match fold with
        | Some (_, (_, rv), _, _) ->
            (match inferExprType rv with
             | ArrayElem at -> elemTypeToCpp at.ElemType
             | _ -> "double")
        | None -> "double"
    let strict = not (fpReassocEnabled ()) || (Blade.LinAlgPatterns.reproScopeDepth ()).Value > 0
    // The in-team partial is the self-dot's K-lane form over the worker's
    // chunk: a licensed build, a Float64 / Float32 row, lanes not turned off
    // (BLADE_FOLD_LANES), and neither K nor F `where repro` (objection 11).
    // The ONE predicate the recursion-ring planner also calls
    // (Optimize.recStepFoldForm, PM35).
    let foldForm =
        Blade.Optimize.recStepFoldForm strict (Blade.Optimize.foldLanesSwitchedOff ()) (foldVecElem elem)
            (fold |> Option.map (fun (f, _, _, _) -> f))
    let licensedSquare = (foldForm = Blade.Optimize.RecStepFoldForm.RecStepInTeamPartials)
    // PM35: a RING trajectory (rec-fold-ring rewrote the row subscripts to
    // `Int64(n) % R`): row n is slot n % R. Its rows are gone after the team,
    // so a form that folds complete rows after it cannot run over it --
    // fail closed to the plain serial loop (the ring is correct there).
    let ringSlots =
        match cellLoop with
        | IRForRange (_, _, _, cb) ->
            (match unrollLetChain cb with
             | (lets, _) ->
                match List.tryLast lets with
                | Some (_, IRAssign (IRIndex (_, [ Blade.Optimize.RecRingOfStep vid r; _ ], _), _)) -> Some r
                | _ -> None)
        | _ -> None
    if ringSlots.IsSome && foldForm = Blade.Optimize.RecStepFoldForm.RecStepStrictPostPass then
        declined "the trajectory is a ring (rec-fold-ring) and this build's row fold reads complete rows after the team (the planner predicted otherwise): the plain serial loop runs over the ring"
                 (Some (ompSuppressedPhrase "rec-step-parallel: the trajectory is a ring and the row fold would read complete rows after the team"))
    else
    let rowSlot = match ringSlots with Some r -> $"(__kv{vid} %% {r}LL)" | None -> $"__kv{vid}"
    // The strict post-pass runs rows in PARALLEL only under the outer fold
    // kernel's own `where omp` (the row-slot gate, G35): the step's spatial
    // request never licenses the row axis (objection 10).
    let parallelRows =
        match fold with
        | Some (f, _, _, _) -> f.OuterRequest && f.Term = Some Blade.Optimize.CellTerm.Square
        | None -> false
    let nVar = $"__kv{vid}"   // `__kv`: `__k8` is a clang predefined macro (see the for-in counter)
    let t = $"__rsT_{vid}"
    let rn = $"__rsn_{vid}"
    let part = $"__rspart_{vid}"
    let nt = $"__rsnt_{vid}"
    let slot = $"__rsslot_{vid}"
    let i1 = ind + "    "
    let i2 = i1 + "    "
    let i3 = i2 + "    "
    (ompApiUsedCell ()).Value <- true
    (foldLanesUsedCell ()).Value <- true
    // Render a let chain at `indent` with the loop variable bound; a let in
    // `overrides` is bound to that C++ name instead of rendered.
    let renderLets (ctx0: CodeGenContext) (indent: int) (lets: (IRId * IRExpr) list) (overrides: Map<IRId, string>) =
        let (code, ctx') =
            lets |> List.fold (fun (accCode, accCtx) (id, value) ->
                match Map.tryFind id overrides with
                | Some nm -> (accCode, addVarName id nm accCtx)
                | None ->
                    setAllocOwner (Some id)
                    let tempName = (localVarName id)
                    let tempBinding = { Id = id; Name = tempName; Type = inferExprType value; Value = value; IsConst = true; IsMutable = false }
                    let (code, ctx') = genBinding { accCtx with Indent = indent } tempBinding builder
                    (accCode @ code, { ctx' with Indent = ctx0.Indent })) ([], ctx0)
        setAllocOwner None
        (code, ctx')
    // One loop-body frame per rendered loop body, as the plain loop keeps
    // (the bodies here allocate nothing: views, scalars, the cell loop's own
    // frame); the frees are emitted where the plain loop would emit them.
    let withLoopFrame (lets: (IRId * IRExpr) list) (indent: string) (render: unit -> string list) =
        let escapes = computeScopeEscapes ctx LoopScope lets
        let allocDepth = allocScopeDepth ()
        pushAllocScope SLoop escapes
        noteLeavingLets (literalsLeavingScope ctx LoopScope lets)
        try
            let code = render ()
            (code, popAllocScopeFrees indent)
        finally truncateAllocScopeStack allocDepth
    let innerCtx = addVarName vid nVar ctx
    // The region's loop body: lag views, the cell loop over the chunk, the
    // licensed partial.
    let (regionBody, regionFrees) =
        withLoopFrame (lagLets @ [ (wId, cellLoop) ]) i3 (fun () ->
            let (lagCode, ctx1) = renderLets innerCtx (ctx.Indent + 3) lagLets Map.empty
            entry.ChunkBounds.Value <- Some ("(int64_t)__rlo", "(int64_t)__rhi")
            let (cellCode, _) =
                try renderLets ctx1 (ctx.Indent + 3) [ (wId, cellLoop) ] Map.empty
                finally entry.ChunkBounds.Value <- None
            let partial =
                if licensedSquare then
                    // The configured lane count (BLADE_FOLD_LANES=4|8), as the
                    // prodsum emitter's own self-dot takes it.
                    let lanes = foldVecLanes VecSq
                    [ i3 + $"{part}[(size_t){nVar} * (size_t){t} + (size_t)__rt] = __rhi > __rlo ? blade_fold::sq<{elem}, {lanes}>({bufName}.data[{rowSlot}] + __rlo, __rhi - __rlo) : ({elem})0;   // this worker's chunk of the row it just wrote" ]
                else []
            let replayCode =
                match replayRow, (recReplayActiveCell ()).Value with
                | Some row, Some (_, snaps) ->
                    // This condition uses only the private step ordinal and
                    // immutable shared inputs: every worker meets the same
                    // barriers. The first sweep synchronizes at snapshots only;
                    // the print sweep synchronizes at every completed row.
                    let needed =
                        "__rp_emit" :: (snaps |> Map.toList |> List.map (fun (p, _) -> $"{nVar} == {p}LL"))
                        |> String.concat " || "
                    [ i3 + $"if ({needed}) {{"
                      "#if defined(_OPENMP)"
                      "#pragma omp barrier"
                      "#pragma omp single"
                      "#endif"
                      i3 + "    {"
                      i3 + $"        __rp_k = (size_t){nVar};" ]
                    @ genReplayRowStmt { innerCtx with Indent = ctx.Indent + 5 } row
                    @ [ i3 + "    }"  // implicit single exit barrier protects the consumed slot
                        i3 + "}" ]
                | _ -> []
            lagCode @ cellCode @ partial @ replayCode)
    let region =
        let synchronization =
            if replayRow.IsSome then "barriers only at complete-row snapshot/print consumers"
            else "no per-step synchronization (a worker reads only its own cells of earlier rows)"
        [ ind + $"{{   // rec-step-parallel v1: one persistent team over the recursion's steps -- fixed contiguous x ownership, {synchronization}"
          i1 + $"const size_t {rn} = (size_t){entry.Cells}LL;"
          i1 + $"int {t} = blade_omp_get_max_threads();"
          i1 + $"if ((size_t){t} > {rn}) {t} = (int){rn};"
          i1 + $"if ({t} < 1) {t} = 1;" ]
        @ (if licensedSquare then
               [ i1 + $"{elem}* {part} = new {elem}[(size_t)({hiStr}) * (size_t){t}]();   // per-row, per-worker partials of the row self-dot"
                 i1 + $"int {nt} = 1;" ]
           else [])
        @ [ i1 + $"BLADE_OMP_PARALLEL_NUM_THREADS({t})"
            i1 + "{"
            i2 + "const int __rnt = blade_omp_get_num_threads();"
            i2 + "const int __rt = blade_omp_get_thread_num();"
            i2 + $"const size_t __rlo = blade_fold::chunk_lo({rn}, (size_t)__rt, (size_t)__rnt);"
            i2 + $"const size_t __rhi = blade_fold::chunk_lo({rn}, (size_t)__rt + 1, (size_t)__rnt);" ]
        @ (if licensedSquare then [ i2 + $"if (__rt == 0) {nt} = __rnt;" ] else [])
        @ [ forLoopFrom i2 nVar loStr hiStr ]
        @ regionBody
        @ regionFrees
        @ [ i2 + "}"
            i1 + "}" ]
    // After the team: the row fold's combine.
    let post =
        match fold with
        | None -> []
        | Some (_, (r, rv), (p, pv), (a, av)) ->
            let pName = (localVarName p)
            if licensedSquare then
                let (combine, combineFrees) =
                    withLoopFrame [ (a, av) ] i2 (fun () ->
                        let (code, _) = renderLets (addVarName p pName innerCtx) (ctx.Indent + 2) [ (a, av) ] Map.empty
                        code)
                [ i1 + "// the row partials combined ascending from +0 per row, then the time chain ascending from its seed"
                  forLoopFrom i1 nVar loStr hiStr
                  i2 + $"{elem} {pName} = ({elem})0;"
                  i2 + $"for (int __rsi = 0; __rsi < {nt}; __rsi++) {pName} = {pName} + {part}[(size_t){nVar} * (size_t){t} + (size_t)__rsi];" ]
                @ combine @ combineFrees
                @ [ i1 + "}"
                    i1 + $"delete[] {part};" ]
            elif parallelRows then
                // K on each COMPLETE row into its slot, rows in parallel
                // under F's own request (each row's chain whole, in K's own
                // text), then the time chain over the slots in order.
                let (slotBody, slotFrees) =
                    withLoopFrame [ (r, rv); (p, pv) ] i2 (fun () ->
                        let (code, _) = renderLets innerCtx (ctx.Indent + 2) [ (r, rv); (p, pv) ] Map.empty
                        code @ [ i2 + $"{slot}[{nVar}] = {pName};" ])
                let (combine, combineFrees) =
                    withLoopFrame [ (a, av) ] i2 (fun () ->
                        let (code, _) = renderLets (addVarName p pName innerCtx) (ctx.Indent + 2) [ (a, av) ] Map.empty
                        code)
                recordOmpConstruct subject "BLADE_OMP_PARALLEL_FOR" "rec-step-parallel: the row kernel on complete rows into indexed slots, rows in parallel under the outer fold kernel's `where omp` (each row's chain whole); the time chain over the slots in order"
                [ i1 + "// strict: the row kernel on each COMPLETE row into its slot (rows in parallel under the outer fold kernel's own `where omp`; each chain whole), then the time chain over the slots in order"
                  i1 + $"{elem}* {slot} = new {elem}[(size_t)({hiStr})]();"
                  i1 + "BLADE_OMP_PARALLEL_FOR"
                  forLoopFrom i1 nVar loStr hiStr ]
                @ slotBody @ slotFrees
                @ [ i1 + "}"
                    forLoopFrom i1 nVar loStr hiStr
                    i2 + $"const {elem} {pName} = {slot}[{nVar}];" ]
                @ combine @ combineFrees
                @ [ i1 + "}"
                    i1 + $"delete[] {slot};" ]
            else
                // Serial: K on each complete row, then F -- the fused fold's
                // own statements, after the team instead of between the steps.
                let (body, frees) =
                    withLoopFrame [ (r, rv); (p, pv); (a, av) ] i2 (fun () ->
                        let (code, _) = renderLets innerCtx (ctx.Indent + 2) [ (r, rv); (p, pv); (a, av) ] Map.empty
                        code)
                [ i1 + "// the row fold after the team, serial: the row kernel on each complete row, then the time chain, in order"
                  forLoopFrom i1 nVar loStr hiStr ]
                @ body @ frees
                @ [ i1 + "}" ]
    let form =
        match fold with
        | None -> "persistent team; no row fold"
        | Some _ when licensedSquare -> "persistent team; licensed row partials per worker chunk (self-dot K-lanes), combined ascending per row; time chain in order"
        | Some _ when parallelRows -> "persistent team; strict post-pass: complete-row slots in parallel under the outer fold kernel's `where omp`, time chain in order"
        | Some _ -> "persistent team; strict post-pass: complete rows serially, time chain in order"
    recordCodegenDecision "rec-step-parallel" subject Blade.Effects.Applied
        [ $"applied -- {form}"; $"the `where omp` request of `{entry.KernelName}` (the step's final map)" ]
    recordOmpConstruct subject $"BLADE_OMP_PARALLEL_NUM_THREADS({t})" "rec-step-parallel: the recursion's time loop inside one team, each worker owning a contiguous x chunk for every step"
    let code = forceCode @ region @ post @ [ ind + "}" ]
    Ok (code, addVarName binding.Id name ctx)



and genBindChainBinding (ctx: CodeGenContext) (binding: IRBinding) (_builder: IRBuilder) (comp: IRExpr) (_cont: IRExpr) : string list * CodeGenContext =
    let ind = indentStr ctx
    let name = bindingCppName binding
    // Monadic bind: defer if comp is a deferred computation
    let isCompDeferred =
        match comp with
        | IRVar (id, _) -> Map.containsKey id ctx.DeferredComputations
        | IRApplyCombinator _ | IRComposeApply _ | IRParallel _ | IRFusion _ | IRFunctorMap _ -> true
        | _ -> false
    if isCompDeferred then
        let ctx' = addVarName binding.Id name ctx
        let ctx' = { ctx' with DeferredComputations = Map.add binding.Id binding.Value ctx'.DeferredComputations }
        ([$"{ind}// {name} = <deferred bind>"], ctx')
    else
        // Scalar bind: cont(comp)
        let code = genScalarBinding ctx name binding.Value binding.Type
        let ctx' = addVarName binding.Id name ctx
        (code, ctx')



/// PRINT REPLAY: the replay binding's emission (an admitted plan). Snapshot
/// storage is declared at main's scope, then the sweep -- the binding's let
/// chain, statement for statement -- is ONE lambda run here with emit = false
/// (filling the snapshots, failing where the step fails) and again by x's
/// print with emit = true (genPrintStatements), both through
/// blade_rt::replay_sweep.
and genRecReplaySweep (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) (plan: RecReplayPlan) : string list * CodeGenContext =
    let ind = indentStr ctx
    let name = bindingCppName binding
    let trailing = plan.Extents.Tail
    // The snapshot bindings' own C++ names (bindingCppName at plan time):
    // the later readers render exactly these.
    let snapNames = plan.Snapshots |> List.map (fun (p, _, cpp) -> (p, cpp)) |> Map.ofList
    let snapDecls =
        snapNames |> Map.toList |> List.collect (fun (_, cpp) ->
            match trailing with
            | [] -> [ $"{ind}{plan.ElemCpp} {cpp} = {plan.ElemCpp}();" ]
            | _ ->
                let k = trailing.Length
                let exts = trailing |> List.map string |> String.concat ", "
                [ $"{ind}static constexpr const size_t {cpp}_extents[{k}] = {{ {exts} }};"
                  denseDecl ind (plan.ElemCpp) k cpp ($"{cpp}_extents") ])
    let active = recReplayActiveCell ()
    let saved = active.Value
    active.Value <- Some (plan, snapNames)
    let inner = { ctx with Indent = ctx.Indent + 1 }
    let (lets, _) = unrollLetChain binding.Value
    // The sweep's own pools (the ring, row temporaries) are freed when each
    // run ends: nothing it allocates escapes (snapshots are filled cell by
    // cell into storage declared outside the lambda).
    let allocDepth = allocScopeDepth ()
    pushAllocScope SLoop Set.empty
    let bodyCode =
        try
            let (code, _) =
                lets |> List.fold (fun (accCode, accCtx) (id, value) ->
                    setAllocOwner (Some id)
                    let tempBinding =
                        { Id = id; Name = (localVarName id); Type = inferExprType value
                          Value = value; IsConst = true; IsMutable = false }
                    let (code, ctx') = genBinding accCtx tempBinding builder
                    (accCode @ code, ctx')) ([], inner)
            setAllocOwner None
            code @ popAllocScopeFrees (ind + "    ")
        finally
            active.Value <- saved
            truncateAllocScopeStack allocDepth
    let code =
        [ $"{ind}// {name}: `{plan.TargetName}`'s ring sweep (rec-print-replay v1): run here to fill its snapshots, again at its print" ]
        @ snapDecls
        @ [ $"{ind}auto {plan.Sweep} = [&](bool __rp_emit) {{"
            $"{ind}    bool __rp_first = true; size_t __rp_k = 0;"
            $"{ind}    (void)__rp_emit; (void)__rp_first; (void)__rp_k;" ]
        @ bodyCode
        @ [ $"{ind}}};"
            $"{ind}blade_rt::replay_sweep({plan.Sweep}, false);" ]
    (code, addVarName binding.Id name ctx)

/// One completed row of a replayed trajectory (IRReplayRow inside the sweep
/// genRecReplaySweep emits): printed in the trajectory's print regime when the
/// sweep runs for the print (rank 1: one value per row; rank 2: `[a, b]` per
/// row; rank >= 3: every cell in one flat run), else copied to the snapshot
/// of its row, if any. Rows complete in order 0, 1, ..., so `__rp_k` is the
/// row's ordinal.
and genReplayRowStmt (ctx: CodeGenContext) (row: IRExpr) : string list =
    let ind = indentStr ctx
    match (recReplayActiveCell ()).Value with
    | None ->
        let err = exprError "print-replay row outside its sweep"
        [ $"{ind}{err};" ]
    | Some (plan, snapNames) ->
        let trailing = plan.Extents.Tail
        let i1 = ind + "    "
        let ivar d = $"__rp_i{d}"
        let subs = trailing |> List.mapi (fun d _ -> $"[{ivar d}]") |> String.concat ""
        // nested loops over the row's cells (row-major), `body` innermost
        let overCells (baseInd: string) (body: string -> string list) =
            let pad (k: int) = String.replicate k "    "
            let opens = trailing |> List.mapi (fun d e -> baseInd + pad d + $"for (size_t {ivar d} = 0; {ivar d} < {e}; {ivar d}++) {{")
            let inner = body (baseInd + pad trailing.Length)
            let closes = trailing |> List.mapi (fun d _ -> baseInd + pad (trailing.Length - 1 - d) + "}")
            opens @ inner @ closes
        let printRow =
            match trailing with
            | [] ->
                [ $"{i1}    if (!__rp_first) cout << \", \";"
                  $"{i1}    __rp_first = false;"
                  $"{i1}    cout << blade_rt::pv(__rp_row);" ]
            | [ e ] when plan.Rank = 2 ->
                [ $"{i1}    if (!__rp_first) cout << \", \";"
                  $"{i1}    __rp_first = false;"
                  $"{i1}    cout << \"[\";"
                  $"{i1}    for (size_t __rp_i0 = 0; __rp_i0 < {e}; __rp_i0++) {{"
                  $"{i1}        if (__rp_i0) cout << \", \";"
                  $"{i1}        cout << blade_rt::pv(__rp_row[__rp_i0]);"
                  $"{i1}    }}"
                  $"{i1}    cout << \"]\";" ]
            | _ ->
                overCells (i1 + "    ") (fun ci ->
                    [ $"{ci}if (!__rp_first) cout << \", \";"
                      $"{ci}__rp_first = false;"
                      $"{ci}cout << blade_rt::pv(__rp_row{subs});" ])
        let copies =
            snapNames |> Map.toList |> List.collect (fun (p, snap) ->
                let assign =
                    match trailing with
                    | [] -> [ $"{i1}        {snap} = __rp_row;" ]
                    | _ -> overCells (i1 + "        ") (fun ci -> [ $"{ci}{snap}{subs} = __rp_row{subs};" ])
                [ $"{i1}    if (__rp_k == {p}) {{" ] @ assign @ [ $"{i1}    }}" ])
        [ $"{ind}{{"
          $"{i1}auto&& __rp_row = {exprToCppCtx ctx row};"
          $"{i1}if (__rp_emit) {{" ]
        @ printRow
        @ (if copies.IsEmpty then [ $"{i1}}}" ]
           else [ $"{i1}}} else {{" ] @ copies @ [ $"{i1}}}" ])
        @ [ $"{i1}++__rp_k;"
            $"{ind}}}" ]

and genLetChainBinding (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder) : string list * CodeGenContext =
    let name = bindingCppName binding
    // Force each deferred producer this block reads positionally (`A(i)` over
    // a still-deferred computed array) at the block's OUTER indent -- the
    // chain's own indent, never inside a let's loop body, where materializing
    // would re-run the producer per iteration or dangle its loop var -- and
    // just before THE LET THAT FIRST READS IT (the tail: just before the
    // final binding). The lets of a block are statements (formalism 2.4,
    // decision 6, R1 (d)): a later let's producer forced ahead of the whole
    // chain failed before an earlier let did (gap G60 / G77, the block
    // hoist). The SET forced is the chain's positional reads as the whole
    // chain names them (chainReads, the ctx at the chain's start), so a
    // block-local deferred binding keeps its own let's forcing and every map
    // the chain reads is still materialized -- and printed -- on a run that
    // completes; only its place moves. A let that is a bare ALIAS of such a
    // map (`let b = g`) is a forcing use of it (formalism 10.2) and forces it
    // there, as the whole-chain force did before the alias was emitted.
    // Writes cannot tell the places apart: a write to storage a still-used
    // map reads is refused at lowering (the borrow rule, BL4005).
    //
    // A chain whose VALUE is a TUPLE leaves that tuple's own reads to the
    // final binding (round-3 W1-3): the tuple's members are evaluated left to
    // right AFTER the chain's lets, each forcing its own dependencies at its
    // own position (genMemberOrderedTupleBinding, or the tuple binding's own
    // pre-pass); forcing them here would run a member's producer ahead of the
    // chain's lets and of the tuple's earlier members. The final binding is
    // emitted at this chain's indent, so the outer-indent rule still holds.
    let (lets, finalExpr) = unrollLetChain binding.Value
    let tupleTail = match finalExpr with IRTuple _ -> true | _ -> false
    let chainReads =
        if tupleTail then lets |> List.collect (snd >> collectDeferredPositionalReads ctx) |> Set.ofList
        else collectDeferredPositionalReads ctx binding.Value |> Set.ofList
    // A let that FOLDS or COPIES such a map whole BY NAME on its spine
    // (`reduce(g, (+))` whose producer the type checker did not splice, `g
    // |> compute`) evaluates every cell of it there on every completing run,
    // so the map is forced at that let too: the fold then reads the stored
    // array instead of running the producer a second time beside the later
    // positional read. (A fold whose producer was spliced names no g: it
    // runs the producer itself, as it did before the per-let forcing.)
    let wholeUsesOf (value: IRExpr) : IRId list =
        let found = System.Collections.Generic.List<IRId>()
        let note (id: IRId) = if chainReads.Contains id && not (found.Contains id) then found.Add id
        value |> visitStatementSpine (fun e ->
            match e with
            | IRReduce (IRVar (id, _), _, _) | IRCompute (IRVar (id, _)) -> note id
            | _ -> ()) ignore
        List.ofSeq found
    // A let whose VALUE is itself a let chain -- a block nested as the value
    // (`let a = { let p = ..; let q = g(0); p + q }`), or an operand block the
    // lift moved into the value's own chain -- is emitted by this function
    // again (genBinding's IRLet arm), whose per-let forcing places each read
    // before the nested let that reads it, at any depth. Forcing its reads
    // here, at the outer let's start, would run a later nested let's map
    // ahead of an earlier nested let (the reviewer's c01: BL8013 where the
    // interpreter fails BL8006 at the first nested let). A chain the
    // lowering builds for one user statement (a checked cast, a let-rec
    // elaboration) is a let chain too: its per-let forces then sit inside
    // that one statement, which decision 6 leaves free (R2).
    let forceBefore (accCtx: CodeGenContext) (value: IRExpr) : string list * CodeGenContext =
        if chainReads.IsEmpty then ([], accCtx) else
        match value with
        | IRLet _ -> ([], accCtx)
        | _ ->
        let alias = match value with IRVar (id, _) when chainReads.Contains id -> [ id ] | _ -> []
        let ids = alias @ wholeUsesOf value @ (collectDeferredPositionalReads accCtx value |> List.filter chainReads.Contains)
        forceDeferredBindingIds accCtx builder ($"{name}__def") ids
    // Block expression: unroll the IRLet chain into sequential bindings
    let (allCode, foldCtx) =
        lets |> List.fold (fun (accCode, accCtx) (id, value) ->
            let (forceCode, accCtx) = forceBefore accCtx value
            let tempName = (localVarName id)
            let tempBinding = {
                Id = id; Name = tempName; Type = inferExprType value
                Value = value; IsConst = true; IsMutable = false
            }
            let (code, ctx') = genBinding accCtx tempBinding builder
            (accCode @ forceCode @ code, ctx')
        ) ([], ctx)
    let (tailForce, foldCtx) = if tupleTail then ([], foldCtx) else forceBefore foldCtx finalExpr
    // Generate the final named binding.
    //
    // Double-materialize elision: a chain whose VALUE is a bare reference to
    // one of its own inner lets (`{ let buf = zeros(...); ...; buf }` -- the
    // recursive-array elaboration's exact shape) would otherwise go through
    // genVarAliasBinding's assignability deep copy, leaving BOTH the staging
    // buffer and the copy live for the rest of the program, since module
    // bindings are never scope-freed: 2x the footprint of every `let rec`
    // trajectory (~1.5 GB of 09_qg_atmosphere's residency, measured). The
    // staging let is block-scoped -- no name outside this chain can reach
    // it -- so the final binding may ALIAS its wrapper instead, under
    // canAliasStagingLet's three conditions (sole-owned fresh pool, no assign
    // leaking it out of the chain, no rival alias).
    //
    // The original form also required an EMPTY alloc-scope stack, on the
    // reasoning that a function/loop frame's registration plus escape analysis
    // already recycled the block. That gate is gone: it is the frame case that
    // leaks hardest (a `let rec` built inside a function is re-materialized on
    // EVERY call), and the alias changes nothing the frame reasons about --
    // both the staging alloc and the elided copy carry the same owner stamp
    // (setAllocOwner is per OUTER let), so the frame simply tracks one
    // allocation instead of two.
    let aliasableStagingRef =
        match finalExpr with
        | IRVar (srcId, _) -> canAliasStagingLet lets None srcId []
        | _ -> false
    let finalBinding = {
        Id = binding.Id; Name = name; Type = binding.Type
        Value = finalExpr; IsConst = binding.IsConst
        // Dropping the mutability marks routes genVarAliasBinding to its
        // plain-alias arm; assignment through the binding then writes the
        // sole-owner staging pool, which is observationally identical.
        IsMutable = binding.IsMutable && not aliasableStagingRef
    }
    // A block-local `let rec` arrives here with its id in MutableArrayLets
    // (every block array let is assignable), which genVarAliasBinding checks
    // INDEPENDENTLY of IsMutable -- lift the membership for the final bind
    // only, restoring the caller-visible set afterwards.
    let foldCtxForFinal =
        if aliasableStagingRef
        then { foldCtx with MutableArrayLets = Set.remove binding.Id foldCtx.MutableArrayLets }
        else foldCtx
    let (finalCode, finalCtx) = genBinding foldCtxForFinal finalBinding builder
    let finalCtx =
        if aliasableStagingRef
        then { finalCtx with MutableArrayLets = foldCtx.MutableArrayLets }
        else finalCtx
    (allCode @ tailForce @ finalCode, finalCtx)


