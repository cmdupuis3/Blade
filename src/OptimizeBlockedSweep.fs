// Blocked sweeps, rule blocked-sweep: stored maps computed block by block inside the reduction join that folds them, and its side table.
module Blade.OptimizeBlockedSweep

open Blade.Types

open Blade.Ast
open Blade.IR
open Blade.IRMono
open Blade.OptimizeGates
open Blade.OptimizeAnalysis
open Blade.OptimizePlans
open Blade.OptimizeHotRow
open Blade.OptimizeEpilogueLegs
open Blade.OptimizeMemberHoist
open Blade.OptimizeCompaction
open Blade.OptimizeCompactRows
open Blade.OptimizeGroupAgg
open Blade.OptimizeTranspose
open Blade.OptimizeInPlace
open Blade.OptimizeStreaming
open Blade.OptimizeAssemblyDest
open Blade.OptimizeSiblingMaps

// ===========================================================================
// BLOCKED SWEEPS (perf review a1; BLADE_BLOCKED_SWEEP, rule `blocked-sweep`).
//
//     let x = method_for(range<I>) <@> f |> compute      (stored, read again)
//     let y = method_for(range<I>) <@> g |> compute
//     let (p, a, b) = one reduction join over x and y
//
// Each map walks memory once and the join walks it all again: at sizes past
// the caches, the join waits for cells the maps have just written. Here the
// maps' loops move down to the join, and the join's sweep runs in blocks of
// `blockCells` cells: each block computes and stores the maps' cells, then folds
// them out of the first-level cache. Every map stays stored, whole, at its own
// allocation; nothing but the order of independent work changes.
//
// A SIDE TABLE, as the sibling maps' is, and with their reasons: the loops of
// the earlier statements move DOWN to the last one, which is unobservable when
//   * each map's kernel is closed-total (no cell fails, so no failure moves) and
//     writes nothing;
//   * no statement between a map and the join writes, has a provider effect or
//     a lifetime barrier, or reads the map -- a map of the group may read an
//     earlier one, by plain co-iteration only (the same cell);
//   * no storage of a map, or of what a map reads, changes hands before the
//     join (scratch reuse, donors; the early release schedule reads `isProtected`);
//   * no other plan claims a map.
// The interpreter runs the IR as written. The C++ emitter realizes the plan in
// the join's own loop (CodeGenFusion), in the serial form and in each thread's
// chunk; where it cannot, the maps' loops run right before the join.
// ===========================================================================

let blockCells = blockedSweepCells
/// The arrays one block may touch (`blockedSweepCells` is chosen for this many).
let maxStreams = 8

module BlockedSweepTable =
    type State = BlockedSweepTableState
    let private get () = (plans ()).BlockedSweeps
    let record (p: BlockedSweepPlan) (inputs: Set<IRId>) =
        let s = get ()
        updatePlans (fun o ->
            { o with
                BlockedSweeps =
                    { ByConsumer = Map.add p.Consumer p s.ByConsumer
                      ByProducer = p.Producers |> List.fold (fun m id -> Map.add id p.Consumer m) s.ByProducer
                      Protected = Set.unionMany [ s.Protected; inputs; Set.ofList p.Producers ] } })
    let tryConsumer (id: IRId) : BlockedSweepPlan option = Map.tryFind id (get ()).ByConsumer
    /// The join a map's loop moves to.
    let tryProducer (id: IRId) : IRId option = Map.tryFind id (get ()).ByProducer
    /// A map of a group, or an array its moved loop still reads.
    let isProtected (id: IRId) : bool = Set.contains id (get ()).Protected

let recordBlockedSweep (subject: string) (outcome: Blade.Effects.DecisionOutcome) (evidence: string list) =
    Blade.Effects.Decisions.record
        { Blade.Effects.Rule = "blocked-sweep"; Version = 1; Span = Blade.Ast.noSpan
          Subject = subject; Outcome = outcome; Evidence = evidence }

let planBlockedSweeps (programFuncs: IRCallable list) (foreignRefs: Set<IRId>) (singleModule: bool) (modul: IRModule) : unit =
    if modul.Functions |> List.exists _.IsCudaKernel || Blade.Knobs.tileCacheOn () then () else
    let enabled = blockedSweepEnabled ()
    let own = modul.Functions |> List.map (fun f -> (f.Id, f)) |> Map.ofList
    let funcs = programFuncs |> List.fold (fun m f -> if Map.containsKey f.Id m then m else Map.add f.Id f m) own
    let resolve (k: IRExpr) = resolveCallableIn funcs k
    let writes = scheduleMayWriteWithCallbacksIn programFuncs modul
    let barrier = scheduleHasLifetimeBarrierIn programFuncs modul
    let payloadOf = intervalPayloadOf modul
    let deferred = widenDeferred modul (modul.Functions @ programFuncs) (fun _ -> false)
    let letOwners = System.Collections.Generic.Dictionary<IRId, int>()
    for f in modul.Functions do
        iterIRExpr (fun n ->
            match n with
            | IRLet (id, _, _) -> letOwners[id] <- (match letOwners.TryGetValue id with | true, c -> c + 1 | _ -> 1)
            | _ -> ()) f.Body
    let reuse = PoolReuseTable.donors ()
    let reusers = reuse |> Map.toSeq |> Seq.map fst |> Set.ofSeq
    let donors =
        Set.union (reuse |> Map.toSeq |> Seq.map snd |> Set.ofSeq)
                  (modul.Functions |> List.choose (fun f -> PoolReuseTable.tryReturnDonor f.Id) |> Set.ofList)
    /// Every id `e` reads, through every callable reachable from it.
    let reachRefs (e: IRExpr) : Set<IRId> =
        let seen = System.Collections.Generic.HashSet<IRId>()
        let acc = System.Collections.Generic.HashSet<IRId>()
        let rec go (x: IRExpr) =
            for id in collectVarRefsIR x do
                acc.Add id |> ignore
                match Map.tryFind id funcs with
                | Some c when seen.Add c.Id ->
                    for cap in c.Captures do acc.Add cap.Id |> ignore
                    go c.Body
                | _ -> ()
        go e
        Set.ofSeq acc
    let claimedBy (id: IRId) : string option =
        if (HotRowTable.tryProducer id).IsSome || (HotRowTable.tryConsumer id).IsSome then Some "the hot-row / cell-epilogue plan"
        elif (SiblingMapTable.tryMember id).IsSome then Some "the sibling-maps plan"
        elif (EpilogueLegTable.tryProducer id).IsSome || (EpilogueLegTable.tryJoin id).IsSome then Some "the epilogue-legs plan"
        elif (CompactRowTable.tryProducer id).IsSome || (CompactRowTable.tryConsumer id).IsSome then Some "the compact-row-classes plan"
        elif (CompactionTable.tryMask id).IsSome || (CompactionTable.tryCompound id).IsSome || (CompactionTable.tryFoldMap id).IsSome then Some "the compaction-fusion plan"
        elif (GroupAggTable.tryPeel id).IsSome || (GroupAggTable.tryGroupBy id).IsSome then Some "the group-aggregate plan"
        elif not (MemberHoistTable.plansOf id).IsEmpty then Some "the membership-hoist plan"
        elif (RecStepTable.tryStep id).IsSome then Some "the threaded recursion step"
        elif AliasElideTable.contains id then Some "the read-only alias plan"
        elif SinkStreamTable.contains id then Some "the provider-sink-stream plan"
        elif AssemblyDestTable.contains id then Some "the assembly-dest plan"
        elif GroupRowMapTable.contains id then Some "the group-rowmap plan"
        elif reusers.Contains id || donors.Contains id then Some "scratch pool reuse"
        elif foreignRefs.Contains id then Some "another module (a foreign reader)"
        elif modul.ProviderReads.ContainsKey id || modul.ProviderWrites.ContainsKey id || not (bindingSideOperands modul id).IsEmpty then Some "a provider read / write or side-table operands"
        elif (match letOwners.TryGetValue id with | true, c -> c > 1 | _ -> false) then Some "shape specializations (its let id is copied into several callables)"
        else None
    /// The literal length of a plain dense rank-1 array.
    let lengthOf (at: IRArrayType) : int64 option =
        match at.IndexTypes with
        | [ ix ] when ix.Rank = 1 && ix.IxKind = IxKPlain && ix.Symmetry = SymNone && ix.Dependencies.IsEmpty ->
            (match ix.Extent with IRLit (IRLitInt n) when n > 0L -> Some n | _ -> None)
        | _ -> None
    let ids (es: IRExpr list) = es |> List.choose (function IRVar (id, _) -> Some id | _ -> None)
    // WALKER: spine -- a join's leaves; default [other] = "one leaf", safe because consumerOf admits only plain applies
    let rec leavesOf (e: IRExpr) =
        match e with
        | IRFusion (l, r) -> leavesOf l @ leavesOf r
        | other -> [ other ]
    /// The join a statement holds: its cell count and the arrays it co-iterates.
    let consumerOf (v: IRExpr) : (int64 * Set<IRId>) option =
        match v with
        | IRReduceCompute (IRFusion _ as comp, IRTuple _, _) ->
            let leaves =
                leavesOf comp |> List.map (function
                    | IRApplyCombinator i when not i.HasReynolds && i.KernelTDims.IsEmpty && i.KernelOutputRank = 0
                                               && i.KernelInputRanks |> List.forall ((=) 0) && (i.Arrays.Length = 1 || i.IsCoIteration)
                                               && (ids i.Arrays).Length = i.Arrays.Length ->
                        (match i.ArrayTypes |> List.map lengthOf |> List.distinct with
                         | [ Some n ] -> Some (n, ids i.Arrays)
                         | _ -> None)
                    | _ -> None)
            (match leaves |> List.map (Option.map fst) |> List.distinct with
             | [ Some n ] -> Some (n, leaves |> List.choose id |> List.collect snd |> Set.ofList)
             | _ -> None)
        | _ -> None
    /// A stored map whose loop could move: Ok (the arrays it co-iterates, all it reads).
    let producerOf (id: IRId) (n: int64) (v: IRExpr) : Result<ApplyInfo * Set<IRId> * Set<IRId>, string> option =
        match v with
        | IRCompute (IRApplyCombinator info) ->
            (match stripUnits info.OutputType, resolve info.Kernel with
             | ArrayElem outAt, Some k when not outAt.IsVirtual && lengthOf outAt = Some n ->
                let operands = ids info.Arrays
                let reads = reachRefs (IRApplyCombinator info)
                Some (admission {
                    do! noProblem (claimedBy id |> Option.map (fun who -> $"claimed by {who}"))
                    do! require (not info.HasReynolds && info.KernelTDims.IsEmpty && info.KernelOutputRank = 0) "it is not a map of single cells"
                    do! require (info.Arrays.Length = 1 || info.IsCoIteration) "it is an outer product"
                    do! require (info.Arrays |> List.forall (function IRVar _ -> true | IRRange ([ ix ], _) -> ix.IxKind = IxKPlain && ix.Rank = 1 | _ -> false)) "an operand is neither a stored array nor a plain range"
                    do! require (info.ArrayTypes |> List.forall (fun at -> lengthOf at = Some n)) "an operand's length differs from the join's"
                    do! require (not k.IsCommutative && k.CommGroups.IsEmpty && k.AntisymGroups.IsEmpty && not k.IsMpiParallel && not k.IsArityPoly && not k.IsStatic) "its kernel declares symmetry, an MPI strategy, arity polymorphism or is static"
                    do! require (not (writes (IRApplyCombinator info))) "its kernel may write"
                    do! (match Blade.IRTotality.auditApply (Blade.IRTotality.resolveLiteralDivisors resolve) (fun _ -> None) deferred info with
                         | Ok _ -> Ok ()
                         | Error why -> Error $"its kernel is not proved total ({why})")
                    return (info, Set.ofList operands, reads) })
             | _ -> None)
        | _ -> None
    let processSpine (region: string) (stmts: (IRId * string * IRExpr) array) =
        let payload (i: int) = let (id, _, v) = stmts[i] in payloadOf id v
        // `let l = method_for(x)` names x and reads nothing: a loop object runs where it
        // is applied. So it counts as a reader nowhere, and what names it counts as
        // naming its arrays too.
        let isLoopObject (i: int) = match stmts[i] with (_, _, (IRMethodFor _ | IRObjectFor _)) -> true | _ -> false
        let reach : Lazy<Set<IRId>> array =
            let direct = Array.init stmts.Length (fun i -> lazy (reachRefs (payload i)))
            Array.init stmts.Length (fun i ->
                lazy (
                    let through (seen: Set<IRId>) (j: int) =
                        let (id, _, _) = stmts[j]
                        if isLoopObject j && seen.Contains id then Set.union seen (direct[j].Force ()) else seen
                    [ i - 1 .. -1 .. 0 ] |> List.fold through (direct[i].Force ())))
        let moves =
            Array.init stmts.Length (fun i ->
                lazy (let (id, _, _) = stmts[i] in writes (payload i) || intervalHasProviderEffect modul id || barrier (payload i)))
        for c in 1 .. stmts.Length - 1 do
            let (cid, cname, cv) = stmts[c]
            match consumerOf cv with
            | None -> ()
            | Some (n, folded) ->
                // back from the join to the first statement nothing may move past
                let rec walk (i: int) (group: (int * ApplyInfo * Set<IRId>) list) (wanted: Set<IRId>) =
                    if i < 0 then group
                    else
                        let (id, nm, v) = stmts[i]
                        let groupIds = group |> List.map (fun (j, _, _) -> let (g, _, _) = stmts[j] in g) |> Set.ofList
                        // what sits between a map and the join may not read the map
                        let readBetween =
                            [ i + 1 .. c - 1 ] |> List.exists (fun j ->
                                let (sid, _, _) = stmts[j]
                                not (groupIds.Contains sid) && not (isLoopObject j) && (reach[j].Force ()).Contains id)
                        // a later map of the group reads this one as an operand, never in its kernel
                        let readAside = group |> List.exists (fun (_, info, _) -> (reachRefs info.Kernel).Contains id)
                        let next =
                            if not (wanted.Contains id) then None
                            else
                                match producerOf id n v with
                                | None -> None
                                | Some (Error why) ->
                                    recordBlockedSweep $"{region}.{nm} -> {cname}" (Blade.Effects.Declined why) []
                                    None
                                | Some (Ok _) when readBetween || readAside ->
                                    recordBlockedSweep $"{region}.{nm} -> {cname}" (Blade.Effects.Declined "it is read before the join, or by a later map of the group other than cell by cell") []
                                    None
                                | Some (Ok (info, operands, reads)) -> Some (info, operands, reads)
                        match next with
                        | Some (info, operands, reads) ->
                            walk (i - 1) ((i, info, reads) :: group) (Set.union wanted operands)
                        | None ->
                            // (a statement that stays: may later maps' loops pass it?)
                            if (moves[i].Force ()) then group else walk (i - 1) group wanted
                let group = walk (c - 1) [] folded
                let streams =
                    (group |> List.collect (fun (j, info, _) -> let (id, _, _) = stmts[j] in id :: ids info.Arrays) |> Set.ofList |> Set.union folded).Count
                match group with
                | [] -> ()
                | _ ->
                    let names = group |> List.map (fun (j, _, _) -> let (_, nm, _) = stmts[j] in nm)
                    let subject = $"""{region}: {String.concat ", " names} -> {cname}"""
                    let first = group |> List.head |> fun (j, _, _) -> j
                    let inputs = group |> List.map (fun (_, _, reads) -> reads) |> Set.unionMany
                    let reuserInside = [ first + 1 .. c ] |> List.exists (fun j -> let (id, _, _) = stmts[j] in reusers.Contains id)
                    let ev =
                        [ $"{names.Length} stored map(s) and the join over them run in one sweep of {n} cells, {blockCells} at a time: the join reads each block from the first-level cache, right behind its stores"
                          "every map stays stored whole, at its own allocation; the maps' loops move down to the join"
                          "kernels closed-total (IRTotality) and write-free; no write, provider effect, lifetime barrier or read of a map between it and the join; no storage changes hands before it" ]
                    match admission {
                              do! require (n > blockCells) $"{n} cells are one block"
                              do! require (streams <= maxStreams) $"{streams} arrays would share the first-level cache (at most {maxStreams})"
                              do! require (not reuserInside) "scratch pool reuse hands a pool on before the join"
                              do! require (inputs |> Set.forall (fun i -> not (donors.Contains i))) "an array the maps read donates its pool to scratch reuse"
                              do! require enabled "disabled by BLADE_BLOCKED_SWEEP" } with
                    | Error why -> recordBlockedSweep subject (Blade.Effects.Declined why) ev
                    | Ok () ->
                        BlockedSweepTable.record
                            { Consumer = cid; Producers = group |> List.map (fun (j, _, _) -> let (id, _, _) = stmts[j] in id)
                              Names = names; Subject = subject; Cells = n; Evidence = ev } inputs
    // WALKER: spine -- a body's let spine as statements; default = "end of the spine": the tail only reads
    let rec spine (e: IRExpr) acc =
        match e with
        | IRLet (id, v, rest) -> spine rest ((id, $"__v{id}", v) :: acc)
        | _ -> List.rev acc |> Array.ofList
    for f in modul.Functions do
        if not (f.IsStatic || f.IsCudaKernel || f.IsMpiParallel || f.IsArityPoly || hasTypeVarsInSignature f) then
            processSpine (if System.String.IsNullOrEmpty f.SourceName then f.Name else f.SourceName) (spine f.Body [])
    for b in modul.Bindings do
        if (bindingSideOperands modul b.Id).IsEmpty then processSpine b.Name (spine b.Value [])
    if singleModule then
        processSpine "top level" (modul.Bindings |> List.map (fun b -> (b.Id, b.Name, b.Value)) |> Array.ofList)
