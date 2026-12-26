// Fusion-tree assembly: leaf backend classification, merge/join
// compatibility, fused loop nests, compose/parallel application, and the
// deferred-read/capture collectors that feed them.
module Blade.CodeGenFusion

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

/// Execution backend a fusion leaf requests. Backends are whole-leaf: `omp`
/// threads a leaf's outer loop level, while `cuda`/`mpi` are whole-nest
/// device/domain transforms (a leaf is a device kernel launch or a
/// rank-decomposed domain, not a per-level pragma). This granularity is why
/// "cov's inner dim is cuda" really means "cov is a cuda leaf": cuda cannot
/// share a host loop header with a sibling. Serial (no clause) is the default.
type LeafBackend =
    | BkSerial
    | BkOmp
    | BkCuda of blockSize: int
    | BkMpi

/// Classify a leaf's requested backend from its resolved kernel's opt-in
/// flags (parser guarantees at most one of omp/cuda/mpi per where-clause).
/// cuda/mpi are gated by their emit modes exactly like the single-kernel
/// path: outside `blade test --cuda` / `--mpi` (or the corresponding run
/// flag) the clause is INERT and the leaf classifies as serial host -- so a
/// plain host build never spuriously rejects a `where cuda` leaf in a fusion
/// tree; the device co-fusion (and its mixed-backend conflict) engages only
/// when the backend is actually active.
let classifyLeafBackend (info: ApplyInfo) : LeafBackend =
    match resolveKernel info.Kernel with
    | Some rk when rk.Callable.IsCudaKernel && cudaEmitModeEnabled () -> BkCuda rk.Callable.CudaBlockSize
    | Some rk when rk.Callable.IsMpiParallel && mpiEmitModeEnabled () -> BkMpi
    | Some rk when rk.Callable.IsOmpParallel -> BkOmp
    | _ -> BkSerial

/// Whether two backends are the SAME host class for hard-fusion (<&!>)
/// agreement. Only serial and omp are host backends; cuda/mpi are not host.
let internal isHostBackend = function BkSerial | BkOmp -> true | _ -> false

/// Nest-level pragma for a MERGED host nest, honoring the joined host-parallel
/// decision and the staggered shape. A staggered tower must parallelize the
/// OUTER loop only (each outer index owns disjoint output slabs across every
/// leaf -- safe), never `collapse` (collapsing an inner rectangular prefix
/// would re-run a shallow leaf's assignment once per inner iteration -- a race
/// on its cell). A non-staggered merge (all leaves write at the deepest level)
/// may collapse exactly like a single nest, so it defers to genNestPragma.
let genFusedNestPragma (bindings: LoopIndexBinding list) (staggered: bool) (pragmaIndent: string) : string =
    match bindings with
    | [] -> ""
    | outer :: rest ->
        // BUILD KNOB, same rule as genNestPragma (which the non-staggered arm
        // defers to and which is gated on its own): both spellings below open a
        // team, so a serial-emission build returns "" and the caller's marker
        // names the knob. See `ompThreadEmissionEnabled`.
        if not (ompThreadEmissionEnabled ()) then ""
        elif not staggered then genNestPragma bindings pragmaIndent
        else
            let isRectangular (b: LoopIndexBinding) =
                b.BoundDependencies.IsEmpty && b.StrictOffset = 0
            let hasTriangularBelow = rest |> List.exists (fun b -> not (isRectangular b))
            if hasTriangularBelow then
                $"{dynamicRowsPragma outer}\n{pragmaIndent}"
            else
                $"BLADE_OMP_PARALLEL_FOR\n{pragmaIndent}"

/// Check that a set of fusion leaves can legally merge into ONE loop nest.
/// Leaves may have DIFFERENT depths (arities): a shallower leaf's loop levels
/// must prefix-match the deepest leaf's levels (same extent, same triangular
/// bound dependencies, same strict offset, same fused joint rank), because
/// the merged nest reuses the deepest leaf's loop headers and a shallower
/// leaf's assignment executes at its own depth. Arrays do NOT have to match
/// across leaves: each leaf peels its own arrays (identical peels are
/// deduplicated at emission).
/// Returns the primary (deepest) leaf, or a human-readable incompatibility.
let checkMergeCompatible (leafCgs: LoopNestCodeGen list) : Result<LoopNestCodeGen, string> =
    if leafCgs.IsEmpty then Error "no fusion leaves" else
    if leafCgs |> List.exists (_.Bindings.IsEmpty) then
        Error "a leaf has no loop levels (scalar application)"
    else
    let primary = leafCgs |> List.maxBy (_.Bindings.Length)
    let boundEq (a: LoopIndexBinding) (b: LoopIndexBinding) =
        // Same runtime extent: literal-equal, or resolved against the same
        // array dimension (covers a literal vs. runtime rendering of the
        // same axis -- ExtentArrayRef/DimRef name the SAME dimension, so the
        // bound value is identical either way).
        let extentEq =
            match a.Extent, b.Extent with
            | IRLit la, IRLit lb -> la = lb
            | _ -> a.ExtentArrayRef = b.ExtentArrayRef && a.ExtentDimRef = b.ExtentDimRef
        extentEq
        && a.BoundDependencies = b.BoundDependencies
        && a.StrictOffset = b.StrictOffset
        && a.FusedRank = b.FusedRank
    let incompat =
        leafCgs |> List.tryPick (fun cg ->
            cg.Bindings
            |> List.mapi (fun j b -> (j, b))
            |> List.tryPick (fun (j, b) ->
                if boundEq (primary.Bindings[j]) b then None
                else Some ($"loop level {j} of '{cg.OutputName}' does not match '{primary.OutputName}' (extent or triangular structure differs)")))
    match incompat with
    | Some reason -> Error reason
    | None -> Ok primary

/// checkMergeCompatible's rule for a REDUCTION JOIN. Same structural
/// obligations (level count, bound dependencies, triangular offset, fused
/// rank) with ONE relaxation: two legs may take their extent from DIFFERENT
/// arrays. A join's legs are independent reductions that the SOURCE declared
/// share an index space -- `prodsum(s, ct)` walks `s` while `prodsum(ct, ct)`
/// walks `ct`'s source -- so requiring one array to name every level's extent
/// would refuse the shape the feature exists for.
///
/// What is checked instead is exactly what `prodsum` has always checked over
/// its own operands: a provable LITERAL disagreement is an error, an unknown
/// extent is trusted, and the nest takes its bound from the leading leg. The
/// typechecker performs the same comparison one level up (over index types)
/// and refuses there first; this is the codegen-side backstop.
let checkJoinCompatible (leafCgs: LoopNestCodeGen list) : Result<LoopNestCodeGen, string> =
    if leafCgs.IsEmpty then Error "no join legs" else
    if leafCgs |> List.exists (_.Bindings.IsEmpty) then
        Error "a join leg has no loop levels (scalar reduction)"
    else
    let primary = leafCgs |> List.maxBy (_.Bindings.Length)
    let boundOk (a: LoopIndexBinding) (b: LoopIndexBinding) =
        (match a.Extent, b.Extent with
         | IRLit la, IRLit lb -> la = lb
         | _ -> true)
        && a.BoundDependencies = b.BoundDependencies
        && a.StrictOffset = b.StrictOffset
        && a.FusedRank = b.FusedRank
    let incompat =
        leafCgs |> List.tryPick (fun cg ->
            if cg.Bindings.Length <> primary.Bindings.Length then
                Some (sprintf "leg '%s' traverses %d loop level(s) and leg '%s' traverses %d -- every leg of a join folds the same cell grid"
                          cg.OutputName cg.Bindings.Length primary.OutputName primary.Bindings.Length)
            else
                cg.Bindings
                |> List.mapi (fun j b -> (j, b))
                |> List.tryPick (fun (j, b) ->
                    if boundOk (primary.Bindings[j]) b then None
                    else Some ($"loop level {j} of '{cg.OutputName}' does not match '{primary.OutputName}' (extent or triangular structure differs)")))
    match incompat with
    | Some reason -> Error reason
    | None -> Ok primary

/// Generate ONE merged loop nest for a set of fusion leaves (<&!>, fusable
/// <&>, and reduce over fused trees). Nest structure comes from the DEEPEST
/// leaf (validated by checkMergeCompatible); each leaf's assignment emits at
/// its OWN depth, so mixed-arity towers stagger:
///     for i0 { m1[i0] = ..; for i1 { m2[i0][i1] = ..; for i2 { .. } } }
/// with every leaf streaming the shared outer elements from one load. Each
/// leaf's kernel params resolve through its OWN element bindings (never
/// bridged to another leaf's arrays); peels that render identically (shared
/// arrays at shared levels) are emitted once.
///
/// `hostParallel` is the caller's JOINED host-backend decision (<&> = any leaf
/// omp, <&!> = all leaves omp): when true the outer level gets an omp pragma
/// via the staggered-aware genFusedNestPragma; a fused FOLD ignores it (racy
/// scalar accumulators; omp reduction is future work).
///
/// `mpiSlabVar = Some sv` makes the OUTER shared level iterate this rank's
/// slab instead of the full extent (MPI co-fusion: each leaf's output becomes
/// a contiguous outer-row slab, restored by a per-leaf Allgatherv). Under
/// mpi+omp hybrid co-fusion, hostParallel additionally puts a bare
/// `#pragma omp parallel for` on the cell loop inside each rank's slab.
/// `simdFold`: the VECTORIZED FOLD form of a fused fold / reduction join
/// (docs/plans/plan-fp-default-fastest.md). `Some (opStr, accs)` puts
/// `BLADE_OMP_SIMD_REDUCTION(<opStr>:<accs>)` on the (single) loop header and
/// spells every fold leaf's update as the builtin operator, `acc = acc op x`
/// -- the reduction-statement form the clause needs, and what the leaf's
/// wrapper computes (the caller only passes this when every leg's kernel IS
/// that builtin op, `fpReassocSimdOp`). The CALLER owns the gate: one level,
/// no streamed sources, no team, no MPI slab, a plain rectangular head.
///
/// `joinThread`: the THREADED REDUCTION JOIN decision (bench gap G7,
/// `joinedFoldThreadPlan`). `Some (Ok plan)` wraps the ONE shared traversal in
/// one Path B team (`pathBTeamOpen`/`pathBTeamClose`): the single level walks
/// the worker's chunk [__rlo, __rhi), every fold leaf accumulates into its
/// PRIVATE identity-seeded accumulator under one simd reduction clause over
/// them all, share leaves stay per-iteration consts inside the worker's sweep
/// (one evaluation per coordinate), and after the region each leg's partials
/// combine in ascending chunk order onto its seeded accumulator. `Some (Error
/// why)` is a declined request: a leaf map's own request reports `why`. None:
/// no request (today's form, today's markers).
let private genFusedLoopNestStreamedJoinedCore (simdFold: (string * string list) option) (joinThread: Result<JoinedFoldChunkPlan, string> option) (streamed: Map<string, ProviderReadSpec>) (leafCgs: LoopNestCodeGen list) (outerNames: Map<int, string>) (indent: int) (hostParallel: bool) (mpiSlabVar: string option) : string list =
    let ind n = String.replicate n "    "
    let primary = leafCgs |> List.maxBy (_.Bindings.Length)
    let staggered = leafCgs |> List.exists (fun cg -> cg.Bindings.Length <> primary.Bindings.Length)
    let emitOuterOmp = hostParallel && primary.FoldWrapper.IsNone
    let joined =
        match joinThread with
        | Some (Ok p) when primary.Bindings.Length = 1 && not staggered && mpiSlabVar.IsNone -> Some p
        | _ -> None
    let joinDeclined = match joinThread with Some (Error why) -> Some why | _ -> None
    // Per fold leaf (by its accumulator name): the worker-private accumulator.
    let privOf : Map<string, string> =
        match joined with
        | Some p -> p.Legs |> List.mapi (fun i l -> (l.AccName, $"__jp{i}_{p.Tag}")) |> Map.ofList
        | None -> Map.empty
    let ompInstrument = ompTestModeEnabled ()
    // Streamed fiber reads share per-source handles and per-argument
    // buffers -- not thread-safe under a host-parallel outer loop.
    //
    // DELIBERATELY NOT GATED on `ompThreadEmissionEnabled`: the refusal is
    // about the SOURCE (an `omp` clause over streamed reads is an
    // incompatibility the user wrote), so it must not depend on a build knob.
    // The invariant `BLADE_OMP_THREADS` preserves is that it changes WHAT IS
    // EMITTED and never WHICH PROGRAMS COMPILE -- a program that is refused on
    // one deployment build is refused on all of them.
    if emitOuterOmp && not (Map.isEmpty streamed) then
        raise (Blade.Diagnostics.BladeDiagnosticException (Blade.Diagnostics.Codes.backendLimit Blade.Ast.noSpan (sprintf "streamed provider reads are not thread-safe under omp -- bind with .read (streamed sources: %s)"
            (streamed |> Map.toList |> List.map fst |> String.concat ", "))))
    let mutable lines = []
    let mutable depth = indent

    // Per-leaf peeled-name state: (leafIdx, arrayPosition) -> current name.
    let mutable currentNames : Map<int * int, string> = Map.empty
    // Per-leaf kernel-param resolution: leafIdx -> (paramVarId -> final name).
    let mutable paramFinalNames : Map<int, Map<int, string>> =
        leafCgs |> List.mapi (fun li _ -> (li, Map.empty)) |> Map.ofList
    // Streamed sources: accumulated ABSOLUTE site coordinates per
    // (leaf, array position).
    let mutable streamSites : Map<int * int, string list> = Map.empty

    let compoundArrays = compoundArrayNamesOf primary.Bindings
    let mutable atOuterLevel = true
    let mutable blockScopes = 0

    // G7 prologue: ONE team around the whole shared traversal. Rank-1 real
    // operands of the swept level are read through per-worker restrict pool
    // aliases (the same aliases Path B's ChunkSimd form uses; inside the
    // outlined region g++ would otherwise re-read `x.data` through the shared
    // reference), and every fold leg gets a private accumulator seeded with the
    // operator's identity -- never the caller's seed, which is already in the
    // shared accumulator and enters the combine exactly once.
    match joined with
    | Some plan ->
        let lvl0 = primary.Bindings.Head
        let aliasable (e: ElementBinding) =
            e.Virtual.IsRealArray && e.ArrayRank = 1
            && (match e.SlotTag with Some t -> not (t.StartsWith "__halowin") | None -> true)
            && not (Map.containsKey e.ArrayName streamed)
        let aliases =
            leafCgs
            |> List.collect (fun cg -> cg.Bindings.Head.Elements |> List.filter aliasable |> List.map (fun e -> (e.ArrayName, elemTypeToCpp e.ArrayElemType)))
            |> List.distinctBy fst
            |> List.mapi (fun k (nm, ty) -> (nm, ty, $"__jsrc{k}_{plan.Tag}"))
        leafCgs |> List.iteri (fun li cg ->
            for e in cg.Bindings.Head.Elements do
                if aliasable e then
                    match aliases |> List.tryFind (fun (nm, _, _) -> nm = e.ArrayName) with
                    | Some (_, _, alias) -> currentNames <- Map.add (li, e.ArrayPosition) alias currentNames
                    | None -> ())
        let jn = $"__jn_{plan.Tag}"
        let jT = $"__jT_{plan.Tag}"
        let jHad = $"__jhad_{plan.Tag}"
        let ident = if plan.Op = "*" then "1" else "0"
        let chunkPhrase =
            if plan.ChunkSimd then $"one omp simd reduction({plan.Op}) over the {plan.Legs.Length} private accumulators within each chunk"
            else "a scalar private chain per leg within each chunk (BLADE_FOLD_LANES=0/off)"
        recordOmpConstruct plan.Tag "omp parallel num_threads(T) + fixed-order combine"
            $"threaded reduction join (Path B joined chunks, G7): one team over the shared traversal, {chunkPhrase}; each leg's partials combined in ascending chunk order onto its own seed; requested by {plan.Provenance}"
        (ompApiUsedCell ()).Value <- true
        (foldLanesUsedCell ()).Value <- true
        let coverageOpen =
            if ompInstrument then
                [ "// [omp-coverage] thread observation (test mode)"
                  "int __omp_maxth = blade_omp_get_max_threads();"
                  "bool* __omp_seen = new bool[__omp_maxth]();"
                  "int* __omp_team = new int[__omp_maxth]();" ]
            else []
        lines <- lines @ [
            ind depth + $"/* reduction join: threaded (Path B joined chunks, G7) -- one team over the shared traversal, {plan.Legs.Length} private accumulators per chunk, fixed ascending-chunk combine onto each leg's seed */" ]
            @ pathBTeamOpen depth jn jT (genLoopBoundExpr compoundArrays lvl0)
                ((plan.Legs |> List.mapi (fun i l -> $"{l.ElemCpp}* __jpart{i}_{plan.Tag} = new {l.ElemCpp}[{jT}];"))
                 @ [ $"bool* {jHad} = new bool[{jT}]();" ]
                 @ coverageOpen)
                ((aliases |> List.map (fun (nm, ty, alias) -> $"const {ty}* BLADE_RESTRICT {alias} = {nm}.data;"))
                 @ (plan.Legs |> List.mapi (fun i l -> $"{l.ElemCpp} __jp{i}_{plan.Tag} = {ident};"))
                 @ (if ompInstrument
                    then [ "{ int __tn = blade_omp_get_thread_num(); __omp_team[__tn] = __rnt; if (__rhi > __rlo) __omp_seen[__tn] = true; }" ]
                    else []))
        depth <- depth + 3
    | None -> ()

    // Restrict row peels, per leaf. Extra cross-leaf obligation on top
    // of restrictPeelSites' own: leaves SHARE `declaredNames`, and a RealArray
    // peel's emitted name (`A____i0`) is derived from the array + index name
    // only -- not from the leaf -- so two leaves peeling the same array at the
    // same level emit ONE declaration. If one leaf wanted the raw pointer and
    // the other the wrapper, the codes would differ and both would be emitted
    // (a g++ redeclaration). So a (level, ArrayName, RankComponent) key is
    // blocked unless EVERY leaf touching it agrees on the raw peel.
    let leafRestrictSites = leafCgs |> List.map (fun cg -> rawRowPeelSites cg.Bindings) |> List.toArray
    let blockedRawKeys =
        seq {
            for lk in 0 .. leafCgs.Length - 1 do
                let cgk = leafCgs[lk]
                for jj in 0 .. cgk.Bindings.Length - 1 do
                    for e2 in cgk.Bindings[jj].Elements do
                        if not (Set.contains (jj, e2.ArrayPosition) (leafRestrictSites[lk])) then
                            yield (jj, e2.ArrayName, e2.RankComponent)
        } |> Set.ofSeq

    // The shared levels' run-time bounds, once, above the outermost header and
    // its pragma, as a nest of its own reads them (hoistNestBounds): no leaf's
    // kernel, and no leg's fold kernel, may write.
    let (boundDecls, boundNames) = hoistNestBounds primary leafCgs compoundArrays (mpiSlabVar.IsSome || joined.IsSome)
    for d in boundDecls do lines <- lines @ [ind depth + d]

    // The level whose operands' rows are read as runs of their pools (CodeGenLoopNest.directRowPeel).
    let directRowLevel =
        if mpiSlabVar.IsSome || not (Map.isEmpty streamed) then None else Some (primary.Bindings.Length - 1)
    let directRowNames =
        leafCgs
        |> List.collect (fun cg ->
            cg.Bindings |> List.indexed
            |> List.collect (fun (j, b) -> if directRowLevel = Some j then b.Elements |> List.filter (directRowCandidate b) |> List.map _.ArrayName else []))
        |> List.distinct
    recordDirectRows primary.OutputName directRowNames

    for j in 0 .. primary.Bindings.Length - 1 do
        let pBinding = primary.Bindings[j]
        // Nest-level OpenMP pragma at the outermost level only, gated by the
        // JOINED host-parallel decision (not the primary leaf's own flag -- a
        // <&> sibling's omp configures the shared header). The outer binding's
        // IsParallel is forced on so genNestPragma's collapse/schedule logic
        // engages for the non-staggered case; staggered uses outer-only.
        //
        // The TAIL bindings keep the primary leaf's own `omp(a: n)` licences, so
        // the collapse depth is capped by them even though the head is forced.
        // That is deliberately conservative: a fused nest never threads more
        // dimensions than its primary leaf licensed, and a leaf that requested
        // no omp at all contributes no licence, so the shared header stays a
        // plain outer `parallel for`. Joining licences ACROSS leaves (taking the
        // most permissive at each shared level) is a possible refinement; it is
        // not attempted here because the shared header's levels do not
        // correspond one-to-one to a non-primary leaf's arguments.
        let pragmaPrefix =
            if atOuterLevel && emitOuterOmp then
                let forced = { pBinding with IsParallel = true } :: List.tail primary.Bindings
                genFusedNestPragma forced staggered (ind depth)
            else ""
        recordOmpConstruct primary.OutputName pragmaPrefix "fused nest, outer level"
        // Any leaf's own omp request is enough to make suppression here worth
        // reporting: a `<&>` soft join adopts a single shared header, so one
        // leaf's clause can be dropped by the JOINED decision even though that
        // leaf, standing alone, would have been parallelized.
        let suppressedMarker =
            if atOuterLevel then
                let reason =
                    // BUILD KNOB first -- see the same rule in genLoopNestStreamed.
                    if not (ompThreadEmissionEnabled ()) then ompThreadsSuppressedReason ()
                    else
                    match joinDeclined with
                    // a declined threaded join: the first failed condition
                    | Some why -> why
                    | None ->
                    if primary.FoldWrapper.IsSome then
                        "fold accumulates into a shared scalar, which is not race-safe"
                    else "the fused nest's joined backend decision is not host-parallel"
                ompSuppressedMarker
                    (leafCgs |> List.exists (_.OmpRequested))
                    // the threaded join's team spends every request
                    (pragmaPrefix <> "" || joined.IsSome) reason (ind depth)
            else []
        atOuterLevel <- false
        // MPI co-fusion: the outer shared level iterates this rank's row slab.
        let header =
            match mpiSlabVar with
            | Some sv when j = 0 ->
                $"for (size_t {pBinding.IndexName} = __blade_mpi_lo_{sv}; {pBinding.IndexName} < __blade_mpi_hi_{sv}; {pBinding.IndexName}++) {{"
            | _ when j = 0 && joined.IsSome ->
                // G7: the worker's chunk of the one shared level
                $"for (size_t {pBinding.IndexName} = __rlo; {pBinding.IndexName} < __rhi; {pBinding.IndexName}++) {{"
            | _ ->
                match Map.tryFind j boundNames with
                | Some bound -> genForLoopHeaderTo bound pBinding
                | None -> genForLoopHeader compoundArrays pBinding
        // A blocked sweep: the maps' blocks ahead of this loop's (one level, blockedRides)
        let riders = if j = 0 && primary.Bindings.Length = 1 then blockedRiders () else None
        let header =
            match riders with
            | Some _ -> $"for (size_t {pBinding.IndexName} = __bk; {pBinding.IndexName} < __be; {pBinding.IndexName}++) {{"
            | None -> header
        (match riders with
         | Some st ->
            let (lo, hi) = if joined.IsSome then ("__rlo", "__rhi") else ("0", $"{st.Plan.Cells}UL")
            lines <- lines @ blockedOpen st depth lo hi
            depth <- depth + 1
            blockScopes <- blockScopes + 1
         | None -> ())
        let simdLine =
            match joined, simdFold with
            | Some plan, _ when j = 0 ->
                if plan.ChunkSimd then
                    let privs = plan.Legs |> List.mapi (fun i _ -> $"__jp{i}_{plan.Tag}")
                    [ ind depth + $"""BLADE_OMP_SIMD_REDUCTION({plan.Op}:{(String.concat ", " privs)})""" ]
                else []
            | None, Some (opStr, accs) when j = 0 ->
                [ ind depth + $"""BLADE_OMP_SIMD_REDUCTION({opStr}:{(String.concat ", " accs)})""" ]
            | _ -> []
        lines <- lines @ suppressedMarker @ simdLine @ [ind depth + pragmaPrefix + header]
        depth <- depth + 1

        // Element peels for every leaf that iterates this level, from the
        // leaf's OWN arrays. declaredNames maps emitted C++ name -> code
        // line: an identical (name, code) pair is a shared peel (emit once);
        // the same name with DIFFERENT code is a cross-leaf collision of
        // virtual param names, disambiguated by a per-leaf suffix.
        let mutable declaredNames : Map<string, string> = Map.empty
        for li in 0 .. leafCgs.Length - 1 do
            let cg = leafCgs[li]
            if j < cg.Bindings.Length then
                let binding = cg.Bindings[j]
                for elem in binding.Elements do
                    match Map.tryFind elem.ArrayName streamed with
                    | Some sspec ->
                        // Streamed source in a fused nest: same interception
                        // as the single-leaf nest, with cross-leaf FIBER
                        // DEDUP falling out of the name->code map -- two
                        // leaves reading the same source fiber at the same
                        // level produce byte-identical read+wrapper blocks,
                        // emitted once and shared via paramFinalNames.
                        let acc = Map.tryFind (li, elem.ArrayPosition) streamSites |> Option.defaultValue []
                        let (codeLines, fiberBound, acc') = genElementBindingStreamed binding elem sspec acc
                        streamSites <- Map.add (li, elem.ArrayPosition) acc' streamSites
                        let joined = String.concat "\n" codeLines
                        (match fiberBound with
                         | Some fname ->
                             if Map.tryFind fname declaredNames <> Some joined then
                                 for c in codeLines do lines <- lines @ [ind depth + c]
                             declaredNames <- Map.add fname joined declaredNames
                             currentNames <- Map.add (li, elem.ArrayPosition) fname currentNames
                             let pfn = Map.find li paramFinalNames
                             paramFinalNames <- Map.add li (Map.add elem.ParamVarId fname pfn) paramFinalNames
                         | None ->
                             // Intermediate level (fused site decode decls):
                             // dedup identical blocks across leaves by content.
                             if joined <> "" && Map.tryFind joined declaredNames <> Some joined then
                                 for c in codeLines do lines <- lines @ [ind depth + c]
                                 declaredNames <- Map.add joined joined declaredNames)
                    | None ->
                        let cur =
                            Map.tryFind (li, elem.ArrayPosition) currentNames
                            |> Option.defaultValue elem.ArrayName
                        let rawRow =
                            Set.contains (j, elem.ArrayPosition) (leafRestrictSites[li])
                            && not (Set.contains (j, elem.ArrayName, elem.RankComponent) blockedRawKeys)
                        // One text for every leaf that peels this array here: the choice asks the level and the
                        // operand only, never the leaf.
                        let direct = directRowLevel = Some j && directRowPeel binding elem
                        let (code0, name0) =
                            if direct then genDirectRowPeel binding elem cur else genElementBindingPeel rawRow binding elem cur
                        let (code, newName) =
                            match Map.tryFind name0 declaredNames with
                            | Some prior when prior <> code0 ->
                                let renamed = { elem with ParamName = $"{elem.ParamName}__l{li}" }
                                genElementBindingPeel rawRow binding renamed cur
                            | _ -> (code0, name0)
                        if Map.tryFind newName declaredNames <> Some code then
                            lines <- lines @ [ind depth + code]
                        declaredNames <- Map.add newName code declaredNames
                        currentNames <- Map.add (li, elem.ArrayPosition) newName currentNames
                        let pfn = Map.find li paramFinalNames
                        paramFinalNames <- Map.add li (Map.add elem.ParamVarId newName pfn) paramFinalNames

        // Assignments for the leaves whose nest ENDS at this level (all of
        // their peels are in scope here; deeper levels never see them).
        for li in 0 .. leafCgs.Length - 1 do
            let cg = leafCgs[li]
            if cg.Bindings.Length = j + 1 then
                let pfn = Map.find li paramFinalNames
                let nameMap = pfn |> Map.fold (fun acc k v -> Map.add k v acc) outerNames
                // Fallback-only, as in genLoopNestStreamed: a captured
                // block-local emitted as `__v<id>` must not be re-spelled to
                // its source name here.
                let nameMap =
                    withCaptureNames EnclosingNamesWin cg.Captures nameMap
                let rr = genKernelExprWithReynolds cg.KernelExpr cg.KernelParams cg.HasReynolds cg.IsAntisymmetric nameMap pfn
                if cg.HasReynolds && rr.UniqueTerms < rr.TotalPerms then
                    lines <- lines @ [ind depth + $"// Reynolds: {rr.UniqueTerms}/{rr.TotalPerms} perms unique (dedup {rr.TotalPerms / max 1 rr.UniqueTerms}x)"]
                // Cell write for compute; accumulate-through-wrapper for the
                // fused fold (scalar accumulators, no cell indexing); a
                // per-iteration CONST for a reduction join's shared leaf,
                // which every later leaf at this level reads by name.
                let assign =
                    match cg.ShareDecl with
                    | Some elemCpp -> $"const {elemCpp} {cg.OutputName} = {rr.CppExpr};"
                    | None ->
                    match cg.FoldWrapper, simdFold with
                    // G7: the worker-private accumulator, the reduction-statement shape
                    | Some _, _ when privOf.ContainsKey cg.OutputName ->
                        let p = privOf[cg.OutputName]
                        $"{p} = {p} {joined.Value.Op} ({rr.CppExpr});"
                    | Some _, Some (opStr, _) -> $"{cg.OutputName} = {cg.OutputName} {opStr} ({rr.CppExpr});"
                    | Some wname, None -> $"{cg.OutputName} = {wname}({cg.OutputName}, {rr.CppExpr});"
                    | None, _ ->
                        let outputIdx =
                            cg.Bindings |> List.map (fun b -> $"[{b.IndexName}]") |> String.concat ""
                        $"{cg.OutputName}{outputIdx} = {rr.CppExpr};"
                lines <- lines @ [ind depth + assign]

    // Close all loops
    for _ in 1 .. primary.Bindings.Length + blockScopes do
        depth <- depth - 1
        lines <- lines @ [ind depth + "}"]

    // G7 epilogue: each worker publishes its partials (a chunk that swept
    // nothing publishes none), the region closes, and every leg folds its
    // partials in ASCENDING CHUNK ORDER through its own wrapper onto the
    // accumulator that already holds its seed -- a fixed order, so a fixed
    // team reproduces bit for bit.
    match joined with
    | Some plan ->
        let jT = $"__jT_{plan.Tag}"
        let jHad = $"__jhad_{plan.Tag}"
        let combine =
            plan.Legs |> List.mapi (fun i l -> $"{l.AccName} = {l.Wrapper}({l.AccName}, __jpart{i}_{plan.Tag}[__rt]);")
            |> String.concat " "
        let coverageClose =
            if ompInstrument then
                [ "{ int __omp_distinct = 0; int __omp_teamsz = 0;"
                  "  for (int __t = 0; __t < __omp_maxth; __t++) {"
                  "    if (__omp_seen[__t]) __omp_distinct++;"
                  "    if (__omp_team[__t] > __omp_teamsz) __omp_teamsz = __omp_team[__t];"
                  "  }"
                  $"  std::cout << \"[omp-coverage] region={plan.Tag} teamsz=\" << __omp_teamsz << \" distinct=\" << __omp_distinct << \" maxth=\" << __omp_maxth << std::endl;"
                  "  delete[] __omp_seen; delete[] __omp_team; }" ]
            else []
        lines <- lines @ pathBTeamClose depth
            ((plan.Legs |> List.mapi (fun i _ -> $"__jpart{i}_{plan.Tag}[__rt] = __jp{i}_{plan.Tag};"))
             @ [ $"{jHad}[__rt] = (__rhi > __rlo);" ])
            ([ $"for (int __rt = 0; __rt < {jT}; __rt++) if ({jHad}[__rt]) {{ {combine} }}" ]
             @ [ (plan.Legs |> List.mapi (fun i _ -> $"delete[] __jpart{i}_{plan.Tag};") |> String.concat " ") + $" delete[] {jHad};" ]
             @ coverageClose)
        depth <- depth - 3
    | None -> ()

    lines

/// G503: a joined traversal pays for every leaf, each at its own depth.
/// Do not multiply a shallow leaf by the deepest leaf's trip count.
let genFusedLoopNestStreamedJoined (simdFold: (string * string list) option) (joinThread: Result<JoinedFoldChunkPlan, string> option) (streamed: Map<string, ProviderReadSpec>) (leafCgs: LoopNestCodeGen list) (outerNames: Map<int, string>) (indent: int) (hostParallel: bool) (mpiSlabVar: string option) : string list =
    blockedRides leafCgs (match joinThread with Some (Ok _) -> true | _ -> false)
        (streamed.IsEmpty && mpiSlabVar.IsNone && not hostParallel && not (ompTestModeEnabled ()) && not (workspaceCensusEnabled ()))
        (match joinThread, simdFold with
         | Some (Ok _), _ -> "one team, a chunk a thread"
         | _, Some _ -> "simd reduction"
         | _ -> "a serial chain per leg")
    let test =
        if not streamed.IsEmpty || mpiSlabVar.IsSome || ompTestModeEnabled () || workspaceCensusEnabled ()
           || not (hostParallel || (match joinThread with Some (Ok _) -> true | _ -> false))
           || (leafCgs |> List.exists (fun cg -> cg.HasReynolds || cg.RowEpilogue.IsSome
                                               || cg.FlatEpilogue.IsSome || cg.CompactRowEpilogue.IsSome)) then None
        else
            let work = leafCgs |> List.map (fun cg ->
                nestTrips cg.Bindings |> Option.bind (fun trips -> iterationWork trips Map.empty [ cg.KernelExpr ]))
            if work.IsEmpty || work |> List.exists Option.isNone then None
            else work |> List.choose id |> List.map (fun w -> $"({w})") |> String.concat " + " |> workLengthTest
    match test with
    | None -> genFusedLoopNestStreamedJoinedCore simdFold joinThread streamed leafCgs outerNames indent hostParallel mpiSlabVar
    | Some condition ->
        let ind = String.replicate indent "    "
        [ $"{ind}if ({condition}) {{ /* joined work: BLADE_OMP_MIN_LENGTH */" ]
        @ genFusedLoopNestStreamedJoinedCore simdFold joinThread streamed leafCgs outerNames (indent + 1) hostParallel mpiSlabVar
        @ [ $"{ind}}} else {{" ]
        @ inSerialArm (fun () ->
            genFusedLoopNestStreamedJoinedCore simdFold None streamed leafCgs outerNames (indent + 1) false mpiSlabVar)
        @ [ $"{ind}}}" ]

/// The fused-nest emitter with no threaded-join decision (every caller but the
/// two reduction-join entry paths).
let genFusedLoopNestStreamedWith (simdFold: (string * string list) option) (streamed: Map<string, ProviderReadSpec>) (leafCgs: LoopNestCodeGen list) (outerNames: Map<int, string>) (indent: int) (hostParallel: bool) (mpiSlabVar: string option) : string list =
    genFusedLoopNestStreamedJoined simdFold None streamed leafCgs outerNames indent hostParallel mpiSlabVar

/// The fused-nest emitter in its ordinary (non-vectorized-fold) form.
let genFusedLoopNestStreamed (streamed: Map<string, ProviderReadSpec>) (leafCgs: LoopNestCodeGen list) (outerNames: Map<int, string>) (indent: int) (hostParallel: bool) (mpiSlabVar: string option) : string list =
    genFusedLoopNestStreamedWith None streamed leafCgs outerNames indent hostParallel mpiSlabVar

/// May a fused fold / reduction join over `allCgs` (fold legs plus any shared
/// leaves) take the VECTORIZED FOLD form? `legs` pairs each fold leg's
/// accumulator name with its kernel and accumulator C++ type. Ok (op, accs) is
/// the `BLADE_OMP_SIMD_REDUCTION(op:accs)` plan; Error is the `blade plan`
/// reason the fold stays serial.
///
/// The licence is the ordinary one, leg by leg (`foldReorderLicensed`, so a
/// `where repro` leg vetoes the whole join -- one traversal has one order),
/// spent only in a build that reorders (`fpReassocEnabled`). The FORM needs a
/// builtin `+`/`*` body on every leg, ONE operator across them (a reduction
/// clause names one operator per list, and one `_Pragma` carries one clause),
/// and the same rectangular single-level sweep the one-leg simd arm requires
/// (genReduceComputeBindingCore's `laneable`): no bound dependencies or strict
/// offset, no compound/sparse/fused head, no halo window, no Reynolds body, no
/// MPI slab, no streamed source.
let fusedFoldSimdPlan (streamed: Map<string, ProviderReadSpec>) (allCgs: LoopNestCodeGen list)
                      (legs: (string * IRCallable * string) list) : Result<string * string list, string> =
    let headOk (cg: LoopNestCodeGen) =
        match cg.Bindings with
        | [ lvl ] ->
            lvl.BoundDependencies.IsEmpty && lvl.StrictOffset = 0 && lvl.FusedRank.IsNone
            && (match lvl.Extent with IRCompoundMask _ | IRSparseKeys _ -> false | _ -> true)
            && not cg.HasReynolds && not cg.MpiSlab
            && (lvl.Elements |> List.forall (fun e ->
                    match e.SlotTag with
                    | Some t -> not (t.StartsWith "__halowin")
                    | None -> true))
        | _ -> false
    if not (fpReassocEnabled ()) then Error (serialFoldForm ())
    elif legs |> List.exists (fun (_, c, _) -> not (foldReorderLicensed c)) then
        // A leg whose clause licence lacks the associativity proof (G444) says so.
        if legs |> List.exists (fun (_, c, _) -> not (foldReorderLicensed c) && foldReorderClaimed c) then
            Error "serial (a leg's kernel is not proved associative: its `comm` licence alone does not reassociate a fold, G444; one traversal has one order)"
        else Error "serial (a leg has no reorder licence; one traversal has one order)"
    elif not (Map.isEmpty streamed) then Error "serial (streamed source)"
    elif not (allCgs |> List.forall headOk) then
        Error "serial (multi-level or non-rectangular nest: no vectorized form for a fused fold over it yet)"
    else
        let ops = legs |> List.map (fun (_, c, elemStr) -> fpReassocSimdOp c elemStr)
        if ops |> List.exists Option.isNone then
            Error "serial (a leg's kernel is not a builtin +/* over a scalar: no reduction clause can name it, and the joined traversal has no K-lane form yet)"
        else
            match ops |> List.choose id |> List.distinct with
            | [ op ] -> Ok (op, legs |> List.map (fun (acc, _, _) -> acc))
            | _ -> Error "serial (legs fold with different operators: one reduction clause names one)"

/// THE THREADED REDUCTION JOIN decision (bench gap G7; round-2 arbitration Q2),
/// shared by both join entry shapes (`genReduceComputeBindingCore`'s fused
/// tree and `genReduceJoinCore`'s per-leg packs). The policy, exactly:
///   (a) an EXPLICIT request: `request` is Some provenance when `where omp`
///       sits on the join's common fold kernel or on a leg's fold kernel, or a
///       leaf map's `omp(...)` covers the outer level (the existing Path B
///       rule -- it selects the traversal, it grants no leg a licence). None:
///       no team and nothing to report (a builtin-`+` join opens no team, as a
///       single `reduce(a, (+))` opens none) -> None;
///   (b) EVERY leg independently admits reassociation (`foldReorderLicensed`:
///       builtin body or declared comm, no `where repro`), checked leg by leg
///       and never OR-ed across legs, in a build that reorders;
///   (c) the shared traversal has the chunkable vectorized shape (`simdPlan`
///       Ok: one plain rectangular level, no streamed source, no halo /
///       compound / Reynolds / MPI head, ONE builtin `+`/`*` operator over
///       scalars -- a custom kernel has no identity to seed a partial with and
///       declines in v1), and `audit` (the caller's closed purity/totality
///       whitelist over the map, share-producer and fold bodies) passes.
/// Some (Error why) names the FIRST failed condition, in that order after the
/// two build knobs. `legs`: (accumulator, fold callable, accumulator C++
/// type, rendered original seed, wrapper name), in leg order.
let joinedFoldThreadPlan (tag: string) (request: string option)
                         (simdPlan: Result<string * string list, string>)
                         (legs: (string * IRCallable * string * string * string) list)
                         (audit: unit -> Result<unit, string>) : Result<JoinedFoldChunkPlan, string> option =
    match request with
    | None -> None
    | Some provenance ->
        let firstUnlicensed =
            legs |> List.mapi (fun i l -> (i, l)) |> List.tryFind (fun (_, (_, c, _, _, _)) -> not (foldReorderLicensed c))
        let decided =
            if not (ompThreadEmissionEnabled ()) then Error (ompThreadsSuppressedReason ())
            elif not (Blade.Toolchain.joinThreadsEnabled ()) then
                Error "BLADE_JOIN_THREADS=0 -- the threaded reduction join is disabled (A/B knob; the join keeps its serial vectorized form)"
            elif not (fpReassocEnabled ()) then Error (fpReproReason ())
            else
            match firstUnlicensed with
            | Some (i, (_, c, _, _, _)) ->
                if foldKernelReproVetoed c then
                    Error $"leg {i}'s fold kernel is `where repro` (its order is the contract), so the joined traversal cannot be split across threads; the other legs' licences do not transfer"
                elif foldReorderClaimed c then
                    Error $"leg {i}'s fold kernel is not proved associative (its `comm` licence alone does not reassociate a fold, G444), so the joined traversal cannot be split across threads; the other legs' licences do not transfer"
                else
                    Error $"leg {i}'s fold kernel has no reorder licence (no builtin body, no comm), so the joined traversal cannot be split across threads; the other legs' licences do not transfer"
            | None ->
            match simdPlan with
            | Error why -> Error $"the joined traversal has no chunked form: {why}"
            | Ok (op, _) ->
            match audit () with
            | Error why -> Error why
            | Ok () ->
                let licenceOf (c: IRCallable) =
                    match foldKernelBuiltinOp c with
                    | Some _ -> $"builtin {op}"
                    | None -> "declared comm"
                Ok { Tag = tag
                     Op = op
                     Legs = legs |> List.map (fun (acc, c, elemCpp, seed, wrapper) ->
                                { AccName = acc; ElemCpp = elemCpp; Seed = seed; Wrapper = wrapper; Licence = licenceOf c })
                     ChunkSimd = foldLanesMode () <> FoldLanesOff
                     Provenance = provenance }
        Some decided

/// `blade plan`'s fold form for a threaded join.
let joinedFoldForm (plan: JoinedFoldChunkPlan) : string =
    if plan.ChunkSimd then
        $"threaded(Path B joined chunks, {plan.Legs.Length} builtin {plan.Op} legs, simd-reduction within each chunk)"
    else
        $"threaded(Path B joined chunks, {plan.Legs.Length} builtin {plan.Op} legs, serial within each chunk: BLADE_FOLD_LANES=0/off (A/B knob))"

/// A REDUCTION JOIN IN INTERLEAVED CHAINS (blade_fold::sum_leg / pick_leg): one level, every leg a licensed (+) or (*)
/// or a maximum / minimum. The legs' terms are computed once per index, as in the serial nest (whose body this is, each
/// accumulation turned into a local), then every leg puts its term into its own 32 chains. A maximum's value is the
/// serial chain's, so a join of them alone runs so in every build.
/// `legs`: accumulator, fold kernel, its C++ type, the wrapper that combines the seed with a sum. None keeps the caller's
/// form: another shape, a leg without either form, under 64 cells, BLADE_FOLD_TERMS=0.
let joinInChains (streamed: Map<string, ProviderReadSpec>) (allCgs: LoopNestCodeGen list) (legs: (string * IRCallable * string * string) list)
                 (outerNames: Map<int, string>) (indent: int) : (string * string list) option =
    let ind n = String.replicate n "    "
    let chains = 32
    let levelOf (cg: LoopNestCodeGen) = match cg.Bindings with [ lvl ] when laneableFoldLevel cg lvl && (domainPlanOfLevel lvl).IsNone -> Some lvl | _ -> None
    let formOf (_, callable, elemStr, _) =
        match pickFoldOf callable elemStr "n" with
        | Some kind -> Some (Choice2Of2 kind)
        | None ->
            if fpReassocEnabled () && foldReorderLicensed callable then fpReassocSimdOp callable elemStr |> Option.map Choice1Of2
            else None
    let forms = legs |> List.map formOf
    match allCgs with
    | first :: _ when Blade.OptimizeGates.foldTermsEnabled () && foldLanesMode () <> FoldLanesOff && Map.isEmpty streamed
                      && not (ompTestModeEnabled ()) && forms |> List.forall Option.isSome
                      && allCgs |> List.forall (fun cg -> (levelOf cg).IsSome && not cg.OmpRequested) ->
        let lvl = (levelOf first).Value
        let bound = genLoopBoundExpr (compoundArrayNamesOf first.Bindings) lvl
        (match System.Int64.TryParse bound with
         | true, n when n < 64L -> None
         | _ ->
            // the serial nest with every leg's term a constant of the iteration, its loop header and end taken off
            let termOf (cg: LoopNestCodeGen) =
                match legs |> List.tryFindIndex (fun (acc, _, _, _) -> acc = cg.OutputName) with
                | Some i when cg.ShareDecl.IsNone ->
                    let (_, _, elemStr, _) = legs[i]
                    { cg with FoldWrapper = None; ShareDecl = Some elemStr; OutputName = $"__jt{i}" }
                | _ -> cg
            let nest = genFusedLoopNestStreamedJoinedCore None None streamed (allCgs |> List.map termOf) outerNames 0 false None |> List.map _.Trim()
            match nest |> List.tryFindIndex (fun l -> l.StartsWith "for (size_t ") with
            | Some h when List.last nest = "}" && (nest |> List.filter (fun l -> l.StartsWith "for (")).Length = 1 ->
                let body = nest |> List.skip (h + 1) |> List.take (nest.Length - h - 2)
                let bodyLine = String.concat " " body
                if body |> List.exists (fun l -> l.Contains "//") then None
                else
                let narrowest = if legs |> List.exists (fun (_, _, t, _) -> t = "double" || t = "int64_t") then "double" else "float"
                let decl i (acc: string, _, elemStr: string, _) =
                    match forms[i] with
                    | Some (Choice1Of2 op) -> $"blade_fold::sum_leg<'{op}', {chains}, {elemStr}> __jc{i};"
                    | Some (Choice2Of2 kind) -> $"blade_fold::pick_leg<{kind}, {chains}, {elemStr}> __jc{i}({acc});"
                    | None -> ""
                let last i (acc: string, _, elemStr: string, wrapper: string) =
                    match forms[i] with
                    | Some (Choice1Of2 _) -> $"{acc} = {wrapper}({acc}, __jr{i});"
                    | _ -> $"{acc} = __jc{i}.finish(__jr{i}, __jn, [&](size_t {lvl.IndexName}) -> {elemStr} {{ {bodyLine} return __jt{i}; }});"
                let tail i (_, _, _, _) =
                    match forms[i] with
                    | Some (Choice1Of2 op) -> $"__jr{i} = __jr{i} {op} __jt{i};"
                    | _ -> $"__jr{i} = __jc{i}.step(__jr{i}, __jt{i});"
                let label =
                    let names =
                        forms |> List.map (function
                            | Some (Choice1Of2 op) -> op
                            | Some (Choice2Of2 kind) -> (if kind < 4 then "maximum" else "minimum")
                            | None -> "?")
                    $"""chains({chains}) for each of {legs.Length} legs ({String.concat ", " names})"""
                (foldLanesUsedCell ()).Value <- true
                let i0, i1, i2, i3 = ind indent, ind (indent + 1), ind (indent + 2), ind (indent + 3)
                // A blocked sweep (OptimizeBlockedSweep) opens this loop over blocks and computes the maps' cells
                // of each ahead of it. The chains see the same cells in the same order, so no bit moves; `finish`
                // may read every cell again, and may: the maps are stored whole.
                blockedRides allCgs false (not (workspaceCensusEnabled ())) label
                let riders = blockedRiders ()
                let upTo, inner = match riders with Some _ -> "__be", "    " | None -> "__jn", ""
                let simd = if chains > 16 then "BLADE_FOLD_JOIN_SIMD" else "BLADE_FOLD_SHORT_SIMD"
                Some (label,
                      [ $"{i0}/* reduction join: {label} */"
                        $"{i0}{{"
                        $"{i1}const size_t __jn = {bound};" ]
                      @ (legs |> List.mapi (fun i l -> i1 + decl i l))
                      @ [ $"{i1}size_t __jb = 0;" ]
                      @ (match riders with Some st -> blockedOpen st (indent + 1) "0" "__jn" | None -> [])
                      @ ([ $"{i1}for (; {upTo} - __jb >= {chains}; __jb += {chains}) {{"
                           $"{i2}{simd}({narrowest})"
                           $"{i2}for (int __jk = 0; __jk < {chains}; __jk++) {{"
                           $"{i3}const size_t {lvl.IndexName} = __jb + (size_t)__jk;" ]
                         @ (body |> List.map (fun l -> i3 + l))
                         @ (legs |> List.mapi (fun i _ -> $"{i3}__jc{i}.put(__jk, __jt{i});"))
                         @ [ $"{i2}}}"
                             $"{i1}}}" ]
                         |> List.map (fun l -> inner + l))
                      @ (if riders.IsSome then [ $"{i1}}}" ] else [])
                      @ (legs |> List.mapi (fun i (_, _, t, _) -> $"{i1}{t} __jr{i} = __jc{i}.total();"))
                      @ [ $"{i1}for (size_t {lvl.IndexName} = __jb; {lvl.IndexName} < __jn; {lvl.IndexName}++) {{" ]
                      @ (body |> List.map (fun l -> i2 + l))
                      @ (legs |> List.mapi (fun i l -> i2 + tail i l))
                      @ [ $"{i1}}}" ]
                      @ (legs |> List.mapi (fun i l -> i1 + last i l))
                      @ [ $"{i0}}}" ])
            | _ -> None)
    | _ -> None

/// The ordinary (no streamed sources) fused-nest emitter.
let genFusedLoopNest (leafCgs: LoopNestCodeGen list) (outerNames: Map<int, string>) (indent: int) (hostParallel: bool) (mpiSlabVar: string option) : string list =
    genFusedLoopNestStreamed Map.empty leafCgs outerNames indent hostParallel mpiSlabVar


/// Generate C++ code for inline object_for application (e.g., A [+] B)
let genObjectForApplication (ctx: CodeGenContext) (name: string) (objInfo: ObjectForInfo) (arrays: IRExpr list) (_builder: IRBuilder) : string list =
    let ind = indentStr ctx
    
    // Get array names
    let arrayNames = arrays |> List.mapi (fun i arr ->
        match arr with
        | IRVar (id, _) -> Map.tryFind id ctx.VarNames |> Option.defaultValue ($"arr{i}")
        | _ -> $"arr{i}")
    
    // Resolve the kernel via `resolveCallable`. The wrapper closure
    // takes the kernel's regular params (elementwise) and forwards to
    // the lifted function with captures pulled by reference. Loop
    // bodies invoke the wrapper with the per-iteration array slots --
    // eliminating the need for intermediate scalar locals.
    match resolveCallable objInfo.Kernel with
    | Some callable when callable.Params.Length = 1 || callable.Params.Length = 2 ->
        let (wrapperCode, wname) = genCallableWrapper ctx.VarNames name callable
        // Output element type is the kernel's RETURN type: comparison/logical
        // kernels (`A < B`) consume numeric inputs but PRODUCE bool, and
        // array<->scalar broadcast kernels can PROMOTE (`I * 2.5` is
        // int64 -> double -- storing into an int64 result array would be a
        // float-conversion error under -Werror). Only when the return type
        // isn't a value primitive (unit, unresolved) fall back to the
        // historical param-based inference.
        let elemTypeStr =
            match callable.RetType with
            | IRTScalar et when et <> ETUnit -> primTypeToCpp et
            | _ ->
                callable.Params |> List.tryPick (fun p ->
                    match p.Type with
                    | IRTScalar et -> Some (primTypeToCpp et)
                    | ArrayElem arr -> Some (elemTypeToCpp arr.ElemType)
                    | _ -> None)
                |> Option.defaultValue (match callable.Params with p :: _ -> irTypeToCpp p.Type | [] -> "void")
        // Indent wrapper-emission lines to match surrounding scope.
        let wrapperLines = wrapperCode |> List.map (fun s -> ind + s)
        // Return-extent ABI: this wrapper crosses a call boundary, so its
        // extents table must outlive the frame -- the shared heap-vs-static
        // rule (emitExtentsTable) exists for exactly this constraint; see its
        // doc for the full rationale. Lifetime of the heap form is
        // scope-bound: under a live alloc frame (function body or for-range
        // body) each arm below registers BOTH the pool and the heap extents
        // table, so the pair is released together at scope exit. At main's
        // top level there is no frame and both keep program lifetime. The
        // static form owns nothing on either path.
        let retExtents (rank: int) (dims: (string * bool) list) : string list * string option =
            emitExtentsTable ind ($"{name}_extents") rank dims
        // One derivation of each operand extent, feeding BOTH the copy-loop
        // bound and the return-extents table -- the loop and the shape it
        // describes cannot disagree because they are the same expression.
        let operandTypes = arrays |> List.map inferExprType
        let extentAt (pos: int) (dim: int) : string * bool =
            let nm = List.item pos arrayNames
            match List.tryItem pos operandTypes, List.item pos arrays with
            | _, IRRange (ixs, _) ->
                let ext = ixs[dim].Extent
                (match ext with
                 | IRLit (IRLitInt n) -> (string n, true)
                 | _ -> ($"(size_t)({exprToCppCtx ctx ext})", false))
            | Some (ArrayElem at), _ ->
                (literalOrRuntimeExtentOfArray at nm dim, (literalExtentOfArray at dim).IsSome)
            | _ -> ($"{nm}.extents[{dim}]", false)
        // An operand's cell. A RANGE written in place (`(0..3) [*] (1..4)`, gap G835) has no storage: its cell is
        // the loop's own index.
        let cellAt (pos: int) (iv: string) : string =
            match List.item pos arrays with
            | IRRange (_, None) -> $"(int64_t){iv}"
            | IRRange (_, Some offset) -> $"((int64_t)({exprToCppCtx ctx offset}) + (int64_t){iv})"
            | _ -> $"{(List.item pos arrayNames)}[{iv}]"
        let (row, column) = ("__i0", "__i1")
        let enumerated =
            arrays |> List.exists (function
                | IRRange ([ ix ], _) -> ix.IxKind <> IxKPlain || ix.Symmetry <> SymNone || ix.Rank <> 1
                | IRRange _ -> true
                | _ -> false)
        // the loop's bounds, read once above it
        let readOnce (bounds: string list) =
            let (decls, names) = readBoundsOnce (callableMayWrite callable) bounds
            (decls |> List.map (fun d -> ind + d), names)
        match objInfo.InputRanks, arrayNames with
        | _ when enumerated ->
            codegenError ctx ind $"an array operator over a range that enumerates cells ('{name}'): iterate it with method_for(range<...>)"
        | [1; 1], [_; _] ->
            // Outer product: result[i][j] = kernel(A[i], B[j])
            let cell = $"{wname}({cellAt 0 row}, {cellAt 1 column})"
            let a0 = extentAt 0 0
            let b0 = extentAt 1 0
            let (boundDecls, bounds) = readOnce [ fst a0; fst b0 ]
            let (aExt, bExt) = (bounds[0], bounds[1])
            let (extentsDecl, ownedExtents) = retExtents 2 [a0; b0]
            let allocDecl = $$"""{{ind}}Array<{{elemTypeStr}}, 2> {{name}} = { allocate<promote<{{elemTypeStr}}, 2>::type>({{name}}_extents), {{name}}_extents };"""
            let loopCode = [
                $$"""{{ind}}for (size_t __i0 = 0; __i0 < {{aExt}}; __i0++) {"""
                $$"""{{ind}}    for (size_t __i1 = 0; __i1 < {{bExt}}; __i1++) {"""
                $"{ind}        {name}[__i0][__i1] = {cell};"
                $$"""{{ind}}    }"""
                $"{ind}}}"
            ]
            // Statement-position materializer (sole caller is genBinding's
            // IRApp(IRObjectFor) arm, directly or via genFuncBody's
            // hoistLoopApps lift), so the pool AND its extents table are
            // scope-owned -- unless the table is static, which owns nothing.
            // Dense/nullptr mirrors the allocate<> above.
            registerPoolAlloc AllocDense elemTypeStr 2 "nullptr"
                (name + "_extents") name ownedExtents
            extentsDecl @ [allocDecl; ""] @ wrapperLines @ boundDecls @ loopCode

        | ([0; 0] | [0]), _ ->
            // Elementwise: result[i, j, ..] = kernel(A[i, j, ..], B[i, j, ..]), or the
            // array<->scalar broadcast result[i, j, ..] = kernel(A[i, j, ..]), whose
            // scalar is held by the 1-param kernel.
            let rank =
                match List.head operandTypes |> stripUnits with
                | ArrayElem at -> at.IndexTypes |> List.sumBy _.Rank
                | _ -> 1
            let plain =
                operandTypes |> List.forall (fun t ->
                    match stripUnits t with
                    | ArrayElem at -> at.IndexTypes |> List.forall (fun ix -> ix.IxKind = IxKPlain && ix.Symmetry = SymNone)
                    | _ -> true)
            if rank > 1 && not plain then
                codegenError ctx ind $"an array operator over compact or keyed storage written in place ('{name}'): bind the array to a name first"
            else
            let ivs = List.init rank (fun d -> $"__i{d}")
            let at (pos: int) = cellAt pos ivs.Head + (ivs.Tail |> List.map (fun iv -> $"[{iv}]") |> String.concat "")
            let argList = arrays |> List.mapi (fun pos _ -> at pos) |> String.concat ", "
            let dims = List.init rank (extentAt 0)
            let (boundDecls, bounds) = readOnce (dims |> List.map fst)
            let (extentsDecl, ownedExtents) = retExtents rank dims
            let allocDecl = $$"""{{ind}}Array<{{elemTypeStr}}, {{rank}}> {{name}} = { allocate<promote<{{elemTypeStr}}, {{rank}}>::type>({{name}}_extents), {{name}}_extents };"""
            let pad d = ind + String.replicate d "    "
            let loopCode =
                (List.zip ivs bounds |> List.mapi (fun d (iv, b) -> $$"""{{pad d}}for (size_t {{iv}} = 0; {{iv}} < {{b}}; {{iv}}++) {"""))
                @ [ $"""{pad rank}{name}{ivs |> List.map (fun iv -> $"[{iv}]") |> String.concat ""} = {wname}({argList});""" ]
                @ (List.init rank (fun d -> pad (rank - 1 - d) + "}"))
            registerPoolAlloc AllocDense elemTypeStr rank "nullptr"
                (name + "_extents") name ownedExtents
            extentsDecl @ [allocDecl; ""] @ wrapperLines @ boundDecls @ loopCode

        | _ ->
            // Unsupported configuration
            codegenError ctx ind ($"unsupported object_for configuration for '{name}'")
    | _ ->
        codegenError ctx ind ($"object_for kernel for '{name}' does not resolve to a callable")

// Binding Generation

/// Unroll an IRLet chain into a list of (varId, valueExpr) statements and a final return expression.
/// e.g., IRLet(id1, v1, IRLet(id2, v2, body)) -> statements=[(id1,v1), (id2,v2)], return=body
// WALKER: spine -- unrolls an IRLet chain into statements; default ([], expr) = "end of the chain, the return expression", which every caller renders through the general path
let rec unrollLetChain (expr: IRExpr) : (IRId * IRExpr) list * IRExpr =
    match expr with
    | IRLet (id, value, body) ->
        let (rest, final) = unrollLetChain body
        ((id, value) :: rest, final)
    | _ -> ([], expr)

// Recursive Parallel/Fusion Tree Helpers

/// Materialize an `IRComposeApply` (slot-inverted compose-apply form) into the
/// named target. Used by: the IRCompute dispatcher (`let r = (o1 >>@ o2) <@> A
/// |> compute`), parallel/fusion leaf emission (a compose-apply as a `<&>`/
/// `<&!>` leaf), and method-composition stage-1 materialization (left of
/// `@>>`). Resolves through `ctx.DeferredComputations` to the underlying
/// `IRComposeObj`, then emits chained-loop codegen: two stages (one per object
/// in the chain), each an element-wise loop with the resolved kernel --
/// direct call loops if both kernels are named C++ functions, else per-stage
/// `IRApplyCombinator` materialization via `genApplyCombinator`.
///
/// Does NOT register `name` in the returned context -- that's the caller's
/// responsibility (typically a `let`-binding handler calling `addVarName`).
/// The STAGE KERNELS of an applied composition (`(object_for(k1) >>@
/// object_for(k2) >>@ ..) <@> A`), in stage order, the composition resolved
/// through deferred bindings and let-bound object leaves (gap G242, round 4
/// wave 9): applying the composition runs every stage kernel, so each one's
/// deferred captures must be forced before the traversal, as a canonical
/// map's kernel captures are (genComputeBinding's capture prelude, G115).
let composeStageKernels (ctx: CodeGenContext) (composition: IRExpr) : IRExpr list =
    // WALKER: spine -- chases an IRVar alias through DeferredComputations / ObjectLoopBindings; default e = "end of the alias chain", safe because stages then classifies the resolved node
    let rec resolveDeferred (seen: Set<IRId>) (e: IRExpr) =
        match e with
        | IRVar (id, _) when not (seen.Contains id) ->
            (match Map.tryFind id ctx.DeferredComputations with
             | Some d -> resolveDeferred (seen.Add id) d
             | None ->
                 match Map.tryFind id ctx.ObjectLoopBindings with
                 | Some d -> resolveDeferred (seen.Add id) d
                 | None -> e)
        | _ -> e
    // WALKER: spine -- the stage kernels of an applied composition through IRComposeObj; default [other] = "this leaf is the stage kernel itself", as genComposeApply's stageKernelOf reads it, so its captures are forced or refused like any stage's
    let rec stages (e: IRExpr) =
        match resolveDeferred Set.empty e with
        | IRComposeObj (l, r) -> stages l @ stages r
        | IRObjectFor o -> [ o.Kernel ]
        // a leaf that is no object loop is the stage's kernel itself, as
        // genComposeApply's stageKernelOf reads it (its captures are forced
        // or refused like any stage's; round K, lane k10b)
        | other -> [ other ]
    stages composition

/// The stage kernels whose deferred captures an APPLIED composition forces in
/// its prelude, before its traversal (gap G242): EVERY stage's. The
/// interpreter runs the stages as successive traversals, each capture forced
/// at its own stage's start (G115), so a later stage's capture moves ahead of
/// the earlier stages' cells. That is admissible (decision 6, R2: a capture's
/// evaluation against the traversal that captures it): each stage's prelude
/// forces its captures even over zero cells, so every completing evaluation
/// forces them all (the same values, the same print set); the capture depends
/// on nothing an earlier stage computes, and a stage kernel that writes a
/// captured map's input is refused by the borrow rule (BL4005). It was the
/// prefix of closed-total stages (Codex diff review 5f64f352 finding 3), and a
/// capture behind a stage that may fail was refused, BL7004.
let composeStagesForcedAtPrelude (ctx: CodeGenContext) (composition: IRExpr) : IRExpr list =
    composeStageKernels ctx composition

/// The deferred bindings a stage kernel of an applied composition captures
/// that are STILL deferred where the composition is emitted -- at a consumer
/// with no capture prelude (composeStagesForcedAtPrelude names every stage, so
/// a consumer that has one forced them all): the stage's
/// lifted kernel would forward an undeclared name (BL9002), so genComposeApply
/// refuses instead (fable review of wave 9, F4; gap G242).
let composeUnforcedStageCaptures (ctx: CodeGenContext) (composition: IRExpr) : string list =
    composeStageKernels ctx composition
    |> List.collect (fun k ->
        match resolveCallable k with
        | Some c -> c.Captures |> List.filter (fun ci -> Map.containsKey ci.Id ctx.DeferredComputations) |> List.map _.Name
        | None -> [])
    |> List.distinct

let genComposeApply
    (ctx: CodeGenContext)
    (name: string)
    (info: ComposeApplyInfo)
    (outputType: IRType)
    (builder: IRBuilder)
    // G242, round 4 wave 10: CodeGenBinding.forceDeferredBindingIds (a later
    // file), for the PER-STAGE capture prelude of the two-sweep path; None at
    // a consumer with no capture prelude (the refusal below stays)
    (stageForce: (CodeGenContext -> string -> IRId list -> string list * CodeGenContext) option)
    : string list * CodeGenContext =
    let ind = indentStr ctx
    // WALKER: spine -- chases an IRVar through DeferredComputations / ObjectLoopBindings; default e = "end of the alias chain", safe because genComposeApply matches IRComposeObj and otherwise takes its general fallback
    let rec resolveDeferred e =
        match e with
        | IRVar (id, _) ->
            match Map.tryFind id ctx.DeferredComputations with
            | Some d -> resolveDeferred d
            | None ->
                // A let-bound object leaf (`let o = object_for(f)`) lives in
                // ObjectLoopBindings, not DeferredComputations; chase it here so
                // `kernel1 = o.Kernel` succeeds instead of falling through to the
                // object var (emitted as an undeclared C++ symbol).
                match Map.tryFind id ctx.ObjectLoopBindings with
                | Some d -> resolveDeferred d
                | None -> e
        | _ -> e
    let resolvedComposition = resolveDeferred info.Composition
    // G242, round 4 wave 10: the TWO-SWEEP path (two named stage kernels) runs
    // stage 1 over every cell, then stage 2 -- the interpreter's successive
    // traversals -- so a SECOND stage's deferred captures are forced between
    // the sweeps, at stage 2's own start (G115), after a stage 1 that may
    // fail. Admitted only when the first stage captures nothing deferred.
    let stageKernelOf (o: IRExpr) = match resolveDeferred o with IRObjectFor x -> x.Kernel | r -> r
    let deferredCapsOf (k: IRExpr) =
        match resolveCallable k with
        | Some c -> c.Captures |> List.filter (fun ci -> Map.containsKey ci.Id ctx.DeferredComputations)
        | None -> []
    let namedStage (k: IRExpr) = match k with IRVar (id, _) -> Map.containsKey id ctx.VarNames | _ -> false
    let stage2Prelude : IRId list =
        match stageForce, resolvedComposition, info.InputArrays with
        | Some _, IRComposeObj (o1, o2), [ _ ] when not (isRaggedPipeline info) ->
            let k1 = stageKernelOf o1
            let k2 = stageKernelOf o2
            if namedStage k1 && namedStage k2
               && composeStageInputRank k1 = 0 && composeStageInputRank k2 = 0
               && List.isEmpty (deferredCapsOf k1) then
                deferredCapsOf k2 |> List.map _.Id
            else []
        | _ -> []
    match composeUnforcedStageCaptures ctx info.Composition with
    | (_ :: _) as unforced when not (unforced |> List.forall (fun n -> deferredCapsOf (match resolvedComposition with IRComposeObj (_, o2) -> stageKernelOf o2 | c -> c) |> List.exists (fun ci -> ci.Name = n) && not stage2Prelude.IsEmpty)) ->
        let names = unforced |> List.map (fun n -> $"`{n}`") |> String.concat ", "
        (codegenError ctx ind
            ($"a pipeline stage captures the deferred map {names}, which is not forced before the pipeline runs: \
the pipeline is applied where the C++ lane has no capture prelude for its stages (gap G242). Force it first \
(`let m = <it> |> compute`) and capture `m`"), ctx)
    | _ ->
    match resolvedComposition with
    | IRComposeObj (obj1, obj2) ->
        let rObj1 = resolveDeferred obj1
        let rObj2 = resolveDeferred obj2
        let kernel1 = match rObj1 with IRObjectFor o -> o.Kernel | _ -> rObj1
        let kernel2 = match rObj2 with IRObjectFor o -> o.Kernel | _ -> rObj2
        let arrays = info.InputArrays

        let kernelName1 = match kernel1 with IRVar (id, _) -> Map.tryFind id ctx.VarNames | _ -> None
        let kernelName2 = match kernel2 with IRVar (id, _) -> Map.tryFind id ctx.VarNames | _ -> None

        let arrName =
            match arrays with
            | [IRVar (id, _)] -> Map.tryFind id ctx.VarNames |> Option.defaultValue "arr0"
            | _ -> "arr0"
        let arrRank =
            match arrays with
            | [a] -> (match inferExprType a with ArrayElem arr -> arrayRank arr | _ -> 1)
            | _ -> 1
        let (elemType, elemTypeErrCode) =
            match arrays with
            | a :: _ ->
                match inferExprType a with
                | ArrayElem arr -> (elemTypeToCpp arr.ElemType, [])
                | IRTScalar et -> (primTypeToCpp et, [])
                | t ->
                    (elemTypeToCpp (IRTScalar ETFloat64),
                     codegenError ctx ind (sprintf ">>@: could not determine input element type (got %s) - likely a typechecker or IR bug" (Blade.IRPrint.ppIRType t)))
            | [] ->
                (elemTypeToCpp (IRTScalar ETFloat64),
                 codegenError ctx ind ">>@: empty array list - likely an IR-builder bug")

        // Both stages sweep the SAME shape (stage 2 borrows stage 1's extents,
        // which borrow the input's), so the input's records settle the trip
        // count for both. Only the LITERAL is shared: each stage still names
        // its own array in the runtime fallback, so the emitted read keeps
        // pointing at the operand that stage actually iterates.
        let stageLiteral =
            match arrays with
            | a :: _ ->
                (match inferExprType a with
                 | ArrayElem at -> literalExtentOfArray at 0
                 | _ -> None)
            | [] -> None
        let stageBoundOf (srcName: string) =
            match stageLiteral with
            | Some n -> string n
            | None -> srcName + ".extents[0]"
        // A stage is EMITTABLE when it is either a NAMED C++ lambda (the
        // direct-call arm below) or a callable `genApplyCombinator` can resolve
        // (the per-stage fallback arm). Anything else has no kernel to call.
        let stageEmittable (kn: string option) (k: IRExpr) : bool =
            kn.IsSome || (resolveCallable k).IsSome
        // ROW-MAP STAGES. Every arm below sweeps the input CELL BY CELL, which
        // is a scalar kernel's contract. A stage kernel over a ROW (`center(x:
        // T^1)`) was handed `R[__i0][__i1]` -- a double where it wants an
        // `Array<double, 1>` -- and g++ rejected the generated code (BL9002).
        // Expression-bodied row stages never saw this: fusion collapses them
        // into one row kernel before the emitter runs; a BLOCK-bodied stage
        // declines fusion and lands here. Each stage is instead emitted as the
        // direct `object_for(k) <@> X` apply it is, through the same
        // genApplyCombinator row peel, from the ApplyInfo the interpreter's
        // materializeComposeApply builds too (buildComposeStageApplyInfo).
        let r1 = composeStageInputRank kernel1
        let r2 = composeStageInputRank kernel2
        // Two scalar stages over a RAGGED array (gap G628) are two applies as
        // well: the sweeps below walk an `Array<T, 2>` by its extents, and a
        // `Ragged<T>` has neither an inner extent nor a dense pool.
        let raggedInput = isRaggedPipeline info && r1 = 0 && r2 = 0
        let unaryStage (k: IRExpr) = match resolveCallable k with Some c -> c.Params.Length = 1 | None -> false
        match arrays with
        | [ _ ] when raggedInput && not (unaryStage kernel1 && unaryStage kernel2) ->
            (codegenError ctx ind
                "a pipeline over a ragged array is built from two one-argument stages: force the stages separately \
(`let s = (o1 >>@ o2) <@> A |> compute` then `object_for(k3) <@> s |> compute`)", ctx)
        | [ src ] when r1 > 0 || r2 > 0 || raggedInput ->
            let s1Name = $"{name}__s1"
            let s1Id = builder.FreshId()
            let finalOut = match outputType with ArrayElem _ -> Some outputType | _ -> None
            let stages =
                match inferExprType src with
                | ArrayElem srcAt ->
                    buildComposeStageApplyInfo src srcAt kernel1 r1 None
                    |> Result.bind (fun i1 ->
                        match i1.OutputType with
                        | ArrayElem s1At ->
                            buildComposeStageApplyInfo (IRVar (s1Id, i1.OutputType)) s1At kernel2 r2 finalOut
                            |> Result.map (fun i2 -> (i1, i2))
                        | _ -> Error "a first pipeline stage that reduces its input to a scalar")
                | _ -> Error "a pipeline over a non-array input"
            match stages with
            | Ok (i1, i2) ->
                // the first stage's ragged array stays this scope's where the
                // result leaves it: the result takes no storage of it, only the
                // operand's static length tables, so it owns itself (setAllocOwner)
                let owner = currentAllocScope () |> Option.bind _.CurrentOwner
                if raggedInput then setAllocOwner (Some s1Id)
                let code1 = genApplyCombinator ctx s1Name i1 builder
                if raggedInput then setAllocOwner owner
                let ctx1 = addVarName s1Id s1Name ctx
                let code2 = genApplyCombinator ctx1 name i2 builder
                (code1 @ [""] @ code2, ctx1)
            | Error what ->
                let errCode =
                    codegenError ctx ind
                        $"staged `>>@` emission does not support {what} (v1). Force the stages separately \
(`let s = object_for(k1) <@> A |> compute` then `object_for(k2) <@> s |> compute`)"
                (errCode, ctx)
        | _ ->
        match kernelName1, kernelName2 with
        | Some k1, Some k2 ->
            // Both kernels are named C++ lambdas - direct call loops.
            //
            // THE NAME THAT IS CALLED. A stage whose kernel is a NAMED
            // FUNCTION arrives as its lifted eta-wrapper (`__lambda_16(k) =
            // add_global(k)`), and calling the wrapper by name is not always
            // possible: a wrapper over a function that captures a main-local
            // binding (`function add_global(x) = x + scale` over a
            // module-level `let scale`) is itself a main-local
            // `std::function`, emitted in IRId order AFTER the function whose
            // body names it -- "'__lambda_16' was not declared in this
            // scope" the moment fusion declines (hygiene) and the staged path
            // is the one that runs. The single-stage nest never has this
            // problem because it inlines the wrapper's body; the same is
            // done here for the one shape a wrapper has, a call of the named
            // function on the parameter, by calling that function directly.
            // (the callee's CAPTURES are forwarded after the cell, as every
            // other call of a lifted callable forwards them -- gap G242,
            // Codex diff review 5f64f352 round 2: `__lambda_20(backing[__i0])`
            // called a two-argument lifted kernel with one argument)
            let directName (varNames: Map<IRId, string>) (kn: string) (k: IRExpr) : string * string list =
                // (a `let` naming a lambda that captures is a closure over the captures, `[=](double v) { .. }`: the
                // callable itself is called, so that the captures are forwarded once -- gap G718)
                let withCaps (id: IRId) (name: string) (callee: IRCallable) =
                    match Map.tryFind callee.Id varNames with
                    | _ when id = callee.Id || callee.Captures.IsEmpty -> (name, captureForwardArgs varNames callee.Captures)
                    | Some own -> (own, captureForwardArgs varNames callee.Captures)
                    | None -> (name, [])
                let stageId = match k with IRVar (id, _) -> id | _ -> -1
                match resolveCallable k with
                | Some c ->
                    (match c.Params, c.Body with
                     | [ p ], IRApp ((IRVar (fid, _) as f), [ IRVar (pid, _) ], _) when pid = p.VarId ->
                         (match Map.tryFind fid ctx.VarNames, resolveCallable f with
                          | Some fname, Some callee -> withCaps fid fname callee
                          | Some fname, None -> (fname, [])
                          | None, _ -> withCaps stageId kn c)
                     | _ -> withCaps stageId kn c)
                | None -> (kn, [])
            //
            // EACH STAGE'S STORE CARRIES THAT STAGE'S RESULT TYPE, and the
            // sweep covers EVERY axis. Both used to be borrowed from the
            // input: `half(Int64) -> Float64 >>@ double_it` allocated the
            // intermediate as Int64 (g++: float-conversion), and a rank-2
            // input got ONE loop that handed row pointers to scalar kernels
            // (g++: cannot convert double*). The result type is the resolved
            // callable's return type (its body's, when declared `-> infer`);
            // a stage that does not resolve, or returns an array (a row map,
            // which this two-loop shape does not express), keeps the input's
            // element type as before.
            let stageElemOf (k: IRExpr) (fallback: string) : string =
                match resolveCallable k with
                | Some c ->
                    let ret =
                        match c.RetType with
                        | IRTInfer _ -> inferExprType c.Body
                        | t -> t
                    (match ret with
                     | ArrayElem _ | IRTUnit -> fallback
                     | t -> elemTypeToCpp t)
                | None -> fallback
            let s1Elem = stageElemOf kernel1 elemType
            let s2Elem = stageElemOf kernel2 s1Elem
            /// `for` over every axis of `src`, applying `kn` cell by cell into
            /// `dst`. Axis 0 takes the shared literal-or-runtime bound; the
            /// inner axes read the source's own runtime extents. Each is read
            /// once above the sweep unless the stage may write.
            let stageSweep (kernel: IRExpr) (src: string) (dst: string) (kn: string, caps: string list) : string list =
                let pad (d: int) = String.replicate d "    "
                let subs = [ for d in 0 .. arrRank - 1 -> $"[__i{d}]" ] |> String.concat ""
                let (boundDecls, bounds) =
                    readBoundsOnce (kernelMayWrite kernel)
                        [ for d in 0 .. arrRank - 1 -> if d = 0 then stageBoundOf src else $"{src}.extents[{d}]" ]
                let opens =
                    (boundDecls |> List.map (fun l -> ind + l))
                    @ [ for d in 0 .. arrRank - 1 ->
                        let p = pad d
                        $"{ind}{p}for (size_t __i{d} = 0; __i{d} < {bounds[d]}; __i{d}++) {{" ]
                let bodyPad = pad arrRank
                let closes =
                    [ for d in arrRank - 1 .. -1 .. 0 ->
                        let p = pad d
                        $"{ind}{p}}}" ]
                let call = String.concat ", " ($"{src}{subs}" :: caps) |> sprintf "%s(%s)" kn
                opens @ [ $"{ind}{bodyPad}{dst}{subs} = {call};" ] @ closes
            let s1Name = $"{name}__s1"
            let s1Code =
                [ $"{ind}const size_t* {s1Name}_extents = {arrName}.extents;"
                  arrayAlloc { Ind = ind; Elem = s1Elem; Rank = arrRank; Name = s1Name
                               Symm = "nullptr"; Strict = None; Extents = s1Name + "_extents" } ]
                @ stageSweep kernel1 arrName s1Name (directName ctx.VarNames k1 kernel1)
            // Deterministic deallocation, site 5e: the `>>@` two-stage pipeline.
            // `s1` borrows the input's extents and stays this scope's. The result
            // has a table of its own: a returned one is a fresh pool
            // (isFreshPoolFormWith), so the scope frees the input, table included,
            // and a borrowed pointer would be read after that free (gap G717).
            // `arrRank`/`arrName` are only meaningful for the single-array case.
            let singleArray = match arrays with [_] -> true | _ -> false
            if singleArray then
                let owner = currentAllocScope () |> Option.bind _.CurrentOwner
                setAllocOwner (Some (builder.FreshId()))
                registerPoolAlloc AllocDense s1Elem arrRank "nullptr" (s1Name + "_extents") s1Name None
                setAllocOwner owner
            // stage 2's deferred captures, forced here: after stage 1's sweep,
            // before stage 2's first cell (G242, the per-stage prelude)
            // (the context the force returns goes back to the caller: the forced
            // map is stored now, so a later read or capture reads it -- Codex
            // diff review 03cfa2dd, finding 2)
            let (s2Force, s2Ctx) =
                match stageForce with
                | Some force when not stage2Prelude.IsEmpty -> force ctx $"{name}__s2cap" stage2Prelude
                | _ -> ([], ctx)
            let (extentsDecl, ownedExtents) =
                emitExtentsTable ind (name + "_extents") arrRank
                    [ for d in 0 .. arrRank - 1 ->
                        match arrays |> List.map inferExprType with
                        | ArrayElem at :: _ -> extentDimOfArray at s1Name d
                        | _ -> ($"{s1Name}.extents[{d}]", false) ]
            let s2Code =
                s2Force @
                extentsDecl @
                [ arrayAlloc { Ind = ind; Elem = s2Elem; Rank = arrRank; Name = name
                               Symm = "nullptr"; Strict = None; Extents = name + "_extents" } ]
                @ stageSweep kernel2 s1Name name (directName s2Ctx.VarNames k2 kernel2)
            if singleArray then
                registerPoolAlloc AllocDense s2Elem arrRank "nullptr" (name + "_extents") name ownedExtents
            (elemTypeErrCode @ s1Code @ [""] @ s2Code, s2Ctx)
        | _ when not (stageEmittable kernelName1 kernel1 && stageEmittable kernelName2 kernel2) ->
            // STAGED EMISSION IS TWO-STAGE (v1), and `IRComposeObj` NESTS. A
            // three-stage `o1 >>@ o2 >>@ o3` therefore arrives with a whole
            // COMPOSITION sitting in a stage slot: `kernel1` is the inner
            // `IRComposeObj`, which is neither a named C++ lambda nor a
            // resolvable callable.
            //
            // The shape only gets this far when SURFACE FUSION DECLINED --
            // fusion normally collapses the chain into one kernel before the
            // emitter sees it (loops/176), and it declines on, e.g., a stage
            // whose kernel is a BLOCK-BODIED named function, since a block is
            // not an expression to inline (loops/179).
            //
            // Left alone, the arm below handed `genApplyCombinator` a kernel it
            // could not resolve and the nest emitted `r__s1[__i0] = ((void)0);`
            // -- delivered as a raw g++ "void value not ignored as it ought to
            // be", with no BL code, no Blade line, and nothing naming the actual
            // limitation. Refuse here instead, on the BL7004 channel, so the
            // message says which ceiling was hit and what to write instead.
            let errCode =
                codegenError ctx ind
                    "a pipeline stage with a block-bodied kernel cannot fuse, and staged emission supports \
two stages (v1) -- this `>>@` chain has more than two, so one stage reaches the emitter as a composition \
rather than a kernel. Split the chain and force the halves \
(`let s = (o1 >>@ o2) <@> A |> compute` then `object_for(k3) <@> s |> compute`), or give every stage an \
expression-bodied kernel so the whole pipeline fuses into one loop"
            (errCode, ctx)
        | _ ->
            // Fallback: inline lambdas - use ApplyInfo per stage.
            // We materialize via direct `genApplyCombinator` calls
            // (rather than constructing IRBindings and going through
            // genBinding) to keep this helper independent of the
            // recursive let-binding group below.
            let s1Name = $"{name}__s1"
            let s1Id = builder.FreshId()
            let s1ElemType : IRType =
                match resolveCallable kernel1 with
                | Some callable -> callable.RetType
                | None -> IRTScalar ETFloat64
            let inputArrayTypes = arrays |> List.map (fun a ->
                match inferExprType a with
                | ArrayElem arr -> arr
                | _ -> defaultArrayType (IRTScalar ETFloat64))
            let totalInputDims = inputArrayTypes |> List.sumBy arrayRank
            let s1Type = mkArrayArrow [for _ in 1..totalInputDims -> defaultIndexType ()] s1ElemType None
            let s1Info = buildSimpleApplyInfo arrays kernel1 s1Type
            let code1 = genApplyCombinator ctx s1Name s1Info builder
            let ctx1 = addVarName s1Id s1Name ctx

            let s2OutputType =
                match outputType with
                | IRTUnit ->
                    match s1Type with
                    | ArrayElem arr -> mkArrayLike { arr with ElemType = s1ElemType }
                    | _ -> mkArrayLike (defaultArrayType s1ElemType)
                | other -> other
            let s2Info = buildSimpleApplyInfo [IRVar(s1Id, s1Type)] kernel2 s2OutputType
            let code2 = genApplyCombinator ctx1 name s2Info builder
            (code1 @ [""] @ code2, ctx1)
    | _ ->
        // Composition didn't resolve to IRComposeObj at codegen time -
        // should be impossible after the IRComposeApply split. Emit
        // codegen-time error rather than silently generating bad code.
        let errCode = codegenError ctx ind (sprintf "IRComposeApply: Composition did not resolve to IRComposeObj (got %s) - IR-builder bug" (Blade.IRPrint.ppIRExpr 0 resolvedComposition))
        (errCode, ctx)

/// Attempt ONE merged loop nest materializing every leaf of a computation
/// combinator tree. This is the <&!> compute path and the opportunistic <&>
/// path: per-leaf output allocation, a single (possibly staggered) nest via
/// genFusedLoopNest, and the flat make_tuple convention. `isMandatory`
/// selects the backend rule: <&!> (true) requires every leaf's backend to be
/// IDENTICAL; <&> (false) lets absence (serial) defer to an explicit sibling.
/// Error carries a diagnosis when the leaves cannot legally share a nest --
/// the caller decides (<&!> reports it, <&> falls back to independent nests).
let tryGenMergedCompute (ctx: CodeGenContext) (name: string) (infos: ApplyInfo list) (isMandatory: bool) (builder: IRBuilder) : Result<string list * string * Map<string, string list>, string> =
    let ind = indentStr ctx
    let arrayNamesOf (info: ApplyInfo) =
        info.Arrays |> List.mapi (fun i arr ->
            match arr with
            | IRVar (id, _) -> Map.tryFind id ctx.VarNames |> Option.defaultValue ($"arr{i}")
            | IRRange _ -> reduceRangeName i arr
            | IRVirtualReverse _ -> $"__rev{i}"
            | _ -> $"arr{i}")
    if infos |> List.exists (_.Arrays.IsEmpty) then
        Error ($"no arrays in method_for for fused '{name}'")
    elif infos |> List.exists (fun info ->
             info.Arrays |> List.exists (fun a ->
                 match a with
                 | IRRange (its, _) -> its |> List.exists (fun ix -> ix.IxKind = IxKCompound)
                 | _ -> false)) then
        // The fused multi-output path allocates outputs through the dense
        // extents machinery and does not materialize a standalone
        // compound_index_t; a compound range here would emit references to
        // an undeclared `__rangeN_cidx`.
        Error "range<CompoundIdx> is not yet supported in fused (multi-output) loop applications; use a single-kernel method_for"
    else
        let leafNames = infos |> List.mapi (fun i _ -> $"{name}_{i}")
        // Each leaf's nest is built against its OWN arrays -- allocation
        // extents and kernel-param element bindings both come from here.
        let leafCgs = infos |> List.mapi (fun i info ->
            // S2 routing, same rule as the single-kernel site.
            routeKernelBodyThroughCall info (buildLoopNestCodeGen info (arrayNamesOf info) (leafNames[i]) builder))
        // G265: EACH LEAF'S CO-ITERATION EXTENT GUARD (BL8011) -- the merged
        // nest is bounded by the leaves' shared traversal, and a leaf's OTHER
        // operands (`zip(a, b)` beside a leaf over `a`) were never compared.
        // Every leaf's guard runs before the merged nest; a later leaf's guard
        // is hoisted ahead of the earlier leaves' cells (the interpreter runs
        // the leaves one after another). That is admissible (decision 6, R2:
        // two legs of a join): the guard reads only stored extents, nothing an
        // earlier leaf computes, and every leaf runs whenever the tree does, so
        // a run that completes is unchanged and a failing one still fails at
        // the tree's statement. (It was refused behind an earlier leaf whose
        // kernel may fail: gap G265.)
        let leafGuards =
            List.map2 (fun (info: ApplyInfo) (cg: LoopNestCodeGen) ->
                // a STORED operand only: a deferred operand of a leaf is not
                // forced on this path (gap G284), and the guard must never
                // name an array nothing declared
                coIterationGuardLines ctx ind info cg.Bindings (fun pos ->
                    match List.tryItem pos info.Arrays with
                    | Some (IRVar (id, _)) -> not (Map.containsKey id ctx.DeferredComputations)
                    | _ -> false)) infos leafCgs
        let guardLines = List.concat leafGuards
        let backends = infos |> List.map classifyLeafBackend
        // Deterministic deallocation, site 2: `declCode` below is built EAGERLY
        // but reaches the output only through `wrap` (the host arms). The device
        // arms use `wrapDevice`, which deliberately drops it (cuda/mpi leaves emit
        // their own host restore buffers), and the mixed-backend arm returns Error
        // and emits nothing. Registering inside the mapi would therefore emit
        // frees for C++ variables that do not exist on those paths -- a hard
        // compile error in the device gates. So collect thunks here and fire them
        // from `wrap` only, which is reached exactly once per host emission.
        let leafRegs = System.Collections.Generic.List<unit -> unit>()
        // Host output allocation -- shared by every backend (cuda/mpi restore
        // the full output on the host too).
        let declCode = leafCgs |> List.mapi (fun i cg ->
            let lname = leafNames[i]
            let symmVecName = $"{lname}_symm"
            // Pass nullptr DIRECTLY when there's no symmetry -- a function-local
            // `static constexpr const size_t* X_symm = nullptr` can't be used
            // as a constant template arg under MSVC (C2131; the address of a
            // function-local static isn't a core-constant-expression). Only
            // emit a named decl for the non-empty (real symmetry) case.
            let symmArg =
                if hasRealSymmetry cg.OutputSymmVec then hoistSymmDecl symmVecName cg.OutputSymmVec
                else "nullptr"
            let outputRank = match cg.OutputType with ArrayElem arr -> arrayRank arr | _ -> 0
            let outputElemType = match cg.OutputType with ArrayElem arr -> elemTypeToCpp arr.ElemType | IRTScalar et -> primTypeToCpp et | t -> irTypeToCpp t
            let extentsName = $"{lname}_extents"
            // Same structural literal pairing as the single-kernel dense arm:
            // only the IRLit arm is compile-time; an all-literal table takes
            // the static constexpr form and owns nothing (emitExtentsTable
            // returns None), so the leafReg below registers no delete[].
            let extentDims =
                cg.Bindings |> List.map (fun b ->
                    match b.Extent with
                    | IRLit (IRLitInt n) -> (string n, true)
                    | _ ->
                        match b.FusedRank with
                        | Some d ->
                            let prod = [0 .. d - 1] |> List.map (sprintf "%s.extents[%d]" b.ExtentArrayRef) |> String.concat " * "
                            (prod, false)
                        | None -> ($"{b.ExtentArrayRef}.extents[{b.ExtentDimRef}]", false))
            let (extentDecls, ownedExtents) = emitExtentsTable ind extentsName outputRank extentDims
            let allocRhs =
                match emitAllocRhs (classifyOutputStorage cg.OutputType)
                          outputElemType outputRank symmArg extentsName with
                | Ok rhs -> rhs
                | Error msg -> recordCodegenRefusal msg; $"{{ nullptr, {extentsName} }};\n#error \"{msg}\""
            let allocDecl = $"{ind}Array<{outputElemType}, {outputRank}> {lname} = {allocRhs};"
            (match cg.OutputType with
             | ArrayElem at when isFreeableDenseArrayType at ->
                 leafRegs.Add(fun () ->
                     registerPoolAlloc (classifyOutputStorage cg.OutputType)
                         outputElemType outputRank symmArg extentsName lname ownedExtents)
             | _ -> ())
            extentDecls @ [allocDecl]) |> List.concat
        let tupleLine = $"""{ind}auto {name} = std::make_tuple({(leafNames |> String.concat ", ")});"""
        let childrenMap = Map.ofList [(name, leafNames)]
        let wrap body =
            // declCode is genuinely emitted on this path -- see site 2 above.
            // dealloc(D): the former all-host gate here is gone. `wrap` is reached
            // by exactly two arms, the merged host nest and the MPI co-fusion, and
            // BOTH prepend declCode verbatim; the MPI arm's per-leaf Allgatherv
            // leaves every leaf fully restored on every rank, so its outputs are
            // ordinary scope-owned locals. The all-cuda arm goes through
            // `wrapDevice` (which drops declCode) and registers its own host
            // restore buffers inside genCudaCoFusion instead.
            leafRegs |> Seq.iter (fun f -> f ())
            (declCode @ [""] @ body @ [""] @ [tupleLine], name, childrenMap)
        // Device paths emit their OWN output allocation inline (host restore
        // buffers), so they must NOT prepend the host declCode.
        let wrapDevice body = (body @ [""] @ [tupleLine], name, childrenMap)
        let staggered =
            let deepest = leafCgs |> List.map (_.Bindings.Length) |> List.max
            leafCgs |> List.exists (fun cg -> cg.Bindings.Length <> deepest)

        // Loop structure (bounds/triangularity) must agree regardless of
        // backend. THEN the per-level backend must agree at each shared level:
        // shared levels are one physical header, so one backend.
        if not guardLines.IsEmpty && not (backends |> List.forall isHostBackend) then
            Error "device co-fusion of leaves whose co-iterated operands have run-time extents is not supported (no BL8011 extent check on that path) -- force the leaves separately with |> compute (gap G265)"
        else
        checkMergeCompatible leafCgs |> Result.bind (fun _primary ->
            let backendName = function
                | BkSerial -> "serial" | BkOmp -> "omp"
                | BkCuda _ -> "cuda" | BkMpi -> "mpi"
            match backends with
            // ---- All host (serial/omp): merged host nest --------------------
            | _ when backends |> List.forall isHostBackend ->
                let anyOmp = backends |> List.exists (_.IsBkOmp)
                let allOmp = backends |> List.forall (_.IsBkOmp)
                let allSerial = backends |> List.forall (_.IsBkSerial)
                let hostParallelR =
                    if isMandatory then
                        // <&!>: every leaf's backend must be identical.
                        if allOmp then Ok true
                        elif allSerial then Ok false
                        else Error "mixed serial/omp leaves under <&!> -- mandatory fusion needs one backend at the shared level; annotate every leaf the same or use <&>"
                    else
                        // <&>: absence (serial) defers to an explicit omp sibling.
                        Ok anyOmp
                hostParallelR |> Result.map (fun hostParallel ->
                    let (sm, sp, sNew) = streamedNestSetup ctx.StreamedArrays ind leafCgs
                    registerStreamBufDecls sNew
                    wrap (guardLines @ sp @ genFusedLoopNestStreamed sm leafCgs ctx.VarNames ctx.Indent hostParallel None))
            // ---- All cuda: device co-fusion --------------------------------
            | _ when backends |> List.forall (_.IsBkCuda) ->
                let blockSizes = backends |> List.choose (function BkCuda b -> Some b | _ -> None) |> List.distinct
                if blockSizes.Length > 1 then
                    Error "cuda leaves request different block sizes -- a shared launch needs one block size; unify the cuda(block: N) clauses or force separately"
                elif staggered then
                    // A flat thread grid over the deepest leaf's cardinality
                    // would redundantly (racily) re-write the shallow leaves'
                    // cells; correct staggered-device fusion needs guarded
                    // writes -- a separate design. Reject with steering.
                    Error "cuda co-fusion of DIFFERENT arities (staggered nest) is not supported yet -- give the leaves equal arity or force each with |> compute"
                else
                    match genCudaCoFusion leafCgs leafNames name blockSizes.Head with
                    | Some inlineLines -> Ok (wrapDevice inlineLines)
                    | None -> Error "cuda co-fusion requires the leaves to be rectangular, non-Reynolds, boundary-safe, capture-free, and share the same input arrays -- force the leaves separately with |> compute"
            // ---- All mpi: domain co-fusion ---------------------------------
            // ONE outer-row slab decomposition SHARED by every leaf: each rank
            // runs the merged (possibly staggered) nest over its [lo, hi) rows,
            // then each leaf's output -- a contiguous outer-row pool slab -- is
            // restored on all ranks by its own Allgatherv. Requires every leaf
            // dense rectangular; triangular/simplicial is not co-decomposed.
            | _ when backends |> List.forall (_.IsBkMpi) ->
                let primaryCg = leafCgs |> List.maxBy (_.Bindings.Length)
                let ineligible =
                    List.zip leafCgs (leafCgs |> List.map classifyMpiShape)
                    |> List.tryPick (fun (cg, shape) ->
                        match shape with
                        | MpiDense -> None
                        | MpiSimplicial -> Some ($"leaf '{cg.OutputName}' is triangular; mpi co-fusion decomposes dense rectangular leaves only (v1)")
                        | MpiIneligible r -> Some ($"leaf '{cg.OutputName}': {r}"))
                match ineligible with
                | Some reason -> Error reason
                | None ->
                // Hybrid mpi+omp co-fusion: the shared slab loop is ALSO the
                // (single) omp-parallel region when the leaves' inner backend
                // is omp. Leaf bindings' IsParallel carries the kernel's omp
                // opt-in; the <&!>/<&> agreement rule mirrors the host arm.
                let leafOmp = leafCgs |> List.map (fun cg -> cg.Bindings |> List.exists (_.IsParallel))
                let hostParallelR =
                    if isMandatory then
                        if leafOmp |> List.forall id then Ok true
                        elif leafOmp |> List.forall (id >> not) then Ok false
                        else Error "mixed serial/omp INNER backends under <&!> mpi co-fusion -- the shared slab is one omp region; annotate every leaf `mpi, omp(...)` the same or use <&>"
                    else
                        Ok (leafOmp |> List.exists id)
                hostParallelR |> Result.bind (fun hostParallel ->
                    let outerBound =
                        genLoopBoundExpr (compoundArrayNamesOf primaryCg.Bindings) (List.head primaryCg.Bindings)
                    // Shared row-slab bounds (balanced split; P > n -> empty slabs).
                    let prologue =
                        [ $"{ind}size_t __blade_mpi_n_{name} = {outerBound};"
                          $"{ind}size_t __blade_mpi_q_{name} = __blade_mpi_n_{name} / (size_t)__blade_mpi_size;"
                          sprintf "%ssize_t __blade_mpi_r_%s = __blade_mpi_n_%s %% (size_t)__blade_mpi_size;" ind name name
                          $"{ind}size_t __blade_mpi_lo_{name} = (size_t)__blade_mpi_rank * __blade_mpi_q_{name} + ((size_t)__blade_mpi_rank < __blade_mpi_r_{name} ? (size_t)__blade_mpi_rank : __blade_mpi_r_{name});"
                          $"{ind}size_t __blade_mpi_hi_{name} = __blade_mpi_lo_{name} + __blade_mpi_q_{name} + ((size_t)__blade_mpi_rank < __blade_mpi_r_{name} ? 1 : 0);" ]
                    let (sm, sp, sNew) = streamedNestSetup ctx.StreamedArrays ind leafCgs
                    registerStreamBufDecls sNew
                    let nest = sp @ genFusedLoopNestStreamed sm leafCgs ctx.VarNames ctx.Indent hostParallel (Some name)
                    // Per-leaf Allgatherv: leaf k's pool holds a contiguous slab
                    // [lo*inner_k, hi*inner_k) of outer rows (inner_k = product of
                    // its non-outer extents), so MPI_IN_PLACE reassembles it.
                    let gathers =
                        leafCgs |> List.mapi (fun k cg ->
                            let lname = leafNames[k]
                            let outputRank = match cg.OutputType with ArrayElem arr -> arrayRank arr | _ -> 1
                            let outElemCpp = match cg.OutputType with ArrayElem arr -> elemTypeToCpp arr.ElemType | _ -> "double"
                            let dtype =
                                match cg.OutputType with
                                | ArrayElem at -> (match at.ElemType with AnyPrimElem et -> mpiDatatypeOf et | _ -> None)
                                | _ -> None
                                |> Option.defaultValue "MPI_DOUBLE"
                            let extentsName = $"{lname}_extents"
                            let innerProd =
                                if outputRank <= 1 then "1"
                                else [1 .. outputRank - 1] |> List.map (fun i -> $"{extentsName}[{i}]") |> String.concat " * "
                            [ $"{ind}{{ // MPI: restore full {lname} on all ranks"
                              $"{ind}    {outElemCpp}* __blade_mpi_pool = nested_array_utilities::pool_base({lname}.data);"
                              $"{ind}    size_t __blade_mpi_inner = {innerProd};"
                              $"{ind}    if (__blade_mpi_n_{name} * __blade_mpi_inner > 2147483647ULL) {{ std::cerr << \"error[BL8004]: element count exceeds int32 range (rank \" << __blade_mpi_rank << \")\" << std::endl; MPI_Abort(MPI_COMM_WORLD, 13); }}"
                              $"{ind}    int* __blade_mpi_counts = new int[__blade_mpi_size];"
                              $"{ind}    int* __blade_mpi_displs = new int[__blade_mpi_size];"
                              $$"""{{ind}}    for (int __r = 0; __r < __blade_mpi_size; __r++) {"""
                              $"{ind}        size_t __lo = (size_t)__r * __blade_mpi_q_{name} + ((size_t)__r < __blade_mpi_r_{name} ? (size_t)__r : __blade_mpi_r_{name});"
                              $"{ind}        size_t __hi = __lo + __blade_mpi_q_{name} + ((size_t)__r < __blade_mpi_r_{name} ? 1 : 0);"
                              $"{ind}        __blade_mpi_counts[__r] = (int)((__hi - __lo) * __blade_mpi_inner);"
                              $"{ind}        __blade_mpi_displs[__r] = (int)(__lo * __blade_mpi_inner);"
                              $$"""{{ind}}    }"""
                              $"{ind}    MPI_Allgatherv(MPI_IN_PLACE, 0, MPI_DATATYPE_NULL, __blade_mpi_pool, __blade_mpi_counts, __blade_mpi_displs, {dtype}, MPI_COMM_WORLD);"
                              $"{ind}    delete[] __blade_mpi_counts; delete[] __blade_mpi_displs;"
                              $"{ind}}}" ]) |> List.concat
                    Ok (wrap (prologue @ [""] @ nest @ [""] @ gathers)))
            // ---- Mixed backends: cannot share one nest ----------------------
            | _ ->
                let names = backends |> List.map backendName |> List.distinct |> String.concat ", "
                Error ($"leaves request different execution backends ({names}) -- a fused nest has one backend per shared level; force the differing leaves separately with |> compute"))

/// &lt;&amp;&gt; SOFT JOIN over independent cuda leaves that cannot share one nest:
/// each leaf keeps its OWN kernel (own block size, arity, inputs) and the
/// launches are split into a begin pass (H2D + async launch) and an end pass
/// (sync + D2H), with leaves assigned round-robin across visible devices
/// INSIDE the .cu wrappers (leaf % deviceCount -- the host half never touches
/// the CUDA API, so the g++ split build needs no cudart link). One device =>
/// the default stream serializes the leaves (correct, no overlap -- exactly
/// the soft join's "run the rest in serial"); multiple devices => the begin
/// pass genuinely overlaps them. Returns None when any leaf is not
/// device-eligible (caller falls back to fully independent nests; kernels
/// already appended for earlier leaves become dead-but-harmless .cu defs).
let tryGenCudaSoftJoin (ctx: CodeGenContext) (name: string) (infos: ApplyInfo list) (builder: IRBuilder) : (string list * string * Map<string, string list>) option =
    let backends = infos |> List.map classifyLeafBackend
    if infos.Length < 2
       || not (backends |> List.forall (_.IsBkCuda))
       || infos |> List.exists (_.Arrays.IsEmpty) then None
    else
    let arrayNamesOf (info: ApplyInfo) =
        info.Arrays |> List.mapi (fun i arr ->
            match arr with
            | IRVar (id, _) -> Map.tryFind id ctx.VarNames |> Option.defaultValue ($"arr{i}")
            | IRRange _ -> $"__range{i}"
            | IRVirtualReverse _ -> $"__rev{i}"
            | _ -> $"arr{i}")
    let leafNames = infos |> List.mapi (fun i _ -> $"{name}_{i}")
    let leafCgs = infos |> List.mapi (fun i info ->
        // S2 routing, same rule as the single-kernel site.
        routeKernelBodyThroughCall info (buildLoopNestCodeGen info (arrayNamesOf info) (leafNames[i]) builder))
    let blocks = backends |> List.map (function BkCuda b -> b | _ -> 256)
    // Per-leaf emission in split mode: simplicial first, then rectangular
    // (the single-kernel dispatch order). Each returns the host output
    // allocation lines; the wrapper takes ONLY the arrays it actually reads
    // (simplicial = the first input; rectangular = all inputs).
    let pieces =
        List.zip3 leafCgs leafNames blocks
        |> List.map (fun (cg, lname, bs) ->
            match genCudaKernelSimplicial false true cg lname bs with
            | Some alloc -> Some (alloc, [List.head cg.InputArrayNames], lname)
            | None ->
                genCudaKernel true ctx.VarNames cg lname bs
                |> Option.map (fun alloc -> (alloc, cg.InputArrayNames, lname)))
    if pieces |> List.exists Option.isNone then None
    else
    let pieces = pieces |> List.map Option.get
    let header =
        [ $"    // <&> soft join: {pieces.Length} independent cuda kernels. Begin pass launches"
          "    // async round-robin over devices (inside the wrappers); end pass syncs." ]
    let allocs = pieces |> List.collect (fun (alloc, _, _) -> alloc)
    let begins =
        pieces |> List.mapi (fun k (_, args, lname) ->
            let argStr = args |> List.map (fun n -> $"pool_base({n}.data)") |> String.concat ", "
            $"    __launch_{(sanitizeCppName lname)}_begin({argStr}, {k});")
    let ends =
        pieces |> List.map (fun (_, _, lname) ->
            $"    __launch_{(sanitizeCppName lname)}_end(pool_base({lname}.data));")
    let tupleLine = $"""    auto {name} = std::make_tuple({(leafNames |> String.concat ", ")});"""
    Some (header @ allocs @ begins @ ends @ [""; tupleLine], name, Map.ofList [(name, leafNames)])

/// Recursively generate code for a parallel composition tree (<&>).
/// When every leaf is an unforced loop application whose loop structures can
/// legally share one nest, the leaves are MERGED into a single (possibly
/// staggered) nest -- <&> means "fuse when legal" -- so towers like
/// mean <&> cov <&> skew stream the shared arrays from one load. Otherwise
/// each leaf gets its own independent loop nest.
/// Returns (code_lines, result_variable_name, tupleChildrenMap).
/// tupleChildrenMap tracks pair structure for nested tuple destructuring.
let rec genParallelTree (ctx: CodeGenContext) (name: string) (expr: IRExpr) (builder: IRBuilder) : string list * string * Map<string, string list> =
    let ind = indentStr ctx
    // Collect all leaf expressions from the parallel/fusion tree
    // WALKER: spine -- splits a <&> / <&!> tree into leaves through deferred aliases; default [e] = "one leaf", safe because genParallelTree renders an unlisted leaf through genScalarBinding
    let rec collectLeaves (e: IRExpr) : IRExpr list =
        match e with
        | IRParallel (left, right, _) | IRFusion (left, right) ->
            collectLeaves left @ collectLeaves right
        | IRVar (id, _) ->
            match Map.tryFind id ctx.DeferredComputations with
            | Some deferred -> collectLeaves deferred
            | None -> [e]
        | _ -> [e]
    let leaves = collectLeaves expr
    match leaves with
    | [single] ->
        // Single leaf -- generate directly, no tuple wrapping
        match single with
        | IRApplyCombinator info ->
            let code = genApplyCombinator ctx name info builder
            (code, name, Map.empty)
        | IRComposeApply info ->
            let (code, _) = genComposeApply ctx name info info.OutputType builder None
            (code, name, Map.empty)
        | IRVar (id, _) ->
            let existingName = Map.tryFind id ctx.VarNames |> Option.defaultValue name
            ([], existingName, Map.empty)
        | _ ->
            let code = genScalarBinding ctx name single (inferExprType single)
            (code, name, Map.empty)
    | _ ->
        // Opportunistic fusion: all leaves unforced loop applications with
        // mergeable loop structures -> one shared nest (see doc comment).
        let mergeInfos = leaves |> List.choose (function IRApplyCombinator info -> Some info | _ -> None)
        let merged =
            if mergeInfos.Length = leaves.Length && mergeInfos.Length >= 2 then
                match tryGenMergedCompute ctx name mergeInfos false builder with
                | Ok result -> Some result
                | Error _ ->
                    // <&> is a SOFT join: leaves that cannot share one nest
                    // still run. Independent cuda leaves get the multi-device
                    // begin/end driver; anything else falls through to the
                    // fully independent per-leaf nests below.
                    tryGenCudaSoftJoin ctx name mergeInfos builder
            else None
        match merged with
        | Some result -> result
        | None ->
        // Multiple leaves -- generate each, assemble flat tuple
        let leafNames = leaves |> List.mapi (fun i _ -> $"{name}_{i}")
        let allCode =
            (leaves, leafNames) ||> List.map2 (fun leaf leafName ->
                match leaf with
                | IRApplyCombinator info ->
                    genApplyCombinator ctx leafName info builder @ [""]
                | IRComposeApply info ->
                    let (code, _) = genComposeApply ctx leafName info info.OutputType builder None
                    code @ [""]
                | IRVar (id, _) ->
                    let existingName = Map.tryFind id ctx.VarNames |> Option.defaultValue leafName
                    if existingName <> leafName then
                        [$"{ind}auto& {leafName} = {existingName};"; ""]
                    else []
                | _ ->
                    genScalarBinding ctx leafName leaf (inferExprType leaf) @ [""])
            |> List.concat
        let tupleLine = $"""{ind}auto {name} = std::make_tuple({(leafNames |> String.concat ", ")});"""
        let childMap = Map.ofList [(name, leafNames)]
        (allCode @ [tupleLine], name, childMap)

/// Collect all leaf expressions from a fusion tree in left-to-right order.
// WALKER: spine -- splits an IRFusion tree into leaves; default [expr] = "one leaf", safe because genFusionTree falls back to genParallelTree unless every leaf is an IRApplyCombinator
let rec collectFusionLeaves (expr: IRExpr) : IRExpr list =
    match expr with
    | IRFusion (left, right) -> collectFusionLeaves left @ collectFusionLeaves right
    | _ -> [expr]

/// Build nested std::make_pair expression matching the tree structure of an IRFusion/IRParallel.
/// Consumes names from the list in left-to-right order.
let rec buildPairTree (expr: IRExpr) (names: string list) : string * string list =
    match expr with
    | IRFusion (left, right) | IRParallel (left, right, _) ->
        let (leftStr, names') = buildPairTree left names
        let (rightStr, names'') = buildPairTree right names'
        ($"std::make_pair({leftStr}, {rightStr})", names'')
    | _ ->
        match names with
        | n :: rest -> (n, rest)
        | [] -> (exprError "internal: no names left in buildPairTree", [])

/// Generate code for N-way mandatory fusion (<&!>).
/// Collects all leaf ApplyCombinators, generates a single fused loop nest,
/// then builds nested pair tree for the result.
/// Build named pair tree from an IRExpr tree structure and a list of leaf names.
/// Generates named intermediate std::make_pair variables for each internal node.
/// Uses __p_ prefix for intermediates to avoid collision with leaf names.
/// Returns (code_lines, result_name, tupleChildrenMap).
let genFusionTree (ctx: CodeGenContext) (name: string) (expr: IRExpr) (builder: IRBuilder) : string list * string * Map<string, string list> =
    let ind = indentStr ctx
    let rawLeaves = collectFusionLeaves expr
    
    // Resolve IRVar leaves through DeferredComputations
    let leaves = rawLeaves |> List.map (fun leaf ->
        match leaf with
        | IRVar (id, _) ->
            match Map.tryFind id ctx.DeferredComputations with
            | Some deferred -> deferred
            | None -> leaf
        | _ -> leaf)
    
    // Extract ApplyInfo from each leaf
    let infos = leaves |> List.choose (fun e ->
        match e with
        | IRApplyCombinator info -> Some info
        | _ -> None)
    
    if infos.Length < 2 || infos.Length <> leaves.Length then
        // Not all leaves are ApplyCombinators -- fall back to parallel generation
        genParallelTree ctx name expr builder
    else
        // <&!> is MANDATORY fusion: incompatible loop structures are a loud
        // codegen diagnostic, never a silent fallback to independent nests
        // (use <&> for that).
        match tryGenMergedCompute ctx name infos true builder with
        | Ok result -> result
        | Error reason ->
            (codegenError ctx ind ($"<&!> cannot fuse these computations into one loop nest: {reason} (use <&> to allow independent loops)"), name, Map.empty)

/// Compute the number of flat leaves for a type (recursing into nested tuples).
let rec tupleLeafCount (ty: IRType) : int =
    match ty with
    | IRTTuple ts -> ts |> List.sumBy tupleLeafCount
    | _ -> 1

/// For a tuple type, compute the flat child range [start, start+count) for each top-level element.
/// E.g. ((alpha,beta), gamma) -> [(0, 2); (2, 1)] meaning element 0 spans flat indices 0..1, element 1 is flat index 2.
let tupleLeafRanges (ty: IRType) : (int * int) list =
    match ty with
    | IRTTuple ts ->
        let mutable offset = 0
        ts |> List.map (fun t ->
            let count = tupleLeafCount t
            let range = (offset, count)
            offset <- offset + count
            range)
    | _ -> [(0, 1)]

/// C++-side name a binding is DECLARED under. Anonymous tuple bindings ("_")
/// get a unique synthesized name to avoid C++ redefinition errors. Shared by
/// the binding dispatcher and every per-shape generator in its recursive chain.
///
/// Sanitized, because `addVarName` sanitizes every name it records and every
/// consumer resolves through `ctx.VarNames`: a binding whose source name is a
/// C++ reserved word (`let final = ...`, `let class = ...`) used to be declared
/// raw here and referenced as `final_` / `class_` everywhere else, so the
/// program either failed to compile at the declaration (`double class = ...`)
/// or at the first use (`'final_' was not declared in this scope`). One
/// spelling, decided here. `sanitizeCppName` is idempotent, so the second
/// application inside `addVarName` is a no-op.
let bindingCppName (binding: IRBinding) : string =
    if binding.Name.StartsWith "_(" then $"__tup_{binding.Id}" else sanitizeCppName binding.Name

/// Generate C++ code for an IR binding: the DISPATCHER.
/// Each binding shape's emission lives in its own named `genXxxBinding`
/// generator below (same `let rec ... and` chain), so every path is
/// independently findable and testable; this match only destructures the
/// shape and delegates. Arms not yet extracted retain their inline bodies --
/// the migration is one generator at a time, gated by the full suite.
/// Under MPI scaffolding, a provider write must run on ONE rank only --
/// every rank executes main() (SPMD), and P processes racing on the same
/// store files would tear them. Rank 0 writes; other ranks skip. (Data is
/// identical on all ranks: distributed reads Allgatherv-restore, and mpi
/// kernel outputs are restored the same way.)
let guardProviderWrite (ind: string) (lines: string list) : string list =
    if mpiProgramOn () then
        [ ind + "if (__blade_mpi_rank == 0) { // provider write: rank 0 only (SPMD)" ]
        @ (lines |> List.map (fun s -> ind + "    " + s))
        @ [ ind + "}" ]
    else
        lines |> List.map (fun s -> ind + s)

/// Copy between a packed (SymIdx/AntisymIdx leading group + dense trailing)
/// array's storage and its canonical flat pool buffer `<flatBase>_flat`
/// (ascending-lex cells x row-major trailing block). Direction:
/// toFlat=false fills the array from the buffer (read materialization);
/// toFlat=true fills the buffer from the array (write flatten).
///
/// BOTH symmetry classes copy linearly over `pool_base`: allocate<> places
/// every scalar in ONE contiguous pool in DFS order, and each level's child
/// absolute coordinate (lastIndex + strictOff + i) is monotone in i, so the
/// DFS leaf order IS ascending-lex over canonical cells for strict (antisym)
/// exactly as for inclusive (symmetric) storage. The pool holds precisely
/// `cardinality` cells, no padding, no dead diagonal: C(n,r) strict cells for
/// antisym, C(n+r-1,r) for sym -- the same invariant genMpiNestSimplicial
/// writes through, and what ZarrTriangularSpec.md pins as "a Blade runtime
/// read is a straight pool copy".
///
/// DIAGONAL-ANCHORED subscripts (`ix[k] - ix[k-1]`) look right but are wrong:
/// they assume the strict allocator keeps a dead diagonal slot per level. It
/// does not -- strict rows are SHORTENED, so the correct subscript is
/// `ix[k] - ix[k-1] - 1` (canon_left_justify, cpp:863). The diagonal-anchored
/// form shifts the whole pool by one cell in both directions and runs one
/// cell past the end of the last row.
/// The cell count of a packed (SymIdx/AntisymIdx leading group + dense
/// trailing) pool -- canonical cells x the trailing block -- with exactly the
/// refusals the linear pool copy below raises (shared by it and by the
/// provider write's destination-passing arm, provider-sink v1).
let packedPoolTotal (arrTy: IRArrayType) (varName: string) : int64 =
    let (lead, trailing) =
        match arrTy.IndexTypes with
        | l :: rest when l.Symmetry <> SymNone && l.Rank >= 2 -> (l, rest)
        | _ -> raise (Blade.Diagnostics.BladeDiagnosticException (Blade.Diagnostics.Codes.backendLimit Blade.Ast.noSpan ($"packed pool copy of '{varName}': expected a leading packed group")))
    if trailing |> List.exists (fun ix -> ix.Symmetry <> SymNone || ix.Rank <> 1) then
        raise (Blade.Diagnostics.BladeDiagnosticException (Blade.Diagnostics.Codes.backendLimit Blade.Ast.noSpan ($"packed pool copy of '{varName}': only one leading packed group plus dense trailing dims is supported")))
    let litOf (e: IRExpr) =
        match e with
        | IRLit (IRLitInt n) -> n
        | _ -> raise (Blade.Diagnostics.BladeDiagnosticException (Blade.Diagnostics.Codes.backendLimit Blade.Ast.noSpan ($"packed pool copy of '{varName}' requires literal extents")))
    let n = litOf lead.Extent
    let r = lead.Rank
    let binom (m: int64) (k: int) : int64 = Blade.OrbRank.binomOrZero m k
    let card =
        match lead.Symmetry with
        | SymSymmetric -> binom (n + int64 r - 1L) r
        | SymAntisymmetric -> binom n r
        | s -> raise (Blade.Diagnostics.BladeDiagnosticException (Blade.Diagnostics.Codes.backendLimit Blade.Ast.noSpan (sprintf "packed pool copy of '%s': %s groups are not supported" varName (Blade.StableKey.text s))))
    let trailExts = trailing |> List.map (fun ix -> litOf ix.Extent)
    let trail = trailExts |> List.fold (*) 1L
    // Linear pool copy (canonical cells x trailing block, contiguous) -- one
    // shape for sym and antisym alike; see the header comment for why the
    // strict pool is compact.
    card * trail

let genPackedPoolCopy (arrTy: IRArrayType) (arrayCpp: string) (flatBase: string) (varName: string) (toFlat: bool) : string list =
    let total = packedPoolTotal arrTy varName
    if toFlat then
        [ $$"""{ auto* __pc_pool = nested_array_utilities::pool_base({{arrayCpp}}.data);"""
          $$"""  for (size_t __pc_i = 0; __pc_i < {{total}}; __pc_i++) { {{flatBase}}_flat[__pc_i] = __pc_pool[__pc_i]; } }""" ]
    else
        [ $$"""{ auto* __pc_pool = nested_array_utilities::pool_base({{arrayCpp}}.data);"""
          $$"""  for (size_t __pc_i = 0; __pc_i < {{total}}; __pc_i++) { __pc_pool[__pc_i] = {{flatBase}}_flat[__pc_i]; } }""" ]

/// A fold operand naming a still-deferred value-keyed WRAPPER -- `let q = A <|>
/// B` (or `<|:>`), directly or through deferred aliases. The reduce emitters
/// fold a deferred map inline (resolveComputation), but no fold form reads a
/// choice / fallback cell by cell, so the operand is spelled BY NAME and must
/// be materialized first (gap G48: `reduce(q, (+))` at top level or in a
/// top-level block was BL9002 "'q' was not declared"). The interpreter forces
/// the same read (Loops.force: a module binding materialized under its own
/// name joins the print list); the LLVM lane already stores a folded named
/// choice and prints it. A named GUARD is such a wrapper too (lane x3: `let g =
/// guard(p, m)`, of a map or of a stored array, then `reduce(g, (+))` read an
/// undeclared `g`): no fold form reads a guard cell by cell either. So is a named
/// `<$>` stage over a stored array (`let e = f <$> sorted`), which no fold fuses
/// with a map. A MAP under a plain fold is a tuple's member (`reduce(t[1], (+))`):
/// the fold of a map the program names is an IRReduceCompute, which fuses, or a
/// planned compaction, which reads the map's compact buffer.
let isDeferredWrapperOperand (ctx: CodeGenContext) (e: IRExpr) : bool =
    // WALKER: spine -- follows deferred aliases to a named choice / fallback / guard / map; default false = "not a named wrapper": a non-IRVar operand is folded where it stands and a name bound to anything else is a stored array
    let rec go (seen: Set<IRId>) (e: IRExpr) =
        match e with
        | IRVar (id, _) when not (Set.contains id seen) ->
            (match Map.tryFind id ctx.DeferredComputations with
             | Some (IRChoice _ | IRFallback _ | IRGuard _) -> true
             | Some (IRApplyCombinator _ | IRComposeApply _) -> (Blade.Optimize.CompactionTable.tryFoldMap id).IsNone
             | Some (IRVar _ as inner) -> go (Set.add id seen) inner
             | Some (IRFunctorMap (_, c)) -> overStoredArray (Set.add id seen) c
             | _ -> false)
        | _ -> false
    // WALKER: spine -- the computation under a stack of stages; default = "an array the stage reads by name" when it is one, else false: the fold resolves a map itself
    and overStoredArray (seen: Set<IRId>) (c: IRExpr) =
        match c with
        | IRCompute x | IRFunctorMap (_, x) -> overStoredArray seen x
        | IRVar (id, ty) when not (Map.containsKey id ctx.DeferredComputations) -> (match stripUnits ty with ArrayElem _ -> true | _ -> false)
        | IRVar (id, _) when not (Set.contains id seen) ->
            (match Map.tryFind id ctx.DeferredComputations with
             | Some (IRFunctorMap (_, x)) -> overStoredArray (Set.add id seen) x
             | _ -> go seen c)
        | _ -> false
    go Set.empty e

/// Collect the DISTINCT ids of deferred-computation bindings that `root` reads
/// POSITIONALLY (base of an IRIndex/IRExtent/IRContains) or WHOLE (a
/// function-call argument, or assignment RHS) anywhere in the tree. Such reads
/// render the array by NAME (`A[i]`, `A.extents[..]`, `f(A)`), so the deferred
/// producer must be materialized in scope first -- generalizing the
/// single-read guard in genScalarExprBinding's IRIndex arm to reads nested
/// inside imperative blocks / for-in loops / compound scalar expressions.
///
/// Motivating case: `let A = method_for(...) <@> lambda(m) -> if c then a else
/// b |> compute` -- parseIf swallows the trailing `|> compute` into the else
/// branch, so A stays a deferred IRApplyCombinator; a later imperative `A(m)`
/// read inside a `{ for .. }` block would reference an undeclared symbol.
/// Forcing the read here closes that hole exactly as |> compute would.
///
/// Only positional reads whose base is a deferred IRVar are collected; bare
/// combinator/loop-object children are NOT descended (they force/absorb their
/// own inputs), so a nested still-deferred binding is never eagerly forced.
/// An extent read `extents(a)` at `dim` whose value the TYPE carries as a
/// static literal: renderExtentExpr emits that literal and names nothing, so
/// the read is no forcing use of a deferred `a` (gap G218, the user decision
/// of 2026-11-13; formalism 10.2). A runtime extent still reads the array by
/// name (gap G234).
let extentIsStatic (a: IRExpr) (dim: int) : bool =
    match inferExprType a with
    | ArrayElem at when dim >= 0 && dim < at.IndexTypes.Length -> (tryEvalIntIR (at.IndexTypes[dim].Extent)).IsSome
    | _ -> false

let collectDeferredPositionalReads (ctx: CodeGenContext) (root: IRExpr) : IRId list =
    let ordered = System.Collections.Generic.List<IRId>()
    let seen = System.Collections.Generic.HashSet<IRId>()
    let note (baseExpr: IRExpr) =
        match baseExpr with
        | IRVar (id, _) when Map.containsKey id ctx.DeferredComputations ->
            if seen.Add id then ordered.Add id
        | _ -> ()
    let rec walk (e: IRExpr) =
        match e with
        | IRIndex (a, idxs, _) -> note a; walk a; List.iter walk idxs
        | IRExtent (a, dim) -> (if not (extentIsStatic a dim) then note a); walk a
        | IRContains (a, v) -> note a; walk a; walk v
        // Statement / block forms. An assignment RHS that is a whole deferred
        // array (`x = A`) renders A by name, so note it like a positional read.
        | IRLet (_, v, b) -> walk v; walk b
        | IRForRange (_, lo, hi, body) -> walk lo; walk hi; walk body
        | IRAssign (t, v) -> walk t; note v; walk v
        | IRSequence es -> List.iter walk es
        | IRConstraintCheck (c, _, _, _) -> walk c
        | IRBreakIf c -> walk c
        | IRReplayRow (_, r) -> walk r
        | IRReplicate (count, body) -> walk count; walk body
        | IRGuard (c, b) -> walk c; walk b
        // Scalar / compound-expression forms.
        | IRBinOp (_, _, l, r, _) -> walk l; walk r
        | IRUnaryOp (_, x) -> walk x
        | IRIf (c, t, el) -> walk c; walk t; walk el
        // A whole deferred array passed as a call argument (`f(A)`) renders A
        // by name in the argument list, so the producer must be forced first.
        // Bare IRVars in OTHER whole positions (tuple elements, let RHSes) are
        // deliberately NOT noted -- those flow into deliberately-deferred forms
        // (the deferred-computation-tuple arm, alias bindings).
        | IRApp (f, args, _) -> walk f; List.iter (fun a -> note a; walk a) args
        // prodsum's fused IIFE subscripts EVERY operand by name
        // (`__ps += a[__pt] * e[__pt]`), so a deferred operand must be forced
        // first -- same rule as IRIndex, applied to all of them.
        | IRProdSum es -> List.iter (fun a -> note a; walk a) es
        // A literal is an eager array operation: a whole deferred ROW (`[e, a]`)
        // or struct FIELD (`P { v = e }`) is read by name, cell by cell.
        | IRArrayLit (es, _) -> List.iter (fun a -> note a; walk a) es
        | IRStructLit (_, fields) -> List.iter (fun (_, a) -> note a; walk a) fields
        | IRTuple es | IRStack es | IRZip es -> List.iter walk es
        | IRJoin (es, _) -> List.iter walk es
        | IRComplex (re, im) -> walk re; walk im
        | IRFma (a, b, c) -> walk a; walk b; walk c
        | IRRandAt (_, args, w) -> List.iter walk args; w |> Option.iter (fst >> walk)
        | IRFieldAccess (o, _) -> walk o
        | IRTupleProj (x, _, _) -> walk x
        | IRTupleCons (h, t) -> walk h; walk t
        | IRTupleDecons t -> walk t
        | IRCurry (a, i, _) -> walk a; walk i
        | IRPolyIndex (p, i) -> walk p; walk i
        | IRPolyTail (p, _) -> walk p
        | IRPure x | IRCompute x -> walk x
        | IRMatch (s, cases) ->
            walk s
            cases |> List.iter (fun c -> Option.iter walk c.Guard; walk c.Body)
        // Rearrangement / reduction inputs (their array operands render by name).
        // A fold over a named deferred WRAPPER (gap G48) renders it by name:
        // the reduce emitters resolve a deferred MAP inline, but a choice /
        // fallback has no fold form, so it is forced like a positional read.
        | IRReduce (a, k, initOpt) ->
            // a FOLD KERNEL capture of a deferred map is a forcing use too
            // (gap G237: a fold in EXPRESSION position, `1.0 + reduce(x,
            // lambda(a, b) -> a + b + d(1), 0.0)`, forwarded an undeclared d)
            (match resolveKernel k with
             | Some rk ->
                 for cap in rk.Callable.Captures do
                     match Map.tryFind cap.Id ctx.DeferredComputations with
                     | Some (IRApplyCombinator _ | IRComposeApply _ | IRFunctorMap _ | IRGuard _ | IRChoice _ | IRFallback _ | IRVar _) when not (isDeferredCaptureMarker cap.Id) ->
                         if seen.Add cap.Id then ordered.Add cap.Id
                     | _ -> ()
             | None -> ())
            if isDeferredWrapperOperand ctx a then note a
            walk a; walk k; Option.iter walk initOpt
        | IRReduceCompute (comp, k, init) -> walk comp; walk k; walk init
        // combinator / loop-object forms force or absorb their own inputs
        | IRObjectFor _ | IRMethodFor _ | IRComposeObj _ | IRComposeMeth _ | IRCompose _
        | IRApplyCombinator _ | IRComposeApply _ | IRFunctorMap _ | IRChoice _ | IRFallback _
        | IRParallel _ | IRFusion _ | IRBind _ -> ()
        // The matrix forms read their operands by name, with no force of
        // their own (`gram(fd, fd)`), so a whole deferred operand is noted.
        | IRGram (a, b, _) | IRMatmul (a, b) | IRSolve (a, b) -> note a; note b; walk a; walk b
        | IRGramApply (a, b, x) -> note a; note b; note x; walk a; walk b; walk x
        | IREigh a | IRLu a -> note a; walk a
        | IRLuSolve (l, p, b, _) -> note l; note p; note b; walk l; walk p; walk b
        // A range's BOUNDS (`0..e(1)`) live in its index types, which the
        // generic children do not reach. The keys and the mask of a keyed range
        // are forced by the map over it (genComputeApplyBinding).
        | IRRange (ixs, offset) ->
            for ix in ixs do
                match ix.Extent with
                | IRSparseKeys _ | IRCompoundMask _ -> ()
                | bound -> walk bound
            Option.iter walk offset
        // every other node: its children (a struct literal's fields, a sort /
        // mask / transpose / linear-algebra operand ...), round K lane k10b
        | other -> childrenOf other |> List.iter walk
    walk root
    List.ofSeq ordered

/// THE SPINE AND THE CONDITIONAL PARTS of a statement value (decision 6, R3).
/// `onNode` sees every node a completing evaluation of the value reaches
/// unless an earlier failure stops it (pre-order); `onConditional` receives,
/// unvisited, each part it need not reach: an `if` / `match` arm (and a case
/// guard), a guard's body, a choice's or a fallback's right operand, the right
/// operand of `&&` / `||`, a loop's body (it may run zero times), and -- the
/// lets of a block are statements (R1 (d)) -- a nested block's statements after
/// its first. A failure, a force or a print the value moves to its start is
/// admissible only from the spine: from a conditional part it could fire where
/// no evaluation reaches it, or in a later statement. Like the other statement
/// walkers it uses the generic ExprShape children: callable bodies run at
/// their calls and are not visited.
let rec visitStatementSpine (onNode: IRExpr -> unit) (onConditional: IRExpr -> unit) (value: IRExpr) : unit =
    value |> visitTopDown (fun e ->
        onNode e
        let spine (x: IRExpr) = visitStatementSpine onNode onConditional x
        match e with
        | IRIf (c, t, el) -> spine c; onConditional t; onConditional el; false
        | IRMatch (s, cases) ->
            spine s
            cases |> List.iter (fun mc -> Option.iter onConditional mc.Guard; onConditional mc.Body)
            false
        | IRGuard (c, b) -> spine c; onConditional b; false
        | IRChoice (l, r) | IRFallback (l, r) -> spine l; onConditional r; false
        | IRBinOp (_, (IRAnd | IROr), l, r, _) -> spine l; onConditional r; false
        | IRForRange (_, lo, hi, body) -> spine lo; spine hi; onConditional body; false
        | IRLet (_, v, b) -> spine v; onConditional b; false
        | IRSequence (first :: rest) -> spine first; List.iter onConditional rest; false
        | _ -> true)

/// The conditional parts of a statement value (visitStatementSpine).
let conditionalPartsOf (value: IRExpr) : IRExpr list =
    let parts = System.Collections.Generic.List<IRExpr>()
    visitStatementSpine ignore parts.Add value
    List.ofSeq parts

/// THE BY-NAME OPERAND SLOTS of a statement value (review row T18, borrow
/// round): the positions collectDeferredPositionalReads notes -- a call
/// argument, the base of a subscript, of a run-time extent and of `contains`,
/// a prodsum operand, a row or a field of a literal, a matrix form's operand --
/// each handed to `slot`, which answers a replacement or
/// None (then the operand is rewritten in turn); every other node is rebuilt
/// around its rewritten children, left to right (evaluation order, so a
/// stateful `slot` sees the operands in written order). Like the collector it
/// stops at loop objects and maps (they force their own inputs). It walks the
/// generic ExprShape children: types and the extents they carry, callable
/// bodies, module side tables and match patterns are NOT visited -- a callable
/// body runs at its call, and none of those holds a by-name operand of THIS
/// statement.
let rewriteByNameOperands (slot: IRExpr -> IRExpr option) (value: IRExpr) : IRExpr =
    let rec f (e: IRExpr) : IRExpr voption =
        let take (a: IRExpr) = match slot a with Some t -> t | None -> rewriteTopDown f a
        match e with
        | IRObjectFor _ | IRMethodFor _ | IRComposeObj _ | IRComposeMeth _ | IRCompose _
        | IRApplyCombinator _ | IRComposeApply _ -> ValueSome e
        | IRApp (fn, args, info) ->
            let fn' = rewriteTopDown f fn
            ValueSome (IRApp (fn', List.map take args, info))
        | IRIndex (a, idxs, identity) ->
            let a' = take a
            ValueSome (IRIndex (a', List.map (rewriteTopDown f) idxs, identity))
        | IRExtent (a, dim) when not (extentIsStatic a dim) -> ValueSome (IRExtent (take a, dim))
        | IRContains (a, v) ->
            let a' = take a
            ValueSome (IRContains (a', rewriteTopDown f v))
        | IRProdSum es -> ValueSome (IRProdSum (List.map take es))
        | IRArrayLit (es, ty) -> ValueSome (IRArrayLit (List.map take es, ty))
        | IRStructLit (n, fields) -> ValueSome (IRStructLit (n, fields |> List.map (fun (f, a) -> (f, take a))))
        | IRGram _ | IRGramApply _ | IRMatmul _ | IREigh _ | IRSolve _ | IRLu _ | IRLuSolve _ ->
            ValueSome (rebuildWith e (childrenOf e |> List.map take))
        | _ -> ValueNone
    rewriteTopDown f value

/// The ids a statement's pre-pass forces (`forced`) closed over the deferred
/// alias chains: forcing an alias forces its source under the source's own
/// name first (forceDeferredArrayInput), so a later `src |> compute` in the
/// same statement names a declared holder.
let forcedAliasClosure (ctx: CodeGenContext) (forced: IRId list) : Set<IRId> =
    // WALKER: spine -- closes forced ids over DeferredAliasOf and deferred IRVar aliases; default acc = "end of the alias chain", safe because the closure only grows the excluded set namedComputeSlotOf consults
    let rec go (acc: Set<IRId>) (id: IRId) =
        if acc.Contains id then acc
        else
            let acc = acc.Add id
            let acc =
                match Map.tryFind id ctx.DeferredAliasOf with
                | Some root -> go acc root
                | None -> acc
            match Map.tryFind id ctx.DeferredComputations with
            | Some (IRVar (src, _)) -> go acc src
            | _ -> acc
    forced |> List.fold go Set.empty

/// A NAMED explicit compute in a by-name slot (T18): `m |> compute` over a
/// binder m still deferred here and not forced by the statement's own
/// pre-pass (`excluded`, forcedAliasClosure). Such a slot renders `m` by name
/// and nothing declares it -- the C++ lane named an undeclared `m` (BL9002)
/// everywhere but the whole value of a let and the arguments of a statement's
/// ROOT call (genOrderedCallBinding). A map written in place under its compute
/// keeps its own rendering and is not one.
let namedComputeSlotOf (ctx: CodeGenContext) (excluded: Set<IRId>) (e: IRExpr) : (IRId * IRType) option =
    let rec strip (x: IRExpr) = match x with IRCompute y -> strip y | y -> y
    match e with
    | IRCompute _ ->
        (match strip e with
         | IRVar (id, ty) when Map.containsKey id ctx.DeferredComputations && not (excluded.Contains id)
                               && (match ty with ArrayElem _ -> true | _ -> false) -> Some (id, ty)
         | _ -> None)
    | _ -> None

/// The named explicit computes a statement holds in its by-name slots, in
/// written order (namedComputeSlotOf).
let namedComputeSlotsIn (ctx: CodeGenContext) (excluded: Set<IRId>) (value: IRExpr) : IRId list =
    let found = System.Collections.Generic.List<IRId>()
    rewriteByNameOperands (fun a ->
        match namedComputeSlotOf ctx excluded a with
        | Some (id, _) -> found.Add id; Some a
        | None -> None) value |> ignore
    List.ofSeq found

/// Deferred-computation bindings a KERNEL reads through its CAPTURE list.
///
/// A lambda kernel mentioning an enclosing binding closes over it, and
/// lambda-lifting turns that into a capture PARAMETER forwarded by name at
/// every call site (`__lambda_N(<peeled args>, c)` -- captureForwardName).
/// A still-DEFERRED capture has no C++ definition at all, only genBinding's
/// "<deferred computation>" comment, so the forwarded name is undeclared:
///
///   let c  = method_for(A) <@> lambda(x) -> x * 2.0        // deferred
///   let out = ws <@> lambda(w) -> w * reduce(c, (+)) |> compute
///
/// Forcing here is half of the fix and load-bearing on the other half:
/// `tryInferReduceCompute` must ALSO decline to splice a copy of `c`'s
/// producer into the body, or the body still spells `c`'s own inputs while
/// the call site passes `c` -- two halves of one lambda disagreeing about
/// its arity. With both, `c` is an ordinary materialized array the body
/// reads by name, exactly as `|> compute` on `c` would have given it.
///
/// Only the kernel's own capture list is consulted -- the array INPUTS are
/// forced separately by the consumer, and a nested still-deferred binding
/// the body never names is left alone.
///
/// A deferred MODULE value is no such capture any more (decision 6, L18 / L22
/// (3)): its capture entry is a marker, never forwarded, and the kernel's body
/// evaluates it privately where a cell executes the use -- nothing is forced at
/// a traversal's prelude or at a closure's formation under the map's own name,
/// and the map does not print because a callable captured it. What remains is a
/// deferred value the callable takes as a PARAMETER (a map local to a top-level
/// block, a deferred tuple): forced so the forward names a declared array.
let collectDeferredKernelCaptures (ctx: CodeGenContext) (kernel: IRExpr) : IRId list =
    match resolveKernel kernel with
    | Some rk ->
        rk.Callable.Captures
        |> List.map (_.Id)
        |> List.filter (fun id -> Map.containsKey id ctx.DeferredComputations && not (isDeferredCaptureMarker id))
        |> List.distinct
    | None -> []

/// Reading a rank-1 source array that may be a COMPOUND (or SPARSE) compact
/// view rather than a dense Array. The two runtime shapes have different
/// interfaces: `Compound<T,1>` / `Sparse<T,1>` carry their length as the
/// compact index's runtime `idx->cardinality` and their cells in `.data[i]`,
/// and expose neither `.extents` nor `operator[]`. Returns (lengthExpr,
/// elementAt) so an emitter can be written once against both.
///
/// The same idiom is spelled inline at the `contains`, `sort` and `reduce`
/// sites; this is its shared form for the emitters that consume a key or
/// value array by name.
let compactOrDenseSource (e: IRExpr) (nameStr: string) : string * (string -> string) =
    let isR1Compact =
        match inferExprType e with
        | ArrayElem at -> (isCompoundArrayType at || isSparseArrayType at) && at.IndexTypes.Length = 1
        | _ -> false
    let bound =
        if isR1Compact then $"{nameStr}.idx->cardinality"
        else
            match inferExprType e with
            | ArrayElem at -> literalOrRuntimeExtentOfArray at nameStr 0
            | _ -> $"{nameStr}.extents[0]"
    let elemAt (i: string) =
        if isR1Compact then $"{nameStr}.data[{i}]" else $"{nameStr}[{i}]"
    (bound, elemAt)

/// NEGATIVE KEY = "this row belongs to no group".
///
/// A key function is allowed to do selection: a row whose key is negative is
/// dropped from the grouping entirely (SQL's WHERE fused into GROUP BY),
/// rather than forming a group of its own. This is what lets a Welch-style
/// segment family be written as one `floor` expression with the out-of-range
/// rows keyed -1, instead of a mask -> compound -> group chain.
///
/// Emitted as a `continue` guard inside every pass that walks the key array
/// (discovery, counts, permutation), so a dropped row contributes to no
/// group's offsets and `group_by` never gathers it. `<name>__perm` stays
/// allocated at the full input length and is simply under-filled.
///
/// Only NUMERIC keys can be negative: `std::string` has no `< 0`, so a string
/// key never emits the guard. EnumIdx keys are deliberately exempt too -- there
/// the admissible values are declared up front, so a negative entry in that
/// list is a value the user asked for, not a sentinel.
let negativeKeyDrop (elemType: IRType) (keyVar: string) (indent: string) : string list =
    match IR.stripUnits elemType with
    | IRTScalar (ETInt64 | ETInt32 | ETFloat64 | ETFloat32)
    | IRTIdxTagged (IRTScalar (ETInt64 | ETInt32), _) ->
        [$"{indent}    if ({keyVar} < 0) continue; // negative key: row belongs to no group"]
    | _ -> []

