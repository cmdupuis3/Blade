// The core expression renderer: one rec-chain from exprToCppCore through
// the materialize*Form family (mask/set-ops/sort/transpose/stack/join/
// decompact/negate/copy/gram/matmul/eigh/solve). Atomic by mutual
// recursion -- do not split further.
module Blade.CodeGenExpr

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

/// A PARTIAL sparse read (formalism 3.5) is always an ALLOCATING gather: the
/// key table is insertion-ordered, so there is no window to alias and each
/// producer below deep-copies the matching entries into storage it owns. This
/// is the one place that pairs each producer with the teardown that frees
/// exactly what it allocated (nested_array_types.hpp, "Wrapper-shaped teardown
/// -- ONE routine per PRODUCER shape"; calling the wrong one is a heap error):
///   residual rank >= 2         make_partial_sparse_gather      deallocate_sparse
///                              (fresh buffer AND fresh sparse_index_t)
///   rank 1, no trailing dim    make_sparse_gather_dense        deallocate_gather_dense
///   rank 1, one trailing dim   make_sparse_gather_dense_trail  deallocate_gather_dense_trail
///   rank 1, two or more        make_sparse_gather_dense_blocks deallocate_gather_dense_blocks
/// The emitter (compoundRead below) and the scope-exit registration
/// (genScalarBinding's let site) both read the pair from here, so a producer
/// and its free cannot drift apart.
let sparseGatherRoutines (residualRank: int) (trailingDims: int) : string * string =
    if residualRank >= 2 then ("make_partial_sparse_gather", "deallocate_sparse")
    elif trailingDims >= 2 then ("make_sparse_gather_dense_blocks", "deallocate_gather_dense_blocks")
    elif trailingDims = 1 then ("make_sparse_gather_dense_trail", "deallocate_gather_dense_trail")
    else ("make_sparse_gather_dense", "deallocate_gather_dense")

/// Is every trailing axis of a compound or sparse array a plain dimension of a
/// cell's block? (A packed symmetric group is stored by another rule.)
let private plainTrailingAxes (trailing: IRIndexType list) : bool =
    trailing |> List.forall (fun ix -> ix.Rank = 1 && ix.Symmetry = SymNone)

/// The teardown routine for `value` when it renders as one of the gathers
/// above, else None. Mirrors compoundRead's partial arm decision for decision
/// -- the rank-1 scalar-sugar normalization, the head rank, and the two shapes
/// it REFUSES (a supplied trailing index, a packed trailing group), which
/// emit no producer and so must register no free.
let partialSparseGatherTeardown (value: IRExpr) : string option =
    match value with
    | IRIndex (arr, indices, _) ->
        match inferExprType arr with
        | ArrayElem arrTy when isSparseArrayType arrTy ->
            let headRank =
                arrTy.IndexTypes
                |> List.tryFind (fun ix -> ix.IxKind = IxKCompound || ix.IxKind = IxKSparse)
                |> Option.map (_.Rank)
            let indices =
                match headRank, indices with
                | Some 1, first :: rest when (match inferExprType first with IRTTuple _ -> false | _ -> true) -> IRTuple [first] :: rest
                | _ -> indices
            match indices with
            | (IRTuple coords) :: trailingIdxs ->
                let k = headRank |> Option.defaultValue coords.Length
                let trailingDims = match arrTy.IndexTypes with _ :: rest -> rest | [] -> []
                match classifyCompoundIndexTuple k coords with
                | CompoundPartial (_, freePos)
                        when List.isEmpty trailingIdxs && (trailingDims.Length <= 1 || plainTrailingAxes trailingDims) ->
                    Some (snd (sparseGatherRoutines freePos.Length trailingDims.Length))
                | _ -> None
            | _ -> None
        | _ -> None
    | _ -> None

/// Match-arm spelling of partialSparseGatherTeardown (one evaluation per arm).
let (|GatherTeardown|_|) (value: IRExpr) : string option = partialSparseGatherTeardown value

/// An inline ARRAY-RETURNING call -- `prep(A)` as a fold's operand -- which a
/// consumer that spells its operand per element read would re-evaluate per
/// read (bindInlineArrayCall binds it once). An `object_for` application is
/// a loop, not a call, and keeps its own forms.
/// A CHOICE with a call for an arm (`reduce(if p then prep(A) else A, (+))`, gap G1107)
/// is one too: its call ran once per read as well, and what it made was never freed.
let (|InlineArrayCall|_|) (value: IRExpr) : unit option =
    let isArray () = match stripUnits (inferExprType value) with ArrayElem _ -> true | _ -> false
    // WALKER: spine -- the arms of the choice under its ifs and matches; default false = "an arm that makes nothing"
    let rec callArm (e: IRExpr) =
        match e with
        | IRIf (_, a, b) -> callArm a || callArm b
        | IRMatch (_, cases) -> cases |> List.exists (fun c -> callArm c.Body)
        | IRLet (_, _, rest) -> callArm rest
        | IRApp (IRObjectFor _, _, _) -> false
        | IRApp _ -> true
        | _ -> false
    match value with
    | IRApp (IRObjectFor _, _, _) -> None
    | IRApp _ when isArray () -> Some ()
    | IRIf _ | IRMatch _ when isArray () && callArm value -> Some ()
    | _ -> None

/// A read of ONE storage-free cell of a call that hands back a ragged array its
/// caller owns (`f()(1, 0)`, `f()(1)(0)`, gap G627): the call, and the read over
/// a name bound to its result. Every other ragged call keeps its inline text.
let private (|OwnedRaggedCellRead|_|) (e: IRExpr) : (IRExpr * (IRExpr -> IRExpr)) option =
    match e with
    | IRIndex ((InlineArrayCall _ as call), idxs, ident)
            when ownsReturnedRagged call && Blade.Optimize.holdsNoStorage (inferExprType e) ->
        Some (call, fun op -> IRIndex (op, idxs, ident))
    | IRIndex (IRIndex ((InlineArrayCall _ as call), rows, rowIdent), cells, ident)
            when ownsReturnedRagged call && Blade.Optimize.holdsNoStorage (inferExprType e) ->
        Some (call, fun op -> IRIndex (IRIndex (op, rows, rowIdent), cells, ident))
    | _ -> None

/// An inline PARTIAL subscript -- a row VIEW `d(j)` of a stored array -- as a
/// fold's operand (gap G207 (ii)). A consumer that spells its operand per
/// element read re-evaluated the view (and its BL8006 subscript check) per
/// cell, AFTER the accumulator was seeded, so a failing seed beat an
/// out-of-range row; the LLVM lane and the interpreter evaluate the view
/// first (operand before seed). Bound once at the fold's own evaluation point,
/// as a borrowed view descriptor (no copy, nothing to free). A partial sparse
/// read keeps its gather arm (GatherTeardown).
let (|InlineRowView|_|) (value: IRExpr) : unit option =
    match value with
    | IRIndex ((IRVar _ | IRParam _), _, _) when (partialSparseGatherTeardown value).IsNone ->
        (match stripUnits (inferExprType value) with
         | ArrayElem _ -> Some ()
         | _ -> None)
    | _ -> None

/// An array read off what a call returns: a row of it (`f(k)(1)`), or a member of its
/// tuple or struct (`g(k)[0]`, `mk(k).cells(1)`). The call, and the read over a name
/// bound to its result. None for a whole array, which InlineArrayCall is.
let (|ReadOffCall|_|) (value: IRExpr) : (IRExpr * (IRExpr -> IRExpr)) option =
    // WALKER: spine -- the subscripts and members selected on the way down to the call; default None = "read off no call", safe because the operand's text then stays as it is
    let rec off (e: IRExpr) : (IRExpr * (IRExpr -> IRExpr)) option =
        match e with
        | IRApp (IRObjectFor _, _, _) -> None
        | InlineArrayCall _ | IRApp _ -> Some (e, id)
        | IRIndex (b, idxs, ident) when (partialSparseGatherTeardown e).IsNone ->
            off b |> Option.map (fun (call, over) -> (call, fun op -> IRIndex (over op, idxs, ident)))
        | IRTupleProj (b, i, flat) -> off b |> Option.map (fun (call, over) -> (call, fun op -> IRTupleProj (over op, i, flat)))
        | IRFieldAccess (b, field) -> off b |> Option.map (fun (call, over) -> (call, fun op -> IRFieldAccess (over op, field)))
        | _ -> None
    match value, stripUnits (inferExprType value) with
    | (IRIndex _ | IRTupleProj _ | IRFieldAccess _), ArrayElem _ -> off value
    | _ -> None

/// Is `e` a canonicalizing compact read worth binding once when it is BOTH
/// operands of a binary operator (`t(i, j, k) * t(i, j, k)`)? A full-cover
/// read of a compact-group array whose array and coordinates are plain
/// variables or literals: evaluating it once or twice reads the same cell and
/// has no other effect, so binding it changes no value and no evaluation
/// order -- it only drops the second fold and fetch (bench G3b; generated
/// comoment3.cpp read the cell twice per checksum term).
let isBindOnceCompactRead (inferTy: IRExpr -> IRType) (e: IRExpr) : bool =
    let isPureOperand (x: IRExpr) = match x with IRVar _ | IRParam _ | IRLit _ -> true | _ -> false
    match e with
    | IRIndex ((IRVar _ | IRParam _) as arr, idxs, _) when idxs |> List.forall isPureOperand ->
        match inferTy arr with
        | ArrayElem arrTy ->
            let slots = arrTy.IndexTypes
            let totalRank = slots |> List.sumBy (fun s -> max 1 s.Rank)
            slots |> List.exists (fun s -> s.Symmetry <> SymNone && s.Symmetry <> SymWreath && s.Rank >= 2)
            && slots |> List.forall (fun s -> s.Symmetry <> SymWreath)
            && idxs.Length = totalRank
            && (match arrTy.ElemType with IRTScalar _ -> true | _ -> false)
        | _ -> false
    | _ -> false

/// GAP G245 (a), kernel-local array ownership: the emission state's
/// `Scope.KernelMoves` / `Scope.KernelMoveFrees` (CppEmission, CodeGenState.fs).
let private kernelMoves () : Map<IRId, IRId * int64> = (emission ()).Scope.KernelMoves
let private kernelMoveFrees () : Map<IRId, string list> = (emission ()).Scope.KernelMoveFrees

/// The free statements of a block-local materialization (the descriptors
/// registerMaterializedAllocs turns into scope-exit frees); None for a kind
/// this path does not free.
let private materializedFreeLines (m: MaterializedAlloc) : string list option =
    match m with
    | MatPool (n, elem, rank, symm, None, ownedExtents) ->
        Some ([ densePoolFree $"typename promote<{elem}, {rank}>::type, {symm}" n + ";" + (if symm = "nullptr" && ownedExtents.IsNone then plainFreeMark n else "") ]
              @ (match ownedExtents with Some ex -> [ $"delete[] {ex};" ] | None -> []))
    | MatRawData (n, owned) ->
        Some ([ $"delete[] {n}.data;" ] @ (match owned with Some ex -> [ $"delete[] {ex};" ] | None -> []))
    | MatRaggedPool (n, pool) ->
        Some [ $"nested_array_utilities::deallocate_ragged_storage({n}.data, {pool});" ]
    | MatDomain n -> Some [ $"nested_array_utilities::deallocate_sparse({n});" ]
    | _ -> None

/// The static cell count of a dense plain array literal (rank 1 or 2).
let private literalCells (value: IRExpr) : (int * int64) option =
    match value with
    | IRArrayLit (_, at) when at.IndexTypes |> List.forall (fun ix -> ix.IxKind = IxKPlain && ix.Symmetry = SymNone && ix.Rank = 1)
                              && (at.IndexTypes.Length = 1 || at.IndexTypes.Length = 2) ->
        let exts = at.IndexTypes |> List.map (fun ix -> Blade.IRPrint.tryEvalIntIR ix.Extent)
        if exts |> List.forall Option.isSome then Some (exts.Length, exts |> List.fold (fun acc e -> acc * e.Value) 1L)
        else None
    | _ -> None

/// G245 (a): the admission of a kernel-block let `id = value` in `body` (see
/// Scope.KernelMoves): Some (the admitted rebinding literals) when every use of
/// `id` is in place or an admitted rebinding, the value is a dense plain array
/// literal, the buffer of a select with array-literal arms (gap G648), a plain
/// dense sort/mask or a fresh-returning call's plain dense result (including
/// owning sparse calls and owned ragged ones, gap G627), or a ragged literal
/// materializeInlineForm stores (gap G597), and
/// the block's value holds no storage. Only literals admit rebinding; the others
/// keep their original allocation. A direct whole-array argument is also
/// admitted when the callee returns a fresh array of storage-free elements
/// and the shared retention analysis proves the call keeps no storage.
///
/// `statement`: the block is a statement (its stores, no value; gap G646), so
/// nothing leaves through a value, and a read of any storage-free cell, a tuple
/// included, is in place. So it is of a select's buffer: a cell is copied out.
let private kernelOwnedLetIn (statement: bool) (id: IRId) (value: IRExpr) (body: IRExpr) : IRId list option =
    let literalShape = literalCells value
    let ownedRagged =
        (ownsReturnedRagged value || (match value with IRArrayLit (_, at) -> isTwoLevelRagged at | _ -> false))
        && (match stripUnits (inferExprType value) with
            | ArrayElem at -> Blade.Optimize.holdsNoStorage at.ElemType
            | _ -> false)
    let selectBuffer =
        match value, body with
        | IRUninit (ArrayElem at), IRLet (_, fill, _) ->
            isSelectBuffer value fill
            && Blade.Optimize.holdsNoStorage at.ElemType
            && at.IndexTypes |> List.forall (fun ix -> ix.IxKind = IxKPlain && ix.Symmetry = SymNone && ix.Rank = 1)
        | _ -> false
    let ownsResult =
        literalShape.IsSome
        || ownedRagged
        || selectBuffer
        || (match value, stripUnits (inferExprType value) with
            | (IRSort _ | IRMask _ | IRApp _), ArrayElem at ->
                (match value with IRApp (f, _, _) -> freshReturnOf f = FreshPool | _ -> true)
                && Blade.Optimize.holdsNoStorage at.ElemType
                && (((match value with IRApp _ | IRMask _ -> true | _ -> false) && isFreeableKeyedArrayType at)
                    || (at.IndexTypes |> List.forall (fun ix -> ix.IxKind = IxKPlain && ix.Symmetry = SymNone && ix.Rank = 1)))
            | _ -> false)
    if not ownsResult then None else
    let bodyNoStorage =
        if statement then isUnitValue body
        else
        not (isUnitExpr body)
        && (try Blade.Optimize.holdsNoStorage (inferExprType body) with _ -> false)
    if not bodyNoStorage then None
    else
    // candidate rebinding literals: lets in the body, same rank and cells
    let candidates = System.Collections.Generic.HashSet<IRId>()
    iterIRExpr (fun n ->
        match n with
        | IRLet (r, rv, _) when literalShape.IsSome && literalCells rv = literalShape ->
            candidates.Add r |> ignore
        | _ -> ()) body
    let refCount = System.Collections.Generic.Dictionary<IRId, int>()
    // every name a callable the block names CAPTURES (a closure may read a
    // literal after the move freed it, Codex diff review) and every name a
    // TYPE in the block carries counts as a reference too
    let captured = System.Collections.Generic.HashSet<IRId>()
    for root in body :: Blade.Optimize.embeddedExtentExprs body do
        iterIRExpr (fun n ->
            match n with
            | IRVar (v, _) ->
                refCount[v] <- (match refCount.TryGetValue v with | true, k -> k + 1 | _ -> 1)
                (match resolveCallable n with
                 | Some c -> for cap in c.Captures do captured.Add cap.Id |> ignore
                 | None -> ())
            | _ -> ()) root
    if captured.Contains id then None else
    let admitted = System.Collections.Generic.HashSet<IRId>()
    let mutable ok = true
    let isId (e: IRExpr) = match e with IRVar (v, _) -> v = id | _ -> false
    let rec walk (e: IRExpr) =
        match e with
        | IRVar (v, _) when v = id -> ok <- false
        | IRVar _ ->
            // a callable that captures the let could hold it
            (match resolveCallable e with
             | Some c when c.Captures |> List.exists (fun cap -> cap.Id = id) -> ok <- false
             | _ -> ())
        | IRAssign (LVVar t, IRVar (r, _)) when t = id ->
            if candidates.Contains r && not (captured.Contains r)
               && (match refCount.TryGetValue r with | true, 1 -> true | _ -> false) then admitted.Add r |> ignore
            else ok <- false
        | IRAssign (LVVar t, _) when t = id -> ok <- false
        | IRAssign (LVIndex (b, idxs), v) when isId b -> List.iter walk idxs; walk v
        | IRIndex (b, idxs, _) when isId b ->
            (match stripUnits (inferExprType e) with
             | IRTScalar _ -> List.iter walk idxs
             | cell when (statement || selectBuffer || ownedRagged) && Blade.Optimize.holdsNoStorage cell -> List.iter walk idxs
             | _ -> ok <- false)
        | IRExtent (b, _) when isId b -> ()
        // a row's length (the check of a cell read asks for it) and a fold of a
        // row's cells keep no name for the row
        | IRExtent (IRIndex (b, idxs, _), _) when ownedRagged && isId b -> List.iter walk idxs
        | IRIndex (IRIndex (b, rows, _), cells, _)
                when ownedRagged && isId b && Blade.Optimize.holdsNoStorage (inferExprType e) ->
            List.iter walk rows; List.iter walk cells
        | IRReduce (IRIndex (b, idxs, _), k, i) when ownedRagged && isId b -> List.iter walk idxs; walk k; Option.iter walk i
        | IRReduce (a, k, i) when isId a -> walk k; Option.iter walk i
        | IRProdSum args when args |> List.exists isId -> args |> List.filter (isId >> not) |> List.iter walk
        | IRApp (f, args, _) when args |> List.exists isId
                                  && freshReturnOf f = FreshPool
                                  && (match stripUnits (inferExprType e) with
                                      | ArrayElem at -> namesNoStorage false at.ElemType
                                      | _ -> false)
                                  && not (exprMayRetain e) ->
            // FreshPool (computeFreshReturnFacts) excludes a returned parameter
            // or view; storage-free cells exclude aliases inside a fresh result.
            // Retention is separate: even a fresh-returning callee can save an
            // argument elsewhere. Keep walking the head and all non-bare args
            // so captures, views and other escaping uses still reject ownership.
            walk f
            args |> List.filter (isId >> not) |> List.iter walk
        | ExprShape (kids, _) -> List.iter walk kids
    walk body
    // the uses hidden in a TYPE the block carries (a range bound `0..{ out = x; 3 }`)
    // are uses too: a rebinding there would make the end free release borrowed
    // storage (Codex diff review round 2)
    for x in Blade.Optimize.embeddedExtentExprs body do walk x
    if ok then Some (List.ofSeq admitted) else None

let private kernelOwnedLet (id: IRId) (value: IRExpr) (body: IRExpr) : IRId list option =
    kernelOwnedLetIn false id value body

/// Does a let in STATEMENT position (renderUnitStmts: an arm's stores, a loop's
/// body) own its array, every use of it in place? kernelOwnedLet's judgment over
/// a body with no value; a let that is rebound is left alone. A planned step's
/// call may hand back the trajectory row it was given (OptimizeRowDest), so it is
/// left alone too.
let private statementOwnedLet (id: IRId) (value: IRExpr) (body: IRExpr) : bool =
    (match value with IRApp (f, _, _) -> (rowDestPlanOf f).IsNone | _ -> true)
    && kernelOwnedLetIn true id value body = Some []

/// The frees of everything a form allocated for a block's let, in the order the form
/// lists it: materializedFreeLines, and the kinds only a scope exit freed (gap G267).
/// None when one of them has no free here, and then nothing is freed. Asked LAST: a
/// packed pool's arguments may hoist a mask into the file.
let private allMaterializedFrees (allocs: MaterializedAlloc list) : string list option =
    let table (owned: string option) = match owned with Some ex -> [ $"delete[] {ex};" ] | None -> []
    let one (m: MaterializedAlloc) =
        match m with
        | MatPool (n, elem, rank, symm, Some strict, owned) ->
            Some ($"deallocate_strict<typename promote<{elem}, {rank}>::type, {symm}, {strict}>({n}.data, {n}.extents);" :: table owned)
        | MatPoolSpec (n, spec, elem, rank, symm, extentsName, owned) ->
            (match deallocArgsFor spec elem rank symm extentsName with
             | Ok (routine, args) -> Some (poolFree routine args n + ";" :: table owned)
             | Error _ -> None)
        | MatRawBuf n -> Some [ $"delete[] {n};" ]
        | _ -> materializedFreeLines m
    let lines = allocs |> List.map one
    if lines.IsEmpty || lines |> List.exists Option.isNone then None
    else Some (lines |> List.collect Option.get)

/// THE HAND-OVER of the array named `name`, just made, to the function's `frame_pools`
/// (nested_array_types.hpp; Scope.FramePools): some later name of it cannot be placed,
/// so it is freed when the call ends. `frees` are the statements that free it under that
/// name; `table`: the heap table of lengths they leave alone. "" where no function body
/// is open, or the shape is one its return value cannot be compared with.
let internal holdToEnd (name: string) (key: HeldKey) (table: string option) (frees: string list) : string =
    match (emission ()).Scope.FramePools with
    | Some pools when not frees.IsEmpty && not (cudaDeviceDialectCell ()).Value ->
        let body = frees |> List.map (fun f -> (withoutFreeMarks f).Trim()) |> String.concat " "
        // (a table freed by the array's own name goes with the holder's tables)
        let ownTable = $"delete[] {name}.extents;"
        let (table, poolBody) =
            if table.IsNone && body.Contains ownTable then (Some $"{name}.extents", body.Replace(ownTable, "").Trim())
            else (table, body)
        // the frees read the array the holder gives them, under its own name; a member of a
        // carrier has none, and is read off the captured carrier
        let bare = name |> Seq.forall (fun c -> System.Char.IsLetterOrDigit c || c = '_')
        let param = if bare then $"const auto& {name}" else "const auto&"
        let text =
          match key with
          | HeldPool cells -> $"""__fr_pools->hold({name}, {cells}, {defaultArg table "nullptr"}, [=]({param}) {{ {poolBody} }});"""
          // (a keyed array's free writes to the wrapper it is given)
          | HeldTable -> $"__fr_pools->hold_block({name}, [=]() mutable {{ {body} }});"
          | HeldShape when pools.AnyShape -> $"__fr_pools->hold_block({name}.data, [=]() mutable {{ {body} }});"
          | HeldShape -> ""
        if text <> "" then pools.Held <- Set.add name pools.Held
        text
    | _ -> ""

/// How a whole array of this type is told from what the function returns; None: no array,
/// or one no free of a block covers.
let private heldKeyOf (ty: IRType) (name: string) : HeldKey option =
    match stripUnits ty with
    | ArrayElem at as ty when isPlainDensePool ty ->
        Some (HeldPool $"count_leaves<typename promote<{elemTypeToCpp at.ElemType}, {arrayRank at}>::type, nullptr>({name}.extents)")
    | ArrayElem at when isFreeableKeyedArrayType at || isTwoLevelRagged at || isCompoundArrayType at -> Some HeldShape
    | ArrayElem at when isFreeableDenseArrayType at && not at.IsVirtual -> Some (HeldPool "0")
    | _ -> None

/// Is the let's storage the owned moves' to free, or another array's (scratch reuse)?
/// A move whose target something else may name (OwnedMoveHeld) frees nothing by itself
/// where no live frame keeps what the target gives up (ownedMoveRuns).
let internal storageIsPlanned (id: IRId) : bool =
    let emission = emission ()
    let runs (t: IRId) =
        not (emission.Facts.OwnedMoveHeld.Value.Contains t)
        || emission.Tables.AllocScopeStack.Value |> List.exists (fun f -> f.Keeps.Contains t)
    emission.Facts.OwnedMoveAssigns.Value |> Map.exists (fun r t -> (r = id || t = id) && runs t)
    || Blade.OptimizePlans.PoolReuseTable.donors () |> Map.exists (fun reuser donor -> reuser = id || donor = id)

/// The value of an assignment that no move and no copy serves, when it is a choice
/// (`d = if c then d * k else d`): an arm that is a call may make an array of which this name
/// is the first, and each such call hands it to the open `frame_pools` where it stands
/// (keepChosenCalls, gap G1107). Not where a move frees what the name held. Both renderers of
/// an assignment ask it: renderAssignExpr, and a function's body (CodeGen).
let internal keepAssignedChoice (target: IRExpr) (value: IRExpr) : IRExpr =
    // WALKER: spine -- a member down to the name that holds it; default None = "no name this function knows", safe because the calls then keep their arrays as before
    let rec holder (e: IRExpr) =
        match e with
        | IRVar (id, _) -> Some id
        | IRFieldAccess (b, _) | IRTupleProj (b, _, _) -> holder b
        | _ -> None
    match snd (Blade.IRLift.peelLetChain value), holder target with
    | (IRIf _ | IRMatch _), Some id
        when (emission ()).Scope.FramePools.IsSome && not (Blade.Optimize.holdsNoStorage (inferExprType value)) && not (storageIsPlanned id) ->
        keepChosenCalls value
    | _ -> value

/// The names whose blocks end where the block of the let `id` ends (Scope.BlockTails).
let private blockTails (id: IRId) : Set<IRId> =
    (emission ()).Scope.BlockTails |> Map.tryFind id |> Option.defaultValue Set.empty

/// Is this whole assignment one a plan renders as a move that frees a pool, or as a
/// copy in place? Any other is `target = value;`, a pointer move.
let private assignIsPlanned (target: IRExpr) (value: IRExpr) : bool =
    (match value with IRVar (r, _) -> (kernelMoves ()).ContainsKey r | _ -> false)
    || ownedMoveRuns target value
    || (copyInPlaceAssign target value).IsSome

/// Is the block's value an array the block made anew, under a name other than `id`
/// (`{ let m = mask(r, p); let s = sort(r, k); s }`, gap G710)? Its cells hold no
/// storage and its axes are literal, so neither its pool nor its table is `id`'s.
let private yieldsAnotherArray (id: IRId) (body: IRExpr) : bool =
    let made (v: IRExpr) = isFreshPoolFormWith (fun f -> freshReturnOf f = FreshPool) v
    let (lets, tail) = peelLetChain body
    (match (try stripUnits (inferExprType body) with ex when not (Blade.Failure.mustSurface ex) -> IRTUnit) with
     | ArrayElem at as ty ->
         isFreeableDenseArrayType at && Blade.Optimize.holdsNoStorage at.ElemType && ownedMoveStaticShape (IRVar (id, ty))
     | _ -> false)
    && (match tail with
        | IRVar (s, _) ->
            s <> id
            && lets |> List.exists (fun (l, _, v) -> l = s && made v)
            && not (body :: Blade.Optimize.embeddedExtentExprs body
                    |> List.exists (existsIRExpr (function IRAssign (LVVar t, _) -> t = s | _ -> false)))
        | _ -> made tail)

/// Does a callable `e` names assign a whole array to a captured name `names` holds?
/// The block then no longer knows what the name's wrapper refers to.
let private kernelRepoints (names: IRId -> bool) (e: IRExpr) : bool =
    let seen = System.Collections.Generic.HashSet<IRId>()
    let rec within (x: IRExpr) =
        StackGuard.check "kernels of a block" Blade.Ast.noSpan
        x |> existsIRExpr (fun n ->
            match resolveCallable n with
            | Some c when c.Captures |> List.exists (fun cap -> names cap.Id) && seen.Add c.Id ->
                c.Body :: Blade.Optimize.embeddedExtentExprs c.Body
                |> List.exists (fun r -> existsIRExpr (function IRAssign (LVVar t, _) -> names t | _ -> false) r || within r)
            | _ -> false)
    within e

/// May the block that binds `id` to storage it allocated itself free it at its end
/// (gaps G267, G661), however the block uses it -- a view, a second name, an
/// argument, a kernel's capture? Yes when nothing the block leaves behind can name
/// the storage:
///   * the block's value is a statement, plain data (namesNoStorage), or an array the
///     block made anew under another name (yieldsAnotherArray, gap G710);
///   * the shared retention analysis (gap G221) proves the block stores no
///     reference to it anywhere that outlives the block. The storage is the
///     block's own, so a store into one of its cells is private to it;
///   * a whole assignment hands an array only to a name that dies with this block: one
///     bound inside it, `id` itself, or a name of Scope.BlockTails (gaps G710, G711).
///     Such an assignment moves a pointer and frees nothing. One a plan renders as a
///     move or a copy frees storage itself, so it declines as before. Where `id` is the
///     name assigned, the frees go through a copy of its first wrapper (blockFrees).
/// A cell read out of the storage is a COPY of the cell. It can name other arrays
/// (`struct S { v: A }`) but not this one, whose cells are of its own type; so the
/// retention question is asked with each such read replaced by its subscripts, and
/// with a copy-in-place assignment (a std::copy_n, never a pointer) left out.
let private blockReleases (id: IRId) (body: IRExpr) : bool =
    let typeIs (p: IRType -> bool) (e: IRExpr) =
        try p (inferExprType e) with ex when not (Blade.Failure.mustSurface ex) -> false
    if not (isUnitValue body || typeIs (namesNoStorage false) body || yieldsAnotherArray id body) then false else
    let tails = blockTails id
    let bound = System.Collections.Generic.HashSet<IRId>()
    body |> iterIRExpr (fun n -> match n with IRLet (v, _, _) -> bound.Add v |> ignore | _ -> ())
    let diesHere (t: IRId) = t = id || bound.Contains t || tails.Contains t
    // the names of the block for the storage, a part or a view of it
    let bases = System.Collections.Generic.HashSet<IRId>([ id ])
    // WALKER: spine -- a view, member or field down to the name it is of; default false = "not a part of the storage", safe because the read is then judged as it was written, which only declines more
    let rec rooted (e: IRExpr) =
        match e with
        | IRVar (v, _) -> bases.Contains v
        | IRIndex (b, _, _) | IRTupleProj (b, _, _) | IRFieldAccess (b, _) -> rooted b
        | _ -> false
    let rec collect () =
        let before = bases.Count
        body |> visitTopDown (fun n ->
            (match n with
             | IRLet (v, value, _) when rooted value -> bases.Add v |> ignore
             | IRAssign (LVVar t, value) when rooted value && diesHere t -> bases.Add t |> ignore
             | _ -> ())
            true)
        if bases.Count > before then collect ()
    collect ()
    let rec copied (e: IRExpr) : IRExpr =
        e |> rewriteTopDown (fun n ->
            match n with
            | IRAssign (target, value) when (copyInPlaceAssign target value).IsSome -> ValueSome (IRLit IRLitUnit)
            // a store's target stays as written: it is no read
            | IRAssign (target, value) -> ValueSome (withAssignParts n (target, copied value))
            | IRIndex (b, idxs, _)
                when rooted b && not (typeIs (fun t -> match stripUnits t with ArrayElem _ -> true | _ -> false) n)
                     && typeIs (namesNoStorage true) n -> ValueSome (IRTuple idxs)
            | _ -> ValueNone)
    let roots = copied body :: Blade.Optimize.embeddedExtentExprs body
    let literals = System.Collections.Generic.HashSet<IRId>()
    for r in roots do
        iterIRExpr (fun n -> match n with IRLet (v, value, _) when value.IsIRArrayLit -> literals.Add v |> ignore | _ -> ()) r
    let pointerMove (n: IRExpr) =
        match n with
        | IRAssign (LVVar t as target, value) -> diesHere t && not (assignIsPlanned target value)
        | _ -> false
    let handsOver (n: IRExpr) =
        match n with
        // the storage's own name, a second name or a view of it re-pointed; or the
        // storage handed whole to another name of the block, which an owned move
        // would then free a second time (lead's review). A copy in place and a
        // full cell read are gone from these roots already (`copied`).
        | IRAssign (LVVar t, _) when bases.Contains t -> true
        | IRAssign (_, value) when rooted value -> true
        | IRAssign (LVVar _, IRVar (v, _)) when literals.Contains v -> false
        | IRAssign (LVVar _, value) -> not (typeIs (namesNoStorage false) value)
        | _ -> false
    let retains = retentionCheckerMoving Map.empty
    // (an assignment hidden in an extent, `0..{ a = x; 3 }`, is no pointer move the
    // renderers follow: it declines, loops/848)
    not (existsIRExpr (fun n -> not (pointerMove n) && handsOver n) roots.Head)
    && not (roots.Tail |> List.exists (existsIRExpr handsOver))
    && not (roots |> List.exists (kernelRepoints bases.Contains))
    && not (roots |> List.exists (retains (Set.add id tails) (Set.singleton id)))

/// Does the block point the name `id` at another array, by a whole assignment no plan
/// renders its own way?
let private isRepointed (id: IRId) (body: IRExpr) : bool =
    body :: Blade.Optimize.embeddedExtentExprs body
    |> List.exists (existsIRExpr (function IRAssign (LVVar t as target, x) -> t = id && not (assignIsPlanned target x) | _ -> false))

/// Is the let `id` of an expression block the target of admitted owned moves over arrays
/// of run-time length, which the block frees with their tables (gap G1050,
/// Scope.InlineKeeps)? Some true: its value brings a heap table the name owns (a call's);
/// Some false: the table is freed, or not, under the name its let gave it.
///   * the block's value holds no storage, and nothing the block runs hands an array it made
///     to a name outside it: an array computed from this one may read its table of lengths
///     (one a call returned, or a copy, has its own);
///   * every array moved in is a pool of the kind this one's is, made in the block.
let private blockKeepsTables (id: IRId) (value: IRExpr) (body: IRExpr) : bool option =
    let facts = (emission ()).Facts
    let donors = facts.OwnedMoveAssigns.Value |> Map.filter (fun _ t -> t = id) |> Map.toList |> List.map fst
    let holdsNone (ty: IRType) = try Blade.Optimize.holdsNoStorage ty with ex when not (Blade.Failure.mustSurface ex) -> false
    let dense (v: IRExpr) =
        match stripUnits (inferExprType v) with
        | ArrayElem at as ty -> isPlainDensePool ty && isFreeableDenseArrayType at && Blade.Optimize.holdsNoStorage at.ElemType
        | _ -> false
    let callsOwnTable (v: IRExpr) =
        match v with
        | IRApp (f, _, _) -> freshReturnOf f = FreshPool && returnsOwnTable f && (rowDestPlanOf f).IsNone
        | _ -> false
    let copies (r: IRId) (v: IRExpr) = v.IsIRVar && Set.contains r (programMutableArrayLetsCell ()).Value
    let owns =
        match value with
        | IRApp _ when callsOwnTable value -> Some true
        | IRCompute (IRApplyCombinator _) -> Some false
        | IRVar _ when copies id value -> Some false
        | _ -> None
    if donors.IsEmpty || owns.IsNone || ownedMoveStaticShape value || not (dense value)
       || facts.OwnedMoveHeld.Value.Contains id || donors |> List.exists facts.OwnedMoveLent.Value.Contains
       || not (isUnitValue body || holdsNone (inferExprType body)) then None
    else
        let roots = body :: Blade.Optimize.embeddedExtentExprs body
        let lets = System.Collections.Generic.Dictionary<IRId, IRExpr>()
        for r in roots do r |> iterIRExpr (function IRLet (l, v, _) -> lets[l] <- v | _ -> ())
        let bound = Set.add id (Set.ofSeq lets.Keys)
        let valueOf (r: IRId) = match lets.TryGetValue r with | true, v -> Some v | _ -> None
        let poolOfItsOwn (r: IRId) =
            match valueOf r with
            | Some v -> dense v && (match v with
                                    | IRApp (f, _, _) -> freshReturnOf f = FreshPool && (rowDestPlanOf f).IsNone
                                    | IRCompute (IRApplyCombinator _) | IRArrayLit _ -> true
                                    | v -> copies r v)
            | None -> false
        let handsOut (e: IRExpr) =
            match e with
            | IRAssign (target, v) when not (holdsNone (inferExprType v)) ->
                (match target, v with
                 | LVVar t, _ when bound.Contains t -> false
                 | LVVar _, IRVar (r, _) -> not (valueOf r |> Option.exists (fun made -> callsOwnTable made || copies r made))
                 | _ -> true)
            | _ -> false
        if donors |> List.forall poolOfItsOwn
           && not (roots |> List.exists (existsIRExpr handsOut))
           && not (roots |> List.exists (kernelRepoints (bound.Contains >> not)))
           && not (roots |> List.exists (retentionChecker () bound Set.empty)) then owns
        else None

/// ... as the block being rendered decided (withInlinePool).
let private keepsTables (id: IRId) : bool = (emission ()).Scope.InlineKeeps.ContainsKey (localVarName id)

/// blockReleases for a let of a block, or the let is the target of an admitted owned
/// move (ownedMoveTarget: whatever pool it holds last dies with the block). Not for
/// a literal a rebinding frees (Scope.KernelMoves), nor for a pool another array
/// takes over (the scratch-reuse plan). The block may point the name at another
/// array: the frees then go through its first wrapper (blockFrees).
let private blockFreesFirst (id: IRId) (value: IRExpr) (body: IRExpr) : bool =
    not ((kernelMoves ()).ContainsKey id)
    && not (Blade.OptimizePlans.PoolReuseTable.donors () |> Map.exists (fun reuser donor -> reuser = id || donor = id))
    && (blockReleases id body
        || (ownedMoveTarget id value && ownedMoveStaticShape value && not (isRepointed id body)
            && (isUnitValue body || (try Blade.Optimize.holdsNoStorage (inferExprType body) with ex when not (Blade.Failure.mustSurface ex) -> false)))
        || (keepsTables id && not (isRepointed id body)))

/// May the block free the storage through the NAME at its end?
let private blockFreesLet (id: IRId) (value: IRExpr) (body: IRExpr) : bool =
    not (isRepointed id body) && blockFreesFirst id value body

/// May the let of a block hand its array to the end of the function? Not one whose storage
/// a plan frees, and not in a block whose own value is an array: that one may be handed to
/// the statement around the block, which owns it. A block whose value is a function may
/// where the holder is counted: the functions that leave own it (Facts.ClosureFrames).
let private blockMayHold (id: IRId) (value: IRExpr) (body: IRExpr) : bool =
    let leavesWithoutIt (ty: IRType) =
        namesNoStorage false ty
        || ((emission ()).Scope.FramePools |> Option.exists _.Shared && (match stripUnits ty with FuncElem _ -> true | _ -> false))
    (emission ()).Scope.FramePools.IsSome
    && not ((kernelMoves ()).ContainsKey id) && not (storageIsPlanned id) && not (blockFreesFirst id value body)
    && (isUnitValue body || (try leavesWithoutIt (inferExprType body) with ex when not (Blade.Failure.mustSurface ex) -> false))

/// The frees of the storage the let `id` allocated, at the end of its block, and a
/// statement for right after the allocation ("" for most): a name the block assigns
/// a whole array to refers to another one by then, so its first wrapper is kept.
/// `frees` gives them for a name of the wrapper; None: a kind with no free here.
let private blockFrees (id: IRId) (value: IRExpr) (body: IRExpr) (frees: string -> string list option) : string * string list =
    let v = localVarName id
    if blockFreesLet id value body then
        ((if keepsTables id then $" nested_array_utilities::GivenUp {inlineGivenUp v};" else ""), frees v |> Option.defaultValue [])
    elif isRepointed id body && blockFreesFirst id value body then
        let first = $"__own{id}"
        match frees first with
        | Some lines -> ($"auto {first} = {v};", lines)
        | None -> ("", [])
    // a name the block leaves behind may still hold it: the function frees it at its end
    elif not (blockMayHold id value body) then ("", [])
    else
        match (emission ()).Scope.FramePools, heldKeyOf (inferExprType value) v with
        | Some _, Some key ->
            let lines = frees v |> Option.defaultValue [] |> List.filter (fun l -> l.Trim() <> "")
            (holdToEnd v key None lines, [])
        | _ -> ("", [])

/// blockFrees for a materialized form's allocations.
let private blockFormFrees (id: IRId) (value: IRExpr) (body: IRExpr) (allocs: MaterializedAlloc list) : string * string list =
    let v = localVarName id
    let under (name: string) (m: MaterializedAlloc) =
        match m with
        | MatPool (n, elem, rank, symm, strict, owned) when n = v -> MatPool (name, elem, rank, symm, strict, owned)
        | MatPoolSpec (n, spec, elem, rank, symm, ext, owned) when n = v -> MatPoolSpec (name, spec, elem, rank, symm, ext, owned)
        | MatRawData (n, owned) when n = v -> MatRawData (name, owned)
        | MatDomain n when n = v -> MatDomain name
        | MatRaggedPool (n, pool) when n = v -> MatRaggedPool (name, pool)
        | m -> m
    blockFrees id value body (fun name -> allMaterializedFrees (allocs |> List.map (under name)))

/// The frees of a whole array under the C++ name `name`, by the layouts a caller
/// frees; "" for any other. `table`: its shape table too.
let private wholeArrayFree (ty: IRType) (table: bool) (name: string) : string =
    match stripUnits ty with
    | ArrayElem at when isFreeableKeyedArrayType at -> $" nested_array_utilities::deallocate_sparse({name});"
    | ArrayElem at when isTwoLevelRagged at -> $" nested_array_utilities::deallocate_ragged_storage({raggedStorageArgs name});"
    | ArrayElem at when isFreeableDenseArrayType at && classifyOutputStorage ty = AllocDense && not (hasRealSymmetry (buildSymmVec ty)) ->
        $" {denseFree (elemTypeToCpp at.ElemType) (arrayRank at) name};"
        + (if table then $" delete[] {name}.extents;" else "")
    | _ -> ""

/// A dense array's plain free, marked as one (plainFreeMark): `free` where an array's block ends.
let private marked (name: string) (free: string) : string =
    if (free.StartsWith " deallocate<" || free.StartsWith " deallocate_flat<") && free.EndsWith $"({name}.data, {name}.extents);" then free + plainFreeMark name else free

/// The free of a packed pool a call of `f` returned (whole, or as the member `path`), by
/// the arguments its own allocation used; "" when those are not known.
let private packedArrayFree (f: IRExpr) (path: FreshReturnMember option) (name: string) : string =
    match returnedPackedFree f path with
    | Some (routine, args) -> $" {routine}<{args}>({name}.data, {name}.extents);"
    | None -> ""

/// The frees of a call's array bound to the C++ name `name`, when the CALLER owns
/// it; "" when it may be somebody else's. A NotFresh callee may hand back its own
/// parameter. Whether a use of `name` keeps the array is the caller's question.
/// `table`: free the shape table a run-time length brings (returnsOwnTable) too; a
/// name an owned move re-points may hold another array's table by then.
let private ownedMemberFree (mark: bool) (table: bool) (call: IRExpr) (f: IRExpr) (path: FreshReturnMember, ty: IRType) (member': string) : string =
    match ty with
    | ArrayElem at when isFreeableKeyedArrayType at -> $" nested_array_utilities::deallocate_sparse({member'});"
    | ArrayElem at when isTwoLevelRagged at -> $" nested_array_utilities::deallocate_ragged_storage({raggedStorageArgs member'});"
    | ArrayElem _ when packedOwnedType ty -> packedArrayFree f (Some path) member'
    // (`mark`: the free stands as a statement of its own, where the array's block ends, CodeGenState.plainFreeMark;
    // one a holder keeps for later is no such statement)
    | ArrayElem at -> $" {denseFree (elemTypeToCpp at.ElemType) (arrayRank at) member'};" + (if mark then plainFreeMark member' else "")
                      + (if table && returnsMemberTable call path ty then $" delete[] {member'}.extents;" else "")
    | _ -> ""

let private ownedCallFreeWith (table: bool) (call: IRExpr) (name: string) : string =
    let ty = inferExprType call
    match call, stripUnits ty with
    | IRApp _, ArrayElem at when isTwoLevelRagged at -> if ownsReturnedRagged call then wholeArrayFree ty false name else ""
    | IRApp (f, _, _), ArrayElem _ when freshReturnOf f = FreshPool && packedOwnedType ty -> packedArrayFree f None name
    | IRApp (f, _, _), ArrayElem _ when freshReturnOf f = FreshPool -> marked name (wholeArrayFree ty (table && returnsOwnTable f) name)
    // (LentOrNew: mayBeNewFrees)
    | IRApp _, ArrayElem _ -> ""
    // a choice between such calls (gap G1107): the taken arm's array, whichever it is
    | (IRIf _ | IRMatch _), ArrayElem _ when choosesReturnedRagged call -> wholeArrayFree ty false name
    | (IRIf _ | IRMatch _), ArrayElem _ when returnsFreshChoice call && packedOwnedType ty ->
        // WALKER: spine -- the calls freshCallChoice admitted; default [] = "no call", which it admits none of
        let rec frees (e: IRExpr) =
            match e with
            | IRIf (_, a, b) -> frees a @ frees b
            | IRMatch (_, cases) -> cases |> List.collect (fun c -> frees c.Body)
            | IRApp (f, _, _) -> [ packedArrayFree f None name ]
            | _ -> []
        (match List.distinct (frees call) with [ free ] -> free | _ -> "")
    | (IRIf _ | IRMatch _), ArrayElem _ when returnsFreshChoice call -> wholeArrayFree ty (table && snd (freshChoiceText (fun _ -> "") call)) name
    // the arrays a returned tuple or struct literal holds (FreshMembers: every one
    // of them proved, or none), each freed through the carrier as a function body
    // frees it (ownedReturnMembers, gap G660).
    | IRApp (f, _, _), _ ->
        (match freshReturnOf f with
         | FreshMembers members when members |> List.forall (fun (_, ty) -> match ty with ArrayElem _ -> true | _ -> false) ->
             members
             |> List.map (fun (path, ty) -> ownedMemberFree true table call f (path, ty) (returnedMemberText name path))
             |> String.concat ""
         | _ -> "")
    | _ -> ""

let private ownedCallFree (call: IRExpr) (name: string) : string = ownedCallFreeWith true call name

/// The frees under `test` of a call that may have made its array or handed an
/// argument's back (mayBeNewCall, gap G964).
let private mayBeNewFree (test: string) (call: IRExpr) (name: string) : string =
    $" if ({test}) {{{wholeArrayFree (inferExprType call) (newArrayOwnsTable call) name} }}"

/// ... and of the members of a tuple or struct that only the caller can tell from what it
/// handed in (mayBeNewMembers), read off `name`; the flags belong to the name `flags`.
let private newMemberFrees (flags: string) (name: string) (members: (LentMember * IRExpr list) list) : string =
    newMemberTests (fun _ -> "") flags members
    |> List.map (fun (m, flag, _) -> $" if ({flag}) {{{wholeArrayFree m.Type false (returnedMemberText name m.Path)} }}")
    |> String.concat ""

/// The frees of a call's array bound to `name` for one use of it: what to declare
/// right after `name`, and the frees. Nothing for an array the caller does not own.
let internal callArrayFrees (render: IRExpr -> string) (call: IRExpr) (name: string) : string * string =
    match mayBeNewCall call with
    | Some lent ->
        let flag = isNewFlag name
        ($" const bool {flag} = {newArrayTest render call lent name};", mayBeNewFree flag call name)
    | None ->
        match mayBeNewMembers call with
        | Some members ->
            let tests = newMemberTests render name members
            (tests |> List.map (fun (_, flag, test) -> $" const bool {flag} = {test};") |> String.concat "", newMemberFrees name name members)
        | None -> ("", ownedCallFree call name)

/// The array `name`, just made, handed to the open `frame_pools` with its heap table of
/// lengths where it has one (`table`); "" for a layout no free here covers.
let internal holdWholeArray (ty: IRType) (table: bool) (name: string) : string =
    match heldKeyOf ty name, wholeArrayFree ty table name with
    | Some key, free when free <> "" -> holdToEnd name key None [ free ]
    | _ -> ""

/// The arrays the call `call`, bound to the C++ name `name`, makes for its caller, each
/// handed to the open `frame_pools` (holdToEnd): the statements for right after the binding.
/// "" for a call that makes none, and where nothing holds.
let internal holdCallArrays (render: IRExpr -> string) (call: IRExpr) (name: string) : string =
    let hold (m: string) (ty: IRType) (free: string) =
        match heldKeyOf ty m with
        | Some key when free.Trim() <> "" -> holdToEnd m key None [ free ]
        | _ -> ""
    // (one that may be an argument's is held on the runs it is new)
    let held (tests: (string * string * string) list) =
        tests |> List.map (fun (flag, test, hold) -> if hold = "" then "" else $" const bool {flag} = {test}; if ({flag}) {{ {hold} }}") |> String.concat ""
    match mayBeNewCall call with
    | Some lent ->
        let ty = inferExprType call
        held [ (isNewFlag name, newArrayTest render call lent name, hold name ty (wholeArrayFree ty (newArrayOwnsTable call) name)) ]
    | None ->
    match mayBeNewMembers call with
    | Some members ->
        newMemberTests render name members
        // (a later test names an earlier flag's member, never the flag)
        |> List.map (fun (m, flag, test) ->
            let member' = returnedMemberText name m.Path
            (flag, test, hold member' m.Type (wholeArrayFree m.Type false member')))
        |> held
    | None ->
    match call with
    | IRApp (f, _, _) when (rowDestPlanOf f).IsNone ->
        (match freshReturnOf f with
         | FreshMembers members ->
             members |> List.map (fun (path, ty) -> let m = returnedMemberText name path in hold m ty (ownedMemberFree false true call f (path, ty) m)) |> String.concat " "
         | FreshPool -> hold name (inferExprType call) (ownedCallFree call name)
         | _ -> "")
    | _ -> ""

/// A value without storage read straight off a call that returns a tuple or a struct
/// of arrays the caller owns (`kept(w)[0](1)`, `mk(w).weight`, gap G972): the call,
/// and the read over a name bound to its result.
let private (|OwnedMemberRead|_|) (e: IRExpr) : (IRExpr * (IRExpr -> IRExpr)) option =
    // WALKER: spine -- the members selected on the way down to the call; default None = "read off no call", safe because the text stays as it is
    let rec off (e: IRExpr) : (IRExpr * (IRExpr -> IRExpr)) option =
        match e with
        | IRTupleProj (IRApp (IRVar _ as f, _, _) as call, i, flat) when (freshReturnOf f).IsFreshMembers || (mayBeNewMembers call).IsSome -> Some (call, fun op -> IRTupleProj (op, i, flat))
        | IRFieldAccess (IRApp (IRVar _ as f, _, _) as call, field) when (freshReturnOf f).IsFreshMembers || (mayBeNewMembers call).IsSome -> Some (call, fun op -> IRFieldAccess (op, field))
        | IRIndex (b, idxs, ident) -> off b |> Option.map (fun (call, over) -> (call, fun op -> IRIndex (over op, idxs, ident)))
        | _ -> None
    match e with
    | IRTupleProj _ | IRFieldAccess _ | IRIndex _ when namesNoStorage false (inferExprType e) ->
        off e |> Option.filter (fun (call, _) -> ownedCallFree call "" <> "" || (mayBeNewMembers call).IsSome)
    | _ -> None

/// Is `call` a call whose array the CALLER owns, a temporary nobody can name? (A
/// planned step's call may hand back the trajectory row it was given,
/// OptimizeRowDest: not one.)
let private ownsCallArray (call: IRExpr) : bool =
    match call with
    | InlineArrayCall _ ->
        (match call with
         | IRApp (f, _, _) -> (rowDestPlanOf f).IsNone
         | IRIf _ | IRMatch _ -> not (call |> existsIRExpr (function IRApp (f, _, _) -> (rowDestPlanOf f).IsSome | _ -> false))
         | _ -> false)
        && ownedCallFree call "" <> ""
    | _ -> false

/// The arrays calls make for the ARGUMENTS of a call written in an expression
/// (`total(make()) + 1.0`, gap G627; a row of one too, `row_sum(make()(1))`): per
/// argument, the call to bind and the argument read off its name. Such an array is
/// a C++ temporary no scope registers. A function body and a loop's statements
/// name theirs first (hoistFreshPoolCallArgs); what reaches this rendering is an
/// operand, an arm, or the body of a kernel rendered as one expression.
///
/// [] keeps the plain call, and the leak: when the outer call may keep an argument
/// or hand one back (its value holds storage and is no fresh pool of storage-free
/// cells), returns nothing, or writes into a planned row. Where an argument may
/// write, every one is bound, in written order (bindOwnedCallArguments, gap G712).
/// With no write among them every argument is evaluated once, on the one path the
/// call is on, and which of several failing ones is reported is not specified.
let private ownedCallArguments (call: IRExpr) : (IRExpr * (IRExpr -> IRExpr)) option list =
    let ownedArg (arg: IRExpr) =
        match arg with
        | _ when ownsCallArray arg || (mayBeNewCall arg).IsSome -> Some (arg, id)
        | IRIndex ((InlineArrayCall _ as made), idxs, ident)
                when (ownsCallArray made || (mayBeNewCall made).IsSome)
                     && not (idxs |> List.exists _.IsIRTuple)
                     && (match stripUnits (inferExprType arg) with ArrayElem _ -> true | _ -> false) ->
            Some (made, fun op -> IRIndex (op, idxs, ident))
        | _ -> None
    match call with
    | IRApp (IRVar _ as f, args, _) when args |> List.exists (function InlineArrayCall _ | IRApp _ | IRIndex ((InlineArrayCall _ | IRApp _), _, _) -> true | _ -> false) ->
        let owned = args |> List.map ownedArg
        let resultKeepsNone =
            not (isUnitValue call)
            && (Blade.Optimize.holdsNoStorage (inferExprType call)
                || (freshReturnOf f = FreshPool
                    && (match stripUnits (inferExprType call) with
                        | ArrayElem at -> namesNoStorage false at.ElemType
                        | _ -> false)))
        if owned |> List.exists Option.isSome
           && resultKeepsNone
           && (rowDestPlanOf f).IsNone
           && not (exprMayRetain call) then owned
        else []
    | _ -> []

/// `let b = f([3.0, 4.0])` as a statement (gap G646): the lift leaves the
/// argument's let INSIDE b's value. As one chain, `let t = [..]; let b = f(t)`,
/// each of the two arrays has a statement that owns it. Only a call whose array
/// the caller owns is respelled; ids are unique, and the reader puts the chain in
/// braces of its own.
[<return: Struct>]
let private (|HoistedCallLet|_|) (e: IRExpr) : IRExpr voption =
    match e with
    | IRLet (id, (IRLet _ as value), body) ->
        (match peelLetChain value with
         | (before, (IRApp _ as call)) when ownedCallFree call "" <> "" ->
             ValueSome (wrapLets before (IRLet (id, call, body)))
         | _ -> ValueNone)
    | _ -> ValueNone

/// A let of a block whose array is made by a call the let does not name (gaps G701,
/// G716): the declaration of `name`, and the frees of that array at the block's end
/// where the block owns it (blockFreesLet).
///   * a row of a call's array, `let w = f(k)(1)`: the array has a name of its own
///     beside the row's. A view of it is all the block can reach, and that is what
///     the proof asks about;
///   * an `if` between such calls: the array is the taken arm's.
/// None: any other value.
let private madeArrayLet (render: IRExpr -> string) (id: IRId) (value: IRExpr) (body: IRExpr) (name: string) : (string * string) option =
    let ty = inferExprType value
    match value, ty with
    | IRIndex ((InlineArrayCall _ as call), idxs, ident), ArrayElem _
            when ownsCallArray call && not (idxs |> List.exists _.IsIRTuple) && not (ownedMoveTarget id value) ->
        let made = name + "_made"
        let row = render (IRIndex (IRParam (made, 0, inferExprType call), idxs, ident))
        let hold =
            match heldKeyOf (inferExprType call) made with
            | Some key when blockMayHold id value body -> holdToEnd made key None ([ ownedCallFree call made ] |> List.filter ((<>) ""))
            | _ -> ""
        Some ($"auto {made} = {render call}; auto {name} = {row};{hold}", (if blockFreesLet id value body then ownedCallFree call made else ""))
    | (IRIf _ | IRMatch _), ArrayElem _ when choosesReturnedRagged value ->
        let frees = if blockFreesLet id value body then $" nested_array_utilities::deallocate_ragged_storage({raggedStorageArgs name});" else ""
        Some ($"auto {name} = {render value};", frees)
    | (IRIf _ | IRMatch _), ArrayElem at when returnsFreshChoice value && (isPlainDensePool ty || isFreeableKeyedArrayType at) ->
        let (text, ownsTable) = freshChoiceText render value
        let frees =
            if not (blockFreesLet id value body) then ""
            elif isFreeableKeyedArrayType at then $" nested_array_utilities::deallocate_sparse({name});"
            else
                let tableFree = if ownsTable && not (ownedMoveTarget id value) then $" delete[] {name}.extents;" else ""
                $" {denseFree (elemTypeToCpp at.ElemType) (arrayRank at) name};{tableFree}" |> marked name
        Some ($"auto {name} = {text};", frees)
    | _ -> None

/// The frees of what a let's value hands its block, when the block owns it and is done
/// with it at its end: a call's array (a planned step's call aside, see
/// statementOwnedLet), or the gather of a partial sparse read. "" otherwise.
/// The first part is a statement for right after the let (blockFrees).
let private valueLetFrees (render: IRExpr -> string) (id: IRId) (value: IRExpr) (body: IRExpr) : string * string =
    let value = match value with IRCompute (IRApp _ as call) -> call | _ -> value
    match mayBeNewCall value with
    | Some _ ->
        // (the flag is asked of the let's own name; the frees may go through another)
        let v = localVarName id
        let (keep, lines) = blockFrees id value body (fun name -> Some [ mayBeNewFree (isNewFlag v) value name ])
        // (held to the end of the function only on the runs it is new)
        let keep = if lines.IsEmpty && keep <> "" then $" if ({isNewFlag v}) {{ {keep} }}" else keep
        if lines.IsEmpty && keep = "" then ("", "") else (fst (callArrayFrees render value v) + keep, String.concat "" lines)
    | None ->
    match mayBeNewMembers value with
    | Some members ->
        let v = localVarName id
        let (first, lines) = blockFrees id value body (fun name -> Some [ newMemberFrees v name members ])
        // (held to the end of the function where a name of the block leaves with its value)
        let held =
            if first <> "" || not lines.IsEmpty || not (blockMayHold id value body) then []
            else
                newMemberTests render v members |> List.map (fun (m, flag, _) ->
                    let name = returnedMemberText v m.Path
                    match heldKeyOf m.Type name, wholeArrayFree m.Type false name with
                    | None, _ | _, "" -> ""
                    | Some key, free -> (match holdToEnd name key None [ free ] with "" -> "" | hold -> $" if ({flag}) {{ {hold} }}"))
        let keep = first + String.concat "" held
        if lines.IsEmpty && keep = "" then ("", "") else (fst (callArrayFrees render value v) + keep, String.concat "" lines)
    | None ->
    let freesOf (name: string) =
        match value with
        | IRApp (f, _, _) when (rowDestPlanOf f).IsNone -> ownedCallFreeWith (not (ownedMoveTarget id value)) value name
        | GatherTeardown routine -> $" nested_array_utilities::{routine}({name});"
        | _ -> ""
    // statementOwnedLet was written for a statement's let, whose body is no value:
    // in a block that has one, the value must be plain data too (lead's review)
    let plainBody =
        isUnitValue body
        || (try Blade.Optimize.holdsNoStorage (inferExprType body) with ex when not (Blade.Failure.mustSurface ex) -> false)
    let frees = freesOf (localVarName id)
    if frees = "" then ("", "")
    elif plainBody && not (keepsTables id) && not (isRepointed id body) && statementOwnedLet id value body then ("", frees)
    else
        let (keep, lines) = blockFrees id value body (fun name -> Some [ freesOf name ])
        // the arrays of a returned tuple or struct, each by itself
        let members =
            match value with
            | IRApp (f, _, _) when keep = "" && lines.IsEmpty && blockMayHold id value body ->
                (match freshReturnOf f with
                 | FreshMembers members ->
                     members |> List.map (fun (path, ty) ->
                         let m = returnedMemberText (localVarName id) path
                         match heldKeyOf ty m, wholeArrayFree ty (returnsMemberTable value path ty) m with
                         | None, _ | _, "" -> ""
                         | Some key, free -> holdToEnd m key None [ free ])
                 | _ -> [])
            | _ -> []
        (String.concat " " (keep :: members), String.concat "" lines)

/// `let a = { let t = sort(xs, k); t } in ..`, and a recursion bound in a block
/// (`let w = { let buf = ..; ..; buf }`): the storage's own let sits INSIDE a's
/// value and hands the storage out of it, so no block could free it (gaps G267,
/// G661). As one chain, `let t = sort(xs, k); let a = t in ..`, the let that
/// allocates it has the whole block for its body. The values run in the same order;
/// ids are unique. A value that holds no storage keeps its block, which frees for
/// itself.
[<return: Struct>]
let private (|ChainedLet|_|) (e: IRExpr) : IRExpr voption =
    let allocates (v: IRExpr) =
        match v with
        | IRUninit _ | IRArrayLit _ | IRRange _ | GatherTeardown _ -> true
        | IRApp _ -> ownedCallFree v "" <> ""
        | _ -> isStatementShaped v
    match e with
    | IRLet (id, (IRLet _ as value), body) when not (isUnitValue value) ->
        (match peelLetChain value with
         | (lets, tail) when lets |> List.exists (fun (_, _, v) -> allocates v)
                             && not (try Blade.Optimize.holdsNoStorage (inferExprType tail) with ex when not (Blade.Failure.mustSurface ex) -> true) ->
             ValueSome (wrapLets lets (IRLet (id, tail, body)))
         | _ -> ValueNone)
    | _ -> ValueNone

/// `a = sort(xs, k)` in a block (gap G710): the lift binds the new array INSIDE the
/// statement, `let _ = { let s = sort(xs, k); a = s } in ..`, where nothing could free
/// it: `a` names it from there on. As one chain, `let s = sort(xs, k); a = s; ..`, its
/// let has the rest of the block for its body, as `a`'s has. Not an assignment a plan
/// renders its own way.
[<return: Struct>]
let private (|AssignedLet|_|) (e: IRExpr) : IRExpr voption =
    match e with
    | IRLet (u, (IRLet _ as value), body) when isUnitValue value ->
        (match peelLetChain value with
         | (lets, (IRAssign (LVVar _ as target, (IRVar (r, _) as made)) as store))
                 when lets |> List.exists (fun (l, _, _) -> l = r) && not (assignIsPlanned target made)
                      && (match stripUnits (inferExprType made) with ArrayElem _ -> true | _ -> false) ->
             ValueSome (wrapLets lets (IRLet (u, store, body)))
         | _ -> ValueNone)
    | _ -> ValueNone

/// Render the block of the let `id`, listing it in Scope.BlockTails for the lets of
/// its own chain when the block assigns it a whole array.
let private withBlockTails (id: IRId) (value: IRExpr) (body: IRExpr) (render: unit -> string) : string =
    // WALKER: spine -- the lets of a block whose own blocks end where it ends, through the respellings the renderers make; default [] = "the chain's value", whose lets end before the block does and are not listed (their arrays stay unfreed)
    let rec chain (e: IRExpr) : IRId list =
        StackGuard.check "lets of a block" Blade.Ast.noSpan
        match e with
        | SelectBufferLet c | ChainedLet c | AssignedLet c -> chain c
        | IRLet (l, _, rest) -> l :: chain rest
        | _ -> []
    let assigned =
        not (isUnitValue value)
        && (match stripUnits (inferExprType value) with ArrayElem _ -> true | _ -> false)
        && body |> existsIRExpr (function IRAssign (LVVar t, _) -> t = id | _ -> false)
    if not assigned then render ()
    else
        let scope = (emission ()).Scope
        let saved = scope.BlockTails
        let add (tails: Map<IRId, Set<IRId>>) (l: IRId) =
            Map.add l (tails |> Map.tryFind l |> Option.defaultValue Set.empty |> Set.add id) tails
        scope.BlockTails <- chain body |> List.fold add saved
        try render ()
        finally scope.BlockTails <- saved

/// Render a let of an expression block with the dense pool it owns listed in
/// Scope.InlinePools (gap G508). Only the pool's type is read here: that the let
/// owns it, and that nothing else does, is the owned-move plan's proof.
let private withInlinePool (id: IRId) (value: IRExpr) (body: IRExpr) (render: unit -> string) : string =
    let keeps = blockKeepsTables id value body
    let ownTable = match value with IRApp (f, _, _) -> returnsOwnTable f && isPlainDensePool (inferExprType value) | _ -> false
    let owned =
        match value with
        | _ when isUnitValue value -> None
        | IRVar _ when not (Set.contains id (programMutableArrayLetsCell ()).Value) -> None
        | IRApp (f, _, _) when freshReturnOf f <> FreshPool -> None
        | IRVar _ | IRApp _ | IRCompute _ | IRArrayLit _ ->
            (match stripUnits (inferExprType value) with
             | ArrayElem at when isFreeableDenseArrayType at && (ownedMoveStaticShape value || ownTable || keeps.IsSome) && Blade.Optimize.holdsNoStorage at.ElemType ->
                 Some $"typename promote<{elemTypeToCpp at.ElemType}, {arrayRank at}>::type, nullptr"
             | _ -> None)
        | _ -> None
    let keyed =
        match value, stripUnits (inferExprType value) with
        | IRApp (f, _, _), ArrayElem at ->
            freshReturnOf f = FreshPool && isFreeableKeyedArrayType at
        | IRVar _, ArrayElem at ->
            Set.contains id (programMutableArrayLetsCell ()).Value && isFreeableKeyedArrayType at
        | _ -> false
    if keyed then
        let scope = (emission ()).Scope
        let saved = scope.InlineSparsePools
        scope.InlineSparsePools <- Set.add (localVarName id) saved
        try render ()
        finally scope.InlineSparsePools <- saved
    else
    match owned with
    | None -> render ()
    | Some args ->
        let scope = (emission ()).Scope
        let saved = (scope.InlinePools, scope.InlineTables)
        let savedKeeps = scope.InlineKeeps
        keeps |> Option.iter (fun owns -> scope.InlineKeeps <- Map.add (localVarName id) owns savedKeeps)
        scope.InlinePools <- Map.add (localVarName id) args scope.InlinePools
        if ownTable then scope.InlineTables <- Set.add (localVarName id) scope.InlineTables
        try render ()
        finally
            scope.InlinePools <- fst saved
            scope.InlineTables <- snd saved
            scope.InlineKeeps <- savedKeeps

/// Render what follows a let of an expression block whose value was built in place, with
/// its pool listed (Scope.InlinePools) where its lengths are the run's and their table is
/// on the heap and its own (`owned`): an assignment may then hand it over (gap G1050).
let private withBuiltPool (id: IRId) (value: IRExpr) (owned: bool) (render: unit -> string) : string =
    match value, stripUnits (inferExprType value) with
    | (IRCompute (IRApplyCombinator _) | IRVar _), (ArrayElem at as ty)
            when owned && not (ownedMoveStaticShape value) && isPlainDensePool ty && isFreeableDenseArrayType at && Blade.Optimize.holdsNoStorage at.ElemType ->
        let scope = (emission ()).Scope
        let saved = (scope.InlinePools, scope.InlineTables)
        scope.InlinePools <- Map.add (localVarName id) $"typename promote<{elemTypeToCpp at.ElemType}, {arrayRank at}>::type, nullptr" scope.InlinePools
        scope.InlineTables <- Set.add (localVarName id) scope.InlineTables
        try render ()
        finally
            scope.InlinePools <- fst saved
            scope.InlineTables <- snd saved
    | _ -> render ()

/// Did a form allocate one pool, and a heap table of lengths with it?
let private bringsHeapTable (allocs: MaterializedAlloc list) : bool =
    match allocs with
    | [ MatPool (_, _, _, "nullptr", None, Some _) ] | [ MatPoolSpec (_, AllocDense, _, _, "nullptr", _, Some _) ] -> true
    | _ -> false

/// A tuple member's text, of the C++ type the tuple's own type gives it. An
/// Int64 value is `long long` once a literal is in it (`x + 1LL`), and int64_t is
/// `long` on LP64 Linux, so `c ? make_tuple(x) : make_tuple(0LL)` had two tuple
/// types there. A plain name is declared at its type already.
let private tupleMemberText (e: IRExpr) (s: string) : string =
    let isName = s |> Seq.forall (fun c -> System.Char.IsAsciiLetterOrDigit c || c = '_')
    match e with
    | IRVar _ | IRParam _ when isName -> s
    | _ when scalarElemOf (inferExprType e) = Some ETInt64 -> $"int64_t({s})"
    | _ -> s

/// A pool of the storage class of `ty` (dense, packed, strict, per group): its
/// class, its symmetry mask, the text that allocates it over `extentsName`, and
/// the text of its cell count.
let poolLike (varName: string) (elemTypeStr: string) (rank: int) (extentsName: string) (ty: IRType) : AllocSpec * string * string * string =
    let spec = classifyOutputStorage ty
    let symmArg =
        match spec with
        | AllocPerGroupStrict _ ->
            // Compact-grouped SYMM (antisym grouped like symmetric) so it
            // aligns with the STRICT mask emitAllocRhs hoists.
            let (sVec, _) = buildSymmVecWithStrict ty
            if hasRealSymmetry sVec then hoistSymmDecl ($"{varName}_symm") sVec
            else "nullptr"
        | _ ->
            let symmVec = buildSymmVec ty
            if hasRealSymmetry symmVec then hoistSymmDecl ($"{varName}_symm") symmVec
            else "nullptr"
    let allocRhs =
        match emitAllocRhs spec elemTypeStr rank symmArg extentsName with
        | Ok rhs -> rhs
        | Error msg -> recordCodegenRefusal msg; $"{{ nullptr, {extentsName} }};\n#error \"{msg}\""
    // Element count: count_antisym for antisym storage, count_leaves
    // (with the SYMM mask) otherwise. Matches the allocator's traversal.
    let countExpr =
        match spec with
        | AllocAntisymmetric ->
            // Strict storage: all-ones mask + DIAGONALS=false, same as the
            // unified allocate path.
            let allOnes = List.replicate rank 1
            let cMask = hoistSymmDecl ($"{extentsName}_anti") allOnes
            $"count_leaves<typename promote<{elemTypeStr}, {rank}>::type, {cMask}, false>({extentsName})"
        | AllocPerGroupStrict strictVec ->
            // Mixed strictness: count via the per-group-strict recurrence
            // using the same SYMM + STRICT masks the allocator used.
            let cStrict = hoistSymmDecl ($"{extentsName}_cstrict") strictVec
            $"count_leaves_strict<typename promote<{elemTypeStr}, {rank}>::type, {symmArg}, {cStrict}>({extentsName})"
        | _ ->
            // Symmetric/Hermitian/dense: DIAGONALS defaults true, DEPTH defaults 0.
            $"count_leaves<typename promote<{elemTypeStr}, {rank}>::type, {symmArg}>({extentsName})"
    (spec, symmArg, allocRhs, countExpr)

/// LEFT-TO-RIGHT COMPONENTS (gap G300, formalism 10.2: a tuple evaluates its
/// members at construction, left to right). `std::make_tuple(a, b)`,
/// `std::complex<T>(re, im)` and `std::fma(a, b, c)` are function calls, whose
/// argument order C++ leaves unspecified (g++ evaluates right to left), so a
/// returned `(reduce(x, (+), { x(0) = ..; .. }), reduce(x, (+)))` read the
/// second component before the first one's write. A component that is not an
/// atom (`orderFreeComponent`: no call, block or assignment, and nothing in it
/// that may abort -- literals, names, arithmetic, nested tuples of those) is evaluated into an ordered temporary first, all components in
/// written order, when two or more components are not literals; a tuple of
/// atoms keeps its one-call spelling.
let rec private orderFreeComponent (e: IRExpr) : bool =
    match e with
    // a call may write (a `mut` argument, a captured `let mut`), a let chain
    // is a block's statements: never order-free
    | IRApp _ | IRAppAt _ | IRAssignAt _ | IRLet _ | IRSequence _ -> false
    // an integer cast of an integer / Bool operand cannot fail (BL8014 is a
    // float operand's): irNodeMayAbort judges the node without its type
    | IRUnaryOp (IRCast ((ETInt64 | ETInt32 | ETNat32 | ETNat64), _), x)
        when (match scalarElemOf (inferExprType x) with Some (ETInt64 | ETInt32 | ETNat32 | ETNat64 | ETBool) -> true | _ -> false) ->
        orderFreeComponent x
    // anything else is order-free when neither it nor a child may abort
    // (IR.irNodeMayAbort: a checked subscript, an integer division, a float
    // -> int cast, a fold ...): two such components fail in written order
    | ExprShape (children, _) -> not (irNodeMayAbort e) && List.forall orderFreeComponent children

let private componentsNeedOrder (parts: IRExpr list) : bool =
    (parts |> List.filter (function IRLit _ -> false | _ -> true) |> List.length) >= 2
    && not (parts |> List.forall orderFreeComponent)

/// Render `call(c0, .., cn)` with the components evaluated left to right: an
/// IIFE binding each rendered component to an ordered temporary when
/// componentsNeedOrder, the plain call otherwise.
let private renderOrderedCall (parts: IRExpr list) (rendered: string list) (call: string list -> string) : string =
    if not (componentsNeedOrder parts) then call rendered
    else
        let tmps = rendered |> List.mapi (fun i _ -> $"__ord{i}")
        let decls = List.map2 (fun t r -> $"auto {t} = {r};") tmps rendered |> String.concat " "
        $"([&]() {{ {decls} return {call tmps}; }}())"

/// WRITE ORDER (decision 6, R1 (e); survey S1-W1): a serial write is ordered
/// against every read and write of its storage, so the components of a call
/// (`f(bump(cnt), cnt(0))`) and the operands of a binary operator
/// (`bump(cnt) * 10 + cnt(0)`) that WRITE are evaluated in written order
/// against the others. C++17 leaves both unsequenced (g++ evaluates call
/// arguments right to left): `1 + f(bump(cnt), cnt(0))` read cnt(0) before
/// the write. Which component's FAILURE comes first is not contract (R2), so
/// only a write orders: the components that may write are judged by the shared
/// write analysis (CodeGenExprSupport.exprMayWrite, transitive through every
/// callable a component names), and when one does and another component is
/// not inert, every non-inert component up to the LAST writer is bound to an
/// ordered temporary (`__ord<i>`, an IIFE), in written order; the components
/// after it -- which write nothing -- stay in place, evaluated after every
/// temporary. The last writer itself stays in place when nothing non-inert
/// follows it. A literal and a function-typed name that nothing rebinds
/// (isUnreboundName) are inert: reading one observes nothing a write can
/// change (and a generic function's name has no `auto` type). A rebindable
/// function-typed `let mut` is read where it is written (LEAD.md L10).
/// No component that may write: the indices are empty and the call keeps its
/// one-expression spelling.
let private isUnreboundName (e: IRExpr) : bool =
    match e with
    | IRParam _ -> true
    | IRVar (id, _) -> not ((reboundVarIdsCell ()).Value.Contains id)
    | _ -> false

let private writeOrderLive (parts: IRExpr list) : (int * IRExpr) list =
    let isFn (t: IRType) = match stripUnits t with FuncElem _ -> true | _ -> false
    let inert (e: IRExpr) =
        match e with
        | IRLit _ -> true
        | IRVar (_, t) -> isFn t && isUnreboundName e
        | IRParam (_, _, t) -> isFn t
        | _ -> false
    parts |> List.indexed |> List.filter (fun (_, p) -> not (inert p))

/// Every non-inert component up to AND INCLUDING the last one that may write
/// (empty when none may): the binds of a rendering that may skip a component
/// after its own temporaries (the compact read's zero-set early return).
let private writeBindsThroughLast (live: (int * IRExpr) list) : Set<int> =
    // the last writer, judged from the right: the first answer ends the scan
    match live |> List.rev |> List.tryFind (fun (_, p) -> exprMayWrite p) with
    | None -> Set.empty
    | Some (last, _) -> live |> List.filter (fun (i, _) -> i <= last) |> List.map fst |> Set.ofList

let private writeOrderedBinds (parts: IRExpr list) : Set<int> =
    let live = writeOrderLive parts
    if live.Length < 2 then Set.empty
    else
        let through = writeBindsThroughLast live
        if through.IsEmpty then Set.empty
        else
            let last = Set.maxElement through
            if last = fst (List.last live) then Set.remove last through else through

/// Render `assemble(c0, .., cn)` with the components `binds` names
/// (writeOrderedBinds) evaluated first, in written order, into `__ord<i>`
/// temporaries of an IIFE; the plain assembly when `binds` is empty.
let private renderWriteOrdered (binds: Set<int>) (rendered: string list) (assemble: string list -> string) : string =
    if binds.IsEmpty then assemble rendered
    else
        let decls =
            rendered
            |> List.mapi (fun i r -> if binds.Contains i then Some $"auto __ord{i} = {r};" else None)
            |> List.choose id
            |> String.concat " "
        let parts = rendered |> List.mapi (fun i r -> if binds.Contains i then $"__ord{i}" else r)
        $"([&]() {{ {decls} return {assemble parts}; }}())"

/// The sign transform of an antisymmetric group's cell read or write. Reading the pair the other way round negates
/// the cell, so the table's cells need a negative: text and structs have none (gap G502).
let private negateOnSwap (elem: IRType) : string =
    let rec without (t: IRType) =
        match IR.stripUnits t with
        | IRTScalar ETString -> Some "text"
        | IRTNamed n -> Some $"the struct `{n}`"
        | IRTTuple ts -> ts |> List.tryPick without
        | _ -> None
    match without elem with
    | Some what ->
        Blade.Failure.unsupported $"an antisymmetric table (AntisymIdx, or `where anticomm`) whose cells hold {what}: reading the pair the other way round negates the cell, and {what} has no negative -- use symmetric storage (SymIdx, `where comm`) or a dense table"
    | None -> "nested_array_utilities::ReadTransform::NegateOnSwap"

/// Is this value a statement or plain data: nothing in it can name an array?
let private isPlainValue (e: IRExpr) : bool =
    isUnitValue e
    || (not (Blade.IRLift.isArrayStage e) && not (Blade.IRLift.isDeferredValueForm e)
        && (try namesNoStorage false (inferExprType e) with ex when not (Blade.Failure.mustSurface ex) -> false))

/// Render with a `frame_pools` of the expression's own open, in a block around the text when
/// something in it is held there: the arrays are freed when the expression is done, in a
/// loop at each cell. `chain`: the lets of the block, which open none again.
let private withOwnHolder (chain: Set<IRId>) (isStatement: bool) (render: unit -> string) : string =
    let scope = (emission ()).Scope
    let outer = scope.FramePools
    let pools : FramePools option = Some { AnyShape = true; HandsUp = false; Shared = false; Holder = OtherHolder; Chain = chain; BodyOpen = true; Held = Set.empty; Reports = [] }
    scope.FramePools <- pools
    let text = try render () finally scope.FramePools <- outer
    settleFramePools pools
    if not (containsIdentToken text "__fr_pools") then text
    else
        let value = if isStatement then text else $"return {text}"
        $$"""([&]() { nested_array_utilities::frame_pools __fr_held; auto* const __fr_pools = &__fr_held; {{value}}; }())"""

/// Does a call that hands up what it returns (Facts.HandsUp) stand in `e`, a value that names
/// no array, with nothing between the two that is such a value itself? `e` is then the
/// smallest expression the arrays of the call cannot outlive.
let private endsHandUps (e: IRExpr) : bool =
    if (emission ()).Facts.HandsUp.Value.IsEmpty || e.IsIRLet || not (isPlainValue e) then false
    else
        // (the parts of `e` that may hold an array; a plain part answers for itself)
        let rec inside (x: IRExpr) =
            StackGuard.check "C++ generation" Blade.Ast.noSpan
            let (ExprShape (parts, _)) = x
            parts |> List.exists (fun p -> isHandUpCall p || (not (isPlainValue p) && inside p))
        inside e && blockKeepsNothing e

/// Convert IRExpr to C++ expression string
let rec exprToCppCore (subst: SubstMap) (names: Map<IRId, string>) (expr: IRExpr) : string =
    if endsHandUps expr && not (inCudaDeviceDialect ()) then withOwnHolder Set.empty (isUnitValue expr) (fun () -> exprToCppNode subst names expr)
    else exprToCppNode subst names expr

/// exprToCppCore, once the arrays its calls hand up have somewhere to go.
and private exprToCppNode (subst: SubstMap) (names: Map<IRId, string>) (expr: IRExpr) : string =
    // TAILCALLS-OFF: grows with the depth of the IR expression; guarded by StackGuard (no span in IR).
    StackGuard.check "C++ generation" Blade.Ast.noSpan
    match expr with
    | IRLit lit -> litToCpp lit
    // INLINE PARTIAL SPARSE READS under any SCALAR-valued consumer (N7).
    // `reduce`, `prodsum` and `extents` bound theirs since September; every
    // other position -- `contains(F((i, _)), v)` (whose loop spells the operand
    // in its bound AND its body), a subscript `F((i, _))(0)`, a call argument
    // `g(F((i, _)))`, a top-level expression -- still allocated a gather per
    // access and freed none. The consumer is the gather's immediate parent, so
    // binding there keeps every coordinate's binder in scope and moves no
    // evaluation across a conditional. A scalar result cannot be a view into
    // the gather, so the free cannot dangle; array-valued consumers keep their
    // own handling (a `let` registers the scope-exit free).
    // A SUBSCRIPTED all-literal rank-1 table (`[100, 200, 300](p)`): the key
    // table an integer EnumIdx observation reads (Zonk.posToKey, F5), or a
    // user's inline lookup: a constant table read in O(1) -- an inline array
    // literal has no expression rendering otherwise (BL7001), and a lift
    // would allocate it per evaluation. A table of TEXT is the label table of a
    // string EnumIdx (Zonk.labelRead).
    | IRIndex (IRArrayLit (elems, at), [ p ], _)
        when at.IndexTypes.Length = 1 && not elems.IsEmpty
             && (match stripUnits at.ElemType with
                 | IRTScalar (ETInt64 | ETInt32 | ETNat32 | ETNat64 | ETFloat64 | ETFloat32) ->
                     elems |> List.forall (function IRLit (IRLitInt _) | IRLit (IRLitFloat _) -> true | _ -> false)
                 | IRTScalar ETString | IRTIdxTagged (IRTScalar ETString, _) ->
                     elems |> List.forall (function IRLit (IRLitString _) -> true | _ -> false)
                 | _ -> false) ->
        renderLiteralTableRead subst names elems at p
    | ExprShape (children, rebuild)
        when children |> List.exists (function GatherTeardown _ -> true | _ -> false)
             && (match expr with IRProdSum _ -> false | _ -> true)
             && (match stripUnits (inferExprType expr) with
                 | IRTScalar _ | IRTIdxTagged _ -> true
                 | _ -> false) ->
        bindInlineGathers subst names (exprMayRetain expr) children (fun cs -> exprToCppCore subst names (rebuild cs))
    | IRVar (id, _) ->
        renderVarExpr subst names expr id
    | IRParam (name, _, _) -> ctorCppName name
    | IRHaloUnhash (w, off) ->
        // halo window read over a masked domain: coordinate of the present
        // cell at (center + off). The window param is a pointer into the
        // compound index's contiguous rank_to_tuple table at the center
        // (genElementBindingNew's compound-halo arm), so a signed subscript
        // IS the ordinal step -- self-contained in lifted kernel functions.
        // No int64 cast: the coordinate is size_t -- the Array wrapper's exact
        // operator[] type; a cast would make the wrapper-vs-raw-pointer
        // subscript overloads ambiguous.
        let wS = exprToCppCore subst names w
        $"{wS}[({(int64LiteralToCpp (int64 off))})][0]"
    | IRBinOp (_, op, l, r, loc) ->
        renderBinOpExpr subst names op l r loc
    | IRUnaryOp (IRConj, e) ->
        // conj is std::conj/thrust::conj on complex operands; the identity on
        // reals (mathematically conj(x)=x for real x, and std::conj(double)
        // would wrongly promote to std::complex<double>, so emit the operand
        // bare).
        let inner = exprToCppCore subst names e
        if isComplexType (inferExprType e) then $"""{(complexFnName "conj")}({inner})"""
        else inner
    // Does an ARRAY hold a NaN (NanPoison.scanned, behind a gram, a solve, ...): a
    // search of its pool.
    | IRUnaryOp (IRIsNan, e) when (match stripUnits (inferExprType e) with ArrayElem _ -> true | _ -> false) ->
        let ty = stripUnits (inferExprType e)
        let name = match e with IRVar (id, _) -> $"__nscan{id}" | IRTupleProj (IRVar (id, _), i, _) -> $"__nscan{id}_{i}" | _ -> "__nscan"
        (match ty with
         | ArrayElem at ->
             let (_, _, _, count) = poolLike name (elemTypeToCpp at.ElemType) (at.IndexTypes |> List.sumBy _.Rank) $"{name}_extents" ty
             $"([&]() {{ const auto& {name} = {exprToCppCore subst names e}; const size_t* {name}_extents = {name}.extents; "
             + $"return blade_quiet::holds_nan(nested_array_utilities::pool_base({name}.data), {count}) != 0; }}())"
         | _ -> Blade.Failure.unreachable "C++ generator (isnan)" "an array type that is none")
    | IRUnaryOp (op, e) ->
        // A cast the nest renderer spells itself (reference equality, see
        // SubstMap): `Float64(i)` of a loop counter proved to fit an Int32
        // (CodeGenLoopNest.counterCastSubst).
        (match trySubst subst expr with
         | Some spelled -> spelled
         | None ->
            match op with
            | IRMath name when Knobs.nanPoisonMode () = Knobs.NanTrace && not (inCudaDeviceDialect ()) && Blade.NanPoison.mathMakesNan expr ->
                let applied = renderUnaryOpTyped op (inferExprType e) "__na"
                $"([&]() {{ const auto __na = {exprToCppCore subst names e}; return blade_rt::nan_traced({applied}, __na, \"{mathBaseName name}\"); }}())"
            | _ -> renderUnaryOpTyped op (inferExprType e) (exprToCppCore subst names e))
    | (IRIf _ | IRMatch _) when (settledChoiceTables (fun _ -> "") expr).IsSome ->
        (settledChoiceTables (exprToCppCore subst names) expr).Value
    | IRIf (cond, thenBr, elseBr) ->
        let arms = [ thenBr; elseBr ]
        $"({(exprToCppCore subst names cond)} ? {(functionArm arms (exprToCppArm subst names thenBr))} : {(functionArm arms (exprToCppArm subst names elseBr))})"
    | IRTuple exprs ->
        renderOrderedCall exprs (exprs |> List.map (exprToCppCore subst names))
            (fun parts -> $"""std::make_tuple({(List.map2 tupleMemberText exprs parts |> String.concat ", ")})""")
    | IRFma (a, b, c) ->
        // std::fma is correctly rounded on every libm Blade links (and a
        // single vfmadd on any -march with FMA), so it is bit-identical to
        // the interpreter's Math.FusedMultiplyAdd under any -ffp-contract --
        // contraction only ever fuses SEPARATE nodes, never unfuses this one.
        renderOrderedCall [ a; b; c ] ([ a; b; c ] |> List.map (exprToCppCore subst names))
            (fun ps -> $"std::fma({ps[0]}, {ps[1]}, {ps[2]})")
    | IRRandAt (kind, args, weights) ->
        // WRITE ORDER (writeOrderedBinds): the arguments and the weights are
        // arguments of one call.
        let weightParts = weights |> Option.map fst |> Option.toList
        let rendered = (args @ weightParts) |> List.map (exprToCppCore subst names)
        renderWriteOrdered (writeOrderedBinds (args @ weightParts)) rendered (fun ps ->
            renderRandAt kind (List.take args.Length ps)
                         (weights |> Option.map (fun (_, n) -> (List.last ps, n))))
    | IRComplex (re, im) ->
        // Determine width from the component type. checkExpr enforces
        // that Complex128 components are Float64 and Complex64 are
        // Float32, so we inspect either component (they match) and pick
        // the corresponding C++ template instantiation.
        let cppType =
            match scalarElemOf (inferExprType re) with
            | Some ETFloat32 -> complexCppTypeName ETComplex64
            | _ -> complexCppTypeName ETComplex128  // Float64 default
        renderOrderedCall [ re; im ] ([ re; im ] |> List.map (exprToCppCore subst names))
            (fun ps -> $"{cppType}({ps[0]}, {ps[1]})")
    | OwnedMemberRead (call, readOf) ->
        bindInlineArrayCall subst names (exprMayRetain expr) call (fun op -> exprToCppCore subst names (readOf op))
    | IRTupleProj _ when (flatTupleProjection expr).IsSome ->
        renderFlatTupleProj subst names expr
    | IRTupleProj (e, i, isFlat) ->
        renderTupleProjExpr subst names e i isFlat
    | IRFieldAccess (obj, field) ->
        $"{(exprToCppCore subst names obj)}.{(fieldCppName field)}"
    | IRStructLit (typeName, fields) ->
        // Positional: C++17 has no designated initializers. Every struct
        // literal's fields are in DECLARATION order (the checker and the static
        // evaluator order them), and a misplaced one of the same type would be a
        // silent wrong value, so the order is checked where the declaration is known.
        (match IR.tryLookupStructFieldsByName typeName with
         | Some decl when List.map fst decl <> List.map fst fields ->
             Blade.Failure.internalError "C++ generator" $"a literal of struct '{typeName}' whose fields are not in declaration order"
         | _ -> ())
        let fieldInits = fields |> List.map (fun (_, e) -> exprToCppCore subst names e) |> String.concat ", "
        $$"""{{(typeCppName typeName)}} { {{fieldInits}} }"""
    // PM44 (keyed-cell projection): a literal keyed read of a projected
    // `.read` renders as the cell its sweep retained.
    | IndexOfNamed (aid, _, [ IRLit (IRLitInt k) ], _) when (Blade.Optimize.KeyedProjectionTable.tryCell aid k).IsSome ->
        (Blade.Optimize.KeyedProjectionTable.tryCell aid k).Value
    | IRIndex ((InlineArrayCall _ as arr), indices, _)
            when (match inferExprType arr with ArrayElem at -> isFreeableKeyedArrayType at | _ -> false)
                 && Blade.Optimize.holdsNoStorage (inferExprType expr) ->
        // Scalar keyed reads bind the returned wrapper once and release both
        // allocations only after the read. Views/carriers keep the old path.
        bindInlineArrayCall subst names (exprMayRetain expr) arr (fun op -> renderIndexExpr subst names op indices)
    | OwnedRaggedCellRead (call, readOf) ->
        // the ragged twin (gap G627): the cell is copied out, then the pool and
        // the row table go
        bindInlineArrayCall subst names (exprMayRetain expr) call (fun op -> exprToCppCore subst names (readOf op))
    | IRIndex (arr, indices, _) ->
        // Carousel substitution (reference equality, see SubstMap): a dense
        // halo window read hoisted to a rotating local renders as that local.
        (match trySubst subst expr with
         | Some local -> local
         // a cell read straight off a call whose array is this expression's to free
         // (`raised(w)(1)`, gap G972): the cell is copied out, then the array goes
         | None when (ownsCallArray arr || (mayBeNewCall arr).IsSome) && namesNoStorage false (inferExprType expr) ->
            bindInlineArrayCall subst names (exprMayRetain expr) arr (fun op -> renderIndexExpr subst names op indices)
         | None -> renderIndexExpr subst names arr indices)
    | IRApp (func, args, _) ->
        (match ownedCallArguments expr with
         | [] -> renderAppExpr subst names func args
         // (a rebindable callee is read before an argument that may write)
         | _ when not (isUnreboundName func) && args |> List.exists exprMayWrite -> renderAppExpr subst names func args
         | owned -> bindOwnedCallArguments subst names func args owned)
    | IRBeginPoolScope _ | IRReleasePools _ ->
        exprError "inline lifetime event requires a statement renderer (retained inline must be declined)"
    | SelectBufferLet chain | ChainedLet chain | AssignedLet chain -> exprToCppCore subst names chain
    | IRLet (id, value, body) ->
        renderLetExpr subst names id value body
    | IRMethodFor _ -> exprError "loop object used as value"
    | IRObjectFor _ -> exprError "loop object used as value"
    | IRApplyCombinator _ | IRComposeApply _ ->
        exprError "unevaluated computation used as value - use |> compute"
    | IRReduceCompute _ ->
        // Statement-shaped (declares accumulators + a loop nest); no IIFE
        // form yet. Reached only if a fused reduce lands in expression
        // position -- bind it to a `let` first.
        exprError "reduce over a deferred computation must be bound to a let (expression position is not supported yet)"
    | IRCompute inner -> 
        // compute forces evaluation of a lazy computation
        match inner with
        | IRApplyCombinator info -> genApplyCombinatorExpr subst names info
        | _ -> exprToCppCore subst names inner  // For non-combinator compute, just evaluate
    | IRPure e -> exprToCppCore subst names e     // pure wraps value
    | IRRank arr -> 
        // Rank is known statically from the type
        let rank = match inferExprType arr with
                   | ArrayElem at -> arrayRank at
                   | _ -> 0
        int64LiteralToCpp (int64 rank)
    | IRExtent (arr, dim) ->
        renderExtentExpr subst names arr dim
    | IRReduce (arrExpr, kernelExpr, initExpr) ->
        renderReduceExpr subst names arrExpr kernelExpr initExpr
    | IRProdSum args ->
        renderProdSumExpr subst names args
    | IRDisplayEmit (head, quoted, dataExpr, metaTail, None) ->
        // One display-frame line on stdout (docs/display-frames.md), answering
        // bool. The head / quoting flag / meta tail are elaboration-time
        // constants; only the payload is computed here. The helper is
        // Blade.Display.Frame.cppRuntime's MIRROR of Frame.emit -- keep the
        // two in step or the differential gate says so.
        sprintf "blade_display::emit(%s, %s, %s, %s, %s)"
            (escapeStringLit head)
            (if quoted then "true" else "false")
            (exprToCppCore subst names dataExpr)
            (escapeStringLit metaTail)
            (escapeStringLit Blade.Display.Frame.SessionTag)
    | IRDisplayEmit (head, quoted, dataExpr, metaTail, Some idExpr) ->
        // display.emit_id: same line, with the runtime id where the
        // `<tag><ordinal>` goes. No session tag argument -- the id IS the
        // identity -- and the helper leaves the ordinal counter alone, exactly
        // as Frame.emitId does. There is no sink in this lane and none is
        // needed: a compiled program's frames already reach stdout as it runs.
        // WRITE ORDER (writeOrderedBinds): the payload and the id are
        // arguments of one call.
        let rendered = [ dataExpr; idExpr ] |> List.map (exprToCppCore subst names)
        renderWriteOrdered (writeOrderedBinds [ dataExpr; idExpr ]) rendered (fun ps ->
            sprintf "blade_display::emit_id(%s, %s, %s, %s, %s)"
                (escapeStringLit head)
                (if quoted then "true" else "false")
                (ps[0])
                (escapeStringLit metaTail)
                (ps[1]))
    | IRDisplayJson (rank, dataExpr, Some maskExpr) ->
        // The masked form, spelled out here and not in the display preamble, so
        // that a program without one keeps its text. A cell where the mask is
        // false is `null`.
        // (`shown` and `kept`: a cell of the data and of the mask, subscripts included)
        let cell shown kept = $"if ({kept}) blade_display::jsonval(__jo, {shown}); else __jo << \"null\";"
        let row len shown kept = $"__jo << '['; for (size_t __j = 0; __j < {len}; ++__j) {{ if (__j) __jo << ','; {cell shown kept} }} __jo << ']';"
        let differ = List.init rank (fun d -> $"__ja.extents[{d}] != __jm.extents[{d}]") |> String.concat " || "
        let body =
            if rank = 1 then row "__ja.extents[0]" "__ja[__j]" "__jm[__j]"
            else $"""__jo << '['; for (size_t __i = 0; __i < __ja.extents[0]; ++__i) {{ if (__i) __jo << ','; {row "__ja.extents[1]" "__ja[__i][__j]" "__jm[__i][__j]"} }} __jo << ']';"""
        let rendered = [ dataExpr; maskExpr ] |> List.map (exprToCppCore subst names)
        renderWriteOrdered (writeOrderedBinds [ dataExpr; maskExpr ]) rendered (fun ps ->
            $"([&]() {{ const auto& __ja = {ps[0]}; const auto& __jm = {ps[1]}; "
            + $"if ({differ}) blade_rt::panic(\"BL8011\", \"co-iteration extent mismatch\", {declPanicArgs ()}); "
            + $"std::ostringstream __jo; {body} return __jo.str(); }}())")
    | IRDisplayJson (rank, dataExpr, None) ->
        // JSON text of a rank-1/rank-2 numeric array. The helper renders each
        // float at its shortest round-trip digits (blade_display::jsonfloat),
        // and the interpreter's CppFormat.formatFloatShortest mirror gives
        // byte parity.
        $"blade_display::json{rank}({(exprToCppCore subst names dataExpr)})"
    | IRDisplayNum dataExpr ->
        $"blade_display::jsonnum({(exprToCppCore subst names dataExpr)})"
    | IRDisplayStr dataExpr ->
        // A user string as a quoted, escaped JSON string. Shares the frame
        // escape table with the quoted-payload path (Frame.jsonString).
        $"blade_display::jsonstr({(exprToCppCore subst names dataExpr)})"
    | IRContains (arrExpr, valueExpr) ->
        renderContainsExpr subst names arrExpr valueExpr

    | IRArity (Some n, _) -> string n
    | IRArity (None, paramName) -> 
        // Arity of poly pack - use tuple_size on the named parameter
        $"std::tuple_size_v<std::decay_t<decltype({paramName})>>"
    | IRBind (comp, cont) ->
        // Monadic bind - comp >>= cont
        $"{(exprToCppCore subst names cont)}({(exprToCppCore subst names comp)})"
    | IRReynolds _ ->
        // Reynolds operator wraps kernel
        exprError "reynolds wrapper in expression position"
    | IRZip arrs ->
        // In expression context (e.g. inside a kernel body), zip produces a
        // tuple; its operands are arguments of one call (writeOrderedBinds)
        renderWriteOrdered (writeOrderedBinds arrs) (arrs |> List.map (exprToCppCore subst names))
            (fun ps -> $"""std::make_tuple({(ps |> String.concat ", ")})""")
    | IRStack _ ->
        // Statement-shaped (declares a pool + copy nests, like transpose).
        // Reached only when a stack lands in a bare expression position.
        exprError "stack(...) must be bound to a let before it is used in an expression"
    | IRJoin _ ->
        exprError "join(...) must be bound to a let before it is used in an expression"
    | IRSubset _ ->
        exprError "subset(...) must be bound to a let before it is used in an expression"
    | IRCurry (arr, idx, _) ->
        $"{(exprToCppCore subst names arr)}[{(exprToCppCore subst names idx)}]"
    | IRTupleCons (head, tail) ->
        renderOrderedCall [ head; tail ] ([ head; tail ] |> List.map (exprToCppCore subst names))
            (fun ps -> $"std::tuple_cat(std::make_tuple({(tupleMemberText head (ps[0]))}), {ps[1]})")
    | IRTupleDecons tuple ->
        exprToCppCore subst names tuple  // Decons is handled by projection
    | IRMatch (scrutinee, cases) ->
        renderMatchExpr subst names scrutinee cases
    | IRNth -> exprError "nth keyword not supported in expression position"
    // After resolveTypedZerosModule every zero that HAS a value is already that
    // value (a scalar literal, "", or a struct / tuple / array composite --
    // IR.zeroValueOf); what still arrives here has none (a sum type, or a
    // composite with a part that has none: zeroHasNoValueMessage). The
    // interpreter's IRZero arm makes the same three-way decision, so the lanes
    // agree.
    | IRZero ty ->
        (match zeroLiteralOf ty, zeroHasNoValueMessage ty with
         | Some lit, _ -> exprToCppCore subst names lit
         | None, Some refusal -> exprError refusal
         | None, None -> "0")
    // Lowering.resolveUnseededSeedsModule replaces every one before the
    // optimizer (gap G74): reaching an emitter is an internal error.
    | IRUnseededSeed _ -> exprError "internal: an unresolved unseeded-fold seed (IRUnseededSeed) reached codegen"
    // The guarded seed renders its seed; the fold it seeds tests the nest's
    // extents after the fold (CodeGenBinding.reduceNonEmptyGuard; note 4).
    | IRNonEmptySeed s -> exprToCppCore subst names s
    | IRPolyIndex (pack, idx) ->
        // For static index, use std::get; otherwise runtime indexing
        match idx with
        | IRLit (IRLitInt n) -> $"std::get<{n}>({(exprToCppCore subst names pack)})"
        | _ ->
            match inferExprType pack with
            | IRTTuple _ ->
                // G513: std::tuple has no runtime operator[]. A selector also
                // needs a common result type and bounds/lifetime semantics.
                Blade.Failure.unsupported "run-time tuple projection is not supported by the C++ backend; use a literal tuple index"
            | _ -> $"{(exprToCppCore subst names pack)}[{(exprToCppCore subst names idx)}]"
    | IRPolyTail _ ->
        exprError "IRPolyTail should not reach codegen (parameter pack was not monomorphized)"
    | IRParallel _ ->
        exprError "parallel combinator in expression position"
    | IRFusion _ ->
        exprError "fusion combinator in expression position"
    | IRChoice _ when Blade.IRLift.isArrayWrapper expr ->
        // An ARRAY choice decides cell by cell. The spelling below compared the
        // left array's pointer with 0 and answered that array whole, its zero
        // cells included (gap G592). A statement computes it, where the lift
        // bound it or inside its arm (statementArmsOf); one that reaches here
        // has no statement. (deferred, as for a guard: renderGuardExpr)
        deferredExprError "BLADE_CODEGEN_ERROR_ARRAY_CHOICE_IN_AN_EXPRESSION" "an array choice inside an expression has no statement to be computed in - bind the choice first, in a let of its own, and read the name here"
    | IRChoice (a, b) ->
        // a <|> b: the left operand is bound to a temporary so it is
        // evaluated exactly once (normative scalar <|> semantics, matching
        // the interpreter's Loops.fs/Core.fs choice arms).
        let aStr = exprToCppArm subst names a
        let bStr = exprToCppArm subst names b
        $$"""([&](){ auto __choice_l = {{aStr}}; return __choice_l != 0 ? __choice_l : {{bStr}}; })()"""
    | IRFallback _ ->
        exprError "<|:> (allocated-fallback) in expression position -- it combines whole arrays; bind it and materialize with |> compute"
    | IRGuard (cond, body) ->
        renderGuardExpr subst names cond body
    | IRCompose (f, g) ->
        renderComposeExpr subst names f g
    | IRComposeObj _ ->
        exprError "compose_obj in expression position"
    | IRComposeMeth _ ->
        exprError "compose_meth in expression position"
    | IRArrayProduct _ ->
        exprError "array_product in expression position"
    | IRFunctorMap _ ->
        exprError "functor_map in expression position"
    | IRConstraintCheck (cond, blCode, message, span) ->
        // Expression-position fallback: a portable IIFE so the guard still
        // fires if it lands somewhere other than a statement slot.
        $"([&](){{ if (!({(exprToCppCore subst names cond)})) {{ {checkPanic blCode message span}; }} return 0; }})()"
    | IRReplayRow _ ->
        // Statement position only (CodeGenBinding.genReplayRowStmt, inside the
        // replay sweep's let chain).
        exprError "print-replay row in expression position"
    | IRBreakIf _ ->
        // A C++ `break` cannot live inside an expression (the IIFE fallback
        // would bind it to no loop) -- statement position only, by refusal.
        exprError "break_if (a rec-array while guard) in expression position"
    | IRAssign (target, value) ->
        renderAssignExpr subst names target value
    | IRForRange _ ->
        exprError "for-range loop in expression position"
    // (its index is built by statements of their own, CodeGenBinding.genCompoundInitBinding)
    | IRFiltered _ ->
        exprError "a `compound` or `sparse` array made in a block that stands inside an expression (the body of a lambda kernel, an arm of an `if` or a `match`) -- make it in a declared function and call that function there"
    | IROpaqueExtent ->
        // IROpaqueExtent is a marker that lives inside an IRIndexType.Extent
        // slot; it should never reach exprToCpp directly. If it does, the
        // loop builder failed to substitute the surrounding context for the
        // sub-array binding (the ExtentArrayRef path). Surface a visible
        // error rather than silently emit the wrong value.
        exprError "opaque-extent marker reached expression rendering -- kernel-param sub-array was not bound to a concrete extent at the peel point (codegen routing bug)"
    | other ->
        // A hole in the back end, not a refusal -- see `recordUnhandledIRNode`.
        recordUnhandledIRNode "expression position" (other.GetType().Name)
        exprError ($"unsupported IR node: {(other.GetType().Name)}")

/// exprToCppCore's subscripted all-literal rank-1 table (the comment is at its arm).
and private renderLiteralTableRead (subst: SubstMap) (names: Map<IRId, string>) (elems: IRExpr list) (at: IRArrayType) (p: IRExpr) : string =
    let pStr = exprToCppCore subst names p
    // An integer table is the per-type static `key_table` (one
    // instantiation per distinct key list, program-wide); a float table
    // reads a constant std::array, which g++ folds into read-only data.
    // Neither spelling is call-shaped, so the frame-elision scan
    // (CodeGen.scanBodyCalls) is unaffected.
    if elems |> List.forall (function IRLit (IRLitInt _) -> true | _ -> false) then
        let ks = elems |> List.map (function IRLit (IRLitInt k) -> $"{k}LL" | _ -> "0LL") |> String.concat ", "
        $"blade_arith::key_table<{ks}>::tab[{pStr}]"
    // A table of text is built once, at its first read. (Call-shaped: a function
    // that reads one keeps its frame.)
    elif elems |> List.forall (function IRLit (IRLitString _) -> true | _ -> false) then
        let cells = elems |> List.map (exprToCppCore subst names) |> String.concat ", "
        $"[](int64_t __p) -> const std::string& {{ static const std::string __tab[] = {{ {cells} }}; return __tab[__p]; }}({pStr})"
    else
        let elemStr = elemTypeToCpp at.ElemType
        let cells = elems |> List.map (exprToCppCore subst names) |> String.concat ", "
        $"std::array<{elemStr}, {elems.Length}>{{{{ {cells} }}}}[{pStr}]"

/// exprToCppCore's variable reference.
and private renderVarExpr (_subst: SubstMap) (names: Map<IRId, string>) (expr: IRExpr) (id: IRId) : string =
    // A reference to a lifted callable WITH captures cannot stand bare
    // in value position: the lifted C++ function carries trailing
    // capture params, so the bare name neither converts to a
    // std::function of the surface arity nor direct-calls correctly.
    // Close the captures with an inline forwarding closure -- the same
    // [&]-by-name chain as genCallableWrapper/genVarAliasBinding, valid
    // in any scope where the captured locals are visible (i.e. wherever
    // the lambda literal / partial application appeared). Capture-free
    // callables keep the bare name (a plain function converts fine).
    // The closure is a VALUE that may outlive this frame (returned,
    // stored in a tuple, passed on), so it copies its captures but the
    // rebound ones (closureValueCapture).
    // The `callable.Id = id` guard matters: resolveCallable also sees
    // THROUGH let-aliases, but an alias var is already a std::function
    // of the surface arity with captures closed (genVarAliasBinding) --
    // render it by name; only the direct lifted-callable reference
    // needs the closure.
    match resolveCallable expr with
    | Some callable when callable.Id = id && not (List.isEmpty callable.Captures) ->
        let safeName = sanitizeCppName callable.Name
        let typeText (t: IRType) =
            match t with
            | ArrayElem arr -> cppArrayTypeStr arr
            | _ -> irTypeToCpp t
        let paramSig = callable.Params |> List.map (fun p -> $"{typeText p.Type} {p.Name}") |> String.concat ", "
        let allArgs =
            (callable.Params |> List.map (_.Name))
            @ (captureForwardArgs names callable.Captures)
            |> String.concat ", "
        let (clause, spec) = closureValueCapture names allArgs callable.Captures
        let call = closureValueCall callable $"{safeName}({allArgs})"
        let text = $$"""{{clause}}({{paramSig}}){{spec}} { return {{call}}; }"""
        let paramTypes = callable.Params |> List.map (fun p -> typeText p.Type) |> String.concat ", "
        noteClosureLiteral { Callee = safeName; Text = text; Erased = $"std::function<{typeText callable.RetType}({paramTypes})>" }
        text
    | _ ->
        match Map.tryFind id names with
        | Some name ->
            // A `.stream` binding read as a VALUE outside a scope that
            // materializes it: render the deferred refusal sentinel, not
            // a name no C++ declaration carries (CodeGenState, "STREAMED
            // VALUES NEVER REACH C++").
            (match streamedValueSentinel id name with
             | Some sentinel -> sentinel
             | None -> name)
        | None -> (localVarName id)

/// exprToCppCore's binary operator.
and private renderBinOpExpr (subst: SubstMap) (names: Map<IRId, string>) (op: IRBinOp) (l: IRExpr) (r: IRExpr) (loc: SrcLoc) : string =
    let render (lStr: string) (rStr: string) =
        match renderContractBinOp op l r lStr rStr inferExprType loc, op with
        | Some s, _ -> s
        | None, IRCaret -> $"pow({lStr}, {rStr})"
        | None, IRMath2 name -> renderMath2 (irTypeToCpp (stripUnits (inferExprType (IRBinOp (IRElementwise, op, l, r, loc))))) name lStr rStr
        | None, _ -> emitBinOpWithComplexCoercion op l r lStr rStr inferExprType binOpToCpp
    // BLADE_NAN_POISON=trace: the operands bound once, and the result looked at.
    let render =
        if Knobs.nanPoisonMode () <> Knobs.NanTrace || inCudaDeviceDialect () || not (Blade.NanPoison.makesNan op l r) then render
        else
            fun lStr rStr ->
                let (spelled, infix) = match op with IRMath2 name -> (mathBaseName name, "false") | _ -> ((operatorFunctionName op).Trim ('(', ')'), "true")
                let applied = render "__na" "__nb"
                $"([&]() {{ const auto __na = {lStr}; const auto __nb = {rStr}; return blade_rt::nan_traced({applied}, __na, __nb, \"{spelled}\", {infix}, {panicSpanArgs loc.Span}); }}())"
    // BIND ONCE (bench/notes/microkernel-sketches-review.md (removed 2026-10-24; in git history at cf2028cc) M2): the SAME
    // canonicalizing compact read on both sides (`t(i, j, k) * t(i, j, k)`)
    // is evaluated once into a local and the operator applied to it --
    // one fold and one fetch instead of two. Pure read, same cell, same
    // operator on the same two values: no value or order changes.
    if l = r && isBindOnceCompactRead inferExprType l then
        let once = exprToCppCore subst names l
        let applied = render "__bo" "__bo"
        $"([&]() {{ const auto __bo = {once}; return {applied}; }}())"
    else
    // A bare integer literal beside an Int32 (a Nat32) renders as an `int` (an `unsigned`)
    // (int32AdaptedLiterals: the 32-bit width on every data model).
    let (la, ra) = int32AdaptedLiterals inferExprType l r
    let lStr = match l with IRLit (IRLitInt n) when la -> adaptedLiteralToCpp inferExprType r n | _ -> exprToCppCore subst names l
    let rStr =
        match op, r with
        | _, IRLit (IRLitInt n) when ra -> adaptedLiteralToCpp inferExprType l n
        // it may not run: an arm of a conditional (statementArmsOf)
        | (IRAnd | IROr), _ -> exprToCppArm subst names r
        | _ -> exprToCppCore subst names r
    // WRITE ORDER (writeOrderedBinds): C++ leaves the two operands of every
    // operator but `&&` / `||` unsequenced (and a call-shaped rendering --
    // `pow`, `blade_rt::idiv`, a math intrinsic -- is a call); `&&` / `||`
    // sequence their left operand first and must keep the right one
    // conditional, so they are never bound.
    let binds =
        match op with
        | IRAnd | IROr -> Set.empty
        | _ -> writeOrderedBinds [ l; r ]
    renderWriteOrdered binds [ lStr; rStr ] (fun ps -> render (ps[0]) (ps[1]))

/// exprToCppCore's projection out of a binding held as a FLAT C++ tuple (gap G42).
and private renderFlatTupleProj (subst: SubstMap) (names: Map<IRId, string>) (expr: IRExpr) : string =
    // Gap G42: the chain is rooted at a binding held as a FLAT C++ tuple
    // under a left-nested IR type. Render by flat leaf position.
    let (root, offset, sub) = (flatTupleProjection expr).Value
    let rootStr = exprToCppCore subst names root
    let rec build (ty: IRType) (k: int) : string * int =
        match IR.stripUnits ty with
        | IRTTuple ts ->
            let (parts, k') =
                ts |> List.fold (fun (acc, k) t ->
                    let (s, k') = build t k
                    (acc @ [s], k')) ([], k)
            ($"""std::make_tuple({(parts |> String.concat ", ")})""", k')
        | _ -> ($"std::get<{k}>({rootStr})", k + 1)
    fst (build sub offset)

/// exprToCppCore's tuple projection.
and private renderTupleProjExpr (subst: SubstMap) (names: Map<IRId, string>) (e: IRExpr) (i: int) (isFlat: bool) : string =
    if not isFlat then
        $"std::get<{i}>({(exprToCppCore subst names e)})"
    else
        // Flat projection into potentially nested tuple -- compute navigation path
        let parentTy = inferExprType e
        let rec findPath (ty: IRType) (targetFlat: int) : int list =
            match ty with
            | IRTTuple ts ->
                let mutable offset = 0
                let mutable found = None
                for idx in 0 .. ts.Length - 1 do
                    if found.IsNone then
                        let count = IR.flattenTupleLeaves (ts[idx]) |> List.length
                        if targetFlat < offset + count then
                            match ts[idx] with
                            | IRTTuple _ -> found <- Some (idx :: findPath (ts[idx]) (targetFlat - offset))
                            | _ -> found <- Some [idx]
                        offset <- offset + count
                found |> Option.defaultValue [i]
            | _ -> [i]
        let path = findPath parentTy i
        path |> List.fold (fun acc idx -> $"std::get<{idx}>({acc})") (exprToCppCore subst names e)

/// A call under `keepMarker` (keepChosenCalls): bound where it stands, its arrays held.
and private renderKeptCall (subst: SubstMap) (names: Map<IRId, string>) (call: IRExpr) : string =
    let text = exprToCppCore subst names call
    match holdCallArrays (exprToCppCore subst names) call "__fr_kept" with
    | "" -> text
    | holds -> $$"""([&]() { auto __fr_kept = {{text}}; {{holds.Trim()}} return __fr_kept; }())"""

/// exprToCppCore's call.
and private renderAppExpr (subst: SubstMap) (names: Map<IRId, string>) (func: IRExpr) (args: IRExpr list) : string =
    match IRApp (func, args, IRTUnit) with
    | KeptCall call -> renderKeptCall subst names call
    | _ ->
    // Function signatures take Array<T,N> / Ragged<T> wrappers
    // natively, one argument per Blade param. Array args pass through
    // as-is (the wrapper carries its own shape via .extents/.lens/
    // .offsets); no companion-arg synthesis. Non-array args render
    // through exprToCpp normally.
    // A callee that IS a lifted callable with captures (direct
    // reference, not a let-alias: resolveCallable sees through aliases,
    // but an alias var is already a std::function with captures closed
    // -- call that by name) is called directly with the capture args
    // appended, since the lifted signature is regular params + capture
    // params.
    // A `group_by` RESULT as an argument to a callable is refused, not
    // rendered. Its C++ value is a row-pointer table (`Array<T*, 1>`) whose
    // row lengths live in the producing group_keys' side state
    // (`gk__ngroups` / `gk__offsets`), and no function signature carries
    // that state: the callee's parameter renders as a dense `Array<T, 2>`,
    // so the call was a g++ type error (and the callee's peels could not
    // resolve a row length anyway). Capturing the grouped array in a
    // lambda IS supported (the capture forwards the sidecar); passing it
    // as an argument is not. The interpreter declines the same shape
    // (Interp/Core.fs evalApp), so neither lane gives it a meaning.
    let groupedArg =
        args |> List.exists (fun a ->
            match inferExprType a with
            | ArrayElem at -> Blade.TypeLower.isGroupedRaggedShape at.IndexTypes
            | _ -> false)
    if groupedArg && (resolveCallable func).IsSome then
        exprError "a group_by result cannot be passed as a function argument (its row lengths live in the group_keys side state, which no function signature carries) -- group inside the function from the values and keys, or capture the grouped array in a lambda instead"
    else
    // G505: rank-polymorphic specialization may retain a dense parameter
    // while the argument carries a Compound wrapper. Never emit that ABI
    // mismatch; compacting to a dense view would discard the source keys.
    let paramTypes =
        match resolveCallable func with
        | Some callable -> Some (callable.Params |> List.map (_.Type))
        | None ->
            match inferExprType func with
            | FuncElem (ps, _) -> Some ps
            | _ -> None
    match paramTypes with
    | Some ps when ps.Length = args.Length ->
        List.iter2 (fun p a ->
            match p, inferExprType a with
            | ArrayElem pa, ArrayElem aa when isCompoundArrayType aa
                                             && cppArrayTypeStr pa <> cppArrayTypeStr aa ->
                Blade.Failure.unsupported "a filtered array cannot be passed to a dense array parameter in the C++ backend; use a map directly over the filtered array"
            | _ -> ()) ps args
    | _ -> ()
    let funcStr, captureArgs =
        match func, resolveCallable func with
        | IRVar (fid, _), Some callable when callable.Id = fid && not (List.isEmpty callable.Captures) ->
            (sanitizeCppName callable.Name,
             captureForwardArgs names callable.Captures)
        | _ -> (exprToCppCore subst names func, [])
    // ROW DESTINATION (OptimizeRowDest): the one call of a planned step passes
    // the trajectory row its final map writes; a rendering outside the time
    // loop's emitter passes none, and the callee allocates.
    let captureArgs =
        match rowDestPlanOf func with
        | Some p when p.Taken.Value -> captureArgs @ [ exprToCppCore subst names p.Row ]
        | Some p -> captureArgs @ [ $"{denseType (rowDestElem p) p.Cells.Length}{{ {denseNoRows p.Cells.Length}, nullptr }}" ]
        | None -> captureArgs
    let holdsTemporaries = (emission ()).Scope.FramePools.IsSome && not (inCudaDeviceDialect ()) && not (Blade.Optimize.holdsNoStorage (inferExprType (IRApp (func, args, (match inferExprType func with FuncElem (_, r) -> r | _ -> IRTUnit)))))
    // the holder of the arrays the callee hands up (handUpParams), where one is open
    let captureArgs =
        if not (isHandUpCall (IRApp (func, args, IRTUnit))) then captureArgs
        elif (emission ()).Scope.FramePools.IsSome && not (inCudaDeviceDialect ()) then captureArgs @ [ "__fr_pools->here()" ]
        else captureArgs @ [ "nullptr" ]
    let argStrs =
        args |> List.collect (fun a ->
            // (an array a call makes for this one, which may hand it back or keep it in what it
            // returns, so that nothing here can say when it is done with: the open holder frees it)
            let argStr = if a.IsIRAppAt && holdsTemporaries && ownsCallArray a then renderKeptCall subst names a else exprToCppCore subst names a
            match a, inferExprType a with
            | (IRVar _ | IRParam _), ArrayElem _ -> [argStr]
            | _ -> [argStr])
    // WRITE ORDER (writeOrderedBinds): an argument that may write is ordered
    // against the others. The callee is evaluated before the arguments, so a
    // callee that is not a name, or names a rebindable `let mut` (LEAD.md L10:
    // `g(swap())` calls the g read BEFORE swap rebinds it -- C++17 sequences
    // the postfix expression first, but reading a std::function lvalue takes
    // no snapshot), is the first component; the capture arguments are names
    // of callables, read after.
    let calleeParts = if isUnreboundName func then [] else [ func ]
    let binds = writeOrderedBinds (calleeParts @ args)
    if binds.IsEmpty then
        $"""{funcStr}({(argStrs @ captureArgs |> String.concat ", ")})"""
    else
        let calleeStrs = if calleeParts.IsEmpty then [] else [ funcStr ]
        renderWriteOrdered binds (calleeStrs @ argStrs) (fun ps ->
            let (f, a) = if calleeParts.IsEmpty then (funcStr, ps) else (ps.Head, ps.Tail)
            $"""{f}({(a @ captureArgs |> String.concat ", ")})""")

/// exprToCppCore's prodsum: the operand binds, the BL8011 co-iteration guard and the fold form.
and private renderProdSumExpr (subst: SubstMap) (names: Map<IRId, string>) (args: IRExpr list) : string =
    // G249: THE CO-ITERATION EXTENT GUARD of prodsum (BL8011). The walk
    // below is bounded by the FIRST operand; an operand whose extent is
    // known only at run time (a row of a run-time-shaped array, a
    // `|> compute` over `0..extents(c)`) used to be read past its end.
    // Every later operand is compared with the first once, before the
    // first product, unless both extents are the same literal.
    // G265 (a): an operand EXPRESSION (a row view `A(0)`, a call) is bound
    // ONCE PER OCCURRENCE, in operand order, to an `auto&&` alias before
    // the guard (never shared by spelling: two equal texts may be two
    // calls of a writing function -- Codex design review), so the guard
    // and every fold form below read plain names.
    let isPlainOperand (s: string) =
        s.Length > 0
        && (System.Char.IsLetter (s[0]) || s[0] = '_')
        && s |> Seq.forall (fun c -> System.Char.IsLetterOrDigit c || c = '_')
    let rawStrs = args |> List.map (exprToCppCore subst names)
    // (a UNARY prodsum too: its serial form re-spells the operand per
    // element; and a partial sparse read -- an inline GATHER -- is bound
    // the same way, in its operand position, and freed after the fold:
    // Codex diff review of G265)
    // (and an array a call makes for the product alone, gap G716)
    let freeOf (name: string) (e: IRExpr) =
        match e with
        | GatherTeardown r -> $"nested_array_utilities::{r}({name});"
        | _ when ownsCallArray e && not (exprMayRetain (IRProdSum args)) -> (ownedCallFree e name).TrimStart()
        | _ when not (exprMayRetain (IRProdSum args)) && not (args |> List.exists exprMayWrite) ->
            (match mayBeNewCall e with
             | Some lent -> (mayBeNewFree (newArrayTest (exprToCppCore subst names) e lent name) e name).TrimStart()
             | None -> "")
        | _ -> ""
    // A rebindable NAME before an operand that may write is read at its own
    // position (nameReadBeforeLaterWrite; L10, decision-6 reviewer N1): the
    // fold reads plain names inside its loop, after every bound operand, so
    // `prodsum(arr, swpa(0))` with swpa rebinding arr read the new array. It is
    // bound BY VALUE (`auto`: the wrapper, the old storage), never `auto&&`.
    let snapshot = args |> List.mapi (fun i _ -> nameReadBeforeLaterWrite args i)
    let offCall =
        let keeps = exprMayRetain (IRProdSum args) || args |> List.exists exprMayWrite
        args |> List.map (fun e -> if keeps then None else (|ReadOffCall|_|) e) |> Array.ofList
    let operandBinds =
        List.zip3 args rawStrs snapshot |> List.mapi (fun i (e, s, snap) ->
            if snap then Some ($"__pg{i}", s, "", "auto")
            // a row of an array a call makes: the array gets a name, and goes after the
            // product (gap G1067)
            elif offCall[i].IsSome then
                let (call, readOf) = offCall[i].Value
                let made = $"__pg{i}_made"
                let (keep, frees) = callArrayFrees (exprToCppCore subst names) call made
                Some ($"__pg{i}", exprToCppCore subst names (readOf (IRParam (made, 0, inferExprType call))), frees.TrimStart(),
                      $"auto {made} = {exprToCppCore subst names call};{keep} auto&&")
            elif isPlainOperand s then None
            else Some ($"__pg{i}", s, freeOf $"__pg{i}" e, "auto&&")) |> List.choose id
    let opStrs =
        List.zip rawStrs snapshot |> List.mapi (fun i (s, snap) -> if isPlainOperand s && not snap then s else $"__pg{i}")
    let prodGuard =
        let strs = opStrs
        if args.Length < 2 || not (strs |> List.forall isPlainOperand) then ""
        else
        let boundOf (e: IRExpr) (s: string) =
            match inferExprType e with
            | ArrayElem a when isRaggedRowType a -> (None, $"{s}.len")
            | ArrayElem a when arrayRank a >= 1 && not (isCompoundArrayType a) && not (isSparseArrayType a) ->
                (literalExtentOfArray a 0, $"{s}.extents[0]")
            | _ -> (None, "")
        // a FUNCTION PARAMETER's literal extent is not trusted (shape
        // monomorphization copies one argument's extent onto another, the
        // co-iteration guards' rule; wave-end review of G249)
        // (an operand EXPRESSION keeps its provenance: any parameter it
        // reads -- `A(0)` over a parameter A -- distrusts its literal)
        let paramIds = (functionParamIdsCell ()).Value
        let rec isParam (e: IRExpr) =
            match e with
            | IRVar (id, _) -> Set.contains id paramIds
            | _ -> childrenOf e |> List.exists isParam
        let bounds = List.map2 (fun e s -> let (l, b) = boundOf e s in ((if isParam e then None else l), b)) args strs
        let (lit0, b0) = List.head bounds
        if b0 = "" then "" else
        bounds |> List.tail |> List.choose (fun (lit, b) ->
            if b = "" || b = b0 || (lit.IsSome && lit = lit0) then None
            else Some $"if ((int64_t)({b}) != (int64_t)({b0})) blade_rt::panic(\"BL8011\", \"co-iteration extent mismatch\", {(declPanicArgs ())});")
        |> String.concat " "
    let rendered = renderProdSumFold args opStrs
    let bindDecls = operandBinds |> List.map (fun (n, s, _, decl) -> $"{decl} {n} = {s};") |> String.concat " "
    let operandFrees =
        operandBinds |> List.rev
        |> List.choose (fun (_, _, free, _) -> if free = "" then None else Some free)
        |> String.concat " "
    if prodGuard = "" && bindDecls = "" then rendered
    elif operandFrees = "" then $"([&]() {{ {bindDecls} {prodGuard} return {rendered}; }}())"
    else $"([&]() {{ {bindDecls} {prodGuard} auto __gres = {rendered}; {operandFrees} return __gres; }}())"

/// The fold form of renderProdSumExpr over its operands' (bound) spellings.
and private renderProdSumFold (args: IRExpr list) (opStrs: string list) : string =
    // Fused product-sum sum_t prod_L args[L][t]: one loop, one accumulator,
    // rendered as an IIFE so it composes in any expression position --
    // most importantly inside method_for kernels, where the moment
    // formers' fiber kernels land. Bound comes from the first operand
    // (TypeCheck rejects provably mismatched static extents), through the
    // shared literal-or-runtime rule so a monomorphized `Idx<n>` fiber
    // gives GCC its trip count instead of an opaque pointer load.
    let argStrs = opStrs
    let headTy = inferExprType (List.head args)
    let elemStr =
        match headTy with
        | ArrayElem at -> elemTypeToCpp at.ElemType
        | t -> elemTypeToCpp t
    let product = argStrs |> List.map (fun a -> $"{a}[__pt]") |> String.concat " * "
    // A peeled ragged/grouped ROW param is a RaggedRow<T>, which carries
    // its length inline as `.len` and has no `.extents` at all -- the same
    // rule mask / reduce / extents already apply. Reached by the grouped
    // co-iteration `method_for(zip(ga, gb)) <@> lambda(ra, rb) ->
    // prodsum(ra, rb)`, where every operand is such a row.
    let prodSumBound (ty: IRType) (nameStr: string) =
        match ty with
        | ArrayElem a when isRaggedRowType a -> $"{nameStr}.len"
        | _ -> literalOrRuntimeExtent ty nameStr 0
    let serialBound = prodSumBound headTy (List.head argStrs)
    let serialForm =
        $"[&]() {{ {elemStr} __ps = 0; for (size_t __pt = 0; __pt < {serialBound}; __pt++) {{ __ps += {product}; }} return __ps; }}()"
    if not (fpReassocEnabled ()) || Blade.LinAlgPatterns.reproScopeActive () then
        // the build's demand, or the enclosing `where repro` body's: `prodsum` has no kernel to carry the
        // function's veto, so the scope is asked (gap G1250)
        recordFoldForm "" (if fpReassocEnabled () then "serial (no reorder licence: the enclosing `where repro` function keeps the ordered chain)" else "serial (repro)") "prodsum"
        serialForm
    else
        // The default build (BLADE_FP_REPRO unset): the same summation,
        // reassociated. `prodsum`'s summation IS a builtin `+`, so the
        // licence class is the one `foldKernelBuiltinOp` grants outright --
        // an intrinsic has no where-clause to carry one, and needs none.
        //
        // NO WORKSHARING OpenMP either way: this IIFE routinely sits inside
        // an already-parallel nest (the comm-triangular covariance loop),
        // where a `parallel for` would nest teams. `omp simd` is a SIMD
        // construct, creates no team, and is legal exactly there.
        //
        // Operands are re-spelled ~3K times by the lane form. A plain
        // identifier (the peeled row / array name that reaches here in
        // practice) is repeated verbatim, which keeps any BLADE_RESTRICT
        // qualification on the pointer it names; anything else is bound
        // once to an `auto&&` alias so a compound operand expression is
        // evaluated exactly once, as it is today.
        let isPlainName (s: string) =
            s.Length > 0
            && (System.Char.IsLetter (s[0]) || s[0] = '_')
            && s |> Seq.forall (fun c -> System.Char.IsLetterOrDigit c || c = '_')
        let needAlias = argStrs |> List.exists (isPlainName >> not)
        let opNames =
            if needAlias then argStrs |> List.mapi (fun i _ -> $"__pa{i}")
            else argStrs
        let aliasDecls =
            if not needAlias then []
            else List.map2 (fun n s -> $"auto&& {n} = {s};") opNames argStrs
        let prodAt (i: string) =
            opNames |> List.map (fun a -> $"{a}[{i}]") |> String.concat " * "
        let boundOn = prodSumBound headTy (List.head opNames)
        // WHICH FORM. `omp simd reduction(+:__ps)` where the element type
        // admits it (`simdReducibleElem`), the K-lane chains otherwise.
        //
        // MEASURED over every shape that reaches this site (ST,
        // OMP_NUM_THREADS=1, medians over 3 processes x 5 reps, round-robin;
        // `bench\blade` and `bench\sym` full config, this machine):
        //
        //   gemv row fiber, 3001 x 2999, 2 streams
        //       serial 7.16 ms   8 lanes 7.44 ms (0.96x)   simd 2.76 ms (2.60x)
        //   comoment2, 201 x 10007, 2 streams
        //       serial  163 ms   8 lanes 43.6 ms (3.74x)   simd 53.2 ms (3.07x)
        //   comoment3, 61 x 2003, 3 streams
        //       serial 59.3 ms   5 lanes 32.9 ms (1.80x)   simd 17.6 ms (3.36x)
        //
        // simd is the site's form because it wins the site, not because it
        // wins everywhere: comoment2 genuinely prefers the lanes by 1.22x,
        // and that is given up on purpose. What buys it back is that the
        // lanes are worth NOTHING at the gemv fiber (0.96x -- the SLP
        // permute storm documented in `genReduceComputeBinding`) and only
        // half as much at three streams, so across the site simd is 2.99x
        // geometric mean against the lanes' 1.86x, and it never regresses.
        //
        // NOTE the two 2-stream shapes DISAGREE (gemv wants simd, comoment2
        // wants lanes), which is what rules out splitting this site by
        // operand count: the stream count does not predict the winner, so a
        // per-arity rule here would be a fit to two points, not a principle.
        // `laneCountForStreams` still governs the fallback arm below (and
        // Path B's chunked fold), which is why the arity-aware count
        // survives the change.
        // THE EXPLICIT K-LANE VECTOR FORM (review item M9, gap register
        // G26). The simd form below hands GCC ONE accumulator, which it
        // vectorizes to one ymm and never interleaves, so the loop-carried
        // add caps the fold at 1.33 lanes/cycle however many FMA units sit
        // idle. blade_fold_lanes.hpp spells the fold with K independent
        // vector accumulators in a FIXED, documented tree (the raw-bit
        // test `blade test fold-lanes` pins it against a scalar model), one
        // load per element for a self-dot (`prodsum(row, row)`: the two
        // operand spellings are textually one array). Admitted: 1..3
        // operands, each a plain rank-1 array (dense or a ragged row --
        // both carry `.data`; compound / sparse keep their own reads) over
        // double / float. BLADE_FOLD_LANES=0 keeps the simd form, for A/B.
        let vecForm =
            if foldLanesMode () = FoldLanesOff || not (foldVecElem elemStr) then None
            else
                let plainRank1 (ty: IRType) =
                    match ty with
                    | ArrayElem at ->
                        arrayRank at = 1 && not (isCompoundArrayType at) && not (isSparseArrayType at)
                        && elemTypeToCpp at.ElemType = elemStr
                    | _ -> false
                if not (args |> List.forall (inferExprType >> plainRank1)) then None
                else foldVecKind argStrs
        match vecForm with
        | Some (kind, ops) ->
            let k = foldVecLanes kind
            (foldLanesUsedCell ()).Value <- true
            // A compound operand expression is bound once (evaluated exactly
            // once, as every arm here does); a plain name is used as is.
            let vecNames = if needAlias then ops |> List.mapi (fun i _ -> $"__pa{i}") else ops
            let vecAliases =
                if not needAlias then []
                else List.map2 (fun n s -> $"auto&& {n} = {s};") vecNames ops
            // (a short literal length: the inline chain, same bits; G678)
            let (call, label) =
                foldVecExpr "" "prodsum" elemStr k kind (vecNames |> List.map (fun o -> $"{o}.data"))
                    (prodSumBound headTy (List.head vecNames))
            recordFoldForm "" label "prodsum"
            if needAlias then $$"""[&]() { {{(String.concat " " vecAliases)}} return {{call}}; }()"""
            else call
        | None ->
        if simdReducibleElem elemStr then
            recordFoldForm "" "simd-reduction" "prodsum"
            let simdStmts = fpReassocSimdStmts "+" "__ps" "__pt" "0" "__pn" [] prodAt
            let body =
                aliasDecls
                @ [ $"const size_t __pn = {boundOn};"
                    $"{elemStr} __ps = 0;" ]
                @ simdStmts
                @ [ "return __ps;" ]
            $$"""[&]() { {{(String.concat " " body)}} }()"""
        else
        // ARITY-AWARE lane count. One lane iteration of an L-operand
        // prodsum keeps L loaded values plus its accumulator live, so the
        // register budget the 8 lanes were measured against is spent L
        // times over: 8 lanes on the THREE-operand form (the comoment3
        // fiber kernel) measured 2.2-2.7x SLOWER than the serial chain
        // while the same 8 lanes helped the two-operand form. The budget
        // rule in `laneCountForStreams` is what reconciles those two
        // measurements; the operand count IS the stream count here.
        let kLanes = laneCountForStreams (List.length argStrs)
        recordFoldForm "" $"K-lanes({kLanes})" "prodsum"
        let (laneStmts, resultLane) =
            fpReassocLaneStmts kLanes elemStr "__pl" "__pt" "0" "__pn" prodAt
                (fun acc rhs -> $"{acc} += {rhs};")
        let shortFallback =
            // Below K elements there is nothing to interleave, so this is
            // the serial chain verbatim -- same seed (the additive
            // identity), same ascending order, hence the same double.
            $"""if (__pn < (size_t){kLanes}) {{ {elemStr} __ps = 0; for (size_t __pt = 0; __pt < __pn; __pt++) {{ __ps += {(prodAt "__pt")}; }} return __ps; }}"""
        let body =
            aliasDecls
            @ [ $"const size_t __pn = {boundOn};"; shortFallback ]
            @ laneStmts
            @ [ $"return {resultLane};" ]
        $$"""[&]() { {{(String.concat " " body)}} }()"""

/// exprToCppCore's membership test.
and private renderContainsExpr (subst: SubstMap) (names: Map<IRId, string>) (arrExpr: IRExpr) (valueExpr: IRExpr) : string =
    // Membership test as an IIFE returning bool, under THE ONE
    // target-evaluation contract of every lane (Optimize's
    // membership-hoisting note; the interpreter's Loops.fs order): the
    // set operand is evaluated first, ONCE (`__cs`), then the target
    // exactly ONCE (`__cx`), before any cell is read -- an empty set
    // still evaluates the target, and a failing target fails before the
    // scan. (The target used to be interpolated INSIDE the scan: once per
    // scanned cell, never for an empty set.)
    let arrStr = exprToCppCore subst names arrExpr
    let valStr = exprToCppCore subst names valueExpr
    // A rank-1 compound operand (filtered set) scans its compact buffer:
    // bound = cardinality, elements via .data[i]. Dense stays .extents/[].
    let isR1Compound =
        match inferExprType arrExpr with
        | ArrayElem at -> (isCompoundArrayType at || isSparseArrayType at) && at.IndexTypes.Length = 1
        | _ -> false
    // Dense scan bound goes through the shared literal-or-runtime rule (a
    // compound's cardinality is genuinely dynamic and has no literal form).
    let bound =
        if isR1Compound then "__cs.idx->cardinality"
        else literalOrRuntimeExtent (inferExprType arrExpr) "__cs" 0
    let elemAt = if isR1Compound then "__cs.data[__ci]" else "__cs[__ci]"
    let scan =
        match inferExprType arrExpr with
        | ArrayElem at as ty when at.IndexTypes.Length > 1 && List.forall isPlainDenseAxis at.IndexTypes ->
            // Index each axis: a single subscript on a matrix gives a row pointer.
            let axes = List.init at.IndexTypes.Length (fun i -> (i, $"__ci{i}"))
            let loops =
                axes |> List.map (fun (i, ix) ->
                    let extent = literalOrRuntimeExtent ty "__cs" i
                    $"for (size_t {ix} = 0; {ix} < {extent}; ++{ix}) ")
                |> String.concat ""
            // (`__cs` alone, then its subscripts: `__cs{..}` reads as a name with a hole, CodeGenEmitterNames)
            let cell = axes |> List.fold (fun read (_, ix) -> $"{read}[{ix}]") "__cs"
            $"{loops}{{ if ({cell} == __cx) return true; }} return false;"
        | _ -> $"for (size_t __ci = 0; __ci < {bound}; __ci++) {{ if ({elemAt} == __cx) return true; }} return false;"
    // MEMBERSHIP HOISTING (Optimize.planMembershipHoist): while the
    // plan's host binding or one of its probing kernels is the
    // declaration being emitted, the probe reads the structure built
    // right before the host -- when it is built (`kind` is
    // BLADE_MEMBER_NONE outside the host's window, and then the
    // as-written scan runs, so a call of the kernel from anywhere else
    // can never read a stale or freed structure). Same booleans either way.
    let hoisted =
        match arrExpr with
        | IRVar (setId, _) -> Blade.Optimize.MemberHoistTable.tryProbe (currentDeclIdCell ()).Value setId
        | _ -> None
    match hoisted with
    | Some plan ->
        let g = memberHoistGlobalName plan.HostId plan.SetId
        $"[&]() {{ auto&& __cs = {arrStr}; const auto __cx = {valStr}; if ({g}.kind != BLADE_MEMBER_NONE) return blade_member_test_i64(&{g}, (int64_t)(__cx)) != 0; {scan} }}()"
    | None ->
        $"[&]() {{ auto&& __cs = {arrStr}; const auto __cx = {valStr}; {scan} }}()"

/// An arm of a conditional: the text its statements were rendered to
/// (statementArmsOf; reference equality, see SubstMap), else the arm itself.
and private exprToCppArm (subst: SubstMap) (names: Map<IRId, string>) (arm: IRExpr) : string =
    match trySubst subst arm with
    | Some statements -> statements
    | None -> exprToCppCore subst names arm

/// `text`, one of the arms of a conditional, in the one C++ type the arms share.
/// Two closures have two types, and neither converts to the other or to a plain
/// function, so `?:` between them does not compile (BL9002, gap G1104): a choice
/// between functions is a choice between `std::function`s. Declared functions
/// alone need nothing: both are pointers of one type.
and private functionArm (arms: IRExpr list) (text: string) : string =
    // (the name of a declared function without captures; any other arm is wrapped, which is always right)
    let declared (arm: IRExpr) =
        match arm with
        | IRVar (id, _) ->
            (match resolveCallable arm with
             | Some callable -> callable.Id = id && callable.Captures.IsEmpty
             | None -> false)
        | _ -> false
    match arms |> List.map inferExprType |> List.tryFind (function FuncElem _ -> true | _ -> false) with
    | Some ty when not (List.forall declared arms) -> $"{irTypeToCpp ty}({text})"
    | _ -> text

/// exprToCppCore's guard.
and private renderGuardExpr (subst: SubstMap) (names: Map<IRId, string>) (cond: IRExpr) (body: IRExpr) : string =
    // guard(p, c) -> p ? c : 0 (type-appropriate zero)
    // An ARRAY guard has no such spelling: `(p ? A : 0.0)` has no type, and g++
    // rejected it (BL9002, gap G591). A statement computes it, inside the arm it
    // stands in (statementArmsOf); one that reaches here has no statement.
    if (match stripUnits (inferExprType body) with ArrayElem _ -> true | _ -> false) then
        // (deferred: a render of it that is thrown away refuses nothing)
        deferredExprError "BLADE_CODEGEN_ERROR_ARRAY_GUARD_IN_AN_EXPRESSION" "an array guard inside an expression has no statement to be computed in - bind the guard first, in a let of its own, and read the name here"
    else
    let condStr = exprToCppCore subst names cond
    let bodyStr = exprToCppArm subst names body
    let zeroStr =
        match inferExprType body with
        | t when (IR.guardZeroOf t).IsSome -> exprToCppCore subst names (IR.guardZeroOf t).Value
        | IRTScalar ETBool -> "false"
        | t when scalarElemOf t = Some ETInt32 -> "0"
        | t when scalarElemOf t = Some ETInt64 -> "0LL"
        | t when scalarElemOf t = Some ETNat32 -> "0U"
        | t when scalarElemOf t = Some ETNat64 -> "0ULL"
        // A Float32 zero is a float: `c ? x : 0.0` is a DOUBLE, and the
        // arithmetic around it would run in double.
        | t when scalarElemOf t = Some ETFloat32 -> "0.0f"
        | _ -> "0.0"
    $"({condStr} ? {bodyStr} : {zeroStr})"

/// exprToCppCore's composition.
and private renderComposeExpr (subst: SubstMap) (names: Map<IRId, string>) (f: IRExpr) (g: IRExpr) : string =
    // f >> g = [=](auto... args) mutable { return g(f(args...)); }
    // A composition is a closure VALUE like any other (it may be
    // returned), so it copies what its operands name, but a REBOUND
    // binding, which must stay one variable (closureValueCaptureOf; the
    // type checker keeps a composition over a rebound local from
    // escaping). The operands' own captures count: an operand
    // closure rendered inside the body reads the names it forwards.
    let fStr = exprToCppCore subst names f
    let gStr = exprToCppCore subst names g
    let named =
        [f; g] |> List.collect (fun op ->
            let caps = ResizeArray<IRId * string>()
            iterIRExpr (fun e ->
                match resolveCallable e with
                | Some c -> c.Captures |> List.iter (fun cap -> caps.Add (cap.Id, captureForwardName names cap))
                | None -> ()) op
            (collectVarRefsIR op |> Set.toList
             |> List.map (fun id -> (id, Map.tryFind id names |> Option.defaultValue (localVarName id))))
            @ List.ofSeq caps)
    let body = $"{gStr}({fStr}(__args...))"
    let (clause, spec) = closureValueCaptureOf body named
    $$"""{{clause}}(auto... __args){{spec}} { return {{body}}; }"""

/// The C++ lvalue of a dense element store `arr(i, ..) = v` (the target only).
/// A rebindable array name whose subscripts may write (rebind it): the
/// reference reading takes the storage before the subscripts (L10, decision-6
/// reviewer N1: `arr(swp(1)) = 5` stores into the OLD array). `arr[..]` calls
/// Array::operator[] on the VARIABLE, whose data pointer is loaded after the
/// subscript ran, so the wrapper is copied first and the cell reference taken
/// through the copy (it shares the pool). The value stays sequenced first
/// (C++17: the right operand of `=` before the left). The one spelling of a
/// dense store target: renderAssignExpr and a function body's assignment
/// statement (CodeGen.genFuncBodyScoped) both take it -- the READ renderer is
/// no lvalue once it orders its base (the third review's u06: BL9002).
and renderDenseStoreTarget (subst: SubstMap) (names: Map<IRId, string>) (arr: IRExpr) (idxs: IRExpr list) : string =
    let arrStr = exprToCppCore subst names arr
    let idxStr = idxs |> List.map (fun i -> $"[{(exprToCppCore subst names i)}]") |> String.concat ""
    if nameReadBeforeWrites arr idxs then
        // the fixed emitter name `__st` (CodeGenEmitterNames.fixedNames), its
        // subscripts appended
        let st = "__st"
        $"([&]() -> auto& {{ auto {st} = {arrStr}; return {st}{idxStr}; }}())"
    else $"{arrStr}{idxStr}"

/// `g(i) = v` where v is a whole row: its cells are copied into g's row (`IR.rowStoreOf`). None for any other target.
and renderRowStore (subst: SubstMap) (names: Map<IRId, string>) (target: IRExpr) (value: IRExpr) : string option =
    match target, rowStoreOf target with
    | LVIndex (_, idxs), Some (arr, _, _) ->
        // the value, then the array, then the subscripts, each evaluated once
        let row = idxs |> List.map (fun i -> $"[{exprToCppCore subst names i}]") |> String.concat ""
        let valueStr = exprToCppCore subst names value
        let arrStr = exprToCppCore subst names arr
        let rowType = match inferExprType value with ArrayElem at -> cppArrayTypeStr at | t -> irTypeToCpp t
        let test = $"nested_array_utilities::store_row((__row_base){row}, __row_base.extents + {idxs.Length}, __row_value)"
        Some ($"([&]() {{ {rowType} __row_value = {valueStr}; auto __row_base = {arrStr}; if (!{test}) blade_rt::panic(\"BL8006\", \"array assignment extent mismatch\", {declPanicArgs ()}); }}())")
    | LVIndex _, None when (match inferExprType target with ArrayElem _ -> true | _ -> false) ->
        Blade.Failure.unsupported "the store of a whole row into an array that is not plain dense storage: write its cells one by one"
    | _ -> None

/// exprToCppCore's assignment.
and private renderAssignExpr(subst: SubstMap) (names: Map<IRId, string>) (target: IRExpr) (value: IRExpr) : string =
    match renderRowStore subst names target value with
    | Some store -> store
    | None ->
    // A compact-group target (SymIdx / AntisymIdx / HermitianIdx) folds to
    // its canonical cell first -- the write twin of renderIndexExpr's lazy
    // read. A raw `arr[i][j]` on packed storage lands in the wrong cell or
    // past a shrunken row (the reverse sweep's `__g_a(t) += d` scatter
    // corrupted the heap this way).
    match (match target with
           | LVIndex (arr, idxs) -> renderIndexStore subst names arr idxs (exprToCppCore subst names value)
           | _ -> None) with
    | Some store -> store
    | None ->
    let targetStr =
        match target with
        | LVVar id -> Map.tryFind id names |> Option.defaultValue ((localVarName id))
        | LVIndex (arr, idxs) -> renderDenseStoreTarget subst names arr idxs
        | LVField (obj, f) -> $"{(exprToCppCore subst names obj)}.{(fieldCppName f)}"
        // a tuple's member (`w[0] = 5`, gap G863): `std::get` is an lvalue
        | LVOther (IRTupleProj (_, _, false)) -> exprToCppCore subst names target
        | LVOther _ -> exprError "invalid assignment target"
    // Copy-in-place: a sole-owner mut keeps ONE pool for the whole program. The
    // wrapper is NOT repointed at the RHS; the RHS's elements are copied
    // into the pool the mut has always owned, which leaves the RHS temp
    // iteration-owned (its own scope frees it). `pool_base` is rank-generic
    // -- at rank 1 the leaf arm just returns `&data[0]`, i.e. `data` itself.
    // G245 (a): an admitted kernel-block rebinding copies the literal's
    // cells into the pool the block's let owns, then frees the literal
    match target, value with
    | LVVar tid, IRVar (rid, _) when (match Map.tryFind rid (kernelMoves ()) with Some (t, _) -> t = tid | None -> false)
                                    && (kernelMoveFrees ()).ContainsKey rid ->
        let (_, n) = (kernelMoves ())[rid]
        let rhsStr = Map.tryFind rid names |> Option.defaultValue ((localVarName rid))
        let frees = (kernelMoveFrees ())[rid] |> String.concat " "
        $"std::copy_n(pool_base({rhsStr}.data), {n}, pool_base({targetStr}.data)); {frees.TrimEnd(';')}"
    | _ ->
    match copyInPlaceAssign target value with
    | Some (_, rid, n) ->
        let rhsStr = Map.tryFind rid names |> Option.defaultValue ((localVarName rid))
        $"std::copy_n(pool_base({rhsStr}.data), {n}, pool_base({targetStr}.data))"
    | None ->
    // Owned move (gap G92): free T's previous pool, then take R's.
    match ownedMoveAssign target value with
    | Some (tid, rid) ->
        (emission ()).Facts.OwnedMoveRenderer (tid, rid) targetStr (Map.tryFind rid names |> Option.defaultValue ((localVarName rid))) (ownedMoveStaticShape target)
    | None ->
        let value = keepAssignedChoice target value
        let store = $"{targetStr} = {(exprToCppCore subst names value)}"
        // a call's array no let names (an assignment inside a range bound): the name just
        // given is the one the function can take it by (Scope.FramePools, gap G710)
        match target, value with
        | LVVar _, IRApp (f, _, _) when (emission ()).Scope.FramePools.IsSome && (rowDestPlanOf f).IsNone ->
            (match ownedCallFree value targetStr, heldKeyOf (inferExprType value) targetStr with
             | "", _ | _, None -> store
             | free, Some key ->
                 match holdToEnd targetStr key None [ free ] with
                 | "" -> store
                 | hold -> $"{store}; {hold.TrimEnd ';'}")
        | _ -> store

/// Generate inline combinator application as an IIFE expression, for `L <@> f`
/// in expression context (not a let RHS or function-body return -- those route
/// through the statement-form genApplyCombinator, which handles every shape).
/// LIMITATION: only the 2-array Cartesian-sum-reduce shape is supported inline;
/// other shapes emit a BLADE_CODEGEN_ERROR sentinel. Fix would be a thin wrapper
/// around genApplyCombinator's statement output (`[&]() { <statements>; return
/// <name>; }()`), deferred since no current test exercises it.

/// The trailing row of one present cell of a compound or sparse array as the
/// Array view every other partial read is: `rowStr` points at its cells, and
/// its length is the trailing axis's, or the wrapper's own stride when only the
/// run knows it -- which needs a wrapper with a lifetime, so a name or a field.
and private tabulatedRowView (elemStr: string) (trailingExtent: IRExpr) (rowStr: string) (arrStr: string) : string =
    let extents =
        match tryEvalIntIR trailingExtent with
        | Some n -> $"nested_array_utilities::static_extents<{n}>::value"
        | None when arrStr |> Seq.forall (fun c -> System.Char.IsLetterOrDigit c || c = '_' || c = '.') ->
            $"&{arrStr}.trailing_stride"
        | None ->
            Blade.Failure.unsupported "the row of a compound or sparse array that has no name, with a length only the run knows, is not supported: bind the array with `let` first"
    $"Array<{elemStr}, 1>{{ {rowStr}, {extents} }}"

/// Where a cell's trailing subscripts stand in its block, `(i1 * e2 + i2) * e3`
/// for two of three axes: `supplied` of them, the free ones innermost and at 0.
/// An extent only the run knows is read from the wrapper, by name (`arrStr`).
and private tabulatedBlockOffset (trailing: IRIndexType list) (arrStr: string) (supplied: string list) : string =
    let extent (d: int) (ix: IRIndexType) =
        match tryEvalIntIR ix.Extent with
        | Some n -> $"{n}UL"
        | None -> $"{arrStr}.trailing_extents[{d}]"
    let subscripts = List.map Some supplied @ List.replicate (trailing.Length - supplied.Length) None
    List.zip (List.indexed trailing) subscripts
    |> List.fold (fun acc ((d, ix), i) ->
        match d, i with
        | 0, Some i -> $"(size_t)({i})"
        | _, Some i -> $"({acc} * {extent d ix} + (size_t)({i}))"
        | _, None -> $"({acc} * {extent d ix})") ""

/// One read or write place in the block of a present cell of a compound or
/// sparse array with SEVERAL trailing axes: the cell at every trailing
/// subscript, or the view over the axes left free: the row that leaves the last
/// one, or a block of two axes and more, whose row pointers the wrapper keeps
/// (block_view). `coordsStr` is the key as a `std::array`.
and private tabulatedBlockAccess (arrTy: IRArrayType) (arrStr: string) (wrapper: string) (coordsStr: string) (supplied: string list) : string =
    let trailing = arrTy.IndexTypes.Tail
    let last = List.last trailing
    if not (plainTrailingAxes trailing) then
        Blade.Failure.unsupported "reading a compound or sparse array by key where a trailing axis is a symmetric group is not supported"
    let named = wrapper |> Seq.forall (fun c -> System.Char.IsLetterOrDigit c || c = '_' || c = '.')
    // (the offset spells the wrapper again for a length only the run knows: one that has no name is read through its block)
    let spellsLengths = named || trailing |> List.forall (fun ix -> (tryEvalIntIR ix.Extent).IsSome)
    let view (subscripts: string list) =
        let subs = subscripts |> List.map (fun i -> $", (size_t)({i})") |> String.concat ""
        let view = $"nested_array_utilities::block_view({arrStr}, {coordsStr}{subs})"
        if flatRows () then $"nested_array_utilities::table_free({view})" else view
    match tabulatedBlockOffset trailing wrapper supplied with
    | _ when not spellsLengths && supplied.Length = trailing.Length ->
        $"{view (List.take (supplied.Length - 1) supplied)}[(size_t)({List.last supplied})]"
    | _ when not spellsLengths -> view supplied
    | offset when supplied.Length = trailing.Length -> $"{arrStr}({coordsStr}, {offset})"
    | offset when supplied.Length = trailing.Length - 1 ->
        let extents =
            match tryEvalIntIR last.Extent with
            | Some n -> $"nested_array_utilities::static_extents<{n}>::value"
            | None -> $"&{wrapper}.trailing_extents[{trailing.Length - 1}]"
        $"Array<{elemTypeToCpp arrTy.ElemType}, 1>{{ {arrStr}.row({coordsStr}) + {offset}, {extents} }}"
    | _ -> view supplied

/// Full tabulated access: snapshot the base, then the key, then trailing
/// indices. A tuple VALUE is not necessarily an IRTuple (checked casts make
/// blocks; lets, calls and variables carry the same tuple type). Never project
/// the original expression repeatedly: its checks and writes execute once.
and private renderFullTabulatedAccess (subst: SubstMap) (names: Map<IRId, string>)
        (arrStr: string) (arrTy: IRArrayType) (rank: int) (key: IRExpr) (trailing: IRExpr list)
        (valueStr: string option) : string =
    let trailingDims = arrTy.IndexTypes.Length - 1
    let elemStr = elemTypeToCpp arrTy.ElemType
    let trailingExtent = arrTy.IndexTypes |> List.last |> _.Extent
    let tupleKey =
        match inferExprType key with
        | IRTTuple ts when ts.Length = rank && ts |> List.forall (fun t -> t <> IRTUnit) -> true
        | IRTTuple _ -> Blade.Failure.unsupported "a tabulated access requires a full key"
        | _ when rank = 1 -> false
        | _ -> Blade.Failure.unsupported "a tabulated access requires a full tuple key"
    if trailing.Length > trailingDims then
        Blade.Failure.unsupported "a tabulated access with more subscripts than the array has axes"
    let dst = avoidUserSpelled "__tab_base"
    let kt = avoidUserSpelled "__tab_key"
    let rhs = avoidUserSpelled "__tab_rhs"
    let tt = avoidUserSpelled "__tab_trail"
    let keyStr =
        match key with
        | IRTuple coords ->
            // C++17 tuple deduction with LIST initialization sequences even
            // failing coordinates left to right (make_tuple arguments do not).
            let parts = coords |> List.map (exprToCppCore subst names) |> String.concat ", "
            $"std::tuple{{ {parts} }}"
        | _ -> exprToCppCore subst names key
    let components =
        [ for i in 0 .. rank - 1 ->
            if tupleKey then $"(size_t)std::get<{i}>({kt})" else $"(size_t)({kt})" ]
        |> String.concat ", "
    let coords = $"std::array<size_t, {rank}>{{ {components} }}"
    let blockNames = trailing |> List.mapi (fun i _ -> avoidUserSpelled ($"__tab_trail{i}"))
    let trailBind, extra =
        match trailing with
        | [] -> "", ""
        | [t] when trailingDims = 1 -> $"auto {tt} = {exprToCppCore subst names t}; ", $", {tt}"
        | ts -> List.map2 (fun n t -> $"auto {n} = {exprToCppCore subst names t}; ") blockNames ts |> String.concat "", ""
    let access =
        if trailingDims > 1 then
            // (the base's wrapper is copied into this lambda: a row view reads a
            // length only the run knows from the original)
            let free = trailing.Length < trailingDims
            tabulatedBlockAccess arrTy dst (if free then arrStr else dst) coords blockNames
        elif trailingDims > trailing.Length then
            // (the base's wrapper is copied into this lambda, so a length only
            // the run knows is read from the original)
            tabulatedRowView elemStr trailingExtent $"{dst}.row({coords})" arrStr
        else $"{dst}({coords}{extra})"
    let before, finish =
        match valueStr with
        | Some v -> $"auto {rhs} = {v}; ", $"{access} = {rhs};"
        | None -> "", $"return {access};"
    $"([&]() {{ {before}auto {dst} = {arrStr}; auto {kt} = {keyStr}; {trailBind}{finish} }}())"

/// The WRITE twin of `renderIndexExpr`'s lazy compact read: an element store
/// `A(t) = v` whose indices fully cover an index list holding at least one
/// compact group (Symmetric / Antisymmetric / Hermitian, arity >= 2). Emitted
/// as a void IIFE: evaluate the value, fold each group (sort + swap parity +
/// strict zero-guard), left-justify to storage coords, push the value through
/// the group's transform -- the read transforms are involutions (identity /
/// negate / conjugate), so the same policy is its own inverse -- and store at
/// the canonical cell. A tuple on a strict diagonal (an antisymmetric implicit
/// zero) stores NOTHING: the cell is not a degree of freedom (formalism 3.4).
/// That rule is exactly what makes the reverse sweep's scatter `__g_a(t) += d`
/// on a compact parameter the adjoint of the signed read -- the sign rides the
/// transform and structural zeros drop -- where the raw subscript wrote the
/// wrong cell or past the end of a shrunken row (heap corruption, ad/041).
/// None for every shape the read subscripts raw (plain arrays, partial
/// covers), so both IRAssign arms fall through to the raw target.
and renderIndexStore (subst: SubstMap) (names: Map<IRId, string>) arr indices (valueStr: string) : string option =
    match inferExprType arr with
    | ArrayElem { IndexTypes = { Extent = IRSparseKeys (SkDomain p) } :: tail }
        when (match indices with
              | IRTuple xs :: rest -> xs.Length = p.Levels.Length && rest.Length = tail.Length && rest.Length <= 1
              | _ -> false) ->
        // A full literal key returns a reference. In particular, the trailing
        // component is an operator() argument, never a dense [] subscript.
        let key, rest = match indices with IRTuple xs :: rest -> xs, rest | _ -> [], []
        let coords = key |> List.map (fun x -> $"(size_t)({exprToCppCore subst names x})") |> String.concat ", "
        let extra = rest |> List.map (fun x -> $", {exprToCppCore subst names x}") |> String.concat ""
        let lhs = exprToCppCore subst names arr
        Some ($$"""{{lhs}}(std::array<size_t, {{key.Length}}>{ {{coords}} }{{extra}}) = {{valueStr}}""")
    | ArrayElem ({ IndexTypes = [ head ] } as arrTy)
        when isCompoundArrayType arrTy && head.IxKind = IxKCompound
             && (match indices with
                 | [IRTuple cs] -> cs.Length = head.Rank && (match classifyCompoundIndexTuple head.Rank cs with CompoundFull -> true | _ -> false)
                 | [_] -> head.Rank = 1
                 | _ -> false) ->
        // G507: a full compound key names stored cells, never a dense ordinal.
        // Bind RHS, base and coordinates in source order, each exactly once.
        let coords = match indices with [IRTuple cs] -> cs | ks -> ks
        let rhs = avoidUserSpelled "__compound_rhs"
        let dst = avoidUserSpelled "__compound_dst"
        let arrStr = exprToCppCore subst names arr
        let keys = coords |> List.map (fun e -> $"(size_t)({exprToCppCore subst names e})") |> String.concat ", "
        Some ($$"""([&]() { auto {{rhs}} = {{valueStr}}; auto {{dst}} = {{arrStr}}; {{dst}}(std::array<size_t, {{head.Rank}}>{ {{keys}} }) = {{rhs}}; }())""")
    | ArrayElem arrTy when isSparseArrayType arrTy || isCompoundArrayType arrTy ->
        match arrTy.IndexTypes, indices with
        | head :: tail, key :: trailing
            when trailing.Length = tail.Length ->
            Some (renderFullTabulatedAccess subst names (exprToCppCore subst names arr) arrTy
                      head.Rank key trailing (Some valueStr))
        | _ -> Blade.Failure.unsupported "a tabulated store requires a full key and all trailing subscripts"
    | ArrayElem arrTy ->
        let slots = arrTy.IndexTypes
        let totalRank = slots |> List.sumBy (fun s -> max 1 s.Rank)
        let anyCompact = slots |> List.exists (fun s -> s.Symmetry <> SymNone && (max 1 s.Rank) >= 2)
        if anyCompact && indices.Length = totalRank then
            // canon_fold<r> has no per-level spelling (see the read's backstop):
            // a write into a wreath pool is refused here rather than emitted
            // as a plain-multiset fold.
            (match slots |> List.tryFind (fun s -> s.Symmetry = SymWreath) with
             | Some ix -> Blade.Failure.unsupported (orbitStorageUnsupported "element write into a wreath pool (renderIndexStore)" (orbitLevelsOf ix))
             | None -> ())
            let arrStr = exprToCppCore subst names arr
            let elemTypeStr = irTypeToCpp arrTy.ElemType
            let idxStrs = indices |> List.map (fun i -> exprToCppCore subst names i) |> Array.ofList
            let sb = System.Text.StringBuilder()
            let mutable cursor = 0
            let mutable groupNum = 0
            let mutable storeParts = []      // C++ subscript pieces in slot order
            let mutable transforms = []      // (parityVar, tfStr) per compact group
            for s in slots do
                let a = max 1 s.Rank
                let these = [ for j in 0 .. a - 1 -> idxStrs[cursor + j] ]
                cursor <- cursor + a
                if s.Symmetry <> SymNone && a >= 2 then
                    let beh = behaviorFor s.Symmetry
                    let strictArg =
                        match beh.Canonicalize () with
                        | CanonSortStrict -> "true"
                        | CanonSort | CanonNone -> "false"
                        | CanonWreathFold ->
                            Blade.Failure.unsupported (orbitStorageUnsupported "element write (canon_fold emission)" (orbitLevelsOf s))
                    let tf =
                        match beh.ReadTransform () with
                        | TfIdentity -> "nested_array_utilities::ReadTransform::Identity"
                        | TfNegateOnSwap -> negateOnSwap arrTy.ElemType
                        | TfConjugateOnSwap -> "nested_array_utilities::ReadTransform::ConjugateOnSwap"
                    let g = groupNum
                    groupNum <- groupNum + 1
                    let coords = these |> List.map (fun c -> $"(size_t)({c})")
                    sb.Append($$"""std::array<size_t,{{a}}> __g{{g}} = { {{(String.concat ", " coords)}} }; """) |> ignore
                    sb.Append($"bool __z{g}; int __p{g} = nested_array_utilities::canon_fold<{a}>(__g{g}, {strictArg}, __z{g}); ") |> ignore
                    sb.Append($"if (__z{g}) return; ") |> ignore
                    sb.Append($"auto __c{g} = nested_array_utilities::canon_left_justify<{a}>(__g{g}, {strictArg}); ") |> ignore
                    for j in 0 .. a - 1 do
                        storeParts <- storeParts @ [ $"[__c{g}[{j}]]" ]
                    transforms <- transforms @ [ ($"__p{g}", tf) ]
                else
                    // arity-1 compact (SymIdx<1> = Idx) or plain slot(s): raw coordinate.
                    for t in these do storeParts <- storeParts @ [ $"[{t}]" ]
            let body = System.Text.StringBuilder()
            // The value first: an accumulate `A(t) = A(t) + d` reads the same
            // (canonicalized) cell, and C++ evaluates an assignment's RHS before
            // its store either way.
            body.Append($"{elemTypeStr} __w = {valueStr}; ") |> ignore
            // A rebindable array name whose subscripts may rebind it: the
            // storage is taken before the coordinates are evaluated, as the
            // dense store takes it (renderAssignExpr; L10, the reviewer's
            // third pass T1) -- the copied wrapper shares the old pool.
            let arrStr =
                if nameReadBeforeWrites arr indices then
                    body.Append($"auto __st = {arrStr}; ") |> ignore
                    "__st"
                else arrStr
            body.Append(sb.ToString()) |> ignore
            let mutable prev = "__w"
            transforms |> List.iteri (fun i (pv, tf) ->
                let outv = $"__tw{i}"
                body.Append($"{elemTypeStr} {outv} = nested_array_utilities::canon_transform<{elemTypeStr}>({prev}, {pv}, {tf}); ") |> ignore
                prev <- outv)
            let store = String.concat "" storeParts
            body.Append($"{arrStr}{store} = {prev};") |> ignore
            Some ($$"""([&]() -> void { {{(body.ToString())}} }())""")
        else None
    | _ -> None

and renderIndexExpr (subst: SubstMap) (names: Map<IRId, string>) arr indices : string =
    // WRITE ORDER (writeOrderedBinds): the array expression is evaluated
    // before the subscripts. Several read forms below evaluate subscripts in
    // statements BEFORE the array (the lazy compact read's coordinate fold,
    // the wreath read's coordinate buffer) or as sibling arguments of one call
    // (a sparse gather), so an array expression that is not an unrebound name
    // is bound first when it, or a subscript, may write and the other side is
    // not inert (`getm(c)(i, j)` with getm writing what i reads). The
    // temporary's number is past every subscript position, so the forms'
    // own `__ord<i>` subscript temporaries never shadow it.
    let flatIdx = indices |> List.collect (function IRTuple cs -> cs | i -> [ i ])
    let arrTemp = $"__ord{flatIdx.Length}"
    // An array a call returns is bound first too where the read is a row of it: the
    // row's text names the array twice, and the call ran twice (gap G1067).
    let rowOfCall =
        (match arr with IRApp (IRObjectFor _, _, _) -> false | IRApp _ | ReadOffCall _ -> true | _ -> false)
        && (match inferExprType arr with
            | ArrayElem at -> indices.Length < arrayRank at && indices |> List.forall (_.IsIRTuple >> not) && subviewAxesOk at indices.Length
            | _ -> false)
    let bindArr = rowOfCall || (not (isUnreboundName arr) && (writeOrderedBinds (arr :: flatIdx)).Contains 0)
    let arrRendered = exprToCppCore subst names arr
    let arrStr = if bindArr then arrTemp else arrRendered
    // Lazy sign-on-read: a compact-group (Symmetric/Antisymmetric/Hermitian,
    // arity >= 2) index whose SOLE slot is fully covered by the indices may be
    // NON-CANONICAL (e.g. A[5][2] on an upper-triangular store). Emit
    // fold-fetch-transform instead of a raw subscript: sort the index tuple
    // (tracking parity), detect implicit-zero (strict diagonal), left-justify
    // to storage coords, fetch, apply the class's read transform (identity /
    // negate-on-swap / conjugate-on-swap) via IIndexTypeBehavior. Fires ONLY
    // for compact-group random access; iteration reads (canonical by
    // construction) keep the raw subscript to stay zero-overhead.
    let rawSubscript () =
        let idxStr = indices |> List.map (fun i -> $"[{(exprToCppCore subst names i)}]") |> String.concat ""
        $"{arrStr}{idxStr}"
    // OrbIdx (depth >= 2) subscript -- docs/plan-orbidx-decompaction.md section 2's
    // read at an ARBITRARY raw tuple:
    //     dense[t] = 0                                if canon(t) is zero-set
    //              = chi(t) * pool[orb_rank(canon(t))] otherwise
    // Emitted as an instantiation of `orb_read<T, Levels...>`, NOT an extension
    // of `canon_fold`: canon_fold<r> is ONE flat sort with no per-level-fold
    // spelling (sorting all prod(ri) coords together maps distinct orbits onto
    // one canonical tuple with a meaningless parity -- the PRODUCT of per-level
    // signs is `orb_canon`'s job). orb_read is already written and CHECKED
    // (`blade test orbwreath`/`orbrank`), and the levels are compile-time
    // constants, so instantiating it is free. The pool is a bare `T*`
    // (genWreathApply's `new T[cells]`), exactly orb_read's first parameter.
    //
    // Emits ONLY for a sole wreath slot at FULL arity, RAISES for every other
    // shape (a None would fall through to `rawSubscript`, emitting `W[i][j]`
    // into a flat pool -- a plausible address, silently wrong). TypeCheck
    // refuses every other shape, so reaching here is an internal routing break.
    let wreathRead () : string option =
        match inferExprType arr with
        | ArrayElem arrTy when arrTy.IndexTypes |> List.exists (fun ix -> ix.Symmetry = SymWreath) ->
            let bail (why: string) =
                let ix = arrTy.IndexTypes |> List.find (fun ix -> ix.Symmetry = SymWreath)
                raise (Blade.Diagnostics.BladeDiagnosticException
                        (Blade.Diagnostics.Codes.iceCodegen
                            ($"internal: a wreath subscript reached codegen in an unsupported shape ({why}) -- OrbIdx{(ppOrbitLevels (orbitLevelsOf ix))} spans {(max 1 ix.Rank)} raw axes and takes exactly that many flat coordinates; TypeCheck should have refused this")))
            (match arrTy.IndexTypes with
             | [ ix ] ->
                 let axes = max 1 ix.Rank
                 if indices |> List.exists (_.IsIRTuple) then
                     bail "a tuple index"
                 elif indices.Length <> axes then
                     bail ($"{indices.Length} coordinates")
                 else
                     let elemStr = elemTypeToCpp arrTy.ElemType
                     let levelArgs = orbLevelArgs (orbitLevelsOf ix)
                     let nStr = exprToCppCore subst names (orbitBaseExtent ix)
                     let coordBuf = "__orbrd"
                     let coordInit =
                         indices
                         |> List.map (fun i -> $"(int)({(exprToCppCore subst names i)})")
                         |> String.concat ", "
                     Some ($"([&]() -> {elemStr} {{ int {coordBuf}[{axes}] = {{ {coordInit} }}; return orbit_wreath_utilities::orb_read<{elemStr}, {levelArgs}>({arrStr}, {coordBuf}, (int)({nStr})); }}())")
             | _ -> bail "a wreath group combined with other index slots")
        | _ -> None
    let lazyCompactRead () : string option =
        match inferExprType arr with
        | ArrayElem arrTy ->
            // Generalized lazy read: the index-type list may contain multiple
            // compact groups (e.g. an interior antisym decompact result
            // AntisymIdx<2> -> Idx -> AntisymIdx<2>) interleaved with plain
            // freed slots. Each compact group folds INDEPENDENTLY (own
            // canon_fold/zero-guard/left-justify/transform); plain slots pass
            // through. Fires only when at least one slot is compact AND the
            // indices fully cover the index list; otherwise raw subscript.
            let slots = arrTy.IndexTypes
            let totalRank = slots |> List.sumBy (fun s -> max 1 s.Rank)
            let anyCompact = slots |> List.exists (fun s -> s.Symmetry <> SymNone && (max 1 s.Rank) >= 2)
            // The fold below is canon_fold, whose rank-2/3 instances are a
            // compare-exchange network (no out-of-line std::sort; bench
            // G3b, review M2). The fetch stays the nested walk
            // `t[c0][c1][c2]`: a FLAT pool offset of the sorted tuple
            // (`canon_off2` / `canon_off3`, exact and exhaustively checked
            // in cpp/alloc_layout_tests.cpp) was built and MEASURED slower
            // on both bench shapes at full size, serial, interleaved medians
            // (comoment3 rank 3: 50.1 vs 44.2 ms; pairkernel rank 2: 55.4
            // vs 52.6 ms) -- the binomial arithmetic costs more than two
            // L1-resident row-pointer loads g++ already schedules around.
            if anyCompact && indices.Length = totalRank then
                let elemTypeStr = irTypeToCpp arrTy.ElemType
                let idxStrs = indices |> List.map (fun i -> exprToCppCore subst names i) |> Array.ofList
                // WRITE ORDER (writeOrderedBinds): the compact groups' coordinates
                // are evaluated in the statements below and the plain slots' in
                // the fetch after them -- and a zero-set tuple returns before the
                // fetch -- so a subscript that may write is evaluated first, in
                // written order with every subscript before it, into `__ord<i>`.
                // So is a PLAIN slot's subscript that may FAIL (not
                // orderFreeComponent): the zero-set return skipped it, and the
                // read completed where every other lane fails (RULING.md R3: no
                // lane may lose a failure; which of two failures comes first is
                // R2, so only the skipped ones are moved).
                let ordBinds =
                    let live = writeOrderLive indices
                    let plainPositions =
                        slots
                        |> List.collect (fun s ->
                            let a = max 1 s.Rank
                            List.replicate a (not (s.Symmetry <> SymNone && a >= 2)))
                        |> List.indexed |> List.filter snd |> List.map fst |> Set.ofList
                    let failing =
                        live
                        |> List.filter (fun (i, p) -> plainPositions.Contains i && not (orderFreeComponent p))
                        |> List.map fst |> Set.ofList
                    Set.union (writeBindsThroughLast live) failing
                let ordDecls =
                    ordBinds |> Seq.map (fun i -> $"auto __ord{i} = {idxStrs[i]}; ") |> String.concat ""
                for i in ordBinds do idxStrs[i] <- $"__ord{i}"
                // Walk slots, consuming arity indices each. For compact groups
                // emit fold-locals; collect (fetchSubParts, transformChain).
                let sb = System.Text.StringBuilder()
                let mutable cursor = 0
                let mutable groupNum = 0
                let mutable fetchParts = []      // C++ subscript pieces in slot order
                let mutable transforms = []      // (parityVar, tfStr) per compact group
                let mutable ok = true
                for s in slots do
                    let a = max 1 s.Rank
                    let these = [ for j in 0 .. a - 1 -> idxStrs[cursor + j] ]
                    cursor <- cursor + a
                    if s.Symmetry <> SymNone && a >= 2 then
                        let beh = behaviorFor s.Symmetry
                        let strictArg =
                            match beh.Canonicalize () with
                            | CanonSortStrict -> "true"
                            | CanonSort | CanonNone -> "false"
                            // canon_fold<r> is ONE flat sort with a strict flag;
                            // it has no spelling for a per-level fold, and
                            // emitting "false" here would silently canonicalize
                            // a wreath tuple as a plain multiset. The real read
                            // is `wreathRead` above (an `orb_read`
                            // instantiation), which runs FIRST; reaching here
                            // means a wreath slot appeared in a shape that read
                            // declines -- combined with other slots, or at the
                            // wrong arity -- which TypeCheck refuses. Backstop.
                            | CanonWreathFold ->
                                Blade.Failure.unsupported (orbitStorageUnsupported "lazy compact read (canon_fold emission)"
                                                                             (orbitLevelsOf s))
                        let tf =
                            match beh.ReadTransform () with
                            | TfIdentity -> "nested_array_utilities::ReadTransform::Identity"
                            | TfNegateOnSwap -> negateOnSwap arrTy.ElemType
                            | TfConjugateOnSwap -> "nested_array_utilities::ReadTransform::ConjugateOnSwap"
                        let g = groupNum
                        groupNum <- groupNum + 1
                        // (size_t) per coordinate: a lambda parameter or a
                        // window centre `(w + k)` is int64-typed, and a bare
                        // int64 in this brace-init is a narrowing error
                        // (-Werror=narrowing) -- the halo read of a symmetric
                        // source's row (tests/corpus/loops/211) never compiled.
                        let coords = these |> List.map (fun c -> $"(size_t)({c})")
                        sb.Append($$"""std::array<size_t,{{a}}> __g{{g}} = { {{(String.concat ", " coords)}} }; """) |> ignore
                        sb.Append($"bool __z{g}; int __p{g} = nested_array_utilities::canon_fold<{a}>(__g{g}, {strictArg}, __z{g}); ") |> ignore
                        sb.Append($"if (__z{g}) return {elemTypeStr}(); ") |> ignore
                        sb.Append($"auto __c{g} = nested_array_utilities::canon_left_justify<{a}>(__g{g}, {strictArg}); ") |> ignore
                        for j in 0 .. a - 1 do
                            fetchParts <- fetchParts @ [ $"[__c{g}[{j}]]" ]
                        transforms <- transforms @ [ ($"__p{g}", tf) ]
                    elif s.Symmetry <> SymNone && a = 1 then
                        // arity-1 compact (e.g. SymIdx<1> = Idx): no fold.
                        fetchParts <- fetchParts @ [ $"[{these[0]}]" ]
                    else
                        // plain slot(s): pass each index through directly.
                        for t in these do fetchParts <- fetchParts @ [ $"[{t}]" ]
                if not ok then None
                else
                    let fetch = String.concat "" fetchParts
                    // chain transforms: v0 = transform(base, p0); v1 = transform(v0,p1); ...
                    let body = System.Text.StringBuilder()
                    body.Append(ordDecls) |> ignore
                    body.Append(sb.ToString()) |> ignore
                    body.Append($"{elemTypeStr} __v = {arrStr}{fetch}; ") |> ignore
                    match transforms with
                    | [] ->
                        // No real fold happened (shouldn't reach: anyCompact true) -- return raw.
                        body.Append("return __v;") |> ignore
                    | _ ->
                        let mutable prev = "__v"
                        transforms |> List.iteri (fun i (pv, tf) ->
                            let outv = $"__tv{i}"
                            body.Append($"{elemTypeStr} {outv} = nested_array_utilities::canon_transform<{elemTypeStr}>({prev}, {pv}, {tf}); ") |> ignore
                            prev <- outv)
                        body.Append($"return {prev};") |> ignore
                    Some ($$"""([&]() -> {{elemTypeStr}} { {{(body.ToString())}} }())""")
            else None
        | _ -> None
    // Compound tuple indexing (formalism 4.5): when `arr` is a Compound<T,RANK>
    // and the first index is a tuple, the tuple's coords gather through the
    // compound's linearize rather than a peel chain.
    //   full (j = k): no trailing -> arr({coords}) scalar; trailing all given
    //     -> arr({coords}, trail) scalar; trailing remain -> an Array view over
    //     arr.row({coords}) (tabulatedRowView).
    //   partial (j < k): reconstituted by one of four runtime helpers
    //     (window / gather x dense / compound), dispatched on prefix-ness and
    //     residual rank -- see CompoundPartial. Trailing dims + partial read
    //     stays gated (hard error).
    let compoundRead () : string option =
        match inferExprType arr with
        | ArrayElem arrTy when isCompoundArrayType arrTy || isSparseArrayType arrTy ->
            // Tabulated-head read: CompoundIdx and SparseIdx share the tuple
            // application form and the full-read emission; they differ ONLY in
            // the partial-index reconstitution (compound has the zero-copy
            // prefix/window family; sparse is always a gather).
            let isSparse = isSparseArrayType arrTy
            let headKind ix = ix.IxKind = IxKCompound || ix.IxKind = IxKSparse
            // Rank-1 tabulated scalar sugar: `C(i)` on a rank-1 head
            // (the filtered-set case) is the 1-tuple read `C((i))` --
            // there is no way to even WRITE a 1-tuple literal at the
            // surface, so the scalar spelling is the canonical one.
            // Normalize to the tuple path; without this it fell to the
            // raw-subscript peel (`C[i]`), which Compound cannot compile.
            let k1 =
                arrTy.IndexTypes
                |> List.tryFind headKind
                |> Option.map (_.Rank)
            let indices =
                match k1, indices with
                | Some 1, first :: rest when (match inferExprType first with IRTTuple _ -> false | _ -> true) ->
                    IRTuple [first] :: rest
                | _ -> indices
            match indices with
            | (IRTuple coords) :: trailingIdxs ->
                let k =
                    arrTy.IndexTypes
                    |> List.tryFind headKind
                    |> Option.map (_.Rank)
                    |> Option.defaultValue coords.Length
                let trailingDims =
                    match arrTy.IndexTypes with
                    | _ :: rest -> rest
                    | [] -> []
                match classifyCompoundIndexTuple k coords with
                | CompoundPartial (pinned, freePos) ->
                    // Partial (wildcard/short-tuple) indexing is a SPARSE-only
                    // feature: sparse partials are ALWAYS gathers (the key
                    // table is insertion-ordered, no lex-sorted contiguity for
                    // a prefix window), keyed on residual rank + trail. A
                    // COMPOUND head can no longer produce a partial tuple
                    // (validateTabulatedIndex rejects the forms), so reaching
                    // the compound arm here is an internal invariant break.
                    let j = pinned.Length
                    let residualRank = freePos.Length
                    if not isSparse then
                        raise (Blade.Diagnostics.BladeDiagnosticException (Blade.Diagnostics.Codes.backendLimit Blade.Ast.noSpan "internal: a partial compound index tuple reached codegen -- partial/wildcard reads on CompoundIdx were removed (use SparseIdx); the typecheck flat-subscript packing should have made this unreachable"))
                    elif not (List.isEmpty trailingIdxs) then
                        raise (Blade.Diagnostics.BladeDiagnosticException (Blade.Diagnostics.Codes.backendLimit Blade.Ast.noSpan ("Partial sparse indexing combined with a SUPPLIED trailing index is not yet supported; leave the trailing dim free (omit it or write `_`), or index the residual separately (let r = S((...)); r(...)).")))
                    elif trailingDims.Length > 1 && not (plainTrailingAxes trailingDims) then
                        Blade.Failure.unsupported "a partial read of a sparse array where a trailing axis is a symmetric group is not supported"
                    else
                        let elemStr = elemTypeToCpp arrTy.ElemType
                        // (size_t) casts: coordinate exprs are int64-typed at
                        // the Blade level; a bare int64 VARIABLE inside a
                        // std::array<size_t,J> brace-init is a narrowing
                        // error (literals are exempt as constant exprs).
                        let pinnedVals = pinned |> List.map (fun (_, c) -> $"(size_t)({(exprToCppCore subst names c)})")
                        let pinnedArr = $"""std::array<size_t, {j}>{{{(String.concat ", " pinnedVals)}}}"""
                        let posArr =
                            $"""std::array<size_t, {j}>{{{(pinned |> List.map (fst >> string) |> String.concat ", ")}}}"""
                        // Producer paired with its teardown in ONE table
                        // (sparseGatherRoutines); a let binding registers the
                        // matching scope-exit free (partialSparseGatherTeardown).
                        let (fn, _) = sparseGatherRoutines residualRank trailingDims.Length
                        let gathered = $"nested_array_utilities::{fn}<{elemStr}, {k}, {j}>({arrStr}, {pinnedArr}, {posArr})"
                        Some (if flatRows () && residualRank = 1 && not trailingDims.IsEmpty then $"nested_array_utilities::without_table({gathered})" else gathered)
                | CompoundFull ->
                    // j = k: full index. (size_t) casts are needed because an
                    // int64-typed coordinate VARIABLE (e.g. a lifted-lambda
                    // param) is a narrowing error in a std::array<size_t>
                    // brace-init (literals and size_t loop vars are exempt).
                    let coordRaw = coords |> List.map (exprToCppCore subst names)
                    let coordArrOf (raw: string list) =
                        $"""std::array<size_t, {k}>{{{(raw |> List.map (fun c -> $"(size_t)({c})") |> String.concat ", ")}}}"""
                    let coordArr = coordArrOf coordRaw
                    if List.isEmpty trailingDims then
                        // No trailing dims: scalar cell.
                        Some ($"{arrStr}({coordArr})")
                    elif trailingDims.Length > 1 then
                        // WRITE ORDER (writeOrderedBinds): the coordinates, then
                        // the trailing subscripts, arguments of one call.
                        let parts = coords @ trailingIdxs
                        let rendered = coordRaw @ (trailingIdxs |> List.map (exprToCppCore subst names))
                        let access (ps: string list) =
                            tabulatedBlockAccess arrTy arrStr arrStr (coordArrOf (List.take coords.Length ps)) (List.skip coords.Length ps)
                        let binds = writeOrderedBinds parts
                        if binds.IsEmpty then Some (access rendered)
                        else Some (renderWriteOrdered binds rendered access)
                    elif trailingIdxs.Length >= trailingDims.Length then
                        // The trailing dim supplied: scalar via operator() with
                        // the trailing index as the offset.
                        let trailStr =
                            match trailingIdxs with
                            | t :: _ -> exprToCppCore subst names t
                            | [] -> "0"
                        // WRITE ORDER (writeOrderedBinds): the coordinate array and
                        // the trailing offset are two arguments of one call.
                        let trailParts = match trailingIdxs with t :: _ -> [ t ] | [] -> []
                        let binds = writeOrderedBinds (coords @ trailParts)
                        if binds.IsEmpty then Some ($"{arrStr}({coordArr}, {trailStr})")
                        else
                            let rendered = coordRaw @ (if trailParts.IsEmpty then [] else [ trailStr ])
                            Some (renderWriteOrdered binds rendered (fun ps ->
                                let t = if trailParts.IsEmpty then "0" else List.last ps
                                $"{arrStr}({(coordArrOf (List.take coords.Length ps))}, {t})"))
                    else
                        // The trailing dim left free: the row view.
                        Some (tabulatedRowView (elemTypeToCpp arrTy.ElemType) trailingDims.Head.Extent
                                  $"{arrStr}.row({coordArr})" arrStr)
            | key :: trailingIdxs ->
                // The key is a tuple VALUE (a checked cast makes a block; a let, a call or a
                // variable carries one): bound once, then projected.
                match k1, inferExprType key with
                | Some k, IRTTuple ts when ts.Length = k ->
                    Some (renderFullTabulatedAccess subst names arrStr arrTy k key trailingIdxs None)
                | _ -> Blade.Failure.unsupported "a tabulated access requires a full tuple key"
            | [] -> None
        | _ -> None
    // Plain dense PARTIAL positional read in EXPRESSION position: `A(i)` with
    // fewer subscripts than the rank denotes a row/slab sub-view, but the raw
    // subscript `A[i]` is `operator[]` -> `data[i]`, a bare pointer that has
    // lost `.extents` -- a type error or silently shape-less value wherever the
    // residual is consumed as an array. Emit the same sub-view aggregate the
    // BINDING path builds (densePartialSubview) as a prvalue instead: data
    // steps through the consumed leading dims, extents shifts past them.
    // Same scoping as the binding path (subviewAxesOk): plain consumed axes,
    // residual axes plain or WHOLE compact groups; compound reads go through
    // compoundRead above, and ragged rows / a subscript into a compact group
    // must NOT be re-wrapped (their axes fail the predicate).
    //
    // Deliberately NOT gated on `ix.Kind = SDimension`: an index record's Kind
    // is a statement about ONE apply (S = this apply's grid iterates it, T =
    // this apply's kernel contributed it), never about the value's storage --
    // see reSDimOperand's doc in TypeCheck. An array a kernel RETURNED carries
    // inherited TDimension stamps, and its rows are exactly as rectangular as
    // anyone else's; gating on Kind sent `G(j)` of such a G (the leading-axis
    // fold's step slice) to the raw `data[j]` pointer, which then failed g++ in
    // every consuming position (call argument, apply operand, let binding).
    // A CONSUMED (leading, subscripted-through) axis may also be GROUP-OUTER:
    // the rectangular grid a grouped apply returns is a dense pool whose
    // extents[0] is the group count, so `data[j]` / `extents + 1` are exact.
    // RESIDUAL axes must stay plain -- a surviving ragged member axis means
    // the row shapes differ and the aggregate would lie.
    let densePartialSubviewExpr () : string option =
        if List.isEmpty indices
           || indices |> List.exists (_.IsIRTuple) then None
        else
            // Residual axes may also be WHOLE compact groups (subviewAxesOk):
            // `T(r)` of `Idx<m>, SymIdx<2, n>` is the packed row the group's
            // own reads address.
            match inferExprType arr with
            | ArrayElem arrTy when subviewAxesOk arrTy indices.Length ->
                let residTy = { arrTy with IndexTypes = List.skip indices.Length arrTy.IndexTypes }
                let subscripts =
                    indices
                    |> List.map (fun i -> $"[{(exprToCppCore subst names i)}]")
                    |> String.concat ""
                Some (blockView residTy $"{arrStr}.data{subscripts}" $"{arrStr}.extents + {indices.Length}")
            | _ -> None
    let read =
        match compoundRead () with
        | Some code -> code
        | None ->
            // The wreath read runs BEFORE the compact fold: a wreath slot passes
            // lazyCompactRead's `anyCompact` test (it IS packed) and would reach
            // canon_fold's per-level backstop, which has no spelling for it.
            (match wreathRead () with
             | Some code -> code
             | None ->
                match lazyCompactRead () with
                | Some code -> code
                | None ->
                    match densePartialSubviewExpr () with
                    | Some code -> code
                    | None -> rawSubscript ())
    if bindArr then $"([&]() {{ auto {arrTemp} = {arrRendered}; return {read}; }}())" else read


and renderMatchExpr (subst: SubstMap) (names: Map<IRId, string>) scrutinee cases : string =
    // A match compiles to a chain of ternaries, one arm each --
    // `(test ? bound : rest)` -- bottoming out in the non-exhaustive abort.
    // What each arm contributes comes from ONE recursive pattern compiler
    // (`patCompile`) rather than a per-constructor emitter, which is exactly
    // what makes NESTED patterns work: the emitter this replaced only ever
    // looked one level down, so `((a, b), c)` bound nothing and rendered its
    // body against dangling names, `head :: tail` fell into a catch-all that
    // did the same, and a struct pattern read a real C++ struct with
    // `std::get<i>`. All three typechecked cleanly and died at g++ -- and the
    // interpreter handled all three correctly, so each was also a live twin
    // divergence.
    let scrutText = exprToCppCore subst names scrutinee
    let scrutTy = inferExprType scrutinee
    // THE SCRUTINEE IS EVALUATED ONCE, before any arm is tried. Its text stands
    // in every test and binder of the chain (and in none, for `| _ ->`), so
    // `match tick() with` ran tick zero, one or several times. Only an
    // expression whose reading twice, or not at all, nobody can tell stays in
    // place: a literal, or a name no guard may write.
    // WALKER: whitelist -- names, literals and their members, tuples of them; default false = "bound to a local first", which is always right
    let rec plainRead (e: IRExpr) =
        match e with
        | IRVar _ | IRParam _ | IRLit _ -> true
        | IRTupleProj (b, _, _) | IRFieldAccess (b, _) -> plainRead b
        | IRTuple es -> es |> List.forall plainRead
        | _ -> false
    let guardWrites = cases |> List.exists (fun c -> match c.Guard with Some g -> exprMayWrite g | None -> false)
    let bindScrut = not scrutinee.IsIRLit && (guardWrites || not (plainRead scrutinee))
    let scrut = if bindScrut then avoidUserSpelled "__scrut" else scrutText
    // A match of STATEMENTS (`| 1 -> { a(1) = 1.0 }`, a call returning nothing):
    // every operand of the chain is a `void` expression, the abort included.
    let statement = isUnitValue (IRMatch (scrutinee, cases))
    // The non-exhaustive panic IIFE, typed as the MATCH RESULT rather than a
    // hardcoded double: as a ternary operand it participates in the chain's
    // common type, so a double-typed abort on an Int64-valued match poisoned
    // the whole chain to double and died as a g++ -Werror=float-conversion --
    // making BL8002 unreachable for every non-double element type. `return
    // {};` value-initializes whatever the type is (the panic never returns;
    // C++ just needs the statement).
    let abortExpr =
        if statement then $$"""([&]() { blade_rt::panic("BL8002", "Blade: non-exhaustive match", {{declPanicArgs ()}}); }())""" else
        let retTyStr =
            match cases |> List.tryHead with
            | Some c ->
                (match inferExprType c.Body with
                 | ArrayElem arr -> cppArrayTypeStr arr
                 | IRTInfer _ -> "double"
                 | t -> irTypeToCpp t)
            | None -> "double"
        $$"""([&]() -> {{retTyStr}} { blade_rt::panic("BL8002", "Blade: non-exhaustive match", {{declPanicArgs ()}}); return {}; }())"""

    let mergeParts (parts: (string list * (IRId * string * string) list) list) =
        (parts |> List.collect fst, parts |> List.collect snd)

    /// The `n` slot accesses of one access, each with its own type where one
    /// is recoverable. A struct is read by declared field NAME -- `std::get<i>`
    /// on a real C++ struct is not valid C++, which is how a struct pattern
    /// used to reach g++.
    let slotsOf (access: string) (ty: IRType option) (n: int) : (string * IRType option) list =
        match ty |> Option.bind IR.tryLookupStructFields with
        | Some flds when flds.Length = n ->
            flds |> List.map (fun (fn, t) -> ($"{access}.{(fieldCppName fn)}", Some t))
        | _ ->
            match ty with
            | Some (IRTTuple ts) when ts.Length = n ->
                ts |> List.mapi (fun i t -> ($"std::get<{i}>({access})", Some t))
            | _ -> [ for i in 0 .. n - 1 -> ($"std::get<{i}>({access})", None) ]

    /// Compile ONE pattern against a C++ access expression whose IR type is
    /// `ty` (`None` where the type is not recoverable at that depth) into
    ///
    ///   - `tests` -- boolean conjuncts, all of which must hold, in
    ///     short-circuit order: a variant's tag test is emitted BEFORE any
    ///     conjunct that reads its payload, so `&&` keeps the payload read on
    ///     the alternative that actually holds it;
    ///   - `binds` -- `(id, name, initializer)` declarations, in order, run
    ///     only once every test has passed.
    ///
    /// Composition over sub-patterns is the whole point; the three shapes
    /// this file used to get wrong are just its three recursive cases. Only
    /// three decisions consult `ty` at all -- tuple-vs-struct slot access, a
    /// cons tail's arity, and the type handed to the next level down -- and a
    /// struct PATTERN carries its own type name, so it needs none of them.
    let rec patCompile (access: string) (ty: IRType option) (pat: IRPattern)
            : string list * (IRId * string * string) list =
        match pat with
        | IRPatWild -> ([], [])
        | IRPatVar id -> ([], [ (id, $"__match_{id}", access) ])
        | IRPatLit lit -> ([ $"{access} == {(litToCpp lit)}" ], [])
        | IRPatStruct (typeName, fieldPats) ->
            // BY NAME. The declared field list is consulted only to TYPE the
            // sub-pattern; the access itself is `.field`, so a pattern that
            // lists fields out of declaration order still reads the right
            // ones -- positional lowering used to bind every one of them to
            // the wrong slot.
            let declared = IR.tryLookupStructFieldsByName typeName
            fieldPats
            |> List.map (fun (fname, fpat) ->
                let fty =
                    declared
                    |> Option.bind (List.tryFind (fun (n, _) -> n = fname))
                    |> Option.map snd
                patCompile $"{access}.{(fieldCppName fname)}" fty fpat)
            |> mergeParts
        | IRPatTuple pats -> patCompileSlots (slotsOf access ty pats.Length) pat
        | IRPatCons _ ->
            // TUPLES ONLY, deliberately -- the interpreter's cons arm matches
            // `VTuple` and nothing else, so a struct scrutinee here must fall
            // through to the next arm rather than get decomposed by declared
            // field order. `slotsOf` would happily hand back those fields.
            match ty with
            | Some (IRTTuple ts) when ts.Length >= 2 ->
                patCompileSlots (slotsOf access ty ts.Length) pat
            | _ ->
                // A parameter pack still spelled as one at codegen was never
                // specialized (`let head :: tail = A` is the shape the
                // monomorphizer knows), and a one-slot or non-tuple scrutinee
                // has no remainder to bind. Refuse by name rather than emit a
                // body over dangling identifiers, which is what the
                // pre-rewrite catch-all did.
                ([ exprError "cons pattern (head :: tail) in a match needs a tuple scrutinee with at least two slots; destructure a parameter pack with a let binding instead" ], [])
        | IRPatVariant (ctorIdent, _, innerOpt, isEnum) ->
            let ctorName = ctorCppName ctorIdent
            let test =
                if isEnum then $"{access} == {ctorName}"
                else $"std::holds_alternative<{ctorName}_T>({access})"
            match innerOpt with
            | None -> ([ test ], [])
            | Some inner ->
                // The tag test leads, so the payload read below it is
                // short-circuited away on every other alternative.
                let (ts, bs) = patCompile $"std::get<{ctorName}_T>({access}).value" None inner
                (test :: ts, bs)

    /// Compile a pattern against a RUN of slots rather than a single access.
    /// Both the tuple arm and a cons TAIL land here, which is what keeps
    /// `h :: (a, b)` reading `std::get<1>` and `std::get<2>` of the original
    /// instead of rebuilding an intermediate tuple and immediately taking it
    /// apart again (once per leaf, nested -- an exponential in cons depth).
    and patCompileSlots (slots: (string * IRType option) list) (pat: IRPattern)
            : string list * (IRId * string * string) list =
        match pat with
        | IRPatWild -> ([], [])
        | IRPatTuple pats when pats.Length = slots.Length ->
            List.zip slots pats
            |> List.map (fun ((a, t), p) -> patCompile a t p)
            |> mergeParts
        | IRPatCons (headPat, tailPat) when slots.Length >= 2 ->
            let (headAcc, headTy) = slots.Head
            mergeParts [ patCompile headAcc headTy headPat
                         patCompileSlots slots.Tail tailPat ]
        | _ ->
            // The pattern wants the run as ONE value (a binder, a literal, a
            // variant). Blade has no 1-tuple -- `(x)` IS `x` -- so a
            // single-slot run is its bare element; that is the same rule
            // `let head :: tail` applies (Lowering's `subBindingValue`) and
            // the one TypeCheck types the leaf by.
            match slots with
            | [ (a, t) ] -> patCompile a t pat
            | _ ->
                let acc =
                    $"""std::make_tuple({(slots |> List.map fst |> String.concat ", ")})"""
                let ty =
                    if slots |> List.forall (fun (_, t) -> Option.isSome t)
                    then Some (IRTTuple (slots |> List.map (snd >> Option.get)))
                    else None
                patCompile acc ty pat

    /// One arm, given the code for everything after it. `rest` appears twice
    /// when an arm has BOTH a refutable pattern and a guard (either failure
    /// falls through to the same place); the emitter this replaced had the
    /// same shape, and match chains are short.
    let renderArm (case: IRMatchCase) (restStr: string) : string =
        let (tests, allBinds) = patCompile scrut (Some scrutTy) case.Pattern
        let names' = allBinds |> List.fold (fun acc (id, name, _) -> Map.add id name acc) names
        let bodyStr =
            if statement then $"([&]() {{ {renderUnitStmts subst names' case.Body} }}())"
            else functionArm (cases |> List.map _.Body) (exprToCppArm subst names' case.Body)
        // The guard runs AFTER the binders (it may read them) and falls
        // through to the next arm when false -- on the last arm that is the
        // abort. A guard on a variant arm used to be dropped on the floor
        // here, taking the arm unconditionally.
        let guardStr = case.Guard |> Option.map (exprToCppArm subst names')
        let guarded =
            match guardStr with
            | Some g -> $"({g} ? {bodyStr} : {restStr})"
            | None -> bodyStr
        let binds =
            match case.Pattern with
            | IRPatVar _ ->
                // A TOP-LEVEL binder nobody reads emits neither a declaration
                // nor the IIFE that would carry it, so `| x -> 1` stays the
                // bare body it has always been. "Reads" is decided on the
                // RENDERED text: the body's own references miss a lambda's
                // captures and the extents its types carry (`| n ->
                // reduce(0..n, (+))`), which left the name undeclared (G433).
                allBinds |> List.filter (fun (_, name, _) ->
                    containsIdentToken bodyStr name || (guardStr |> Option.exists (fun g -> containsIdentToken g name)))
            | _ -> allBinds
        let bound =
            if List.isEmpty binds then guarded
            else
                let decls =
                    binds |> List.map (fun (_, n, init) -> $"auto {n} = {init}") |> String.concat "; "
                $$"""[&]() { {{decls}}; return {{guarded}}; }()"""
        if List.isEmpty tests then bound
        else $"""({(String.concat " && " tests)} ? {bound} : {restStr})"""

    let rec genCase (cs: IRMatchCase list) : string =
        match cs with
        | [] -> abortExpr
        | case :: rest -> renderArm case (genCase rest)
    if not bindScrut then genCase cases
    else
        // `int64_t`, never `auto`, for an Int64 (a folded extent renders `4L`,
        // a 32-bit `long` on Windows)
        let declTy = match scrutTy with AnyPrimElem ETInt64 -> "int64_t" | _ -> "auto"
        $"([&]() {{ {declTy} {scrut} = {scrutText}; return {genCase cases}; }}())"


/// The fused fold `reduce(y * y, (+))` of compaction fusion
/// (Blade.Optimize.planCompactionFusion, B4a/c), as an IIFE: the BL8003 empty
/// check of the unseeded fold at the fold's own declaration, then
///
///   * the accumulator the compaction pass fed (B4c), when it published one;
///   * licensed: `blade_fold::sq<double, K>` over `y.data`'s m cells -- the
///     K-lane self-dot tree, no square pool;
///   * otherwise the unseeded serial chain from the first kept square, in
///     kept order, each product rounded before its add (a stored product is).
///
/// Shared by the expression form (renderReduceExpr) and the statement form
/// (genReduceBinding), which differ only in where the value lands.
and renderCompactionFold (names: Map<IRId, string>) (plan: Blade.Optimize.CompactionFoldPlan) (kernelExpr: IRExpr) : string =
    let y = Map.tryFind plan.CompoundId names |> Option.defaultValue plan.CompoundName
    let m = $"{y}.idx->cardinality"
    let guard = $"if ({m} == 0) {{ blade_rt::panic(\"BL8003\", \"reduce: empty array, no reduction possible\", {(declPanicArgs ())}); }} "
    match resolveCallable kernelExpr with
    | Some callable when callable.Params.Length = 2 ->
        let where = $"reduce over `{y}`'s compact buffer (compaction fusion: no `{y} * {y}` pool)"
        match plan.EmittedCpp.Value with
        | Some acc ->
            recordFoldForm "" (serialFoldForm ()) $"{where}; the chain was fed inside `{y}`'s compaction pass"
            $"[&]() {{ {guard}return {acc}; }}()"
        | None ->
        (foldLanesUsedCell ()).Value <- true
        if fpReassocEnabled () && foldReorderLicensed callable then
            let k = foldVecLanes VecSq
            recordFoldForm "" (foldVecLabel VecSq k) where
            let call = foldVecCall "double" k VecSq [ y + ".data" ] m
            $"[&]() {{ {guard}return {call}; }}()"
        else
            recordFoldForm "" (if foldReorderLicensed callable then serialFoldForm () else unlicensedFoldForm callable) where
            let (wrapperCode, wname) = genCallableWrapper names "" callable
            let wrapperStr = wrapperCode |> String.concat " "
            $"[&]() {{ {guard}{wrapperStr} const size_t __rn = {m}; double __r = {y}.data[0] * {y}.data[0]; BLADE_FOLD_ROUND(__r); for (size_t __ri = 1; __ri < __rn; __ri++) {{ double __t = {y}.data[__ri] * {y}.data[__ri]; BLADE_FOLD_ROUND(__t); __r = {wname}(__r, __t); }} return __r; }}()"
    | _ -> "/* reduce: non-callable kernel (typechecker or IR bug) */"

// WALKER: evaluator -- renders an expression-position fold; the defaults pick the general IIFE path, "not a bare range", "dense operand", "guard needed", and a kernel that is neither callable nor a function value is refused (exprError)
and renderReduceExpr (subst: SubstMap) (names: Map<IRId, string>) arrExpr kernelExpr (initExpr: IRExpr option) : string =
    // An inline partial sparse read as the operand (`reduce(S((k, _)), (+))`):
    // the fold below spells its operand at every element read, the extent
    // test and the guard, so the gather used to run -- and leak -- once per
    // access, O(n * cardinality). Bind it once, fold the binding, free it.
    match arrExpr with
    | IRVar (mid, _) when initExpr.IsNone && (Blade.Optimize.CompactionTable.tryFoldMap mid).IsSome ->
        renderCompactionFold names (Blade.Optimize.CompactionTable.tryFoldMap mid).Value kernelExpr
    | GatherTeardown _ ->
        bindInlineGathers subst names (exprMayRetain (IRReduce (arrExpr, kernelExpr, initExpr))) [ arrExpr ] (fun ops -> renderReduceExpr subst names (List.head ops) kernelExpr initExpr)
    // An inline ARRAY-RETURNING CALL as the operand (`1.0 + reduce(prep(A),
    // (+))`, a kernel body folding `prep(x)`): the fold below spells its
    // operand at every element read, the bound and the guard, so the call ran
    // n + 1 times (O(n^2)) and leaked every returned pool. Bind it once, at the
    // fold's own evaluation point (operand before seed, the interpreter's
    // order), fold the binding, free a caller-owned pool after the fold.
    | InlineArrayCall _ ->
        let fold = IRReduce (arrExpr, kernelExpr, initExpr)
        // a fold of a whole ragged array frees it only where its value holds no storage
        let keeps = exprMayRetain fold || ((match inferExprType arrExpr with ArrayElem at -> isTwoLevelRagged at | _ -> false) && not (Blade.Optimize.holdsNoStorage (inferExprType fold)))
        bindInlineArrayCall subst names keeps arrExpr (fun op -> renderReduceExpr subst names op kernelExpr initExpr)
    // A ROW OR A MEMBER OF WHAT A CALL RETURNS (`reduce(f()(1), (+))`, gaps G627 and
    // G1067): the call is bound once, whoever owns its array, and what the caller
    // owns is freed after a fold whose value holds no storage; the row is then the
    // view below.
    | ReadOffCall (call, readOf) ->
        let fold = IRReduce (arrExpr, kernelExpr, initExpr)
        let keeps = exprMayRetain fold || not (Blade.Optimize.holdsNoStorage (inferExprType fold))
        bindInlineArrayCall subst names keeps call (fun op -> renderReduceExpr subst names (readOf op) kernelExpr initExpr)
    // An inline ROW VIEW (`reduce(d(j), (+), s)`, gap G207 (ii)): bound once
    // before the seed (bindInlineArrayCall frees only a call's pool; the
    // retention flag is passed for the same reason as the call arm, G221).
    | InlineRowView _ ->
        bindInlineArrayCall subst names (exprMayRetain (IRReduce (arrExpr, kernelExpr, initExpr))) arrExpr (fun op -> renderReduceExpr subst names op kernelExpr initExpr)
    | _ ->
    // Inline reduction as an IIFE (mirrors genBinding's loop, wrapped in
    // `[&]() { ... }()` for expression context: kernel bodies, arithmetic).
    // Empty-array guard emits only for dynamic extents (statically-proven
    // nonempty skips it; typecheck rejects statically-empty inputs).
    //
    // The comm-licensed OpenMP fold path deliberately does NOT reach here --
    // the expression form stays serial even for a licensed `where ... omp`
    // kernel, since an IIFE reduce's surrounding context is routinely already
    // inside a parallel region (opening a nested team would be a pessimisation
    // or a wrong team size). The statement forms (genReduceBinding /
    // genReduceComputeBinding) own a whole binding and are what make the
    // parallel region safe; hoist the fold to its own `let` for that shape.
    //
    // The decline above is legitimate; being SILENT about it was not. A kernel
    // carrying `where ... omp` that lands here emits the census marker below,
    // for the same reason every nest-level decline does (`ompSuppressedMarker`):
    // "never asked" and "asked, couldn't honour" were byte-identical, so a user
    // who wrote the clause had no way to tell which happened.
    //
    // This is not a rare corner. Since the 2026-08-09 `reduce` ruling
    // (docs/features/sql.md 10) the DEFAULT is the innermost-axis partial fold,
    // and `partialFold` (TypeCheck) desugars it into the row-wise
    // `method_for(src) <@> lambda(row) -> reduce(row, op, init)` -- which puts
    // the fold in exactly this expression position. So every rank>=2
    // `reduce(A, <omp-licensed kernel>, init)` written without `axes = rank`
    // arrives here, and the marker is what tells its author that the clause
    // bought nothing and `axes = rank` is the spelling that would.
    // A BARE range operand (`reduce(0..n, (+))` in expression position --
    // kernel bodies / function-body returns, where the lift pass's operand
    // hoist does not reach): materialize the iota into an IIFE-local, then
    // re-render the fold over a synthetic named operand carrying the range's
    // array type (IRParam renders as its bare name and typeOf answers the
    // carried type, so every bound/elem decision below just works). Binding
    // and module-scope reduces take the lift road to genRangeBinding instead.
    // Non-plain ranges (compound/sparse/halo/multi-slot) answer None from the
    // materializer and fall through to the ordinary refusal.
    let rangeInline =
        match arrExpr with
        | IRRange ([ ix ], _) ->
            let rname = $"__rng{ix.Id}"
            materializeInlineForm subst names rname (lazy "int64_t") arrExpr
            |> Option.map (fun (stmts, allocs) -> (rname, ix, stmts, allocs))
        | _ -> None
    match rangeInline with
    | Some (rname, ix, stmts, allocs) ->
        let arrTy = mkArrayLike { ElemType = IRTScalar ETInt64; IndexTypes = [ix]; IsVirtual = false; Identity = None }
        let inner = renderReduceExpr subst names (IRParam (rname, 0, arrTy)) kernelExpr initExpr
        // The scalar result is copied out before releasing the private iota.
        // A retaining consumer keeps the conservative expression lifetime.
        let fold = IRReduce (arrExpr, kernelExpr, initExpr)
        let frees = allocs |> List.map materializedFreeLines
        if Blade.Optimize.holdsNoStorage (inferExprType fold)
           && not (exprMayRetain fold) && frees |> List.forall Option.isSome then
            let cleanup = frees |> List.choose id |> List.concat |> String.concat " "
            $$"""([&]() { {{(stmts |> String.concat " ")}} auto {{rname}}_result = {{inner}}; {{cleanup}} return {{rname}}_result; }())"""
        else
            $$"""([&]() { {{(stmts |> String.concat " ")}} return {{inner}}; }())"""
    | None ->
    let arrStr = exprToCppCore subst names arrExpr
    let elemType =
        match inferExprType arrExpr with
        | ArrayElem a -> a.ElemType
        | _ -> IRTScalar ETFloat64  // Fallback; typecheck enforces array input
    let elemStr = elemTypeToCpp elemType
    let isStaticallyNonEmpty =
        match inferExprType arrExpr with
        | ArrayElem at when at.IndexTypes.Length >= 1 ->
            match tryEvalIntIR (at.IndexTypes[at.IndexTypes.Length - 1].Extent) with
            | Some n -> n > 0L
            | None -> false
        | _ -> false
    // A compound array's present cells live in a flat compact buffer
    // (`.data`, length `.size()` = cardinality * trailing_stride), so a
    // reduction walks that buffer directly -- there is no `.extents` or
    // operator[]. This reduces over ALL present values (the cardinality
    // cells for an all-dims mask, spanning the trailing block for a partial
    // mask). cardinality is a runtime value, so the empty guard always emits.
    let isCompound =
        match inferExprType arrExpr with
        | ArrayElem at -> isCompoundArrayType at || isSparseArrayType at
        | _ -> false
    // A reduce operand can also be a peeled ragged/dep-idx row, which lowers
    // to RaggedRow<T>. RaggedRow exposes its length as `.len` (a bare size_t),
    // NOT `.extents[0]` -- and it is indexed `g[i]` via its operator[]. Detect
    // it so the length bound uses `.len`; the default `%s[%s]` access already
    // works for RaggedRow.
    // Only a RANK-1 ragged/dep-idx operand is a RaggedRow<T> (with an inline
    // `.len`). A rank-2+ Ragged<T> has `.extents`/`.lens`, not `.len`, so it
    // must fall through to the default `.extents[0]`. Same predicate the peel
    // emission and IRExtent use, so the length accessor stays consistent with
    // the operand's actual C++ type.
    let isRagged =
        match inferExprType arrExpr with
        | ArrayElem at -> isRaggedRowType at
        | _ -> false
    let reduceAccAt (i: string) =
        if isCompound then $"{arrStr}.data[{i}]" else $"{arrStr}[{i}]"
    let reduceBound =
        if isCompound then $"({arrStr}.idx->cardinality * {arrStr}.trailing_stride)"
        elif isRagged then $"{arrStr}.len"
        // Dense operand: shared literal-or-runtime rule. Compound cardinality
        // and a RaggedRow's `.len` are genuinely dynamic and stay runtime reads.
        else literalOrRuntimeExtent (inferExprType arrExpr) arrStr 0
    let reduceNonEmpty = isStaticallyNonEmpty && not isCompound && not isRagged
    // Reduce-kernel resolution via `resolveCallable`. The fold kernel emits as
    // a local wrapper closure inside the IIFE; the fold loop invokes the
    // wrapper on `(acc, arr[__ri])`. The wrapper lives inside the IIFE's
    // `[&]() { ... }()` scope, so name collisions across multiple reduces at
    // the same outer scope are structurally avoided -- each IIFE is its own
    // block. Wrappers carry the right signature because `lowerTypedSection`
    // reads a section's resolved type from the typed expression and
    // `inferReduce` unifies the kernel's params with the array element type
    // before zonking (so `reduce(int_array, (+))` doesn't mismatch Float64).
    match resolveCallable kernelExpr with
    | Some callable when callable.Params.Length = 2 ->
        let (wrapperCode, wname) = genCallableWrapper names "" callable
        let wrapperStr = wrapperCode |> String.concat " "
        // Census marker for a dropped `omp` clause (see the note at the top of
        // this function). A BLOCK comment, because every arm below space-joins
        // its statements into ONE line -- a `//` would swallow the fold.
        //
        // Triggered by the REQUEST (`IsOmpParallel`), not by the licence: the
        // marker's claim is "you asked and did not get it", which is true of a
        // licensed and an unlicensed kernel alike. (In practice only licensed
        // ones arrive -- `checkFoldOmpLicense` refuses the rest with BL4016
        // before codegen -- so this is the same population the statement form's
        // `parallelFold.IsSome` selects, reached by the honest predicate.)
        //
        // The reason is STRUCTURAL and identical under BLADE_OMP_THREADS: this
        // site declines in both modes, so naming the knob here would be a lie.
        // That is also what keeps the knob-equivalence pins meaningful -- a
        // program whose only omp site is an expression reduce emits the same
        // text either way.
        let ompNote =
            ompSuppressedBlockMarker callable.IsOmpParallel
                "reduce in expression position (kernel body / inline arithmetic) opens no team -- its context may already be a parallel region; for the parallel form make the fold the WHOLE value of its own `let` (`let s = reduce(...)`, then use `s`) -- an operand of arithmetic or a bare kernel return stays serial"
        // BLADE_FP_REASSOC, expression form. Same K-lane shape as the statement
        // form, minus the thread chunking: ONE chunk, K lanes, no pragma. That
        // is the right shape here for the reason the note above gives -- an IIFE
        // reduce is routinely already inside a parallel region -- and the lanes
        // need no team, so the answer stays a fixed function of the data and K.
        // Licence is the ordinary one: a recognised builtin body, or declared
        // comm. An unlicensed user kernel stays serial with the knob on.
        //
        // LANES AND NOT `omp simd reduction`, DELIBERATELY: this is the
        // EXPRESSION TWIN of `genReduceBinding`'s unlicensed-serial arm -- the
        // same fold over the same materialized rank-1 array, differing only in
        // where the result lands -- so the two must not be measured separately
        // or chosen separately. that arm's measurement (sumred, both
        // memory-hierarchy regimes; see the note there) says lanes, by 1.12x
        // bandwidth-bound and 1.90x cache-resident. This site inherits it.
        //
        // ONE operand stream, so the lane count is `foldLaneCount` outright:
        // `IRReduce` folds a MATERIALIZED rank-1 array, and its lane iteration
        // keeps exactly one loaded value plus the accumulator live -- the shape
        // `laneCountForStreams`'s anchor was measured on. A prodsum-like
        // multi-stream body never reaches here: it lowers either to the
        // `IRProdSum` IIFE above (which applies the budget rule) or, unforced,
        // to `IRReduceCompute` (which applies it in genReduceComputeBinding).
        let laneForm (loExpr: string) (seedStr: string) (guard: string) =
            let (laneStmts, resultLane) =
                fpReassocLaneStmts foldLaneCount elemStr "__rlane" "__ri" "__rlo" "__rn" reduceAccAt
                    (fun acc rhs -> $"{acc} = {wname}({acc}, {rhs});")
            let stmts =
                [ $"const size_t __rn = {reduceBound};"
                  $"{elemStr} __r = {seedStr};"
                  $"const size_t __rlo = {loExpr};"
                  // `__rn < __rlo` cannot happen once the guard has run, but the
                  // saturating count costs nothing and keeps the short-branch
                  // test from wrapping around if it ever could.
                  "const size_t __rcnt = (__rn > __rlo) ? (__rn - __rlo) : (size_t)0;"
                  $"""if (__rcnt < (size_t){foldLaneCount}) {{ for (size_t __ri = __rlo; __ri < __rn; __ri++) {{ __r = {wname}(__r, {(reduceAccAt "__ri")}); }} return __r; }}""" ]
                @ laneStmts
                @ [ $"__r = {wname}(__r, {resultLane});"
                    "return __r;" ]
            $$"""[&]() { {{ompNote}}{{guard}}{{wrapperStr}} {{(String.concat " " stmts)}} }()"""
        // Decision 6 (lead ruling L3; S4's G51 (b)): the lanes apply the kernel
        // to operand pairs the serial chain never forms, so they also need the
        // fold kernel proved unable to fail (the statement form's audit,
        // Blade.IRTotality.foldReassocAudit); otherwise the serial chain.
        let foldFail =
            // against the clause licence before associativity (G444)
            if fpReassocEnabled () && foldReorderClaimed callable then
                match Blade.IRTotality.foldReassocAudit resolveCallable (fun _ -> None) (fun _ -> false) callable with
                | Ok () -> None
                | Error why -> Some why
            else None
        let mayLane = fpReassocEnabled () && foldReorderLicensed callable && foldFail.IsNone
        // A maximum or a minimum runs in vectors whatever the licence (the serial
        // chain's bits); a licensed (+) or (*) in the interleaved chains of
        // blade_fold::terms, whose first cell is the array's first, so an aligned
        // pool is read aligned.
        let pick = pickFoldOf callable elemStr reduceBound
        let chains =
            if not mayLane || filledByShortCopy arrExpr reduceBound then None
            else fpReassocSimdOp callable elemStr |> Option.bind (fun op -> termsFoldChains reduceBound |> Option.map (fun b -> (op, b)))
        let cells = if isCompound then $"{arrStr}.data" else $"&{arrStr}[0]"
        let truth = if mayLane then truthFoldOf callable elemStr else None
        if pick.IsSome || chains.IsSome || truth.IsSome then (foldLanesUsedCell ()).Value <- true
        recordFoldForm ""
            (if pick.IsSome then pickFoldLabel pick.Value
             elif truth.IsSome then truthFoldLabel
             elif chains.IsSome then termsFoldLabel (snd chains.Value)
             elif mayLane then $"K-lanes({foldLaneCount})"
             elif foldFail.IsSome then $"serial ({foldFail.Value}: a reassociated form would apply the kernel to operand pairs the serial chain never forms, and a reorder licence reorders values, not failures)"
             elif foldReorderLicensed callable then serialFoldForm ()
             else unlicensedFoldForm callable)
            "reduce in expression position"
        match initExpr with
        | Some initE ->
            // 3-arg form: the accumulator seeds from init and the loop covers
            // ALL elements. The empty fold is defined (it is init), so no
            // emptiness guard is needed for any extent, static or dynamic.
            let initStr = exprToCppCore subst names initE
            match pick, chains with
            | _ when truth.IsSome -> $"({truthFoldCells truth.Value (Some initStr) cells reduceBound})"
            | Some kind, _ ->
                $"""[&]() {{ {ompNote}const {elemStr}* __rp = {cells}; return {pickFoldCells elemStr kind initStr "__rp" reduceBound}; }}()"""
            | None, Some (op, b) ->
                $"""[&]() {{ {ompNote}{wrapperStr} const {elemStr}* __rp = {cells}; return {wname}({initStr}, {termsFoldCall elemStr elemStr op b reduceBound "__ri" [] "__rp[__ri]"}); }}()"""
            | None, None ->
            if mayLane then laneForm "0" initStr ""
            else
            sprintf "[&]() { %s%s %s __r = %s; for (size_t __ri = 0; __ri < %s; __ri++) { __r = %s(__r, %s); } return __r; }()"
                ompNote wrapperStr elemStr initStr reduceBound wname (reduceAccAt "__ri")
        | None ->
        let guard =
            if reduceNonEmpty then ""
            else $"if ({reduceBound} == 0) {{ blade_rt::panic(\"BL8003\", \"reduce: empty array, no reduction possible\", {(declPanicArgs ())}); }} "
        match pick, chains with
        | _ when truth.IsSome -> $"[&]() {{ {ompNote}{guard}return {truthFoldCells truth.Value None cells reduceBound}; }}()"
        | Some kind, _ ->
            $"""[&]() {{ {ompNote}{guard}const {elemStr}* __rp = {cells}; return {pickFoldCells elemStr kind "__rp[0]" "__rp" reduceBound}; }}()"""
        | None, Some (op, b) ->
            $"""[&]() {{ {ompNote}{guard}const {elemStr}* __rp = {cells}; return {termsFoldCall elemStr elemStr op b reduceBound "__ri" [] "__rp[__ri]"}; }}()"""
        | None, None ->
        if mayLane then laneForm "1" (reduceAccAt "0") guard
        else
        sprintf "[&]() { %s%s%s %s __r = %s; for (size_t __ri = 1; __ri < %s; __ri++) { __r = %s(__r, %s); } return __r; }()"
            ompNote guard wrapperStr elemStr (reduceAccAt "0") reduceBound wname (reduceAccAt "__ri")
    // G260, round 4 wave 10: a kernel that is a FUNCTION VALUE no resolution
    // reaches -- a closure held by a binding (`let kf2 = factory2(g)`), a
    // function-typed parameter -- is called as the value it is, once per cell,
    // in the left fold's order (no licence: an opaque callable is never
    // reordered). It rendered a comment in a `return` (g++: "return-statement
    // with no value", BL9002).
    | None when (match stripUnits (inferExprType kernelExpr) with FuncElem _ -> true | _ -> false) ->
        let kStr = exprToCppCore subst names kernelExpr
        recordFoldForm "" (serialFoldForm ()) "reduce in expression position over a function-valued kernel"
        match initExpr with
        | Some initE ->
            let initStr = exprToCppCore subst names initE
            // the seed, then the kernel value (the interpreter's order: Codex
            // diff review 03cfa2dd round 2)
            sprintf "[&]() { %s __r = %s; auto&& __rk = %s; for (size_t __ri = 0; __ri < %s; __ri++) { __r = __rk(__r, %s); } return __r; }()"
                elemStr initStr kStr reduceBound (reduceAccAt "__ri")
        | None ->
            let guard =
                if reduceNonEmpty then ""
                else $"if ({reduceBound} == 0) {{ blade_rt::panic(\"BL8003\", \"reduce: empty array, no reduction possible\", {(declPanicArgs ())}); }} "
            // the kernel value, then the emptiness check (the interpreter resolves
            // the kernel before it folds)
            sprintf "[&]() { auto&& __rk = %s; %s%s __r = %s; for (size_t __ri = 1; __ri < %s; __ri++) { __r = __rk(__r, %s); } return __r; }()"
                kStr guard elemStr (reduceAccAt "0") reduceBound (reduceAccAt "__ri")
    | _ ->
        exprError "reduce: non-callable kernel (typechecker or IR bug)"



/// AN INLINE ARRAY-RETURNING CALL in a fold's operand position (wave 3 B, the
/// nested fold bind-once; plan-identity-transpose-compute P4 open issue 1).
/// Bind the call once in an IIFE -- `auto __rcall<h> = <call>;` -- render the
/// consumer over the binding (an IRParam renders as its bare name and types
/// as the call's result), then free the result when the CALLER owns it: the
/// guard is the function-body let's (CodeGen.genFuncBody site 3b): a FreshPool
/// callee and either owning sparse storage, or a freeable dense type with
/// AllocDense storage and no real symmetry --
/// exactly the pools `deallocate<promote<T, r>, nullptr>` frees. A NotFresh
/// callee may hand back its own parameter, so its result is bound but never
/// freed. The consumer's result is a scalar, never a view into the binding,
/// so the free cannot dangle. The IIFE sits where the fold sat, so the call
/// is evaluated exactly once, at the fold's own point in evaluation order.
and bindInlineArrayCall (subst: SubstMap) (names: Map<IRId, string>) (retains: bool) (call: IRExpr) (render: IRExpr -> string) : string =
    let fnv (t: string) =
        let mutable h = 2166136261u
        for c in t do
            h <- (h ^^^ uint32 c) * 16777619u
        h.ToString("x8")
    let text = exprToCppCore subst names call
    let ty = inferExprType call
    let cname = "__rcall" + fnv text
    let inner = render (IRParam (cname, 0, ty))
    // gap G221: a consumer that may RETAIN the binding (a fold kernel storing
    // its row) leaves it to the retainer -- no free (a leak, never a dangle)
    // (every consumer's result is a value without storage, gap G627)
    let (keep, free) = if retains then ("", "") else callArrayFrees (exprToCppCore subst names) call cname
    if not retains then (emission ()).Tables.ScratchArrays.Add cname |> ignore
    $$"""([&]() { auto {{cname}} = {{text}};{{keep}} auto __rcres = {{inner}};{{free}} return __rcres; }())"""

/// A CALL WHOSE ARGUMENTS MAKE ARRAYS, in expression position (gap G627): each
/// array ownedCallArguments names is bound in an IIFE in the call's place, the call
/// is made over the names, and the arrays are freed once its value is held
/// (bindInlineArrayCall's shape, one binding per argument position: two equal
/// spellings are two calls).
and private bindOwnedCallArguments (subst: SubstMap) (names: Map<IRId, string>) (func: IRExpr) (args: IRExpr list) (owned: (IRExpr * (IRExpr -> IRExpr)) option list) : string =
    let fnv (t: string) =
        let mutable h = 2166136261u
        for c in t do
            h <- (h ^^^ uint32 c) * 16777619u
        h.ToString("x8")
    // an argument that may write is ordered against every other one (gap G712)
    let ordered = if args |> List.exists exprMayWrite then writeOrderLive args |> List.map fst |> Set.ofList else Set.empty
    let bound =
        List.zip args owned |> List.mapi (fun i (arg, o) ->
            match o with
            | None when ordered.Contains i ->
                let text = exprToCppCore subst names arg
                let cname = "__rarg" + fnv text + "_" + string i
                (Some ($"auto {cname} = {text};", ""), IRParam (cname, 0, inferExprType arg))
            | None -> (None, arg)
            | Some (made, over) ->
                let text = exprToCppCore subst names made
                let cname = "__rcall" + fnv text + "_" + string i
                (emission ()).Tables.ScratchArrays.Add cname |> ignore
                // (one the call may only have handed back is told apart right after it, gap G964)
                let (keep, free) = callArrayFrees (exprToCppCore subst names) made cname
                let bind = $"auto {cname} = {text};{keep}"
                match over (IRParam (cname, 0, inferExprType made)) with
                // a row of the array: its subscripts are evaluated in their place too (gap G700)
                | row when ordered.Contains i && not row.IsIRParam ->
                    (Some ($"{bind} auto {cname}_row = {exprToCppCore subst names row};", free),
                     IRParam (cname + "_row", 0, inferExprType row))
                | operand -> (Some (bind, free), operand))
    let binds = bound |> List.choose fst
    let decls = binds |> List.map fst |> String.concat " "
    let frees = binds |> List.rev |> List.map snd |> String.concat ""
    let inner = renderAppExpr subst names func (bound |> List.map snd)
    $$"""([&]() { {{decls}} auto __rcres = {{inner}};{{frees}} return __rcres; }())"""

/// INLINE PARTIAL SPARSE READS in expression position (a fold, a prodsum or
/// an extent of `S((k, _))`). Each is an allocating gather, and the consumers
/// above spell their operand repeatedly -- a fold at every element read -- so
/// an inline gather ran once per ACCESS and was never freed. Bind each
/// distinct gather once in an IIFE, render the consumer over the binding (an
/// IRParam renders as its bare name and types as the gather), then free it
/// with its producer's teardown (sparseGatherRoutines) before returning. The
/// consumers routed here return a scalar or a fresh array, never a view into
/// the gather, so the free cannot dangle. The binding's name is a hash of the
/// gather's own text: deterministic, and distinct gathers in one IIFE (or a
/// nested one) cannot collide; a repeated operand is bound once PER OCCURRENCE.
and bindInlineGathers (subst: SubstMap) (names: Map<IRId, string>) (retains: bool) (operands: IRExpr list) (render: IRExpr list -> string) : string =
    let fnv (t: string) =
        let mutable h = 2166136261u
        for c in t do
            h <- (h ^^^ uint32 c) * 16777619u
        h.ToString("x8")
    // ONE binding PER OCCURRENCE (G265, Codex diff review): two equal
    // spellings may be two evaluations (a coordinate calling a writing
    // function), so a repeated operand is never shared by its text
    let bound =
        operands |> List.mapi (fun i e ->
            match e with
            | GatherTeardown routine ->
                let text = exprToCppCore subst names e
                let gname = "__gath" + fnv text + "_" + string i
                (Some (gname, text, routine), IRParam (gname, 0, inferExprType e))
            | _ -> (None, e))
    let binds = bound |> List.choose fst
    if List.isEmpty binds then render operands
    else
        let decls = binds |> List.map (fun (n, t, _) -> $"auto {n} = {t};") |> String.concat " "
        // gap G221 (Codex design review d71e628b, the ninth member): a consumer
        // that may RETAIN a gather (`keep(F((0, _)))` storing its argument)
        // leaves it to the retainer -- no teardown (a leak, never a dangle)
        let frees =
            if retains then ""
            else
            binds |> List.rev
            |> List.map (fun (n, _, r) -> $"nested_array_utilities::{r}({n});") |> String.concat " "
        let inner = render (bound |> List.map snd)
        // A consumer that never reads the binding (a static extent folds to a
        // literal) needs no gather at all.
        if binds |> List.forall (fun (n, _, _) -> not (inner.Contains n)) then inner
        else $$"""([&]() { {{decls}} auto __gres = {{inner}}; {{frees}} return __gres; }())"""

/// GAP G46 -- a let INSIDE a kernel body (rendered here, in an IIFE) that the
/// module records as an ASSIGNABLE array let (IRModule.MutableArrayLets) and
/// whose value is an existing DENSE array deep-copies it, exactly as the
/// binding-level let does (genVarAliasBinding) and as the interpreter's IRLet
/// arm does: `let mut c = G; c(0) = ...` writes the copy, never G. (The
/// kernel-body `auto __v = G;` bound the Array wrapper by value, sharing G's
/// pool: r = [0, 2, 4] / G = [2, 0] against the interpreter's [0, 1, 2] /
/// [0, 0].) Returns the copy statements and the statements that free the
/// copy at the end of its scope, or None to keep the plain binding.
///
/// The copy is ELIDED when it is unobservable: the scope assigns nothing,
/// calls nothing, names no callable (a kernel could write), and yields a
/// value that holds no storage -- the alias then reads exactly what a copy
/// would, and a read-only `let row = X` in a kernel costs no allocation per
/// cell. The copy is FREED at the scope's end only when it provably dies
/// there: the scope's value holds no storage and every use of the name is a
/// full element read / write, an extent, or an argument of a call that keeps no
/// storage and returns none (`exprMayRetain`), or blockReleases proves that the
/// block leaves no name of it behind -- no rebinding. Otherwise it is left to the
/// IIFE leak convention: never a dangling read.
// WALKER: spine -- copies an assignable kernel-local let mut c = G of a supported stored array; the effect visitor flags every IRAssign, call (IRApp view covers IRAppAt) and callable reference; defaults keep the plain binding exactly where the interpreter aliases
and kernelLetCopy (subst: SubstMap) (names: Map<IRId, string>) (id: IRId) (value: IRExpr) (body: IRExpr) : (string list * string list * bool) option =
    match value with
    | IRVar _ when Set.contains id (programMutableArrayLetsCell ()).Value ->
        let vty = stripUnits (inferExprType value)
        // the shapes genVarAliasBinding copies (and the interpreter's IRLet
        // arm): every store but a non-freeable sparse one -- symmetric and
        // antisymmetric pools, ragged and dependent-index stores too
        let copyable =
            match vty with
            | ArrayElem at when isCompoundArrayType at || isFreeableKeyedArrayType at -> true
            | ArrayElem at when isRaggedArrayType at || isDepIdxArrayType at || declaresAsRaggedRow at -> true
            | ArrayElem at ->
                not (isSparseArrayType at)
                && at.IndexTypes |> List.forall (fun ix -> ix.IxKind <> IxKCompoundDynamic)
                // a pool the copy form can allocate (no wreath class)
                && (match classifyOutputStorage vty with
                    | AllocWreath _ | AllocUnsupported _ -> false
                    | _ -> true)
            | _ -> false
        if not copyable then None
        else
            let noStorage (e: IRExpr) =
                isUnitExpr e || (try Blade.Optimize.holdsNoStorage (inferExprType e) with _ -> false)
            let effectfulIn (b: IRExpr) =
                let mutable found = false
                iterIRExpr (fun n ->
                    match n with
                    | IRAssign _ | IRApp _ -> found <- true
                    | IRVar (_, t) when Blade.Optimize.isFunctionValuedType t || (resolveCallable n).IsSome -> found <- true
                    | IRParam (_, _, t) when Blade.Optimize.isFunctionValuedType t -> found <- true
                    | _ -> ()) b
                found
            let scalarBody = noStorage body
            if not (effectfulIn body) && scalarBody then None
            else
                match vty with
                | ArrayElem at ->
                    match materializeArrayCopyForm subst names ((localVarName id)) (elemTypeToCpp at.ElemType) value with
                    | Some (stmts, allocs) ->
                        // every use a FULL element access or an extent
                        let rec elementOnly (e: IRExpr) =
                            match e with
                            | IndexOfNamed (j, _, ix, _) when j = id -> noStorage e && ix |> List.forall elementOnly
                            | IRExtent (IRVar (j, _), _) when j = id -> true
                            // the source of a copy this function makes (its own test, for that let)
                            | IRLet (c, IRVar (j, _), b) when j = id && Set.contains c (programMutableArrayLetsCell ()).Value
                                                              && (effectfulIn b || not (noStorage b)) -> elementOnly b
                            // lent to a call that keeps no storage and hands none back
                            | IRApp (h, args, _) when noStorage e && args |> List.exists (function IRVar (j, _) -> j = id | _ -> false)
                                                      && not (exprMayRetain e) ->
                                elementOnly h && args |> List.forall (function IRVar (j, _) when j = id -> true | a -> elementOnly a)
                            | IRVar (j, _) when j = id -> false
                            | ExprShape (children, _) -> children |> List.forall elementOnly
                        let (keep, frees) =
                            if scalarBody && not (keepsTables id) && not (isRepointed id body) && (elementOnly body || ownedMoveTarget id value) then
                                ("", allMaterializedFrees allocs |> Option.defaultValue [])
                            else blockFormFrees id value body allocs
                        Some ((if keep = "" then stmts else stmts @ [ keep ]), frees, bringsHeapTable allocs)
                    | None -> None
                | _ -> None
    | _ -> None

/// A block that leaves nothing behind but plain data holds its arrays to its own end, not to
/// that of the function around it: the block may be a kernel written into a loop (gap G710).
and renderLetExpr (subst: SubstMap) (names: Map<IRId, string>) id value body : string =
    let scope = (emission ()).Scope
    let block = IRLet (id, value, body)
    let plain (e: IRExpr) = isUnitValue e || (try namesNoStorage false (inferExprType e) with ex when not (Blade.Failure.mustSurface ex) -> false)
    let covered = scope.FramePools |> Option.exists (fun p -> p.Chain.Contains id)
    // (asked at the first let that names an array: the ones before it need none)
    if covered || inCudaDeviceDialect () || plain value || not (plain body) || not (blockKeepsNothing block) then
        renderLetBlock subst names id value body
    else
        let chain = System.Collections.Generic.HashSet<IRId>()
        block |> iterIRExpr (function IRLet (l, _, _) -> chain.Add l |> ignore | _ -> ())
        withOwnHolder (Set.ofSeq chain) (isUnitValue body) (fun () -> renderLetBlock subst names id value body)

and private renderLetBlock (subst: SubstMap) (names: Map<IRId, string>) id value body : string =
    withInlinePool id value body (fun () -> withBlockTails id value body (fun () ->
        // For inline let expressions, we need statement context
        let names' = Map.add id ((localVarName id)) names
        // a let CHAIN ending in a statement is a statement too (gap G227: the
        // lift pass binds an array literal assigned inside a kernel block --
        // `{ out = [1.0, 2.0, 3.0]; 1.0 }` -- as `let t = [..]; out = t`)
        if isUnitValue value then
            // Unit-valued binding. lowerTypedBlock sequences STATEMENTS
            // (assignments, for-in loops) through dummy lets, so a unit value
            // here is normally a side-effecting statement, not dead code. Render
            // its statement form as an IIFE prelude -- skipping the value outright
            // would silently discard kernel-body loops: a block kernel
            // `{ let mut s = 0.0; for .. { s = s + .. }; s }` inlined at a
            // method_for apply site would return the init value unchanged.
            let stmtPrelude = renderUnitStmts subst names value
            if stmtPrelude = "" then
                // Genuinely effect-free (unit literal).
                if isUnitValue body then
                    // a statement tail (an assignment, a loop) is rendered, never
                    // dropped (gap G227, Codex design review)
                    (match renderUnitStmts subst names' body with
                     | "" -> "((void)0)"
                     | stmts -> $$"""([&]() { {{stmts}} }())""")
                else
                    exprToCppCore subst names' body
            elif isUnitValue body then
                // Effectful value, unit body: whole let is a void expression.
                let bodyStmts = renderUnitStmts subst names' body
                let stmts = [stmtPrelude; bodyStmts] |> List.filter (fun s -> s <> "") |> String.concat " "
                $$"""([&]() { {{stmts}} }())"""
            else
                $$"""([&]() { {{stmtPrelude}} return {{(exprToCppCore subst names' body)}}; }())"""
        else
            // The lift pass produces IRLet bindings whose value can be
            // an inline form (mask/sort/intersect/union). These can't be
            // rendered as a single C++ expression -- they need a multi-
            // statement materialization sequence. Detect that case and emit
            // an IIFE with the materialization as its prelude. The variable
            // `__v<id>` and `__v<id>_extents` come into scope for the body.
            //
            // For all other values (scalars, function calls, IRApplyCombinator
            // results, etc.), the existing "auto __v = ..." form is correct.
            // Lazy: `value` here is ANY let-bound value, not a known inline form, so
            // the element type must not be asked for until an arm needs it (see
            // materializeInlineForm's note).
            let inlineElemTypeStr (form: IRExpr) =
                lazy (inferInlineElemTypeStr "IRLet inline form" form)
            match materializeInlineForm subst names ((localVarName id)) (inlineElemTypeStr value) value with
            // Expression position: the materialization is spliced into an IIFE, so
            // there is no statement scope whose exit could carry a free. The block
            // frees what it is proved to be done with, and drops the rest (a leak).
            | Some (preludeStmts, allocs) ->
                withBuiltPool id value (bringsHeapTable allocs) (fun () ->
                let prelude = joinedStmts preludeStmts
                // G245 (a): an admitted rebinding literal records its frees for the
                // assignment that consumes it (Scope.KernelMoves)
                if (kernelMoves ()).ContainsKey id then
                    (match allocs |> List.map materializedFreeLines with
                     | [ Some fl ] -> (emission ()).Scope.KernelMoveFrees <- Map.add id fl (kernelMoveFrees ())
                     | _ -> ())
                // G245 (a): a let this block OWNS is freed at the block's end
                let owned =
                    match allocs |> List.map materializedFreeLines, kernelOwnedLet id value body with
                    | [ Some fl ], Some admitted
                        when not (isUnitValue body) && admitted |> List.forall (fun r -> not ((kernelMoves ()).ContainsKey r)) ->
                        Some ("", fl, admitted)
                    // any other form, and any other use the block outlives (gap G267)
                    | _ when not (isUnitValue body) ->
                        (match blockFormFrees id value body allocs with
                         | ("", []) -> None
                         | (keep, fl) -> Some (keep, fl, []))
                    | _ -> None
                match owned with
                | Some (keep, frees, admitted) ->
                    let cells = match literalCells value with Some (_, c) -> c | None -> 0L
                    let saved = kernelMoves ()
                    let savedFrees = kernelMoveFrees ()
                    (emission ()).Scope.KernelMoves <- admitted |> List.fold (fun m r -> Map.add r (id, cells) m) saved
                    let bodyStr =
                        try exprToCppCore subst names' body
                        finally
                            (emission ()).Scope.KernelMoves <- saved
                            (emission ()).Scope.KernelMoveFrees <- savedFrees
                    $$"""([&]() { {{prelude}}{{keep}} auto __r{{id}} = {{bodyStr}}; {{(String.concat " " frees)}} return __r{{id}}; }())"""
                | None ->
                // a statement body (an assignment of the materialized value, gap
                // G227) is RENDERED, never dropped as a no-op
                if isUnitValue body then
                    let (keep, frees) = blockFormFrees id value body allocs
                    $$"""([&]() { {{([ prelude + keep; renderUnitStmts subst names' body ] @ frees |> String.concat " ")}} }())"""
                else
                    $$"""([&]() { {{prelude}} return {{(exprToCppCore subst names' body)}}; }())""")
            | None ->
            match kernelLetCopy subst names id value body with
            | Some (copyStmts, frees, ownTable) ->
                withBuiltPool id value ownTable (fun () ->
                // G46: a private deep copy of an existing dense array
                let prelude = copyStmts |> String.concat " "
                let fr = frees |> String.concat " "
                if isUnitValue body then
                    $$"""([&]() { {{prelude}} {{(renderUnitStmts subst names' body)}} {{fr}} }())"""
                elif frees.IsEmpty then
                    $$"""([&]() { {{prelude}} return {{(exprToCppCore subst names' body)}}; }())"""
                else
                    $$"""([&]() { {{prelude}} auto __r{{id}} = {{(exprToCppCore subst names' body)}}; {{fr}} return __r{{id}}; }())""")
            | None ->
                match madeArrayLet (exprToCppCore subst names) id value body (localVarName id) with
                | Some (decl, frees) when isUnitValue body ->
                    $$"""([&]() { {{decl}} {{(renderUnitStmts subst names' body)}}{{frees}} }())"""
                | Some (decl, "") -> $$"""([&]() { {{decl}} return {{(exprToCppCore subst names' body)}}; }())"""
                | Some (decl, frees) ->
                    $$"""([&]() { {{decl}} auto __r{{id}} = {{(exprToCppCore subst names' body)}};{{frees}} return __r{{id}}; }())"""
                | None ->
                let valStr = exprToCppCore subst names value
                match body with
                | IRLit IRLitUnit ->
                    $$"""([&]() { auto {{(localVarName id)}} = {{valStr}}; }())"""
                | b when isUnitValue b ->
                    // Unit-typed but effectful tail (assignment / for-in as the
                    // block's last statement): emit its statement form rather
                    // than a `return` of a statement expression.
                    let (keep, frees) = valueLetFrees (exprToCppCore subst names) id value b
                    $$"""([&]() { {{letDeclType id value}} {{(localVarName id)}} = {{valStr}};{{keep}} {{(renderUnitStmts subst names' b)}}{{frees}} }())"""
                | _ ->
                    let bodyStr = exprToCppCore subst names' body
                    match value, stripUnits (inferExprType value) with
                    | IRApp _, ArrayElem at
                        when isFreeableKeyedArrayType at
                             && (kernelOwnedLet id value body = Some []
                                 || (ownedMoveTarget id value && Blade.Optimize.holdsNoStorage (inferExprType body))) ->
                        let v = localVarName id
                        $$"""([&]() { auto {{v}} = {{valStr}}; auto __r{{id}} = {{bodyStr}}; nested_array_utilities::deallocate_sparse({{v}}); return __r{{id}}; }())"""
                    | IRApp _, ArrayElem _ when ownsReturnedRagged value && kernelOwnedLet id value body = Some [] ->
                        // ... and the call's ragged array (gap G627)
                        let v = localVarName id
                        $$"""([&]() { auto {{v}} = {{valStr}}; auto __r{{id}} = {{bodyStr}}; nested_array_utilities::deallocate_ragged_storage({{raggedStorageArgs v}}); return __r{{id}}; }())"""
                    | IRApp (f, _, _), ArrayElem at when kernelOwnedLet id value body = Some [] ->
                        // the block owns the call's array: freed at its end
                        let v = localVarName id
                        let mark = if returnsOwnTable f then "" else plainFreeMark v
                        let tableFree = if returnsOwnTable f then $" delete[] {v}.extents;" else ""
                        $$"""([&]() { auto {{v}} = {{valStr}}; auto __r{{id}} = {{bodyStr}}; {{denseFree (elemTypeToCpp at.ElemType) (arrayRank at) v}};{{mark}}{{tableFree}} return __r{{id}}; }())"""
                    | _ ->
                    // ... or any other use of it the block outlives (gap G267)
                    let v = localVarName id
                    let ty = letDeclType id value
                    match valueLetFrees (exprToCppCore subst names) id value body with
                    | ("", "") -> $$"""([&]() { {{ty}} {{v}} = {{valStr}}; return {{bodyStr}}; }())"""
                    | (keep, frees) -> $$"""([&]() { {{ty}} {{v}} = {{valStr}};{{keep}} auto __r{{id}} = {{bodyStr}};{{frees}} return __r{{id}}; }())"""))


/// Render a unit-typed side-effecting expression -- a STATEMENT that
/// lowerTypedBlock sequenced through a dummy let (assignment, for-in loop,
/// nested statement block) -- as flat C++ statement text for splicing into an
/// expression-context IIFE. Returns "" for no runtime effect (unit literal).
/// The expression-context sibling of genFuncBody's IRForRange/IRAssign arms;
/// lives in the exprToCppCore let-rec group since statements re-enter
/// expression rendering for their operands (loop bounds, RHS, indices).
and renderUnitStmts (subst: SubstMap) (names: Map<IRId, string>) (expr: IRExpr) : string =
    match trySubst subst expr with
    | Some statements -> statements + ";"  // an arm with statements of its own (statementArmsOf)
    | None ->
    match expr with
    | IRLit IRLitUnit -> ""
    | IRIf (cond, a, b) ->
        let arm e = renderUnitStmts subst names e
        $"if ({exprToCppCore subst names cond}) {{ {arm a} }} else {{ {arm b} }}"
    | IRBeginPoolScope _ | IRReleasePools _ ->
        exprError "inline lifetime event not honoured by expression/kernel renderer"
    | IRAssign _ ->
        $"{(exprToCppCore subst names expr)};"
    | IRConstraintCheck (cond, blCode, message, span) ->
        $"if (!({(exprToCppCore subst names cond)})) {{ {checkPanic blCode message span}; }}"
    | IRBreakIf cond ->
        // Inside an expression-context loop render the break still binds to
        // the innermost emitted `for` (renderUnitStmts' own IRForRange arm),
        // which is the rec-array recursion loop that synthesized it. No
        // alloc-scope frees here: this flat-text path never pushes one.
        $"if ({(exprToCppCore subst names cond)}) {{ break; }}"
    | IRReplayRow _ ->
        exprError "print-replay row in a flat statement render (only the replay sweep's let chain emits it)"
    | IRForRange (vid, lo, hi, body) ->
        // Same loop-var naming (__k<id>) and int64_t convention as
        // genForRangeBinding / EmitCpp.forLoopFrom, so inlined kernel
        // loops read like their module-level counterparts. int64_t, not
        // size_t: the loop var is the user's Int64 for-in variable, and an
        // unsigned binding wraps negative intermediates in body arithmetic.
        // `__kv`, not `__k`: clang predefines `__k8` / `__k8__` (x86-64 CPU
        // macros), so a `__k8` counter broke every memcheck (clang64) build
        // whose var id reached 8.
        let varName = $"__kv{vid}"
        let names' = Map.add vid varName names
        let loStr = exprToCppCore subst names lo
        let hiStr = exprToCppCore subst names hi
        let bodyStmts = withI64SplitScope (i64SplitInScope () || frontInteriorLoop vid) (fun () -> renderUnitStmts subst names' body)
        let simd =
            if frontInteriorLoop vid then "\nBLADE_IVDEP\n" else ""
        simd + $$"""for (int64_t {{varName}} = {{loStr}}; {{varName}} < {{hiStr}}; {{varName}}++) { {{bodyStmts}} }"""
    | SelectBufferLet chain | HoistedCallLet chain | ChainedLet chain | AssignedLet chain -> $"{{ {renderUnitStmts subst names chain} }}"
    | IRLet (letId, value, body) ->
        // Statement-position let chain (a nested block): declare non-unit
        // values, splice unit statements, continue down the chain. Inline
        // forms (mask/sort/...) get their multi-statement materialization,
        // mirroring renderLetExpr's expression-position handling.
        withInlinePool letId value body (fun () -> withBlockTails letId value body (fun () ->
        let names' = Map.add letId ((localVarName letId)) names
        let (valueStmt, frees, ownTable) =
            if isUnitValue value then
                (renderUnitStmts subst names value, "", false)
            else
                // Lazy for the same reason as renderLetExpr's site above: this
                // arm sees every statement-position let value, inline form or not.
                match materializeInlineForm subst names ((localVarName letId)) (lazy (inferInlineElemTypeStr "statement-position let" value)) value with
                // Inline statement TEXT for an enclosing IIFE: no scope exit, so
                // a let that owns its array frees it after its body's statements
                // (gaps G646, G267) and any other drops the frees, as renderLetExpr does.
                | Some (prelude, allocs) ->
                    // G245 (a): an admitted rebinding literal bound in statement
                    // position records its frees for the assignment that consumes
                    // it, as renderLetExpr's expression arm does
                    if (kernelMoves ()).ContainsKey letId then
                        (match allocs |> List.map materializedFreeLines with
                         | [ Some fl ] -> (emission ()).Scope.KernelMoveFrees <- Map.add letId fl (kernelMoveFrees ())
                         | _ -> ())
                    let (keep, frees) =
                        match allocs |> List.map materializedFreeLines with
                        | [ Some fl ] when not ((kernelMoves ()).ContainsKey letId) && not (isRepointed letId body)
                                           && not (keepsTables letId) && statementOwnedLet letId value body -> ("", fl)
                        | _ -> blockFormFrees letId value body allocs
                    (joinedStmts prelude + keep, String.concat " " frees, bringsHeapTable allocs)
                | None ->
                    // G46: an assignable let of an existing dense array copies
                    match kernelLetCopy subst names letId value body with
                    | Some (copyStmts, fr, ownTable) -> (copyStmts |> String.concat " ", fr |> String.concat " ", ownTable)
                    | None ->
                    match madeArrayLet (exprToCppCore subst names) letId value body (localVarName letId) with
                    | Some (decl, frees) -> (decl, frees.TrimStart(), false)
                    | None ->
                        let v = localVarName letId
                        let (keep, frees) = valueLetFrees (exprToCppCore subst names) letId value body
                        ($"{letDeclType letId value} {v} = {(exprToCppCore subst names value)};{keep}", frees.TrimStart(), false)
        [valueStmt; withBuiltPool letId value ownTable (fun () -> renderUnitStmts subst names' body); frees]
        |> List.filter (fun s -> s <> "")
        |> String.concat " "))
    | IRSequence elems ->
        elems
        |> List.map (renderUnitStmts subst names)
        |> List.filter (fun s -> s <> "")
        |> String.concat " "
    | other ->
        // A call or match of no C++ statement form of its own, or a value:
        // evaluate for side effects, discard the value.
        // Also the safety net for unhandled statement forms -- a visible
        // C++ expression beats a silent drop.
        $"(void)({(exprToCppCore subst names other)});"


// WALKER: evaluator -- renders extents(a, dim): gather bind, group length, static literal, run-time extents table, range extent; the defaults fall to the general table read, and a non-array operand is refused (exprError)
and renderExtentExpr (subst: SubstMap) (names: Map<IRId, string>) arr dim : string =
    // `extents(S((k, _)))` inline: one gather, bound and freed (it leaked).
    match arr with
    | GatherTeardown _ ->
        bindInlineGathers subst names false [ arr ] (fun ops -> renderExtentExpr subst names (List.head ops) dim)
    // A choice has its operands' one shape, read off the left one (a run-time
    // extent; a static one is a literal below): no cell is evaluated.
    | IRChoice (l, _) when Blade.IRLift.isArrayWrapper arr -> renderExtentExpr subst names l dim
    // GROUP i's LENGTH, `extents(grouped(i))` (G1): read off the offsets the
    // grouped value's extents table carries (emitGroupedExtentsTable) -- the
    // row view is a bare pointer with no length of its own.
    | IRIndex (baseArr, [ gi ], _) when dim = 0
                                     && (match inferExprType baseArr with
                                         | ArrayElem bat -> bat.IndexTypes.Length = 2 && bat.IndexTypes[0].IxKind = IxKGroupOuter
                                                            && bat.IndexTypes[1].IxKind = IxKGroupMember
                                         | _ -> false) ->
        let b = exprToCppCore subst names baseArr
        let iS = exprToCppCore subst names gi
        $"(int64_t)({b}.extents[2 + ({iS}) + 1] - {b}.extents[2 + ({iS})])"
    | _ ->
    // Statically resolved when the index type's extent expression is a
    // literal-arithmetic value (Idx<5>, Idx<n+1> with n compile-time, etc.)
    // -- emit as a compile-time literal eligible for use in static contexts.
    // Falls back to a runtime read from <name>_extents[dim] for genuinely
    // dynamic extents (mask, group_by groups, sort outputs derived from
    // those, etc.).
    match inferExprType arr with
    | ArrayElem at when dim < at.IndexTypes.Length ->
        match tryEvalIntIR (at.IndexTypes[dim].Extent) with
        // (a dependent row carries its own length: `lambda(i) -> Idx<3>` states 3
        // for every row, and a parameter of that type may be handed shorter ones)
        | Some n when not (at.IndexTypes.Length = 1 && at.IndexTypes[0].IxKind = IxKDepInner) -> int64LiteralToCpp n
        // the array a call makes, asked for its length alone (gap G716)
        | _ when ownsCallArray arr || (mayBeNewCall arr).IsSome ->
            bindInlineArrayCall subst names (exprMayRetain arr) arr (fun op -> renderExtentExpr subst names op dim)
        // ... or a row's of it
        | _ when (match arr with ReadOffCall _ -> true | _ -> false) ->
            (match arr with
             | ReadOffCall (call, readOf) -> bindInlineArrayCall subst names (exprMayRetain call) call (fun op -> renderExtentExpr subst names (readOf op) dim)
             | _ -> Blade.Failure.unreachable "extent of a call's row" "the guard matched it")
        | _ ->
            let arrName = exprToCppCore subst names arr
            // A rank-1 ragged/dep-idx operand is a RaggedRow<T> (per
            // cppArrayTypeStr), which carries its length inline as `.len`,
            // not via a pointer-to-extents like Array<T,1>. Its only axis is
            // dim 0. Every other operand (Array, higher-rank ragged) uses the
            // materialized `.extents[dim]`.
            let isRaggedRow = isRaggedRowType at
            // A compound or sparse array has no .extents member: the extent of
            // its masked or keyed record is the compact index's cardinality
            // (`extents` of a rank-1 one; the type checker refuses it of the
            // others), and a trailing record's, which the guard of a subscript
            // asks for, is the wrapper's stride or an entry of its table.
            let isTabulated = isCompoundArrayType at || isSparseArrayType at
            // A GROUP's row (G1) reaches a reader as a RaggedRow (a let-bound
            // row) or an Array<T, 1> view (a peeled kernel row): one overload
            // answers both.
            if dim = 0 && at.IndexTypes.Length = 1 && at.IndexTypes[0].IxKind = IxKGroupMember then
                $"(int64_t)(group_row_len({arrName}))"
            elif isRaggedRow && dim = 0 then
                $"(int64_t)({arrName}.len)"
            elif isTabulated then
                if dim = 0 then $"(int64_t)({arrName}.idx->cardinality)"
                elif at.IndexTypes.Length = 2 then $"(int64_t)({arrName}.trailing_stride)"
                else $"(int64_t)({arrName}.trailing_extents[{dim - 1}])"
            else
                // G295: `dim` is a RECORD position, the stored extents table
                // is by PHYSICAL axis (a compact group before it spans
                // several): `extents(Q)` over (SymIdx<2, 3>, Idx<n>) read the
                // group's second axis for n
                let axis = recordPhysicalAxis at.IndexTypes dim |> Option.defaultValue dim
                $"(int64_t)({arrName}.extents[{axis}])"
    | _ ->
        // `extents(range<T>)`: a virtual range has no materialized C++ object
        // to read `.extents[]` off, but its slot extents are part of the IR --
        // statically evaluable ones (Idx<11>, Idx<n_seg + 1> with n_seg
        // `let static`) emit as literals. A genuinely runtime slot extent has
        // no object either, so it stays a deliberate refusal.
        // An anonymous `lo..hi` with runtime bounds is the exception: its
        // extent is `hi - lo` over values in scope, so it renders as that.
        let rec namesOnlyInScope (e: IRExpr) =
            match e with
            | IRParam _ -> false
            | ExprShape (children, _) -> children |> List.forall namesOnlyInScope
        match arr with
        | IRRange (idxTys, _) when dim < idxTys.Length ->
            (match tryEvalIntIR (idxTys[dim].Extent) with
             | Some n -> int64LiteralToCpp n
             | None when namesOnlyInScope (idxTys[dim].Extent) ->
                 // (`lo..hi` with hi < lo is the empty range, as where its cells are read)
                 $"std::max<int64_t>(0, (int64_t)({exprToCppCore subst names (idxTys[dim].Extent)}))"
             | None -> exprError "extents(range<...>): the range's extent is not statically evaluable, and a virtual range has no runtime object to read it from -- take extents of a materialized array instead")
        | _ ->
            // Should be unreachable -- typecheck rejects non-arrays. Refuse
            // (coded) rather than emit garbage if the IR is malformed.
            exprError "extents: argument is not an array (typechecker bug)"


and genApplyCombinatorExpr (_subst: SubstMap) (names: Map<IRId, string>) (info: ApplyInfo) : string =
    let arrayNames = 
        info.Arrays |> List.mapi (fun i arr ->
            match arr with
            | IRVar (id, _) -> Map.tryFind id names |> Option.defaultValue ($"arr{i}")
            | IRParam (name, _, _) -> ctorCppName name
            | _ -> $"arr{i}")
    
    // Kernel resolution is unified via `resolveCallable`; the wrapper carries
    // the kernel's own signature directly (sections are honestly typed via
    // `lowerTypedSection` + `inferReduce` kernel-param unify).
    //
    // IRReynolds-wrapped kernels are peeled -- at this inline-form emission
    // site the Reynolds symmetrization is informational and doesn't change
    // what the kernel computes per call; the symmetric accumulation is the
    // iteration structure, not the kernel itself. (See audit item 4 for the
    // open question on whether this peel is actually correctness-preserving.)
    //
    // This inline expression-position path is reached only for an
    // apply-combinator nested inside a kernel body: top-level and
    // function-body applies route through the statement-form
    // genApplyCombinator (see genFuncBody's IRCompute(IRApplyCombinator)
    // arm and genBinding). A 2-array Cartesian sum-reduce here would be a
    // SILENT MISCOMPILE for a co-iteration (zip) kernel body such as `ra * rb`
    // between two row params, producing (sum ra)(sum rb) instead of the
    // elementwise row. No correct program reaches here (verified: no
    // corpus/examples kernel has an array-valued elementwise body), so reject
    // loudly rather than emit wrong code.
    exprError ($"array-valued elementwise kernel body not supported inside a kernel ({arrayNames.Length}-array inline combinator); reduce the row to a scalar with prodsum or reduce, or compute the elementwise product at top level")

/// Convert IRExpr to C++ with an additional variable binding
and exprToCppWithVarCore (subst: SubstMap) (names: Map<IRId, string>) (varId: IRId) (varName: string) (expr: IRExpr) : string =
    let names' = Map.add varId varName names
    exprToCppCore subst names' expr

/// Convenience wrapper: render with no contains-substitution. This is the
/// API every existing caller uses; the substitution-aware path goes through
/// exprToCppWithSubst (defined outside the let-rec group).
///
/// Wrappers are inside the recursion group because sibling helpers
/// (`genApplyCombinatorExpr`, `materializeInlineForm`) reference these
/// names; defining them as plain `let` after the group would push them
/// out of scope at those call sites.
and exprToCpp (names: Map<IRId, string>) (expr: IRExpr) : string =
    exprToCppCore emptySubst names expr

and exprToCppWithVar (names: Map<IRId, string>) (varId: IRId) (varName: string) (expr: IRExpr) : string =
    exprToCppWithVarCore emptySubst names varId varName expr

/// Generate the C++ statements that materialize an inline form (IRMask,
/// IRIntersect, IRUnion, IRSort, ...) into `varName` and `varName + "_extents"`.
/// Returns statements WITHOUT leading indentation; callers add their own
/// prefix. `elemTypeStr` is the caller-resolved element type: genBinding uses
/// inferElemTypeStrict (#error on unresolvable), genFuncBody/exprToCpp IIFE use
/// silent fallback -- pulled out here to stay format-neutral and let each
/// caller surface errors for its own context. Mutually recursive with
/// exprToCpp to render nested predicate/key bodies; None for forms outside
/// this set. Each builder returns its lines PLUS `MaterializedAlloc`
/// descriptors for whatever IT allocated; statement-position consumers hand
/// those to `registerMaterializedAllocs` to free at scope exit, expression/IIFE
/// consumers drop them and leak.
///
/// `elemTypeStr` is a `Lazy` and NOT an eager string, because the two
/// expression-position callers (renderLetExpr, renderUnitStmts' IRLet arm)
/// cannot pre-filter: they hand over WHATEVER a let is bound to and use the
/// `None` result to mean "render this the ordinary `auto __v = ...` way".
/// Resolving an element type for those values eagerly asked the question of
/// things that legitimately have no single element type -- a tuple binding
/// (`let t = B, C`) most visibly -- and `inferInlineElemTypeStr` answered by
/// collecting a "likely a typechecker or IR bug" warning for a string this
/// function then discarded on the `_ -> None` arm. Deferring it here ties the
/// question to the arms that actually consume the answer, so the arm list
/// below is the single definition of which forms need one; a caller cannot
/// drift out of step with it.
// WALKER: evaluator -- materializes the inline array forms (mask, sort, linear algebra, range, uninit, small literals); default None = "not an inline form", safe because renderLetExpr / renderUnitStmts then render the ordinary auto __v = ... binding
and materializeInlineForm (subst: SubstMap) (names: Map<IRId, string>) (varName: string) (elemTypeStr: Lazy<string>) (form: IRExpr) : (string list * MaterializedAlloc list) option =
    match form with
    | IRMask (arrExpr, predExpr) ->
        materializeMaskForm subst names varName elemTypeStr.Value arrExpr predExpr
    | IRIntersect (aExpr, bExpr) ->
        materializeIntersectForm subst names varName elemTypeStr.Value aExpr bExpr
    | IRUnion (aExpr, bExpr) ->
        materializeUnionForm subst names varName elemTypeStr.Value aExpr bExpr
    | IRUnique aExpr ->
        materializeUniqueForm subst names varName elemTypeStr.Value aExpr
    | IRSort (arrExpr, keyExpr) ->
        materializeSortForm subst names varName elemTypeStr.Value arrExpr keyExpr
    | IRTranspose (arrExpr, d1, d2) ->
        materializeTransposeForm subst names varName elemTypeStr.Value arrExpr d1 d2
    | IRSubset (arrExpr, dim, lo, hi) ->
        materializeSubsetForm subst names varName elemTypeStr.Value arrExpr dim lo hi
    | IRStack arrs ->
        materializeStackForm subst names varName elemTypeStr.Value arrs
    | IRJoin (arrs, dim) ->
        materializeJoinForm subst names varName elemTypeStr.Value arrs dim
    | IRDecompact (arrExpr, dimArg) ->
        materializeDecompactForm subst names varName elemTypeStr.Value arrExpr dimArg
    | IRArrayNegate arrExpr | IRArrayConjugate arrExpr ->
        materializeNegateConjugateForm subst names varName elemTypeStr.Value form arrExpr
    | IRGram (lExpr, rExpr, sameArray) ->
        materializeGramForm subst names varName elemTypeStr.Value lExpr rExpr sameArray
    | IRGramApply (lExpr, rExpr, xExpr) ->
        materializeGramApplyForm subst names varName elemTypeStr.Value lExpr rExpr xExpr
    | IRMatmul (lExpr, rExpr) ->
        materializeMatmulForm subst names varName elemTypeStr.Value lExpr rExpr
    // `elemTypeStr` is deliberately NOT forwarded: eigh produces TWO pools whose
    // element types can differ (complex Q, real LAM), so a single caller-supplied
    // element string cannot describe the result. The form derives both from the
    // OPERAND's type, which is the only place the pair is jointly determined.
    // Under the `Lazy` above this arm therefore never forces one either, which
    // is what inferInlineElemTypeStr's IREigh arm was working around.
    | IREigh operand ->
        materializeEighForm subst names varName operand
    | IRSolve (mExpr, rExpr) ->
        materializeSolveForm subst names varName elemTypeStr.Value mExpr rExpr
    // `elemTypeStr` not forwarded for lu: a TUPLE value (Float64 factor,
    // Int64 pivots), both derived from the operand, as for eigh.
    | IRLu mExpr ->
        materializeLuForm subst names varName mExpr
    | IRLuSolve (lExpr, pExpr, rExpr, transposed) ->
        materializeLuSolveForm subst names varName elemTypeStr.Value lExpr pExpr rExpr transposed
    // `elemTypeStr` not forwarded: a range's element is always Int64, and the
    // caller-side inference has no arm for a bare range (same Lazy discipline
    // as IREigh above -- this arm must not force it).
    | IRRange (ixs, offset) ->
        materializeRangeForm subst names varName ixs offset
    // The let-rec buffer whose zero fill the desugar proved dead (IR.IRUninit,
    // formalism 7.5): a dense, statically shaped pool, allocated and NOT
    // filled -- allocate<> already returns uninitialized storage, and every
    // cell is written by the recursion before any read.
    | IRUninit (ArrayElem ({ IndexTypes = { Extent = IRSparseKeys (SkDomain plan as src) } :: trailing } as at)) ->
        let stride = trailing |> List.fold (fun n ix -> n * Option.get (Blade.IRPrint.tryEvalIntIR ix.Extent)) 1L
        let elem = elemTypeToCpp at.ElemType
        let k = plan.Levels.Length
        let idx = $"{varName}_idx"
        let extents = trailing |> List.map (fun ix -> $"{Option.get (Blade.IRPrint.tryEvalIntIR ix.Extent)}UL")
        let decl = $$"""nested_array_utilities::Sparse<{{elem}}, {{k}}{{tabulatedTrailArg trailing.Length}}> {{varName}} { new {{elem}}[{{idx}}->cardinality * {{stride}}LL], {{idx}}, {{stride}}LL{{tabulatedTrailInit extents}} };"""
        Some (genSparseIndexFromKeys src None k idx @ [decl], [MatDomain varName])
    | IRUninit (ArrayElem at) when at.IndexTypes |> List.forall (fun ix -> ix.IxKind = IxKPlain && ix.Symmetry = SymNone && ix.Rank = 1) ->
        let exts = at.IndexTypes |> List.map (fun ix -> Blade.IRPrint.tryEvalIntIR ix.Extent)
        if exts |> List.exists Option.isNone then None
        else
        let rank = exts.Length
        let elemStr = elemTypeToCpp at.ElemType
        let extentsName = $"{varName}_extents"
        let (extentDecl, ownedExtents) =
            emitExtentsTable "" extentsName rank [ for e in exts -> (string e.Value, true) ]
        let allocDecl =
            arrayAlloc { Ind = ""; Elem = elemStr; Rank = rank; Name = varName
                         Symm = "nullptr"; Strict = None; Extents = extentsName }
        Some (extentDecl @ [ allocDecl; $"// {varName}: every cell is written by the recursion before it is read -- no zero fill (formalism 7.5)" ],
              [MatPool (varName, elemStr, rank, "nullptr", None, ownedExtents)])
    // A rank-1 ARRAY LITERAL bound inside a kernel block (`let z = [0.0, 0.0]`,
    // or the literal operand `join` lifts to a let): every other let-site emits
    // it through genArrayLiteral, but a kernel body renders its lets here, and
    // there was no arm (BL7001 "no rule for IRArrayLit in expression
    // position"). Nested (rank >= 2) literals keep that refusal.
    | IRArrayLit (elems, arrTy) when arrTy.IndexTypes.Length = 1
                                    && elems |> List.forall (fun e -> not e.IsIRArrayLit) ->
        let elemStr = elemTypeToCpp arrTy.ElemType
        let n = elems.Length
        let (extentsDecl, ownedExtents) =
            emitExtentsTable "" ($"{varName}_extents") 1 [(string n, true)]
        let vals = elems |> List.map (fun e -> $"({elemStr})({exprToCppCore subst names e})") |> String.concat ", "
        Some (
            extentsDecl @ [
                $$"""Array<{{elemStr}}, 1> {{varName}} = { new {{elemStr}}[{{max n 1}}]{ {{vals}} }, {{varName}}_extents };"""
            ],
            [MatRawData (varName, ownedExtents)]
        )
    // A RANK-2 ARRAY LITERAL inside a kernel block (gap G245 (b): `let mut m:
    // Array<Float64 like R, C> = [[1.0, 2.0], [3.0, 4.0]]`, and the literal a
    // rebinding `m = [[..]]` lifts to a let): a dense pool of the literal's
    // static shape (the IRUninit arm's allocation), filled row by row in
    // source order -- each cell converted to the element type, as
    // genArrayLiteral does. A rebinding takes the new pool; a view of the old
    // storage keeps it (the G227 decision).
    | IRArrayLit (rows, arrTy) when arrTy.IndexTypes.Length = 2
                                   && arrTy.IndexTypes |> List.forall (fun ix -> ix.IxKind = IxKPlain && ix.Symmetry = SymNone && ix.Rank = 1)
                                   && not rows.IsEmpty
                                   && rows |> List.forall (function
                                        | IRArrayLit (cells, _) -> cells |> List.forall (fun c -> not c.IsIRArrayLit)
                                        | _ -> false) ->
        let cellsOf = rows |> List.map (function IRArrayLit (cells, _) -> cells | _ -> [])
        let nr = cellsOf.Length
        let nc = cellsOf.Head.Length
        let exts = arrTy.IndexTypes |> List.map (fun ix -> Blade.IRPrint.tryEvalIntIR ix.Extent)
        if nc = 0 || cellsOf |> List.exists (fun r -> r.Length <> nc)
           || exts <> [ Some (int64 nr); Some (int64 nc) ] then None
        else
        let elemStr = elemTypeToCpp arrTy.ElemType
        let extentsName = $"{varName}_extents"
        let (extentDecl, ownedExtents) =
            emitExtentsTable "" extentsName 2 [ (string nr, true); (string nc, true) ]
        let allocDecl =
            arrayAlloc { Ind = ""; Elem = elemStr; Rank = 2; Name = varName
                         Symm = "nullptr"; Strict = None; Extents = extentsName }
        let fills =
            cellsOf |> List.mapi (fun i cells ->
                cells |> List.mapi (fun j c -> $"{varName}[{i}][{j}] = ({elemStr})({exprToCppCore subst names c});"))
            |> List.concat
        Some (extentDecl @ [ allocDecl ] @ fills,
              [MatPool (varName, elemStr, 2, "nullptr", None, ownedExtents)])
    // A RAGGED or DEPENDENT-INDEX literal of bracketed rows (gap G597), where the
    // block is not a called body's own statement list (kernelBodyNeedsCall): a
    // fold's or a mask's kernel, a block inside an expression. genRaggedCells'
    // layout: one pool under one row table, one store a cell in source order,
    // static length tables. Always the heap, since the block may hand the value
    // on; renderLetExpr frees it where it proves the block keeps it.
    | IRArrayLit (rows, arrTy) when isTwoLevelRagged arrTy && not rows.IsEmpty
                                   && rows |> List.forall (function
                                        | IRArrayLit (cells, _) ->
                                            cells |> List.forall (fun c -> match stripUnits (inferExprType c) with ArrayElem _ -> false | _ -> true)
                                        | _ -> false) ->
        let cellsOf = rows |> List.map (function IRArrayLit (cells, _) -> cells | _ -> [])
        let lens = cellsOf |> List.map List.length
        // a dependent index states its row lengths: the literal must have them
        let declared =
            if not (isDepIdxArrayType arrTy) then Some (List.map int64 lens)
            else
                let outer = arrTy.IndexTypes[0]
                let stated = [ for i in 0 .. rows.Length - 1 -> evalDepIdxExtent outer.Id (int64 i) arrTy.IndexTypes[1].Extent ]
                if Blade.IRPrint.tryEvalIntIR outer.Extent = Some (int64 rows.Length)
                   && stated = (lens |> List.map (int64 >> Some))
                then Some (List.map int64 lens)
                else None
        if declared <> Some (List.map int64 lens) then None
        else
        let elemStr = elemTypeToCpp arrTy.ElemType
        let offsets = lens |> List.scan (+) 0
        let n = lens.Length
        let table (xs: int list) = xs |> List.map string |> String.concat ", "
        let pool = avoidUserSpelled ($"{varName}__pool")
        let rowTable = avoidUserSpelled ($"{varName}__rows")
        let decls =
            [ $"static constexpr const size_t {varName}_extents[1] = {{{n}}};"
              $"static constexpr const size_t {varName}_lens[{n}] = {{{table lens}}};"
              $"static constexpr const size_t {varName}_offsets[{n + 1}] = {{{table offsets}}};"
              $"{elemStr}* {pool} = new {elemStr}[{max 1 (List.last offsets)}];"
              $"{elemStr}** {rowTable} = new {elemStr}*[{n}];"
              $"for (size_t __ri = 0; __ri < {n}; __ri++) {rowTable}[__ri] = {pool} + {varName}_offsets[__ri];"
              $"Ragged<{elemStr}> {varName} = {{ {rowTable}, {varName}_extents, {varName}_lens, {varName}_offsets }};" ]
        let stores =
            List.concat cellsOf |> List.mapi (fun k c -> $"{pool}[{k}] = {exprToCppCore subst names c};")
        Some (decls @ stores, [MatRaggedPool (varName, pool)])
    | _ -> None


and materializeRangeForm (subst: SubstMap) (names: Map<IRId, string>) (varName: string) (ixs: IRIndexType list) (offset: IRExpr option) : (string list * MaterializedAlloc list) option =
    // A BARE range in value position (`let xs = 0..n` / `let r = range<I>`,
    // `reduce(0..n, (+))` via the lift pass, either behind `|> compute`):
    // materialize the iota it denotes, x[i] = offset + i. Inside a combinator
    // a range never becomes a value -- the nest peels it as induction values,
    // which is the whole point of a virtual array; this arm is only for the
    // positions that consume a materialized array by name.
    //
    // Only the single-slot plain dense form has a standalone value meaning:
    // compound/sparse/halo slots enumerate coordinate SETS (their "element"
    // is not a storable position), and a multi-slot range only means anything
    // to a loop nest -- those answer None and keep their refusal.
    match ixs with
    | [ ix ] when ix.IxKind = IxKPlain && ix.Rank = 1
                  && (match ix.Tag with
                      | Some t -> not (t.StartsWith haloWinTagPrefix)
                      | None -> true) ->
        // G209: the bounds evaluated ONCE, lo then hi (rangeBoundLines), a
        // negative extent an empty range
        let (boundDecls, boundTexts, offStr) =
            rangeBoundLines (exprToCppCore subst names) ($"{varName}__rb") [ ix ] offset
        let boundDim =
            match tryEvalIntIR ix.Extent with
            | Some n -> (string n, true)
            | None -> (List.head boundTexts, false)
        let (extentsDecl, ownedExtents) =
            emitExtentsTable "" ($"{varName}_extents") 1 [boundDim]
        let bound = fst boundDim
        Some (
            boundDecls @ extentsDecl @ [
                $$"""Array<int64_t, 1> {{varName}} = { new int64_t[{{bound}}], {{varName}}_extents };"""
                $"for (size_t __ri = 0; __ri < {bound}; __ri++) {varName}[__ri] = (int64_t)__ri + (int64_t)({offStr});"
            ],
            [MatRawData (varName, ownedExtents)]
        )
    | _ -> None


/// How the cell function of a `sort` or a `mask` is called, once a cell: the lines that set the call up, its
/// name, and the callable where one is known. A known callable of one parameter is called through its wrapper
/// closure. A FUNCTION VALUE no resolution reaches (a function-typed parameter, `let kf = factory(-1.0)`) is
/// called as the value it is, bound once, as renderReduceExpr does for a fold kernel (G260, G356, G1051).
/// None: neither; the caller refuses.
and cellFunctionCall (subst: SubstMap) (names: Map<IRId, string>) (varName: string) (fn: IRExpr) : (string list * string * IRCallable option) option =
    match resolveCallable fn with
    | Some callable when callable.Params.Length = 1 ->
        let (code, wname) = genCallableWrapper names varName callable
        Some (code, wname, Some callable)
    | Some _ -> None
    | None when isCellFunctionValue fn ->
        let kname = $"{varName}__sk"
        Some ([ $"auto&& {kname} = {exprToCppCore subst names fn};" ], kname, None)
    | None -> None

and materializeMaskForm (subst: SubstMap) (names: Map<IRId, string>) (varName: string) (elemTypeStr: string) (arrExpr: IRExpr) (predExpr: IRExpr) : (string list * MaterializedAlloc list) option =
    materializeMaskFormCounted subst names varName elemTypeStr arrExpr predExpr None None
    |> Option.map (fun (stmts, allocs, _, _) -> (stmts, allocs))

/// `materializeMaskForm` that may also COUNT the kept cells in the same pass
/// (compaction fusion, Blade.Optimize.planCompactionFusion): with
/// `countVar = Some c`, the rank-1 callable arm declares `size_t c = 0` and
/// adds each stored bit to it. The third component says whether it counted
/// (only that arm does; every other arm answers false and the compound keeps
/// its own count).
///
/// T4a (`gather = Some plan`, the plan's GatherAtMask): the same pass also
/// GATHERS the compound -- the predicate's own load of `x[i]` is stored at
/// the cursor of an n + 1 private value buffer (and `i` into an n + 1
/// kept-position buffer when the table is built), the cursor being the count
/// itself -- and feeds the serial chains of the compound's in-pass folds
/// (B4c's chain, moved here unchanged). For a run-time extent the single pass
/// runs only while n is under the plan's selectivity cap; otherwise this
/// arm's plain counted pass runs and the compound does B4's pass itself. The
/// fourth component is what the compound's emission adopts.
and materializeMaskFormCounted (subst: SubstMap) (names: Map<IRId, string>) (varName: string) (_elemTypeStr: string) (arrExpr: IRExpr) (predExpr: IRExpr) (countVar: string option) (gather: Blade.Optimize.CompactionPlan option) : (string list * MaterializedAlloc list * bool * Blade.Optimize.CompactionGatherCpp option) option =
    let uncounted (r: (string list * MaterializedAlloc list) option) = r |> Option.map (fun (s, a) -> (s, a, false, None))
    // mask(A, pred) -> the Bool PRESENCE array over A's own index space,
    // m[i] = pred(A[i]). One pass, no value copying: compaction belongs
    // to compound(A, m); iteration to range<CompoundIdx<m>>. A contains(B, x)
    // inside the predicate reads membership hoisting's structure when this
    // mask is a planned host (see the note on the predicate arm below).
    let arrName = exprToCppCore subst names arrExpr
    let maskRank =
        match inferExprType arrExpr with
        | ArrayElem a -> a.IndexTypes.Length
        | _ -> 1
    // A RaggedRow-typed source (mask over a peeled row param) carries its
    // length inline as .len; everything else reads .extents[0].
    // An ALL-DIMS compound source (`mask(J, p)` over a stored relation J,
    // G128): the mask is over J's present cells, so it walks the compact
    // buffer in J's lex order -- `size()` cells of `.data` -- and its bits
    // are the flat Bool array the compound index of `compound(J, keep)`
    // compacts by position (the interpreter's compoundToDense view).
    // G146 (1) (round 4 wave 5 lane c): a compound WITH TRAILING plain dense
    // dims (`Array<T like CompoundIdx<m>, K>`) is the same walk -- its compact
    // buffer holds `size()` = cardinality x trailing_stride cells in storage
    // order, and the Bool compound shares its index AND its trailing stride
    // (the interpreter's twin keeps both). It used to be refused here while
    // the interpreter flattened it.
    let compoundSrc =
        match inferExprType arrExpr with
        | ArrayElem a ->
            isCompoundArrayType a
            && (match a.IndexTypes with
                | [ _ ] -> true
                | head :: trailing ->
                    head.IxKind = IxKCompound
                    && trailing |> List.forall (fun ix -> ix.IxKind = IxKPlain && ix.Symmetry = SymNone && ix.Rank = 1)
                | [] -> false)
        | _ -> false
    let srcBoundDim =
        match inferExprType arrExpr with
        | _ when compoundSrc -> ($"{arrName}.size()", false)
        | ArrayElem a when isRaggedRowType a -> ($"{arrName}.len", false)
        | ArrayElem a -> extentDimOfArray a arrName 0
        | _ -> ($"{arrName}.extents[0]", false)
    let srcBound = fst srcBoundDim
    // The cell read `{arrCell}[i]`: the compact buffer for a compound source.
    let arrCell = if compoundSrc then $"{arrName}.data" else arrName
    // The mask over a compound IS a compound-typed Bool array (its type keeps
    // the source's CompoundIdx): `Compound<bool, R>` over a fresh bit buffer
    // that SHARES the source's index (MatDomain gives the share back), so every
    // compound consumer -- the print pass, folds, extents -- reads it as one.
    let varCell = if compoundSrc then $"{varName}.data" else varName
    let compoundRank, trailArg, trailInit =
        match inferExprType arrExpr with
        | ArrayElem a when compoundSrc ->
            (a.IndexTypes |> List.tryFind (fun ix -> ix.IxKind = IxKCompound) |> Option.map (_.Rank) |> Option.defaultValue 1),
            tabulatedTrailArg (a.IndexTypes.Length - 1), tabulatedTrailOf arrName a
        | _ -> 1, "", ""
    let declareMask () =
        if compoundSrc then
            $$"""nested_array_utilities::Compound<bool, {{compoundRank}}{{trailArg}}> {{varName}} { new bool[{{srcBound}}], nested_array_utilities::share_compound_index({{arrName}}.idx), {{arrName}}.trailing_stride{{trailInit}} };"""
        else
            $$"""Array<bool, 1> {{varName}} = { new bool[{{srcBound}}], {{varName}}_extents };"""
    // Companion extents table under the shared rule (emitExtentsTable): heap
    // when the bound is a runtime read, static constexpr when the source's
    // index record pinned it. NOT a frame-local `size_t[1]` -- this mask can be
    // returned out of the function body that built it. A compound mask has
    // none (its extent is its shared index's cardinality).
    let (extentsDecl, ownedExtents) =
        if compoundSrc then ([], None)
        else emitExtentsTable "" ($"{varName}_extents") 1 [srcBoundDim]
    // RANK-k over a plain dense source (the masked read's presence mask over
    // a rank-k stored variable, `mask(A, p)` over a matrix): the Bool array
    // keeps A's whole index space, allocated like any dense array, and the
    // predicate walks both contiguous row-major pools in step -- the cell
    // order compound()'s index build reads the mask in.
    let plainDenseSource =
        match inferExprType arrExpr with
        | ArrayElem a ->
            not (isRaggedRowType a)
            && a.IndexTypes |> List.forall (fun ix -> ix.IxKind = IxKPlain && ix.Symmetry = SymNone && ix.Rank = 1)
        | _ -> false
    if maskRank > 1 && plainDenseSource then
        match cellFunctionCall subst names varName predExpr, inferExprType arrExpr with
        | Some (wrapperCode, wname, _), ArrayElem a ->
            let dims = [ for d in 0 .. maskRank - 1 -> extentDimOfArray a arrName d ]
            let (extDecl, owned) = emitExtentsTable "" ($"{varName}_extents") maskRank dims
            let total = dims |> List.map (fun (e, _) -> $"(size_t)({e})") |> String.concat " * "
            let srcElemStr = elemTypeToCpp a.ElemType
            uncounted (Some (
                wrapperCode @ extDecl @ [
                    denseDecl "" "bool" maskRank varName ($"{varName}_extents")
                    $"{{ bool* __mp = nested_array_utilities::pool_base({varName}.data);"
                    $"  {srcElemStr}* __ms = nested_array_utilities::pool_base({arrName}.data);"
                    $"  for (size_t __mi = 0; __mi < {total}; __mi++) __mp[__mi] = {wname}(__ms[__mi]); }}"
                ],
                [MatPool (varName, "bool", maskRank, "nullptr", None, owned)]
            ))
        | _ ->
            uncounted (Some ([refusalErrorLine "" ($"Blade codegen: mask over a rank-{maskRank} array needs a one-parameter predicate")], []))
    elif maskRank <> 1 && not compoundSrc then
        uncounted (Some ([refusalErrorLine "" ($"Blade codegen: mask over a rank-{maskRank} array is supported over plain dense arrays only (packed, ragged, compound and sparse sources have no row-major pool)")], []))
    else
    match cellFunctionCall subst names varName predExpr with
    | Some (wrapperCode, wname, _) ->
        // Emit the per-element predicate call. genCallableWrapper calls the
        // predicate by NAME, so a contains inside it is rendered in the
        // lifted function's own body: when this mask is a planned
        // membership-hoist host (Optimize.MemberHoistTable), that body's
        // IRContains arm reads the file-scope structure the host's build
        // filled (testing its `kind` first), else the as-written scan.
        let predParamName = $"__{varName}_x"
        // Source element type (elemTypeStr is the RESULT type, i.e. bool).
        let srcElemStr =
            match inferExprType arrExpr with
            | ArrayElem a -> elemTypeToCpp a.ElemType
            | _ -> "double"
        // The compaction's count, taken in this pass: the bit as stored, so
        // the count is exactly the kept cells.
        let countedLoop (ind: string) (c: string) =
            [ $$"""{{ind}}for (size_t __mi = 0; __mi < {{srcBound}}; __mi++) {"""
              $"{ind}    {srcElemStr} {predParamName} = {arrCell}[__mi];"
              $"{ind}    const bool __{varName}_k = {wname}({predParamName});"
              $"{ind}    {varCell}[__mi] = __{varName}_k;"
              $"{ind}    {c} += (size_t)__{varName}_k;"
              $"{ind}}}" ]
        let (loop, gathered) =
            match countVar, gather with
            | None, _ ->
                ([ $$"""for (size_t __mi = 0; __mi < {{srcBound}}; __mi++) {"""
                   $"    {srcElemStr} {predParamName} = {arrCell}[__mi];"
                   $"    {varCell}[__mi] = {wname}({predParamName});"
                   "}" ], None)
            | Some c, None ->
                ([ $"size_t {c} = 0;" ] @ countedLoop "" c, None)
            | Some c, Some plan when plan.Shared.IsSome ->
                // T4c + T4a: the shared selection's ONE pass is this mask
                // pass -- per 256-cell block the predicate loop, then the
                // branchless gather of EVERY companion's source cell at the
                // one cursor `c` (and `i` into the shared position buffer
                // when any companion demands it), n + 1 private cells per
                // buffer; each companion's serial chain fed after each
                // block. Published to the selection (`BuiltCpp`), which the
                // first companion completes and every companion adopts.
                let s = plan.Shared.Value
                let maskSrc =
                    match arrExpr with
                    | IRVar (sid, _) -> Some sid
                    | _ -> None
                let members =
                    s.Members |> List.map (fun (cid, _, src) ->
                        let srcName = if Some src = maskSrc then Some arrName else Map.tryFind src names
                        (cid, srcName, elemTypeToCpp (s.ElemTypes[cid])))
                if members |> List.exists (fun (_, n, _) -> n.IsNone) then
                    // a source this emission cannot name: the plain counted
                    // pass; the first companion runs the joint pass itself
                    ([ $"size_t {c} = 0;" ] @ countedLoop "" c, None)
                else
                let bufs = members |> List.mapi (fun j (cid, n, e) -> (cid, n.Value, e, $"{varName}__sv{j}"))
                let gp = if s.PositionsNeeded then Some $"{varName}__sp" else None
                let feeds =
                    bufs |> List.collect (fun (cid, _, _, buf) ->
                        Blade.Optimize.CompactionTable.foldsOf cid |> List.choose (fun f ->
                            if not f.InPass then None
                            else
                            match resolveCallable f.FoldKernel with
                            | Some cl when cl.Params.Length = 2 && not (fpReassocEnabled () && foldReorderLicensed cl) -> Some (f, cl, buf)
                            | _ -> None))
                    |> List.mapi (fun k (f, cl, buf) ->
                        let (wcode, wn) = genCallableWrapper names $"{varName}__fold{k}" cl
                        (f, $"{varName}__fold{k}", wcode, wn, buf))
                if not feeds.IsEmpty then (foldLanesUsedCell ()).Value <- true
                let feedDecls =
                    feeds |> List.collect (fun (_, acc, wcode, _, _) -> wcode @ [ $"double {acc} = double(0);" ])
                let block (body: string) (lo: string) (hi: string) =
                    [ $"{body}for (size_t __mi = {lo}; __mi < {hi}; __mi++) {{"
                      $"{body}    {srcElemStr} {predParamName} = {arrCell}[__mi];"
                      $"{body}    {varCell}[__mi] = {wname}({predParamName});"
                      $"{body}}}"
                      $"{body}for (size_t __mi = {lo}; __mi < {hi}; __mi++) {{" ]
                    @ (bufs |> List.map (fun (_, src, _, buf) -> $"{body}    {buf}[{c}] = {src}[__mi];"))
                    @ (gp |> Option.map (fun p -> [ $"{body}    {p}[{c}][0] = __mi;" ]) |> Option.defaultValue [])
                    @ [ $"{body}    {c} += (size_t){varCell}[__mi];"
                        $"{body}}}" ]
                let alloc (ind: string) (declare: bool) =
                    (bufs |> List.map (fun (_, _, e, buf) ->
                        let vt = if declare then e + "* " else ""
                        $"{ind}{vt}{buf} = new {e}[(size_t)({srcBound}) + 1];"))
                    @ (gp |> Option.map (fun p ->
                        let pt = if declare then "compound_index_t<1>::IDX* " else ""
                        [ $"{ind}{pt}{p} = new compound_index_t<1>::IDX[(size_t)({srcBound}) + 1];" ]) |> Option.defaultValue [])
                let pass (ind: string) =
                    compactionBlockLoopMulti ind $"{varName}__g" srcBound "double" c
                        (feeds |> List.map (fun (_, acc, _, wn, buf) -> (acc, wn, buf))) block
                let alsoPos = if gp.IsSome then " and the shared kept positions" else " (positions elided)"
                let what = $"// compaction fusion v2, shared selection (T4c + T4a): `{varName}`'s pass also gathers its {bufs.Length} companions{alsoPos} -- one sweep of the sources (per 256-cell block: the predicate loop, then the gather over the L1-resident block), n + 1 private cells per buffer, m + 1 touched"
                let lines, guard =
                    match s.StaticN with
                    | Some _ -> ([ what; $"size_t {c} = 0;" ] @ alloc "" true @ feedDecls @ pass "", None)
                    | None ->
                        let g = $"{varName}__one"
                        ([ what
                           $"size_t {c} = 0;"
                           $"const bool {g} = (size_t)({srcBound}) < (size_t){s.SelCapCells}ULL;" ]
                         @ (bufs |> List.map (fun (_, _, e, buf) -> $"{e}* {buf} = nullptr;"))
                         @ (gp |> Option.map (fun p -> [ $"compound_index_t<1>::IDX* {p} = nullptr;" ]) |> Option.defaultValue [])
                         @ feedDecls
                         @ [ $"if ({g}) {{" ]
                         @ alloc "    " false
                         @ pass "    "
                         @ [ "} else {" ]
                         @ countedLoop "    " c
                         @ [ "}" ], Some g)
                for (f, acc, _, _, _) in feeds do f.EmittedCpp.Value <- Some acc
                s.BuiltCpp.Value <-
                    Some { Blade.Optimize.SharedSelectionCpp.Index = None
                           Blade.Optimize.SharedSelectionCpp.Compacts = bufs |> List.map (fun (cid, _, _, buf) -> (cid, buf)) |> Map.ofList
                           Blade.Optimize.SharedSelectionCpp.Pos = gp
                           Blade.Optimize.SharedSelectionCpp.Guard = guard
                           Blade.Optimize.SharedSelectionCpp.Feeds = feeds |> List.map (fun (_, acc, _, wn, buf) -> (acc, wn, buf))
                           Blade.Optimize.SharedSelectionCpp.AtMask = true }
                (lines, None)
            | Some c, Some plan ->
                // T4a: x is read ONCE here -- predicate, bit, the kept value
                // (and position) stored at the cursor `c`, which is the
                // count. n + 1 private cells per buffer: the n branchless
                // stores land on the m + 1 cells 0..m, the last one the slack
                // the store after the last kept cell needs (never exposed).
                let gv = $"{varName}__gv"
                let gp = if plan.PositionsNeeded then Some $"{varName}__gp" else None
                let folds = Blade.Optimize.CompactionTable.foldsOf plan.CompoundId
                let feeds =
                    folds |> List.choose (fun f ->
                        if not f.InPass then None
                        else
                        match resolveCallable f.FoldKernel with
                        | Some cl when cl.Params.Length = 2 && not (fpReassocEnabled () && foldReorderLicensed cl) -> Some (f, cl)
                        | _ -> None)
                    |> List.mapi (fun k (f, cl) ->
                        let (wcode, wn) = genCallableWrapper names $"{varName}__fold{k}" cl
                        (f, $"{varName}__fold{k}", wcode, wn))
                if not feeds.IsEmpty then (foldLanesUsedCell ()).Value <- true
                let feedDecls =
                    feeds |> List.collect (fun (_, acc, wcode, _) -> wcode @ [ $"{srcElemStr} {acc} = {srcElemStr}(0);" ])
                // One 256-cell block: the predicate over the block first (the
                // vectorizable loop the counted mask pass is), then the
                // branchless gather over the same block, whose x and bits are
                // L1-resident -- x is swept from memory once.
                let block (body: string) (lo: string) (hi: string) =
                    [ $"{body}for (size_t __mi = {lo}; __mi < {hi}; __mi++) {{"
                      $"{body}    {srcElemStr} {predParamName} = {arrCell}[__mi];"
                      $"{body}    {varCell}[__mi] = {wname}({predParamName});"
                      $"{body}}}"
                      $"{body}for (size_t __mi = {lo}; __mi < {hi}; __mi++) {{"
                      $"{body}    {gv}[{c}] = {arrCell}[__mi];" ]
                    @ (gp |> Option.map (fun p -> [ $"{body}    {p}[{c}][0] = __mi;" ]) |> Option.defaultValue [])
                    @ [ $"{body}    {c} += (size_t){varCell}[__mi];"
                        $"{body}}}" ]
                let alloc (ind: string) (declare: bool) =
                    let vt = if declare then srcElemStr + "* " else ""
                    let pt = if declare then "compound_index_t<1>::IDX* " else ""
                    [ $"{ind}{vt}{gv} = new {srcElemStr}[(size_t)({srcBound}) + 1];" ]
                    @ (gp |> Option.map (fun p -> [ $"{ind}{pt}{p} = new compound_index_t<1>::IDX[(size_t)({srcBound}) + 1];" ]) |> Option.defaultValue [])
                let pass (ind: string) =
                    compactionBlockLoop ind $"{varName}__g" srcBound srcElemStr gv c
                        (feeds |> List.map (fun (_, acc, _, wn) -> (acc, wn))) block
                let alsoPos = if gp.IsSome then " and its kept positions" else " (positions elided)"
                let what = $"// compaction fusion v2 (T4a): `{varName}`'s pass also gathers `{plan.CompoundName}`{alsoPos} -- one sweep of x (per 256-cell block: the predicate loop, then the gather over the L1-resident block), n + 1 private cells per buffer, m + 1 touched"
                let lines, guard =
                    match plan.StaticN with
                    | Some _ ->
                        ([ what; $"size_t {c} = 0;" ] @ alloc "" true @ feedDecls @ pass "", None)
                    | None ->
                        let g = $"{varName}__one"
                        ([ what
                           $"size_t {c} = 0;"
                           // the selectivity cap (BLADE_TILE_TUNE sel_cap), checked as n < cells: no product can overflow
                           $"const bool {g} = (size_t)({srcBound}) < (size_t){plan.SelCapCells}ULL;"
                           $"{srcElemStr}* {gv} = nullptr;" ]
                         @ (gp |> Option.map (fun p -> [ $"compound_index_t<1>::IDX* {p} = nullptr;" ]) |> Option.defaultValue [])
                         @ feedDecls
                         @ [ $"if ({g}) {{" ]
                         @ alloc "    " false
                         @ pass "    "
                         @ [ "} else {" ]
                         @ countedLoop "    " c
                         @ [ "}" ], Some g)
                for (f, acc, _, _) in feeds do f.EmittedCpp.Value <- Some acc
                (lines, Some { Blade.Optimize.CompactionGatherCpp.Compact = gv; Blade.Optimize.CompactionGatherCpp.Pos = gp; Blade.Optimize.CompactionGatherCpp.Guard = guard
                               Blade.Optimize.CompactionGatherCpp.Feeds = feeds |> List.map (fun (_, acc, _, wn) -> (acc, wn)) })
        Some (
            wrapperCode @ extentsDecl @ [
                declareMask () ]
            @ loop,
            // Raw `new bool[n]` backing plus whatever `<varName>_extents` turned
            // out to own. A downstream compound() copies the bits at
            // construction (genCompoundIndexFromMask), so
            // nothing outlives this scope by pointing INTO the mask. One over a compound
            // holds a share of that array's index besides its bits.
            [(if compoundSrc then MatDomain varName else MatRawData (varName, ownedExtents))],
            countVar.IsSome,
            gathered
        )
    | None ->
        uncounted (Some ([refusalErrorLine "" (cellFunctionRefusal "mask")], []))



/// The walk of a rank-1 set-op operand (unique / intersect / union): its
/// element count and its i-th element. A DENSE operand keeps `.extents[0]` and
/// `operator[]`. A rank-1 COMPOUND or SPARSE operand -- `unique(compound(c,
/// keep))`, the filtered key set -- has neither member (nested_array_types.hpp
/// `Compound` / `Sparse` are a compact buffer plus an index): it walks its
/// compact buffer in storage order, `.idx->cardinality` cells through
/// `.data[i]` -- the cells, and the order, the interpreter's compoundToDense /
/// sparse operand form hands the same set op, and the convention
/// materializeSortForm already uses for the same operands.
and setOpOperandWalk (subst: SubstMap) (names: Map<IRId, string>) (expr: IRExpr) : string * (string -> string) =
    let nm = exprToCppCore subst names expr
    match inferExprType expr with
    | ArrayElem at when (isCompoundArrayType at || isSparseArrayType at) && at.IndexTypes.Length = 1 ->
        ($"{nm}.idx->cardinality", (fun i -> $"{nm}.data[{i}]"))
    | _ -> ($"{nm}.extents[0]", (fun i -> $"{nm}[{i}]"))

/// The result of a set op is its `<v>__seen` index's key array, copied out at its
/// exact size (the cardinality is data-dependent, so always the heap arm of the
/// shared companion-extents rule: the result can leave the body that computed it).
and setOpResult (varName: string) (elemTypeStr: string) (scan: string list) : (string list * MaterializedAlloc list) option =
    let (extentsDecl, ownedExtents) =
        emitExtentsTable "" ($"{varName}_extents") 1 [($"{varName}__count", false)]
    Some (
        [ $"blade_rt::first_index<{elemTypeStr}> {varName}__seen;" ]
        @ scan
        @ [ $"size_t {varName}__count = {varName}__seen.size();" ]
        @ extentsDecl
        @ [ $$"""Array<{{elemTypeStr}}, 1> {{varName}} = { new {{elemTypeStr}}[{{varName}}__count], {{varName}}_extents };"""
            $"for (size_t __si = 0; __si < {varName}__count; __si++) {varName}[__si] = {varName}__seen.keys[__si];" ],
        [MatRawData (varName, ownedExtents)])

and materializeIntersectForm (subst: SubstMap) (names: Map<IRId, string>) (varName: string) (elemTypeStr: string) (aExpr: IRExpr) (bExpr: IRExpr) : (string list * MaterializedAlloc list) option =
    // SQL INTERSECT: the distinct values of A that B holds, in first-occurrence
    // order from A.
    let (aBound, aAt) = setOpOperandWalk subst names aExpr
    let (bBound, bAt) = setOpOperandWalk subst names bExpr
    setOpResult varName elemTypeStr [
        $"blade_rt::first_index<{elemTypeStr}> {varName}__b_set;"
        $"""for (size_t __si = 0; __si < {bBound}; __si++) {varName}__b_set.insert({bAt "__si"});"""
        $$"""for (size_t __si = 0; __si < {{aBound}}; __si++) {"""
        $"""    {elemTypeStr} __x = {aAt "__si"};"""
        $"    if ({varName}__b_set.find(__x) != {varName}__b_set.npos) {varName}__seen.insert(__x);"
        "}" ]

and materializeUnionForm (subst: SubstMap) (names: Map<IRId, string>) (varName: string) (elemTypeStr: string) (aExpr: IRExpr) (bExpr: IRExpr) : (string list * MaterializedAlloc list) option =
    // SQL UNION: the distinct values of A, then those of B that A lacks, each in
    // first-occurrence order.
    let (aBound, aAt) = setOpOperandWalk subst names aExpr
    let (bBound, bAt) = setOpOperandWalk subst names bExpr
    setOpResult varName elemTypeStr [
        $"""for (size_t __si = 0; __si < {aBound}; __si++) {varName}__seen.insert({aAt "__si"});"""
        $"""for (size_t __si = 0; __si < {bBound}; __si++) {varName}__seen.insert({bAt "__si"});""" ]

and materializeUniqueForm (subst: SubstMap) (names: Map<IRId, string>) (varName: string) (elemTypeStr: string) (aExpr: IRExpr) : (string list * MaterializedAlloc list) option =
    // The distinct values of A in first-occurrence order.
    let (aBound, aAt) = setOpOperandWalk subst names aExpr
    setOpResult varName elemTypeStr [
        $"""for (size_t __ui = 0; __ui < {aBound}; __ui++) {varName}__seen.insert({aAt "__ui"});""" ]


// WALKER: evaluator -- emits sort(A, key) for a resolved one-parameter key, a key that is a function value (called as the value) or the identity-source / gather forms; an unresolved non-function key is refused (exprError), never sorted by a constant key
and materializeSortForm (subst: SubstMap) (names: Map<IRId, string>) (varName: string) (elemTypeStr: string) (arrExpr: IRExpr) (keyExpr: IRExpr) : (string list * MaterializedAlloc list) option =
    // sort(A, key): STABLE ascending by key under the TOTAL preorder
    // `blade_rt::sort_key_less` (NaN keys first, all NaNs tie; -0.0 and +0.0
    // tie; docs/features/sql.md section 9) -- the interpreter's F# `compare`.
    // Under a strict weak order the stable result is unique, so every form
    // below yields the same permutation (Blade.OptimizeSort, `sort-form v1`).
    //
    // The key callable emits as a local wrapper closure (`__wrap_<id>_<var>`)
    // forwarding to the lifted function with captures by reference.
    // A key that is a function value is called as it is (cellFunctionCall), with
    // no key cache: no plan names it. Anything else is refused.
    let (wrapperCode, keyCall, keyParamCpp) =
        match cellFunctionCall subst names varName keyExpr with
        | Some (code, wname, Some callable) ->
            let p = callable.Params.Head
            let pcpp = match p.Type with ArrayElem arr -> cppArrayTypeStr arr | _ -> irTypeToCpp p.Type
            (code, wname, Some (callable.Id, pcpp))
        | Some (code, kname, None) -> (code, kname, None)
        | None -> ([], exprError (cellFunctionRefusal "sort"), None)
    let plan = keyParamCpp |> Option.bind (fun (id, _) -> Blade.OptimizeSort.SortFormTable.tryKey id)
    let keyCache = plan |> Option.exists _.KeyCache
    // The cached key buffer, in the key's OWN type (never widened), filled in
    // ascending input order; `cellAt i` renders input cell i.
    let keyBufLines (cellAt: string -> string) (bound: string) =
        let kiVar = "__ki"
        match keyParamCpp with
        | Some (_, pcpp) ->
            [ $"using {varName}__K = std::decay_t<std::invoke_result_t<decltype({keyCall})&, {pcpp}>>;"
              $"{varName}__K* {varName}__keys = new {varName}__K[{bound}];"
              $"for (size_t __ki = 0; __ki < {bound}; __ki++) {varName}__keys[__ki] = {keyCall}({cellAt kiVar});" ]
        | None -> []
    match Blade.OptimizeSort.identityRangeIx arrExpr, arrExpr with
    | Some ix, IRRange (_, offset) when plan |> Option.exists _.Identity ->
        // IDENTITY SOURCE (`sort(range<I>, key)` / `sort(lo..hi, key)`): the
        // output buffer starts as the iota lo + i and is stable-sorted IN
        // PLACE -- no index source, no permutation scratch, no gather.
        let boundDim =
            match tryEvalIntIR ix.Extent with
            | Some n -> (string n, true)
            | None -> ($"(size_t)({exprToCppCore subst names ix.Extent})", false)
        let bound = fst boundDim
        let offStr = match offset with Some o -> $"(int64_t)({exprToCppCore subst names o})" | None -> "(int64_t)0"
        let (extentsDecl, ownedExtents) = emitExtentsTable "" ($"{varName}_extents") 1 [boundDim]
        let buf = $"{varName}__buf"
        let sortLines =
            if keyCache then
                keyBufLines (fun i -> $"({elemTypeStr})((int64_t)({i}) + {varName}__off)") bound
                @ [ $$"""std::stable_sort({{buf}}, {{buf}} + {{bound}}, [&]({{elemTypeStr}} __a, {{elemTypeStr}} __b) {"""
                    $"""    return blade_rt::sort_key_less({varName}__keys[(size_t)((int64_t)__a - {varName}__off)], {varName}__keys[(size_t)((int64_t)__b - {varName}__off)]);"""
                    "});"
                    $"delete[] {varName}__keys;" ]
            else
                [ $$"""std::stable_sort({{buf}}, {{buf}} + {{bound}}, [&]({{elemTypeStr}} __a, {{elemTypeStr}} __b) {"""
                  $"""    const auto __ka = {keyCall}(__a); const auto __kb = {keyCall}(__b); return blade_rt::sort_key_less(__ka, __kb);"""
                  "});" ]
        Some (
            wrapperCode @ [
                $"const int64_t {varName}__off = {offStr};"
                $"{elemTypeStr}* {buf} = new {elemTypeStr}[{bound}];"
                $"for (size_t __si = 0; __si < {bound}; __si++) {buf}[__si] = ({elemTypeStr})((int64_t)__si + {varName}__off);"
            ] @ sortLines @ extentsDecl @ [
                $$"""Array<{{elemTypeStr}}, 1> {{varName}} = { {{buf}}, {{varName}}_extents };"""
            ],
            [MatRawData (varName, ownedExtents)])
    | _ ->
    // GENERAL FORM. A range operand without the identity plan (gate off, or a
    // key shared with a non-range site) is first materialized into a scratch
    // source `<var>__src` (its iota), freed right after the gather.
    let (srcCode, srcAllocs, arrName, isR1Compound, srcBoundDim) =
        match arrExpr with
        | IRRange (ixs, offset) ->
            (match materializeRangeForm subst names ($"{varName}__src") ixs offset with
             | Some (code, allocs) ->
                 let bd =
                     match tryEvalIntIR ixs.Head.Extent with
                     | Some n -> (string n, true)
                     | None -> ($"{varName}__src.extents[0]", false)
                 (code, allocs, $"{varName}__src", false, bd)
             | None -> ([], [], exprToCppCore subst names arrExpr, false, ($"{varName}__src.extents[0]", false)))
        | _ ->
        let arrName = exprToCppCore subst names arrExpr
        // A rank-1 compound operand (compound(A, mask(A, p)) -- the filtered
        // set) sorts its compact buffer: bound = cardinality, elements via
        // .data[i]. Sorting discards coordinate meaning by construction, so
        // the DENSE output shape is the semantically honest one. Dense
        // operands keep .extents/operator[].
        let isR1Compound =
            match inferExprType arrExpr with
            | ArrayElem at -> (isCompoundArrayType at || isSparseArrayType at) && at.IndexTypes.Length = 1
            | _ -> false
        let srcBoundDim =
            if isR1Compound then ($"{arrName}.idx->cardinality", false)
            else
                match inferExprType arrExpr with
                | ArrayElem at -> extentDimOfArray at arrName 0
                | _ -> ($"{arrName}.extents[0]", false)
        ([], [], arrName, isR1Compound, srcBoundDim)
    let (srcBoundDecls, srcBounds) = readBoundsOnce (kernelMayWrite keyExpr) [ fst srcBoundDim ]
    let srcBound = srcBounds[0]
    // Shared companion-extents rule: a sorted result is a value like any other
    // and may be returned, so the table must outlive this frame.
    let (extentsDecl, ownedExtents) =
        emitExtentsTable "" ($"{varName}_extents") 1 [srcBoundDim]
    let srcAt (i: string) = if isR1Compound then $"{arrName}.data[{i}]" else $"{arrName}[{i}]"
    let compare =
        if keyCache then $"""    return blade_rt::sort_key_less({varName}__keys[__a], {varName}__keys[__b]);"""
        // the two keys SEQUENCED, left first (function arguments are unsequenced:
        // a key that can fail must keep its failure order -- Codex review round 1)
        else $"""    const auto __ka = {keyCall}({(srcAt "__a")}); const auto __kb = {keyCall}({(srcAt "__b")}); return blade_rt::sort_key_less(__ka, __kb);"""
    // The scratch source's own pool (a gate-off range operand) is freed after
    // the gather with everything else of this form; its descriptor is not
    // registered (one free, never at scope exit as well).
    let srcFree =
        srcAllocs |> List.collect (fun a ->
            match a with
            | MatRawData (n, owned) -> [ $"delete[] {n}.data;" ] @ (match owned with Some ex -> [ $"delete[] {ex};" ] | None -> [])
            | _ -> [])
    Some (
        wrapperCode @ srcCode @ srcBoundDecls
        @ (if keyCache then keyBufLines srcAt srcBound else []) @ [
            $"size_t* {varName}__perm = new size_t[{srcBound}];"
            $"for (size_t __pi = 0; __pi < {srcBound}; __pi++) {varName}__perm[__pi] = __pi;"
            $$"""std::stable_sort({{varName}}__perm, {{varName}}__perm + {{srcBound}}, [&](size_t __a, size_t __b) {"""
            compare
            "});"
        ] @ (if keyCache then [ $"delete[] {varName}__keys;" ] else []) @ extentsDecl @ [
            $$"""Array<{{elemTypeStr}}, 1> {{varName}} = { new {{elemTypeStr}}[{{srcBound}}], {{varName}}_extents };"""
            $"""for (size_t __si = 0; __si < {srcBound}; __si++) {varName}[__si] = {(srcAt (sprintf "%s__perm[__si]" varName))};"""
            // The permutation scratch dies with the gather: freed HERE, not
            // registered for a scope-exit free (which never runs at main's top
            // level, skips an escaping owner, and is dropped in expression
            // position -- three ways it used to outlive the sort).
            $"delete[] {varName}__perm;"
        ] @ srcFree,
        [MatRawData (varName, ownedExtents)]
    )


and materializeTransposeForm (subst: SubstMap) (names: Map<IRId, string>) (varName: string) (elemTypeStr: string) (arrExpr: IRExpr) (d1: int) (d2: int) : (string list * MaterializedAlloc list) option =
    // Hard transpose: allocate a fresh pool at the SWAPPED extents and copy
    // every element with axes d1/d2 exchanged. The result is an independent
    // array (new pool, new row-pointers) -- no aliasing back to the source,
    // which is why this is always correct (never a soft/view transpose).
    // General rank: an N-deep nested loop over the SOURCE extents; the
    // destination subscript list is the source loop vars with positions
    // d1 and d2 swapped. TypeCheck guarantees both axes are arity-1 SymNone,
    // so the source is rectangular and every dim is a single plain Idx.
    let arrName = exprToCppCore subst names arrExpr
    (match inferExprType arrExpr with
     | ArrayElem arrTy ->
        let rank = arrTy.IndexTypes.Length
        let extentsName = $"{varName}_extents"
        // Source loop variables, one per dimension.
        // (never a tuple binding's `__tup_<id>`: an output spelled `up`, lane x3)
        let srcVar d = $"""__t{(prefixFamilyHole ((=) "up") varName)}_{d}"""
        // Destination extents = source extents with d1/d2 swapped.
        let swapDim d = if d = d1 then d2 elif d = d2 then d1 else d
        // Shared companion-extents rule (emitExtentsTable): the transposed
        // wrapper is returnable, so the table is static-constexpr when every
        // swapped axis is pinned and heap otherwise -- never frame-local.
        let (extentDecl, ownedExtents) =
            emitExtentsTable "" extentsName rank
                [ for d in 0 .. rank - 1 -> extentDimOfArray arrTy arrName (swapDim d) ]
        let allocDecl =
            arrayAlloc { Ind = ""; Elem = elemTypeStr; Rank = rank; Name = varName
                         Symm = "nullptr"; Strict = None; Extents = extentsName }
        // Nested copy loops over the SOURCE extents. Bounds go through the
        // shared literal-or-runtime rule, so a source with statically pinned
        // axes copies under literal trip counts (the extents TABLE above is a
        // shape record consumed once by allocate<> and stays a runtime copy).
        let (boundDecls, bounds) =
            readBoundsOnce false [ for d in 0 .. rank - 1 -> literalOrRuntimeExtentOfArray arrTy arrName d ]
        let openLoops =
            boundDecls
            @ [ for d in 0 .. rank - 1 ->
                let ind = String.replicate d "    "
                $"{ind}for (size_t {(srcVar d)} = 0; {(srcVar d)} < {bounds[d]}; {(srcVar d)}++) {{" ]
        // A matrix is copied by DESTINATION rows, through the two pools: the
        // writes are one contiguous run and the reads have one stride, so the
        // inner loop vectorizes; in source order both sides walk a row table
        // and nothing does. 256 source rows at a time, so that a tall source
        // does not touch more lines (and pages) a column than the caches hold.
        // Measured (bench/micro/vectors/transpose.cpp): 0.31 to 0.75 of the
        // source-ordered copy from 11 x 13 up; a run of 3 or 5 cells is slower,
        // so under 8 known source rows the plain nest stays. Every cell is
        // written once either way.
        let byDestinationRows =
            rank = 2 && d1 <> d2
            && Blade.OptimizeGates.directRowsEnabled ()
            && not arrTy.IsVirtual && List.forall isPlainDenseAxis arrTy.IndexTypes
            && (match arrExpr with IRVar _ -> true | _ -> false)
            && (match literalExtentOfArray arrTy 0 with Some m -> m >= 8L | None -> true)
        // dst's dimension d is fed by source dimension swapDim(d).
        let srcIdx = [ for d in 0 .. rank - 1 -> $"[{(srcVar d)}]" ] |> String.concat ""
        let dstIdx = [ for d in 0 .. rank - 1 -> $"[{(srcVar (swapDim d))}]" ] |> String.concat ""
        let bodyInd = String.replicate rank "    "
        let body = [ $"{bodyInd}{varName}{dstIdx} = {arrName}{srcIdx};" ]
        let closeLoops = [ for d in rank - 1 .. -1 .. 0 -> $"""{(String.replicate d "    ")}}}""" ]
        let copy =
            if not byDestinationRows then openLoops @ body @ closeLoops
            else
                recordCodegenDecision "direct-rows" varName Blade.Effects.Applied
                    [ "transpose: copied by destination rows through the two pools, 256 source rows at a time" ]
                let (i, j) = (srcVar 0, srcVar 1)
                let (m, n) = (bounds[0], bounds[1])
                // an empty array has no first row to take the pool from
                boundDecls
                @ [ $"if ({m} > 0 && {n} > 0) {{"
                    $"    {elemTypeStr}* BLADE_RESTRICT __tdst = nested_array_utilities::pool_base({varName}.data);"
                    $"    const {elemTypeStr}* __tsrc = nested_array_utilities::pool_base({arrName}.data);"
                    $"    for (size_t __tlo = 0; __tlo < {m}; __tlo += 256) {{"
                    $"        const size_t __thi = {m} - __tlo < 256 ? {m} : __tlo + 256;"
                    $"        for (size_t {j} = 0; {j} < {n}; {j}++) {{"
                    "            BLADE_IVDEP"
                    $"            for (size_t {i} = __tlo; {i} < __thi; {i}++) __tdst[{j} * {m} + {i}] = __tsrc[{i} * {n} + {j}];"
                    "        }"
                    "    }"
                    "}" ]
        Some (extentDecl @ [allocDecl] @ copy,
              [MatPool (varName, elemTypeStr, rank, "nullptr", None, ownedExtents)])
     | _ -> None)


and materializeSubsetForm (subst: SubstMap) (names: Map<IRId, string>) (varName: string) (elemTypeStr: string) (arrExpr: IRExpr) (dim: int) (lo: IRExpr) (hi: IRExpr) : (string list * MaterializedAlloc list) option =
    // subset(A, d, lo..hi) (formalism 2.6): the positions lo..hi of axis d, COPIED into a dense pool of their own.
    // The inverse of join's nest: the offset is on the read. Bounds that are literals make a literal length, and an
    // axis of A whose length only the run knows is checked against hi first. Bounds only the run knows are
    // evaluated once, lo first, and make a run-time length: none for an empty range, which reads nothing.
    let arrName = exprToCppCore subst names arrExpr
    (match inferExprType arrExpr with
     | ArrayElem at ->
        let rank = at.IndexTypes.Length
        let extentsName = $"{varName}_extents"
        let known = subsetRange lo hi
        let panic = $"blade_rt::panic(\"BL8006\", \"{subsetPastEnd dim known}\", {declPanicArgs ()});"
        // `offset`: added to the read's position on axis `dim`; `length`: the new axis's, a literal or a name
        let guard, offset, length, literalLength =
            match known with
            | Some (a, b) ->
                (match literalExtentOfArray at dim with
                 | Some n when b <= int64 n -> []
                 | _ -> [ $"if ((int64_t)({arrName}.extents[{dim}]) < INT64_C({b})) {panic}" ]),
                (if a > 0L then $" + {a}" else ""), string (max 0L (b - a)), true
            | None ->
                let from, upto = $"__sslo_{varName}", $"__sshi_{varName}"
                let extent = literalOrRuntimeExtentOfArray at arrName dim
                [ $"const int64_t {from} = (int64_t)({exprToCppCore subst names lo});"
                  $"const int64_t {upto} = (int64_t)({exprToCppCore subst names hi});"
                  $"if ({from} < {upto} && ({from} < 0 || {upto} > (int64_t)({extent}))) {panic}"
                  $"const size_t __sslen_{varName} = {from} < {upto} ? (size_t)({upto} - {from}) : 0;" ],
                $" + (size_t){from}", $"__sslen_{varName}", false
        let (extentDecl, ownedExtents) =
            emitExtentsTable "" extentsName rank
                [ for d in 0 .. rank - 1 -> if d = dim then (length, literalLength) else extentDimOfArray at arrName d ]
        let allocDecl =
            arrayAlloc { Ind = ""; Elem = elemTypeStr; Rank = rank; Name = varName
                         Symm = "nullptr"; Strict = None; Extents = extentsName }
        // (join's loop names: one result is never both)
        let loopVar d = $"__jn{varName}_{d}"
        let (boundDecls, bounds) =
            readBoundsOnce false [ for d in 0 .. rank - 1 -> if d = dim then length else literalOrRuntimeExtentOfArray at arrName d ]
        let opens =
            [ for d in 0 .. rank - 1 ->
                let ind = String.replicate d "    "
                $"{ind}for (size_t {loopVar d} = 0; {loopVar d} < {bounds[d]}; {loopVar d}++) {{" ]
        let dstIdx = [ for d in 0 .. rank - 1 -> $"[{loopVar d}]" ] |> String.concat ""
        let srcIdx = [ for d in 0 .. rank - 1 -> if d = dim then $"[{loopVar d}{offset}]" else $"[{loopVar d}]" ] |> String.concat ""
        let body = [ $"""{String.replicate rank "    "}{varName}{dstIdx} = {arrName}{srcIdx};""" ]
        let closes = [ for d in rank - 1 .. -1 .. 0 -> $"""{String.replicate d "    "}}}""" ]
        Some (guard @ extentDecl @ [allocDecl] @ boundDecls @ opens @ body @ closes,
              [MatPool (varName, elemTypeStr, rank, "nullptr", None, ownedExtents)])
     | _ -> None)


and materializeStackForm (subst: SubstMap) (names: Map<IRId, string>) (varName: string) (elemTypeStr: string) (arrs: IRExpr list) : (string list * MaterializedAlloc list) option =
    // stack(A1, ..., An) (formalism 2.6): a FRESH LEADING AXIS of extent n over
    // n same-shaped arrays, so `stack(A,B,C)(k)` selects array k. Rank r -> r+1.
    //
    // Materialized as an independent dense pool plus a per-source copy nest --
    // deliberately NOT a pointer-aliasing assembly (`out[k] = Ak`, which is what
    // the sibling IRSequence emitter does). `let` bindings are assignable in
    // Blade, so an aliased stack would see later writes to any source; copying
    // makes the combinator a value, matching transpose/decompact/gram.
    //
    // Extents come from the FIRST source at runtime (TypeCheck has already
    // proven every operand has the same rank/extents/element type, and that
    // every slot is a plain dense Idx).
    match arrs with
    | [] -> None
    | first :: _ ->
        let srcNames = arrs |> List.map (exprToCppCore subst names)
        let firstName = List.head srcNames
        (match inferExprType first with
         | ArrayElem at ->
            let srcRank = at.IndexTypes.Length
            let outRank = srcRank + 1
            let extentsName = $"{varName}_extents"
            // Shared companion-extents rule: the fresh leading axis is always a
            // literal (the operand COUNT), so the table goes static-constexpr
            // exactly when the sources' own axes are pinned too.
            let (extentDecl, ownedExtents) =
                emitExtentsTable "" extentsName outRank
                    ((string arrs.Length, true)
                     :: [ for d in 0 .. srcRank - 1 -> extentDimOfArray at firstName d ])
            let allocDecl =
                arrayAlloc { Ind = ""; Elem = elemTypeStr; Rank = outRank; Name = varName
                             Symm = "nullptr"; Strict = None; Extents = extentsName }
            // One copy nest per source. The loop variables are declared in each
            // `for` init, so sibling nests at the same level reuse the names
            // without colliding.
            let loopVar d = $"__sk{varName}_{d}"
            // Each nest reads its OWN source's index records, not the first
            // source's: TypeCheck has proven the operands share extents at
            // runtime, but not that they were all pinned to literals by shape
            // monomorphization, so a source that knows its own trip count
            // should bake it whatever its siblings managed.
            let srcTypes = arrs |> List.map inferExprType
            let copyNest (k: int) (srcName: string) =
                let srcBoundAt d =
                    match List.item k srcTypes with
                    | ArrayElem st -> literalOrRuntimeExtentOfArray st srcName d
                    | _ -> $"{srcName}.extents[{d}]"
                let (boundDecls, bounds) = readBoundsOnce false [ for d in 0 .. srcRank - 1 -> srcBoundAt d ]
                let opens =
                    boundDecls
                    @ [ for d in 0 .. srcRank - 1 ->
                        let ind = String.replicate d "    "
                        $"{ind}for (size_t {(loopVar d)} = 0; {(loopVar d)} < {bounds[d]}; {(loopVar d)}++) {{" ]
                let srcIdx = [ for d in 0 .. srcRank - 1 -> $"[{(loopVar d)}]" ] |> String.concat ""
                let bodyInd = String.replicate srcRank "    "
                let body = [ $"{bodyInd}{varName}[{k}]{srcIdx} = {srcName}{srcIdx};" ]
                let closes = [ for d in srcRank - 1 .. -1 .. 0 -> $"""{(String.replicate d "    ")}}}""" ]
                opens @ body @ closes
            Some (extentDecl @ [allocDecl] @ (srcNames |> List.mapi copyNest |> List.concat),
                  [MatPool (varName, elemTypeStr, outRank, "nullptr", None, ownedExtents)])
         | _ -> None)


and materializeJoinForm (subst: SubstMap) (names: Map<IRId, string>) (varName: string) (elemTypeStr: string) (arrs: IRExpr list) (dim: int) : (string list * MaterializedAlloc list) option =
    // join(A, B, ..., d) (formalism 2.6): concatenate along dimension d. Rank is
    // preserved; extents[d] is the sum of the sources' extents[d] and every
    // other axis agrees. `split(A, d, i)` = two `subset`s, so `join` is the
    // inverse half of the split-join round-trip.
    //
    // Emitted as one dense allocation plus a per-source copy nest offset by a
    // running cursor along d -- the same fresh-pool discipline as stack.
    match arrs with
    | [] -> None
    | first :: _ ->
        let srcNames = arrs |> List.map (exprToCppCore subst names)
        (match inferExprType first with
         | ArrayElem at ->
            let rank = at.IndexTypes.Length
            let extentsName = $"{varName}_extents"
            // G515: the return-table proof consumes this same shape decision.
            // Heap tables leave with the result; an admitted caller frees them.
            let (extentDecl, ownedExtents) =
                emitExtentsTable "" extentsName rank (joinExtentDims at (List.zip arrs srcNames) dim)
            let allocDecl =
                arrayAlloc { Ind = ""; Elem = elemTypeStr; Rank = rank; Name = varName
                             Symm = "nullptr"; Strict = None; Extents = extentsName }
            let offName = $"{varName}_joff"
            let loopVar d = $"__jn{varName}_{d}"
            // Per-source records, same reasoning as stack: the concatenated
            // axis differs between operands by construction, so the first
            // source's extents are not the others' even in principle.
            let srcTypes = arrs |> List.map inferExprType
            let copyNest (k: int) (srcName: string) =
                let srcBoundAt d =
                    match List.item k srcTypes with
                    | ArrayElem st -> literalOrRuntimeExtentOfArray st srcName d
                    | _ -> $"{srcName}.extents[{d}]"
                let (boundDecls, bounds) = readBoundsOnce false [ for d in 0 .. rank - 1 -> srcBoundAt d ]
                let opens =
                    boundDecls
                    @ [ for d in 0 .. rank - 1 ->
                        let ind = String.replicate d "    "
                        $"{ind}for (size_t {(loopVar d)} = 0; {(loopVar d)} < {bounds[d]}; {(loopVar d)}++) {{" ]
                let srcIdx = [ for d in 0 .. rank - 1 -> $"[{(loopVar d)}]" ] |> String.concat ""
                let dstIdx =
                    [ for d in 0 .. rank - 1 ->
                        if d = dim then $"[{(loopVar d)} + {offName}]"
                        else $"[{(loopVar d)}]" ] |> String.concat ""
                let bodyInd = String.replicate rank "    "
                let body = [ $"{bodyInd}{varName}{dstIdx} = {srcName}{srcIdx};" ]
                let closes = [ for d in rank - 1 .. -1 .. 0 -> $"""{(String.replicate d "    ")}}}""" ]
                opens @ body @ closes @ [ $"{offName} += {srcName}.extents[{dim}];" ]
            Some (extentDecl @ [allocDecl; $"size_t {offName} = 0;"]
                  @ (srcNames |> List.mapi copyNest |> List.concat),
                  [MatPool (varName, elemTypeStr, rank, "nullptr", None, ownedExtents)])
         | _ -> None)


and materializeDecompactForm (subst: SubstMap) (names: Map<IRId, string>) (varName: string) (elemTypeStr: string) (arrExpr: IRExpr) (dimArg: int) : (string list * MaterializedAlloc list) option =
    // (a tuple cell negates member by member)
    let negated = if elemTypeStr.StartsWith "std::tuple" then "nested_array_utilities::negate_cell" else "-"
    // Decompaction = binary group FISSION. decompact(A, d) isolates the
    // logical dimension d of a compact group as a free Idx, cutting on BOTH
    // sides: SymIdx<r,n> -> SymIdx<dPos,n> -> Idx<n> -> SymIdx<r-dPos-1,n>.
    // Edges degenerate to a single cut. Storage is value-equivalent to the
    // source but strictly larger (fission breaks the inter-axis dependency,
    // so each sub-group ranges over the full [0,n) again) -- the cost paid to
    // make the freed axis densely indexable / transposable.
    //
    // TWO emitted shapes:
    //   (1) General SYMMETRIC fission, any rank, any d (sole compact slot):
    //       GATHER into a fission-shaped output allocated with a per-group
    //       SYMM mask {left-run | freed-singleton | right-run}. Each output
    //       cell is written exactly once: enumerate left-group canonical
    //       coords (left-justified), freed dense axis, right-group canonical
    //       coords; assemble the logical r-tuple; sort; read the source at
    //       its left-justified canonical address. (Validated rank 2-5, all
    //       cut positions, against the runtime allocator.)
    //   (2) ANTISYMMETRIC rank-2 (fully dissolves to dense nxn): a
    //       two-image scatter with sign on the mirror and zeroed diagonal.
    //   (3) ANTISYMMETRIC rank>=3 (general, any cut): per-group-strict
    //       (allocate_strict) fission into the chain Antisym<aLen> -> Idx ->
    //       Antisym<bLen>, with the full-tuple sign baked at scatter and each
    //       residual group's own antisymmetry applied lazily on read. Handles
    //       boundary cuts (one residual group), one-sided interior cuts
    //       (rank 4: one group + a degenerate plain residual), two-sided
    //       interior cuts (rank 5: two groups), and the rank-3 interior case
    //       (both residuals degenerate -> fully dense).
    //   (4) OrbIdx (depth >= 2) FULL decompaction -- see the wreath arm below.
    let arrName = exprToCppCore subst names arrExpr
    (match inferExprType arrExpr with
     // ----- OrbIdx (iterated-wreath) FULL decompaction -----
     //
     // docs/plan-orbidx-decompaction.md section 2 + section 4, endpoint only: the whole pool
     // to the dense rank-prod(ri) tensor. `dimArg` is the number of LEVELS TO
     // KEEP (section 4.3); TypeCheck has already refused every value but 0.
     //
     // DENSE-SEQUENTIAL by choice, not a pool-sequential scatter (section 4.2): a
     // scatter needs each pool cell's ORBIT (every group element applied to
     // the canonical tuple, with its character), and no verified emitter for
     // that exists -- orb_visit hands out canonical tuples only. orb_read IS
     // the verified section 2 read, so the dense walk is one call per cell, matching
     // the interpreter's `decompactArray` algorithm exactly (so the
     // differential harness compares implementations, not designs).
     //
     // No in-place variant: section 5 -- pack and dense share no layout.
     | ArrayElem arrTy when (match arrTy.IndexTypes with
                             | [ ix ] -> ix.Symmetry = SymWreath
                             | _ -> false) ->
        let ix = List.head arrTy.IndexTypes
        let axes = max 1 ix.Rank
        let levelArgs = orbLevelArgs (orbitLevelsOf ix)
        let nStr = exprToCppCore subst names (orbitBaseExtent ix)
        let extentsName = $"{varName}_extents"
        let lv k = $"__odc{varName}_{k}"
        let coordBuf = $"__odc{varName}_c"
        // Shared companion-extents rule. The orbit base extent is rendered
        // through a cast expression rather than a bare literal, so this is the
        // heap arm unconditionally -- correct, and returnable.
        let (extentDecl, ownedExtents) =
            emitExtentsTable "" extentsName axes
                [ for _ in 0 .. axes - 1 -> ($"(size_t)({nStr})", false) ]
        let allocDecl =
            arrayAlloc { Ind = ""; Elem = elemTypeStr; Rank = axes; Name = varName
                         Symm = "nullptr"; Strict = None; Extents = extentsName }
        let opens =
            [ for k in 0 .. axes - 1 ->
                $"""{(String.replicate k "    ")}for (size_t {(lv k)} = 0; {(lv k)} < (size_t)({nStr}); {(lv k)}++) {{""" ]
        let bodyInd = String.replicate axes "    "
        let dstSubs = [ for k in 0 .. axes - 1 -> $"[{(lv k)}]" ] |> String.concat ""
        let coordInit = [ for k in 0 .. axes - 1 -> $"(int){(lv k)}" ] |> String.concat ", "
        let body =
            [ $$"""{{bodyInd}}int {{coordBuf}}[{{axes}}] = { {{coordInit}} };"""
              $"{bodyInd}{varName}{dstSubs} = orbit_wreath_utilities::orb_read<{elemTypeStr}, {levelArgs}>({arrName}, {coordBuf}, (int)({nStr}));" ]
        let closes = [ for k in axes - 1 .. -1 .. 0 -> $"""{(String.replicate k "    ")}}}""" ]
        Some (extentDecl @ [ allocDecl ] @ opens @ body @ closes,
              [ MatPool (varName, elemTypeStr, axes, "nullptr", None, ownedExtents) ])
     | ArrayElem arrTy ->
        // The compact group being decompacted is the LAST index slot
        // (TypeCheck enforces: any preceding slots are plain free Idx
        // singletons). Read the group's arity r and symmetry from that last
        // slot; the leading free slots become an outer loop product that
        // wraps the fission scatter. `leadingN` = number of leading free
        // dims; their extents are emitted before the group's freed/expanded
        // axes, and their indices map identically source->dest.
        let leadingN = max 0 (arrTy.IndexTypes.Length - 1)
        let (r, sym) =
            match List.tryLast arrTy.IndexTypes with
            | Some ix -> (max 1 ix.Rank, ix.Symmetry)
            | None -> (0, SymNone)
        // Leading free loop variables and the per-dimension subscript they
        // contribute (prefixed to both the output and source addresses).
        let leadVar j = $"__dc{varName}_S{j}"
        let leadSubs = [ for j in 0 .. leadingN - 1 -> $"[{(leadVar j)}]" ] |> String.concat ""
        let extentsName = $"{varName}_extents"
        // `n` is the shared extent of EVERY axis of the fission, and this one
        // binding renders every bound the emitter produces -- the gather nests,
        // the scatter nests, and the output extents table. Reading it through
        // the shared rule is what lets a compact source bake: its sole record is
        // the group (`AntiIdx<r, n>`, arity r), whose extent is dense axis 0's,
        // and the prefix-sum walk in `literalOrRuntimeExtentOfArray` is what
        // makes that legible. Decompaction is precisely the case where the
        // literal pays: the freed axes re-range over the full [0, n) and the
        // inner ones are short.
        // The GROUP's extent is its own first dense axis, which follows the
        // leading free dims; each leading dim keeps its OWN extent (`leadDim`).
        // Reading every bound off dense axis 0 was right only for a sole
        // compact slot or leading dims of the group's extent: `2 x SymIdx<2,
        // 3>` allocated 2 x 2 x 2 and filled eight cells (Codex review of the
        // mirror fill, 2026-12-21; the interpreter made the same assumption).
        let nDim = extentDimOfArray arrTy arrName leadingN
        let nExpr = fst nDim
        let leadDim (j: int) = extentDimOfArray arrTy arrName j
        (match sym with
         | SymSymmetric when r >= 2 ->
            // ----- General symmetric fission (gather) -----
            // The targeted group is the LAST slot, preceded by `leadingN`
            // free singleton dims (global indices 0..leadingN-1). The cut's
            // position WITHIN the group is therefore the global dim minus
            // the leading count -- NOT the global dim itself. (For the sole-
            // slot case leadingN=0 so they coincide, which is why this only
            // surfaced once chained decompaction produced leading dims:
            // using the global dim made aLen too large, emitting more tuple
            // entries than the group's arity.)
            let dPos = dimArg - leadingN   // logical position within the group
            let aLen = dPos            // left group arity
            let bLen = r - dPos - 1    // right group arity
            // Build the per-group SYMM mask: a run of arity>=2 is one group
            // (compact); arity-1 (and the freed axis) are distinct singletons
            // (dense). This mirrors buildSymmVec's adjacent-equal grouping.
            let mask =
                let acc = System.Collections.Generic.List<int>()
                let mutable g = 1
                let emitGroup len =
                    if len = 1 then
                        acc.Add g
                        g <- g + 1
                    elif len > 1 then
                        for _ in 1 .. len do acc.Add g
                        g <- g + 1
                    // len <= 0: emit nothing, do NOT advance the group counter
                // Leading free dims are distinct dense singletons, emitted
                // before the fission group's mask entries.
                for _ in 1 .. leadingN do emitGroup 1
                emitGroup aLen
                emitGroup 1            // the freed axis (always a singleton)
                emitGroup bLen
                List.ofSeq acc
            // (a mask without a group is a dense array: written as one when it has no row table)
            let symmArg = if flatRows () && not (hasRealSymmetry mask) then "nullptr" else hoistSymmDecl ($"{varName}_symm") mask
            // Total output rank = leading free dims + the fission group's
            // r expanded axes. All axes share extent n (== arrName.extents[0]).
            let totalRank = leadingN + r
            // Shared companion-extents rule -- every fission axis re-ranges over
            // the same `n`, so the table is static-constexpr exactly when that
            // one extent is pinned.
            let (extentDecl, ownedExtents) =
                emitExtentsTable "" extentsName totalRank
                    ([ for j in 0 .. leadingN - 1 -> leadDim j ] @ [ for _ in 1 .. r -> nDim ])
            let allocDecl =
                arrayAlloc { Ind = ""; Elem = elemTypeStr; Rank = totalRank; Name = varName
                             Symm = symmArg; Strict = None; Extents = extentsName }
            if r = 2 then
                // ----- Symmetric rank-2: MIRROR FILL -----
                // Either cut of a pair group gives the dense n x n result, the
                // same allocation as the general gather below (every axis its
                // own group), so only the fill differs. The general gather
                // sorts the pair and reads the packed source through two
                // subscripts for EVERY cell; here each cell is still written
                // exactly once, by one of two passes:
                //   (1) the upper triangle, row by row -- packed row a IS the
                //       dense cells [a][a..n), a contiguous copy;
                //   (2) the lower triangle, mirrored out of the dense upper
                //       one in TILES, so the column-strided reads of a tile
                //       stay in cache while its rows are written in order.
                // Values are copied, never recomputed: the same bits as the
                // gather, cell for cell.
                let tile = 32
                let li = String.replicate leadingN "    "
                let n = $"__dc{varName}_n"
                let (a, b) = ($"__dc{varName}_a", $"__dc{varName}_b")
                let (i0, i1, j0, j1, je) = ($"__dc{varName}_i0", $"__dc{varName}_i1", $"__dc{varName}_j0", $"__dc{varName}_j1", $"__dc{varName}_je")
                let dst = varName + leadSubs
                let src = arrName + leadSubs
                let leads =
                    [ for j in 0 .. leadingN - 1 ->
                        $$"""{{String.replicate j "    "}}for (size_t {{leadVar j}} = 0; {{leadVar j}} < {{fst (leadDim j)}}; {{leadVar j}}++) {""" ]
                let fill =
                    [ $$"""for (size_t {{a}} = 0; {{a}} < {{n}}; {{a}}++)"""
                      $$"""    for (size_t {{b}} = {{a}}; {{b}} < {{n}}; {{b}}++)"""
                      $"        {dst}[{a}][{b}] = {src}[{a}][{b} - {a}];"
                      $$"""for (size_t {{i0}} = 0; {{i0}} < {{n}}; {{i0}} += {{tile}}) {"""
                      $"    const size_t {i1} = {i0} + {tile} < {n} ? {i0} + {tile} : {n};"
                      $$"""    for (size_t {{j0}} = 0; {{j0}} <= {{i0}}; {{j0}} += {{tile}}) {"""
                      $"        const size_t {j1} = {j0} + {tile} < {n} ? {j0} + {tile} : {n};"
                      $$"""        for (size_t {{a}} = {{i0}}; {{a}} < {{i1}}; {{a}}++) {"""
                      $"            const size_t {je} = {j1} < {a} ? {j1} : {a};"
                      $$"""            for (size_t {{b}} = {{j0}}; {{b}} < {{je}}; {{b}}++)"""
                      $"                {dst}[{a}][{b}] = {dst}[{b}][{a}];"
                      "        }"
                      "    }"
                      "}" ]
                let closes = [ for j in leadingN - 1 .. -1 .. 0 -> String.replicate j "    " + "}" ]
                Some (extentDecl @ [ allocDecl; $"const size_t {n} = (size_t)({nExpr});" ]
                      @ leads @ (fill |> List.map (fun s -> li + s)) @ closes,
                      [MatPool (varName, elemTypeStr, totalRank, symmArg, None, ownedExtents)])
            else
            // Emit a left-justified canonical nest for a group. Returns the
            // generated loop-open lines, the storage subscript ("[v0][v1]..")
            // and the names of the per-level LOGICAL vars (prefix sums).
            let lvName tag k = $"__dc{varName}_{tag}{k}"
            let emitGroupNest (tag: string) (len: int) (startIndent: int)
                : string list * string * string list =
                let mutable lines = []
                let mutable subs = ""
                let mutable logs = []
                for k in 0 .. len - 1 do
                    let ind = String.replicate (startIndent + k) "    "
                    let v = lvName tag k
                    let logName = v + "_log"
                    let bound =
                        if k = 0 then nExpr
                        else $"""{nExpr} - {((lvName tag (k-1)) + "_log")}"""
                    let logRhs =
                        if k = 0 then v
                        else $"""{((lvName tag (k-1)) + "_log")} + {v}"""
                    lines <- lines @
                        [ forLoop ind v bound
                          $"{ind}    size_t {logName} = {logRhs};" ]
                    subs <- subs + $"[{v}]"
                    logs <- logs @ [logName]
                (lines, subs, logs)
            let fv = $"__dc{varName}_F"
            // Leading free dims become the outermost loops; the fission nest
            // is emitted indented beneath them. Their indices are prefixed
            // (leadSubs) to both the output and source addresses.
            let leadLines =
                [ for j in 0 .. leadingN - 1 ->
                    let ind = String.replicate j "    "
                    $$"""{{ind}}for (size_t {{(leadVar j)}} = 0; {{(leadVar j)}} < {{fst (leadDim j)}}; {{(leadVar j)}}++) {""" ]
            let mutable depth = leadingN
            let (lLines, lSubs, lLogs) = emitGroupNest "L" aLen depth
            depth <- depth + aLen
            let fInd = String.replicate depth "    "
            let fLine = forLoop fInd fv nExpr
            depth <- depth + 1
            let (rLines, rSubs, rLogs) = emitGroupNest "R" bLen depth
            depth <- depth + bLen
            let logicalTuple = lLogs @ [fv] @ rLogs
            let bodyInd = String.replicate depth "    "
            let arrInit = logicalTuple |> String.concat ", "
            let srcSub =
                [ for k in 0 .. r - 1 ->
                    if k = 0 then $"[__dc{varName}_t[0]]"
                    else $"[__dc{varName}_t[{k}] - __dc{varName}_t[{k-1}]]" ]
                |> String.concat ""
            // Free leading dims map identically source->dest, so prefix them
            // to both subscripts.
            let outSub = leadSubs + lSubs + $"[{fv}]" + rSubs
            let srcSubFull = leadSubs + srcSub
            let body =
                [ $$"""{{bodyInd}}size_t __dc{{varName}}_t[{{r}}] = { {{arrInit}} };"""
                  $"{bodyInd}std::sort(__dc{varName}_t, __dc{varName}_t + {r});"
                  $"{bodyInd}{varName}{outSub} = {arrName}{srcSubFull};" ]
            let closes = [ for dd in depth - 1 .. -1 .. 0 -> $"""{(String.replicate dd "    ")}}}""" ]
            Some (extentDecl @ [allocDecl] @ leadLines @ lLines @ [fLine] @ rLines @ body @ closes,
                  [MatPool (varName, elemTypeStr, totalRank, symmArg, None, ownedExtents)])
         | SymAntisymmetric when r = 2 ->
            // ----- Antisym rank-2: fully dissolves to dense nxn -----
            // Zero-fill (diagonal stays 0). Walk a in [0,n), b in [0,n-a-1);
            // strict: i=a, j=a+b+1. Write +A to (i,j), -A to (j,i).
            let (extentDecl, ownedExtents) =
                emitExtentsTable "" extentsName 2 [nDim; nDim]
            let allocDecl =
                denseDecl "" elemTypeStr 2 varName extentsName
            let a = $"__dc{varName}_a"
            let b = $"__dc{varName}_b"
            let useGather =
                // A sole static positive F64 group has exactly one strict
                // pair (a,b) for every i<j, so a gather over the dense rows
                // writes every cell exactly once and needs no zero-fill. A stored name is not a fresh-ownership claim:
                // the source remains read-only and the destination stays new.
                let storedSource =
                    match arrExpr with IRVar _ | IRParam _ -> true | _ -> false
                let diagonalOnly =
                    leadingN = 0 && not arrTy.IsVirtual && storedSource
                    && arrTy.ElemType = IRTScalar ETFloat64
                    && (literalExtentOfArray arrTy 0 |> Option.exists (fun n -> n > 0L))
                diagonalOnly
            let scatter =
                [ $"for (size_t __dcz0 = 0; __dcz0 < {nExpr}; __dcz0++)"
                  $"    for (size_t __dcz1 = 0; __dcz1 < {nExpr}; __dcz1++)"
                  $"        {varName}[__dcz0][__dcz1] = {elemTypeStr}();"
                  $$"""for (size_t {{a}} = 0; {{a}} < {{nExpr}}; {{a}}++) {"""
                  $$"""    for (size_t {{b}} = 0; {{b}} + 1 < {{nExpr}} - {{a}}; {{b}}++) {"""
                  $"        size_t __dci = {a}; size_t __dcj = {a} + {b} + 1;"
                  $"        {varName}[__dci][__dcj] = {arrName}[{a}][{b}];"
                  $"        {varName}[__dcj][__dci] = {negated}({arrName}[{a}][{b}]);"
                  "    }"
                  "}" ]
            // Row-wise GATHER, the same values bit for bit (the diagonal +0, the
            // lower half the negated packed cell, so +0 -> -0 as in the
            // scatter): each output row is written once, left to right, so a
            // fresh destination's pages are first touched in order. Skipping
            // the zero-fill but keeping the scatter (round 4 B08) moved every
            // first touch into the column-strided mirror store and measured
            // 12-16% slower at n = 3001; the strided access here is a READ of
            // the resident packed source instead.
            let gather =
                [ $$"""for (size_t {{a}} = 0; {{a}} < {{nExpr}}; {{a}}++) {"""
                  $$"""    for (size_t {{b}} = 0; {{b}} < {{a}}; {{b}}++)"""
                  $"        {varName}[{a}][{b}] = {negated}({arrName}[{b}][{a} - {b} - 1]);"
                  $"    {varName}[{a}][{a}] = {elemTypeStr}();"
                  $$"""    for (size_t {{b}} = {{a}} + 1; {{b}} < {{nExpr}}; {{b}}++)"""
                  $"        {varName}[{a}][{b}] = {arrName}[{a}][{b} - {a} - 1];"
                  "}" ]
            Some (extentDecl @ [allocDecl] @ (if useGather then gather else scatter),
                  [MatPool (varName, elemTypeStr, 2, "nullptr", None, ownedExtents)])
         | SymHermitian when r = 2 ->
            // ----- Hermitian rank-2: dissolves to dense nxn -----
            // Source is upper-triangle Hermitian storage (from gram). Walk the
            // INCLUSIVE upper triangle i<=j (diagonal kept -- it is real for a
            // Hermitian matrix, unlike the zeroed antisym diagonal): write the
            // stored value to [i][j] and its CONJUGATE to the mirror [j][i].
            // conj_scalar is std::conj on complex / identity on real, so this
            // also handles a (degenerate) real Hermitian = symmetric input.
            let (extentDecl, ownedExtents) =
                emitExtentsTable "" extentsName 2 [nDim; nDim]
            let allocDecl =
                denseDecl "" elemTypeStr 2 varName extentsName
            let a = $"__dc{varName}_a"
            let b = $"__dc{varName}_b"
            let loops =
                [ $$"""for (size_t {{a}} = 0; {{a}} < {{nExpr}}; {{a}}++) {"""
                  $$"""    for (size_t {{b}} = 0; {{a}} + {{b}} < {{nExpr}}; {{b}}++) {"""
                  $"        size_t __dci = {a}; size_t __dcj = {a} + {b};"
                  $"        {varName}[__dci][__dcj] = {arrName}[{a}][{b}];"
                  $"        if (__dci != __dcj) {varName}[__dcj][__dci] = nested_array_utilities::conj_scalar({arrName}[{a}][{b}]);"
                  "    }"
                  "}" ]
            Some (extentDecl @ [allocDecl] @ loops,
                  [MatPool (varName, elemTypeStr, 2, "nullptr", None, ownedExtents)])
         | SymAntisymmetric when r >= 3 ->
            // ----- Antisym rank>=3: COMPACT-RESIDUAL fission (general) -----
            // decompact(anti<r>, dPos) severs the group into a chain:
            //   left residual (arity dPos) -> freed Idx -> right residual
            //   (arity r-1-dPos), the two residuals being INDEPENDENT antisym
            //   groups (NOT one merged group). Each residual of arity>=2 is a
            //   compact strict group; arity 1 degenerates to a plain Idx;
            //   arity 0 is absent. Storage is per-group strict (allocate_strict)
            //   with the mask derived from the result TYPE via
            //   buildSymmVecWithStrict. The scatter stores CANONICAL values
            //   with the FULL-tuple (cross-group + freed) sign BAKED (canon_fold
            //   over the whole logical tuple); each residual group's OWN
            //   antisymmetry is applied lazily on read. Proven end-to-end
            //   (twogroup_clean / general_scatter_emit) for boundary (one
            //   residual), one-sided interior (rank 4), and two-sided interior
            //   (rank 5) cuts. The rank-3 interior case (both residuals arity 1)
            //   is fully dense and handled by the same emission (no strict
            //   groups, two plain freed-style loops + the freed axis).
            let dPos = dimArg
            let aLen = dPos
            let bLen = r - dPos - 1
            // Per-slot descriptors in logical order: (kind, arity, startVar fn).
            // kind: "group" (strict compact, arity>=2) | "plain" (single dense
            // axis: a degenerate residual OR the freed axis).
            // Build the ordered slot list.
            let slotList =
                [ if aLen >= 2 then yield ("group", aLen)
                  elif aLen = 1 then yield ("plain", 1)
                  yield ("freed", 1)
                  if bLen >= 2 then yield ("group", bLen)
                  elif bLen = 1 then yield ("plain", 1) ]
            // Result type drives the storage mask. resultType isn't bound in
            // this arm (only the source arrTy is), so build the mask directly
            // from slotList using the same grouping rule as
            // buildSymmVecWithStrict: each arity>=2 group is one strict
            // compact group; each plain/freed axis is its own dense singleton.
            let (symmMaskVec, strictMaskVec) =
                let mutable symm = []
                let mutable strict = []
                let mutable g = 1
                for (kind, slotRank) in slotList do
                    match kind with
                    | "group" ->
                        for _ in 0 .. slotRank - 1 do
                            symm <- symm @ [g]
                            strict <- strict @ [1]
                        g <- g + 1
                    | _ ->
                        symm <- symm @ [g]
                        strict <- strict @ [0]
                        g <- g + 1
                (symm, strict)
            // (without a group: a dense array, written as one when it has no row table)
            let (symmArg, strictArg) =
                if flatRows () && not (hasRealSymmetry symmMaskVec) then ("nullptr", None)
                else (hoistSymmDecl ($"{varName}_symm") symmMaskVec, Some (hoistSymmDecl ($"{varName}_strict") strictMaskVec))
            let (extentDecl, ownedExtents) =
                emitExtentsTable "" extentsName r [ for _ in 1 .. r -> nDim ]
            let allocDecl =
                arrayAlloc { Ind = ""; Elem = elemTypeStr; Rank = r; Name = varName
                             Symm = symmArg; Strict = strictArg; Extents = extentsName }
            // Emit the loop nest in slot order. Track:
            //   - loopLines: the for-loop openers (with indentation)
            //   - storeSubs: the storage subscript pieces (strict-relative for
            //     groups, raw var for plain/freed)
            //   - logTuple: the logical index expressions in slot order (for
            //     assembling the full tuple whose sign is baked)
            let mutable loopLines = []
            let mutable storeSubs = ""
            let mutable logTuple = []
            let mutable depth = 0
            let mutable gi = 0    // group counter (for var naming)
            let mutable pi = 0    // plain/freed counter
            for (kind, slotRank) in slotList do
                match kind with
                | "group" ->
                    // strict left-justified sub-nest of `slotRank` levels.
                    let g = gi
                    gi <- gi + 1
                    for k in 0 .. slotRank - 1 do
                        let ind = String.replicate depth "    "
                        let v = $"__dc{varName}_g{g}_{k}"
                        let logName = v + "_log"
                        let bound =
                            if k = 0 then nExpr
                            else $"""{nExpr} - {(sprintf "__dc%s_g%d_%d_log" varName g (k-1))} - 1"""
                        let logRhs =
                            if k = 0 then v
                            else $"""{(sprintf "__dc%s_g%d_%d_log" varName g (k-1))} + {v} + 1"""
                        loopLines <- loopLines @
                            [ forLoop ind v bound
                              $"{ind}    size_t {logName} = {logRhs};" ]
                        storeSubs <- storeSubs + $"[{v}]"
                        logTuple <- logTuple @ [logName]
                        depth <- depth + 1
                | _ ->
                    // "plain" (degenerate residual) or "freed": one dense axis.
                    let v = $"__dc{varName}_p{pi}"
                    pi <- pi + 1
                    let ind = String.replicate depth "    "
                    loopLines <- loopLines @
                        [ forLoop ind v nExpr ]
                    storeSubs <- storeSubs + $"[{v}]"
                    logTuple <- logTuple @ [v]
                    depth <- depth + 1
            let bodyInd = String.replicate depth "    "
            let arrInit = logTuple |> String.concat ", "
            // Source read: the source is the rank-r strict antisym storage; the
            // canonical value lives at the strict left-justified position of the
            // SORTED logical tuple. canon_fold sorts __dc_a in place (strict) and
            // yields parity + zero flag (repeat => antisym 0).
            let srcSub =
                [ for k in 0 .. r - 1 ->
                    if k = 0 then $"[__dc{varName}_t[0]]"
                    else $"[__dc{varName}_t[{k}] - __dc{varName}_t[{k-1}] - 1]" ]
                |> String.concat ""
            let body =
                [ $$"""{{bodyInd}}std::array<size_t,{{r}}> __dc{{varName}}_a = { {{arrInit}} };"""
                  $"{bodyInd}bool __dc{varName}_z; int __dc{varName}_p = nested_array_utilities::canon_fold<{r}>(__dc{varName}_a, true, __dc{varName}_z);"
                  $"""{bodyInd}size_t __dc{varName}_t[{r}] = {{ {(String.concat ", " [ for k in 0 .. r - 1 -> $"__dc{varName}_a[{k}]" ])} }};"""
                  sprintf "%s%s%s = __dc%s_z ? %s() : nested_array_utilities::canon_transform<%s>(%s%s, __dc%s_p, nested_array_utilities::ReadTransform::NegateOnSwap);"
                      bodyInd varName storeSubs varName elemTypeStr elemTypeStr arrName srcSub varName ]
            let closes = [ for dd in depth - 1 .. -1 .. 0 -> $"""{(String.replicate dd "    ")}}}""" ]
            Some (extentDecl @ [allocDecl] @ loopLines @ body @ closes,
                  [MatPool (varName, elemTypeStr, r, symmArg, strictArg, ownedExtents)])
         | _ -> None)
     | _ -> None)


and materializeNegateConjugateForm (subst: SubstMap) (names: Map<IRId, string>) (varName: string) (elemTypeStr: string) (form: IRExpr) (arrExpr: IRExpr) : (string list * MaterializedAlloc list) option =
    // Whole-array eager transform (negate for antisym transpose, conjugate
    // for Hermitian transpose). Type-PRESERVING: the result has the same
    // storage shape/SYMM as the source, so we allocate a fresh same-shape
    // array and run a flat contiguous-pool transform (negate_pool /
    // conjugate_pool). Every array reaching here has compact storage (one
    // contiguous pool), so pool_base + count is correct and storage-agnostic.
    let isConj = (form.IsIRArrayConjugate)
    let arrName = exprToCppCore subst names arrExpr
    let srcType = inferExprType arrExpr
    (match srcType with
     | ArrayElem arrTy ->
        let rank = arrTy.IndexTypes |> List.sumBy (fun ix -> max 1 ix.Rank)
        let extentsName = $"{varName}_extents"
        // Same-shape extents: copy the source's logical extents, through the
        // shared companion-extents rule so the result survives a return.
        let (extentDecl, ownedExtents) =
            emitExtentsTable "" extentsName rank
                [ for d in 0 .. rank - 1 -> extentDimOfArray arrTy arrName d ]
        // Allocate the destination with the SOURCE's storage class so the
        // result type is identical (antisym stays antisym, etc.).
        let (spec, symmArg, allocRhs, countExpr) = poolLike varName elemTypeStr rank extentsName srcType
        let allocDecl = $"{allocatedType spec elemTypeStr rank symmArg} {varName} = {allocRhs};"
        let countName = $"{varName}_n"
        let routine = if isConj then "conjugate_pool" else "negate_pool"
        let call =
            [ $"size_t {countName} = {countExpr};"
              $"{routine}(pool_base({varName}.data), pool_base({arrName}.data), {countName});" ]
        // The storage class is the SOURCE's, so the free must go back through
        // deallocArgsFor with the same spec that emitAllocRhs consumed above
        // (antisym's `mask, false` triple included).
        Some (extentDecl @ [allocDecl] @ call,
              [MatPoolSpec (varName, spec, elemTypeStr, rank, symmArg, extentsName, ownedExtents)])
     | _ -> None)


and materializeArrayCopyForm (subst: SubstMap) (names: Map<IRId, string>) (varName: string) (elemTypeStr: string) (arrExpr: IRExpr) : (string list * MaterializedAlloc list) option =
    // Deep copy of an existing array into a freshly allocated same-shape,
    // same-storage buffer. Backs the COPY semantics of `let mut a = Z`
    // (IRModule.MutableArrayLets): binding the Array<T,N> wrapper by value
    // shares the data pointer, so mutations through `a` would silently
    // corrupt `Z`. Structure mirrors materializeNegateConjugateForm --
    // same-shape alloc with the source's storage class (symmetric stays
    // symmetric, etc.), count_leaves for the pool cardinality -- with the
    // transform replaced by a flat std::copy_n over the contiguous pool.
    let arrName = exprToCppCore subst names arrExpr
    let srcType = inferExprType arrExpr
    (match srcType with
     | ArrayElem arrTy when isCompoundArrayType arrTy ->
        // Its own cells, and a share of the index.
        let source = avoidUserSpelled ($"{varName}__copy_source")
        let stmts =
            [ $"auto {source} = {arrName};"
              $$"""{{cppArrayTypeStr arrTy}} {{varName}} = { new {{elemTypeStr}}[{{source}}.size()], nested_array_utilities::share_compound_index({{source}}.idx), {{source}}.trailing_stride{{tabulatedTrailOf source arrTy}} };"""
              $"std::copy_n({source}.data, {source}.size(), {varName}.data);" ]
        Some (stmts, [MatDomain varName])
     | ArrayElem arrTy when isSparseArrayType arrTy ->
        // The sparse twin: its own cells, and a share of the key table.
        let source = avoidUserSpelled ($"{varName}__copy_source")
        let stmts =
            [ $"auto {source} = {arrName};"
              $$"""{{cppArrayTypeStr arrTy}} {{varName}} = { new {{elemTypeStr}}[{{source}}.size()], nested_array_utilities::share_sparse_index({{source}}.idx), {{source}}.trailing_stride{{tabulatedTrailOf source arrTy}} };"""
              $"std::copy_n({source}.data, {source}.size(), {varName}.data);" ]
        Some (stmts, [MatDomain varName])
     // A RAGGED ROW (a peeled row of a ragged, dependent-index or grouped
     // array, `RaggedRow<T>`): its own cells, its length kept.
     | ArrayElem arrTy when declaresAsRaggedRow arrTy ->
        let source = avoidUserSpelled ($"{varName}__copy_source")
        let stmts =
            [ $"auto {source} = {arrName};"
              $$"""{{cppArrayTypeStr arrTy}} {{varName}} = { new {{elemTypeStr}}[{{source}}.len > 0 ? {{source}}.len : 1], {{source}}.len };"""
              $"std::copy_n({source}.data, {source}.len, {varName}.data);" ]
        Some (stmts, [MatRawData (varName, None)])
     // A RAGGED or DEPENDENT-INDEX array (`Ragged<T>`): a fresh row table over
     // one fresh pool laid out by the row lengths, the immutable extents /
     // lens / offsets shared -- the layout a shape-preserving ragged map
     // produces (formalism 2.7: a second name owns its cells). Row 0 is the
     // pool base even with no rows.
     | ArrayElem arrTy when isRaggedArrayType arrTy || isDepIdxArrayType arrTy ->
        let source = avoidUserSpelled ($"{varName}__copy_source")
        let pool = avoidUserSpelled ($"{varName}__pool")
        let rows = avoidUserSpelled ($"{varName}__rows")
        let stmts =
            [ $"auto {source} = {arrName};"
              $"size_t {varName}__nrows = {source}.extents[0], {varName}__ncells = 0;"
              $$"""for (size_t __r = 0; __r < {{varName}}__nrows; __r++) {{varName}}__ncells += {{source}}.lens[__r];"""
              $"{elemTypeStr}* {pool} = new {elemTypeStr}[{varName}__ncells > 0 ? {varName}__ncells : 1];"
              $"{elemTypeStr}** {rows} = new {elemTypeStr}*[{varName}__nrows > 0 ? {varName}__nrows : 1];"
              $"{rows}[0] = {pool};"
              $$"""for (size_t __r = 0, __o = 0; __r < {{varName}}__nrows; __o += {{source}}.lens[__r], __r++) { {{rows}}[__r] = {{pool}} + __o; std::copy_n({{source}}.data[__r], {{source}}.lens[__r], {{rows}}[__r]); }"""
              $"{cppArrayTypeStr arrTy} {varName} = {{ {rows}, {source}.extents, {source}.lens, {source}.offsets }};" ]
        Some (stmts, [MatRaggedPool (varName, pool)])
     | ArrayElem arrTy ->
        let rank = arrTy.IndexTypes |> List.sumBy (fun ix -> max 1 ix.Rank)
        let extentsName = $"{varName}_extents"
        // Shared companion-extents rule, as in the negate/conjugate twin above.
        let (extentDecl, ownedExtents) =
            emitExtentsTable "" extentsName rank
                [ for d in 0 .. rank - 1 -> extentDimOfArray arrTy arrName d ]
        let spec = classifyOutputStorage srcType
        let symmArg =
            match spec with
            | AllocPerGroupStrict _ ->
                let (sVec, _) = buildSymmVecWithStrict srcType
                if hasRealSymmetry sVec then hoistSymmDecl ($"{varName}_symm") sVec
                else "nullptr"
            | _ ->
                let symmVec = buildSymmVec srcType
                if hasRealSymmetry symmVec then hoistSymmDecl ($"{varName}_symm") symmVec
                else "nullptr"
        let allocRhs =
            match emitAllocRhs spec elemTypeStr rank symmArg extentsName with
            | Ok rhs -> rhs
            | Error msg -> recordCodegenRefusal msg; $"{{ nullptr, {extentsName} }};\n#error \"{msg}\""
        let allocDecl = $"{allocatedType spec elemTypeStr rank symmArg} {varName} = {allocRhs};"
        let countExpr =
            match spec with
            | AllocAntisymmetric ->
                let allOnes = List.replicate rank 1
                let cMask = hoistSymmDecl ($"{extentsName}_anti") allOnes
                $"count_leaves<typename promote<{elemTypeStr}, {rank}>::type, {cMask}, false>({extentsName})"
            | AllocPerGroupStrict strictVec ->
                let cStrict = hoistSymmDecl ($"{extentsName}_cstrict") strictVec
                $"count_leaves_strict<typename promote<{elemTypeStr}, {rank}>::type, {symmArg}, {cStrict}>({extentsName})"
            | _ ->
                $"count_leaves<typename promote<{elemTypeStr}, {rank}>::type, {symmArg}>({extentsName})"
        let countName = $"{varName}_n"
        let call =
            [ $"size_t {countName} = {countExpr};"
              $"std::copy_n(pool_base({arrName}.data), {countName}, pool_base({varName}.data));" ]
        Some (extentDecl @ [allocDecl] @ call,
              [MatPoolSpec (varName, spec, elemTypeStr, rank, symmArg, extentsName, ownedExtents)])
     | _ -> None)


and materializeGramForm (subst: SubstMap) (names: Map<IRId, string>) (varName: string) (_elemTypeStr: string) (lExpr: IRExpr) (rExpr: IRExpr) (sameArray: bool) : (string list * MaterializedAlloc list) option =
    // gram(A, B) = A * B^H:  result[i][j] = sum_k A[i][k] * conj(B[j][k]).
    // A : m x n, B : p x n.  conj() is std::conj on complex, identity on real
    // (we always emit std::conj; for real element types it is a harmless
    // no-op via the conj_scalar overload). Two modes:
    //   sameArray  -> square m x m, SymHermitian/SymSymmetric storage,
    //                 UPPER-TRIANGLE scatter only (i<=j, left-justified jr);
    //                 the lower triangle is recovered lazily on read
    //                 (canon ConjugateOnSwap for Hermitian, plain for sym).
    //   distinct   -> dense m x p, full scatter over all (i,j).
    let lName = exprToCppCore subst names lExpr
    let rName = exprToCppCore subst names rExpr
    let lTy = inferExprType lExpr
    let rTy = inferExprType rExpr
    (match lTy, rTy with
     | ArrayElem la, ArrayElem ra ->
        // element type of the result (complex iff either operand complex);
        // units ride an IRTUnitAnnotated wrapper (erased by irTypeToCpp), so
        // complex is detected on the stripped type
        let isComplexElem (t: IRType) =
            match stripUnits t with IRTScalar (ETComplex64 | ETComplex128) -> true | _ -> false
        // inferGram REFUSES operands whose element types differ (they must be
        // converted explicitly at the call site), so the two agree here and
        // this reads the agreed type off the left one. The complex arms
        // remain because a unit-annotated or otherwise wrapped pair can still
        // present differently-spelled but unified types.
        let outElem =
            if isComplexElem la.ElemType then la.ElemType
            elif isComplexElem ra.ElemType then ra.ElemType
            else la.ElemType
        let outElemStr = irTypeToCpp outElem
        // The contracted-axis extent comes from A's trailing dim: a LITERAL when
        // the operand's own index record carries one (shape monomorphization
        // pinned it), else the runtime read -- see `literalOrRuntimeExtent`. The
        // nest emitter has baked literals since Phase 4 and these sites did not,
        // which is the only reason a program with `Idx<23>` operands emitted
        // `A.extents[0]` here. Same VALUE either way; a literal is what lets GCC
        // see the trip count.
        let nExtent = literalOrRuntimeExtentOfArray la lName 1
        let mDim = extentDimOfArray la lName 0
        let pDim = extentDimOfArray ra rName 0
        let mExtent = fst mDim
        let pExtent = fst pDim
        let extentsName = $"{varName}_extents"
        // Row-pointer hoists for the contraction loop. `&X[i][0]` (not `X[i]`)
        // is the one spelling that works for every operand wrapper the arms
        // below already index with `X[i][__gk]`: `Array<T,2>::operator[]` hands
        // back a `T*`, a ragged row hands back a row wrapper, and `&row[0]` is a
        // `T*` in both. `p[__gk]` IS `*(p + __gk)`, so this is CSE, not a new
        // access pattern.
        //
        // BLADE_RESTRICT is the reason to hoist at all: it tells the optimizer
        // the two contraction operands and the (freshly allocated) output pool
        // do not overlap. NOTE the measured caveat recorded in
        // docs/plan-cpp-perf-exploitation.md: g++ feeds restrict into its
        // points-to solver for function PARAMETERS, and drops it on a
        // BLOCK-SCOPE LOCAL -- so on g++ the hoist's real payoff is the removed
        // per-iteration row load, and the qualifier is for the compilers that do
        // honour it. No BLADE_IVDEP accompanies it here: the `__gk` loop
        // accumulates into `__gacc`, which IS a loop-carried dependence, so the
        // assertion would be false (and inert -- vectorizing an FP reduction
        // needs a reassociation licence this site does not have; see the
        // byte-identity note below).
        let lRowDecl name idx =
            $"const {(irTypeToCpp la.ElemType)}* BLADE_RESTRICT {name} = &{lName}[{idx}][0];"
        let rRowDecl name idx =
            $"const {(irTypeToCpp ra.ElemType)}* BLADE_RESTRICT {name} = &{rName}[{idx}][0];"
        // conj wrapper on B's element (std::conj; identity-safe on reals via
        // conj_scalar). Use conj_scalar to keep one spelling for real/complex.
        // Reads go through the hoisted rows; the multiplication, its operand
        // order and its conjugation are untouched.
        let mulTerm lRow rRow =
            $"{lRow}[__gk] * nested_array_utilities::conj_scalar({rRow}[__gk])"
        // The dispatch decision is NOT made here. LinAlgPatterns classifies the
        // node and `shimEntryPoint` applies the BLAS availability gate; a
        // routed call emits ONE `blade_linalg::` call, and NO route emits the
        // scalar loops below -- the DEFAULT path, since BLAS is off by
        // default; it is also the single copy of this arithmetic the
        // interpreter and pinned-oracle differentials cover. `shimEntry =
        // None` means the gate is off or the route resolved Native -- NOT an
        // element-type restriction: precisionOf maps s/d/c/z and the shim
        // defines all four precision entry points, so complex and float32
        // route to BLAS exactly like f64. (An earlier comment here claimed an
        // "f64 domain"; a microkernel was built on that claim before it was
        // checked -- see src/microkernels/gram_jam_cplx.cpp.)
        //
        // Output allocation/layout is IDENTICAL on both paths (packed
        // symmetric for same-array, dense otherwise); the shim writes through
        // the row skeleton.
        //
        // WHICH BACKEND is `LinAlgPatterns.resolveNodeRoute`'s decision, not
        // this site's -- device first when BLADE_CUBLAS is on, host next,
        // native if neither. Both backends' adapters take the SAME argument
        // list (skeleton + pool capacity per operand, same order); only the
        // entry NAME and include line differ.
        let linalgCall = Blade.LinAlgPatterns.classify (IRGram (lExpr, rExpr, sameArray))
        let resolved0 = linalgCall |> Option.bind Blade.LinAlgPatterns.resolveNodeRoute
        // BLAS-ON PRECEDENCE (bench gap G28; BLADE_BLAS_PREFER): a real
        // same-array gram the packed tile takes anyway (the SAME operand test
        // the tile arm below applies, `tileOperandOk`) goes to the side
        // `LinAlgPatterns.blasPreference` names -- the tile under `native`
        // (the default), HOST ?syrk under `library`. A device route
        // (BLADE_CUBLAS, strictly opt-in) is never preempted.
        let eligibleShape =
            sameArray
            && (match resolved0 with Some (Blade.LinAlgPatterns.HostBlas, _) -> true | _ -> false)
            && packedTileElem outElemStr
            && Blade.LinAlgPatterns.areDenseRealRank2 la ra
            && syrkTileEligibleShape outElemStr (fun _ -> RivalChain) mExtent nExtent
        let pref = Blade.LinAlgPatterns.blasPreference ()
        let tilePreempts = eligibleShape && pref.Prefer = Blade.LinAlgPatterns.PreferNative
        let resolved = if tilePreempts then None else resolved0
        (match linalgCall, resolved0 with
         | Some call, Some (_, entry) when tilePreempts ->
             Blade.LinAlgPatterns.recordTilePreferred (decisionSpan ()) varName call entry $"P={mExtent} K={nExtent}" pref
         | Some call, Some (_, entry) when eligibleShape ->
             Blade.LinAlgPatterns.recordLibraryPreferred (decisionSpan ()) varName call entry $"P={mExtent} K={nExtent}" pref
         | Some call, _ -> Blade.LinAlgPatterns.recordRoute (decisionSpan ()) varName call resolved
         | None, _ -> Blade.LinAlgPatterns.recordUnroutable (decisionSpan ()) varName "gram" "the operands are not one BLAS precision over dense rows (mixed element types, or a non-dense layout): Blade's own loops")
        let shimEntry = resolved |> Option.map snd
        // Pool capacities for the shim's contiguity probe. See
        // `denseCellCountExpr`: the probe cannot derive these from the row
        // skeleton, and without them an n = 2 packed-symmetric operand passes
        // the row-major geometry over a pool one cell too short.
        let lCells = denseCellCountExpr lTy lName
        let rCells = denseCellCountExpr rTy rName
        match resolved with
        | Some (Blade.LinAlgPatterns.CudaBlas, _) -> (cudaLinalgUsedCell ()).Value <- true
        | Some (Blade.LinAlgPatterns.HostBlas, _) -> (linalgUsedCell ()).Value <- true
        | None -> ()
        // The dispatch marker NAMES THE BACKEND, so which machine a program
        // runs its contraction on is readable from the emitted text -- the same
        // argument the precision letter on the entry point rests on. Values
        // cannot show it: host BLAS, device cuBLAS and Blade's own loops all
        // agree to within rounding.
        let dispatchTag = dispatchMarkerTag resolved
        if sameArray then
            // square m x m, symmetric/Hermitian upper-triangle storage.
            // Extents through the shared companion rule: `gram` is the form most
            // often written as a helper's whole answer (`let g = gram(a, b); g`),
            // and a frame-local table would hand the caller a dangling shape.
            let (extentDecl, ownedExtents) =
                emitExtentsTable "" extentsName 2 [mDim; mDim]
            let symmVec = [1; 1]
            let symmArg = hoistSymmDecl ($"{varName}_symm") symmVec
            let allocDecl =
                $"Array<{outElemStr}, 2> {varName} = {{ allocate<typename promote<{outElemStr}, 2>::type, {symmArg}>({extentsName}), {extentsName} }};"
            let loop =
                match shimEntry with
                | Some entry ->
                    // One dispatch call. The shim owns staging (it probes the
                    // row skeleton for contiguity and passes the pool base
                    // straight through when it is contiguous -- which a dense
                    // operand always is), owns the packed-triangular repack,
                    // and owns the cblas-vs-native choice.
                    //
                    // BLOCK comment, not `//`: materializeInlineForm's lines are
                    // SPACE-JOINED into a single-line IIFE at expression
                    // positions, where a line comment would swallow the rest of
                    // the statement.
                    //
                    // The shim's repack (dense staging -> packed rows) runs
                    // on an OpenMP team when this build emits thread-level
                    // OpenMP: rows are owned exclusively and no sum is split,
                    // so it needs no licence (the tile arm's own argument);
                    // the emission knob still decides. Bench gap G28.
                    let threadedArg = if ompThreadEmissionEnabled () then "true" else "false"
                    [ $"/* {dispatchTag} dispatch: gram(A, A) = A * A^T -> packed upper triangle */ {entry}({mExtent}, {nExtent}, {tableOf lName}, {lCells}, {varName}.data, {threadedArg});" ]
                | None ->
                    // THREADING (see BLADE_OMP_PARALLEL_FOR_DYNAMIC in
                    // cpp/blade_portability.hpp for the spelling, and the
                    // matmul emitter below for the full soundness argument):
                    // `__gi` owns output row `%s[__gi]` exclusively, rows are
                    // disjoint, and NO summation order changes -- this is not a
                    // reassociation and needs no licence, exactly the
                    // `foldKernelBuiltinOp` situation (the arithmetic is fixed
                    // by the compiler; there is no user body whose commutativity
                    // is in question). DYNAMIC schedule because this arm is
                    // TRIANGULAR: row `__gi`'s `__gjr` span is `m - __gi`, so
                    // per-iteration work shrinks and a static split would leave
                    // the low-index threads holding most of the triangle.
                    //
                    // BUILD KNOB: a serial-emission build replaces the macro
                    // with a block-comment marker of the same line count. The
                    // macro IS the whole thread construct here (the loops
                    // themselves are unchanged and already correct serially),
                    // so nothing else about this arm moves. See
                    // `ompThreadEmissionEnabled`.
                    //
                    // UNROLL-AND-JAM over `__gjr`, the dense arm's transform
                    // (see its comment below for the bitwise argument and the
                    // named-locals rule) applied to the triangle: each cell
                    // keeps its own accumulator and ascending `__gk` order, so
                    // the jam reinterleaves independent cells and nothing else.
                    // The row span `m - __gi` shrinks every row, so no width
                    // divides it and the extent-derived rule has nothing to
                    // derive: R = 6 is that rule's no-divisor width, and the
                    // measured best here (2.5-3.6x over the un-jammed nest at
                    // 301x257, 61x2003 and 1003x61, byte-identical output).
                    // Rows with span < R run only the remainder, which is the
                    // pre-jam body verbatim. Complex keeps the plain nest for
                    // the dense arm's reason (a 1.13x ceiling, non-bitwise at
                    // R = 2).
                    //
                    // FIRST CHOICE, for a real dense operand above the
                    // crossover: the packed-triangle SYRK tile
                    // (blade_pgemm::?syrk_tri, the same call the BLAS-off
                    // `comm` row-contraction nest emits; one rule,
                    // `packedTriWorth`, one knob, BLADE_SYRK_TILE). The
                    // jam's arithmetic per cell is `__gacc = 0; for k
                    // ascending: __gacc += A[i][k] * conj_scalar(A[j][k])`, and
                    // conj_scalar is the identity on a real element, so the
                    // tile's chain (+0.0, then acc += X[i][s] * X[j][s] for s
                    // ascending, row i's factor first) is the same operation
                    // sequence: bitwise under -ffp-contract=off (raw-bit block
                    // `blade test syrk-tile`), one fma per step under =fast.
                    // Complex (Hermitian, conjugating) and non-dense operands
                    // keep the jam below.
                    let lit (s: string) = match System.Int64.TryParse s with | true, v -> Some v | _ -> None
                    let tileOperandOk =
                        packedTileElem outElemStr && Blade.LinAlgPatterns.areDenseRealRank2 la ra
                    let entry = $"{(packedTileLetter outElemStr)}syrk_tri"
                    let tileLines =
                        if not tileOperandOk then None
                        elif not (syrkTileEnabled ()) then
                            recordCodegenDecision "microkernel" varName
                                (Blade.Effects.Declined "BLADE_SYRK_TILE=0/off: the triangular gram jam (A/B knob)")
                                [ "packed syrk tile" ]
                            None
                        elif tileMustRound () then
                            recordCodegenDecision "microkernel" varName (Blade.Effects.Declined tileMustRoundText) [ "packed syrk tile" ]
                            None
                        else
                        match lit mExtent, lit nExtent with
                        | Some p, Some k when packedTriWorth outElemStr RivalChain p k ->
                            (packedGemmUsedCell ()).Value <- true
                            let kc = syrkTileKc k
                            let g = syrkRowGroup ()
                            // Rows are owned exclusively and no sum is split,
                            // so the thread team needs no licence (the jam's
                            // own threading argument); the emission knob
                            // still decides. The omp census is the
                            // intrinsic-row rule's: the driver's team over
                            // row groups recorded as applied, or the knob's
                            // block marker (the jam's own census line).
                            let threadedArg = if ompThreadEmissionEnabled () then "true" else "false"
                            let censusWhere = entry + " row groups (gram node: rows owned exclusively, no licence needed): work units under schedule(dynamic), cells split across the team, sums never"
                            let censusMarker =
                                if ompThreadEmissionEnabled () then
                                    recordOmpConstruct varName "omp parallel num_threads(T) inside the tile driver" censusWhere
                                    ""
                                else
                                    recordCodegenDecision "omp" varName (Blade.Effects.Declined (ompThreadsSuppressedReason ())) [ censusWhere ]
                                    ompThreadsSuppressedBlockMarker () + " "
                            recordCodegenDecision "microkernel" varName Blade.Effects.Applied
                                [ $"packed syrk tile (blade_pgemm::{entry}, {(registerTileText outElemStr)}, over the packed triangle)"
                                  $"P={p} K={k} KC={kc} G={g}" ]
                            let edge = triTileEdge ()
                            recordFoldForm varName $"syrk tile, KC={kc}, row groups of {g}{triEdgeNote edge}"
                                "gram(A, A) node (one ascending chain per cell; no reorder licence used)"
                            Some [ $"{censusMarker}/* gram(A, A): packed-triangle syrk tile (blade_packed_gemm.hpp {entry}, KC={kc}), row groups of {g}, per cell the serial chain */ blade_pgemm::{entry}((size_t)({mExtent}), (size_t)({nExtent}), {tableOf lName}, {varName}.data, 0, {threadedArg}, (size_t){syrkTileKcMax}, 0, 0.0, (size_t){g}, {edge});" ]
                        | Some p, Some k ->
                            recordCodegenDecision "microkernel" varName
                                (Blade.Effects.Declined "below the syrk-tile crossover (packedTriWorth): the triangular gram jam")
                                [ "packed syrk tile"; $"P={p} K={k}" ]
                            None
                        | _ ->
                            recordCodegenDecision "microkernel" varName
                                (Blade.Effects.Declined "non-literal extents: the triangular gram jam")
                                [ "packed syrk tile"; "non-literal extents" ]
                            None
                    match tileLines with
                    | Some lines -> lines
                    | None ->
                    let triR = 6
                    let jam =
                        if isComplexElem outElem then
                            recordCodegenDecision "microkernel" varName
                                (Blade.Effects.Declined "complex elements keep the plain nest (a 1.13x ceiling, and not bitwise at R = 2)")
                                [ "triangular gram jam" ]
                            []
                        else
                            recordCodegenDecision "microkernel" varName Blade.Effects.Applied
                                [ "triangular gram jam"; $"{triR} cells per tile over each row's span (bitwise)" ]
                            [ yield $$"""    for (; __gjr + {{triR}} <= __gspan; __gjr += {{triR}}) {"""
                              yield! [ for k in 0 .. triR - 1 ->
                                         $"""        {(rRowDecl $"__growj{k}" $"__gi + __gjr + {k}")}""" ]
                              yield! [ for k in 0 .. triR - 1 ->
                                         $"        {outElemStr} __gacc{k} = {outElemStr}();" ]
                              yield $$"""        for (size_t __gk = 0; __gk < {{nExtent}}; __gk++) {"""
                              yield! [ for k in 0 .. triR - 1 ->
                                         $"""            __gacc{k} += {(mulTerm "__growi" $"__growj{k}")};""" ]
                              yield "        }"
                              yield! [ for k in 0 .. triR - 1 ->
                                         $"        {varName}[__gi][__gjr + {k}] = __gacc{k};" ]
                              yield "    }" ]
                    intrinsicRowLoop varName true [ mExtent; mExtent; nExtent ]
                     [yield $$"""for (size_t __gi = 0; __gi < {{mExtent}}; __gi++) {"""
                      yield $"""    {(lRowDecl "__growi" "__gi")}"""
                      yield $"    const size_t __gspan = {mExtent} - __gi;"
                      yield "    size_t __gjr = 0;"
                      yield! jam
                      yield $$"""    for (; __gjr < __gspan; __gjr++) {"""
                      yield "        size_t __gj = __gi + __gjr;"
                      yield $"""        {(rRowDecl "__growj" "__gj")}"""
                      yield $"        {outElemStr} __gacc = {outElemStr}();"
                      yield $$"""        for (size_t __gk = 0; __gk < {{nExtent}}; __gk++) {"""
                      yield $"""            __gacc += {(mulTerm "__growi" "__growj")};"""
                      yield "        }"
                      yield $"        {varName}[__gi][__gjr] = __gacc;"
                      yield "    }"
                      yield "}" ]
            // NOTE: `outElemStr`, not `elemTypeStr` -- gram promotes to complex
            // when either operand is complex, and the free must name the type
            // the allocation actually used. (The BLAS staging buffers above are
            // deleted inline, so they are not tracked.)
            Some (extentDecl @ [allocDecl] @ loop,
                  [MatPool (varName, outElemStr, 2, symmArg, None, ownedExtents)])
        else
            // dense m x p
            let (extentDecl, ownedExtents) =
                emitExtentsTable "" extentsName 2 [mDim; pDim]
            // CONTRACTED-DIM RUNTIME GUARD (BL8011). The checker refuses a
            // literal disagreement between A's and B's trailing extents
            // (inferGram); inside a function over `T^2` parameters the
            // extents are the caller's and the k-loop runs to A's `n`, so a
            // shorter B was read past its row end (`[[3]]` for a 1x3 against
            // a 1x2, where the interpreter threw). Emitted only when the two
            // are not the same literal, ahead of both the shim and the
            // native loops; the same-array arm has nothing to compare.
            // BLOCK-free lines: this list may be space-joined into an IIFE.
            let contractGuard =
                match literalExtentOfArray la 1, literalExtentOfArray ra 1 with
                | Some a, Some b when a = b -> []
                | _ ->
                    let rInner = literalOrRuntimeExtentOfArray ra rName 1
                    [ $$"""if ((int64_t)({{nExtent}}) != (int64_t)({{rInner}})) {"""
                      $"    std::cerr << \"Blade runtime: gram(A, B) contracts over A's trailing axis (\" << {nExtent} << \") and B's trailing axis (\" << {rInner} << \"), which must be equal\" << std::endl;"
                      $"    blade_rt::panic(\"BL8011\", \"co-iteration extent mismatch\", {(declPanicArgs ())});"
                      "}" ]
            let extentDecl = extentDecl @ contractGuard
            let allocDecl =
                denseDecl "" outElemStr 2 varName extentsName
            let loop =
                match shimEntry with
                | Some entry ->
                    // The output's capacity is not inferred: it is allocated
                    // dense right above, so its pool is exactly m * p cells.
                    [ sprintf "/* %s dispatch: gram(A, B) = A * B^T -> dense */ %s(%s, %s, %s, %s, %s, %s, %s, %s, (%s * %s));"
                          dispatchTag entry mExtent nExtent pExtent (tableOf lName) lCells (tableOf rName) rCells (tableOf varName) mExtent pExtent ]
                | None ->
                    // FIRST CHOICE, for real dense operands above the
                    // `packedGramWorth` crossover: matmul's packed register
                    // tile (blade_pgemm::?gemm_nt, B packed from its rows). Per
                    // cell the jam's own chain -- +0.0, then acc += A[i][k] *
                    // B[j][k] for k ascending -- so bitwise under
                    // -ffp-contract=off (raw-bit block `blade test syrk-tile`)
                    // and one fma per step under =fast. Rows are disjoint and
                    // no sum is split, so the driver's team needs no licence.
                    // Complex, non-dense and non-literal shapes run the jam
                    // below.
                    let lit (s: string) = match System.Int64.TryParse s with | true, v -> Some v | _ -> None
                    let declineTile (why: string) (shape: string) =
                        recordCodegenDecision "microkernel" varName
                            (Blade.Effects.Declined why) [ "packed gemm (gram over two arrays)"; shape ]
                        None
                    let shapeText m k p = $"M={m} K={k} P={p}"
                    let entry = $"{(packedTileLetter outElemStr)}gemm_nt"
                    let sepArg = if tileMustRound () then ", true" else ""
                    let tileLines =
                        match lit mExtent, lit nExtent, lit pExtent with
                        | _ when isComplexElem outElem -> None
                        | Some m, Some k, Some p when not (gemmTileEnabled ()) ->
                            declineTile "BLADE_GEMM_TILE=0/off: the dense gram jam (A/B knob)" (shapeText m k p)
                        | Some m, Some k, Some p
                            when not (packedTileElem outElemStr && Blade.LinAlgPatterns.areDenseRealRank2 la ra) ->
                            declineTile "the packed gemm kernel takes two dense operands, both Float64 or both Float32: the dense gram jam" (shapeText m k p)
                        | Some m, Some k, Some p when packedGramWorth outElemStr m k p ->
                            (packedGemmUsedCell ()).Value <- true
                            let threadedArg = if ompThreadEmissionEnabled () then "true" else "false"
                            let censusWhere = entry + " row or column panels (gram over two arrays: cells split across the team, sums never)"
                            let censusMarker =
                                if ompThreadEmissionEnabled () then
                                    recordOmpConstruct varName "omp parallel num_threads(T) inside the tile driver" censusWhere
                                    ""
                                else
                                    recordCodegenDecision "omp" varName (Blade.Effects.Declined (ompThreadsSuppressedReason ())) [ censusWhere ]
                                    ompThreadsSuppressedBlockMarker () + " "
                            recordCodegenDecision "microkernel" varName Blade.Effects.Applied
                                [ $"packed gemm (blade_pgemm::{entry}, {(registerTileText outElemStr)})"; shapeText m k p ]
                            Some [ $"{censusMarker}/* gram(A, B): packed native kernel (blade_packed_gemm.hpp) */ blade_pgemm::{entry}<{mExtent}, {nExtent}, {pExtent}{sepArg}>({tableOf lName}, {tableOf rName}, {tableOf varName}, {threadedArg});" ]
                        | Some m, Some k, Some p ->
                            declineTile "below the packed-gram crossover (packedGramWorth): the dense gram jam" (shapeText m k p)
                        | _ -> declineTile "non-literal extents: the dense gram jam" "non-literal extents"
                    match tileLines with
                    | Some lines -> lines
                    | None ->
                    // Same threading argument as the same-array arm above, with
                    // the DEFAULT (static) schedule: this arm is rectangular, so
                    // every `__gi` costs `p * n` and a static split is already
                    // balanced. Loop ORDER is unchanged -- `A[i][k]` and
                    // `B[j][k]` are both unit-stride in `k`, so gram has nothing
                    // to gain from the i-t-j reorder matmul needs.
                    // BUILD KNOB -- see the same-array arm above.
                    // UNROLL-AND-JAM over the output axis `__gj`
                    // (docs/plans/plan-unroll-and-jam.md), for what the tile
                    // above declines: Float32, small and non-literal shapes. The fold over `__gk`
                    // is a serial dependent chain -- one accumulator, ~0.25
                    // FMA/cycle, unvectorizable -- while `__gj` sits outside it
                    // as a perfectly independent axis contributing nothing. R
                    // output cells at a time gives R independent chains that
                    // share every `__growi[__gk]` load.
                    //
                    // BITWISE, and that is the whole reason this needs no
                    // licence: each cell keeps its own accumulator and its own
                    // ascending summation order. Jamming reinterleaves
                    // INDEPENDENT cells; it never reassociates one cell's sum.
                    // The licensed fold split -- the thing BLADE_FP_REASSOC
                    // exists for -- measured 1.00x on this very shape, because
                    // splitting the fold adds chains without adding reuse.
                    //
                    // R = 5 is the measured knee, and the reason is NOT "5
                    // scalar chains". gcc transposes the R x 4 tile and runs
                    // R-lane `vaddpd` in k-order, so the binding resource is
                    // shuffle throughput (R=4: 16, R=6: 23, R=8: 32 shuffles
                    // per iteration). That is why the curve peaks at 5-6 and
                    // falls back by 8, and why `-fno-tree-vectorize` -- which
                    // really does give R scalar chains -- is 24% SLOWER.
                    // Measured on this emitter: R=5 beats R=4 by 17% at a
                    // 257-long fold and 27% at 2003.
                    //
                    // An earlier draft capped this at 4, believing gcc
                    // contracts to `vfmadd231pd` at R >= 8 and breaks bitwise-
                    // ness under Blade's shipping `-ffp-contract=fast`. That
                    // does not reproduce on THIS emission: zero `vfmadd*` in
                    // the jammed fold body at every R up to 16, and the whole
                    // 301x303 output hashes bit-identical for R = 2..16 on
                    // full-mantissa operands at `=fast`. The contraction was a
                    // sample-major prototype artifact. Widening past 5 is a
                    // speed question here, not a correctness one.
                    //
                    // Accumulators are separate named locals, never an array:
                    // the array form spills 46-103 times and gets 3.7x where
                    // named locals spill zero and get 12.3x -- the same rule
                    // the K-lane form already follows. Verified no spills
                    // through R=8 (first spill at R=12).
                    //
                    // The remainder runs the original scalar body. When
                    // `pExtent < R` that is the ONLY body that runs, so narrow
                    // outputs emit exactly what they emitted before.
                    // R IS DERIVED FROM THE OUTPUT EXTENT, not fixed. The
                    // governing variable is `p mod R`, not the knee: a tile
                    // that does not divide `p` leaves its remainder cells to
                    // the un-jammed body at base speed, and at small `p` that
                    // remainder IS most of the work. Measured at m=4001,
                    // n=257 (cyc/MAC ratios vs the un-jammed nest):
                    //
                    //     p:      6     7     8     9    12    13    16    24    40   303
                    //     R=5: 2.40  2.00  1.77  1.63  2.52  2.26  3.12  2.55  3.81  3.47
                    //     best: 3.84  3.96  3.96  3.87  3.91  3.03  3.86  3.84  3.87  3.53
                    //     at R:    6     7     8     9     6     6     8     8     8     6
                    //
                    // A fixed R=5 gets 41-100% of the best available width,
                    // and its worst cases are exactly the extents this corpus
                    // has -- the largest gram extent anywhere in tests/ is 8,
                    // where R=5 gives 1.77x against R=8's 3.96x.
                    //
                    // The rule below reproduces the measured best at every
                    // extent above. `p <= 10` takes R = p: one tile, zero
                    // remainder, every cell jammed. Above that, the largest
                    // divisor in [4..10] does the same with a tile that still
                    // fits the register file. Only when nothing divides `p` is
                    // there a remainder to trade, and there the crossover of
                    // the 3/R chain bound against gcc's flat shuffle floor
                    // (correction 16 in src/microkernels/README.md) puts the
                    // optimum at 6 -- measured best at both p=13 and p=303.
                    //
                    // A RUNTIME extent cannot be derived, so it keeps a fixed
                    // width. That path is a genuine gamble: no single R is
                    // good at every `p mod R`, and 5 is merely the knee for
                    // gcc + double. clang wants 8 and float wants 4 -- see
                    // correction 16 -- so this constant is a local optimum of
                    // one compiler and one element type, not a fact.
                    // COMPLEX DOES NOT JAM. Measured on this emitter text at
                    // m=301 n=257 p=303, complex<double> peaks at 1.13x (R=3)
                    // and then REGRESSES -- 0.90x at R=6, 0.86x at R=8 -- so
                    // the derivation below, which happily returns R=p for
                    // p<=10, would emit a slowdown for any complex gram with
                    // p in 6..10. Worse, complex at R=2 is NOT bit-identical
                    // to the un-jammed nest (the only width where that is
                    // true), and p=2 is the most common gram extent in this
                    // corpus. A 1.13x ceiling does not buy those two hazards.
                    // `jamR = 1` makes the tile bound `__gj + 1 <= p`, which
                    // would jam every cell at width 1, so the arms below are
                    // gated on `doJam` instead and complex emits the plain
                    // nest it emitted before ae951eb.
                    let doJam = not (isComplexElem outElem)
                    let jamR =
                        let runtimeKnee = 5
                        if not (snd pDim) then runtimeKnee
                        else
                            match System.Int32.TryParse(fst pDim) with
                            | true, pLit when pLit >= 2 ->
                                if pLit <= 10 then pLit
                                else
                                    match [ 10 .. -1 .. 4 ] |> List.tryFind (fun d -> pLit % d = 0) with
                                    | Some d -> d
                                    | None -> 6
                            | _ -> runtimeKnee
                    let accName k = $"__gacc{k}"
                    if doJam then
                        recordCodegenDecision "microkernel" varName Blade.Effects.Applied
                            [ "dense gram jam"; $"{jamR} cells per tile (bitwise)" ]
                    else
                        recordCodegenDecision "microkernel" varName
                            (Blade.Effects.Declined "complex elements keep the plain nest (not bitwise under the jam)")
                            [ "dense gram jam" ]
                    let rowName k = $"__growj{k}"
                    // NOTE: every element below is an EXPLICIT `yield`.
                    // The `if doJam` arm forces it: introducing one
                    // explicit yield turns OFF F#'s implicit yields for
                    // the whole list, and the bare `sprintf` lines then
                    // compile to discarded expressions (FS3221) -- i.e.
                    // silently missing lines in the emitted C++.
                    intrinsicRowLoop varName false [ mExtent; pExtent; nExtent ]
                     [yield $$"""for (size_t __gi = 0; __gi < {{mExtent}}; __gi++) {"""
                      yield $"""    {(lRowDecl "__growi" "__gi")}"""
                      yield "    size_t __gj = 0;"
                      if doJam then
                          yield $$"""    for (; __gj + {{jamR}} <= {{pExtent}}; __gj += {{jamR}}) {"""
                          yield! [ for k in 0 .. jamR - 1 ->
                                     $"""        {(rRowDecl (rowName k) (sprintf "__gj + %d" k))}""" ]
                          yield! [ for k in 0 .. jamR - 1 ->
                                     $"        {outElemStr} {(accName k)} = {outElemStr}();" ]
                          yield $$"""        for (size_t __gk = 0; __gk < {{nExtent}}; __gk++) {"""
                          yield! [ for k in 0 .. jamR - 1 ->
                                     $"""            {(accName k)} += {(mulTerm "__growi" (rowName k))};""" ]
                          yield "        }"
                          yield! [ for k in 0 .. jamR - 1 ->
                                     $"        {varName}[__gi][__gj + {k}] = {(accName k)};" ]
                          yield "    }"
                      yield $$"""    for (; __gj < {{pExtent}}; __gj++) {"""
                      yield $"""        {(rRowDecl "__growj" "__gj")}"""
                      yield $"        {outElemStr} __gacc = {outElemStr}();"
                      yield $$"""        for (size_t __gk = 0; __gk < {{nExtent}}; __gk++) {"""
                      yield $"""            __gacc += {(mulTerm "__growi" "__growj")};"""
                      yield "        }"
                      yield $"        {varName}[__gi][__gj] = __gacc;"
                      yield "    }"
                      yield "}" ]
            Some (extentDecl @ [allocDecl] @ loop,
                  [MatPool (varName, outElemStr, 2, "nullptr", None, ownedExtents)])
     | _ -> None)


and materializeGramApplyForm (subst: SubstMap) (names: Map<IRId, string>) (varName: string) (_elemTypeStr: string) (lExpr: IRExpr) (rExpr: IRExpr) (xExpr: IRExpr) : (string list * MaterializedAlloc list) option =
    // gram_apply(A, B, x) = A * (B^H * x):  y[i] = sum_k A[i][k] * t[k], with
    // t[k] = sum_j conj(B[j][k]) * x[j]. A : m x n, B : p x n, x : p. TWO
    // rank-1 pools (t: n cells, y: m cells) and no m x p matrix -- the action
    // of gram(A, B) declared as such (docs/plans/structural/05, 3.2). Both
    // halves fold ASCENDING from the element zero, one accumulator per output
    // cell, so the per-cell operation sequence is fixed and the interpreter
    // twin (gramApplyArray) reproduces it bit for bit; no reassociation, no
    // licence. The first half walks B's rows in order (unit-stride reads, the
    // n accumulators live in the t pool); the second half's rows are
    // independent and thread without a licence, exactly as gram's nest does.
    // Dispatch (BLAS on) is two L2 calls resolved by LinAlgPatterns like
    // every node route: the transposed gemv adapter for t, the plain one for
    // y; no route emits the loops below. Block comments only: this list may
    // be space-joined into a single-line IIFE at an expression position.
    let lName = exprToCppCore subst names lExpr
    let rName = exprToCppCore subst names rExpr
    let xName = exprToCppCore subst names xExpr
    let lTy = inferExprType lExpr
    let rTy = inferExprType rExpr
    let xTy = inferExprType xExpr
    (match lTy, rTy, xTy with
     | ArrayElem la, ArrayElem ra, ArrayElem xa ->
        let isComplexElem (t: IRType) =
            match stripUnits t with IRTScalar (ETComplex64 | ETComplex128) -> true | _ -> false
        let outElem =
            if isComplexElem la.ElemType then la.ElemType
            elif isComplexElem ra.ElemType then ra.ElemType
            elif isComplexElem xa.ElemType then xa.ElemType
            else la.ElemType
        let outElemStr = irTypeToCpp outElem
        let mExtent = literalOrRuntimeExtentOfArray la lName 0
        let nExtent = literalOrRuntimeExtentOfArray la lName 1
        let pExtent = literalOrRuntimeExtentOfArray ra rName 0
        let mDim = extentDimOfArray la lName 0
        let nDim = extentDimOfArray la lName 1
        let tName = $"{varName}__t"
        let tExtentsName = $"{tName}_extents"
        let extentsName = $"{varName}_extents"
        // Runtime twins of the checker's static agreement (BL8011): B's
        // trailing axis against A's, x's extent against B's leading axis.
        // Emitted only when the two are not the same literal.
        let guardIf (litA: int64 option) (litB: int64 option) (lhs: string) (rhs: string) (what: string) =
            match litA, litB with
            | Some a, Some b when a = b -> []
            | _ ->
                [ $$"""if ((int64_t)({{lhs}}) != (int64_t)({{rhs}})) {"""
                  $"    std::cerr << \"Blade runtime: gram_apply(A, B, x): {what} (\" << {lhs} << \" vs \" << {rhs} << \")\" << std::endl;"
                  $"    blade_rt::panic(\"BL8011\", \"co-iteration extent mismatch\", {(declPanicArgs ())});"
                  "}" ]
        let guards =
            guardIf (literalExtentOfArray la 1) (literalExtentOfArray ra 1) nExtent (literalOrRuntimeExtentOfArray ra rName 1) "A's and B's trailing axes must be equal"
            @ guardIf (literalExtentOfArray ra 0) (literalExtentOfArray xa 0) pExtent (literalOrRuntimeExtentOfArray xa xName 0) "x must have B's leading extent"
        let (tExtentDecl, tOwned) = emitExtentsTable "" tExtentsName 1 [nDim]
        let (yExtentDecl, yOwned) = emitExtentsTable "" extentsName 1 [mDim]
        let tAlloc = denseDecl "" outElemStr 1 tName tExtentsName
        let yAlloc = denseDecl "" outElemStr 1 varName extentsName
        let halves = Blade.LinAlgPatterns.classifyGramApply lExpr rExpr xExpr
        let resolvedT = halves |> Option.bind (fun (t, _) -> Blade.LinAlgPatterns.resolveNodeRoute t)
        let resolvedY = halves |> Option.bind (fun (_, y) -> Blade.LinAlgPatterns.resolveNodeRoute y)
        (match halves with
         | Some (t, y) ->
             Blade.LinAlgPatterns.recordRoute (decisionSpan ()) varName t resolvedT
             Blade.LinAlgPatterns.recordRoute (decisionSpan ()) varName y resolvedY
         | None -> Blade.LinAlgPatterns.recordUnroutable (decisionSpan ()) varName "gram_apply" "the operands are not one BLAS precision over dense rows: Blade's own two passes")
        let lCells = denseCellCountExpr lTy lName
        let rCells = denseCellCountExpr rTy rName
        for resolved in [ resolvedT; resolvedY ] do
            match resolved with
            | Some (Blade.LinAlgPatterns.CudaBlas, _) -> (cudaLinalgUsedCell ()).Value <- true
            | Some (Blade.LinAlgPatterns.HostBlas, _) -> (linalgUsedCell ()).Value <- true
            | None -> ()
        let tLoop =
            match resolvedT with
            | Some (_, entry) ->
                [ $"/* {(dispatchMarkerTag resolvedT)} dispatch: gram_apply(A, B, x), t = B^H x */ {entry}({pExtent}, {nExtent}, {tableOf rName}, {rCells}, {xName}.data, {tName}.data);" ]
            | None ->
                // the accumulating loop stores its operands' element type: an
                // Int64 store may alias the extents, so they are read once
                let (boundDecls, bounds) = readBoundsOnce false [ nExtent; pExtent ]
                let (nExtent, pExtent) = (bounds[0], bounds[1])
                boundDecls @
                [ $$"""for (size_t __gk = 0; __gk < {{nExtent}}; __gk++) { {{tName}}[__gk] = {{outElemStr}}(); }"""
                  $$"""for (size_t __gj = 0; __gj < {{pExtent}}; __gj++) {"""
                  $"    const {(irTypeToCpp ra.ElemType)}* BLADE_RESTRICT __growj = &{rName}[__gj][0];"
                  $"    const {(irTypeToCpp xa.ElemType)} __gx = {xName}[__gj];"
                  $$"""    for (size_t __gk = 0; __gk < {{nExtent}}; __gk++) {"""
                  $"        {tName}[__gk] += nested_array_utilities::conj_scalar(__growj[__gk]) * __gx;"
                  "    }"
                  "}" ]
        let yLoop =
            match resolvedY with
            | Some (_, entry) ->
                [ $"/* {(dispatchMarkerTag resolvedY)} dispatch: gram_apply(A, B, x), y = A t */ {entry}({mExtent}, {nExtent}, {tableOf lName}, {lCells}, {tName}.data, {varName}.data);" ]
            | None ->
                intrinsicRowLoop varName false [ mExtent; nExtent ]
                 [$$"""for (size_t __gi = 0; __gi < {{mExtent}}; __gi++) {"""
                  $"    const {(irTypeToCpp la.ElemType)}* BLADE_RESTRICT __growi = &{lName}[__gi][0];"
                  $"    {outElemStr} __gacc = {outElemStr}();"
                  $$"""    for (size_t __gk = 0; __gk < {{nExtent}}; __gk++) {"""
                  $"        __gacc += __growi[__gk] * {tName}[__gk];"
                  "    }"
                  $"    {varName}[__gi] = __gacc;"
                  "}" ]
        Some (guards @ tExtentDecl @ [ tAlloc ] @ tLoop @ yExtentDecl @ [ yAlloc ] @ yLoop,
              [ MatPool (tName, outElemStr, 1, "nullptr", None, tOwned)
                MatPool (varName, outElemStr, 1, "nullptr", None, yOwned) ])
     | _ -> None)

and materializeMatmulForm (subst: SubstMap) (names: Map<IRId, string>) (varName: string) (_elemTypeStr: string) (lExpr: IRExpr) (rExpr: IRExpr) : (string list * MaterializedAlloc list) option =
    // matmul(A, B) = A * B:  result[i][j] = sum_t A[i][t] * B[t][j].
    // A : m x k, B : k x n -> DENSE m x n. No conjugation, no symmetry claim
    // (A*A is not symmetric), so unlike gram there is exactly one mode.
    //
    // The typechecker restricts both operands to real Float64 (inferMatmul),
    // so the shape is always inside the shim's domain and `shimEntry` is
    // decided purely by the BLAS AVAILABILITY GATE
    // (`LinAlgPatterns.shimEntryPoint`). Gate off -- the default -- emits the
    // triple loop below; gate on emits the dispatch call.
    //
    // BYTE-IDENTITY: for each output cell (i, j) the summands are added in
    // ASCENDING t, starting from the element zero. That is the obligation --
    // `Interp/ArrayOps.matmulArray` does the same, and this is the ONLY copy of
    // that arithmetic in the system (the shim carries no fallback), so
    // `interp math` tests the very code an ordinary build runs.
    //
    // The loop below is emitted i-t-j, NOT i-j-t, and the obligation SURVIVES
    // the reorder -- this note is updated, not deleted, because the reorder is
    // exactly the change it exists to police:
    //
    //   * WHAT THE OBLIGATION CONSTRAINS is the per-cell sequence of FP
    //     additions. In i-j-t that sequence is `acc = 0; acc += a[i][0]*b[0][j];
    //     acc += a[i][1]*b[1][j]; ...`. In i-t-j it is `C[i][j] = 0;
    //     C[i][j] += a[i][0]*b[0][j]; C[i][j] += a[i][1]*b[1][j]; ...` -- the
    //     SAME operations on the SAME values in the SAME order. Only the
    //     accumulator's STORAGE moved, from a named local to the output cell it
    //     was going to be stored into anyway.
    //   * WHAT THE REORDER CHANGES is the INTERLEAVING of independent cells:
    //     cell (i, j) and cell (i, j') now advance in lockstep instead of one
    //     finishing before the other starts. Independent cells never interact,
    //     so no cell's value depends on the interleaving.
    //   * There is no `-ffast-math` anywhere in `Build.fs`, so GCC may not
    //     reassociate either form on its own. The zero-init is `T()`, the same
    //     seed the accumulator had.
    //
    // This is a reorder, NOT a reassociation. Anything that DID reassociate
    // (threading `t`, lane-splitting the contraction) would need a licence and
    // would break these differentials; nothing here does.
    //
    // MEASURED, because the argument above is about ADDITION ORDER and FP
    // contraction is a separate axis. 23x29 @ 29x31 over deliberately
    // non-representable data (1/3, 1/7, e, pi, ...), printed at 17 digits,
    // i-j-t vs i-t-j:
    //
    //   -ffp-contract=off   : byte-identical, all 713 cells.  <-- the obligation
    //   -ffp-contract=fast  : 130 of 713 cells differ, max relative 3.2e-16
    //                         (1-2 ulp), i.e. purely WHERE GCC placed its FMAs.
    //
    // The first line is the one that matters, and it is not a weaker result --
    // it is the SAME regime the byte-identity gate runs in: `tests/InterpDiff.fs`
    // and `tests/DiffOracle.fs` PIN `BLADE_FP_CONTRACT=off` for their own runs,
    // because `src/Interp/Numerics.fs` is bit-pinned to non-FMA scalar semantics
    // (see the header of `src/Build.fs`: "byte-identity is a property of the
    // differential gates, not of user builds"). Under that pin the reorder is
    // exact, which is precisely what proves only the addition ORDER was at stake.
    //
    // Under `=fast` no loop form promises a particular contraction, and master's
    // i-j-t form does not either: the same probe shows master's OWN output
    // changing under `-fno-tree-vectorize` at `=fast`. Contraction placement is
    // a build-flag property (`BLADE_FP_CONTRACT`), not an emitter contract.
    // On the data class the corpus differentials actually use -- integer-valued
    // f64, where every product and partial sum is exact -- FMA and mul+add
    // coincide, so all four combinations above agree bit for bit.
    let lName = exprToCppCore subst names lExpr
    let rName = exprToCppCore subst names rExpr
    let lTy = inferExprType lExpr
    let rTy = inferExprType rExpr
    (match lTy, rTy with
     | ArrayElem la, ArrayElem ra ->
        let outElemStr = irTypeToCpp la.ElemType
        // Literal extents when the operands' own index records carry them --
        // see `literalOrRuntimeExtent`; same value as the runtime read.
        let mDim = extentDimOfArray la lName 0
        let nDim = extentDimOfArray ra rName 1
        let mExtent = fst mDim
        let kExtent = literalOrRuntimeExtentOfArray la lName 1
        let nExtent = fst nDim
        let extentsName = $"{varName}_extents"
        // Pool capacities for the shim's contiguity probe -- see
        // `denseCellCountExpr` and the note in materializeGramForm.
        let lCells = denseCellCountExpr lTy lName
        let rCells = denseCellCountExpr rTy rName
        // ROUND D: the backend is `resolveNodeRoute`'s decision -- see the same
        // note in materializeGramForm. Both adapters take the same arguments,
        // so only the entry NAME and the include line differ.
        let linalgCall = Blade.LinAlgPatterns.classify (IRMatmul (lExpr, rExpr))
        let resolved = linalgCall |> Option.bind Blade.LinAlgPatterns.resolveNodeRoute
        (match linalgCall with
         | Some call -> Blade.LinAlgPatterns.recordRoute (decisionSpan ()) varName call resolved
         | None -> Blade.LinAlgPatterns.recordUnroutable (decisionSpan ()) varName "matmul" "the operands are not one BLAS precision over dense rows: Blade's own loops")
        let shimEntry = resolved |> Option.map snd
        match resolved with
        | Some (Blade.LinAlgPatterns.CudaBlas, _) -> (cudaLinalgUsedCell ()).Value <- true
        | Some (Blade.LinAlgPatterns.HostBlas, _) -> (linalgUsedCell ()).Value <- true
        | None -> ()
        // Shared companion-extents rule -- see the note in materializeGramForm.
        let (extentDecl, ownedExtents) =
            emitExtentsTable "" extentsName 2 [mDim; nDim]
        let allocDecl =
            denseDecl "" outElemStr 2 varName extentsName
        let loop =
            match shimEntry with
            | Some entry ->
                // Block comment, not `//` -- see the note in materializeGramForm.
                // As in gram-distinct: the output is allocated dense right
                // above, so its pool is exactly m * n cells.
                [ sprintf "/* %s dispatch: matmul(A, B) = A * B -> dense */ %s(%s, %s, %s, %s, %s, %s, %s, %s, (%s * %s));"
                      (dispatchMarkerTag resolved) entry mExtent kExtent nExtent (tableOf lName) lCells (tableOf rName) rCells (tableOf varName) mExtent nExtent ]
            | None ->
                // i-t-j, accumulating in place. Two independent wins over
                // i-j-t, both free (see the BYTE-IDENTITY note at the top of
                // this function for why the reorder costs nothing numerically):
                //
                //  1. STRIDE. The old inner loop read `B[__mt][__mj]` with
                //     `__mt` varying -- a walk DOWN a column, one cache line
                //     touched per element. Here `__mj` varies innermost over a
                //     hoisted row `__mbrow`, so both the read and the write are
                //     unit-stride and the loop is vectorizable at all.
                //  2. THREADS. `__mi` owns output row `__mcrow` exclusively;
                //     rows are disjoint and no cell's summation order changes,
                //     so the outer level is threaded with no licence needed --
                //     the arithmetic here is the COMPILER'S, not a user kernel's
                //     (the `foldKernelBuiltinOp` situation). The static schedule
                //     is right because every `__mi` costs exactly k*n.
                //     Threading `__mt` instead WOULD reassociate; it is not done.
                //
                // BLADE_IVDEP on the `__mj` loop is a TRUE assertion, not the
                // decorative kind: `__mcrow` points into `%s`, freshly allocated
                // immediately above and therefore a distinct pool from both
                // operands, so there is no loop-carried dependence across `__mj`
                // at all. (The gram arms get no ivdep -- their inner loop is a
                // reduction. See the note there.)
                //
                // BUILD KNOB: a serial-emission build swaps the macro for a
                // block-comment marker. `BLADE_IVDEP` on the `__mj` loop below
                // is UNTOUCHED -- it is a vectorization assertion, not a thread
                // construct, and the knob is about teams. See
                // `ompThreadEmissionEnabled`.
                let itjLoop () =
                    intrinsicRowLoop varName false [ mExtent; kExtent; nExtent ]
                     [$$"""for (size_t __mi = 0; __mi < {{mExtent}}; __mi++) {"""
                      $"    {outElemStr}* BLADE_RESTRICT __mcrow = &{varName}[__mi][0];"
                      $$"""    for (size_t __mj = 0; __mj < {{nExtent}}; __mj++) { __mcrow[__mj] = {{outElemStr}}(); }"""
                      $$"""    for (size_t __mt = 0; __mt < {{kExtent}}; __mt++) {"""
                      $"        const {outElemStr} __ma = {lName}[__mi][__mt];"
                      $"        const {(irTypeToCpp ra.ElemType)}* BLADE_RESTRICT __mbrow = &{rName}[__mt][0];"
                      "        BLADE_IVDEP"
                      $$"""        for (size_t __mj = 0; __mj < {{nExtent}}; __mj++) {"""
                      "            __mcrow[__mj] += __ma * __mbrow[__mj];"
                      "        }"
                      "    }"
                      "}" ]
                // REGISTER TILE (cpp/blade_packed_gemm.hpp): MR x NR (6 x 8, Float32
                // 6 x 16; 8 x 24 and 8 x 48 with AVX-512), the extents in the call's
                // type, K blocked by 256. Byte-identical to the loop above -- every
                // cell still starts at `T()` and adds its products in ascending t,
                // and the tile is written in vector extensions so contraction
                // follows the SAME flag -- measured bitwise under -ffp-contract=off.
                // Below the `packedGemmWorth` crossover the loop runs instead. The
                // decision is made HERE, on
                // literal extents: inferMatmul refuses operands whose extents
                // are not static (BL5200), so a non-literal one cannot reach
                // this arm today, and if one ever does it keeps the loop. The
                // thread knob rides in as the last argument (the header opens
                // its own capped team), since the macro above is not the call's.
                let threadedArg = if ompThreadEmissionEnabled () then "true" else "false"
                let tileOk = packedTileElem outElemStr && irTypeToCpp ra.ElemType = outElemStr
                let entry = $"{(packedTileLetter outElemStr)}gemm_nn"
                let sepArg = if tileMustRound () then ", true" else ""
                let (leftRows, rightRows) = (tableOf $"({lName})", tableOf $"({rName})")
                let pgemmCall =
                    $"blade_pgemm::{entry}<{mExtent}, {kExtent}, {nExtent}{sepArg}>({leftRows}, {rightRows}, {tableOf varName}, {threadedArg});"
                let lit (s: string) = match System.Int64.TryParse s with | true, v -> Some v | _ -> None
                match lit mExtent, lit kExtent, lit nExtent with
                | Some m, Some k, Some n when not tileOk ->
                    recordCodegenDecision "microkernel" varName
                        (Blade.Effects.Declined "the packed gemm kernel takes two Float64 or two Float32 operands: the i-t-j loop")
                        [ "packed gemm"; $"M={m} K={k} N={n}" ]
                    itjLoop ()
                | Some m, Some k, Some n when not (gemmTileEnabled ()) ->
                    recordCodegenDecision "microkernel" varName
                        (Blade.Effects.Declined "BLADE_GEMM_TILE=0/off: the i-t-j loop (A/B knob)")
                        [ "packed gemm"; $"M={m} K={k} N={n}" ]
                    itjLoop ()
                | Some m, Some k, Some n when packedGemmWorth m k n ->
                    (packedGemmUsedCell ()).Value <- true
                    recordCodegenDecision "microkernel" varName Blade.Effects.Applied
                        [ $"packed gemm (blade_pgemm::{entry}, {(registerTileText outElemStr)})"; $"M={m} K={k} N={n}" ]
                    [ "/* matmul: packed native kernel (blade_packed_gemm.hpp) */ " + pgemmCall ]
                | lm, lk, ln ->
                    let shape =
                        match lm, lk, ln with
                        | Some m, Some k, Some n -> $"M={m} K={k} N={n}"
                        | _ -> "non-literal extents"
                    recordCodegenDecision "microkernel" varName
                        (Blade.Effects.Declined "below the packed-gemm crossover (packedGemmWorth): the i-t-j loop wins")
                        [ "packed gemm"; shape ]
                    itjLoop ()
        Some (extentDecl @ [allocDecl] @ loop,
              [MatPool (varName, outElemStr, 2, "nullptr", None, ownedExtents)])
     | _ -> None)


and materializeEighForm (subst: SubstMap) (names: Map<IRId, string>) (varName: string) (operand: IRExpr) : (string list * MaterializedAlloc list) option =
    // eigh(S) -> (Q, LAM). Unlike other materialize*Form (ONE array), this
    // produces a TUPLE of two arrays with (for complex) DIFFERENT element
    // types; `let (Q, LAM) = m.eigh(S)` already lowers to an anonymous tuple
    // binding + two `IRTupleProj`s, which codegen emits as
    //     std::tuple<Array<double, 2>, Array<double, 1>> __tup_58 = <value>;
    //     Array<double, 2> Q   = std::get<0>(__tup_58);
    //     Array<double, 1> LAM = std::get<1>(__tup_58);
    // so the novelty is confined to producing that one `<value>`.
    //
    // Shape: declare two pools under derived names (`<var>__q`, `<var>__lam`),
    // let the shim write into them, then bind `varName` to
    // `std::make_tuple(<var>__q, <var>__lam)` (copies of the two wrappers,
    // aliasing one pool/extents table each; both returned as MatPool
    // descriptors so scope exit frees them). The shim writes into
    // pre-allocated pools because `blade_lapack` takes `lam`/`V` as OUT
    // params -- LAPACK's workspace never escapes the adapter. Q is DENSE even
    // for a packed operand: eigenvectors carry no symmetry of their own.
    //
    // Route via `LinAlgPatterns.classifyEigh`: packed hands LAPACK
    // `pool_base(S.data)` with ZERO conversion (Blade's row-major-upper packed
    // pool IS col-major-lower packed for symmetric); dense hands it the row
    // SKELETON `S.data`, copied through `Arows[i][j]`.
    let srcName = exprToCppCore subst names operand
    (match inferExprType operand with
     | ArrayElem sa ->
        let call = Blade.LinAlgPatterns.classifyEigh sa
        let shimEntry = call |> Option.bind (Blade.LinAlgPatterns.shimEntryPoint Blade.LinAlgPatterns.HostBlas)
        (match call with
         | Some c -> Blade.LinAlgPatterns.recordRoute (decisionSpan ()) varName c (shimEntry |> Option.map (fun e -> (Blade.LinAlgPatterns.HostBlas, e)))
         | None -> ())
        match call, shimEntry with
        | Some c, Some entry ->
            (lapackUsedCell ()).Value <- true
            let qElemStr = irTypeToCpp sa.ElemType
            // The eigenvalues of a symmetric/Hermitian matrix are REAL, so LAM's
            // element type is the operand's REAL counterpart -- `double` beside a
            // `std::complex<double>` Q. This mirrors `IR.CarriedType`'s IREigh
            // arm and `TypeCheck.inferEigh`'s result type; all three must agree,
            // and the shim's signature (`std::complex<double>** V, double* lam`)
            // is the fourth statement of the same fact.
            let lamElemStr =
                match sa.ElemType with
                | IRTScalar ETComplex128 -> irTypeToCpp (IRTScalar ETFloat64)
                | IRTScalar ETComplex64 -> irTypeToCpp (IRTScalar ETFloat32)
                | t -> irTypeToCpp t
            let nExtent = $"{srcName}.extents[0]"
            let qName = $"{varName}__q"
            let lamName = $"{varName}__lam"
            let qExtents = $"{qName}_extents"
            let lamExtents = $"{lamName}_extents"
            // `n` COMES FROM `.extents[0]`, AND THAT IS RIGHT FOR BOTH ROUTES --
            // measured, not assumed. A rank-2 compact pool's extents table holds
            // the LOGICAL extents, not the packed cell count: `gram(A, A)`
            // emits `G_extents[0] = A.extents[0]; G_extents[1] = A.extents[0];`
            // for its packed symmetric result. So `S.extents[0]` is `n` whether
            // S is dense or packed, and the shim derives `n(n+1)/2` itself.
            //
            // THE PACKED ROUTE IS NOT REACHABLE FROM `math.eigh` TODAY, and the
            // block is kept anyway. `MathElaborate.arrayShape` resolves a
            // declared shape one plain axis at a time, so a `SymIdx<2, n>`
            // operand is refused with BL5200 ("every axis extent must be
            // statically known") BEFORE any marker is emitted -- identically with
            // the gate on and off, so this introduces no gate-dependent
            // asymmetry. That makes packed eigh the same shape `blade_symv`
            // already has: a verified route (classifier pins + the shim's
            // invariant checks) waiting on a surface. Teaching `arrayShape`
            // compact axes is the one change that lands it.
            //
            // The operand as the shim wants it: a flat packed pool for the
            // `?spev`/`?hpev` route, the row skeleton for `?syev`/`?heev`.
            let (operandArg, routeLabel) =
                match c.Route with
                | Blade.LinAlgPatterns.RouteEighPacked ->
                    ($"nested_array_utilities::pool_base({srcName}.data)",
                     "packed upper-triangular operand, zero conversion")
                | _ ->
                    (tableOf srcName, "dense operand, symmetry asserted")
            // Both tables go through the shared companion-extents rule. `n` is
            // the runtime `.extents[0]` read argued for above, so both land on
            // the heap arm -- which is also what lets a destructured `Q` or
            // `LAM` be returned out of the body that computed the pair.
            // (a length the type fixes makes a static table: the caller of a function that
            // returns the pair frees the cells only, returnedTypeOwnsTable)
            let nDim = extentDimOfArray sa srcName 0
            let (qExtentsDecl, qOwnedExtents) = emitExtentsTable "" qExtents 2 [ nDim; nDim ]
            let (lamExtentsDecl, lamOwnedExtents) = emitExtentsTable "" lamExtents 1 [ nDim ]
            let decls =
                qExtentsDecl
                @ [ arrayAlloc { Ind = ""; Elem = qElemStr; Rank = 2; Name = qName
                                 Symm = "nullptr"; Strict = None; Extents = qExtents } ]
                @ lamExtentsDecl
                @ [ arrayAlloc { Ind = ""; Elem = lamElemStr; Rank = 1; Name = lamName
                                 Symm = "nullptr"; Strict = None; Extents = lamExtents } ]
            // BLOCK comment, not `//`: these lines are SPACE-JOINED into a
            // single-line IIFE at expression positions, where a line comment
            // would swallow the rest of the statement (the lesson math/057
            // taught the gram emitter).
            // The shim's LAPACK `info` is CAPTURED and a non-zero one panics,
            // like the lu/solve arms: `?syev`/`?heev` report a failed
            // convergence (typically a NaN/Inf operand) there, and discarding
            // it handed back whatever the driver left in Q and LAM.
            let infoName = $"{varName}__info"
            let dispatch =
                $"/* lapack dispatch: eigh(S) -> (Q, LAM), {routeLabel} */ int {infoName} = {entry}({nExtent}, {operandArg}, {lamName}.data, {tableOf qName}); if ({infoName} != 0) {{ blade_rt::panic(\"BL8008\", \"eigh(S): the LAPACK eigensolver failed (non-zero info) -- the operand holds NaN/Inf or did not converge\", {(declPanicArgs ())}); }}"
            // The binding value the existing destructuring consumes. Spelled
            // with the EXPLICIT tuple type rather than `auto` so it matches the
            // `std::tuple<Array<double, 2>, Array<double, 1>>` form a
            // tuple-returning function's result already binds as -- one shape for
            // both producers.
            let tupleLine =
                $"std::tuple<{denseType qElemStr 2}, Array<{lamElemStr}, 1>> {varName} = std::make_tuple({qName}, {lamName});"
            // BOTH POOLS ARE REGISTERED, safe via the OWNER-ID path, not
            // return-NAME matching: eigh's pools aren't named after the
            // binding (`<binding>__q`/`__lam`), so `genFuncBodyScoped`'s return
            // suppression (a whole-token match against `registeredAllocNames
            // ()`) can't see them -- what escapes is the DESTRUCTURED
            // projection (`return Q;`), naming neither pool.
            //
            // The escape ANALYSIS covers it instead: `registerAlloc` STAMPS
            // every registration with the enclosing frame's `CurrentOwner`
            // (the `let` being rendered), so both pools end up owned by the
            // `__tup_N` binding. `computeScopeEscapes` reaches that id when a
            // projection escapes (`Q`'s id is seeded from `IRTupleProj(__tup,
            // 0)`, a non-barrier view form, pulling in `__tup`'s id), and
            // `popAllocScopeFrees` spares both pools together via
            // `ownerEscapes` -- ownership is all-or-nothing per let, exactly
            // the granularity a tuple of two pools needs.
            //
            // At module level there is no live frame, so registration no-ops
            // and the pools live to program exit like any other module binding.
            Some (decls @ [dispatch; tupleLine],
                  [ MatPool (qName, qElemStr, 2, "nullptr", None, qOwnedExtents)
                    MatPool (lamName, lamElemStr, 1, "nullptr", None, lamOwnedExtents) ])
        | _ ->
            // UNREACHABLE from the surface: `TypeCheck.inferEigh` accepts an
            // operand only when `classifyEigh` gave it a route, and the node
            // itself only exists when `lapackAvailable ()` held at elaboration.
            // Reaching here means the gate flipped BETWEEN elaboration and
            // emission inside one process (a test's use-guard, say). There is no
            // native arm to fall back to -- the native math is the synthesized
            // Jacobi source the elaborator did not emit -- so refuse loudly at
            // C++ compile time rather than declaring nothing and leaving the
            // destructuring to reference an undefined name.
            Some ([ refusalErrorLine "" "Blade codegen: eigh reached emission with no LAPACK route (availability gate changed after elaboration?); the synthesized Jacobi path is chosen at elaboration time and cannot be recovered here" ], [])
     | _ -> None)


and materializeLuForm (subst: SubstMap) (names: Map<IRId, string>) (varName: string) (mExpr: IRExpr) : (string list * MaterializedAlloc list) option =
    materializeLuFormWith subst names varName mExpr None

/// `companion` = Some (factor binding id, C++ name): the plan admitted a
/// column-major companion for this factor (Optimize.LuCompanionTable, gap
/// G109); the ROUTED arm keeps `?getrf`'s scratch under that name and notes
/// it (CodeGenState.noteLuCompanion) so the admitted solves read it. The
/// native arm ignores it (its solves already read the factor in place).
and materializeLuFormWith (subst: SubstMap) (names: Map<IRId, string>) (varName: string) (mExpr: IRExpr) (companion: (IRId * string) option) : (string list * MaterializedAlloc list) option =
    // lu(A) -> (LU, piv): the partial-pivoted LU `materializeSolveForm`
    // computes, KEPT. LU is a fresh n x n dense pool holding L (unit lower,
    // multipliers below the diagonal) and U (on and above); piv is a fresh
    // n-cell Int64 pool, piv[k] = the row swapped with row k at step k
    // (0-based, LAPACK's ipiv less one). The elimination is the solve form's
    // statement for statement -- same working-copy order, same STRICT `>`
    // pivot rule, same exact-zero singularity test (BL8007) -- so
    // `lu_solve(lu(A), b)` reproduces `solve(A, b)` to the bit, and the
    // interpreter twin `luArrays` reproduces this. Routed arm: `?getrf`
    // through `blade_lapack::blade_lu_d`, which bridges the column-major
    // scratch both ways and converts the pivots; that arm agrees to ~1e-14
    // like every LAPACK route, so the differential harnesses run gate-off.
    let aName = exprToCppCore subst names mExpr
    (match inferExprType mExpr with
     | ArrayElem aa ->
        let elemStr = irTypeToCpp aa.ElemType
        // The companion's scalar: blade_lu_cm (double) / blade_lu_cm_s (float), with its _d / _s adapters.
        let precLetter = if aa.ElemType = IRTScalar ETFloat32 then "s" else "d"
        let luCmType = if precLetter = "s" then "blade_lu_cm_s" else "blade_lu_cm"
        let nExtent = $"{aName}.extents[0]"
        let nName = $"{varName}__n"
        let luName = $"{varName}__lu"
        let pivName = $"{varName}__piv"
        let infoName = $"{varName}__info"
        let luExtents = $"{luName}_extents"
        let pivExtents = $"{pivName}_extents"
        let call = Blade.LinAlgPatterns.classifyLu aa
        let shimEntry = call |> Option.bind (Blade.LinAlgPatterns.shimEntryPoint Blade.LinAlgPatterns.HostBlas)
        (match call with
         | Some c -> Blade.LinAlgPatterns.recordRoute (decisionSpan ()) varName c (shimEntry |> Option.map (fun e -> (Blade.LinAlgPatterns.HostBlas, e)))
         | None -> ())
        match shimEntry with
        | Some _ -> (lapackUsedCell ()).Value <- true
        | None -> ()
        // (a static table where the type fixes the length, as eigh's)
        let nDim = extentDimOfArray aa aName 0
        let (luExtentsDecl, luOwned) = emitExtentsTable "" luExtents 2 [ nDim; nDim ]
        let (pivExtentsDecl, pivOwned) = emitExtentsTable "" pivExtents 1 [ nDim ]
        let decls =
            luExtentsDecl
            @ [ arrayAlloc { Ind = ""; Elem = elemStr; Rank = 2; Name = luName; Symm = "nullptr"; Strict = None; Extents = luExtents } ]
            @ pivExtentsDecl
            @ [ arrayAlloc { Ind = ""; Elem = "int64_t"; Rank = 1; Name = pivName; Symm = "nullptr"; Strict = None; Extents = pivExtents } ]
        let panicLine = $"blade_rt::panic(\"BL8007\", \"lu(A): the matrix is SINGULAR -- LU factorization found an exactly-zero pivot\", {(declPanicArgs ())});"
        // The companion object is declared OUTSIDE the factor's own block so
        // it outlives it (main's top level only: the plan admits nothing else).
        let companionDecl =
            match shimEntry, companion with
            | Some _, Some (fid, cmName) ->
                noteLuCompanion fid cmName
                [ $"blade_lapack::{luCmType} {cmName}; /* lu-companion: the column-major factor kept for the solves (gap G109) */" ]
            | _ -> []
        let body =
            match shimEntry with
            | Some _ when not companionDecl.IsEmpty ->
                let cmName = snd companion.Value
                [ $"const size_t {nName} = {nExtent};"
                  $"/* lapack dispatch: lu(A) -> (LU, piv), dense square operand, column-major factor kept */ int {infoName} = blade_lapack::blade_lu_keep_{precLetter}({nName}, {tableOf aName}, {tableOf luName}, {pivName}.data, {cmName});"
                  $$"""if ({{infoName}} != 0) { {{panicLine}} }""" ]
            | Some entry ->
                [ $"const size_t {nName} = {nExtent};"
                  $"/* lapack dispatch: lu(A) -> (LU, piv), dense square operand */ int {infoName} = {entry}({nName}, {tableOf aName}, {tableOf luName}, {pivName}.data);"
                  $$"""if ({{infoName}} != 0) { {{panicLine}} }""" ]
            | None when nativeBodiesEnabled () ->
                (denseUsedCell ()).Value <- true
                [ "/* lu factor: partial-pivoted, multipliers stored below the diagonal, pivot rows in piv */"
                  $"const size_t {nName} = {fst nDim};"
                  $"blade_dense::copy_rows<{elemStr}>({nName}, {nName}, {tableOf aName}, nested_array_utilities::pool_base({luName}.data));"
                  $$"""if (!blade_dense::lu<{{elemStr}}>({{nName}}, nested_array_utilities::pool_base({{luName}}.data), {{pivName}}.data)) { {{panicLine}} }""" ]
            | None ->
                [ "/* lu factor: partial-pivoted, multipliers stored below the diagonal, pivot rows in piv */"
                  $"const size_t {nName} = {nExtent};"
                  $$"""for (size_t __si = 0; __si < {{nName}}; __si++) { for (size_t __sj = 0; __sj < {{nName}}; __sj++) { {{luName}}[__si][__sj] = {{aName}}[__si][__sj]; } }"""
                  $$"""for (size_t __sk = 0; __sk < {{nName}}; __sk++) {"""
                  "    size_t __sp = __sk;"
                  $"    {elemStr} __sbig = std::fabs({luName}[__sk][__sk]);"
                  $$"""    for (size_t __si = __sk + 1; __si < {{nName}}; __si++) {"""
                  $"        {elemStr} __sm = std::fabs({luName}[__si][__sk]);"
                  "        if (__sm > __sbig) { __sbig = __sm; __sp = __si; }"
                  "    }"
                  $$"""    if ({{luName}}[__sp][__sk] == {{elemStr}}(0)) { {{panicLine}} }"""
                  $"    {pivName}[__sk] = (int64_t)__sp;"
                  "    if (__sp != __sk) {"
                  $$"""        for (size_t __sj = 0; __sj < {{nName}}; __sj++) { {{elemStr}} __st = {{luName}}[__sk][__sj]; {{luName}}[__sk][__sj] = {{luName}}[__sp][__sj]; {{luName}}[__sp][__sj] = __st; }"""
                  "    }"
                  $$"""    for (size_t __si = __sk + 1; __si < {{nName}}; __si++) {"""
                  $"        {elemStr} __sf = {luName}[__si][__sk] / {luName}[__sk][__sk];"
                  $"        {luName}[__si][__sk] = __sf;"
                  $$"""        for (size_t __sj = __sk + 1; __sj < {{nName}}; __sj++) { {{luName}}[__si][__sj] = {{luName}}[__si][__sj] - __sf * {{luName}}[__sk][__sj]; }"""
                  "    }"
                  "}" ]
        let tupleLine =
            $"std::tuple<{denseType elemStr 2}, Array<int64_t, 1>> {varName} = std::make_tuple({luName}, {pivName});"
        Some (decls @ companionDecl @ ["{"] @ body @ ["}"; tupleLine],
              [ MatPool (luName, elemStr, 2, "nullptr", None, luOwned)
                MatPool (pivName, "int64_t", 1, "nullptr", None, pivOwned) ])
     | _ -> None)

and materializeLuSolveForm (subst: SubstMap) (names: Map<IRId, string>) (varName: string) (elemTypeStr: string) (lExpr: IRExpr) (pExpr: IRExpr) (rExpr: IRExpr) (transposed: bool) : (string list * MaterializedAlloc list) option =
    materializeLuSolveFormWith subst names varName elemTypeStr lExpr pExpr rExpr transposed None

/// `companion` = Some C++ name of the factor's column-major companion (gap
/// G109): the routed arm hands it to `?getrs` instead of rebuilding the
/// column-major factor from the row-major value (a released companion falls
/// back to that copy inside `blade_lu_solve_cm_d`).
and materializeLuSolveFormWith (subst: SubstMap) (names: Map<IRId, string>) (varName: string) (_elemTypeStr: string) (lExpr: IRExpr) (pExpr: IRExpr) (rExpr: IRExpr) (transposed: bool) (companion: string option) : (string list * MaterializedAlloc list) option =
    // lu_solve(LU, piv, b) -> x with A x = b from the stored factors: x = b,
    // ALL the pivot swaps in step order, then the multipliers (k outer, i
    // inner), then the back substitution. The swaps come first because the
    // factor is stored in LAPACK's layout: a swap at step k also moved the
    // multipliers of steps 0 .. k-1, so column k holds them in the FINAL row
    // order (gap G777: swap k and elimination step k interleaved is right only
    // when no later step swaps). Each cell still gets its updates in step
    // order, from the same operands as in the solve form, so the result is
    // bitwise `solve(A, b)`. lu_solve_t solves A^T x = b: with
    // P A = L U, A^T = U^T L^T P, so U^T y = b (forward, divide by the
    // diagonal), L^T w = y (backward, unit diagonal), x = P^T w (the swaps
    // undone in REVERSE step order). Interpreter twin: `luSolveArray`.
    // Routed arm: `?getrs` with 'N' / 'T' through `blade_lapack::blade_lu_solve_d`.
    let lName = exprToCppCore subst names lExpr
    let pName = exprToCppCore subst names pExpr
    let bName = exprToCppCore subst names rExpr
    (match inferExprType lExpr, inferExprType rExpr with
     | ArrayElem la, ArrayElem _ ->
        let outElemStr = irTypeToCpp la.ElemType
        let precLetter = if la.ElemType = IRTScalar ETFloat32 then "s" else "d"
        let nExtent = $"{lName}.extents[0]"
        let extentsName = $"{varName}_extents"
        let nName = $"{varName}__n"
        let infoName = $"{varName}__info"
        let call = Blade.LinAlgPatterns.classifyLuSolve la
        let shimEntry = call |> Option.bind (Blade.LinAlgPatterns.shimEntryPoint Blade.LinAlgPatterns.HostBlas)
        (match call with
         | Some c -> Blade.LinAlgPatterns.recordRoute (decisionSpan ()) varName c (shimEntry |> Option.map (fun e -> (Blade.LinAlgPatterns.HostBlas, e)))
         | None -> ())
        match shimEntry with
        | Some _ -> (lapackUsedCell ()).Value <- true
        | None -> ()
        // (a static table where the type fixes the length, as lu's)
        let nDim = extentDimOfArray la lName 0
        let (extentDecl, ownedExtents) = emitExtentsTable "" extentsName 1 [ nDim ]
        let allocDecl =
            denseDecl "" outElemStr 1 varName extentsName
        let modeWord = if transposed then "transposed" else "plain"
        let transArg = if transposed then 1 else 0
        let body =
            match shimEntry with
            | Some _ when companion.IsSome ->
                [ $"const size_t {nName} = {nExtent};"
                  $"/* lapack dispatch: lu_solve(LU, piv, b) -> x, {modeWord}, reads the column-major companion */ int {infoName} = blade_lapack::blade_lu_solve_cm_{precLetter}({nName}, {companion.Value}, {tableOf lName}, {pName}.data, {bName}.data, {varName}.data, {transArg});"
                  $$"""if ({{infoName}} != 0) { blade_rt::panic("BL8007", "lu_solve: the stored factorization is invalid", {{declPanicArgs ()}}); }""" ]
            | Some entry ->
                [ $"const size_t {nName} = {nExtent};"
                  $"/* lapack dispatch: lu_solve(LU, piv, b) -> x, {modeWord} */ int {infoName} = {entry}({nName}, {tableOf lName}, {pName}.data, {bName}.data, {varName}.data, {transArg});"
                  $$"""if ({{infoName}} != 0) { blade_rt::panic("BL8007", "lu_solve: the stored factorization is invalid", {{declPanicArgs ()}}); }""" ]
            | None when nativeBodiesEnabled () ->
                (denseUsedCell ()).Value <- true
                let entry = if transposed then "lu_solve_t" else "lu_solve"
                [ $"/* {entry} from the stored factors, {modeWord} */"
                  $"blade_dense::{entry}<{outElemStr}>({fst nDim}, {tableOf lName}, {pName}.data, {bName}.data, {varName}.data);" ]
            | None when not transposed ->
                [ "/* lu solve: pivots, then L (unit lower), then U */"
                  $"const size_t {nName} = {nExtent};"
                  $$"""for (size_t __si = 0; __si < {{nName}}; __si++) { {{varName}}[__si] = {{bName}}[__si]; }"""
                  $$"""for (size_t __sk = 0; __sk < {{nName}}; __sk++) {"""
                  $"    size_t __sp = (size_t){pName}[__sk];"
                  $$"""    if (__sp != __sk) { {{outElemStr}} __sxt = {{varName}}[__sk]; {{varName}}[__sk] = {{varName}}[__sp]; {{varName}}[__sp] = __sxt; }"""
                  "}"
                  $$"""for (size_t __sk = 0; __sk < {{nName}}; __sk++) {"""
                  $$"""    for (size_t __si = __sk + 1; __si < {{nName}}; __si++) { {{varName}}[__si] = {{varName}}[__si] - {{lName}}[__si][__sk] * {{varName}}[__sk]; }"""
                  "}"
                  $$"""for (size_t __skk = {{nName}}; __skk > 0; __skk--) {"""
                  "    size_t __sk = __skk - 1;"
                  $"    {outElemStr} __ss = {varName}[__sk];"
                  $$"""    for (size_t __sj = __sk + 1; __sj < {{nName}}; __sj++) { __ss = __ss - {{lName}}[__sk][__sj] * {{varName}}[__sj]; }"""
                  $"    {varName}[__sk] = __ss / {lName}[__sk][__sk];"
                  "}" ]
            | None ->
                [ "/* lu solve transposed: U^T (forward), L^T (backward), then the pivots undone */"
                  $"const size_t {nName} = {nExtent};"
                  $$"""for (size_t __sk = 0; __sk < {{nName}}; __sk++) {"""
                  $"    {outElemStr} __ss = {bName}[__sk];"
                  $$"""    for (size_t __sj = 0; __sj < __sk; __sj++) { __ss = __ss - {{lName}}[__sj][__sk] * {{varName}}[__sj]; }"""
                  $"    {varName}[__sk] = __ss / {lName}[__sk][__sk];"
                  "}"
                  $$"""for (size_t __skk = {{nName}}; __skk > 0; __skk--) {"""
                  "    size_t __sk = __skk - 1;"
                  $"    {outElemStr} __ss = {varName}[__sk];"
                  $$"""    for (size_t __sj = __sk + 1; __sj < {{nName}}; __sj++) { __ss = __ss - {{lName}}[__sj][__sk] * {{varName}}[__sj]; }"""
                  $"    {varName}[__sk] = __ss;"
                  "}"
                  $$"""for (size_t __skk = {{nName}}; __skk > 0; __skk--) {"""
                  "    size_t __sk = __skk - 1;"
                  $"    size_t __sp = (size_t){pName}[__sk];"
                  $$"""    if (__sp != __sk) { {{outElemStr}} __sxt = {{varName}}[__sk]; {{varName}}[__sk] = {{varName}}[__sp]; {{varName}}[__sp] = __sxt; }"""
                  "}" ]
        Some (extentDecl @ [allocDecl; "{"] @ body @ ["}"],
              [MatPool (varName, outElemStr, 1, "nullptr", None, ownedExtents)])
     | _ -> None)

and materializeSolveForm (subst: SubstMap) (names: Map<IRId, string>) (varName: string) (_elemTypeStr: string) (mExpr: IRExpr) (rExpr: IRExpr) : (string list * MaterializedAlloc list) option =
    // solve(A, b) -> x with A.x = b, by partial-pivoted LU. A : n x n dense,
    // b : n dense, x : a fresh dense rank-1 pool of n cells.
    //
    // TWO ARMS, AND BOTH ARE REAL -- the structural difference from
    // `materializeEighForm`, where the un-dispatched case is a `#error` because
    // the native math lives in source the elaborator declined to synthesize.
    // Here the native math is emitted RIGHT HERE, so `shimEntry = None` is the
    // ordinary path (and the default one, the gate being off by default).
    //
    // BYTE-IDENTITY, and what it is a claim about. The native arm below is the
    // operation-for-operation twin of `Interp/ArrayOps.solveArray`: same
    // row-major working copy, same pivot rule, same swap, same in-elimination
    // update of the right-hand side, same descending back-substitution, and
    // every arithmetic step written as an explicit `a - b * c` rather than a
    // compound assignment, so no step can be reassociated by rewriting. Those
    // two are what `blade test interp math` byte-compares. THE LAPACK ARM IS
    // NOT PART OF THAT CLAIM: `?gesv` is blocked and applies its pivots in a
    // different order, so it agrees to ~1e-14 and not to the ULP -- the same
    // standing policy every BLAS route has, and the reason the differential
    // harnesses run gate-off.
    //
    // THE PIVOT RULE, pinned in words because it is the one place two correct
    // implementations can silently disagree: scan column k from row k
    // downward, keep the FIRST row attaining the maximum |value| -- a STRICT
    // `>` comparison, so a later equal magnitude never displaces an earlier
    // one. LAPACK's `idamax` uses the same strict-greater tie-break, which is
    // why the two arms agree on WHICH matrix they factorize even though they
    // do not agree bitwise on the result.
    //
    // SINGULARITY is an EXACT `== 0.0` test on the chosen pivot, never an
    // epsilon. An epsilon would be a second tunable that the interpreter and
    // the C++ arm would have to keep numerically identical across a
    // difference-of-two-roundings, which is exactly the class of disagreement
    // this design removes. Exact zero is decidable identically everywhere, and
    // a nearly-singular matrix is the user's numerical problem, not a
    // compile-time one.
    let aName = exprToCppCore subst names mExpr
    let bName = exprToCppCore subst names rExpr
    let aTy = inferExprType mExpr
    let bTy = inferExprType rExpr
    (match aTy, bTy with
     | ArrayElem aa, ArrayElem ba ->
        let outElemStr = irTypeToCpp aa.ElemType
        let nExtent = $"{aName}.extents[0]"
        let extentsName = $"{varName}_extents"
        // Derived names, the `materializeEighForm` convention: everything this
        // form introduces at statement level is prefixed by the binding, so two
        // solves in one scope cannot collide. The loop-body temporaries below
        // need no prefix -- each is scoped to its own `for` body.
        let nName = $"{varName}__n"
        let luName = $"{varName}__lu"
        let infoName = $"{varName}__info"
        let call = Blade.LinAlgPatterns.classifySolve aa ba
        // HostBlas asked DIRECTLY, not through `resolveNodeRoute`: the CudaBlas
        // policy row for Solve is `Native` (cuSOLVER is a separate library), so
        // the chain would resolve to HostBlas anyway -- the same shortcut
        // `materializeEighForm` takes, and for the same recorded reason.
        let shimEntry = call |> Option.bind (Blade.LinAlgPatterns.shimEntryPoint Blade.LinAlgPatterns.HostBlas)
        (match call with
         | Some c -> Blade.LinAlgPatterns.recordRoute (decisionSpan ()) varName c (shimEntry |> Option.map (fun e -> (Blade.LinAlgPatterns.HostBlas, e)))
         | None -> ())
        match shimEntry with
        | Some _ -> (lapackUsedCell ()).Value <- true
        | None -> ()
        // Shared companion-extents rule: a static table where the type fixes the
        // length, as lu's; else a heap table, and `solve`'s answer survives
        // leaving the frame.
        let nDim = extentDimOfArray aa aName 0
        let (extentDecl, ownedExtents) = emitExtentsTable "" extentsName 1 [ nDim ]
        let allocDecl =
            denseDecl "" outElemStr 1 varName extentsName
        // BLOCK comments only, never `//`: these lines are SPACE-JOINED into a
        // single-line IIFE at expression positions, where a line comment would
        // swallow the rest of the statement (the lesson math/057 taught the
        // gram emitter).
        let panicLine (ind: string) =
            $"{ind}blade_rt::panic(\"BL8007\", \"{solveSingularMessage}\", {(declPanicArgs ())});"
        let luCell (i: string) (j: string) = $"{luName}[{i} * {nName} + {j}]"
        let body =
            match shimEntry with
            | Some entry ->
                // A is handed over as its ROW SKELETON and b as its flat pool,
                // exactly the subscripts Blade's own loops use, so a staged or
                // sliced operand contributes the identical values. The shim
                // owns the column-major bridge and the destroy-on-exit copies;
                // `info` comes back for THIS site to judge, keeping the panic
                // message in one place shared with the native arm rather than
                // duplicating it inside a header that has no runtime include.
                [ $"const size_t {nName} = {nExtent};"
                  $"/* lapack dispatch: solve(A, b) -> x, dense square operand, single right-hand side */ int {infoName} = {entry}({nName}, {tableOf aName}, {bName}.data, {varName}.data);"
                  $$"""if ({{infoName}} != 0) { {{(panicLine "")}} }""" ]
            | None when nativeBodiesEnabled () ->
                (denseUsedCell ()).Value <- true
                let call =
                    match System.Int64.TryParse ((fst nDim).TrimEnd([| 'U'; 'L' |])) with
                    | true, n when snd nDim && n <= 8L -> $"blade_dense::fixed::solve<{n}, {outElemStr}>("
                    | _ -> $"blade_dense::solve<{outElemStr}>({fst nDim}, "
                [ $$"""if (!{{call}}{{tableOf aName}}, {{bName}}.data, {{varName}}.data)) { {{(panicLine "")}} }""" ]
            | None ->
                [ $"const size_t {nName} = {nExtent};"
                  // The working copy. LU overwrites it, so A itself is never
                  // touched -- `solve(A, b)` twice over the same A is the same
                  // answer twice, which a factor-in-place would quietly break.
                  //
                  // SMALL SYSTEMS DO NOT TOUCH THE HEAP. The allocation, not the
                  // arithmetic, is what a small solve costs: measured on the
                  // prototype (src/microkernels/small_solve.c) the malloc/free
                  // pair is a FLAT 56-59 ns at every n, which is 73-85% of the
                  // entire gap between this emission and a fully specialized
                  // fixed-size kernel -- 13.3x of the 13.3x at n=2, and still
                  // three quarters of it at n=8. A 8x8 stack buffer captures
                  // that without any new codegen machinery, without specializing
                  // on n, and WITHOUT CHANGING THE ARITHMETIC: the same
                  // operations in the same order on the same storage layout, so
                  // this is bitwise identical (955/955 in the prototype) and
                  // needs no licence. Above the threshold the vector path is
                  // unchanged; `resize` on a default-constructed vector is the
                  // only allocation, and it never runs for small n.
                  $"{outElemStr} {luName}__stk[64];"
                  $"std::vector<{outElemStr}> {luName}__heap;"
                  $"{outElemStr}* {luName};"
                  $"if ({nName} <= 8) {{ {luName} = {luName}__stk; }} else {{ {luName}__heap.resize({nName} * {nName}); {luName} = {luName}__heap.data(); }}"
                  $$"""for (size_t __si = 0; __si < {{nName}}; __si++) {"""
                  $$"""    for (size_t __sj = 0; __sj < {{nName}}; __sj++) { {{(luCell "__si" "__sj")}} = {{aName}}[__si][__sj]; }"""
                  // x starts life as b and is transformed in place: the forward
                  // substitution is FUSED INTO the elimination (each multiplier
                  // is applied to the right-hand side the moment it is formed),
                  // so there is no separate L-solve pass and no permutation
                  // vector to replay. `solveArray` does exactly this.
                  $"    {varName}[__si] = {bName}[__si];"
                  "}"
                  $$"""for (size_t __sk = 0; __sk < {{nName}}; __sk++) {"""
                  "    size_t __sp = __sk;"
                  $"""    {outElemStr} __sbig = std::fabs({(luCell "__sk" "__sk")});"""
                  $$"""    for (size_t __si = __sk + 1; __si < {{nName}}; __si++) {"""
                  $"""        {outElemStr} __sm = std::fabs({(luCell "__si" "__sk")});"""
                  // STRICT `>`: first maximal magnitude wins. See the pivot-rule
                  // note above -- this single character is the tie-break.
                  "        if (__sm > __sbig) { __sbig = __sm; __sp = __si; }"
                  "    }"
                  $$"""    if ({{(luCell "__sp" "__sk")}} == {{outElemStr}}(0)) { {{(panicLine "")}} }"""
                  "    if (__sp != __sk) {"
                  $$"""        for (size_t __sj = 0; __sj < {{nName}}; __sj++) {"""
                  $"""            {outElemStr} __st = {(luCell "__sk" "__sj")};"""
                  $"""            {(luCell "__sk" "__sj")} = {(luCell "__sp" "__sj")};"""
                  $"""            {(luCell "__sp" "__sj")} = __st;"""
                  "        }"
                  $"        {outElemStr} __sxt = {varName}[__sk]; {varName}[__sk] = {varName}[__sp]; {varName}[__sp] = __sxt;"
                  "    }"
                  $$"""    for (size_t __si = __sk + 1; __si < {{nName}}; __si++) {"""
                  $"""        {outElemStr} __sf = {(luCell "__si" "__sk")} / {(luCell "__sk" "__sk")};"""
                  $"""        {(luCell "__si" "__sk")} = __sf;"""
                  $$"""        for (size_t __sj = __sk + 1; __sj < {{nName}}; __sj++) {"""
                  // Written `a = a - f * b`, never `a -= f * b`: identical in
                  // C++, but the explicit form is the one the interpreter twin
                  // reads as a single subtract-of-a-product, so the two texts
                  // can be diffed against each other by eye.
                  $"""            {(luCell "__si" "__sj")} = {(luCell "__si" "__sj")} - __sf * {(luCell "__sk" "__sj")};"""
                  "        }"
                  $"        {varName}[__si] = {varName}[__si] - __sf * {varName}[__sk];"
                  "    }"
                  "}"
                  // Back substitution, k descending. Counted DOWN through an
                  // unsigned `__skk` from n to 1 rather than `for (size_t k = n
                  // - 1; k >= 0; k--)`, which never terminates on an unsigned
                  // index -- and would read as correct.
                  $$"""for (size_t __skk = {{nName}}; __skk > 0; __skk--) {"""
                  "    size_t __sk = __skk - 1;"
                  $"    {outElemStr} __ss = {varName}[__sk];"
                  $$"""    for (size_t __sj = __sk + 1; __sj < {{nName}}; __sj++) { __ss = __ss - {{(luCell "__sk" "__sj")}} * {{varName}}[__sj]; }"""
                  $"""    {varName}[__sk] = __ss / {(luCell "__sk" "__sk")};"""
                  "}" ]
        // Everything the form introduces beyond `varName` itself is wrapped in
        // one block so a second solve in the same scope re-declares nothing.
        // `varName` and its extents table stay OUTSIDE it -- they are the value.
        Some (extentDecl @ [allocDecl; "{"] @ body @ ["}"],
              [MatPool (varName, outElemStr, 1, "nullptr", None, ownedExtents)])
     | _ -> None)

