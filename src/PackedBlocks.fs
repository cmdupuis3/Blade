/// A COMPOUND ARRAY WHOSE KEPT CELLS ARE PACKED BLOCKS (decision G1095):
/// `compound(q, g)` over `Array<T like I, SymIdx<2, J>>`, `g` a mask over I. The checker sees the group;
/// every lane sees one plain axis over the block's stored cells. The rewrite stands between them, right
/// after lowering: a read `B(i, b, c)` becomes the read of the stored cell that holds it, a cell-by-cell
/// map walks the stored cells, and any other use of such an array is refused here (BL6002), so no
/// later pass meets a packed group behind a mask.
module Blade.PackedBlocks

open Blade.Types
open Blade.IR

let private isPacked (at: IRArrayType) =
    match at.IndexTypes with
    | { IxKind = IxKCompound } :: trailing -> trailing |> List.exists (fun ix -> ix.Symmetry <> SymNone)
    | _ -> false

let private packedOf (e: IRExpr) : IRArrayType option =
    match typeOf e with
    | ArrayElem at when isPacked at -> Some at
    | _ -> None

let private flatIndex (ix: IRIndexType) : IRIndexType =
    match (if ix.Symmetry = SymNone then None else blockGroup ix) with
    | Some (_, cells) -> { ix with Rank = 1; Symmetry = SymNone; Tag = None; Extent = IRLit (IRLitInt cells) }
    | None -> ix

let private flatArray (at: IRArrayType) = if isPacked at then { at with IndexTypes = at.IndexTypes |> List.map flatIndex } else at

let rec private flatType (t: IRType) : IRType =
    match t with
    | IRTScalar _ | IRTUnit | IRTNat _ | IRTNamed _ | IRTInfer _ | IRTGroupKeys _ -> t
    | IRTTuple ts -> IRTTuple (ts |> List.map flatType)
    | IRTLoop l -> IRTLoop { l with ArrayTypes = l.ArrayTypes |> List.map flatType; KernelType = l.KernelType |> Option.map flatType }
    | IRTComputation t -> IRTComputation (flatType t)
    | IRTPoly (t, v) -> IRTPoly (flatType t, v)
    | IRTUnitAnnotated (t, u) -> IRTUnitAnnotated (flatType t, u)
    | IRTIdxTagged (t, tag) -> IRTIdxTagged (flatType t, tag)
    | IRTDist (order, t, axes) -> IRTDist (order, flatType t, axes)
    | IRTArrow (slots, r, identity) ->
        let packed = match slots with SIdx { IxKind = IxKCompound } :: _ -> true | _ -> false
        IRTArrow (slots |> List.map (function
                      | SIdx ix when packed -> SIdx (flatIndex ix)
                      | SVal t -> SVal (flatType t)
                      | slot -> slot), flatType r, identity)

let private refuse (what: string) : 'a =
    Blade.Failure.refuse
        (Blade.Diagnostics.mkError "BL6002" Blade.Diagnostics.PhIRValidate Blade.Ast.noSpan
            $"{what} is not built for a `compound` array whose kept cells are packed symmetric blocks: read its cells with every coordinate, `B(i, b, c)`, map it cell by cell, or store the blocks dense first, `compound(decompact(q, d), mask)`")

/// `b` and `c` as the position of the stored cell, and how the cell is read there: as it is, or by its sign.
let private storedCell (builder: IRBuilder) (ix: IRIndexType) (b: IRExpr) (c: IRExpr) : IRExpr * (IRExpr -> IRType -> IRExpr) =
    let int (n: int64) = IRLit (IRLitInt n)
    let op o l r = IRBinOp (IRElementwise, o, l, r, SrcLoc Blade.Ast.noSpan)
    let n, _ = (blockGroup ix).Value
    let ordered = op IRLe b c
    let lo, hi = IRIf (ordered, b, c), IRIf (ordered, c, b)
    // row `lo` starts behind the rows before it, each one cell shorter than the last
    let width = if ix.Symmetry = SymAntisymmetric then n - 1L else n
    let first = if ix.Symmetry = SymAntisymmetric then 1L else 0L
    let start = op IRSub (op IRMul lo (int width)) (op IRDiv (op IRMul lo (op IRSub lo (int 1L))) (int 2L))
    let at = op IRAdd start (op IRSub (op IRSub hi lo) (int first))
    if ix.Symmetry = SymAntisymmetric then
        // (the diagonal is zero and has no cell: the first one stands in, and the key is still looked up)
        IRIf (op IREq b c, int 0L, at),
        fun cell ty ->
            let id = builder.FreshId()
            let v = IRVar (id, ty)
            IRLet (id, cell, IRIf (op IREq b c, IRZero ty, IRIf (op IRLt b c, v, IRUnaryOp (IRNeg, v))))
    else at, fun cell _ -> cell

/// The read at every coordinate, on the flat array: the last coordinates are the trailing axes', two for a group.
let private flatRead (builder: IRBuilder) (at: IRArrayType) (array: IRExpr) (indices: IRExpr list) (identity: ArrayIdentity option) : IRExpr =
    let trailing = at.IndexTypes.Tail
    let wanted = trailing |> List.sumBy _.Rank
    let key = indices.Length - wanted
    if key <> 1 && key <> at.IndexTypes.Head.Rank then refuse "a read of a whole block"
    let lets = ResizeArray<IRId * IRExpr>()
    // WALKER: rule -- a coordinate that is no name, literal or key tuple; default = a let holds it whole, safe because nothing in it is skipped or read twice
    let rec named (e: IRExpr) =
        match e with
        | IRVar _ | IRLit _ -> e
        // (the key of a mask over several axes)
        | IRTuple es -> IRTuple (es |> List.map named)
        | _ ->
            let id = builder.FreshId()
            lets.Add (id, e)
            IRVar (id, typeOf e)
    let indices = indices |> List.map named
    let rec cells (axes: IRIndexType list) (coordinates: IRExpr list) =
        match axes, coordinates with
        | ix :: axes, b :: c :: rest when ix.Rank = 2 ->
            let at, read = storedCell builder ix b c
            let ats, reads = cells axes rest
            at :: ats, read :: reads
        | _ :: axes, i :: rest -> (let ats, reads = cells axes rest in i :: ats, reads)
        | _ -> [], []
    let positions, reads = cells trailing (List.skip key indices)
    // (a key of several coordinates is one tuple, as at every keyed read)
    let lead = match List.take key indices with [ one ] -> [ one ] | several -> [ IRTuple several ]
    let cell = IRIndex (array, lead @ positions, identity)
    let read = reads |> List.fold (fun cell read -> read cell at.ElemType) cell
    Seq.foldBack (fun (id, e) body -> IRLet (id, e, body)) lets read

/// A map that hands its kernel the cells of such arrays one by one, of one shape and in one order.
let private flatMap (info: ApplyInfo) : ApplyInfo =
    let shapes = info.ArrayTypes |> List.map (fun at -> isPacked at, at.IndexTypes |> List.map (fun ix -> ix.Rank, ix.Symmetry))
    let sameOut =
        match info.OutputType with
        | ArrayElem at -> isPacked at && (at.IndexTypes |> List.map (fun ix -> ix.Rank, ix.Symmetry)) = snd shapes.Head
        | _ -> false
    let cellwise =
        shapes |> List.forall (fun s -> s = shapes.Head) && sameOut
        && (info.ArrayTypes.Length = 1 || info.IsCoIteration || not info.SharedIndexTypes.IsEmpty)
        && info.KernelInputRanks |> List.forall ((=) 0) && info.KernelOutputRank = 0 && not info.HasReynolds
    if not cellwise then refuse "a map that is not cell by cell over arrays of one mask"
    let arrays = info.ArrayTypes |> List.map flatArray
    let axes = arrays.Head.IndexTypes.Length
    let shared = if info.SharedIndexTypes.IsEmpty then [] else info.SharedIndexTypes |> List.map flatIndex
    { info with
        ArrayTypes = arrays; OutputType = flatType info.OutputType; SharedIndexTypes = shared
        SDimsPerArray = arrays |> List.map (fun _ -> axes)
        TriangularLevels = info.TriangularLevels |> List.truncate axes |> List.map (fun _ -> false)
        Loop =
            match info.Loop with
            | IRMethodFor mf ->
                IRMethodFor { mf with
                                ArrayTypes = mf.ArrayTypes |> List.map flatArray
                                SharedIndexTypes = mf.SharedIndexTypes |> List.map flatIndex
                                SDimsPerArray = mf.SDimsPerArray |> List.map (fun _ -> axes)
                                TotalSDims = axes * (if mf.SharedIndexTypes.IsEmpty then arrays.Length else 1) }
            | loop -> loop }

/// The uses of such an array this rewrite has a rule for; any other is refused, so nothing meets a packed group
/// behind a mask. A node that uses none is rebuilt from its rewritten children.
let rec private rewrite (builder: IRBuilder) (e: IRExpr) : IRExpr =
    // TAILCALLS-OFF: grows with the depth of the IR expression; guarded by StackGuard (no span in IR: the driver reports the declaration).
    StackGuard.check "IR traversal" Blade.Ast.noSpan
    let self = rewrite builder
    let below (n: IRExpr) = match n with ExprShape ([], _) -> n | ExprShape (children, rebuild) -> rebuild (children |> List.map self)
    let holdsPacked = match e with ExprShape (children, _) -> children |> List.exists (packedOf >> Option.isSome)
    match e with
    | IRAssign (IRIndex (array, _, _), _) when (packedOf array).IsSome -> refuse "a write of one cell"
    | IRIndex (array, indices, identity) when (packedOf array).IsSome ->
        flatRead builder (packedOf array).Value (self array) (indices |> List.map self) identity
    | IRExtent (array, dim) when dim > 0 && (packedOf array).IsSome ->
        (match (packedOf array).Value.IndexTypes |> List.tryItem dim with
         | Some ix -> (match ix.Extent with IRLit (IRLitInt _) as n -> n | _ -> below e)
         | None -> below e)
    | IRApplyCombinator info when info.ArrayTypes |> List.exists isPacked ->
        // (the loop object names the arrays again: rewritten in both places)
        below (IRApplyCombinator (flatMap info))
    | IRVar (id, t) -> IRVar (id, flatType t)
    | IRParam (name, i, t) -> IRParam (name, i, flatType t)
    | IRZero t -> IRZero (flatType t)
    | IRFiltered (source, selector, t) ->
        (match e with
         | ExprShape (_, _) when holdsPacked -> refuse "a second mask over it"
         | _ -> IRFiltered (self source, self selector, flatType t))
    | IRAppAt (f, args, t, loc) -> IRAppAt (self f, args |> List.map self, flatType t, loc)
    | IRApplyCombinator info when holdsPacked || info.OutputType <> flatType info.OutputType -> refuse "this map"
    | IRLet _ | IRTuple _ | IRTupleProj _ | IRIf _ | IRMatch _ | IRCompute _ | IRExtent _ | IRMethodFor _ | IRPure _ -> below e
    | _ when holdsPacked -> refuse "this use"
    | _ -> below e

/// Does any type of the program put a packed group behind a mask?
let private concerns (modules: IRModule list) : bool =
    let packed (t: IRType) = flatType t <> t
    modules |> List.exists (fun m ->
        m.Bindings |> List.exists (fun b -> packed b.Type)
        || m.Functions |> List.exists (fun f -> packed f.RetType || f.Params |> List.exists (fun p -> packed p.Type))
        || (m.Functions |> List.map _.Body) @ (m.Bindings |> List.map _.Value)
           |> List.exists (existsIRExpr (function
                | IRVar (_, t) | IRFiltered (_, _, t) | IRAppAt (_, _, t, _) -> packed t
                | _ -> false)))

let rewriteModules (builder: IRBuilder) (modules: IRModule list) : IRModule list =
    if not (concerns modules) then modules else
    let at (names: string list) (f: unit -> 'r) : 'r =
        try f ()
        with Blade.Diagnostics.BladeDiagnosticException d when d.Code = "BL6002" && d.Span.StartLine <= 0 ->
            match names |> List.tryPick (fun n -> let s = declSpanOf n in if s.StartLine > 0 then Some s else None) with
            | Some span -> Blade.Failure.refuse { d with Span = span }
            | None -> Blade.Failure.refuse d
    modules |> List.map (fun m ->
        let nameOf id = m.Bindings |> List.filter (fun b -> b.Id = id) |> List.map _.Name
        { m with
            Types =
                m.Types |> List.map (function
                    | IRTDStruct (name, fields) when fields |> List.exists (fun (_, t) -> flatType t <> t) -> at [ name ] (fun () -> refuse "a struct field")
                    | IRTDAlias (name, t) -> IRTDAlias (name, flatType t)
                    | t -> t)
            Bindings = m.Bindings |> List.map (fun b -> at [ b.Name ] (fun () -> { b with Type = flatType b.Type; Value = rewrite builder b.Value }))
            Functions =
                m.Functions |> List.map (fun f ->
                    at [ f.Name; f.SourceName ] (fun () ->
                        { f with
                            Params = f.Params |> List.map (fun p -> { p with Type = flatType p.Type })
                            RetType = flatType f.RetType
                            Captures = f.Captures |> List.map (fun c -> { c with Type = flatType c.Type })
                            Body = rewrite builder f.Body }))
            CompoundInits =
                m.CompoundInits |> Map.map (fun id (dense, mask) ->
                    at (nameOf id) (fun () ->
                        if (packedOf dense).IsSome then refuse "a second mask over it"
                        rewrite builder dense, rewrite builder mask))
            SparseInits = m.SparseInits |> Map.map (fun id values -> at (nameOf id) (fun () -> rewrite builder values)) })
