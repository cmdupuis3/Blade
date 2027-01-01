// The row destination, rule row-dest, and its side table.
module Blade.OptimizeRowDest

open Blade.Types
open Blade.Ast
open Blade.IR
open Blade.OptimizeGates
open Blade.OptimizeAnalysis
open Blade.OptimizePlans
open Blade.OptimizeHotRow

// ===========================================================================
// ROW DESTINATION (BLADE_ROW_DEST, plan rule `row-dest v1`, gap G520). The
// recursive-array desugar writes a row through the step's own result:
//
//   for n in lo..N {
//     let s = step(BUF(n - 1), ..) in           -- a fresh pool, filled
//     for k in 0..E { BUF[n, k] <- s(k) }       -- copied, then freed
//   }
//
// Slice-write fusion removes both when the step is pointwise. A step that
// GATHERS (`prev(p - 1)`, a halo, a threaded map of tiles) is not, and kept an
// allocation, a copy and a free a step; so did one that ends in `stack(a, b, ..)`,
// the state of a multistep scheme. Admitted here, the step's final map or stack
// writes row n itself: the callee takes one more argument, the row, and its
// returned array is that storage; the copy loop and the free are not emitted.
//
// WHY IT CHANGES NO VALUE. The step's final map writes cells while it still
// reads its operands, so row n must be none of them. The trajectory is a fresh
// buffer of the caller's body, so the callee reaches it through an ARGUMENT
// only; every argument that may name the buffer is proved to be a row
// `n - c`, 1 <= c (c < R for a ring of R rows, whose slots repeat mod R), or
// the zero row its zero-history guard selects instead. The callee writes
// nothing else (the shared write analysis), so nothing it calls can keep a
// view of the row or write one. A step that fails has written part of row n,
// which nothing reads: the program ends there.
//
// A callee named ONCE in the program, by this call, takes the row as one more
// parameter of its own. One named elsewhere too keeps its signature and its body,
// and this call goes to a SECOND BODY of it, `__into_<f>`, which the assembly
// makes from the emitted one (CodeGenSmallStorage, gap G686): the other callers,
// and a use of `f` as a value, see no change. The C++ lane only (the interpreter and the LLVM lane run the
// copy). The time loop's emitter (CodeGenBinding.genForRangeBinding) takes the
// plan; any other rendering of the call passes no row, and the callee then
// allocates as before.
// ===========================================================================

/// BLADE_ROW_DEST=0|off keeps the step's own pool and the row copy; unset = on.
/// Read per call.
let rowDestEnabled () = gateOn Blade.Knobs.rowDest

module RowDestTable =
    let private get () = (plans ()).RowDest
    let record (p: RowDestPlan) = updatePlans (fun s -> { s with RowDest = Map.add p.SliceLet p s.RowDest })
    /// The plan that gives `f` the row parameter (none for a second body's).
    let tryCallee (f: IRId) : RowDestPlan option = get () |> Map.tryPick (fun _ p -> if p.Callee = f && not p.Second && not p.Inline then Some p else None)
    let trySlice (s: IRId) : RowDestPlan option = Map.tryFind s (get ())
    let tryCopy (w: IRId) : RowDestPlan option = get () |> Map.tryPick (fun _ p -> if p.CopyLet = w then Some p else None)

let private recordRowDest (subject: string) outcome evidence =
    Blade.Effects.Decisions.record
        { Blade.Effects.Rule = "row-dest"; Version = 1
          Span = Blade.Ast.noSpan; Subject = subject; Outcome = outcome; Evidence = evidence }

let private mentionsAny (ids: Set<IRId>) (e: IRExpr) : bool =
    existsIRExpr (fun x -> match x with IRVar (id, _) -> ids.Contains id | _ -> false) e
    || (embeddedExtentExprs e |> List.exists (existsIRExpr (fun x -> match x with IRVar (id, _) -> ids.Contains id | _ -> false)))

/// The literal extents of a dense plain array of scalar cells.
let private denseExtents (t: IRType) : (int64 list * IRType) option =
    match t with
    | ArrayElem at when not at.IsVirtual ->
        let es =
            at.IndexTypes |> List.map (fun ix ->
                match ix.Extent with
                | IRLit (IRLitInt n) when ix.IxKind = IxKPlain && ix.Symmetry = SymNone && ix.Rank = 1 -> Some n
                | _ -> None)
        (match at.ElemType with
         | IRTScalar (ETFloat64 | ETFloat32 | ETInt64 | ETInt32 | ETNat32 | ETNat64 | ETComplex128 | ETComplex64 as et) when es |> List.forall Option.isSome ->
            Some (es |> List.map Option.get, IRTScalar et)
         | _ -> None)
    | _ -> None

/// The copy nest `for k1 { for k2 { BUF[lead, k1, k2] <- s(k1, k2) } }` of the
/// whole row: (buffer, its type, the leading subscripts, the trip counts). A second
/// lead is the place of one field in a row that is a stack: `BUF[lead, q, k1, k2]`.
let private rowCopyNest (sId: IRId) (loop: IRExpr) : (IRId * IRType * IRExpr list * int64 list) option =
    // WALKER: whitelist -- the desugar's full row-copy nest, outermost loop in; default None = "not a row copy", safe because the copy is then emitted as written
    let rec go (ks: (IRId * int64) list) (e: IRExpr) =
        match e with
        | IRForRange (k, IRLit (IRLitInt 0L), IRLit (IRLitInt ext), body) -> go (ks @ [ (k, ext) ]) body
        | IRLet (_, (IRForRange _ as inner), IRLit IRLitUnit) when not ks.IsEmpty -> go ks inner
        | IRLet (_, IRAssign (IndexOfNamed (buf, bufT, subs, _), IndexOfNamed (s, _, from, _)), IRLit IRLitUnit) when s = sId && subs.Length > ks.Length ->
            let (leads, rest) = List.splitAt (subs.Length - ks.Length) subs
            let inOrder (xs: IRExpr list) =
                xs.Length = ks.Length && List.forall2 (fun x (k, _) -> match x with IRVar (v, _) -> v = k | _ -> false) xs ks
            let plain =
                match leads with
                | [ lead ] -> not (mentionsAny (Set.ofList (sId :: List.map fst ks)) lead)
                | [ lead; IRLit (IRLitInt _) ] -> not (mentionsAny (Set.ofList (sId :: List.map fst ks)) lead)
                | _ -> false
            if not ks.IsEmpty && inOrder rest && inOrder from && plain
            then Some (buf, bufT, leads, ks |> List.map snd)
            else None
        | _ -> None
    go [] loop

/// `n` or the ring slot `Int64(n) % R`: Some (None) / Some (Some R).
let private storeRing (n: IRId) (lead: IRExpr) : int64 option option =
    match lead with
    | IRVar (v, _) when v = n -> Some None
    | RecRingOfStep n r -> Some (Some r)
    | _ -> None

/// Is the subscript a row other than row n (slot n mod R)? Some guard = the
/// zero-history condition under which it is one (None: always).
let private earlierRow (n: IRId) (ring: int64 option) (idx: IRExpr) : IRExpr option option =
    let uncast (e: IRExpr) = match e with IRUnaryOp (IRCast (ETInt64, _), x) -> x | x -> x
    let lag (e: IRExpr) =
        match e with
        | IRBinOp (_, IRSub, IRVar (v, _), IRLit (IRLitInt c), _) when v = n && c >= 1L && (match ring with Some r -> c < r | None -> true) -> true
        | _ -> false
    let inner =
        match ring, idx with
        | Some r, IRBinOp (_, IRMod, x, IRLit (IRLitInt r2), _) when r2 = r -> Some (uncast x)
        | None, x -> Some (uncast x)
        | _ -> None
    match inner with
    | Some x when lag x -> Some None
    | Some (IRIf ((IRBinOp (_, IRGe, l, IRLit (IRLitInt 0L), _) as c), x, IRLit (IRLitInt 0L))) when lag (uncast x) && l = uncast x -> Some (Some c)
    | _ -> None

let planRowDest (programFuncs: IRCallable list) (foreignRefs: Set<IRId>) (modul: IRModule) : unit =
    let callables = System.Collections.Generic.Dictionary<IRId, IRCallable>()
    for f in programFuncs do callables[f.Id] <- f
    for f in modul.Functions do callables[f.Id] <- f
    let localFuncs = modul.Functions |> List.map _.Id |> Set.ofList
    let moduleIds = modul.Bindings |> List.map _.Id |> Set.ofList
    let writes = scheduleMayWriteIn programFuncs modul
    // The same question, blind to a scalar variable's new value: it is no
    // storage a view could be taken of (a running maximum the step keeps).
    let writesArrays =
        lazy (
            let noScalarSets =
                mapIRExpr (function
                    | IRAssign (IRVar (_, t), v) when (match stripUnits t with IRTScalar _ -> true | _ -> false) -> IRLet (-1, v, IRLit IRLitUnit)
                    | e -> e)
            let strip (f: IRCallable) = { f with Body = noScalarSets f.Body }
            scheduleMayWriteIn (programFuncs |> List.map strip)
                { modul with Functions = modul.Functions |> List.map strip; Bindings = modul.Bindings |> List.map (fun b -> { b with Value = noScalarSets b.Value }) })
    let timesNamed (id: IRId) =
        let mutable n = 0
        let scan (e: IRExpr) =
            iterIRExpr (fun x -> match x with IRVar (v, _) when v = id -> n <- n + 1 | _ -> ()) e
            for x in embeddedExtentExprs e do iterIRExpr (fun y -> match y with IRVar (v, _) when v = id -> n <- n + 1 | _ -> ()) x
        for c in callables.Values do
            scan c.Body
            if c.Captures |> List.exists (fun cap -> cap.Id = id) then n <- n + 1
        for b in modul.Bindings do scan b.Value
        n
    // a body's let chain down to its value
    let rec tailOf (e: IRExpr) = match e with IRLet (_, _, b) -> tailOf b | e -> e
    // One triple `let s = <step> in let w = <row copy> in rest`: the step is a call of a function of this module
    // (Choice1Of2) or a map computed in the loop itself (Choice2Of2).
    let planStep (subject: string) (caller: IRId) (outer: Set<IRId>) (scope: Map<IRId, IRExpr>) (nId: IRId)
                 (sId: IRId) (call: IRExpr) (wId: IRId) (rest: IRExpr) (step: Choice<IRId * IRExpr list * IRType, ApplyInfo>)
                 (buf: IRId, bufT: IRType, leads: IRExpr list, cells: int64 list) : unit =
        // every name in scope that may hold the buffer or a view of it
        let aliases =
            let rec grow (s: Set<IRId>) =
                let s' = scope |> Map.fold (fun (acc: Set<IRId>) x v -> if not (acc.Contains x) && mentionsAny acc v then Set.add x acc else acc) s
                if s' = s then s else grow s'
            grow (Set.singleton buf)
        let scalar (t: IRType) = match stripUnits t with IRTScalar _ | IRTIdxTagged _ -> true | _ -> false
        let known (e: IRExpr) =
            not (existsIRExpr (fun x -> match x with IRVar (id, _) -> not (scope.ContainsKey id || outer.Contains id || moduleIds.Contains id || callables.ContainsKey id || id = nId) | _ -> false) e)
        let hostKernel (k: IRExpr) =
            match k with
            | IRVar (k, _) -> (match callables.TryGetValue k with | true, c -> not c.IsCudaKernel && not c.IsMpiParallel | _ -> false)
            | _ -> false
        let rowIs (t: IRType) =
            match denseExtents bufT, denseExtents t with
            | Some (all, e1), Some (r, e2) -> all.Length = leads.Length + cells.Length && List.skip leads.Length all = cells && r = cells && e1 = e2
            | _ -> false
        let verdict =
            admission {
                let! ring =
                    match storeRing nId leads.Head with
                    | Some r -> Ok r
                    | None -> Error "the row written is not the time loop's own row"
                // (a guarded recursion starts from a buffer of zeros)
                do! require (match Map.tryFind buf scope with Some (IRUninit _ | IRCompute (IRApplyCombinator _)) -> true | _ -> false) "the trajectory is not a fresh buffer of this body"
                do! require (match step with
                             | Choice1Of2 (fid, _, retT) -> rowIs retT && rowIs callables[fid].RetType
                             | Choice2Of2 info -> rowIs info.OutputType) "the step's result is not a dense array of the row's own literal extents and cell type"
                do! require (match step with
                             | Choice1Of2 _ -> not (mentionsAny (Set.singleton sId) rest)
                             // a map of the loop may be read again in this step: its name then stands for the row,
                             // which nothing writes before the next one. It may not be written or given on.
                             | Choice2Of2 _ ->
                                not (existsIRExpr (function
                                        | IRAssign (IndexOfNamed (t, _, _, _), v) -> t = sId || not (scalar (typeOf v))
                                        | IRAssign (IRVar (_, t), _) -> not (scalar t)
                                        | IRAssign _ -> true
                                        | _ -> false) rest)) "the step's result is read again after the copy"
                do! require (match step with
                             | Choice1Of2 (fid, _, _) ->
                                let f = callables[fid]
                                not f.IsStatic && not f.IsArityPoly && not f.IsOmpParallel && not f.IsCudaKernel && not f.IsMpiParallel
                             | Choice2Of2 _ -> true) "the step is not a plain function (static, arity-polymorphic or parallel)"
                let tail = match step with Choice1Of2 (fid, _, _) -> tailOf callables[fid].Body | Choice2Of2 _ -> call
                do! require (match tail with
                             | IRCompute (IRApplyCombinator info) -> (match denseExtents info.OutputType with Some (r, _) -> r = cells | None -> false)
                             | IRStack _ -> (match denseExtents (typeOf tail) with Some (r, _) -> r = cells | None -> false)
                             | _ -> false) "the step does not end in one computed map of the row"
                do! require (match tail with
                             | IRCompute (IRApplyCombinator info) -> hostKernel info.Kernel
                             | IRStack _ -> true
                             | _ -> false) "the step's final map runs on a device or across ranks"
                do! require (match step with Choice1Of2 (fid, _, _) -> fid <> caller | Choice2Of2 _ -> true) "the step function is the one being emitted"
                do! require ((RecStepTable.tryStep nId).IsNone) "the time loop carries a threaded step"
                do! require (not (PoolReuseTable.donors () |> Map.exists (fun a b -> a = sId || b = sId))) "the step's result takes part in scratch reuse"
                // Row n is no argument.
                // WALKER: whitelist -- rows the zero-history guard selects, names down to their values, values that name no alias; default false = "may be row n", safe because the plan declines and the copy stays
                let rec apart (guards: IRExpr list) (depth: int) (e: IRExpr) : bool =
                    match e with
                    | _ when depth > 32 -> false
                    | _ when not (mentionsAny aliases e) -> known e
                    // a computed map holds its own cells, whatever it read
                    | IRCompute (IRApplyCombinator _) when (denseExtents (typeOf e)).IsSome -> true
                    | IRIf (c, a, b) -> not (mentionsAny aliases c) && apart (c :: guards) (depth + 1) a && apart guards (depth + 1) b
                    | IRVar (x, _) when x <> buf -> (match Map.tryFind x scope with Some v -> apart guards (depth + 1) v | None -> false)
                    | IndexOfNamed (b, _, i0 :: more, _) when b = buf ->
                        not (more |> List.exists (mentionsAny aliases))
                        && (match earlierRow nId ring i0 with
                            | Some None -> true
                            | Some (Some g) -> List.contains g guards
                            | None -> false)
                    | _ -> false
                let argOk (a: IRExpr) =
                    let t = try typeOf a with ex when not (Blade.Failure.mustSurface ex) -> IRTUnit
                    scalar t || (match t with ArrayElem at -> (match at.ElemType with IRTScalar _ -> apart [] 0 a | _ -> false) | _ -> false)
                let operands =
                    match step with
                    | Choice1Of2 (_, args, _) -> args
                    | Choice2Of2 info ->
                        info.Arrays
                        @ (match info.Kernel with
                           | IRVar (k, _) when callables.ContainsKey k -> callables[k].Captures |> List.map (fun c -> IRVar (c.Id, c.Type))
                           | _ -> [])
                do! require (operands |> List.forall argOk) "an argument of the step is not proved to be a row other than the one being written"
                do! require (not (writes call) || not (writesArrays.Value call)) "the step may write storage"
                return () }
        let name = match step with Choice1Of2 (fid, _, _) -> callables[fid].SourceName | Choice2Of2 _ -> "a map of the step"
        let cellsTxt = cells |> List.map string |> String.concat " x "
        match verdict with
        | Error why -> recordRowDest subject (Blade.Effects.Declined why) [ $"`{name}`'s result ({cellsTxt} cells) is copied into the row every step" ]
        | Ok () when not (rowDestEnabled ()) ->
            recordRowDest subject (Blade.Effects.Declined "disabled by BLADE_ROW_DEST") [ $"`{name}`'s result ({cellsTxt} cells) is copied into the row every step" ]
        | Ok () ->
            let callee, second, inl =
                match step with
                | Choice1Of2 (fid, _, _) -> fid, foreignRefs.Contains fid || timesNamed fid <> 1, false
                | Choice2Of2 _ -> -1, false, true
            RowDestTable.record
                { Callee = callee; Second = second; Inline = inl; SliceLet = sId; CopyLet = wId; Row = IRIndex (IRVar (buf, bufT), leads, None)
                  Subject = subject; CalleeName = name; Cells = cells; Taken = ref false }
    let plan (subject: string) (caller: IRId) (outer: Set<IRId>) (scope: Map<IRId, IRExpr>) (nId: IRId)
             (sId: IRId) (call: IRExpr) (wId: IRId) (copy: IRExpr) (rest: IRExpr) : unit =
        match call, rowCopyNest sId copy with
        | CallOfNamed (fid, _, args, retT), Some (buf, bufT, leads, cells) when localFuncs.Contains fid ->
            planStep subject caller outer scope nId sId call wId rest (Choice1Of2 (fid, args, retT)) (buf, bufT, leads, cells)
        | IRCompute (IRApplyCombinator info), Some (buf, bufT, leads, cells) ->
            planStep subject caller outer scope nId sId call wId rest (Choice2Of2 info) (buf, bufT, leads, cells)
        | _ -> ()
    // Let chains are walked with the values in scope; a triple
    // `let s = step(..) in let w = <row copy> in rest` is judged under the
    // innermost counted loop around it.
    let rec walk (subject: string) (caller: IRId) (outer: Set<IRId>) (loopVar: IRId option) (scope: Map<IRId, IRExpr>) (e: IRExpr) : unit =
        // TAILCALLS-OFF: grows with the nesting of the body; guarded by StackGuard.
        StackGuard.check "row destination" Blade.Ast.noSpan
        match e with
        | IRLet (sId, v, (IRLet (wId, copy, rest) as tail)) ->
            (match loopVar with
             | Some n ->
                // a step written as a block: its lets, then the call
                // WALKER: spine -- the step value's lets down to its call; default = "no call at the end", safe because the copy then stays
                let rec atCall (sc: Map<IRId, IRExpr>) (x: IRExpr) =
                    match x with
                    | IRLet (id, iv, b) -> atCall (Map.add id iv sc) b
                    | IRApp _ | IRCompute (IRApplyCombinator _) -> plan subject caller outer sc n sId x wId copy rest
                    | _ -> ()
                atCall scope v
             | _ -> ())
            walk subject caller outer loopVar scope v
            walk subject caller outer loopVar (Map.add sId v scope) tail
        | IRLet (id, v, rest) ->
            walk subject caller outer loopVar scope v
            walk subject caller outer loopVar (Map.add id v scope) rest
        | IRForRange (k, lo, hi, body) ->
            walk subject caller outer loopVar scope lo
            walk subject caller outer loopVar scope hi
            walk subject caller outer (Some k) scope body
        | ExprShape (kids, _) -> kids |> List.iter (walk subject caller outer loopVar scope)
    for f in modul.Functions do
        walk f.SourceName f.Id (f.Params |> List.map _.VarId |> Set.ofList |> Set.union (f.Captures |> List.map _.Id |> Set.ofList)) None Map.empty f.Body
    for b in modul.Bindings do walk b.Name b.Id Set.empty None Map.empty b.Value

// ===========================================================================
// THE FIELDS OF A STACKED ROW (rule `row-dest v1` too, gap G1262). A step that ends in `stack(a, b, c)`, written in
// the time loop itself, becomes
//
//   let s = stack(a, b, c) in            -- a fresh pool, the fields copied in
//   for q, k { BUF[n, q, k] <- s(q, k) } -- copied again
//
// The stack is taken apart here: each field is copied into its own place of row n, right behind the statement that
// computes it, so that the plan above can let that statement write the row. The stack's pool and one copy of every
// field are gone either way, in every lane.
//
// WHY IT CHANGES NO VALUE. The fields' cells are the stack's. The writes of row n move ahead of the statements that
// follow a field's own; none of those reads row n: every mention of the trajectory in the loop's body is an earlier
// row (`earlierRow`), and no name bound outside the loop holds the trajectory. A field moves only while no statement
// that may leave the loop stands in between.
// ===========================================================================
let storeStackedRowsModule (builder: IRBuilder) (modul: IRModule) : IRModule =
    if not (rowDestEnabled ()) then modul else
    let mutable fired : string list = []
    let scalar (t: IRType) = match stripUnits t with IRTScalar _ -> true | _ -> false
    // WALKER: spine -- a loop body's let chain down to its value; default = "end of the chain", safe because takeApart looks for a stack among the lets and otherwise returns the body unchanged
    let rec chainOf (acc: (IRId * IRExpr) list) (e: IRExpr) =
        match e with
        // (a step written as a block: its lets stand in front; every id is bound once)
        | IRLet (id, IRLet (a, va, vb), b) -> chainOf acc (IRLet (a, va, IRLet (id, vb, b)))
        | IRLet (id, v, b) -> chainOf ((id, v) :: acc) b
        | tail -> (List.rev acc, tail)
    let names (ids: Set<IRId>) (e: IRExpr) = mentionsAny ids e
    let takeApart (subject: string) (scope: Map<IRId, IRExpr>) (n: IRId) (body: IRExpr) : IRExpr =
        let (lets, tail) = chainOf [] body
        let arr = List.toArray lets
        let at =
            arr |> Array.tryFindIndex (fun (_, v) -> match v with IRStack _ -> true | _ -> false)
        match at with
        | Some i when i + 1 < arr.Length ->
            let (sId, stackV) = arr[i]
            let (_, copy) = arr[i + 1]
            let fields = match stackV with IRStack es -> es | _ -> []
            (match rowCopyNest sId copy with
             | Some (buf, bufT, [ lead ], cells) when cells.Length >= 2 && int64 fields.Length = cells.Head && (storeRing n lead).IsSome ->
                let ring = (storeRing n lead).Value
                let one = Set.singleton sId
                // the trajectory in this body: earlier rows only
                let mutable otherRow = false
                let rec reads (e: IRExpr) =
                    match e with
                    | IndexOfNamed (b, _, i0 :: more, _) when b = buf ->
                        if (earlierRow n ring i0).IsNone then otherRow <- true
                        List.iter reads more
                    | IRVar (b, _) when b = buf -> otherRow <- true
                    | ExprShape (kids, _) -> List.iter reads kids
                arr |> Array.iteri (fun j (_, v) -> if j <> i + 1 then reads v)
                reads tail
                let cellT = match denseExtents bufT with Some (_, t) -> Some t | None -> None
                let fieldOk (e: IRExpr) =
                    (match e with IRVar _ | IRIndex (IRVar _, _, _) -> true | _ -> false)
                    && (match denseExtents (typeOf e), cellT with Some (r, t), Some t' -> r = cells.Tail && t = t' | _ -> false)
                let verdict =
                    admission {
                        do! require (not ((arr |> Array.indexed |> Array.exists (fun (j, (_, v)) -> j <> i && j <> i + 1 && names one v)) || names one tail)) "the stack is read again"
                        do! require (not (scope |> Map.exists (fun x v -> x <> buf && (match v with IRForRange _ | IRAssign _ -> false | _ -> names (Set.singleton buf) v)))) "a name outside the loop may hold the trajectory"
                        do! require (not otherRow) "the step reads the trajectory at another place than an earlier row"
                        do! require cellT.IsSome "the trajectory is not a dense array of literal extents"
                        do! require (fields |> List.forall fieldOk) "a field is not a stored array of the row's extents and cell type" }
                match verdict with
                | Error why ->
                    recordRowDest subject (Blade.Effects.Declined why) [ "the stack a step ends in is built in a pool of its own and copied into the row" ]
                    body
                | Ok () ->
                    let copyOf (q: int) (from: IRExpr) : IRId * IRExpr =
                        let ks = cells.Tail |> List.map (fun c -> (builder.FreshId (), c))
                        let subs = ks |> List.map (fun (k, _) -> IRVar (k, IRTScalar ETInt64))
                        let cell =
                            match from with
                            | IRIndex (b, idx, ident) -> IRIndex (b, idx @ subs, ident)
                            | v -> IRIndex (v, subs, None)
                        let store = IRAssign (IRIndex (IRVar (buf, bufT), lead :: IRLit (IRLitInt (int64 q)) :: subs, None), cell)
                        let innermost = IRLet (builder.FreshId (), store, IRLit IRLitUnit)
                        let nest =
                            List.foldBack (fun (k, c) (inner: IRExpr) ->
                                let loop = IRForRange (k, IRLit (IRLitInt 0L), IRLit (IRLitInt c), inner)
                                IRLet (builder.FreshId (), loop, IRLit IRLitUnit)) ks innermost
                        // (the outermost loop is the let's own value)
                        match nest with
                        | IRLet (w, loop, IRLit IRLitUnit) -> (w, loop)
                        | e -> (builder.FreshId (), e)
                    // the last statement a store may not move ahead of
                    let barrier =
                        arr |> Array.tryFindIndexBack (fun (_, v) ->
                            existsIRExpr (function
                                | IRBreakIf _ | IRConstraintCheck _ | IRReplayRow _ | IRDisplayEmit _ -> true
                                | IRAssign (IRVar (_, t), _) -> not (scalar t)
                                | _ -> false) v) |> Option.defaultValue -1
                    let homes =
                        fields |> List.mapi (fun q f ->
                            let home =
                                match f with
                                | IRVar (v, _) ->
                                    (match arr |> Array.tryFindIndex (fun (id, _) -> id = v) with
                                     | Some j when j > barrier && j < i && (match snd arr[j] with IRCompute (IRApplyCombinator _) | IRApp _ -> true | _ -> false)
                                                   && not (fields |> List.take q |> List.contains f) -> j
                                     | _ -> i)
                                | _ -> i
                            (home, copyOf q f))
                    fired <- subject :: fired
                    let lets' =
                        arr |> Array.indexed |> List.ofArray |> List.collect (fun (j, l) ->
                            let copies = homes |> List.filter (fun (h, _) -> h = j) |> List.map snd
                            if j = i then copies elif j = i + 1 then [] else l :: copies)
                    List.foldBack (fun (id, v) acc -> IRLet (id, v, acc)) lets' tail
             | _ -> body)
        | _ -> body
    let rec rw (subject: string) (scope: Map<IRId, IRExpr>) (e: IRExpr) : IRExpr =
        // TAILCALLS-OFF: grows with the nesting of the body; guarded by StackGuard.
        StackGuard.check "stacked rows" Blade.Ast.noSpan
        match e with
        | IRLet (id, v, rest) -> IRLet (id, rw subject scope v, rw subject (Map.add id v scope) rest)
        | IRForRange (n, lo, hi, body) -> IRForRange (n, lo, hi, rw subject scope (takeApart subject scope n body))
        | ExprShape ([], _) -> e
        | ExprShape (kids, rebuild) -> rebuild (kids |> List.map (rw subject scope))
    let modul' =
        { modul with
            Functions = modul.Functions |> List.map (fun f -> { f with Body = rw f.SourceName Map.empty f.Body })
            Bindings = modul.Bindings |> List.map (fun b -> { b with Value = rw b.Name Map.empty b.Value }) }
    for subject in List.rev fired do
        recordRowDest subject Blade.Effects.Applied
            [ "the stacked fields of a step go to their places in the row one by one: no pool for the stack and one copy of each field less" ]
    if fired.IsEmpty then modul else modul'

/// The emitter took the plan (the time loop's statement form).
let recordRowDestTaken (p: RowDestPlan) : unit =
    let cellsTxt = p.Cells |> List.map string |> String.concat " x "
    recordRowDest p.Subject Blade.Effects.Applied
        [ (if p.Inline then $"a map of the step ({cellsTxt} cells) is computed in its place in the row: no pool, no copy and no free a step"
           elif p.Second then $"`{p.CalleeName}`'s final map writes the row itself ({cellsTxt} cells), in a second body made for this call (the function is named elsewhere too, and stays as it is there): no pool, no copy and no free a step"
           else $"`{p.CalleeName}`'s final map writes the row itself ({cellsTxt} cells): no pool, no copy and no free a step")
          "every argument that may name the trajectory is an earlier row, so no cell is read after it is overwritten: the values are the copied form's" ]

/// The emitter found no call to turn: the pool and the copy stay.
let recordRowDestMissed (p: RowDestPlan) : unit =
    recordRowDest p.Subject (Blade.Effects.Declined "the step's call is not a statement of its own") []
