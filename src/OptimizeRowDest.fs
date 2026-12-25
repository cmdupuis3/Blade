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
// allocation, a copy and a free a step. Admitted here, the step's final map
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
    let tryCallee (f: IRId) : RowDestPlan option = get () |> Map.tryPick (fun _ p -> if p.Callee = f && not p.Second then Some p else None)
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
/// whole row: (buffer, its type, the leading subscript, the trip counts).
let private rowCopyNest (sId: IRId) (loop: IRExpr) : (IRId * IRType * IRExpr * int64 list) option =
    // WALKER: whitelist -- the desugar's full row-copy nest, outermost loop in; default None = "not a row copy", safe because the copy is then emitted as written
    let rec go (ks: (IRId * int64) list) (e: IRExpr) =
        match e with
        | IRForRange (k, IRLit (IRLitInt 0L), IRLit (IRLitInt ext), body) -> go (ks @ [ (k, ext) ]) body
        | IRLet (_, (IRForRange _ as inner), IRLit IRLitUnit) when not ks.IsEmpty -> go ks inner
        | IRLet (_, IRAssign (IndexOfNamed (buf, bufT, lead :: rest, _), IndexOfNamed (s, _, from, _)), IRLit IRLitUnit) when s = sId ->
            let inOrder (xs: IRExpr list) =
                xs.Length = ks.Length && List.forall2 (fun x (k, _) -> match x with IRVar (v, _) -> v = k | _ -> false) xs ks
            if not ks.IsEmpty && inOrder rest && inOrder from && not (mentionsAny (Set.ofList (sId :: List.map fst ks)) lead)
            then Some (buf, bufT, lead, ks |> List.map snd)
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
    let plan (subject: string) (caller: IRId) (outer: Set<IRId>) (scope: Map<IRId, IRExpr>) (nId: IRId)
             (sId: IRId) (call: IRExpr) (wId: IRId) (copy: IRExpr) (rest: IRExpr) : unit =
        match call, rowCopyNest sId copy with
        | CallOfNamed (fid, _, args, retT), Some (buf, bufT, lead, cells) when localFuncs.Contains fid ->
            let f = callables[fid]
            // every name in scope that may hold the buffer or a view of it
            let aliases =
                let rec grow (s: Set<IRId>) =
                    let s' = scope |> Map.fold (fun (acc: Set<IRId>) x v -> if not (acc.Contains x) && mentionsAny acc v then Set.add x acc else acc) s
                    if s' = s then s else grow s'
                grow (Set.singleton buf)
            let scalar (t: IRType) = match stripUnits t with IRTScalar _ | IRTIdxTagged _ -> true | _ -> false
            let known (e: IRExpr) =
                not (existsIRExpr (fun x -> match x with IRVar (id, _) -> not (scope.ContainsKey id || outer.Contains id || moduleIds.Contains id || callables.ContainsKey id || id = nId) | _ -> false) e)
            let verdict =
                admission {
                    let! ring =
                        match storeRing nId lead with
                        | Some r -> Ok r
                        | None -> Error "the row written is not the time loop's own row"
                    do! require (match Map.tryFind buf scope with Some (IRUninit _) -> true | _ -> false) "the trajectory is not a fresh buffer of this body"
                    let rowOk =
                        match denseExtents bufT, denseExtents retT, denseExtents f.RetType with
                        | Some (_ :: row, e1), Some (r2, e2), Some (r3, e3) -> row = cells && r2 = cells && r3 = cells && e1 = e2 && e2 = e3
                        | _ -> false
                    do! require rowOk "the step's result is not a dense array of the row's own literal extents and cell type"
                    do! require (not (mentionsAny (Set.singleton sId) rest)) "the step's result is read again after the copy"
                    do! require (not f.IsStatic && not f.IsArityPoly && not f.IsOmpParallel && not f.IsCudaKernel && not f.IsMpiParallel) "the step is not a plain function (static, arity-polymorphic or parallel)"
                    let tail : ApplyInfo option =
                        match tailOf f.Body with
                        | IRCompute (IRApplyCombinator info) -> Some info
                        | _ -> None
                    do! require (match tail with Some (info: ApplyInfo) -> (match denseExtents info.OutputType with Some (r, _) -> r = cells | None -> false) | None -> false) "the step does not end in one computed map of the row"
                    do! require (match tail with
                                 | Some { ApplyInfo.Kernel = IRVar (k, _) } -> (match callables.TryGetValue k with | true, c -> not c.IsCudaKernel && not c.IsMpiParallel | _ -> false)
                                 | _ -> false) "the step's final map runs on a device or across ranks"
                    do! require (fid <> caller) "the step function is the one being emitted"
                    let second = foreignRefs.Contains fid || timesNamed fid <> 1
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
                    do! require (args |> List.forall argOk) "an argument of the step is not proved to be a row other than the one being written"
                    do! require (not (writes call)) "the step may write storage"
                    return second }
            let name = f.SourceName
            let cellsTxt = cells |> List.map string |> String.concat " x "
            match verdict with
            | Error why -> recordRowDest subject (Blade.Effects.Declined why) [ $"`{name}`'s result ({cellsTxt} cells) is copied into the row every step" ]
            | Ok _ when not (rowDestEnabled ()) ->
                recordRowDest subject (Blade.Effects.Declined "disabled by BLADE_ROW_DEST") [ $"`{name}`'s result ({cellsTxt} cells) is copied into the row every step" ]
            | Ok second ->
                RowDestTable.record
                    { Callee = fid; Second = second; SliceLet = sId; CopyLet = wId; Row = IRIndex (IRVar (buf, bufT), [ lead ], None)
                      Subject = subject; CalleeName = name; Cells = cells; Taken = ref false }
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
                    | IRApp _ -> plan subject caller outer sc n sId x wId copy rest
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

/// The emitter took the plan (the time loop's statement form).
let recordRowDestTaken (p: RowDestPlan) : unit =
    let cellsTxt = p.Cells |> List.map string |> String.concat " x "
    recordRowDest p.Subject Blade.Effects.Applied
        [ (if p.Second then $"`{p.CalleeName}`'s final map writes the row itself ({cellsTxt} cells), in a second body made for this call (the function is named elsewhere too, and stays as it is there): no pool, no copy and no free a step"
           else $"`{p.CalleeName}`'s final map writes the row itself ({cellsTxt} cells): no pool, no copy and no free a step")
          "every argument that may name the trajectory is an earlier row, so no cell is read after it is overwritten: the values are the copied form's" ]

/// The emitter found no call to turn: the pool and the copy stay.
let recordRowDestMissed (p: RowDestPlan) : unit =
    recordRowDest p.Subject (Blade.Effects.Declined "the step's call is not a statement of its own") []
