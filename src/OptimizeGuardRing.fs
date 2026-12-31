// The ring of a guarded recursion (rule `guard-ring v1`, gap G1261).
//
// WHY. An iteration that runs until it converges is a `let rec` with a `while` guard over a BUDGET of steps, read at
// its last row: `let rec x = .. | prefix :: n while err(prefix(n - 1)) > tol -> ..`, then `x(400)`. The checker's
// window (rec-window) declines a guard, because rows behind the stop repeat the last one written. So the whole budget
// was allocated and filled with zeros, and the frozen row copied into every row that was left: conjugate gradients on
// a 150 x 150 field held 216 MB for one row, and spent most of its time there.
//
// THE REWRITE, over the desugar's own form (TypeCheckInferRecArray):
//
//   let BUF = <N rows of zeros> in <seed: BUF[0] <- ..> in let stop = N in
//   for n in 1..N { .. guard ..; stop <- (if guard then N else n); break if not guard; BUF[n] <- step }
//   let last = if stop > 0 then stop - 1 else 0 in
//   for k in stop..N { BUF[k] <- BUF[last] }
//   <budget check> BUF
//
// With K the largest lag, R = K + 1 rows are kept. Row i lives in slot i mod R, and the freeze starts at
// max(stop, N - R): the rows before that one are in no slot any more, and nothing reads them.
//
// WHY IT CHANGES NO VALUE. Every read of BUF inside the loop is row n - c with 1 <= c <= K, or row n behind its write;
// slot (n - c) mod R holds row n - c until step n - c + R > n. After the loop only rows N - R .. N - 1 are read. Row i
// of them is the frozen row when i >= stop, copied by the shortened freeze, and else the row step i wrote: at most
// stop - 1 - i < R steps wrote after it, each to another slot. A freeze that writes into the slot it reads
// (k = stop - 1 + R) copies the row onto itself.
//
// DECLINED: a slice axis of run-time length, no seed row (a guard that fails at once reads zeros), a read at any other row, the trajectory used whole,
// a step that may keep a view of a row outside the loop, a threaded step, fewer than 4 R rows, and a trajectory that a kernel or a nested function
// reads: that read stands in the callable's own body, which the walks below do not enter, so it would keep its row number against a table of R rows
// (the step's kernel `lambda(i) -> prefix(n - 1, i)`, a later `lambda(i) -> x(50, i)`, a local function that reads `x(50, k)`).
//
// An IR rewrite, every lane. Gate: BLADE_REC_WINDOW, as the checker's window.
module Blade.OptimizeGuardRing

open Blade.Types
open Blade.Ast
open Blade.IR
open Blade.OptimizeGates
open Blade.OptimizeAnalysis
open Blade.OptimizePlans
open Blade.OptimizeHotRow

let private record (subject: string) outcome evidence =
    Blade.Effects.Decisions.record
        { Blade.Effects.Rule = "guard-ring"; Version = 1; Span = noSpan; Subject = subject; Outcome = outcome; Evidence = evidence }

// WALKER: spine -- a let chain down to its value; default = "end of the chain", safe because tryRing then matches the value's own shape or gives up
let rec private chainOf (acc: (IRId * IRExpr) list) (e: IRExpr) =
    match e with
    | IRLet (id, v, b) -> chainOf ((id, v) :: acc) b
    | tail -> (List.rev acc, tail)

let private rebuild (lets: (IRId * IRExpr) list) (tail: IRExpr) = List.foldBack (fun (id, v) acc -> IRLet (id, v, acc)) lets tail

let rec private uncast (e: IRExpr) = match e with IRUnaryOp (IRCast (ETInt64, _), x) -> uncast x | x -> x

let private isScalar (t: IRType) = match stripUnits t with IRTScalar _ | IRTIdxTagged _ -> true | _ -> false

/// The lag of a leading subscript in the step: row n itself (0), n - c (c), or n - c behind the desugar's
/// zero-history select (`if n - c >= 0 then n - c else 0`, whose other arm no read selects). None: another row.
let private lagOf (n: IRId) (i0: IRExpr) : int64 option =
    let plain (e: IRExpr) =
        match uncast e with
        | IRVar (v, _) when v = n -> Some 0L
        | IRBinOp (_, IRSub, l, IRLit (IRLitInt c), _) when c >= 1L && (match uncast l with IRVar (v, _) -> v = n | _ -> false) -> Some c
        | _ -> None
    match uncast i0 with
    | IRIf (IRBinOp (_, IRGe, l, IRLit (IRLitInt 0L), _), x, z) when (match uncast z with IRLit (IRLitInt 0L) -> true | _ -> false) && plain l = plain x -> plain x
    | e -> plain e

let guardRingModule (programFuncs: IRCallable list) (modul: IRModule) : IRModule =
    if not (recWindowEnabled ()) then modul else
    let noScalarSets =
        mapIRExpr (function
            | IRAssign (IRVar (_, t), v) when isScalar t -> IRLet (-1, v, IRLit IRLitUnit)
            | e -> e)
    let writesArrays =
        lazy (
            let strip (f: IRCallable) = { f with Body = noScalarSets f.Body }
            scheduleMayWriteIn (programFuncs |> List.map strip)
                { modul with Functions = modul.Functions |> List.map strip; Bindings = modul.Bindings |> List.map (fun b -> { b with Value = noScalarSets b.Value }) })
    let namesIn (id: IRId) (e: IRExpr) =
        existsIRExpr (function IRVar (x, _) -> x = id | _ -> false) e
        || (embeddedExtentExprs e |> List.exists (existsIRExpr (function IRVar (x, _) -> x = id | _ -> false)))
    /// Does a callable other than `self` read `id` in a body of its own: it captures it, or its body names it.
    let readInAnotherBody (self: IRId option) (id: IRId) =
        modul.Functions |> List.exists (fun f ->
            (f.Captures |> List.exists (fun c -> c.Id = id)) || (Some f.Id <> self && namesIn id f.Body))
    // `let t = <guarded recursion> in body`
    let tryRing (self: IRId option) (subject: string) (tId: IRId) (block: IRExpr) (body: IRExpr) : IRExpr option =
        let (lets, tail) = chainOf [] block
        let arr = List.toArray lets
        let loopAt = arr |> Array.tryFindIndex (fun (_, v) -> match v with IRForRange (_, _, _, b) -> existsIRExpr (function IRBreakIf _ -> true | _ -> false) b | _ -> false)
        match loopAt, tail with
        | Some at, IRVar (bufId, bufT) ->
            (match snd arr[at], bufT with
             | IRForRange (n, lo, IRLit (IRLitInt rows), step), ArrayElem bt when not bt.IsVirtual && not bt.IndexTypes.IsEmpty ->
                let bufAt = arr |> Array.tryFindIndex (fun (id, _) -> id = bufId)
                let verdict =
                    admission {
                        do! require (match bufAt with
                                     | Some b when b < at -> (match snd arr[b] with IRUninit _ | IRCompute (IRApplyCombinator _) | IRArrayLit _ -> true | _ -> false)
                                     | _ -> false) "the trajectory is not a buffer of this block"
                        do! require (match bt.IndexTypes.Head.Extent, bt.IndexTypes.Head.IxKind with IRLit (IRLitInt e), IxKPlain -> e = rows | _ -> false) "the loop does not run over the whole leading axis"
                        do! require (bt.IndexTypes.Tail |> List.forall (fun ix -> match ix.Extent with IRLit (IRLitInt _) -> true | _ -> false)) "a slice axis has a length only the run knows: the ring is sized when the program is compiled"
                        do! require (match uncast lo with IRLit (IRLitInt 1L) -> true | _ -> false) "the recursion has no seed row"
                        do! require ((RecStepTable.tryStep n).IsNone) "the step is threaded"
                        // before the loop: row 0 alone, and it is written
                        let before = arr |> Array.toList |> List.take at |> List.skip (bufAt.Value + 1) |> List.map snd
                        let mutable seeded = false
                        let mutable bad : string option = None
                        let fail why = if bad.IsNone then bad <- Some why
                        // WALKER: whitelist -- the statements ahead of the loop that name the trajectory; default () = "does not name it" (namesIn walked all of it), safe because nothing in it can read or write a row
                        let rec seedUse (e: IRExpr) =
                            match e with
                            | IRAssign (IndexOfNamed (b, _, i0 :: more, _), v) when b = bufId ->
                                (match uncast i0 with IRLit (IRLitInt 0L) -> seeded <- true | _ -> fail "a statement before the loop writes another row than row 0")
                                List.iter seedUse (v :: more)
                            | e when namesIn bufId e ->
                                (match e with
                                 | IRVar _ -> fail "the trajectory is read before the loop"
                                 | ExprShape ([], _) -> fail "the trajectory is read before the loop"
                                 | ExprShape (kids, _) -> List.iter seedUse kids)
                            | _ -> ()
                        List.iter seedUse before
                        do! noProblem bad
                        do! require seeded "the seed does not write row 0"
                        // in the loop: rows n - c, and row n behind its write
                        let mutable lag = 1L
                        let mutable stored = false
                        let rec stepUse (e: IRExpr) =
                            match e with
                            | IRAssign (IndexOfNamed (b, _, i0 :: more, _), v) when b = bufId ->
                                List.iter stepUse (v :: more)
                                (if lagOf n i0 = Some 0L then stored <- true else fail "the step writes another row than its own")
                            | IndexOfNamed (b, _, i0 :: more, _) when b = bufId ->
                                (match lagOf n i0 with
                                 | Some 0L when stored -> ()
                                 | Some c when c > 0L -> lag <- max lag c
                                 | _ -> fail "the step reads a row at another place than `n - c`")
                                List.iter stepUse more
                            | IRVar (b, _) when b = bufId -> fail "the step uses the trajectory whole"
                            | IRAssign (IRVar (_, t), _) when not (isScalar t) -> fail "the step gives an outer array new storage"
                            | ExprShape (kids, _) -> List.iter stepUse kids
                        stepUse step
                        do! noProblem bad
                        do! require (not (embeddedExtentExprs step |> List.exists (namesIn bufId))) "a type in the step names the trajectory"
                        // a write outside the trajectory's own rows could keep a view of one
                        let (stepLets, _) = chainOf [] step
                        let ownStore (v: IRExpr) = existsIRExpr (function IRAssign (IndexOfNamed (b, _, _, _), _) -> b = bufId | _ -> false) v
                        do! require (stepLets |> List.forall (fun (_, v) ->
                                        let rest = mapIRExpr (function IRAssign (IndexOfNamed (b, _, _, _), x) when b = bufId -> x | x -> x) v
                                        not (writesArrays.Value (noScalarSets (if ownStore v then rest else v))))) "the step may write storage outside the trajectory"
                        // behind the loop: the desugar's freeze and the budget check
                        let after = arr |> Array.toList |> List.skip (at + 1)
                        let freeze =
                            match after with
                            | (last, IRIf (_, _, _)) :: (w, (IRForRange (k, IRVar (stop, _), IRLit (IRLitInt hi), copy) as f)) :: rest
                                when hi = rows && not (rest |> List.exists (fun (_, v) -> namesIn bufId v)) ->
                                // the copy reads BUF[last] and writes BUF[k], nothing else of it
                                let ok =
                                    let mutable ok = true
                                    let rec use' (e: IRExpr) =
                                        match e with
                                        | IRAssign (IndexOfNamed (b, _, i0 :: more, _), v) when b = bufId ->
                                            (match uncast i0 with IRVar (x, _) when x = k -> () | _ -> ok <- false)
                                            List.iter use' (v :: more)
                                        | IndexOfNamed (b, _, i0 :: more, _) when b = bufId ->
                                            (match uncast i0 with IRVar (x, _) when x = last -> () | _ -> ok <- false)
                                            List.iter use' more
                                        | IRVar (b, _) when b = bufId -> ok <- false
                                        | ExprShape (kids, _) -> List.iter use' kids
                                    use' copy
                                    ok
                                if ok then Ok (w, f, stop) else Error "the freeze is not the desugar's"
                            | _ -> Error "the freeze is not the desugar's"
                        let! frz = freeze
                        let r = lag + 1L
                        do! require (rows >= 4L * r) $"{rows} rows against a ring of {r}"
                        // the rest of the block: the last rows alone
                        let rec restUse (e: IRExpr) =
                            match e with
                            | IndexOfNamed (t, _, i0 :: more, _) when t = tId ->
                                (match uncast i0 with
                                 | IRLit (IRLitInt p) when p >= rows - r && p < rows -> ()
                                 | _ -> fail "a row other than the last ones is read afterwards")
                                List.iter restUse more
                            | IRVar (t, _) when t = tId -> fail "the trajectory is used whole afterwards"
                            | ExprShape (kids, _) -> List.iter restUse kids
                        restUse body
                        do! noProblem bad
                        do! require (not (embeddedExtentExprs body |> List.exists (namesIn tId))) "a type afterwards names the trajectory"
                        // a callable's body is outside every walk above and outside the rewrite below
                        do! require (not (readInAnotherBody self tId || readInAnotherBody self bufId)) "a kernel or a nested function reads the trajectory in a body of its own, which keeps its row numbers"
                        return (r, frz) }
                (match verdict with
                 | Error why ->
                    record subject (Blade.Effects.Declined why) [ $"the {rows}-row trajectory is stored whole" ]
                    None
                 | Ok (r, (freezeId, freezeLoop, stop)) ->
                    let ringIx = { bt.IndexTypes.Head with Extent = IRLit (IRLitInt r); Tag = None }
                    let ringT = mkArrayLike { bt with IndexTypes = ringIx :: bt.IndexTypes.Tail }
                    let ringed =
                        mapIRExpr (fun x ->
                            match x with
                            | IndexOfNamed (b, _, i0 :: more, ident) when b = bufId -> IRIndex (IRVar (bufId, ringT), recRingIndex r i0 :: more, ident)
                            | IRVar (b, _) when b = bufId -> IRVar (bufId, ringT)
                            | _ -> x)
                    let int64T = IRTScalar ETInt64
                    let lets' =
                        lets |> List.map (fun (id, v) ->
                            if id = bufId then (id, IRUninit ringT)
                            elif id = freezeId then
                                (match freezeLoop with
                                 | IRForRange (k, _, hi, copy) ->
                                    let first = IRLit (IRLitInt (rows - r))
                                    let stopV = IRVar (stop, int64T)
                                    let from = IRIf (IRBinOp (IRElementwise, IRGt, stopV, first, SrcLoc.Nowhere), stopV, first)
                                    (id, IRForRange (k, from, hi, ringed copy))
                                 | _ -> (id, ringed v))
                            else (id, ringed v))
                    let body' =
                        mapIRExpr (fun x ->
                            match x with
                            | IndexOfNamed (t, _, i0 :: more, ident) when t = tId ->
                                (match uncast i0 with
                                 | IRLit (IRLitInt p) -> IRIndex (IRVar (tId, ringT), IRLit (IRLitInt (p % r)) :: more, ident)
                                 | _ -> x)
                            | _ -> x) body
                    let cells = bt.IndexTypes.Tail |> List.fold (fun a ix -> match ix.Extent with IRLit (IRLitInt e) -> a * e | _ -> a) 1L
                    record subject Blade.Effects.Applied
                        [ $"ring of {r} rows in place of the {rows}-row trajectory, {cells} cells a row: no zero fill of the budget, and the frozen row is copied into the ring alone"
                          "every row read is `n - c`, or one of the last rows behind the loop" ]
                    Some (IRLet (tId, rebuild lets' (IRVar (bufId, ringT)), body')))
             | _ -> None)
        | _ -> None
    let rec rw (self: IRId option) (subject: string) (e: IRExpr) : IRExpr =
        // TAILCALLS-OFF: grows with the nesting of the body; guarded by StackGuard.
        StackGuard.check "guarded ring" noSpan
        match e with
        | IRLet (tId, block, body) ->
            let block' = rw self subject block
            let body' = rw self subject body
            tryRing self subject tId block' body' |> Option.defaultValue (IRLet (tId, block', body'))
        | ExprShape ([], _) -> e
        | ExprShape (kids, rebuild) -> rebuild (kids |> List.map (rw self subject))
    { modul with
        Functions = modul.Functions |> List.map (fun f -> { f with Body = rw (Some f.Id) f.SourceName f.Body })
        // (a module binding is printed whole: only a recursion inside its value rings)
        Bindings = modul.Bindings |> List.map (fun b -> { b with Value = rw None b.Name b.Value }) }
