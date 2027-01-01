// Whole sums in a finished gradient (rule `ad-fold v1`), between the reverse sweep and the assembly.
//
// `reduce(d, (+))` is differentiated as the loop `for k { red += d(k) }`. Read back literally, that costs
// three passes that carry no information:
//
//     let mut red = 0.0;  for k { red += d(k) }             // forward: a serial chain, its licence lost
//     let mut __g_d = zeros                                 // reverse: a buffer ...
//     for k { red += d(k); __g_d(k) += __g_red }            // ... filled with ONE number, and a dead replay
//     ... __g_d(e) ...
//
// Written here as what they are: the forward sum is `reduce(d, (+), 0.0)` again, so it keeps the fold's
// licence and `d` can be folded where it is made; the cotangent of a summed array is one number, so its
// reads name that number and the buffer is gone.
module Blade.GradFolds

open Blade.Ast
open Blade.GradCommon
open Blade.GradSweeps

/// A loop nest over every cell of an array of extents `dims`, with a one-statement body: its loop
/// variables, outermost first, and the statement.
let rec private wholeNest (dims: int list) (s: NStmt) : (string list * NStmt list) option =
    match dims, s with
    | [ n ], NFor (k, { Kind = ExprKind.ExprLit (LitInt 0L) }, { Kind = ExprKind.ExprLit (LitInt h) }, body) when h = int64 n -> Some ([ k ], body)
    | n :: rest, NFor (k, { Kind = ExprKind.ExprLit (LitInt 0L) }, { Kind = ExprKind.ExprLit (LitInt h) }, [ inner ]) when h = int64 n ->
        wholeNest rest inner |> Option.map (fun (ks, body) -> (k :: ks, body))
    | _ -> None

/// Is `e` the cell of `a` at exactly these loop variables?
let private isCell (a: string) (ks: string list) (e: Expr) =
    match e.Kind with
    | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar x }, idxs) when x = a && idxs.Length = ks.Length ->
        List.forall2 (fun k (i: Expr) -> match i.Kind with ExprKind.ExprVar v -> v = k | _ -> false) ks idxs
    | _ -> false

/// `red = red + d(ks)` over all of `d`: the name of `d`.
let private sumStep (red: string) (ks: string list) (s: NStmt) : string option =
    match s with
    | NAssign ({ Kind = ExprKind.ExprVar r },
               { Kind = ExprKind.ExprBinOp (_, OpAdd, { Kind = ExprKind.ExprVar r' }, ({ Kind = ExprKind.ExprApp ({ Kind = ExprKind.ExprVar d }, _) } as cell)) })
        when r = red && r' = red && isCell d ks cell -> Some d
    | _ -> None

let private mentions (names: Set<string>) (s: NStmt) =
    not (Set.intersect names (Set.union (stmtReads s) (stmtTargets s))).IsEmpty

/// `e` with every read `buf(..)` replaced by `by`; None when `buf` occurs in another way, or inside a form
/// this does not list.
let rec private replaceReads (buf: string) (by: Expr) (e: Expr) : Expr option =
    let go = replaceReads buf by
    let re k = Some (inheritSpan e k)
    if not (mentionsDeep (Set.singleton buf) e) then Some e else
    match e.Kind with
    | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar a }, idxs) when a = buf ->
        // (the subscript is dropped with the read: it is a position the loops keep inside `buf`)
        if idxs |> List.exists (mentionsDeep (Set.singleton buf)) then None else Some by
    | ExprKind.ExprApp (f, args) when not (mentionsDeep (Set.singleton buf) f) ->
        traverseO go args |> Option.bind (fun args -> re (ExprApp (f, args)))
    | ExprKind.ExprBinOp (m, op, l, r) ->
        (match go l, go r with Some l, Some r -> re (ExprBinOp (m, op, l, r)) | _ -> None)
    | ExprKind.ExprUnaryOp (op, x) -> go x |> Option.bind (fun x -> re (ExprUnaryOp (op, x)))
    | ExprKind.ExprTyped (x, t) -> go x |> Option.bind (fun x -> re (ExprTyped (x, t)))
    | ExprKind.ExprIf (c, t, f) ->
        (match go c, go t, go f with Some c, Some t, Some f -> re (ExprIf (c, t, f)) | _ -> None)
    | ExprKind.ExprBlock (stmts, Some fin) ->
        let stmt (s: Stmt) =
            match s with
            | StmtLet b when (match b.Pattern.Kind with PatternKind.PatVar n -> n <> buf | _ -> false) ->
                go b.Value |> Option.map (fun v -> StmtLet { b with Value = v })
            | _ -> None
        (match traverseO stmt stmts, go fin with
         | Some ss, Some fin -> re (ExprBlock (ss, Some fin))
         | _ -> None)
    | _ -> None

let rec private replaceInStmt (buf: string) (by: Expr) (s: NStmt) : NStmt option =
    if not (mentions (Set.singleton buf) s) then Some s else
    match s with
    | NLet (n, m, e) when n <> buf -> replaceReads buf by e |> Option.map (fun e -> NLet (n, m, e))
    | NAssign (l, r) when not (mentionsDeep (Set.singleton buf) l) -> replaceReads buf by r |> Option.map (fun r -> NAssign (l, r))
    | NFor (k, lo, hi, body) when k <> buf ->
        (match replaceReads buf by lo, replaceReads buf by hi, traverseO (replaceInStmt buf by) body with
         | Some lo, Some hi, Some body -> Some (NFor (k, lo, hi, body))
         | _ -> None)
    | NIf b when b.Bind |> Option.forall (fun (n, _) -> n <> buf) ->
        rebuildBranchO (replaceReads buf by) (traverseO (replaceInStmt buf by)) b |> Option.map NIf
    | _ -> None

let private record (fname: string) (evidence: string) =
    Blade.Effects.Decisions.record
        { Blade.Effects.Rule = "ad-fold"; Version = 1; Span = noSpan; Subject = fname
          Outcome = Blade.Effects.Applied; Evidence = [ evidence ] }

/// The cotangent buffer `buf` of an array of extents `dims`, when the reverse sweep's first use of it adds
/// ONE number to every cell and every later use reads it. `buf` starts at zero.
let private uniformCotangent (ctx: Ctx) (dims: int list) (buf: string) (reverse: NStmt list) : NStmt list option =
    let b = Set.singleton buf
    match reverse |> List.tryFindIndex (mentions b) with
    | None -> None
    | Some at ->
        let before, rest = List.splitAt at reverse
        match wholeNest dims rest.Head with
        | None -> None
        | Some (ks, body) ->
            let adds, others = body |> List.partition (mentions b)
            match adds with
            | [ NAssign (l, { Kind = ExprKind.ExprBinOp (_, OpAdd, l', ({ Kind = ExprKind.ExprVar s } as value)) }) ]
                when isCell buf ks l && isCell buf ks l' && s <> buf && not (List.contains s ks)
                     && not (body |> List.exists (fun st -> Set.contains s (stmtTargets st))) ->
                let u = fresh ctx "__gu"
                // 0.0 + s, the sum each cell of the buffer held
                let bind = NLet (u, false, add (wLit ctx.Width 0.0) value)
                let rec nest ks dims (inner: NStmt list) =
                    match ks, dims with
                    | k :: ks, n :: dims -> [ NFor (k, iLit 0L, iLit (int64 n), nest ks dims inner) ]
                    | _ -> inner
                let kept = if others.IsEmpty then [] else nest ks dims others
                rest.Tail |> traverseO (replaceInStmt buf (v u)) |> Option.map (fun tail -> before @ [ bind ] @ kept @ tail)
            | _ -> None

/// The forward statements, cotangent declarations and reverse statements of a gradient, with whole sums
/// written as folds. `arrayDims` are the static extents of the function's arrays; `result` the names the
/// returned value reads.
let internal foldWholeSums (rc: RevCtx) (result: Set<string>)
                           (forward: NStmt list) (cots: NStmt list) (reverse: NStmt list) : NStmt list * NStmt list * NStmt list =
    if not (adFoldEnabled ()) then (forward, cots, reverse) else
    let ctx = rc.Ctx
    // 1. cotangents that are one number
    let cots, reverse =
        rc.Dims |> Map.toList |> List.fold (fun (cots, reverse) (a, dims) ->
            let buf = dName a
            // (a parameter's buffer is the caller's; a declared one starts at zero)
            let declared = cots |> List.filter (function NLet (n, _, _) -> n = buf | _ -> false)
            if declared.Length <> 1 || dims.IsEmpty || Set.contains buf result then (cots, reverse) else
            match uniformCotangent ctx dims buf reverse with
            | Some reverse' ->
                record rc.Fname $"`{a}` is only summed: its cotangent is one number, not a buffer of {List.fold (*) 1 dims} cells"
                (cots |> List.filter (function NLet (n, _, _) -> n <> buf | _ -> true), reverse')
            | None -> (cots, reverse)) (cots, reverse)
    // 2. replayed sums that nothing reads: `for ks { red += d(ks) }` in the reverse sweep, `red` dead behind it
    let rec dropDead (ss: NStmt list) =
        match ss with
        | [] -> []
        | s :: rest ->
            let rest = dropDead rest
            let dead =
                rc.Dims |> Map.exists (fun d dims ->
                    match wholeNest dims s with
                    | Some (ks, [ NAssign ({ Kind = ExprKind.ExprVar red }, _) as step ]) ->
                        sumStep red ks step = Some d && Set.contains d rc.FreshLocals && Set.contains red rc.FreshLocals
                        && not (Set.contains red rc.Arrays) && not (Set.contains red result)
                        && not (rest |> List.exists (mentions (Set.singleton red)))
                    | _ -> false)
            if dead then rest else s :: rest
    let reverse = dropDead reverse
    // 3. forward sums as folds
    let rec folds (ss: NStmt list) =
        match ss with
        | (NLet (red, _, init) as decl) :: loop :: rest when not (Set.contains red rc.Arrays) ->
            let others = List.append rest reverse
            let source =
                rc.Dims |> Map.toSeq |> Seq.tryPick (fun (d, dims) ->
                    match wholeNest dims loop with
                    | Some (ks, [ step ]) when dims.Length = 1 && sumStep red ks step = Some d && Set.contains d rc.Arrays -> Some d
                    | _ -> None)
            (match source with
             // (assigned nowhere else, so an immutable `let` says the same)
             | Some d when not (others |> List.exists (fun s -> Set.contains red (stmtTargets s))) ->
                 record rc.Fname $"the forward sum over `{d}` is a fold again: its licence and its fusion with the map that makes `{d}` are kept"
                 NLet (red, false, syn (ExprReduce (v d, syn (ExprSection OpAdd), Some init, None))) :: folds rest
             | _ -> decl :: folds (loop :: rest))
        | s :: rest -> s :: folds rest
        | [] -> []
    (folds forward, cots, reverse)
