// STREAMED KEY GROUPING TO AGGREGATE (round 4 wave 4, lane H item H2 / ST08,
// gap G129): plan rule `stream-group-aggregate v1`, gate
// BLADE_STREAM_GROUP_AGG (opt-in: an optimizer gate with a mirror).
//
// A KEY grouping over a STREAMED rank-1 variable (`let g = group_by(A, gk)`,
// `A` bound with `|> z.stream`) is emitted as a windowed scatter into the
// CSR pool (CodeGenBinding, ungated): the pool is the grouped array's only
// copy of the values. When the grouped array is NOT an output -- a print
// selection excludes it -- and its only readers are top-level bindings whose
// WHOLE value is the per-group fold `method_for(g) <@> lambda(r) -> reduce(r,
// k[, s]) |> compute`, even the pool is a temporary: the same windowed pass
// advances one STATE per group per fold instead (bounded state: ngroups
// cells per fold), in source order -- rows ascending within each group, the
// pool's order -- so every group's chain is the stored row's chain.
//
// ADMISSION (fail closed, the first failed condition recorded):
//   * A is a streamed provider read (rank 1), gk a named single grouping;
//   * a print selection is set and excludes g; no other module names g; no
//     callable, type or side table names g;
//   * every reader of g is a top-level binding whose whole value is the map
//     above: one array operand g, no Reynolds, the kernel one parameter whose
//     body is exactly `reduce(r, k[, s])` over that parameter;
//   * k resolves to a capture-free, closed pure total two-parameter kernel
//     (Optimize.totalScalarOver) with no team / device request; the state,
//     both parameters, the result and the element ONE scalar type;
//   * the seed is a literal, or absent only when the grouping has no empty
//     group (dynamic keys: every group holds its first row);
//   * STRICT FIRST: the stored row fold keeps the serial chain in this build
//     -- an integer builtin `+` / `*`, a kernel with no reorder licence, or
//     BLADE_FP_REPRO=1; a LICENSED float fold declines (the stored row's
//     licensed form is the lane tree, which a per-row chain does not
//     reproduce).
// Every state update happens at g's site, where the stored program reads the
// stream and gathers the pool; the folds' kernels are pure and total and
// their seeds literals, so evaluating them there instead of at each fold's
// site is unobservable. C++ only (the LLVM lane does not build streamed
// provider reads; the program falls back to C++). The interpreter runs the
// as-written tree (it reads the variable resident).
module Blade.OptimizeStreamGroup

open Blade.Types
open Blade.IR
open Blade.OptimizeGates

type StreamFold = {
    Id: IRId
    Name: string
    Kernel: IRExpr
    Seed: IRExpr option
}

type StreamGroupAggPlan = {
    GroupById: IRId
    GroupByName: string
    Folds: StreamFold list
}

module StreamGroupAggTable =
    open System.Threading
    let private cell = new AsyncLocal<Map<IRId, StreamGroupAggPlan>>()
    let private get () = match box cell.Value with null -> Map.empty | _ -> cell.Value
    // the handshake: the C++ emission of g took the state form (its folds adopt the states)
    let private emittedCell = new AsyncLocal<Set<IRId>>()
    let reset () = cell.Value <- Map.empty; emittedCell.Value <- Set.empty
    let record (p: StreamGroupAggPlan) = cell.Value <- Map.add p.GroupById p (get ())
    let tryGroupBy (id: IRId) : StreamGroupAggPlan option = Map.tryFind id (get ())
    let markEmitted (id: IRId) = emittedCell.Value <- Set.add id (match box emittedCell.Value with null -> Set.empty | _ -> emittedCell.Value)
    let emitted (id: IRId) = match box emittedCell.Value with null -> false | _ -> Set.contains id emittedCell.Value
    let tryFold (id: IRId) : (StreamGroupAggPlan * StreamFold) option =
        get () |> Map.toSeq |> Seq.map snd
        |> Seq.tryPick (fun p -> p.Folds |> List.tryFind (fun f -> f.Id = id) |> Option.map (fun f -> (p, f)))

/// OPT-IN: BLADE_STREAM_GROUP_AGG=1|on plans it; unset / 0 / off = the pool
/// (the windowed scatter). Read per call.
let streamGroupAggEnabled () = Blade.Toolchain.envFlag Blade.Knobs.streamGroupAgg false

let private printSelectionNames () : Set<string> option = Blade.PrintSelection.names ()

// ---- the stream group aggregate's admission, the named checks (cleanup K9) --
// A check answers Ok or Error (the decline text: the first one is the
// verdict); the plan and each fold run their checks in order in one
// `admission { }` block, in the order the ladder it replaces tested them.

/// No binding or function is spelled with `__sga` (the state form's names).
let private sgaNoStateSpelling (spelled: string option) : Result<unit, string> =
    match spelled with
    | Some n -> Error $"a binding or function of the module is spelled with `__sga` (`{n}`), a name the state form would emit beside it"
    | None -> Ok ()

/// No callable reads g.
let private sgaNoCallableReader (reader: IRCallable option) : Result<unit, string> =
    match reader with
    | Some f -> Error $"a callable (`{f.SourceName}`) reads g (v1 plans top-level folds only)"
    | None -> Ok ()

/// No type extent names g.
let private sgaNoTypeReader (reader: IRBinding option) : Result<unit, string> =
    match reader with
    | Some r -> Error $"g is named inside a type extent (in `{r.Name}`)"
    | None -> Ok ()

/// The fold kernel: capture-free, two parameters, no team / device request.
let private sgaFoldKernelPlain (notPlain: bool) (f: StreamFold) : Result<unit, string> =
    if notPlain then Error $"`{f.Name}`: the fold kernel is not a capture-free two-parameter kernel without a team / device request" else Ok ()

/// The fold kernel is a closed, pure, total scalar.
let private sgaFoldKernelTotal (total: bool) (f: StreamFold) : Result<unit, string> =
    if not total then Error $"`{f.Name}`: the fold kernel is not a closed, pure, total scalar" else Ok ()

/// The state, the kernel's parameters and result and the element are one scalar type.
let private sgaOneScalarType (mixed: bool) (f: StreamFold) : Result<unit, string> =
    if mixed then Error $"`{f.Name}`: the state, the kernel's parameters and result and the element are not one scalar type" else Ok ()

/// The fold's seed: a literal, or none over a grouping without empty groups.
let private sgaSeed (noEmptyGroups: bool) (f: StreamFold) : Result<unit, string> =
    match f.Seed with
    | Some (IRLit _) -> Ok ()
    | Some _ -> Error $"`{f.Name}`: the seed is not a literal"
    | None when not noEmptyGroups -> Error $"`{f.Name}`: an unseeded fold over a grouping that may hold empty groups (positional / EnumIdx keys, or a floating key that may be NaN): BL8003 stays at the fold"
    | None -> Ok ()

/// The fold keeps the serial chain in this build (exact integer, repro, or unlicensed).
let private sgaSerialChain (serial: bool) (f: StreamFold) : Result<unit, string> =
    if serial then Ok ()
    else Error $"`{f.Name}` is LICENSED in this build (the stored row's fold is the lane tree, which a per-row chain does not reproduce); BLADE_FP_REPRO=1 or an unlicensed kernel keeps the serial chain"

let planStreamGroupAggregate (programFuncs: IRCallable list) (programBindingNames: string list) (foreignRefs: Set<IRId>) (modul: IRModule) : unit =
    let funcs = (modul.Functions @ programFuncs) |> List.distinctBy _.Id |> List.map (fun f -> (f.Id, f)) |> Map.ofList
    let resolve (k: IRExpr) = match k with IRVar (fid, _) -> Map.tryFind fid funcs | _ -> None
    let decide (subject: string) (outcome: Blade.Effects.DecisionOutcome) (evidence: string list) =
        Blade.Effects.Decisions.record
            { Blade.Effects.Rule = "stream-group-aggregate"; Version = 1
              Span = declSpanOf subject; Subject = subject
              Outcome = outcome; Evidence = evidence }
    let builtinOp (c: IRCallable) : IRBinOp option =
        match c.Params, c.Body with
        | [ p0; p1 ], IRBinOp (_, op, IRVar (a, _), IRVar (b, _), _)
            when (match op with IRAdd | IRMul -> true | _ -> false)
                 && ((a = p0.VarId && b = p1.VarId) || (a = p1.VarId && b = p0.VarId)) -> Some op
        | _ -> None
    // `foldReorderLicensed`'s rule, restated (as join-aggregate restates it)
    let licensed (c: IRCallable) =
        let vetoed =
            c.IsRepro
            || (match c.Body with
                | CallOfNamed (fid, _, _, _) -> (match Map.tryFind fid funcs with Some g -> g.IsRepro | None -> false)
                | _ -> false)
        not vetoed && (c.IsCommutative || not c.CommGroups.IsEmpty || (builtinOp c).IsSome)
    let scalarOf (t: IRType) = match stripUnits t with IRTScalar et -> Some et | _ -> None
    let enabled = streamGroupAggEnabled ()
    let selection = printSelectionNames ()
    let refsOf (e: IRExpr) = collectVarRefsIR e
    for b in modul.Bindings do
        match b.Value with
        | IRGroupBy (IRVar (aId, aTy), IRVar (gkId, gkTy))
            when (Map.tryFind aId modul.ProviderReads |> Option.exists _.Streamed) ->
            let gid, gname = b.Id, b.Name
            let refsG (e: IRExpr) = Set.contains gid (refsOf e)
            let elemEt =
                match stripUnits aTy with
                | ArrayElem a when a.IndexTypes.Length = 1 -> scalarOf a.ElemType
                | _ -> None
            let noEmptyGroups =
                match gkTy with
                | IRTGroupKeys (outer, _, enumValues) ->
                    (match outer.Extent, enumValues with
                     | IRLit (IRLitInt _), _ -> false   // positional: groups 0 .. N-1, empty ones included
                     | _, Some _ -> false               // EnumIdx: every declared member, empty ones included
                     | _ ->
                         // dynamic: a group exists because a row holds its key --
                         // only for keys equal to themselves. A FLOATING key may be
                         // NaN, which never equals itself: the CSR then leaves an
                         // EMPTY bucket whose unseeded fold is BL8003 at the fold
                         // (wave 6 lane b, Codex R0 round 19d5e4b8). Every key
                         // operand must be integer-, Bool- or string-typed.
                         let keyOps =
                             modul.Bindings |> List.tryPick (fun kb ->
                                 if kb.Id <> gkId then None
                                 else match kb.Value with IRGroupKeys ks -> Some ks | _ -> None)
                         let exactKey (e: IRExpr) =
                             match stripUnits (typeOf e) with
                             | ArrayElem a ->
                                 (match scalarOf a.ElemType with
                                  | Some (ETInt64 | ETInt32 | ETBool) -> true
                                  | _ -> (match stripUnits a.ElemType with IRTScalar ETString -> true | _ -> false))
                             | _ -> false
                         match keyOps with
                         | Some ks when not ks.IsEmpty -> ks |> List.forall exactKey
                         | _ -> false)
                | _ -> false
            let readers = modul.Bindings |> List.filter (fun r -> r.Id <> gid && (Blade.Optimize.bindingPayload modul r |> List.exists refsG))
            // a reader is `method_for(g) <@> lambda(r) -> reduce(r, k[, s])`, whole value, |> compute
            let foldOf (r: IRBinding) : Result<StreamFold, string> =
                let info =
                    match r.Value with
                    | IRCompute (IRApplyCombinator info) -> Some info
                    | _ -> None
                match info with
                // wave 6 lane b, Codex class-closure round (continuation
                // 93d4a24e): a DEFERRED fold binding (no `|> compute`) was
                // admitted and adopted as an ordinary array, losing the deferred
                // forcing / print bookkeeping (a later `sort(sums, ..)` under a
                // print selection naming it became BL7004); v1 admits only the
                // computed spelling
                | None when (match r.Value with IRApplyCombinator _ -> true | _ -> false) ->
                    Error $"`{r.Name}` is a DEFERRED per-group map (no `|> compute`): adopting the states would bypass its deferred forcing and print protocol (v1 admits the computed spelling only)"
                | None -> Error $"`{r.Name}` reads g other than as a whole-binding per-group fold (`method_for(g) <@> lambda(r) -> reduce(r, k[, s])`)"
                | Some info ->
                match info.Arrays, resolve (fst (peelReynolds info.Kernel)) with
                | [ IRVar (v, _) ], Some kc when v = gid && not info.HasReynolds && kc.Captures.IsEmpty ->
                    (match kc.Params, kc.Body with
                     | [ p ], ReduceOfNamed (rv, _, k, seed) when rv = p.VarId ->
                         if Set.contains p.VarId (refsOf k) || (seed |> Option.exists (fun s -> Set.contains p.VarId (refsOf s))) then
                             Error $"`{r.Name}`: the fold kernel or seed reads the group row"
                         else Ok { Id = r.Id; Name = r.Name; Kernel = k; Seed = seed }
                     | _ -> Error $"`{r.Name}`: the per-group kernel is not exactly `reduce(r, k[, s])` over its row")
                | _ -> Error $"`{r.Name}`: not a capture-free map over g alone"
            let foldWhy (f: StreamFold) : string option =
                match resolve f.Kernel with
                | None -> Some $"`{f.Name}`: the fold kernel does not resolve to a callable"
                | Some c ->
                    let types = c.RetType :: (c.Params |> List.map _.Type) |> List.map scalarOf
                    admission {
                        do! sgaFoldKernelPlain (c.Params.Length <> 2 || not c.Captures.IsEmpty || c.IsOmpParallel || c.IsCudaKernel || c.IsMpiParallel) f
                        do! sgaFoldKernelTotal (Blade.Optimize.totalScalarOver c.Params c.Body) f
                        do! sgaOneScalarType (elemEt.IsNone || types |> List.exists (fun t -> t <> elemEt)) f
                        do! sgaSeed noEmptyGroups f
                        // (before K9 this test was evaluated even when the seed failed,
                        // and discarded: it reads the kernel and the build flags only)
                        do! sgaSerialChain (let exactInt = (match elemEt with Some (ETInt64 | ETInt32) -> true | _ -> false) && (builtinOp c).IsSome
                                            exactInt || Blade.Toolchain.fpReproEnabled () || not (licensed c)) f }
                    |> declineOf
            let folds = readers |> List.map foldOf
            let fnReader = modul.Functions |> List.tryFind (fun f -> refsG f.Body || (Blade.Optimize.embeddedExtentExprs f.Body |> List.exists refsG))
            let typeReader =
                modul.Bindings |> List.tryFind (fun r ->
                    (Blade.Optimize.irTypeExtentExprs r.Type @ (Blade.Optimize.bindingPayload modul r |> List.collect Blade.Optimize.embeddedExtentExprs))
                    |> List.exists refsG)
            // the arm's emitted names (`__sga<id>_state` / `_first` / `_k`,
            // `<g>__sga_n`) are not allocated against the user's: a binding or
            // function spelled with `__sga` (`let __sga14_state = 42`, or
            // `let _g__sga_n = 42` beside a grouping `_g`, which the user-name
            // rename skips as `_`-prefixed) redeclared one in main and g++
            // refused the program (round 4 wave 9, lane A, A4, Codex 0219820a)
            // -- fail closed: such a module keeps the pool form. PROGRAM-WIDE
            // (round 4 wave 10, lane a, A3, Codex 5161db13): the modules share
            // one C++ `main` scope, so an IMPORTER's `let __sga14_state = 42.0`
            // beside an imported module's state form redeclared it too (these
            // late-minted names are not owned by the C++ name table, gap G268)
            let sgaSpelled =
                (modul.Bindings |> List.map _.Name)
                @ programBindingNames
                @ ((modul.Functions @ programFuncs) |> List.collect (fun f -> [ f.Name; f.SourceName ]))
                |> List.tryFind (fun n -> not (isNull n) && n.Contains "__sga")
            let why =
                admission {
                    do! require enabled "disabled by BLADE_STREAM_GROUP_AGG"
                    do! sgaNoStateSpelling sgaSpelled
                    do! require elemEt.IsSome "the streamed values are not a rank-1 scalar variable"
                    do! require selection.IsSome "g is printed (no print selection excludes it): its rows are an output"
                    do! require (not (Blade.PrintSelection.mayName selection.Value gname)) "the print selection names g: its rows are an output"
                    do! require (not (foreignRefs.Contains gid)) "another module names g"
                    do! sgaNoCallableReader fnReader
                    do! sgaNoTypeReader typeReader
                    do! require (not readers.IsEmpty) "no fold reads g"
                    do! noProblem (folds |> List.tryPick (function Error e -> Some e | Ok _ -> None))
                    do! noProblem (folds |> List.choose (function Ok f -> Some f | Error _ -> None) |> List.tryPick foldWhy) }
                |> declineOf
            let okFolds = folds |> List.choose (function Ok f -> Some f | Error _ -> None)
            let evidence =
                [ $"g = group_by over the STREAMED `{(Map.find aId modul.ProviderReads).VarName}` with a key grouping (windowed reads at g's site)"
                  (match okFolds with
                   | [] -> "folds: none"
                   | fs -> "per-group folds advanced in the windowed pass: " + (fs |> List.map (fun f -> $"`{f.Name}`") |> String.concat ", "))
                  "order: rows ascending within each group (the CSR pool's order), each group's chain from its seed (unseeded: the group's first row; dynamic keys only, so no group is empty)"
                  "parties: the fold kernels capture-free, closed pure total (Optimize.totalScalarOver), seeds literals; every state update at g's site, where the stored program gathers the pool; nothing else moves"
                  "state: ngroups cells per fold instead of the pool's n cells"
                  "llvm lane: streamed provider reads are not built there (C++ fallback)" ]
            match why with
            | Some w -> decide gname (Blade.Effects.Declined w) evidence
            | None ->
                StreamGroupAggTable.record { GroupById = gid; GroupByName = gname; Folds = okFolds }
                decide gname Blade.Effects.Applied evidence
        | _ -> ()
