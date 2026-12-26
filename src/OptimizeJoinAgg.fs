// JOIN TO AGGREGATE (round 4 wave 4, lane D item D2; plan card PM23;
// streaming plan section 5.3 "Join to aggregate"): plan rule
// `join-aggregate v1`, gate BLADE_JOIN_AGG (an optimizer gate).
//
// The hash equijoin (`hash-join v1`, Optimize.planEquiJoin) already skips the
// six N x M passes and keeps J STORED (its compact buffer, in the compound's
// lex order: left-major / right-minor) over a cardinality-only index. When J
// is not an OUTPUT and its only readers are folds and extents, J's storage is
// itself a temporary: this plan keeps the CSR over the right keys and the
// counting pass (|J| for `extents(J)` and the empty test) at J's site, emits
// NO relation buffer, and has each fold re-walk the probe at its OWN site,
// feeding `pk(a1[i], b1[j])` into its state in exactly J's order -- the same
// pair sequence, the same chain from the same seed.
//
// ADMISSION (fail closed, the first failed condition recorded):
//   * the hash-join plan for J applied (its census: every use of J is
//     `extents(J)` or `reduce(J, k[, s])` with k resolved, capture-free, pure
//     and total, plus printing; the four sources stored and never assigned
//     through their alias chains; pk write-free, capture-free, pure total);
//   * J is NOT printed: a print selection (`BLADE_PRINT` / `--print`) is set
//     and excludes J (the rows of a printed J are an output), and no other
//     module names J;
//   * every fold of J is the WHOLE value of a top-level binding (a fold inside
//     an expression, a function body or a kernel declines);
//   * every fold keeps the SERIAL chain in this build: an integer builtin
//     `+` / `*` (exact under any association), or a kernel with no reorder
//     licence, or a reproducible build (BLADE_FP_REPRO=1): a LICENSED float
//     fold declines -- its stored-J form is the K-lane tree, which a per-pair
//     chain does not reproduce.
// ONE WALK: J's site runs the CSR build and the counting pass (its BL8005 size
// checks included), and that pass also feeds every fold whose seed is a literal
// or absent (`Shared`): pk once per pair, all their chains side by side. Kernels
// are closed, pure and total, so nothing observable moves; the BL8003 of an
// unseeded fold (|J| = 0) is still raised at the fold's own site. A fold with
// another seed walks the probe again at its site, where its seed is evaluated.
// The CSR lives to the last such fold, or is freed with the counting pass.
//
// LANES: C++ only, like the hash join (the LLVM lane refuses the rank-2
// compound and falls back to C++). The interpreter runs the as-written tree.
module Blade.OptimizeJoinAgg

open Blade.Types
open Blade.IR
open Blade.OptimizeGates
open Blade.OptimizePlans

module JoinAggTable =
    let private get () = (plans ()).JoinAgg
    let record (p: JoinAggPlan) = updatePlans (fun q -> { q with JoinAgg = Map.add p.JoinId p (get ()) })
    let tryJoin (id: IRId) : JoinAggPlan option = Map.tryFind id (get ())
    let tryFold (id: IRId) : JoinAggPlan option =
        get () |> Map.toSeq |> Seq.map snd |> Seq.tryFind (fun p -> List.contains id p.Folds)
    let elidedBy (id: IRId) : JoinAggPlan option =
        get () |> Map.toSeq |> Seq.map snd |> Seq.tryFind (fun p -> List.contains id p.Elided)

/// DEFAULT ON since round 4 wave 7 (lane B, B3): the fresh class-closure round
/// of the census class (Codex) found no member after the wave-4 members (a J
/// read in a type extent, a source written between J and a fold) and the
/// wave-6 one (a qualified print selection, now the shared
/// PrintSelection.mayName); measured at N 40,009 x M 20,011 (J ~ 2.0 M cells):
/// peak working set 21.6 -> 6.4 MB, time unchanged. Unset / 1 / on plans it;
/// 0 / off = J stays stored (the hash join's relation buffer). Read per call.
let joinAggEnabled () = Blade.Toolchain.envFlag Blade.Knobs.joinAgg true

let private printSelectionNames () : Set<string> option = Blade.PrintSelection.names ()

/// Does a print selection name this binding? An IMPORTED module's bindings
/// are qualified AFTER this plan runs (`Lib.J`), so an entry matches by its
/// last dotted segment too (fail closed: any module's `J` counts; round 4
/// wave 6 class-closure round -- `--print Lib.J` read a never-built buffer).
let private selects (names: Set<string>) (name: string) : bool = Blade.PrintSelection.mayName names name

// ---- the join aggregate's admission, the named checks (cleanup K9) ----------
// A check answers Ok or Error (the decline text: the first one is the
// verdict); planJoinAggregate runs them in order in one `admission { }`
// block, in the order the ladder it replaces tested them.

/// No selection member over J (a mask, the compound) is printed.
let private jaSelectionMemberUnprinted (printed: string option) : Result<unit, string> =
    match printed with
    | Some n -> Error $"the selection member `{n}` (a mask over J or the compound over it) is printed: its cells are an output"
    | None -> Ok ()

/// A named mask over J is read by its selection only.
let private jaMaskReadBySelectionOnly (reader: (string * string) option) : Result<unit, string> =
    match reader with
    | Some (mask, by) -> Error $"the mask `{mask}` over J is read by `{by}` (only its selection may read it)"
    | None -> Ok ()

/// No callable reads J.
let private jaNoCallableReader (reader: IRCallable option) : Result<unit, string> =
    match reader with
    | Some f -> Error $"a callable (`{f.SourceName}`) reads J (v1 plans top-level folds only)"
    | None -> Ok ()

/// No type extent names J.
let private jaNoTypeReader (reader: string option) : Result<unit, string> =
    match reader with
    | Some where -> Error $"J is named inside a type extent (in `{where}`): the ordinary renderers would read its absent buffer"
    | None -> Ok ()

/// Nothing between J and its last fold writes.
let private jaNoWriterBetween (writer: IRBinding option) : Result<unit, string> =
    match writer with
    | Some w -> Error $"`{w.Name}`, between J and its last fold, may write (the shared write analysis): the probe re-reads the four sources at each fold"
    | None -> Ok ()

/// Every reader of J is a whole-binding fold or an extent.
let private jaFoldOrExtentReadersOnly (others: IRBinding list) : Result<unit, string> =
    if not others.IsEmpty then Error $"`{others.Head.Name}` reads J (or a selection over it) other than as a whole-binding fold or an extent" else Ok ()

let planJoinAggregate (programFuncs: IRCallable list) (foreignRefs: Set<IRId>) (modul: IRModule) : unit =
    let funcs = (modul.Functions @ programFuncs) |> List.distinctBy _.Id |> List.map (fun f -> (f.Id, f)) |> Map.ofList
    let resolve (k: IRExpr) = match k with IRVar (fid, _) -> Map.tryFind fid funcs | _ -> None
    let decide (subject: string) (outcome: Blade.Effects.DecisionOutcome) (evidence: string list) =
        Blade.Effects.Decisions.record
            { Blade.Effects.Rule = "join-aggregate"; Version = 1
              Span = declSpanOf subject; Subject = subject
              Outcome = outcome; Evidence = evidence }
    let builtinOp (c: IRCallable) : IRBinOp option =
        match c.Params, c.Body with
        | [ p0; p1 ], IRBinOp (_, op, IRVar (a, _), IRVar (b, _), _)
            when (match op with IRAdd | IRMul -> true | _ -> false)
                 && ((a = p0.VarId && b = p1.VarId) || (a = p1.VarId && b = p0.VarId)) -> Some op
        | _ -> None
    // `foldReorderLicensed`'s rule (CodeGenExprSupport), restated as the
    // group-aggregate plan restates it: a `where repro` kernel (or the eta
    // wrapper of one) vetoes.
    let licensed (c: IRCallable) =
        let vetoed =
            c.IsRepro
            || (match c.Body with
                | CallOfNamed (fid, _, _, _) -> (match Map.tryFind fid funcs with Some g -> g.IsRepro | None -> false)
                | _ -> false)
        not vetoed && (foldClauseLicensed c || (builtinOp c).IsSome)
    let enabled = joinAggEnabled ()
    let selection = printSelectionNames ()
    let llvmNote = "llvm lane: the rank-2 compound is refused there (C++ fallback), as for the hash join"
    for jp in Blade.OptimizeEquiJoin.EquiJoinTable.all () do
        let jid, jname = jp.CompoundId, jp.CompoundName
        if not (modul.Bindings |> List.exists (fun b -> b.Id = jid)) then () else
        let refsJ (e: IRExpr) = Set.contains jid (collectVarRefsIR e)
        // ST15 (lane H, G128): the payload predicate. A mask over J (`let keep
        // = mask(J, p)`) and the compound over it (`compound(J, keep)`, or
        // `compound(J, mask(J, p))` inline) are the SELECTION; a fold over the
        // selection walks the probe and feeds only the pairs whose payload p
        // keeps -- the selected cells in J's lex order, the same chain.
        let maskOfJ : Map<IRId, IRExpr> =
            modul.Bindings |> List.choose (fun b ->
                match b.Value with
                | IRMask (IRVar (s, _), p) when s = jid -> Some (b.Id, p)
                | _ -> None) |> Map.ofList
        let selections : Map<IRId, IRExpr> =
            modul.Bindings |> List.choose (fun b ->
                match Map.tryFind b.Id modul.CompoundInits with
                | Some (IRVar (d, _), IRVar (k, _)) when d = jid && maskOfJ.ContainsKey k -> Some (b.Id, maskOfJ[k])
                | Some (IRVar (d, _), IRMask (IRVar (s, _), p)) when d = jid && s = jid -> Some (b.Id, p)
                | _ -> None) |> Map.ofList
        let derived = Set.union (maskOfJ |> Map.toSeq |> Seq.map fst |> Set.ofSeq) (selections |> Map.toSeq |> Seq.map fst |> Set.ofSeq)
        let family = Set.add jid derived
        let refsDerived (e: IRExpr) = not (Set.isEmpty (Set.intersect derived (collectVarRefsIR e)))
        let refsFamily (e: IRExpr) = not (Set.isEmpty (Set.intersect family (collectVarRefsIR e)))
        let nameOf (id: IRId) = modul.Bindings |> List.tryFind (fun b -> b.Id = id) |> Option.map _.Name |> Option.defaultValue "?"
        // every reader of J, top level and callables
        let extentOnly (e: IRExpr) =
            // every reference to J sits inside an `extents(J, d)`
            let stripped = mapIRExpr (function IRExtent (IRVar (id, _), _) when id = jid -> IRLit (IRLitInt 0L) | x -> x) e
            not (refsJ stripped)
        let readers =
            modul.Bindings |> List.filter (fun b -> not (family.Contains b.Id) && (Blade.Optimize.bindingPayload modul b |> List.exists refsFamily))
        // A fold is a binding whose WHOLE value is `reduce(J, k[, s])` and whose
        // seed (and every side payload) names J only inside `extents(J)`: a seed
        // folding J again would read J's absent buffer (fable review, fix 1).
        // A fold over a SELECTION names no member of the family in its kernel,
        // seed or side payload (the selection's count is not built: v1).
        let sidePayload (b: IRBinding) =
            Blade.Optimize.bindingPayload modul b |> List.filter (fun e -> not (obj.ReferenceEquals(e, b.Value)))
        let foldOnly (b: IRBinding) =
            match b.Value with
            | ReduceOfNamed (id, _, k, seed) when id = jid ->
                extentOnly k && (seed |> Option.forall extentOnly)
                && not (refsDerived k) && not (seed |> Option.exists refsDerived)
                && (sidePayload b |> List.forall (fun e -> extentOnly e && not (refsDerived e)))
            | ReduceOfNamed (id, _, k, seed) when selections.ContainsKey id ->
                not (refsFamily k) && not (seed |> Option.exists refsFamily)
                && (sidePayload b |> List.forall (refsFamily >> not))
            | _ -> false
        let folds, others = readers |> List.partition foldOnly
        let others = others |> List.filter (fun b -> not (Blade.Optimize.bindingPayload modul b |> List.forall (fun e -> extentOnly e && not (refsDerived e))))
        // a named mask is read by its selection(s) only (a second reader --
        // a mask over it, a keyed read -- stays with the stored form)
        let maskReader =
            maskOfJ |> Map.toSeq |> Seq.tryPick (fun (k, _) ->
                modul.Bindings
                |> List.tryFind (fun b ->
                    b.Id <> k && not (selections.ContainsKey b.Id && (match Map.tryFind b.Id modul.CompoundInits with Some (_, IRVar (m, _)) -> m = k | _ -> false))
                    && (Blade.Optimize.bindingPayload modul b |> List.exists (fun e -> Set.contains k (collectVarRefsIR e))))
                |> Option.map (fun b -> (nameOf k, b.Name)))
        // the payload predicate: closed, pure and total (it runs on every pair
        // at each fold's site instead of on every cell at the mask's site)
        // EVERY elided member's predicate -- each named mask over J (one no
        // selection reads included: it is elided too, Codex round 1) and each
        // inline selection's
        let predicateWhy =
            Seq.append (Map.toSeq maskOfJ) (Map.toSeq selections) |> Seq.tryPick (fun (sid, p) ->
                match resolve p with
                | Some c when c.Captures.IsEmpty && c.Params.Length = 1 && not c.IsOmpParallel && not c.IsCudaKernel && not c.IsMpiParallel
                              && Blade.Optimize.totalScalarOver c.Params c.Body -> None
                | _ -> Some $"the payload predicate of `{nameOf sid}` (a mask over J or a selection) is not a resolved, capture-free, pure total scalar of one parameter")
        let fnReader = modul.Functions |> List.tryFind (fun f -> refsFamily f.Body)
        // J named inside ANY type extent (a range bound, a declared type, a
        // binding type): the ordinary renderers would read J's absent buffer
        // there (Codex review round 1, finding 1). The members of the family
        // are checked the same way; a fold over a selection is checked on its
        // kernel, seed and type (the selection's own compound index type names
        // its mask -- the index a stored selection would build at its site).
        let typeReader =
            modul.Bindings |> List.tryFind (fun b ->
                if derived.Contains b.Id then false
                else
                let payloadTypes =
                    match b.Value with
                    | ReduceOfNamed (id, _, k, seed) when selections.ContainsKey id ->
                        (k :: Option.toList seed @ sidePayload b) |> List.collect Blade.Optimize.embeddedExtentExprs
                    | _ -> Blade.Optimize.bindingPayload modul b |> List.collect Blade.Optimize.embeddedExtentExprs
                (Blade.Optimize.irTypeExtentExprs b.Type @ payloadTypes)
                |> List.exists refsFamily)
            |> Option.map _.Name
            |> Option.orElse (modul.Functions |> List.tryFind (fun f -> Blade.Optimize.embeddedExtentExprs f.Body |> List.exists refsFamily) |> Option.map _.SourceName)
            |> Option.orElse (modul.Types |> List.tryPick (fun td ->
                match td with
                | IRTDAlias (n, t) when Blade.Optimize.irTypeExtentExprs t |> List.exists refsFamily -> Some $"type {n}"
                | _ -> None))
        let familyPrinted =
            match selection with
            | Some names -> derived |> Seq.tryFind (fun id -> selects names (nameOf id))
            | None -> derived |> Seq.tryHead
        // the four sources must hold from J's site to the last fold: no binding
        // in between may write ANYTHING (the shared write analysis; a callee
        // writing through a `mut` parameter is a write -- Codex round 1, finding 2)
        let writes = Blade.Optimize.scheduleMayWriteIn programFuncs modul
        let arr = List.toArray modul.Bindings
        let jIdx = arr |> Array.findIndex (fun b -> b.Id = jid)
        let lastFold = folds |> List.map (fun b -> arr |> Array.findIndex (fun x -> x.Id = b.Id)) |> List.fold max jIdx
        let writer =
            arr[jIdx + 1 .. lastFold] |> Array.tryFind (fun b ->
                // the payload AND every executable extent it or its type carries
                // (a write in a range bound -- Codex round 2)
                let payload = Blade.Optimize.bindingPayload modul b
                (payload @ Blade.Optimize.irTypeExtentExprs b.Type @ (payload |> List.collect Blade.Optimize.embeddedExtentExprs))
                |> List.exists writes)
        let floatFold =
            folds |> List.exists (fun b -> match stripUnits b.Type with IRTScalar (ETFloat64 | ETFloat32) -> true | _ -> false)
        let contractOff =
            Blade.Knobs.fpContractOff ()
        let strictWhy (b: IRBinding) : string option =
            match b.Value with
            | IRReduce (_, k, _) ->
                (match resolve k with
                 | None -> Some $"the fold `{b.Name}`'s kernel does not resolve to a callable"
                 | Some c ->
                     let exactInt =
                         (match stripUnits b.Type with IRTScalar (ETInt64 | ETInt32 | ETNat32 | ETNat64) -> true | _ -> false)
                         && (builtinOp c).IsSome
                     if exactInt || Blade.Toolchain.fpReproEnabled () || not (licensed c) then None
                     else Some $"the fold `{b.Name}` is LICENSED in this build (its stored-J form is the K-lane tree, which a per-pair chain does not reproduce); BLADE_FP_REPRO=1 or an unlicensed kernel keeps the serial chain")
            | _ -> Some $"`{b.Name}` is not a fold"
        let why =
            admission {
                do! require enabled "disabled by BLADE_JOIN_AGG"
                do! require selection.IsSome "J is printed (no print selection excludes it): its rows are an output"
                do! require (not (selects selection.Value jname)) "the print selection names J: its rows are an output"
                do! require (not (foreignRefs.Contains jid)) "another module names J"
                do! jaSelectionMemberUnprinted (familyPrinted |> Option.map nameOf)
                do! require (not (derived |> Seq.exists foreignRefs.Contains)) "another module names a mask over J or the compound over it"
                do! jaMaskReadBySelectionOnly maskReader
                do! noProblem predicateWhy
                do! jaNoCallableReader fnReader
                do! jaNoTypeReader typeReader
                do! jaNoWriterBetween writer
                do! require (not (floatFold && not contractOff)) "a float fold under contraction (BLADE_FP_CONTRACT is not off): the probe hands pk's value straight to the fold, so g++ may fuse the pair product into the fold's add where the stored J rounded it first"
                do! jaFoldOrExtentReadersOnly others
                do! require (not folds.IsEmpty) "no fold reads J (its storage is already only what printing would read)"
                do! noProblem (folds |> List.tryPick strictWhy) }
            |> declineOf
        let evidence =
            [ $"J = the equijoin of `{jp.LeftKeyName}` and `{jp.RightKeyName}` (hash-join v1: CSR over the right keys, counting pass at J's site)"
              (match folds with
               | [] -> "folds: none"
               | fs -> "folds fed straight from the probe: " + (fs |> List.map (fun b -> $"`{b.Name}`") |> String.concat ", "))
              "order: left-major / right-minor (the compound's lex order), every pair, duplicates on both sides kept -- the stored J's cell sequence; each fold's chain from its own seed (unseeded: the first pair's value, BL8003 at the fold when |J| = 0)"
              "parties: the four sources stored and never assigned (hash-join v1's census); pk and every fold kernel pure, total, write-free (hash-join v1's census); seeds evaluated at their folds' own sites; nothing moves"
              "contraction: a float fold reads pk's value straight from the probe, so under the default -ffp-contract=fast g++ may fuse the pair's product into the fold's add where the stored J rounded it first; bit identity with the stored form is the BLADE_FP_REPRO=1 BLADE_FP_CONTRACT=off build (the differential gates' pin), as for every contraction difference"
              "cost: one walk of the probe counts J and feeds every fold with a literal seed or none (pk once per pair); a fold with another seed walks the probe again at its site, and the CSR (right side) lives to the last such fold"
              llvmNote ]
            @ (if selections.IsEmpty then []
               else
                   let sels = selections |> Map.toSeq |> Seq.map (fun (id, _) -> $"`{nameOf id}`") |> String.concat ", "
                   [ $"payload predicate (H1, ST15): the selection(s) {sels} over J are never stored -- a fold over one feeds only the pairs whose payload its predicate keeps, in J's lex order (the stored selection's cell sequence); the predicate is closed, pure and total, so evaluating it per pair at each fold's site instead of per cell at the mask's site is unobservable; the masks' bit buffers and the selections' compact buffers and indexes are never built" ])
        match why with
        | Some w -> decide jname (Blade.Effects.Declined w) evidence
        | None ->
            let filtered =
                folds |> List.choose (fun b ->
                    match b.Value with
                    | ReduceOfNamed (id, _, _, _) when selections.ContainsKey id -> Some (b.Id, selections[id])
                    | _ -> None) |> Map.ofList
            // WALKER: whitelist -- a literal, through negation and casts; default false = "not a literal", safe because the fold then walks the probe at its own site, where its seed is evaluated
            let rec literalSeed (e: IRExpr) =
                match e with
                | IRLit _ -> true
                | IRUnaryOp ((IRNeg | IRCast _), x) -> literalSeed x
                | _ -> false
            let shared =
                folds |> List.choose (fun b ->
                    match b.Value with
                    | IRReduce (_, k, seed) when seed |> Option.forall literalSeed -> Some (b.Id, k, seed, b.Type)
                    | _ -> None)
            JoinAggTable.record { JoinId = jid; JoinName = jname; Folds = folds |> List.map _.Id
                                  Filtered = filtered; Elided = Set.toList derived; Shared = shared }
            decide jname Blade.Effects.Applied evidence
