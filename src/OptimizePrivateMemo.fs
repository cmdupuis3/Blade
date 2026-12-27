// PRIVATE-MEMO v1 -- THE PLAN (decision-6 round; the owner's decision of 2026-12-09, lead ruling L13; design:
// survey S5 Part B.7, with the lead's three corrections of the same day). Rule `private-memo v1`, gate
// BLADE_PRIVATE_MEMO (default on).
//
// A deferred MODULE map that callable bodies (named functions, lambdas, block-local functions: L12, L14)
// evaluate PRIVATELY -- every call that executes a forcing read evaluates the whole map again today -- is
// evaluated ONCE, lazily at its first executed private forcing use, and kept in one slot per alias class, held
// to the end of main (L16), whenever nothing can write the storage the map reads. Never printed because of the
// memo: the print set stays the module-level forcing use's.
//
// This file decides, per top-level deferred map, `applied` or `declined -- <first failed condition>`, and
// writes the admitted maps into the plan table (`OptimizePlans.OptimizerPlans.PrivateMemo`). The C++ and LLVM
// lanes emit the slot for every applied map (they read the table through the API below) and the interpreter keeps
// one too (its session memo); an applied map is one whose memo is unobservable: no value, print set or failing
// statement changes with BLADE_PRIVATE_MEMO=0.
//
// THE ADMISSION, in order (an `admission { }` block, one decline text each):
//   1. the gate is on;
//   2. the binder is a top-level deferred MAP of this module or a top-level alias of one (one slot per alias
//      class); a block-local map, a deferred value that is not a map (a choice, a guard, a tuple) and a map
//      another module names decline (the last two recorded only when a callable names them);
//   3. some callable body evaluates it privately: a use of a covered kind (not a fused fold, not a static
//      extent) inside a callable that runs -- referenced anywhere: called, passed, or in a KERNEL slot (the
//      owner's decision, lead ruling L18: a kernel reads privately, through a capture or by name; the use records
//      the traversals the callable is a kernel of);
//   4. the producer writes nothing (`scheduleMayWriteIn`, following named deferred values through every let);
//   5. THE BORROW JUDGMENT answers for the map (the owner's decision, lead ruling L19): the program passed it, so
//      no write reaches the storage the map reads between its binding and its last use; the plan reads the
//      judgment's own published tables (OptimizePlans.BorrowJudgmentFacts) to check that the map is one of its
//      borrowers and that every private use the memo serves is a USE of the map for it; no facts, no borrower,
//      or a private use the judgment does not count: declined (fail closed);
//   6. a private use reachable from a PARALLEL body (an omp kernel, a traversal holding one, what they call,
//      callbacks through `callbackTable`, deferred and code-carrying bindings and lets they name): DECLINED
//      under a cuda kernel (device-visible storage is not designed); otherwise ADMITTED with the fill mode it
//      needs (L18): `locked` (a lazy fill under a critical section at the first executing read; a failing fill
//      aborts there). Serial-only uses: `lazy`. An mpi kernel is not a team here: each rank is its own process
//      with its own slot, filled lazily like the reference reading;
//  6b. THE EAGER FILL (lead ruling L30), whatever 6 chose: when the WHOLE fill is total (`binderTotal`:
//      `Blade.IRTotality.auditModuleMap` over the map's kernel and, the same way, over every deferred value its
//      producer reads, every operand proved stored, arrays walked together proved equal in length:
//      `OptimizeStorage.coIterationAgrees`) the mode is `eager` -- the slot is filled at the map's
//      binding, in or out of a team, and no use tests a flag (the old `before-team` mode is subsumed);
//   7. memory: always admitted; the record states the slot's size and that it is held to the end of main.
//
// The shared analyses (`scheduleMayWriteIn`, the borrow judgment, `IRTotality`) are the
// only proofs of "nothing writes", "stored" and "cannot fail" used here; every unknown answers the fail-closed
// way.
module Blade.OptimizePrivateMemo

open Blade.Types
open Blade.IR
open Blade.OptimizeGates
open Blade.OptimizeAnalysis
open Blade.OptimizePlans

/// The `blade plan` rule name.
[<Literal>]
let RuleName = "private-memo"

// ---- THE READ API (the C++ and LLVM emitter groups) ----------------------------

let private table () = (plans ()).PrivateMemo

/// The plan of an admitted map, by the id of ANY member of its alias class
/// (`None`: the map is not memoized -- evaluate it privately, as today).
let planFor (id: IRId) : PrivateMemoPlan option = Map.tryFind id (table ())

/// Is `id` (any member of an admitted alias class) memoized?
let isMemoized (id: IRId) : bool = Map.containsKey id (table ())

/// Every admitted map once (by its root), in id order.
let allPlans () : PrivateMemoPlan list =
    table () |> Map.toList |> List.map snd |> List.distinctBy _.MapId |> List.sortBy _.MapId

/// Does a use of this kind read the slot IN PLACE (true) or must the emitter
/// hand out a COPY of it (false: the value escapes or becomes writable)?
let readsInPlace (kind: PrivateMemoUseKind) : bool =
    match kind with
    | MemoEscapes _ -> false
    | _ -> true

/// Must a whole-array hand-out of map `id` inside callable `callable` be a
/// COPY of the slot? True when some private use of the map in that callable
/// escapes (returned whole, bound, copied, assigned, stored, a view, an
/// argument of a writing / storage-returning / unresolved callee).
let mustCopyIn (id: IRId) (callable: IRId) : bool =
    match planFor id with
    | None -> false
    | Some p -> p.Uses |> List.exists (fun u -> u.Callable = callable && not (readsInPlace u.Kind))

/// How map `id`'s slot is filled (None: not memoized).
let fillModeOf (id: IRId) : PrivateMemoFillMode option = planFor id |> Option.map _.FillMode

/// The fill mode's name in the record.
let fillModeName (m: PrivateMemoFillMode) : string =
    match m with
    | MemoFillLazy -> "lazy"
    | MemoFillEager -> "eager"
    | MemoFillLocked -> "locked"

let private recordPlan (p: PrivateMemoPlan) =
    updatePlans (fun ps ->
        let mutable m = ps.PrivateMemo
        for id in p.AliasClass do m <- Map.add id p m
        { ps with PrivateMemo = m })

let private record (subject: string) (spanName: string) (outcome: Blade.Effects.DecisionOutcome) (evidence: string list) =
    Blade.Effects.Decisions.record
        { Blade.Effects.Rule = RuleName; Version = 1
          Span = declSpanOf spanName; Subject = subject
          Outcome = outcome; Evidence = evidence }

// ---- small readings ------------------------------------------------------------

/// Under every `|> compute` wrapper.
let private stripComputes (e: IRExpr) : IRExpr =
    let mutable x = e
    let mutable go = true
    while go do
        match x with
        | IRCompute inner -> x <- inner
        | _ -> go <- false
    x

/// A binder value's final form: through `|> compute` wrappers and its let chain
/// (IRLift hoists a map's inline operands into lets ahead of the map).
let private finalForm (v: IRExpr) : IRExpr = stripComputes (snd (Blade.IRLift.peelLetChain (stripComputes v)))

/// The map forms (an array-valued traversal of a kernel): what "a deferred map" means here.
let private isMapForm (e: IRExpr) : bool =
    match e with
    | IRApplyCombinator _ | IRComposeApply _ | IRFunctorMap _ -> true
    | _ -> false

let private formName (e: IRExpr) : string =
    match e with
    | IRChoice _ -> "a choice (`<|>`)"
    | IRGuard _ -> "a guard"
    | IRFallback _ -> "a fallback (`<|:>`)"
    | IRTuple _ -> "a deferred tuple"
    | IRZip _ -> "a co-iteration value"
    | _ -> "a deferred value that is not a map"

let private isArrayType (t: IRType) : bool =
    match stripUnits t with
    | ArrayElem _ -> true
    | _ -> false

/// A type with no array storage, judged fail closed (an unreadable type holds storage).
let private storageFree (t: IRType) : bool =
    try holdsNoStorage t
    with ex when not (Blade.Failure.mustSurface ex) -> false


/// The cells of a dense array type whose every extent is a literal (the cost
/// model's `cellsOf` on that case: the product of extent^rank); None otherwise.
let private plainStaticCells (t: IRType) : int64 option =
    match stripUnits t with
    | ArrayElem at when not at.IsVirtual ->
        let mutable acc = Some 1L
        for ix in at.IndexTypes do
            match acc, ix.IxKind, ix.Symmetry, ix.Extent with
            | Some a, IxKPlain, SymNone, IRLit (IRLitInt n) ->
                let mutable v = a
                for _ in 1 .. max 1 ix.Rank do
                    v <- (try Checked.(*) v n with :? System.OverflowException -> -1L)
                acc <- (if v < 0L then None else Some v)
            | _ -> acc <- None
        acc
    | _ -> None
/// The bytes of one cell of an array type's element (None: no plain width).
let private elemBytes (t: IRType) : int64 option =
    match stripUnits t with
    | ArrayElem at ->
        match Blade.IRTotality.scalarElem at.ElemType with
        | Some (ETFloat64 | ETInt64 | ETComplex64) -> Some 8L
        | Some (ETFloat32 | ETInt32 | ETNat32) -> Some 4L
        | Some ETComplex128 -> Some 16L
        | Some ETBool -> Some 1L
        | _ -> None
    | _ -> None

/// Is dimension `dim` of an array type a static literal extent?
let private staticExtentAt (t: IRType) (dim: int) : bool =
    match stripUnits t with
    | ArrayElem at when dim >= 0 && dim < at.IndexTypes.Length ->
        (match at.IndexTypes[dim].Extent with
         | IRLit (IRLitInt _) -> true
         | _ -> false)
    | _ -> false

let private kindText (k: PrivateMemoUseKind) : string =
    match k with
    | MemoPositionalRead -> "positional read"
    | MemoRunTimeExtent -> "run-time extent read"
    | MemoOperand -> "traversal operand"
    | MemoArgument -> "whole-array argument read in place"
    | MemoFusedFold -> "fused fold (not covered: it stores nothing)"
    | MemoEscapes why -> $"escaping use, a copy of the slot ({why})"

/// A use v1 covers (one the lanes evaluate as the WHOLE map privately today).
let private covered (k: PrivateMemoUseKind) : bool =
    match k with
    | MemoFusedFold -> false
    | _ -> true

let private namesText (names: string list) = names |> List.map (fun n -> $"`{n}`") |> String.concat ", "

// ---- the planner ---------------------------------------------------------------

/// One candidate: the alias class (root first), what to call it, where it sits.
type private Candidate =
    { Members: IRId list
      Subject: string
      SpanName: string
      /// Some reason when condition 2 declines it.
      NotTopMap: string option
      /// The root binding (a top-level candidate only).
      Root: IRBinding option }

/// The facts one module's admissions share. The eager part is ONE walk of every
/// root (binding payloads, callable bodies, the extents they carry); everything
/// only some admissions ask for is lazy.
type private ModuleFacts =
    { Modul: IRModule
      ProgramFuncs: IRCallable list
      ForeignRefs: Set<IRId>
      Bindings: IRBinding[]
      IndexOf: Map<IRId, int>
      DeferredIds: Set<IRId>
      Callables: IRCallable list
      FuncById: Map<IRId, IRCallable>
      /// Every id a callable's body, the extents it carries, its parameter /
      /// return / capture types and its capture list name.
      CallableRefs: System.Collections.Generic.Dictionary<IRId, System.Collections.Generic.HashSet<IRId>>
      /// Every id anything in the module names (bodies and module payloads).
      Referenced: System.Collections.Generic.HashSet<IRId>
      /// Per binding: the ids its payload (and its carried extents and type) names.
      PayloadRefs: Lazy<System.Collections.Generic.HashSet<IRId>[]>
      /// EVERY let (module payloads and callable bodies) -> what its value names.
      /// No let is judged to carry no code: a use of any let is followed to
      /// everything its value names (fail closed, condition 6's reach).
      LetLinks: Lazy<System.Collections.Generic.Dictionary<IRId, System.Collections.Generic.HashSet<IRId>>>
      /// A let whose value is a plain name -> that name.
      LetAliases: Map<IRId, IRId>
      /// A callable -> the traversals it is a KERNEL of, by the callable holding each (None = main).
      KernelOf: Lazy<Map<IRId, IRId option list>>
      PrivatelyExecuted: IRCallable -> bool }

/// The ids an expression names, added to `acc` (one walk, no intermediate sets).
let private addRefs (acc: System.Collections.Generic.HashSet<IRId>) (e: IRExpr) =
    iterIRExpr (fun n -> match n with IRVar (id, _) -> acc.Add id |> ignore | _ -> ()) e

let private buildFacts (programFuncs: IRCallable list) (foreignRefs: Set<IRId>) (others: IRModule list) (modul: IRModule) (deferredIds: Set<IRId>) : ModuleFacts =
    let bindings = List.toArray modul.Bindings
    let mutable indexOf : Map<IRId, int> = Map.empty
    for i in 0 .. bindings.Length - 1 do indexOf <- Map.add bindings[i].Id i indexOf
    let indexOf = indexOf
    // this module's callables first, then the program's others (each once)
    let seenFn = System.Collections.Generic.HashSet<IRId>()
    let callablesAcc = ResizeArray<IRCallable>()
    for c in modul.Functions do if seenFn.Add c.Id then callablesAcc.Add c
    for c in programFuncs do if seenFn.Add c.Id then callablesAcc.Add c
    let callables = List.ofSeq callablesAcc
    let mutable funcById : Map<IRId, IRCallable> = Map.empty
    for c in callables do funcById <- Map.add c.Id c funcById
    let funcById = funcById
    let referenced = System.Collections.Generic.HashSet<IRId>()
    let letAliases = System.Collections.Generic.Dictionary<IRId, IRId>()
    // one walk per root: the ids it names, and the lets that alias a name
    let walkRoot (acc: System.Collections.Generic.HashSet<IRId>) (e: IRExpr) =
        iterIRExpr (fun n ->
            match n with
            | IRVar (id, _) -> acc.Add id |> ignore
            | IRLet (id, IRVar (a, _), _) -> letAliases[id] <- a
            | _ -> ()) e
    let callableRefs = System.Collections.Generic.Dictionary<IRId, System.Collections.Generic.HashSet<IRId>>()
    for c in callables do
        let acc = System.Collections.Generic.HashSet<IRId>()
        walkRoot acc c.Body
        for x in embeddedExtentExprs c.Body do addRefs acc x
        for prm in c.Params do
            for x in irTypeExtentExprs prm.Type do addRefs acc x
        for x in irTypeExtentExprs c.RetType do addRefs acc x
        for cap in c.Captures do
            for x in irTypeExtentExprs cap.Type do addRefs acc x
            acc.Add cap.Id |> ignore
        referenced.UnionWith acc
        callableRefs[c.Id] <- acc
    for b in bindings do
        for r in bindingPayload modul b do
            walkRoot referenced r
            for x in embeddedExtentExprs r do addRefs referenced x
        for x in irTypeExtentExprs b.Type do addRefs referenced x
    let payloadRefs =
        lazy (
            bindings |> Array.map (fun b ->
                let acc = System.Collections.Generic.HashSet<IRId>()
                for r in bindingPayload modul b do
                    addRefs acc r
                    for x in embeddedExtentExprs r do addRefs acc x
                for x in irTypeExtentExprs b.Type do addRefs acc x
                acc))
    let letLinks =
        lazy (
            let links = System.Collections.Generic.Dictionary<IRId, System.Collections.Generic.HashSet<IRId>>()
            let note (root: IRExpr) =
                iterIRExpr (fun n ->
                    match n with
                    | IRLet (id, v, _) ->
                        let acc = System.Collections.Generic.HashSet<IRId>()
                        addRefs acc v
                        links[id] <- acc
                    | _ -> ()) root
            for b in bindings do
                for r in bindingPayload modul b do note r
            for c in callables do note c.Body
            links)
    let mutable letAliasMap : Map<IRId, IRId> = Map.empty
    for kv in letAliases do letAliasMap <- Map.add kv.Key kv.Value letAliasMap
    let letAliases = letAliasMap
    // a name -> the callable it denotes (through top-level aliases and lets that alias a name)
    let byId = bindings |> Array.map (fun b -> (b.Id, b)) |> Map.ofArray
    let callableIdOf (id: IRId) : IRId option =
        let mutable cur = id
        let mutable result = None
        let mutable steps = 0
        let mutable go = true
        while go && steps < 256 do
            steps <- steps + 1
            if funcById.ContainsKey cur then
                result <- Some cur
                go <- false
            else
                match Map.tryFind cur byId with
                | Some { Value = IRVar (next, _) } -> cur <- next
                | _ ->
                    match Map.tryFind cur letAliases with
                    | Some next -> cur <- next
                    | None -> go <- false
        result
    // KERNEL SLOTS (lead ruling L18): a callable named in a position that is not
    // the head or an argument of a call -- a map / fold kernel, a join leg, a
    // composition or functor stage, a sort / group_by key -- as a child of the
    // traversal's node or a grandchild (a loop object's kernel under its apply),
    // by the callable holding the traversal (None = main's top level). Only an
    // applied plan's record and uses need it: lazy.
    let kernelOf =
        lazy (
            let acc = System.Collections.Generic.Dictionary<IRId, Set<IRId option>>()
            let scanKernels (container: IRId option) (root: IRExpr) =
                iterIRExpr (fun n ->
                    let inCall (parent: IRExpr) (k: IRExpr) =
                        match parent with
                        | IRApp (h, args, _) -> obj.ReferenceEquals (h, k) || args |> List.exists (fun a -> obj.ReferenceEquals (a, k))
                        | _ -> false
                    let note (parent: IRExpr) (k: IRExpr) =
                        match k with
                        | IRVar (id, _) when not (inCall parent k) ->
                            match callableIdOf id with
                            | Some cid -> acc[cid] <- Set.add container (match acc.TryGetValue cid with | true, s -> s | _ -> Set.empty)
                            | None -> ()
                        | _ -> ()
                    match n with
                    | IRLet _ | IRVar _ -> ()
                    | _ ->
                        for k in childrenOf n do
                            note n k
                            match k with
                            | IRObjectFor _ | IRMethodFor _ -> for g in childrenOf k do note k g
                            | _ -> ()) root
            for b in bindings do
                for r in bindingPayload modul b do scanKernels None r
            // an importer's top-level code may use this module's function as a kernel
            for o in others do
                for b in o.Bindings do
                    for r in bindingPayload o b do scanKernels None r
            for c in callables do scanKernels (Some c.Id) c.Body
            acc |> Seq.map (fun kv -> (kv.Key, Set.toList kv.Value)) |> Map.ofSeq)
    // every callable that runs, however it is reached (L18: a call, a callback,
    // a kernel slot, a stage: all read privately): every callable something
    // names. (A let or binding that carries code names its callables inside the
    // same roots, so following it adds nothing.) `referenced` holds this
    // module's payloads and every callable body of the program; a callable that
    // only ANOTHER module's top-level code names (an imported library function
    // called from the importer's bindings) runs too: `foreignRefs` holds what
    // the other modules' payloads and bodies name.
    let privatelyExecuted (c: IRCallable) = referenced.Contains c.Id || foreignRefs.Contains c.Id
    { Modul = modul; ProgramFuncs = programFuncs; ForeignRefs = foreignRefs
      Bindings = bindings; IndexOf = indexOf; DeferredIds = deferredIds
      Callables = callables; FuncById = funcById; CallableRefs = callableRefs; Referenced = referenced
      PayloadRefs = payloadRefs; LetLinks = letLinks; LetAliases = letAliases; KernelOf = kernelOf
      PrivatelyExecuted = privatelyExecuted }

/// Does a set of names meet the members?
let private namesAny (refs: System.Collections.Generic.HashSet<IRId>) (members: Set<IRId>) =
    members |> Set.exists refs.Contains

/// The uses of the class `members` in callable `c`'s body, each classified
/// (condition 3 and the in-place / copy split). Every occurrence of a member
/// not in a listed read position is an ESCAPING use (fail closed).
let private classifyUses (resolve: IRExpr -> IRCallable option) (summary: IRCallable -> WriteProvenance)
                         (members: Set<IRId>) (c: IRCallable) : PrivateMemoUseKind list =
    let isM (e: IRExpr) =
        match e with
        | IRVar (id, _) -> members.Contains id
        | _ -> false
    let out = ResizeArray<PrivateMemoUseKind>()
    let mutable total = 0
    let mutable placed = 0
    let place (k: PrivateMemoUseKind option) =
        placed <- placed + 1
        k |> Option.iter out.Add
    let scalarResult (t: IRType) = storageFree t
    let argKind (head: IRExpr) (pos: int) : PrivateMemoUseKind =
        match resolve head with
        | None -> MemoEscapes "a whole-array argument of a callee that does not resolve"
        | Some callee ->
            let writes =
                (try (summary callee).Params.Contains pos
                 with ex when not (Blade.Failure.mustSurface ex) -> true)
                || List.contains pos (Blade.Types.MutParamTable.positions callee.Id)
            if writes then MemoEscapes $"a whole-array argument of `{callee.SourceName}`, which may write it"
            elif not (storageFree callee.RetType) then
                MemoEscapes $"a whole-array argument of `{callee.SourceName}`, which returns storage (it may hand the array back)"
            else MemoArgument
    if isM c.Body then place (Some (MemoEscapes "returned whole"))
    for r in c.Body :: embeddedExtentExprs c.Body do
        iterIRExpr (fun n ->
            if isM n then total <- total + 1
            match n with
            | IRIndex (a, _, _) when isM a ->
                let scalar = (try scalarResult (typeOf n) with ex when not (Blade.Failure.mustSurface ex) -> false)
                place (Some (if scalar then MemoPositionalRead else MemoEscapes "a partial subscript (a view of the map's storage)"))
            | IRContains (a, _) when isM a -> place (Some MemoPositionalRead)
            | IRExtent ((IRVar (_, ty) as a), dim) when isM a ->
                place (if staticExtentAt ty dim then None else Some MemoRunTimeExtent)
            | IRRank a when isM a -> place None
            | IRReduce (a, _, _) when isM a -> place (Some MemoFusedFold)
            | IRProdSum es ->
                for e in es do
                    if isM e then place (Some MemoOperand)
            | IRApplyCombinator info ->
                for a in info.Arrays do
                    if isM a then place (Some MemoOperand)
            | IRApp (h, args, rt) ->
                if isM h then
                    place (Some (if scalarResult rt then MemoPositionalRead else MemoEscapes "a partial application (a view of the map's storage)"))
                args |> List.iteri (fun i a -> if isM a then place (Some (argKind h i)))
            | IRLet (_, v, _) when isM v -> place (Some (MemoEscapes "bound by a let (a name the body may write or return)"))
            | IRCompute a when isM a -> place (Some (MemoEscapes "copied (`|> compute`: a `__bfa` helper's by-value return, one copy per call in v1, L22)"))
            | IRAssign (_, v) when isM v -> place (Some (MemoEscapes "assigned"))
            | _ -> ()) r
    // the root occurrence was counted by the walk too
    for _ in 1 .. (total - placed) do
        out.Add(MemoEscapes "a whole-array value in another position (returned, a branch value, a tuple or struct member)")
    List.ofSeq out

/// A summary of the uses for the record: "2 positional reads in `f`; ...".
let private usesText (containerName: IRId option -> string) (uses: PrivateMemoUse list) : string =
    let where (u: PrivateMemoUse) =
        match u.KernelOf with
        | [] -> $"`{u.CallableName}`"
        | ks -> $"""`{u.CallableName}` (kernel of a traversal {ks |> List.map containerName |> String.concat ", "})"""
    uses
    |> List.groupBy (fun u -> (where u, kindText u.Kind))
    |> List.map (fun ((callable, kind), us) -> $"{us.Length} x {kind} in {callable}")
    |> String.concat "; "

/// THE FAST PATH (most modules): no callable names any candidate, so every
/// top-level map's verdict is known without the module's facts -- the gate,
/// another module naming it, or condition 3 -- and no plan is written. Its
/// records (exactly the ones the full path writes: a non-map or a block-local
/// map no callable names is not recorded there either) are built only when a
/// decision collector is installed (`blade plan`). A plain loop per callable,
/// kept apart from the full path so a program that takes it never compiles that.
let private writeFastRecords (foreignRefs: Set<IRId>) (modul: IRModule) (deferredIds: Set<IRId>) (enabled: bool) : unit =
    let byId0 = modul.Bindings |> List.map (fun b -> (b.Id, b)) |> Map.ofList
    let classes0 = Blade.IRLift.deferredAliasClasses modul.Bindings deferredIds
    let seen = System.Collections.Generic.HashSet<IRId>()
    for b in modul.Bindings do
        if deferredIds.Contains b.Id && isArrayType b.Type then
            let cls = match Map.tryFind b.Id classes0 with Some c -> c | None -> [ b.Id ]
            if seen.Add cls.Head then
                let root = byId0[cls.Head]
                if isMapForm (finalForm root.Value) then
                    let foreign = cls |> List.filter foreignRefs.Contains
                    let why =
                        if not enabled then "disabled by BLADE_PRIVATE_MEMO"
                        elif not foreign.IsEmpty then
                            let names = foreign |> List.map (fun id -> match Map.tryFind id byId0 with Some x -> x.Name | None -> $"__v{id}")
                            $"`{root.Name}` is named by another module ({namesText names}; v1 plans the maps of one module only)"
                        else $"no callable body evaluates `{root.Name}` privately"
                    record root.Name root.Name (Blade.Effects.Declined why) []

/// Does some callable name one of `candidateIds` (its body, the extents it
/// carries, its types, its captures)? One `existsIRExpr` per root.
let private someCallableNames (candidateIds: System.Collections.Generic.HashSet<IRId>) (callables: IRCallable list) : bool =
    let test (n: IRExpr) = match n with IRVar (id, _) -> candidateIds.Contains id | _ -> false
    let mutable hit = false
    // the capture lists and the bodies first (one walk each) ...
    for c in callables do
        if not hit then
            for cap in c.Captures do
                if candidateIds.Contains cap.Id then hit <- true
            if not hit && existsIRExpr test c.Body then hit <- true
    // ... then the extents the bodies and the types carry
    if not hit then
        for c in callables do
            if not hit then
                for x in embeddedExtentExprs c.Body do
                    if not hit && existsIRExpr test x then hit <- true
                for prm in c.Params do
                    for x in irTypeExtentExprs prm.Type do
                        if not hit && existsIRExpr test x then hit <- true
                for x in irTypeExtentExprs c.RetType do
                    if not hit && existsIRExpr test x then hit <- true
                for cap in c.Captures do
                    for x in irTypeExtentExprs cap.Type do
                        if not hit && existsIRExpr test x then hit <- true
    hit
/// An applied record's evidence (built only when a decision collector is installed).
let private appliedEvidence (nameOf: IRId -> string) (plan: PrivateMemoPlan) (cells: Result<int64, string>)
                            (closureWhy: string) (parallelLine: string) (storageLine: string) : string list =
    let us = plan.Uses
    let slotLine =
        match cells, plan.ElemBytes with
        | Ok c, Some b ->
            let total = (try Some (Checked.(*) c b) with :? System.OverflowException -> None)
            let size = match total with Some t -> $"{t} bytes" | None -> "more than 2^63 bytes"
            $"slot: {c} cells x {b} bytes = {size}, held to the end of main (v1)"
        | Ok c, None -> $"slot: {c} cells of an element of no plain width, held to the end of main (v1)"
        | Error why, _ -> $"slot: a run-time extent ({why}), held to the end of main (v1)"
    let containerName (c: IRId option) =
        match c with
        | Some cid -> $"in `{nameOf cid}`"
        | None -> "at main's top level"
    let forceLine =
        match plan.ModuleForceAt with
        | Some bid -> $"shared with the module-level force at `{nameOf bid}` (it prints the map, as today)"
        | None -> "no module-level force: the slot is filled only by private uses and never printed"
    let classLine =
        if plan.AliasClass.Length > 1 then [ $"one slot for the alias class {namesText (plan.AliasClass |> List.map nameOf)}" ] else []
    let escapes = us |> List.filter (fun u -> not (readsInPlace u.Kind))
    [ (if plan.FillMode = MemoFillEager then $"one slot (fill mode eager), filled at the map's binding and kept; never printed because of the memo"
       else $"one slot (fill mode {fillModeName plan.FillMode}), filled at the first executed private forcing use and kept; never printed because of the memo") ]
    @ classLine
    @ [ $"{us.Length} private use(s): {usesText containerName us}" ]
    @ (if escapes.IsEmpty then [] else [ $"{escapes.Length} use(s) hand out a copy of the slot (the value escapes or becomes writable there)" ])
    @ [ $"the producer writes nothing (scheduleMayWriteIn)"
        closureWhy
        parallelLine
        slotLine
        forceLine
        storageLine
        Blade.CostModel.legalityLine "a write-free producer (scheduleMayWriteIn) whose inputs the borrow judgment keeps unwritten from its binding to its last use, every private use counted (L19), in a program where no write can reach those inputs through storage a callable hands out (L26): every private evaluation reads the same cells, so the first one is all of them" ]

// ---- the storage gate (lead ruling L26) ------------------------------------------
// On master, in every lane, an array a callable returns can BE existing storage
// (`function whole() = arr`, `function pass(x) = x`), and `call() |> compute`
// does not copy it; the borrow judgment treats such a result as detached, so it
// can accept a write that reaches a map's inputs through it while the map is
// still in use, and the memo's proof (L19) would rest on a storage independence
// the runtime does not give. So when some callable may return or expose array
// storage not proved fresh (UnsafeStorageEscape) AND the program holds a write to
// array storage anywhere (MayMutate), EVERY map of the program is declined,
// before the borrow verdict is read. Program-wide, no map-specific exemption.
//
// The census reads the IR this planner sees (after module qualification, before
// every optimizer pass): no callee is inlined and no helper hoisted yet, so a
// callable that returns storage is still a callable here. The private-memo
// helpers lifted later (`__bfr` returns a cell, `__bfa` the by-value copy
// `IRCompute (IRVar d)` of a deferred map) are fresh by this same whitelist.

/// MAY MUTATE: the first write to array storage, named. Every write of the
/// language is an IRAssign somewhere in the IR -- an element write, a whole
/// rebinding, a let-rec buffer's rows (its recursion loop), a `mut` parameter's
/// or a writing kernel's assignments in that callable's body -- or a provider
/// write. A rebinding of a SCALAR name writes no array storage and is not
/// counted. Bodies, binding payloads and the extents they carry are all read.
let private firstArrayWrite (modules: IRModule list) (callables: IRCallable list) : string option =
    let isArrayWrite (n: IRExpr) =
        match n with
        | IRAssign (IRVar (_, ty), _) -> not (storageFree ty)
        | IRAssign _ -> true
        | _ -> false
    let holds (r: IRExpr) =
        existsIRExpr isArrayWrite r || (embeddedExtentExprs r |> List.exists (existsIRExpr isArrayWrite))
    let mutable found : string option = None
    for m in modules do
        if found.IsNone && not m.ProviderWrites.IsEmpty then found <- Some $"a provider write in module `{m.Name}`"
        for b in m.Bindings do
            if found.IsNone && (bindingPayload m b |> List.exists holds) then found <- Some $"a write in `{b.Name}`"
    for c in callables do
        if found.IsNone && holds c.Body then found <- Some $"a write in `{c.SourceName}`"
    found

/// A FRESH result: storage the expression allocates itself, never storage
/// something else names. The base is the shared fresh-pool classification
/// (IR.isFreshPoolFormWith: a computed map or apply, an array literal, an
/// allocating array operation, `|> compute` of one of those, a call of a callable
/// `proved` fresh-returning). Added, each structural: a name of a LOCAL let
/// proved fresh and never rebound nor stored; a deferred module MAP named whole (a
/// callable evaluates it privately into its own storage; under the memo the
/// whole-array use is the `__bfa` by-value copy, L22); `|> compute` of a fresh
/// value; a `let` / `if` / `match` / sequence whose every result is fresh; a tuple
/// or struct whose every member is fresh or holds no storage. Everything else --
/// a module binding, a parameter, a capture, a view, a slice, a partial index, a
/// projection, a closure or loop object, an unknown form -- is not proved fresh.
// WALKER: whitelist -- the forms proved to allocate their own result, with isFreshPoolFormWith as the base; default false = "not proved fresh", safe because the gate then counts the callable as an unsafe storage escape and (with any write in the program) declines every memo
let rec private freshResult (proved: System.Collections.Generic.HashSet<IRId>) (deferredMaps: System.Collections.Generic.HashSet<IRId>)
                            (tainted: System.Collections.Generic.HashSet<IRId>) (localFresh: Set<IRId>) (e: IRExpr) : bool =
    let go = freshResult proved deferredMaps tainted
    let memberFresh (x: IRExpr) = go localFresh x || (try storageFree (typeOf x) with ex when not (Blade.Failure.mustSurface ex) -> false)
    match e with
    | IRVar (id, _) -> localFresh.Contains id || deferredMaps.Contains id
    | IRCompute x -> go localFresh x
    | IRLet (id, v, body) ->
        let fresh = not (tainted.Contains id) && go localFresh v
        go (if fresh then localFresh.Add id else localFresh) body
    | IRIf (_, t, f) -> go localFresh t && go localFresh f
    | IRMatch (_, cases) -> cases |> List.forall (fun cs -> go localFresh cs.Body)
    | IRSequence es -> (match List.tryLast es with Some x -> go localFresh x | None -> false)
    | IRTuple es -> es |> List.forall memberFresh
    | IRStructLit (_, fields) -> fields |> List.forall (fun (_, x) -> memberFresh x)
    | _ -> isFreshPoolFormWith (fun f -> match f with IRVar (fid, _) -> proved.Contains fid | _ -> false) e

/// UNSAFE STORAGE ESCAPE: the first callable that may return or expose array
/// storage not proved fresh, named. A callable whose return type holds no array
/// (a scalar, a Bool, a tuple of scalars) returns none; every other one must be
/// proved fresh-returning, a least fixpoint over calls (a call counts only once its
/// callee is proved, so a recursion without a completed proof stays unproved). A
/// callable that rebinds a name it does not own to array storage it does not
/// prove fresh exposes that storage through the name, and is unsafe too.
type private StorageProof =
    { DeferredMaps: System.Collections.Generic.HashSet<IRId>
      Lets: System.Collections.Generic.Dictionary<IRId, System.Collections.Generic.HashSet<IRId>>
      Tainted: System.Collections.Generic.Dictionary<IRId, System.Collections.Generic.HashSet<IRId>>
      Rebinds: System.Collections.Generic.Dictionary<IRId, ResizeArray<IRId * IRExpr>>
      Holders: IRCallable list
      /// the callables proved fresh-returning (the least fixpoint)
      Proved: System.Collections.Generic.HashSet<IRId> }
let private storageProofOf (modules: IRModule list) (callables: IRCallable list) : StorageProof =
    let deferredMaps = System.Collections.Generic.HashSet<IRId>()
    for m in modules do
        let ids = Blade.IRLift.computeDeferredIds m.Bindings
        for b in m.Bindings do
            if ids.Contains b.Id && isMapForm (finalForm b.Value) then deferredMaps.Add b.Id |> ignore
    // per callable: its lets; the names a whole rebinding writes or whose value
    // is stored by one (such a local is not proved fresh); its array rebindings
    let lets = System.Collections.Generic.Dictionary<IRId, System.Collections.Generic.HashSet<IRId>>()
    let tainted = System.Collections.Generic.Dictionary<IRId, System.Collections.Generic.HashSet<IRId>>()
    let rebinds = System.Collections.Generic.Dictionary<IRId, ResizeArray<IRId * IRExpr>>()
    for c in callables do
        let ls = System.Collections.Generic.HashSet<IRId>()
        let ts = System.Collections.Generic.HashSet<IRId>()
        let rs = ResizeArray<IRId * IRExpr>()
        for r in c.Body :: embeddedExtentExprs c.Body do
            iterIRExpr (fun n ->
                match n with
                | IRLet (id, _, _) -> ls.Add id |> ignore
                | IRAssign (target, v) ->
                    (match target with
                     | IRVar (id, ty) ->
                         ts.Add id |> ignore
                         if not (storageFree ty) then rs.Add((id, v))
                     | _ -> ())
                    addRefs ts v
                | _ -> ()) r
        lets[c.Id] <- ls
        tainted[c.Id] <- ts
        rebinds[c.Id] <- rs
    let holders = callables |> List.filter (fun c -> not (storageFree c.RetType))
    let proved = System.Collections.Generic.HashSet<IRId>()
    let mutable changed = true
    while changed do
        changed <- false
        for c in holders do
            if not (proved.Contains c.Id) && freshResult proved deferredMaps tainted[c.Id] Set.empty c.Body then
                proved.Add c.Id |> ignore
                changed <- true
    { DeferredMaps = deferredMaps; Lets = lets; Tainted = tainted; Rebinds = rebinds; Holders = holders; Proved = proved }
let private firstStorageEscape (modules: IRModule list) (callables: IRCallable list) : string option =
    let sp = storageProofOf modules callables
    let mutable found : string option = None
    for c in sp.Holders do
        if found.IsNone && not (sp.Proved.Contains c.Id) then
            found <- Some $"`{c.SourceName}` may return array storage it does not allocate"
    for c in callables do
        if found.IsNone then
            let owns (id: IRId) = sp.Lets[c.Id].Contains id || (c.Params |> List.exists (fun p -> p.VarId = id))
            for (id, v) in sp.Rebinds[c.Id] do
                if found.IsNone && not (owns id) && not (freshResult sp.Proved sp.DeferredMaps sp.Tainted[c.Id] Set.empty v) then
                    found <- Some $"`{c.SourceName}` rebinds a name it does not own to array storage it does not allocate"
    found

/// THE SHARED FRESH PROOF (review F1): the storage gate's own classification of
/// an operand that allocates its result (freshResult over the least fixpoint of
/// fresh-returning callables), for the borrow judgment's census of the
/// `<operand> |> compute` sites its storage walk answers "fresh" by default
/// (Lowering.borrowUnprovedDetachedSites). One definition: the gate and the
/// census can never disagree on what is proved fresh.
let isProvedFreshOperandIn (modules: IRModule list) (callables: IRCallable list) : IRExpr -> bool =
    // (the least fixpoint over callables is built only for an operand that
    // calls one: freshResult reads `proved` at a call and nowhere else)
    let deferredMaps = System.Collections.Generic.HashSet<IRId>()
    for m in modules do
        let ids = Blade.IRLift.computeDeferredIds m.Bindings
        for b in m.Bindings do
            if ids.Contains b.Id && isMapForm (finalForm b.Value) then deferredMaps.Add b.Id |> ignore
    let noTaint = System.Collections.Generic.HashSet<IRId>()
    let noProof = System.Collections.Generic.HashSet<IRId>()
    let full = lazy (storageProofOf modules callables)
    let callsSome (e: IRExpr) = existsIRExpr (fun n -> match n with IRApp _ | IRAppAt _ -> true | _ -> false) e
    fun e ->
        freshResult noProof deferredMaps noTaint Set.empty e
        || (callsSome e && (let sp = full.Value in freshResult sp.Proved sp.DeferredMaps noTaint Set.empty e))

/// The storage gate for the whole program: Ok the applied record's line, or
/// Error the decline every map of the program takes.
let private storageGateOf (modules: IRModule list) : Result<string, string> =
    let sw = System.Diagnostics.Stopwatch.StartNew()
    let callables =
        let seen = System.Collections.Generic.HashSet<IRId>()
        let acc = ResizeArray<IRCallable>()
        for m in modules do
            for c in m.Functions do
                if seen.Add c.Id then acc.Add c
        List.ofSeq acc
    let verdict =
        match firstArrayWrite modules callables with
        | None -> Ok "storage independence (L26): the program writes no array storage"
        | Some write ->
            match firstStorageEscape modules callables with
            | Some escape ->
                Error $"callable storage independence is unproved and the program may mutate storage ({escape}; {write})"
            | None ->
                // (review F1) the second half: a `<operand> |> compute` the
                // borrow judgment took as detached without proof may hand out
                // existing storage at run time (published with the judgment's
                // facts, whether or not it ran)
                match (plans ()).BorrowFacts |> Option.map _.UnprovedDetached with
                | Some ((site, span) :: _) ->
                    let at = if span.StartLine > 0 then $" at {span.StartLine}:{span.StartCol}" else ""
                    Error $"storage independence is unproved and the program may mutate storage (`{site}`{at} may be existing array storage; {write})"
                | _ -> Ok "storage independence (L26): every callable that returns an array returns storage it allocates, and every computed operand is proved to allocate its result"
    if Blade.Toolchain.envFlag Blade.Knobs.phaseTiming false then
        eprintfn "[phase] private memo storage gate: %d ms" sw.ElapsedMilliseconds
    verdict

/// The full path: the module's facts and every candidate's admission.
let private planModuleFull (programFuncs: IRCallable list) (foreignRefs: Set<IRId>) (others: IRModule list) (modul: IRModule)
                           (deferredIds: Set<IRId>) (blockMaps: (IRId * IRBinding) list) (enabled: bool)
                           (storageGate: Lazy<Result<string, string>>) : unit =
    let swFacts = System.Diagnostics.Stopwatch.StartNew()
    let tUses = System.Diagnostics.Stopwatch()
    let tMay = System.Diagnostics.Stopwatch()
    let tBorrow = System.Diagnostics.Stopwatch()
    let tForce = System.Diagnostics.Stopwatch()
    let f = buildFacts programFuncs foreignRefs others modul deferredIds
    let factsMs = swFacts.ElapsedMilliseconds
    let bindings = f.Bindings
    let byId = bindings |> Array.map (fun b -> (b.Id, b)) |> Map.ofArray
    let nameOf (id: IRId) =
        match Map.tryFind id byId with
        | Some b -> b.Name
        | None ->
            match Map.tryFind id f.FuncById with
            | Some c -> c.SourceName
            | None -> $"__v{id}"
    let namedByCallables = System.Collections.Generic.HashSet<IRId>()
    for kv in f.CallableRefs do namedByCallables.UnionWith kv.Value
    let classes = Blade.IRLift.deferredAliasClasses modul.Bindings deferredIds
    // ---- the candidates ----
    let candidatesAcc = ResizeArray<Candidate>()
    let seenRoots = System.Collections.Generic.HashSet<IRId>()
    for b in bindings do
        if deferredIds.Contains b.Id && isArrayType b.Type then
            let cls = match Map.tryFind b.Id classes with Some cls -> cls | None -> [ b.Id ]
            if seenRoots.Add cls.Head then
                let root = byId[cls.Head]
                let form = finalForm root.Value
                let notMap = if isMapForm form then None else Some (formName form)
                let mutable named = false
                for m in cls do if namedByCallables.Contains m then named <- true
                // a non-map deferred value is recorded only when some callable names it
                if notMap.IsNone || named then
                    let foreign = ResizeArray<IRId>()
                    for m in cls do if foreignRefs.Contains m then foreign.Add m
                    let reason =
                        match notMap with
                        | Some what -> Some $"`{root.Name}` is not a top-level deferred map of this module ({what}; v1 memoizes maps)"
                        | None when foreign.Count > 0 ->
                            Some $"`{root.Name}` is named by another module ({namesText (foreign |> Seq.map nameOf |> List.ofSeq)}; v1 plans the maps of one module only)"
                        | None -> None
                    candidatesAcc.Add { Members = cls; Subject = root.Name; SpanName = root.Name; NotTopMap = reason; Root = Some root }
    for (id, owner) in blockMaps do
        if namedByCallables.Contains id then
            candidatesAcc.Add
                { Members = [ id ]; Subject = $"__v{id} (a block-local map in `{owner.Name}`)"; SpanName = owner.Name
                  NotTopMap = Some $"`__v{id}` is not a top-level deferred map of this module (a map local to the block of `{owner.Name}`; v1 memoizes module maps)"
                  Root = None }
    let candidates = List.ofSeq candidatesAcc
    let candMs = swFacts.ElapsedMilliseconds
    if candidates.IsEmpty then () else
    // ---- the shared analyses, built once, lazily ----
    let callableOfRef (e: IRExpr) : IRCallable option =
        match e with
        | IRVar (id, _) ->
            let mutable cur = id
            let mutable result = None
            let mutable steps = 0
            let mutable go = true
            while go && steps <= bindings.Length do
                steps <- steps + 1
                match Map.tryFind cur f.FuncById with
                | Some c ->
                    result <- Some c
                    go <- false
                | None ->
                    match Map.tryFind cur byId with
                    | Some { Value = IRVar (next, _) } -> cur <- next
                    | _ -> go <- false
            result
        | _ -> None
    let writeFacts = lazy (scheduleFactsWith false programFuncs modul)
    // ONE instance of the shared write facts for condition 4 and the argument split
    // (scheduleMayWriteIn is exprMayWriteWith over exactly these facts)
    let mayWrite = lazy (let fx = writeFacts.Force() in fun (e: IRExpr) -> exprMayWriteWith fx e)
    let summaries = System.Collections.Generic.Dictionary<IRId, WriteProvenance>()
    let summaryOf (c: IRCallable) =
        match summaries.TryGetValue c.Id with
        | true, s -> s
        | _ ->
            let s = callableWriteSummaryWith (writeFacts.Force()) c
            summaries[c.Id] <- s
            s
    let cbTable = lazy (callbackTable callableOfRef f.Callables (modul.Bindings |> List.map (fun b -> (b.Id, b.Value))))
    // ---- condition 6's parallel sites ----
    // (an mpi kernel is not a team: each rank is its own process with its own slot)
    let isTeamKernel (c: IRCallable) = c.IsOmpParallel || c.IsCudaKernel || not c.Parallelism.IsEmpty
    let mutable teamKernelMap : Map<IRId, IRCallable> = Map.empty
    for c in f.Callables do if isTeamKernel c then teamKernelMap <- Map.add c.Id c teamKernelMap
    let teamKernels = teamKernelMap
    // a name in a kernel slot -> the team kernel it denotes (through top-level
    // aliases and code-carrying lets of one name)
    let resolveTeam (id: IRId) : IRId option =
        let mutable cur = id
        let mutable result = None
        let mutable steps = 0
        let mutable go = true
        while go && steps < 256 do
            steps <- steps + 1
            if teamKernels.ContainsKey cur then
                result <- Some cur
                go <- false
            else
                match Map.tryFind cur byId with
                | Some { Value = IRVar (next, _) } -> cur <- next
                | _ ->
                    match Map.tryFind cur f.LetAliases with
                    | Some next -> cur <- next
                    | None -> go <- false
        result
    // (kernel, container) -> the ids the traversal's node names
    let sites =
        lazy (
            let acc = System.Collections.Generic.Dictionary<IRId * IRId option, Set<IRId>>()
            if not teamKernels.IsEmpty then
                let teamOf (e: IRExpr) = match e with IRVar (kid, _) -> resolveTeam kid | _ -> None
                let scan (container: IRId option) (root: IRExpr) =
                    iterIRExpr (fun n ->
                        let heads = match n with IRApp (h, _, _) -> [ h ] | _ -> []
                        let isHead (k: IRExpr) = heads |> List.exists (fun h -> obj.ReferenceEquals (h, k))
                        // the kernel slot is a child (a map's kernel, a fold's kernel, a call
                        // argument) or a grandchild (a loop object's kernel under its apply)
                        let kernelsIn =
                            childrenOf n |> List.collect (fun k ->
                                let own = if isHead k then [] else Option.toList (teamOf k)
                                let below =
                                    childrenOf k |> List.choose (fun g ->
                                        if (match k with IRApp (h, _, _) -> obj.ReferenceEquals (h, g) | _ -> false) then None
                                        else teamOf g)
                                own @ below)
                        if not kernelsIn.IsEmpty then
                            let refs = collectVarRefsIR n
                            for kid in kernelsIn |> List.distinct do
                                let key = (kid, container)
                                acc[key] <- (match acc.TryGetValue key with | true, s -> Set.union s refs | _ -> refs)) root
                for i in 0 .. bindings.Length - 1 do
                    let p = bindingPayload modul bindings[i]
                    for r in p @ (p |> List.collect embeddedExtentExprs) do scan None r
                for c in f.Callables do
                    for r in c.Body :: embeddedExtentExprs c.Body do scan (Some c.Id) r
            acc |> Seq.map (fun kv -> (kv.Key, kv.Value)) |> List.ofSeq)
    // the ids a traversal reaches (callables, deferred and code-carrying
    // bindings, callback candidates), and whether it calls a callback the table
    // cannot resolve (then it may reach anything: fail closed)
    let reachFrom (start: Set<IRId>) : Set<IRId> * bool =
        let seen = System.Collections.Generic.HashSet<IRId>()
        let work = System.Collections.Generic.Stack<IRId>(start)
        let mutable unknown = false
        while work.Count > 0 do
            let id = work.Pop()
            if seen.Add id then
                match Map.tryFind id f.FuncById with
                | Some c ->
                    for r in f.CallableRefs[c.Id] do work.Push r
                    for p in c.Params do
                        if (try isFunctionValuedType p.Type with ex when not (Blade.Failure.mustSurface ex) -> true) then
                            match Map.tryFind p.VarId (cbTable.Force()) with
                            | Some args when not args.IsEmpty ->
                                for a in args do
                                    for r in collectVarRefsIR a do work.Push r
                            | _ -> unknown <- true
                | None ->
                    match Map.tryFind id f.IndexOf with
                    | Some i ->
                        // every binding's payload is followed (fail closed: a value that may
                        // hold code in any form -- an array of closures included -- is reached)
                        for r in f.PayloadRefs.Force()[i] do work.Push r
                    | None ->
                        match f.LetLinks.Force().TryGetValue id with
                        | true, refs -> for r in refs do work.Push r
                        | _ -> ()
        (Set.ofSeq seen, unknown)
    let siteReach =
        lazy (sites.Force() |> List.map (fun ((k, cont), refs) -> ((k, cont), refs, reachFrom (Set.add k refs))))
    let kernelsWithoutSite =
        lazy (
            let withSite = sites.Force() |> List.map (fun ((k, _), _) -> k) |> Set.ofList
            teamKernels |> Map.toList |> List.filter (fun (k, _) -> not (withSite.Contains k))
            |> List.map (fun (k, c) -> (c, reachFrom (Set.singleton k))))
    // ---- totality of the whole fill (condition 6): the map and every deferred value its producer reads ----
    let deferredValueOf (id: IRId) =
        if f.DeferredIds.Contains id then Map.tryFind id byId |> Option.map _.Value else None
    let totalMemo = System.Collections.Generic.Dictionary<IRId, bool>()
    let capturedDeferredOf (kid: IRId) =
        match Map.tryFind kid f.FuncById with
        | Some c -> c.Captures |> List.map _.Id |> List.filter f.DeferredIds.Contains
        | None -> []
    // A non-deferred array the fill reads must be PROVED STORED (OptimizeStorage.storedArrayProof, the
    // shared proof, in the module that binds it): its cells exist at its own binding, so reading them
    // cannot fail. Not every non-deferred name is: a STREAMED provider read (`|> z.stream`, `|> nc.stream`,
    // a `Chunked<.., store>` axis over one) is never materialized -- the store is read while the map is
    // traversed, and a missing chunk with a null fill (Zarr) or a missing value (NetCDF, BL8015) fails
    // THERE (measured: an untaken use never fails, a taken one fails at the use, memo on or off, both
    // lanes) -- so an eager fill at the binding would move that failure, or invent it when no use runs.
    // A materialized read (`|> z.read`, `|> nc.read`, csv) fails at its own binding, memo or not.
    let storedProofs = System.Collections.Generic.Dictionary<string, IRBinding -> Result<string * IRBinding list, string>>()
    let bindingOwner = System.Collections.Generic.Dictionary<IRId, IRModule * IRBinding>()
    for m in modul :: others do
        for b in m.Bindings do
            if not (bindingOwner.ContainsKey b.Id) then bindingOwner[b.Id] <- (m, b)
    let storedVerdict (aid: IRId) : Result<string * IRBinding list, string> =
        match bindingOwner.TryGetValue aid with
        | true, (m, b) ->
            let proof =
                match storedProofs.TryGetValue m.Name with
                | true, pf -> pf
                | _ ->
                    let pf = Blade.OptimizeStorage.storedArrayProof m
                    storedProofs[m.Name] <- pf
                    pf
            proof b
        | _ -> Error "it is not a top-level binding of the program"
    // stored by the shared proof, or whole by its own statement (gap G415 (d))
    let provedStored = Blade.OptimizeStorage.evaluatedAtBinding (modul :: others) f.DeferredIds.Contains
    let arrayFacts : Blade.IRTotality.ModuleMapFacts =
        let (root, lengthName) = Blade.OptimizeStorage.runTimeLengths (modul :: others) f.DeferredIds.Contains
        { Rows = Map.empty; Built = Blade.OptimizeStorage.builtToType (modul :: others); Root = root; LengthName = lengthName }
    let lengthsAgree = Blade.OptimizeStorage.coIterationAgrees (modul :: others) (fun _ -> false)
    // for the record: the first operand of the map's own traversal that is neither deferred nor proved stored
    let unstoredOperandOf (rootId: IRId) : string option =
        match deferredValueOf rootId |> Option.map stripComputes with
        | Some (IRApplyCombinator info) ->
            info.Arrays |> List.tryPick (fun a ->
                match a with
                | IRVar (aid, _) when not (f.DeferredIds.Contains aid) ->
                    match storedVerdict aid with
                    | Error why when not (provedStored aid) -> Some $"the operand `{nameOf aid}` is not proved stored: {why}"
                    | _ -> None
                | _ -> None)
        | _ -> None
    // WALKER: whitelist -- a deferred binder whose whole fill is proved unable to fail (an alias of a total one, or a map whose kernel Blade.IRTotality.auditModuleMap admits over operands proved stored (storedArrayProof, evaluatedAtBinding) / total deferred / plain ranges with literal or stored-scalar bounds, every array the kernel captures total or proved stored too -- the Lowering binderTotal reading); default false = "may fail", safe because the fill then stays lazy or locked at the first executed use (never eager)
    let rec binderTotal (seen: Set<IRId>) (id: IRId) : bool =
        match totalMemo.TryGetValue id with
        | true, v -> v
        | _ when seen.Contains id -> false
        | _ ->
            let seen = seen.Add id
            let v =
                match deferredValueOf id |> Option.map stripComputes with
                | Some (IRVar (src, _)) -> f.DeferredIds.Contains src && binderTotal seen src
                | Some (IRApplyCombinator info) ->
                    // a bound or offset of a range: a literal, a name bound at its own statement
                    // (a scalar, evaluated there), the length of a stored array, or their sums and
                    // products (which wrap); anything else is judged may-fail
                    // WALKER: whitelist -- a range bound proved unable to fail (literals, evaluated names, stored arrays' lengths, their sums and products); default false = "may fail", safe because the slot then stays lazy or locked
                    let rec boundOk (e: IRExpr) =
                        match e with
                        | IRLit _ -> true
                        | IRExtent (IRVar (v, _), _) -> not (f.DeferredIds.Contains v) && provedStored v
                        | IRBinOp (_, (IRAdd | IRSub | IRMul), l, r, _) -> boundOk l && boundOk r
                        | IRVar (v, ty) -> not (f.DeferredIds.Contains v) && (storageFree ty || provedStored v)
                        | _ -> false
                    let rangeOk (ixs: IRIndexTypeG<IRExpr> list) (offset: IRExpr option) =
                        (match offset with Some o -> boundOk o | None -> true)
                        && ixs |> List.forall (fun ix ->
                            match ix.Extent with
                            | IRSparseKeys (SkRuntime (IRVar (kid, _), _)) -> not (f.DeferredIds.Contains kid) && provedStored kid
                            | IRCompoundMask (IRVar (mid, _), _) -> not (f.DeferredIds.Contains mid) && provedStored mid
                            | e -> boundOk e)
                    let inputOk (a: IRExpr) =
                        match a with
                        | IRVar (aid, _) when f.DeferredIds.Contains aid -> binderTotal seen aid
                        // a name proved stored (never a streamed provider read), or a name bound to a
                        // plain range (a virtual array: no cells to read, its index is the value); a
                        // module-level map has no parameter, so an IRParam operand is not judged
                        | IRVar (aid, _) ->
                            provedStored aid
                            || (match bindingOwner.TryGetValue aid with
                                | true, (_, { Value = IRRange (ixs, offset) }) -> rangeOk ixs offset
                                | _ -> false)
                        | IRRange (ixs, offset) -> rangeOk ixs offset
                        | _ -> false
                    // every array the kernel captures, through the callables it captures: a total
                    // deferred binder, or proved stored (a scalar capture is evaluated at its binding)
                    let rec captureOk (inCallables: Set<IRId>) (c: CaptureInfo) =
                        if f.DeferredIds.Contains c.Id then binderTotal seen c.Id
                        else
                            match Map.tryFind c.Id f.FuncById with
                            | Some callee -> inCallables.Contains c.Id || callee.Captures |> List.forall (captureOk (inCallables.Add c.Id))
                            | None -> storageFree c.Type || provedStored c.Id
                    // a cell of another deferred value is a cell of ITS fill (gap G415
                    // (a)): proved total the same way, reading it cannot fail
                    let mayFailRead (d: IRId) = f.DeferredIds.Contains d && not (binderTotal seen d)
                    Blade.IRTotality.auditModuleMap arrayFacts callableOfRef deferredValueOf mayFailRead info = Ok ()
                    && lengthsAgree info
                    && List.forall inputOk info.Arrays
                    && (match info.Kernel with
                        | IRVar (kid, _) ->
                            (match Map.tryFind kid f.FuncById with
                             | Some c -> c.Captures |> List.forall (captureOk (Set.singleton kid))
                             | None -> capturedDeferredOf kid |> List.forall (binderTotal seen))
                        | _ -> false)
                | _ -> false
            totalMemo[id] <- v
            v
    // ---- condition 5 (lead ruling L19): THE BORROW JUDGMENT is the proof ----
    // A program that reaches this plan passed the borrow judgment, which refuses
    // (BL4005) a write to storage a still-used uncomputed map reads; the memo's
    // window is the borrow window (binding to last use, private uses included).
    // What the plan must still establish, from the judgment's OWN published
    // tables (OptimizePlans.BorrowJudgmentFacts): that the judgment answered for
    // this map (it is one of its borrowers) and that every private use the memo
    // serves is a USE of the map for it (MENTIONS of the callable holding the use,
    // through the callable the judgment saw: the use's own, its derived copy's
    // origin, or the callers of a helper minted after the judgment). Any other
    // answer is no answer: fail closed.
    let facts = (plans ()).BorrowFacts
    let derivedOrigins = modul.DerivedFuncOrigins
    // the judged callables whose USE stands for a use inside `c`
    let judgedFor (judged: Set<IRId>) (c: IRCallable) : IRId list option =
        let rec viaOrigin (id: IRId) (fuel: int) =
            if judged.Contains id then Some id
            elif fuel <= 0 then None
            else
                match Map.tryFind id derivedOrigins with
                | Some o when o <> id -> viaOrigin o (fuel - 1)
                | _ -> None
        match viaOrigin c.Id (Map.count derivedOrigins + 1) with
        | Some j -> Some [ j ]
        | None ->
            // a callable minted after the judgment (a read helper, a hoisted
            // kernel part): stands for its callers, each of them judged
            let callers =
                f.Callables |> List.filter (fun k -> k.Id <> c.Id && f.CallableRefs[k.Id].Contains c.Id)
            let resolved = callers |> List.map (fun k -> viaOrigin k.Id (Map.count derivedOrigins + 1))
            if callers.IsEmpty || resolved |> List.exists Option.isNone then None
            else Some (resolved |> List.choose id |> List.distinct)
    let borrowVerdict (members: Set<IRId>) (rootB: IRBinding) (us: PrivateMemoUse list) : Result<string, string> =
        match facts with
        | None ->
            Error $"the borrow judgment published no facts for this compilation, so it gives no answer for `{rootB.Name}` (fail closed)"
        | Some fs when not fs.Judged ->
            Ok "the borrow judgment had nothing to judge: nothing in the program is written or rebound, so the storage the map reads never changes"
        | Some fs ->
            if not (fs.Borrowers.Contains rootB.Id) then
                Error $"the borrow judgment does not count `{rootB.Name}` as a borrower, so it gives no answer for it (fail closed)"
            else
            let users = us |> List.map (fun u -> (u.Callable, u.CallableName)) |> List.distinct
            let problem =
                users |> List.tryPick (fun (cid, cname) ->
                    match Map.tryFind cid f.FuncById with
                    | None -> Some $"the private use in `{cname}` is in a callable this module does not hold, outside what the borrow judgment walks (fail closed)"
                    | Some c ->
                        match judgedFor fs.Callables c with
                        | None -> Some $"the private use in `{cname}` is in a callable minted after the borrow judgment with no judged origin or caller, outside what it walks (fail closed)"
                        | Some js ->
                            let counted (j: IRId) =
                                match Map.tryFind j fs.Mentions with
                                | Some ms -> not (Set.isEmpty (Set.intersect ms members))
                                | None -> false
                            if js |> List.forall counted then None
                            else Some $"the private use in `{cname}` is not a use of `{rootB.Name}` for the borrow judgment (a gap in the judgment: a write between two of its uses would not be refused)")
            match problem with
            | Some why -> Error why
            | None ->
                Ok $"the borrow judgment accepted the program with `{rootB.Name}` a borrower and each of its {users.Length} private-use callable(s) a use of it: no write reaches the storage it reads between its binding and its last use (L19)"
    // ---- the module-level forcing use (the slot it shares) ----
    let moduleForceOf (members: Set<IRId>) : IRId option =
        let isM (e: IRExpr) = match e with IRVar (id, _) -> members.Contains id | _ -> false
        let forcing (n: IRExpr) =
            match n with
            | IRIndex (a, _, _) | IRContains (a, _) | IRCompute a -> isM a
            | IRApp (_, args, _) -> List.exists isM args
            | IRProdSum es -> List.exists isM es
            | _ -> false
        let mutable found = None
        let mutable i = 0
        while found.IsNone && i < bindings.Length do
            let b = bindings[i]
            if not (f.DeferredIds.Contains b.Id || members.Contains b.Id) then
                for r in bindingPayload modul b do
                    if found.IsNone && existsIRExpr forcing r then found <- Some b.Id
            i <- i + 1
        found    // the traversals a callable is a kernel of: its own, else (a helper minted
    // for it, e.g. a `__bfr` read helper) its origin's, through DerivedFuncOrigins
    let kernelOfCallable (c: IRCallable) : IRId option list =
        let mutable cur = c.Id
        let mutable result = []
        let mutable fuel = Map.count modul.DerivedFuncOrigins + 1
        let mutable go = true
        while go && fuel > 0 do
            fuel <- fuel - 1
            match Map.tryFind cur (f.KernelOf.Force()) with
            | Some ks ->
                result <- ks
                go <- false
            | None ->
                match Map.tryFind cur modul.DerivedFuncOrigins with
                | Some o when o <> cur -> cur <- o
                | _ -> go <- false
        result
    // ---- one candidate ----
    for cand in candidates do
        let members = Set.ofList cand.Members
        let usesOf () : PrivateMemoUse list =
            let acc = ResizeArray<PrivateMemoUse>()
            for c in f.Callables do
                if f.PrivatelyExecuted c && namesAny f.CallableRefs[c.Id] members then
                    let ks = kernelOfCallable c
                    for k in classifyUses callableOfRef summaryOf members c do
                        acc.Add { Callable = c.Id; CallableName = c.SourceName; Kind = k; KernelOf = ks }
            List.ofSeq acc
        let root () = cand.Root |> Option.defaultWith (fun () -> Blade.Failure.unreachable "optimizer (private memo)" "a top-level candidate without its binding")
        // condition 6 (only when the module has a team kernel): which traversals a
        // private use is reachable from, and the fill mode it needs
        let parallelVerdict (rootB: IRBinding) =
            let namers =
                f.Callables |> List.filter (fun c -> namesAny f.CallableRefs[c.Id] members)
                |> List.map _.Id |> Set.ofList
            // a callable naming the class, or the class itself reached through
            // a deferred binding the traversal evaluates (fail closed: a fill
            // mode stronger than needed is never wrong)
            let reaches (reach: Set<IRId>, unknown: bool) =
                unknown || not (Set.isEmpty (Set.intersect reach namers)) || not (Set.isEmpty (Set.intersect reach members))
            let reaching =
                siteReach.Force() |> List.filter (fun ((_, cont), refs, r) ->
                    reaches r || (cont.IsSome && not (Set.isEmpty (Set.intersect refs members))))
            let orphans = kernelsWithoutSite.Force() |> List.filter (fun (_, r) -> reaches r)
            let kname (k: IRId) = match Map.tryFind k teamKernels with Some c -> c.SourceName | None -> nameOf k
            if reaching.IsEmpty && orphans.IsEmpty then
                Ok (MemoFillLazy, "fill mode lazy: no private use is reachable from a parallel body")
            else
                let device =
                    (reaching |> List.map (fun ((k, _), _, _) -> k)) @ (orphans |> List.map (fun (c, _) -> c.Id))
                    |> List.tryFind (fun k -> match Map.tryFind k teamKernels with Some c -> c.IsCudaKernel | None -> false)
                let teamNames =
                    ((reaching |> List.map (fun ((k, _), _, _) -> kname k)) @ (orphans |> List.map (fun (c, _) -> c.SourceName)))
                    |> List.distinct |> namesText
                match device with
                | Some k ->
                    Error $"`{rootB.Name}` is read privately inside a cuda kernel (`{kname k}`): device-visible storage for the slot is not designed in v1"
                | None ->
                    // (a fill proved total never keeps this mode: condition 6b makes it eager)
                    let why =
                        match orphans with
                        | (c, _) :: _ -> $"the traversal of the parallel kernel `{c.SourceName}` is not a site this module shows, so no fill point outside every team is named"
                        | [] -> $"`{rootB.Name}` (or a deferred value its producer reads) is not proved total, so filling it before the team could invent a failure"
                    Ok (MemoFillLocked,
                        $"fill mode locked: a private use is reachable from the parallel body of {teamNames} and {why}: every use fills lazily under a critical section at the first executing read, a failing fill aborts there")
        let verdict =
            admission {
                // 1. the gate
                do! require enabled "disabled by BLADE_PRIVATE_MEMO"
                // 2. a top-level deferred map of this module (or an alias of one)
                do! noProblem cand.NotTopMap
                let rootB = root ()
                // 3. some callable body evaluates it privately
                tUses.Start()
                let us = usesOf ()
                tUses.Stop()
                do! require (us |> List.exists (fun u -> covered u.Kind))
                        (if us.IsEmpty then $"no callable body evaluates `{rootB.Name}` privately"
                         else $"no callable body evaluates `{rootB.Name}` privately in a covered position (its private uses are fused folds, which store nothing)")
                // 4. the producer writes nothing
                tMay.Start()
                let producerWrites = mayWrite.Force() (bindingPayloadExpr modul rootB)
                tMay.Stop()
                do! require (not producerWrites)
                        $"`{rootB.Name}`'s producer may write (an ordered side effect is never kept)"
                // 5a. storage independence (L26): no callable hands out storage a write may reach, or nothing writes
                let! storageLine = storageGate.Force()
                // 5. the borrow judgment answers for it, and counts every private use (L19)
                tBorrow.Start()
                let borrowed = borrowVerdict members rootB us
                tBorrow.Stop()
                let! closureWhy = borrowed
                // 6. parallel bodies (a cuda kernel declines; otherwise the mode a team needs)
                let! (teamMode, teamLine) =
                    if teamKernels.IsEmpty then Ok (MemoFillLazy, "fill mode lazy: no private use is reachable from a parallel body")
                    else parallelVerdict rootB
                // 6b. THE EAGER FILL (lead ruling L30): a fill proved total is made at the
                // map's binding, in or out of a team, and no use tests a flag
                let (fillMode, parallelLine) =
                    if binderTotal Set.empty rootB.Id then
                        (MemoFillEager,
                         $"fill mode eager: `{rootB.Name}` and every deferred value its producer reads are total (IRTotality), so the slot is filled at `{rootB.Name}`'s binding: the fill neither fails nor writes, the storage it reads is read-only from the binding to the map's last use (the borrow judgment), so the early fill is not observed, and no use tests a flag")
                    else
                        match unstoredOperandOf rootB.Id with
                        | Some why -> (teamMode, $"{teamLine}; not eager: {why}, so its cells are read while the map is traversed and a fill at the binding could fail where no use does")
                        | None -> (teamMode, teamLine)
                return (rootB, us, closureWhy, storageLine, (fillMode, parallelLine))
            }
        match verdict with
        | Error why ->
            record cand.Subject cand.SpanName (Blade.Effects.Declined why) []
        | Ok (rootB, us, closureWhy, storageLine, (fillMode, parallelLine)) ->
            let cells =
                // the common case (dense, literal extents) without the cost model; the
                // rest asks it (the same answer: its rank-k dense product)
                match plainStaticCells rootB.Type with
                | Some c -> Ok c
                | None ->
                match Blade.CostModel.cellsOf nameOf rootB.Type with
                | Ok n -> (match Blade.CostModel.Poly.tryConst n with Some c -> Ok c | None -> Error $"its extent is {Blade.CostModel.Poly.render n}")
                | Error why -> Error why
            let bytes = elemBytes rootB.Type
            tForce.Start()
            let force = moduleForceOf members
            tForce.Stop()
            let plan =
                { MapId = rootB.Id
                  MapName = rootB.Name
                  MapSpan = declSpanOf rootB.Name
                  AliasClass = cand.Members
                  Uses = us
                  FillMode = fillMode
                  SlotCells = (match cells with Ok c -> Some c | Error _ -> None)
                  ElemBytes = bytes
                  ModuleForceAt = force }
            recordPlan plan
            // the record's text is built only when a collector wants it (`blade plan`)
            if Blade.Effects.Decisions.active () then
                record cand.Subject cand.SpanName Blade.Effects.Applied
                    (appliedEvidence nameOf plan cells closureWhy parallelLine storageLine)
    if Blade.Toolchain.envFlag Blade.Knobs.phaseTiming false then
        eprintfn "[phase] private memo %s: facts %d ms, candidates %d ms, admissions %d ms (%d candidates; uses %d, producer writes %d, borrow %d, module force %d)" modul.Name factsMs (candMs - factsMs) (swFacts.ElapsedMilliseconds - candMs) candidates.Length tUses.ElapsedMilliseconds tMay.ElapsedMilliseconds tBorrow.ElapsedMilliseconds tForce.ElapsedMilliseconds
/// Plan one module's deferred maps.
let private planModule (programFuncs: IRCallable list) (foreignRefs: Set<IRId>) (others: IRModule list) (storageGate: Lazy<Result<string, string>>) (modul: IRModule) : unit =
    let deferredIds = Blade.IRLift.computeDeferredIds modul.Bindings
    // the candidates' ids: top-level deferred arrays and block-local maps
    let candidateIds = System.Collections.Generic.HashSet<IRId>()
    for b in modul.Bindings do
        if deferredIds.Contains b.Id && isArrayType b.Type then candidateIds.Add b.Id |> ignore
    let blockMaps = ResizeArray<IRId * IRBinding>()
    for b in modul.Bindings do
        iterIRExpr (fun n ->
            match n with
            | IRLet (id, v, _) when isMapForm (finalForm v) ->
                blockMaps.Add((id, b))
                candidateIds.Add id |> ignore
            | _ -> ()) b.Value
    if candidateIds.Count = 0 then ()
    else
    let enabled = privateMemoEnabled ()
    // (programFuncs holds every module's callables, this module's included)
    if not (someCallableNames candidateIds (if programFuncs.IsEmpty then modul.Functions else programFuncs)) then
        if Blade.Effects.Decisions.active () then writeFastRecords foreignRefs modul deferredIds enabled
    else planModuleFull programFuncs foreignRefs others modul deferredIds (List.ofSeq blockMaps) enabled storageGate

let private planModules (modules: IRModule list) : unit =
    let programFuncs = modules |> List.collect _.Functions
    let multi = modules.Length >= 2
    // the storage gate (L26) is program-wide, asked once, and only by a full-path admission
    let storageGate = lazy (storageGateOf modules)
    for m in modules do
        let others = modules |> List.filter (fun o -> not (obj.ReferenceEquals (o, m)))
        let foreignRefs =
            if not multi then Set.empty
            else
                others |> List.collect (fun o ->
                    (o.Bindings |> List.collect (bindingPayload o) |> List.map collectVarRefsIR)
                    @ (o.Functions |> List.map (fun c -> Set.union (collectVarRefsIR c.Body) (c.Captures |> List.map _.Id |> Set.ofList))))
                |> Set.unionMany
        planModule programFuncs foreignRefs others storageGate m

/// Plan every module of a lowered program (Lowering.lowerTypedProgram, after
/// module qualification: the IR the emitters see). Writes the plan table and
/// one `private-memo v1` record per candidate.
let planProgram (modules: IRModule list) : unit =
    // (BLADE_PHASE_TIMING: the planner's own wall time, a line of its own)
    let sw = System.Diagnostics.Stopwatch.StartNew()
    let jit0 = System.Runtime.JitInfo.GetCompilationTime(false)
    planModules modules
    if Blade.Toolchain.envFlag Blade.Knobs.phaseTiming false then
        let jit = System.Runtime.JitInfo.GetCompilationTime(false) - jit0
        eprintfn "[phase] private memo: %d ms (of which JIT %d ms)" sw.ElapsedMilliseconds (int jit.TotalMilliseconds)
