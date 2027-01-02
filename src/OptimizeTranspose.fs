// The transpose normal form, the read-only alias plan and its never-written closure, and the alias identity record (split out of Optimize.fs, cleanup K19).
module Blade.OptimizeTranspose

open Blade.Types

open Blade.Ast
open Blade.IR
open Blade.IRMono
open Blade.OptimizeGates
open Blade.OptimizeAnalysis
open Blade.OptimizeStorage
open Blade.OptimizePlans
open Blade.StructuralTransform

// ===========================================================================
// TRANSPOSE NORMAL FORM (P2 entry, docs/plans/plan-identity-transpose-compute.md
// sections 3 and 6 P2; `blade plan` rule `transpose-normal-form v1`)
// ===========================================================================
//
// Two eliminations, both pure: every lane computes the same values with or
// without them, so BLADE_TRANSPOSE_ELIDE (an optimizer gate) A/Bs them.
//
//   1. THE PERMUTATION CHAIN (`normalizeTransposesModule`, an IR rewrite --
//      a SEMANTIC normal form, so codegen, the LLVM lane and the interpreter
//      all consume it): `T_s(T_r(.. U))` composes to ONE coordinate
//      permutation of U (T_sigma(T_pi U) = T_{pi o sigma} U); an identity
//      permutation disappears (T_id U = U, the frame restored), anything else
//      is rebuilt as its MINIMAL swap sequence (rank - cycles swaps, chosen
//      deterministically), so a chain only ever loses copies. Each surviving
//      swap is still the eager fresh copy it was; only the IDENTITY case
//      changes which storage a reader sees, so only it needs evidence: a
//      fresh base (a value no binding names), the binding's own copy-on-bind
//      (`let T2 = transpose(transpose(M))` becomes `let T2 = M`, which
//      deep-copies like any assignable alias -- or shares, under 2), or, for a
//      chain nested in a larger expression, M's never-written closure below.
//   2. THE READ-ONLY ALIAS (`planAliasElision`, a SIDE TABLE read by both
//      emitters; the interpreter keeps its deep copy, the independent
//      oracle): an assignable top-level `let X = Y` over a stored array --
//      the symmetric transpose `let ST = transpose(S, [0, 1])`, which the
//      checker erases to `let ST = S` (a certified symmetric identity), and
//      the identity chain of 1 -- copies the pool only so that a write
//      through one name cannot reach the other. When NEITHER can be written
//      (fail-closed: `aliasWriteClosure`) the copy is unobservable and X
//      reads Y's storage: no allocation, no pool copy. Main's top level only:
//      top-level pools live to program exit (nothing is scope-freed there),
//      so the shared storage outlives every reader.
// Wave 3 (the P2 remainder) extends rule 1 and adds three more, all decided
// inside `normalizeTransposesModule`:
//   1b. NAMED CHAINS: `let C = transpose(M, ..)` read by `transpose(C, ..)`
//       splices C's ops in and reads M, when the closure proves C and M
//       (with M's alias chain) never written -- so C's cells at the read are
//       its chain of M's -- and the spliced normal form is strictly shorter.
//   1c. THE SPLICED INTERMEDIATE is dropped when nothing reads it any more and
//       a single-module print selection excludes it (pure, total value).
//   2.  PAYLOAD ACTIONS (the antisymmetric negation, the Hermitian / `conj`
//       conjugation) are explicit nodes of the normal form: each is an exact
//       involution on every stored cell that commutes with the permutation,
//       so an even count cancels; ONE survivor is today's materialization
//       (negate_pool / conjugate_pool into a fresh pool), never a negation of
//       every logical read (an implicit antisymmetric zero is never stored).
//   3.  ABSORPTION INTO A FULL FOLD under plan section 3's fold-order rule: the
//       rank-2 accumulator nest (TypeCheckInfer's rankKDesugar) and the fused
//       terminal (`where omp` kernels) fold the base in its SOURCE order only
//       in a licensed build with a licensed, write-free, total kernel; a
//       strict fold (BLADE_FP_REPRO=1, `where repro`, an unlicensed kernel)
//       keeps the transpose, and its record names the rule -- EXCEPT
//   3c. THE STRICT EXACT CHAIN (PM25, round 4 wave 3 B2): a strict
//       rank-2 accumulator nest keeps the transposed copy's ORDER and reads
//       the base strided in place (X(b, a) in the same a-outer, b-inner
//       nest): the same terms, order, seed and kernel applications, bitwise
//       in every build. Legal when the kernel and seed write nothing (the
//       copy shielded the fold from a write to its base) and the base is
//       proved stored (`storedBase`); otherwise the copy stays. The fused
//       terminal (form B) keeps the copy under a strict build (v1).
//   3b. POINTWISE ABSORPTION: a computed top-level map reading `transpose(X)`
//       once per cell becomes the range map over the output's axes reading
//       X(j, i) -- in every build (no fold, no order question).
//   4.  `f(A, transpose(A, ..))` into an identity-sensitive callee is
//       RECORDED (a transposed argument is its own partition class).
// Still declined: an identity chain inside a function body over a non-fresh
// base (the operand could be returned and alias the caller's argument), a
// partial reduction over a transposed operand, named chains inside function
// bodies, a mixed chain whose permutation AND action both survive.
/// BLADE_TRANSPOSE_ELIDE=0|off keeps today's copies: no transpose chain is
/// normalized and nothing reaches AliasElideTable; every decision records
/// `declined -- disabled by BLADE_TRANSPOSE_ELIDE` with what it would have
/// done. Unset = on. Read per call.
let transposeElideEnabled () = gateOn Blade.Knobs.transposeElide

/// The read-only alias plan: module binding ids whose `let X = Y` copy is
/// elided (X shares Y's storage). Read by CodeGenBinding.genVarAliasBinding
/// and EmitLlvm.bindNamed; only at main's top level (each emitter re-checks).
module AliasElideTable =
    let private get () = (plans ()).AliasElide
    let record (id: IRId) = updatePlans (fun p -> { p with AliasElide = Set.add id (get ()) })
    let contains (id: IRId) : bool = Set.contains id (get ())

/// A `let` THAT NAMES A CALLABLE, PROGRAM-WIDE (`let f = lambda ..`, an alias
/// of one): a call `Lib.f(x)` names Lib's BINDING, which the never-written
/// closure of the calling module cannot look up in its own bindings (gap
/// G612). Lowering installs the whole program's before the per-module passes;
/// a name some statement assigns is left out (what it calls is not one
/// callable), and so is a name whose value is anything but a callable. Empty
/// until installed: a foreign head then stays unresolved, fail closed.
module CallableLetProgram =
    let install (modules: IRModule list) : unit =
        let funcs = modules |> List.collect _.Functions
        let funcIds = funcs |> List.map _.Id |> Set.ofList
        let lets =
            modules |> List.collect (fun m ->
                m.Bindings |> List.choose (fun b -> match b.Value with IRVar (x, _) -> Some (b.Id, x) | _ -> None))
            |> Map.ofList
        let rec callable (seen: Set<IRId>) (x: IRId) : IRId option =
            if funcIds.Contains x then Some x
            elif seen.Contains x then None
            else Map.tryFind x lets |> Option.bind (callable (seen.Add x))
        let named = lets |> Map.toList |> List.choose (fun (id, x) -> callable (Set.singleton id) x |> Option.map (fun f -> (id, f)))
        if not named.IsEmpty then
            let mutable assigned = Set.empty
            let scan (root: IRExpr) =
                iterIRExpr (fun n ->
                    match n with
                    | IRAssign (t, _) -> assigned <- Set.union assigned (collectVarRefsIR t)
                    | _ -> ()) root
            for m in modules do
                for b in m.Bindings do scan b.Value
                for f in m.Functions do scan f.Body
            // An alias of an assigned name goes with it: a chain is followed
            // only through names no statement assigns.
            let rec stable (seen: Set<IRId>) (id: IRId) =
                funcIds.Contains id
                || (not (assigned.Contains id) && not (seen.Contains id)
                    && (match Map.tryFind id lets with Some x -> stable (seen.Add id) x | None -> false))
            let kept = named |> List.filter (fst >> stable Set.empty) |> Map.ofList
            updatePlans (fun p -> { p with CallableLets = kept })
    let callableOf (id: IRId) : IRId option = Map.tryFind id (plans ()).CallableLets

let private recordTransposeNF (subject: string) (outcome: Blade.Effects.DecisionOutcome) (evidence: string list) =
    Blade.Effects.Decisions.record
        { Blade.Effects.Rule = "transpose-normal-form"; Version = 1
          Span = declSpanOf subject; Subject = subject
          Outcome = outcome; Evidence = evidence }

let private recordEvidence subject evidence =
    let site : ProofObligations.Site = { Subject = subject; Evidence = evidence }
    updatePlans (fun plans -> { plans with ProofSites = site :: plans.ProofSites })

// Every applied transpose-normal-form decision accounts for its coverage,
// including storage and fusion rules outside the dense-swap theorem.
let private recordApplied subject proof evidence =
    recordEvidence subject proof
    recordTransposeNF subject Blade.Effects.Applied evidence

let private acceptComputation subject proof evidence =
    match proof with
    | ProofObligations.Rejected why ->
        recordEvidence subject proof
        recordTransposeNF subject (Blade.Effects.Declined $"IR replay rejected the replacement: {why}") evidence
        false
    | _ ->
        recordApplied subject proof evidence
        true

/// A value that OWNS a freshly allocated pool no binding names, and is not
/// deferred: the shared fresh-pool classification minus the deferred map
/// forms (a deferred map is not stored; reading it re-runs its kernel on
/// current inputs) and minus calls (a callee may hand back storage a module
/// binding owns). None = not proved fresh.
// WALKER: whitelist -- admits array literals and fresh-pool forms (isFreshPoolFormWith) through a let prelude; default None = "not proved fresh", safe because freshStoredChain then declines and aliasPlanChain tries callRoot or declines
let rec private freshRootForm (v: IRExpr) : string option =
    match v with
    // Literal operands of a forced map are hoisted into a let prelude.
    // Its result still owns the fresh pool allocated by the final form:
    // earlier bindings cannot name that later allocation. Follow only the
    // result, retaining the refusals for returned variables, views and calls.
    // aliasWriteClosure separately audits the entire prelude for writes.
    | IRLet (_, _, body) -> freshRootForm body
    | IRApplyCombinator _ | IRComposeApply _ | IRApp _ -> None
    | IRArrayLit _ -> Some "an array literal"
    | IRCompute _ when isFreshPoolFormWith (fun _ -> false) v -> Some "a `|> compute`"
    | _ when isFreshPoolFormWith (fun _ -> false) v -> Some "an eager array operation (a fresh pool)"
    | _ -> None

/// THE STORED, FRESH ROOT of a top-level array binding, through any chain of
/// earlier `let B = A` aliases: the root's value must be `freshRootForm` or a
/// non-streamed provider read. Stricter than `storedArrayProof` (which also
/// accepts a call's result): an alias that SHARES storage must know nothing
/// else owns it. Returns how the root is stored and the chain (the named
/// binding first, the root last).
let internal freshStoredChain (modul: IRModule) : IRBinding -> Result<string * IRBinding list, string> =
    let arr = List.toArray modul.Bindings
    let indexOf = arr |> Array.mapi (fun i b -> (b.Id, i)) |> Map.ofArray
    // WALKER: whitelist -- follows earlier top-level aliases to a fresh root or provider read; defaults Error = "not proved fresh", safe because aliasPlanChain then tries callRoot, else declines (the copy stays)
    let rec go (seen: Set<IRId>) (b: IRBinding) : Result<string * IRBinding list, string> =
        let isVirtual = match stripUnits b.Type with ArrayElem at -> at.IsVirtual | _ -> false
        if isVirtual then Error $"`{b.Name}` is a virtual array (it has no stored cells)"
        else
        match Map.tryFind b.Id modul.ProviderReads with
        | Some r when r.Streamed -> Error $"`{b.Name}` is a streamed provider read (never materialized)"
        | Some _ -> Ok ("a provider read, materialized at its site", [ b ])
        | None ->
        if modul.CompoundInits.ContainsKey b.Id || modul.SparseInits.ContainsKey b.Id || modul.RandomInits.ContainsKey b.Id then
            Error $"`{b.Name}` is a side-table value v1 does not prove fresh"
        else
        match b.Value with
        | IRVar (aid, _) ->
            match Map.tryFind aid indexOf, Map.tryFind b.Id indexOf with
            | Some ai, Some bi when ai < bi && not (seen.Contains aid) ->
                match go (seen.Add b.Id) (arr[ai]) with
                | Ok (how, chain) -> Ok ($"an alias of `{arr[ai].Name}`, {how}", b :: chain)
                | Error why -> Error $"`{b.Name}` is an alias of `{arr[ai].Name}`, and {why}"
            | _ -> Error $"`{b.Name}` is an alias of a value that is not an earlier top-level binding"
        | v when isDeferredForm v -> Error $"`{b.Name}` is a deferred computation (not stored)"
        | v ->
            match freshRootForm v with
            | Some how -> Ok (how, [ b ])
            | None -> Error $"`{b.Name}`'s value is not proved fresh (a call's result, a view or a deferred form may share or defer storage)"
    go Set.empty

// ---- the transpose plans' admissions, the named checks (cleanup K9) ---------
// A check answers Ok or Error (the decline text: the first one is the
// verdict); each group of checks is one `admission { }` block, in the order
// the ladder it replaces tested them.

/// The never-written closure: no member (`names`, `count` of them) is assigned.
let private tnNoneAssigned (count: int) (names: string) : Result<unit, string> =
    if count > 0 then Error $"""{names} {(if count = 1 then "is" else "are")} assigned in the program""" else Ok ()

/// The never-written closure: no member (`names`, `count` of them) is named by another module.
let private tnNoneForeign (count: int) (names: string) : Result<unit, string> =
    if count > 0 then Error $"""{names} {(if count = 1 then "is" else "are")} named by another module (its writes are not judged here)""" else Ok ()

/// The pointwise absorb: the kernel captures nothing.
let private tnKernelCaptureFree (c: IRCallable) : Result<unit, string> =
    if not c.Captures.IsEmpty then Error $"the kernel `{c.SourceName}` captures values (v1 calls only a capture-free kernel from the range map)" else Ok ()

/// The pointwise absorb: the kernel requests no omp / cuda / mpi strategy and is not static.
let private tnKernelUnrequested (c: IRCallable) : Result<unit, string> =
    if c.IsOmpParallel || not c.Parallelism.IsEmpty || c.IsCudaKernel || c.IsMpiParallel || c.IsStatic then
        Error $"the kernel `{c.SourceName}` carries an omp / cuda / mpi request or is static (v1 would not carry the request to the range map, and a dropped request is never silent)"
    else Ok ()

/// The pointwise absorb: the kernel writes nothing.
let private tnKernelNoWrite (writes: bool) (c: IRCallable) : Result<unit, string> =
    if writes then Error $"the kernel `{c.SourceName}` may write (the transposed copy was a snapshot taken before it ran)" else Ok ()

/// The pointwise absorb: the kernel is declared after every operand it reads.
let private tnKernelAfterOperands (before: bool) (c: IRCallable) : Result<unit, string> =
    if before then
        Error $"the kernel `{c.SourceName}` is declared before an operand (the range kernel is emitted at the kernel's program point, which must follow every array it reads)"
    else Ok ()

/// The fold-compute absorb: the map kernel writes nothing.
let private tnMapKernelNoWrite (writes: bool) (mk: IRCallable) : Result<unit, string> =
    if writes then Error $"the map kernel `{mk.SourceName}` may write" else Ok ()

/// The fold-nest absorb: a fold kernel that does not resolve keeps the licence's decline as it stands.
let private tnLicenceDeclineStands (unresolved: bool) (why: string) : Result<unit, string> =
    if unresolved then Error why else Ok ()

/// The fold-nest absorb: the exact-chain walk's verdict, its decline after the licence's.
let private tnExactChainToo (why: string) (verdict: Result<'a, string>) : Result<'a, string> =
    verdict |> Result.mapError (fun w -> $"{why}; the exact-chain walk declines too: {w}")

/// The exact-chain walk: the kernel `kname` writes nothing (the copy shielded the fold from a write to its base).
let private tnKernelNoWriteShield (writes: bool) (kname: string) : Result<unit, string> =
    if writes then Error $"the kernel {kname} may write (the transposed copy shields the fold from a write to its base)" else Ok ()

/// The fold-nest absorb: the fold kernel resolves, so its licence can be read.
let private tnFoldKernelResolves (unresolved: bool) (strictRule: string) : Result<unit, string> =
    if unresolved then Error $"the fold kernel does not resolve to a callable, so its licence cannot be read: {strictRule}" else Ok ()

/// The fold licence: a strict fold's decline names its reason and the fold-order rule.
let private tnStrictFold (strictRule: string) (verdict: Result<'a, string>) : Result<'a, string> =
    verdict |> Result.mapError (fun why -> $"a strict fold ({why}): {strictRule}")

/// The fold licence: the kernel `kname` carries no `where repro` demand.
let private tnKernelNoReproDemand (vetoed: bool) (kname: string) : Result<unit, string> =
    if vetoed then Error $"the kernel {kname} carries a `where repro` demand -- its own or its enclosing function's" else Ok ()

/// The fold licence: the kernel `kname` writes nothing (ordered side effects take no licence).
let private tnKernelNoOrderedWrite (writes: bool) (kname: string) : Result<unit, string> =
    if writes then Error $"the kernel {kname} may write: its applications are ordered side effects, so no licence reorders them" else Ok ()

/// The fold licence: the kernel `kname` carries a reorder licence.
let private tnKernelLicensed (licensed: bool) (kname: string) : Result<unit, string> =
    if not licensed then Error $"the kernel {kname} has no reorder licence: not commutative, no `comm` group, not a builtin `+` / `*`" else Ok ()

/// THE NEVER-WRITTEN CLOSURE (fail closed). `seeds` are module binding ids
/// whose storage is to be shared. The closure adds every STORAGE-BEARING
/// module binding whose payload names a member (a view, alias, tuple, map or
/// call result derived from it may share its storage) and every callable whose
/// body or captures name a member (a call may hand a member back), to a
/// fixpoint. Ok iff no member is the target of an assignment anywhere, no
/// member is named by another module, no module binding whose payload names a
/// member writes ANYTHING (syntactically: an assignment, a call to a writing
/// callable, an unresolved call -- a write to local storage included, since
/// the copy that made it local is the one being elided), and no member
/// callable's body writes.
let private aliasAnalysis (programFuncs: IRCallable list) (foreignRefs: Set<IRId>) (modul: IRModule) =
    let arr = List.toArray modul.Bindings
    let payloadOf = intervalPayloadOf modul
    let pay = arr |> Array.map (fun b -> payloadOf b.Id b.Value)
    // EXECUTABLE EXTENTS (gap G89): a statement's types run code too -- the
    // range bound of `method_for(0..bump(a))` calls `bump`, which may write `a`
    // through a `mut` parameter, and neither that reference nor that call is
    // an expression child of the value. Every judgement below (references,
    // assignments, writes) reads a statement as its payload PLUS the extent
    // expressions embedded in its nodes PLUS its declared type's extents; a
    // callable as its body, the extents embedded in it and its parameter,
    // return and capture types. The traversal is COMPLETE: `embeddedExtentExprs`
    // expands every extent it finds to completion (no depth bound), and a
    // declared type's extents are taken with everything embedded in them. A
    // type or expression that cannot be walked makes the whole closure
    // decline (`unwalkable`), never a guess.
    let unwalkable : string option ref = ref None
    let closedExtents (roots: IRExpr list) (types: IRType list) (owner: string) : IRExpr list =
        try
            let seen = System.Collections.Generic.HashSet<IRExpr>(HashIdentity.Reference)
            let out = ResizeArray<IRExpr>()
            let add (x: IRExpr) = if seen.Add x then out.Add x
            for r in roots do
                for x in embeddedExtentExprs r do add x
            for t in types do
                for x in irTypeExtentExprs t do
                    add x
                    for y in embeddedExtentExprs x do add y
            List.ofSeq out
        with ex ->
            if unwalkable.Value.IsNone then unwalkable.Value <- Some $"the types of `{owner}` cannot be walked ({ex.Message})"
            []
    let payX : IRExpr list [] =
        arr |> Array.mapi (fun i b -> pay[i] :: closedExtents [ pay[i] ] [ b.Type ] b.Name)
    let fnX (f: IRCallable) : IRExpr list =
        f.Body
        :: closedExtents [ f.Body ]
               ((f.Params |> List.map _.Type) @ [ f.RetType ] @ (f.Captures |> List.map _.Type))
               f.SourceName
    let refsOfAll (es: IRExpr list) = es |> List.map collectVarRefsIR |> Set.unionMany
    let payRefs = payX |> Array.map refsOfAll
    let callables = (modul.Functions @ programFuncs) |> List.distinctBy _.Id
    let callableX = callables |> List.map (fun f -> (f.Id, fnX f)) |> Map.ofList
    let calleeRefs =
        callables |> List.map (fun f ->
            (f, Set.union (refsOfAll (callableX[f.Id])) (f.Captures |> List.map _.Id |> Set.ofList)))
    let assigned =
        let mutable s = Set.empty
        let visit (e: IRExpr) =
            iterIRExpr (fun n ->
                match n with
                | IRAssign (t, _) -> s <- Set.union s (collectVarRefsIR t)
                | _ -> ()) e
        for es in payX do List.iter visit es
        for f in callables do List.iter visit (callableX[f.Id])
        s
    // WRITE-FREE, syntactically (fail closed). The shared write analysis
    // (`scheduleMayWriteIn`) judges a write to provably FRESH local storage
    // private -- a `let mut X = M` copy passed to a `mut` parameter, a row view
    // of a fresh transpose then assigned -- and those are exactly the copies a
    // shared alias or an identity normal form removes (Codex review of this
    // pass, findings 1-2). So a statement or callable that names a member must
    // write NOTHING at all: no assignment, no call head that does not resolve
    // to a callable (an unknown or function-valued call may do anything), and
    // every callable it references (a call head or a kernel / callback slot)
    // write-free too, transitively.
    let funcsById = callables |> List.map (fun f -> (f.Id, f)) |> Map.ofList
    let letValue = arr |> Array.map (fun b -> (b.Id, b.Value)) |> Map.ofArray
    // Follows top-level let aliases to a callable; None = "not a callable", safe because aliasWriteClosure's directlyWrites1 counts an unresolved call head as a write, and refsOf keeps the id's own edges
    let rec resolveId (seen: Set<IRId>) (id: IRId) : IRCallable option =
        match Map.tryFind id funcsById with
        | Some f -> Some f
        | None ->
            match Map.tryFind id letValue with
            | Some (IRVar (j, _)) when not (seen.Contains j) -> resolveId (seen.Add id) j
            | Some _ -> None
            | None -> CallableLetProgram.callableOf id |> Option.bind (fun f -> Map.tryFind f funcsById)
    // A CALL WHOSE HEAD IS NOT A CALLABLE'S NAME (`let sq = lambda ..` inside a
    // body, then `sq(x)`: the head is the local let; `pick(0)(x)`; a match
    // binder). A function value comes from a name, a lambda (a callable named
    // here) or a parameter, so when every name in the head's value that may
    // carry code is a callable, a binding of this module or a local value of
    // the same kind, whatever it calls is REFERENCED by the code that reads it,
    // and the write fixpoint below judges it through those references. A name
    // some statement assigns and another module's value stay possible writes.
    // (The checker's half reads the same source and never counted the local
    // call: the two disagreed, BL9001, gap G611.)
    // A PARAMETER counts as named too (gap G1524: `method_for(xs) <@> k` calls
    // `k` for every cell). The callee writes nothing by calling it; what runs
    // is code the CALLER named, and both ways it could reach a member are
    // judged without knowing which code it is:
    //   * every function value is a callable of the program, and it can write
    //     only what it names (one with a `mut` parameter is no value, BL4005).
    //     One that names a member is a member itself and is judged as one,
    //     whoever calls it;
    //   * whoever passes it names both it and the callee. A callee that reads
    //     or returns members is a member, so the passing statement is judged,
    //     and the passed code is one of its references.
    let mayCarryCode (t: IRType) =
        not ((try holdsNoStorage t with _ -> false)
             || (match stripUnits t with
                 | ArrayElem at -> (try holdsNoStorage at.ElemType with _ -> false)
                 | _ -> false))
    let isLoopHead (h: IRExpr) =
        match h with
        | IRObjectFor _ | IRMethodFor _ | IRCompose _ | IRComposeObj _ | IRComposeMeth _ -> true
        | _ -> false
    // A sum type's constructor is no binding (Lowering's variable arm keeps it
    // by name): it builds a value and writes nothing.
    let isConstructor =
        let paramNames = callables |> List.collect (fun f -> f.Params |> List.map _.Name) |> Set.ofList
        fun (e: IRExpr) ->
            match e with
            | IRParam (nm, _, (IRTNamed _ | FuncElem (_, IRTNamed _))) -> not (nm.Contains '.' || paramNames.Contains nm)
            | _ -> false
    let resolvedHead (h: IRExpr) =
        match h with
        | IRVar (hid, _) -> (resolveId Set.empty hid).IsSome
        | h -> isLoopHead h || isConstructor h
    // The values local names hold, when some call has such a head (most
    // modules have none, and this costs them nothing).
    let localValues : Map<IRId, IRExpr> =
        let everything = List.append (List.ofArray payX) (callableX |> Map.toList |> List.map snd)
        let isOpen (n: IRExpr) = match n with IRApp (h, _, _) -> not (resolvedHead h) | _ -> false
        if not (everything |> List.exists (List.exists (existsIRExpr isOpen))) then Map.empty
        else
            let acc = System.Collections.Generic.Dictionary<IRId, IRExpr>()
            let note (n: IRExpr) =
                match n with
                | IRLet (id, v, _) when (try mayCarryCode (typeOf v) with _ -> true) -> acc[id] <- v
                | IRMatch (scrut, cases) ->
                    for c in cases do
                        for id in patternBoundIds c.Pattern do acc[id] <- scrut
                | _ -> ()
            for es in everything do List.iter (iterIRExpr note) es
            acc |> Seq.map (fun kv -> (kv.Key, kv.Value)) |> Map.ofSeq
    // The least fixpoint of "may write" over every callable AND every module
    // binding: a name's definition runs where the name is used when it is a
    // callable, a let alias of one, or a deferred value (a named composition
    // `K = object_for(poke) >>@ ..` applied later runs poke there -- Codex
    // review, finding 3), so a reference to a writing definition is a write.
    // A STORED binding ran its payload at its own site, so a reference to it
    // runs nothing: only deferred forms and let aliases carry their payload
    // to the use (a stored binding's own payload is judged as a statement).
    let bodyOf =
        (callables |> List.map (fun f -> (f.Id, callableX[f.Id])))
        // a function value a body binds, for the lambda that captures it
        @ (localValues |> Map.toList |> List.map (fun (id, v) -> (id, [ v ])))
        @ (arr |> Array.mapi (fun i b -> (b, payX[i]))
               |> Array.filter (fun (b, _) ->
                   isDeferredForm b.Value || (match b.Value with IRVar _ -> true | _ -> false)
                   // a value that may CARRY code (a closure, a loop object, a tuple
                   // holding one): anything but plain data or a stored array
                   || not ((try holdsNoStorage b.Type with _ -> false) || (match stripUnits b.Type with ArrayElem _ -> true | _ -> false)))
               |> Array.map (fun (b, p) -> (b.Id, p)) |> List.ofArray)
        |> Map.ofList
    let refsOf (es: IRExpr list) : IRId list =
        refsOfAll es |> Set.toList |> List.collect (fun id ->
            match resolveId Set.empty id with
            | Some f -> [ id; f.Id ]
            | None -> [ id ])
        |> List.filter bodyOf.ContainsKey
    let edges = lazy (bodyOf |> Map.map (fun _ body -> refsOf body))
    let spread (direct: IRExpr list -> bool) : Set<IRId> =
        let edges = edges.Value
        let mutable s = bodyOf |> Map.filter (fun _ body -> direct body) |> Map.keys |> Set.ofSeq
        let mutable changed = true
        while changed do
            changed <- false
            for KeyValue (id, outs) in edges do
                if not (s.Contains id) && (outs |> List.exists s.Contains) then
                    s <- s.Add id
                    changed <- true
        s
    let paramIds = lazy (callables |> List.collect (fun f -> f.Params |> List.map _.VarId) |> Set.ofList)
    // The definitions that name, directly or through others, a value that may
    // carry code and that nothing here resolves (another module's loop object).
    let openDefs =
        lazy (
            spread (List.exists (existsIRExpr (fun n ->
                match n with
                | IRVar (id, t) ->
                    mayCarryCode t
                    && not (letValue.ContainsKey id || localValues.ContainsKey id || paramIds.Value.Contains id)
                    && (resolveId Set.empty id).IsNone
                | _ -> false))))
    let rec codeIsNamed (seen: Set<IRId>) (value: IRExpr) : bool =
        not (value |> existsIRExpr (fun n ->
            match n with
            | IRVar (id, t) when mayCarryCode t && not (seen.Contains id) ->
                (match resolveId Set.empty id with
                 | Some f -> openDefs.Value.Contains f.Id || assigned.Contains id
                 | None ->
                     assigned.Contains id || openDefs.Value.Contains id
                     || (match Map.tryFind id localValues with
                         | Some v -> not (codeIsNamed (seen.Add id) v)
                         | None -> not (letValue.ContainsKey id || paramIds.Value.Contains id)))
            | IRParam (_, _, t) -> mayCarryCode t && not (isConstructor n)
            | _ -> false))
    let directlyWrites1 (e: IRExpr) =
        let mutable hit = false
        iterIRExpr (fun n ->
            match n with
            // Rebinding a SCALAR name (a lowered fold's accumulator) touches
            // no array storage; every other assignment counts.
            | IRAssign (IRVar (_, vty), _) when (try holdsNoStorage vty with _ -> false) -> ()
            | IRAssign _ -> hit <- true
            | IRApp (h, _, _) -> if not (resolvedHead h || codeIsNamed Set.empty h) then hit <- true
            | _ -> ()) e
        hit
    let directlyWrites (es: IRExpr list) = es |> List.exists directlyWrites1
    let writingDefs = spread directlyWrites
    let writes (es: IRExpr list) = directlyWrites es || (refsOf es |> List.exists writingDefs.Contains)
    let nameOf =
        let m1 = arr |> Array.map (fun b -> (b.Id, b.Name)) |> Map.ofArray
        let m2 = callables |> List.map (fun f -> (f.Id, f.SourceName)) |> Map.ofList
        fun (id: IRId) ->
            match Map.tryFind id m1 with
            | Some n -> n
            | None -> match Map.tryFind id m2 with Some n -> n | None -> $"__v{id}"
    // A name another module uses is a writer this closure cannot see when it
    // leads to this module's storage: one of its bindings, or a callable that
    // names one. A call root's reach (aliasPlanChain) also holds OTHER modules'
    // functions, which their own module names freely: their bodies are judged
    // above like any callable's, and they reach no binding of this one (G611).
    let leadsHere =
        lazy (
            let own = letValue |> Map.keys |> Set.ofSeq
            let mutable s = own
            let mutable changed = true
            while changed do
                changed <- false
                for (f, refs) in calleeRefs do
                    if not (s.Contains f.Id) && not (Set.isEmpty (Set.intersect refs s)) then
                        s <- s.Add f.Id
                        changed <- true
            s)
    // Freeze the input facts, never the compiler's computed members or
    // writingDefs. A local value can carry code without being a module alias.
    let graph = lazy (
        let row key refs carries callable es : ProofObligations.Row =
            { Key = key; Refs = Set.toList refs; Calls = refsOf es |> List.distinct
              Carries = carries; Callable = callable; Direct = directlyWrites es }
        let rows =
            [ for i in 0 .. arr.Length - 1 do
                  let b = arr[i]
                  yield row b.Id payRefs[i] (not (try holdsNoStorage b.Type with _ -> false)) false payX[i]
              for f, refs in calleeRefs do
                  yield row f.Id refs true true callableX[f.Id]
              for KeyValue (id, v) in localValues do
                  yield row id Set.empty false false [ v ] ]
        // Project actual source/destination pairs independently of the
        // planner's list of accepted aliases, including assignable block lets.
        let aliases = ResizeArray<IRId * IRId>()
        for b in arr do
            match b.Value with
            | IRVar (src, _) when b.IsMutable || modul.MutableArrayLets.Contains b.Id ->
                aliases.Add(src, b.Id)
            | _ -> ()
            iterIRExpr (function
                | IRLet (id, IRVar (src, _), _) when modul.MutableArrayLets.Contains id -> aliases.Add(src, id)
                | _ -> ()) b.Value
        let result : ProofObligations.Graph =
            { Rows = rows; Assigned = Set.toList assigned; Foreign = Set.toList foreignRefs
              Aliases = List.ofSeq aliases }
        result)
    let judge (seeds: Set<IRId>) =
        match unwalkable.Value with
        | Some why -> Error $"the closure cannot judge the module: {why}"
        | None ->
        let mutable members = seeds
        let mutable changed = true
        while changed do
            changed <- false
            for i in 0 .. arr.Length - 1 do
                let b = arr[i]
                if not (members.Contains b.Id)
                   && not (try holdsNoStorage b.Type with _ -> false)
                   && not (Set.isEmpty (Set.intersect (payRefs[i]) members)) then
                    members <- members.Add b.Id
                    changed <- true
            for (f, refs) in calleeRefs do
                if not (members.Contains f.Id) && not (Set.isEmpty (Set.intersect refs members)) then
                    members <- members.Add f.Id
                    changed <- true
        let named (ids: Set<IRId>) = ids |> Set.toList |> List.map (fun id -> $"`{nameOf id}`") |> String.concat ", "
        let assignedHit = Set.intersect members assigned
        let foreignHit =
            let hit = Set.intersect members foreignRefs
            if hit.IsEmpty then hit else Set.intersect hit leadsHere.Value
        match admission {
                  do! tnNoneAssigned assignedHit.Count (named assignedHit)
                  do! tnNoneForeign foreignHit.Count (named foreignHit) } with
        | Error why -> Error why
        | Ok () ->
            let writingBinding =
                [ 0 .. arr.Length - 1 ] |> List.tryFind (fun i ->
                    not (Set.isEmpty (Set.intersect (payRefs[i]) members)) && writes (payX[i]))
            match writingBinding with
            | Some i -> Error $"`{arr[i].Name}` names {named (Set.intersect (payRefs[i]) members)} and may write (an assignment, a call to a writing callable, or an unresolved call -- a write to local storage counts: the copy it relies on is the one elided)"
            | None ->
                let writingFn =
                    calleeRefs |> List.tryFind (fun (f, _) -> members.Contains f.Id && writes (callableX[f.Id]))
                match writingFn with
                | Some (f, refs) -> Error $"function `{f.SourceName}` names {named (Set.intersect refs members)} and may write (an assignment, a writing callee or an unresolved call)"
                | None ->
                    let derived = Set.difference members seeds
                    Ok ($"never written: no assignment, mutating call or writing function names {named seeds}"
                        + (if derived.IsEmpty then "" else $" or a value that may share their storage ({named derived})"))

    judge, graph

let internal aliasWriteClosure programFuncs foreignRefs modul =
    aliasAnalysis programFuncs foreignRefs modul |> fst

/// The plain array shape the two copy paths (C++ materializeArrayCopyForm,
/// the LLVM lane's copyArr) handle: one stored pool, plain or compact.
let internal aliasableArrayType (t: IRType) : bool =
    match stripUnits t with
    | ArrayElem at ->
        not at.IsVirtual
        && not at.IndexTypes.IsEmpty
        && at.IndexTypes |> List.forall (fun ix ->
            ix.IxKind = IxKPlain
            && (match ix.Symmetry with SymNone | SymSymmetric | SymAntisymmetric | SymHermitian -> true | _ -> false))
    | _ -> false

/// The axis-index list of an array type, for the normal form's type check.
let private axisIds (t: IRType) : IRId list option =
    match stripUnits t with
    | ArrayElem at -> Some (at.IndexTypes |> List.map _.Id)
    | _ -> None


let private tnfOpText (op: TnfOp) =
    match op with
    | TnfSwap (a, b) -> $"[{a}, {b}]"
    | TnfNeg -> "negate"
    | TnfConj -> "conjugate"

let private tnfChainText (ops: TnfOp list) = ops |> List.map tnfOpText |> String.concat " then "

/// Peel a chain: its ops INNERMOST first, and the base under it.
let private tnfPeel (e: IRExpr) : TnfOp list * IRExpr =
    // WALKER: spine -- peels transpose / negate / conjugate nodes off a chain; default (ops, b) = "the chain's base", safe because tnfRebuild puts the normal form back over that same base untouched
    let rec go (acc: TnfOp list) (e: IRExpr) =
        match e with
        | IRTranspose (inner, d1, d2) -> go (TnfSwap (d1, d2) :: acc) inner
        | IRArrayNegate inner -> go (TnfNeg :: acc) inner
        | IRArrayConjugate inner -> go (TnfConj :: acc) inner
        | b -> (acc, b)
    go [] e

/// Rebuild ops (innermost first) over a base.
let private tnfRebuild (ops: TnfOp list) (b: IRExpr) : IRExpr =
    ops |> List.fold (fun acc op ->
        match op with
        | TnfSwap (x, y) -> IRTranspose (acc, x, y)
        | TnfNeg -> IRArrayNegate acc
        | TnfConj -> IRArrayConjugate acc) b

/// The LOGICAL dimension count of an array type (a rank-k compact group is k
/// dims; IRTranspose numbers dims, not index slots).
let private dimCount (t: IRType) : int option =
    match stripUnits t with
    | ArrayElem at -> Some (at.IndexTypes |> List.sumBy (fun ix -> max 1 ix.Rank))
    | _ -> None

/// THE NORMAL FORM of a chain over a base of `rank` dims: the composed
/// permutation as its minimal swaps, then ONE negation iff the chain negates
/// an odd number of times, then ONE conjugation iff it conjugates an odd
/// number of times. Sound because both actions are exact involutions on every
/// stored cell -- `-(-x)` and `conj(conj(z))` flip a sign bit twice, so signed
/// zeros and NaN payloads come back bit-identical, and integer negation wraps
/// and wraps back -- that commute with each other and with a coordinate
/// permutation (an action changes each cell's value, a swap its position).
/// Returns the permutation, the normal form, and whether the minimal swaps
/// reproduce the permutation.
let private tnfNormal (rank: int) (ops: TnfOp list) : int[] * TnfOp list * bool =
    normal rank ops

/// What the normal form does with one chain (records are the caller's).
type private TnfOutcome =
    | TnfKeep                                  // a one-node chain: nothing to compose
    | TnfAlready of shape: string * nfLen: int // its normal form is no shorter
    | TnfDecline of why: string * shape: string
    | TnfApply of expr: IRExpr * shape: string * why: string * proof: ProofObligations.Evidence

/// The setup of `normalizeTransposesModule` that its three absorptions read, built once per call (cleanup
/// item 2). Field names are the bindings' own, so the lifted bodies read them unchanged.
type private TnContext =
    { builder: IRBuilder
      enabled: bool
      byId: Map<IRId, IRBinding>
      chainOf: IRBinding -> Result<string * IRBinding list, string>
      closure: Lazy<Set<IRId> -> Result<string, string>>
      kernelOf: IRExpr -> IRCallable option
      mayWrite: IRExpr -> bool
      readsForeign: IRExpr list -> bool
      rank2Dense: IRType -> (IRIndexType * IRIndexType) option
      extentTxt: IRIndexType -> string
      nameOfExpr: IRExpr -> string
      storedBase: Set<IRId> -> IRExpr -> Result<string, string>
      strictRule: string
      resolveExpr: IRExpr -> IRCallable option
      deferredOf: IRId -> IRExpr option
      isDeferredId: IRId -> bool
      foldLicence: string -> IRCallable option -> IRBinOp option -> bool -> Result<string, string>
      storage: Set<IRId> -> ProofObligations.Stability
      reproVetoed: IRCallable -> bool
      absorbedRecord: string -> string -> string -> string -> IRIndexType -> IRIndexType -> string -> string ->
                      (unit -> IRExpr * ProofObligations.Evidence) -> IRExpr option }

/// The POINTWISE-MAP absorption of a transposed operand (lifted from normalizeTransposesModule, cleanup
/// item 2): the setup through the context, the minted-kernel list as a parameter.
let private tnAbsorbPointwise (ctx: TnContext) (mintedKernels: ResizeArray<IRId * IRCallable>) (b: IRBinding) (v: IRExpr) : IRExpr =
    let { nameOfExpr = nameOfExpr; rank2Dense = rank2Dense; kernelOf = kernelOf; byId = byId; chainOf = chainOf;
          mayWrite = mayWrite; closure = closure; builder = builder; extentTxt = extentTxt; enabled = enabled } = ctx
    match v with
    | IRCompute (IRApplyCombinator info)
        when info.Arrays |> List.exists (function IRTranspose _ -> true | _ -> false) ->
        let opsTxt = info.Arrays |> List.map (function IRTranspose (x, d1, d2) -> $"transpose({nameOfExpr x}, [{d1}, {d2}])" | a -> nameOfExpr a) |> String.concat ", "
        let consumer = $"the pointwise map over ({opsTxt})"
        let decline (why: string) =
            recordTransposeNF b.Name (Blade.Effects.Declined why) [ $"{consumer} keeps each transposed operand's copy" ]
            v
        let outAxes = rank2Dense info.OutputType
        let kernel = kernelOf info.Kernel
        let operandProblem =
            info.Arrays |> List.tryPick (fun a ->
                match a with
                | IRTranspose (IRVar (x, xt), d1, d2) when min d1 d2 = 0 && max d1 d2 = 1 && (rank2Dense xt).IsSome && byId.ContainsKey x ->
                    match chainOf (byId[x]) with
                    | Error why -> Some $"the transposed operand {why}"
                    | Ok _ -> None
                | IRTranspose _ -> Some "a transposed operand is not a rank-2 swap of a top-level array"
                | IRVar (y, yt) when (rank2Dense yt).IsSome && byId.ContainsKey y ->
                    match chainOf (byId[y]) with
                    | Error why -> Some $"the operand {why}"
                    | Ok _ -> None
                | _ -> Some "an operand is not a named dense rank-2 top-level array")
        match info.Loop, outAxes, kernel with
        | _, _, _ when info.HasReynolds || info.KernelOutputRank <> 0 || not info.KernelTDims.IsEmpty
                       || info.KernelInputRanks |> List.exists (fun r -> r <> 0) ->
            decline "v1 absorbs only a scalar-cell kernel (input ranks 0, output rank 0, no reynolds)"
        | IRMethodFor _, Some (ix0, ix1), Some c ->
            let staticAxes = [ ix0; ix1 ] |> List.forall (fun ix -> match ix.Extent with IRLit (IRLitInt _) -> true | _ -> false)
            match admission {
                      do! require staticAxes "the output's extents are not literals (v1 builds the range over literal extents)"
                      do! require (not (c.Params.Length <> info.Arrays.Length)) "the kernel's arity is not the operand count"
                      do! tnKernelCaptureFree c
                      do! tnKernelUnrequested c
                      do! tnKernelNoWrite (mayWrite c.Body) c
                      do! tnKernelAfterOperands (info.Arrays |> List.exists (fun a -> collectVarRefsIR a |> Set.exists (fun r -> r >= c.Id))) c
                      do! noProblem operandProblem } with
            | Error why -> decline why
            | Ok () ->
            // every transposed base must be NEVER WRITTEN: the copy was a
            // snapshot at this binding, the gather reads the base wherever
            // the map finally runs (a later pass may move it to its reader)
            let bases =
                info.Arrays |> List.choose (function IRTranspose (IRVar (x, _), _, _) -> Some x | _ -> None) |> List.distinct
            let seeds =
                bases |> List.collect (fun x -> match chainOf (byId[x]) with Ok (_, ch) -> ch |> List.map _.Id | Error _ -> [ x ])
                |> Set.ofList
            match closure.Force() seeds with
            | Error why -> decline $"a transposed base may be written ({why}): the copy is the snapshot that keeps the earlier cells"
            | Ok whyNever ->
            let tagTy (ix: IRIndexType) =
                match ix.Tag with
                | Some t -> IRTIdxTagged (IRTScalar ETInt64, IRefNamed t)
                | None -> IRTScalar ETInt64
            let rix = [ ix0; ix1 ] |> List.map (fun ix -> { ix with Id = builder.FreshId() })
            let pi = builder.FreshId()
            let pj = builder.FreshId()
            let vi = IRVar (pi, tagTy ix0)
            let vj = IRVar (pj, tagTy ix1)
            let reads =
                info.Arrays |> List.map (fun a ->
                    match a with
                    | IRTranspose (x, _, _) -> IRIndex (x, [ vj; vi ], None)
                    | a -> IRIndex (a, [ vi; vj ], None))
            // A binder-free kernel body is inlined (its parameters replaced
            // by the reads: pure subscripts, so a repeated parameter only
            // repeats a read); any other kernel is called.
            let binderFree =
                let mutable ok = true
                iterIRExpr (fun n ->
                    match n with
                    | IRLet _ | IRForRange _ | IRMatch _ | IRApplyCombinator _ | IRComposeApply _ | IRReduce _
                    | IRReduceCompute _ | IRMethodFor _ | IRObjectFor _ | IRAssign _ -> ok <- false
                    | _ -> ()) c.Body
                ok
            let body =
                if binderFree then
                    substituteIRVars (List.zip (c.Params |> List.map _.VarId) reads |> Map.ofList) c.Body
                else IRApp (info.Kernel, reads, c.RetType)
            let parms : IRParam list =
                [ { Name = "__tnf_i"; Type = tagTy ix0; Index = 0; VarId = pi; Stated = [] }
                  { Name = "__tnf_j"; Type = tagTy ix1; Index = 1; VarId = pj; Stated = [] } ]
            let lam =
                { mkLambdaCallable builder parms body c.RetType [] false [] [] false false 256 false
                    with SourceName = anonymousCallableName (Some b.Name) "lambda" }
            let rangeAt : IRArrayType = { ElemType = tagTy ix1; IndexTypes = rix; IsVirtual = true; Identity = None }
            let range = IRRange (rix, None)
            let ident = coIterIdentityOf builder range
            let mf : MethodForInfo =
                { Arrays = [ range ]; Identities = [ ident ]; ArrayTypes = [ rangeAt ]; SDimsPerArray = [ 2 ]
                  TotalSDims = 2; SharedIndexTypes = [] }
            let apply =
                IRApplyCombinator
                    { Loop = IRMethodFor mf
                      Kernel = IRVar (lam.Id, mkFuncArrow [ tagTy ix0; tagTy ix1 ] c.RetType)
                      Arrays = [ range ]; Identities = [ ident ]; ArrayTypes = [ rangeAt ]; SharedIndexTypes = []
                      SymcomStates = [ SCNeither; SCNeither ]; TriangularLevels = [ false; false ]
                      SDimsPerArray = [ 2 ]; KernelInputRanks = [ 0; 0 ]; KernelOutputRank = 0
                      KernelTDims = []; SpeedupFactor = 1L; ReynoldsSpeedup = 1L; HasReynolds = false
                      OutputType = info.OutputType; IsCoIteration = false }
            let others =
                info.Arrays |> List.choose (function IRTranspose _ -> None | a -> Some (nameOfExpr a))
            let surviving =
                if others.IsEmpty then "the output's"
                else $"""the output's (= {others |> String.concat ", "}'s, which share its index space)"""
            let andOthers = if others.IsEmpty then "" else " and every untransposed operand"
            let ev =
                [ $"transpose absorbed into {consumer} (kernel `{c.SourceName}`)"
                  $"the surviving traversal is {surviving} row-major nest range<{extentTxt ix0}, {extentTxt ix1}>: forward and contiguous over the output{andOthers}; each transposed base is read once per cell at the swapped coordinate (a gather)"
                  "legal in every build, strict included: no fold, so no order question -- each output cell is the kernel applied to the same operand values, so every cell keeps its bits"
                  $"the transposed base(s): {whyNever} (the copy's snapshot is unobservable)"
                  "no transpose copy, no pool" ]
            if not enabled then
                recordTransposeNF b.Name (Blade.Effects.Declined "disabled by BLADE_TRANSPOSE_ELIDE") ev
                v
            else
                let proof = ComputationReplay.point info c lam apply (ctx.storage seeds)
                if acceptComputation b.Name proof ev then
                    mintedKernels.Add((c.Id, lam))
                    IRCompute apply
                else v
        | IRMethodFor _, None, _ -> decline "the output is not a dense rank-2 array over two plain axes"
        | _, _, None -> decline "the map's kernel does not resolve to a callable"
        | _ -> decline "the map is not a method_for application"
    | _ -> v

/// A FOLD OF EVERY ROW OF A TRANSPOSE (`blade plan` rule `column-fold`): `method_for(transpose(X, [0, 1])) <@>
/// lambda(col) -> reduce(col, op)`, or `prodsum(col, w)`, in a function body. The transpose is built for one reader, so
/// the map becomes the one over X's columns, `method_for(range<C>) <@> lambda(j) -> reduce(method_for(range<R>) <@>
/// lambda(i) -> X(i, j) * w(i), op)`: each column's cells in the same order, so the same bits. The C++ lane then runs it
/// row by row (CodeGenLoopNest.tryGenColumnFoldNest).
/// `stored`: the arrays of this body with cells of their own; `writes`: the body writes something (the transposed copy
/// was a snapshot). The result is computed where the map stood: nothing in it can fail or be seen to run.
let private tnRowFoldOfTranspose (ctx: TnContext) (mintedKernels: ResizeArray<IRId * IRCallable>) (subject: string) (writes: bool) (stored: Set<IRId>) (info: ApplyInfo) : IRExpr option =
    let builder = ctx.builder
    match info.Arrays, info.Loop, ctx.kernelOf info.Kernel with
    | [ IRTranspose (IRVar (x, xt), d1, d2) ], IRMethodFor _, Some c
        when min d1 d2 = 0 && max d1 d2 = 1 && c.Params.Length = 1 && info.KernelInputRanks = [ 1 ] && info.KernelOutputRank = 0
             && not info.HasReynolds && info.KernelTDims.IsEmpty ->
        let row = c.Params.Head.VarId
        let elemOf (t: IRType) = match stripUnits t with ArrayElem at -> (match stripUnits at.ElemType with IRTScalar et -> Some et | _ -> None) | _ -> None
        let literalAxis (ix: IRIndexType) = match ix.Extent with IRLit (IRLitInt n) -> n >= 4L | _ -> false
        let outIndex = match stripUnits info.OutputType with ArrayElem at when at.IndexTypes.Length = 1 -> Some at.IndexTypes.Head | _ -> None
        let zero (et: ElemType) (negative: bool) =
            match et with
            | ETFloat64 | ETFloat32 -> Some (IRLit (IRLitFloat (if negative then -0.0 else 0.0)))
            | ETInt64 | ETInt32 -> Some (IRLit (IRLitInt 0L))
            | _ -> None
        // the fold: its kernel, its seed, and the cell's term from X's cell and the inner index
        let vectorOk (e: IRExpr) =
            match e with
            | IRVar (w, t) -> stored.Contains w && (match stripUnits t with ArrayElem at -> not at.IsVirtual && at.IndexTypes.Length = 1 && at.IndexTypes.Head.IxKind = IxKPlain && at.IndexTypes.Head.Symmetry = SymNone | _ -> false)
            | _ -> false
        let plan =
            match elemOf xt, c.Body with
            | Some et, IRReduce (IRVar (r, _), fk, None) when r = row ->
                (match ctx.kernelOf fk with
                 | Some f ->
                     (match f.Params, f.Body with
                      | [ p0; p1 ], IRBinOp (_, IRAdd, IRVar (a, _), IRVar (b, _), _) when a = p0.VarId && b = p1.VarId ->
                          zero et true |> Option.map (fun z -> (Choice1Of2 fk, z, (fun (cell: IRExpr) (_: IRExpr) -> cell)))
                      | _ -> None)
                 | None -> None)
            | Some et, IRProdSum ops
                when ops |> List.exists (function IRVar (r, _) -> r = row | _ -> false)
                     && ops |> List.forall (function IRVar (r, _) when r = row -> true | e -> vectorOk e && elemOf (typeOf e) = Some et) ->
                let term (cell: IRExpr) (vi: IRExpr) =
                    ops |> List.map (function IRVar (r, _) when r = row -> cell | w -> IRIndex (w, [ vi ], None))
                    |> List.reduce (fun l r -> IRBinOp (IRElementwise, IRMul, l, r, SrcLoc.Nowhere))
                zero et false |> Option.map (fun z -> (Choice2Of2 (IRTScalar et), z, term))
            | _ -> None
        let decline (why: string) =
            Blade.Effects.Decisions.record
                { Blade.Effects.Rule = "column-fold"; Version = 1; Span = noSpan; Subject = subject
                  Outcome = Blade.Effects.Declined why; Evidence = [ "the transpose is built and its rows are folded" ] }
            None
        (match ctx.rank2Dense xt, outIndex, plan with
         | Some (ixR, ixC), Some ixOut, Some (foldKernel, seed, term) ->
             match admission {
                       do! require (columnFoldsEnabled ()) "disabled by BLADE_COLUMN_FOLDS"
                       do! require (stored.Contains x) "the transposed array is not a parameter or a computed local of this function"
                       do! require (not writes) "the function writes, and the transposed copy is the snapshot that keeps the earlier cells"
                       do! require (literalAxis ixR && literalAxis ixC) "an axis has no literal length of at least 4"
                       do! require (not c.IsOmpParallel && not c.IsCudaKernel && not c.IsMpiParallel) "the kernel asks for threads or a device" } with
             | Error why -> decline why
             | Ok () ->
                 let tagTy (ix: IRIndexType) =
                     match ix.Tag with
                     | Some t -> IRTIdxTagged (IRTScalar ETInt64, IRefNamed t)
                     | None -> IRTScalar ETInt64
                 let pi, pj = builder.FreshId(), builder.FreshId()
                 let vi, vj = IRVar (pi, tagTy ixR), IRVar (pj, tagTy ixC)
                 let elemTy = match stripUnits xt with ArrayElem at -> at.ElemType | t -> t
                 let body = term (IRIndex (IRVar (x, xt), [ vi; vj ], None)) vi
                 let xCapture : CaptureInfo =
                     match c.Captures |> List.tryFind (fun k -> k.Id = x) with
                     | Some k -> k
                     | None -> { Id = x; Name = $"__v{x}"; Type = xt; IsMutable = false }
                 let captures = xCapture :: (c.Captures |> List.filter (fun k -> k.Id <> x))
                 let named (l: IRCallable) = { l with SourceName = anonymousCallableName (Some subject) "lambda"; IsRepro = c.IsRepro }
                 let index (name: string) (id: IRId) (ix: IRIndexType) : IRParam = { Name = name; Type = tagTy ix; Index = 0; VarId = id; Stated = [] }
                 let inner =
                     named (mkLambdaCallable builder [ index "__cfi" pi ixR ] body elemTy
                                ({ Id = pj; Name = "__cfj"; Type = tagTy ixC; IsMutable = false } :: captures) false [] [] false false 256 false)
                 let foldExpr =
                     match foldKernel with
                     | Choice1Of2 fk -> fk
                     | Choice2Of2 sc ->
                         // prodsum's own sum, as a kernel: it carries the body's demand
                         let a, b = builder.FreshId(), builder.FreshId()
                         let add =
                             named (mkLambdaCallable builder
                                        [ { Name = "a"; Type = sc; Index = 0; VarId = a; Stated = [] }; { Name = "b"; Type = sc; Index = 1; VarId = b; Stated = [] } ]
                                        (IRBinOp (IRElementwise, IRAdd, IRVar (a, sc), IRVar (b, sc), SrcLoc.Nowhere)) sc [] false [] [] false false 256 false)
                         mintedKernels.Add((c.Id, add))
                         IRVar (add.Id, mkFuncArrow [ sc; sc ] sc)
                 let mapOver (ix: IRIndexType) (kernel: IRCallable) (param: IRType) (out: IRType) (outAt: IRType) =
                     let ix' = { ix with Id = builder.FreshId() }
                     let range = IRRange ([ ix' ], None)
                     let at : IRArrayType = { ElemType = tagTy ix; IndexTypes = [ ix' ]; IsVirtual = true; Identity = None }
                     let ident = coIterIdentityOf builder range
                     IRApplyCombinator
                         { Loop = IRMethodFor { Arrays = [ range ]; Identities = [ ident ]; ArrayTypes = [ at ]; SDimsPerArray = [ 1 ]; TotalSDims = 1; SharedIndexTypes = [] }
                           Kernel = IRVar (kernel.Id, mkFuncArrow [ param ] out)
                           Arrays = [ range ]; Identities = [ ident ]; ArrayTypes = [ at ]; SharedIndexTypes = []
                           SymcomStates = [ SCNeither ]; TriangularLevels = [ false ]
                           SDimsPerArray = [ 1 ]; KernelInputRanks = [ 0 ]; KernelOutputRank = 0
                           KernelTDims = []; SpeedupFactor = 1L; ReynoldsSpeedup = 1L; HasReynolds = false
                           OutputType = outAt; IsCoIteration = false }
                 let column = mapOver ixR inner (tagTy ixR) elemTy (mkArrayLike { ElemType = elemTy; IndexTypes = [ ixR ]; IsVirtual = false; Identity = None })
                 let outer =
                     named (mkLambdaCallable builder [ index "__cfj" pj ixC ] (IRReduceCompute (column, foldExpr, seed)) c.RetType captures false [] [] false false 256 false)
                 mintedKernels.Add((c.Id, inner))
                 mintedKernels.Add((c.Id, outer))
                 Blade.Effects.Decisions.record
                     { Blade.Effects.Rule = "column-fold"; Version = 1; Span = noSpan; Subject = subject; Outcome = Blade.Effects.Applied
                       Evidence = [ $"no transpose of the {ctx.extentTxt ixR} x {ctx.extentTxt ixC} array: its columns are folded where they stand, each in the written order (bitwise)" ] }
                 Some (IRCompute (mapOver { ixOut with Extent = ixC.Extent } outer (tagTy ixC) c.RetType info.OutputType))
         | _ -> None)
    | _ -> None

// These are compiler facts at this site. Lean independently checks which
// facts each theorem needs. Strict replay does not require a total kernel.
let private foldPolicy (ctx: TnContext) prms x inRepro seed kernel mapKernel refs : ComputationReplay.Policy =
    let total (c: IRCallable) =
        IRTotality.auditCallable ctx.resolveExpr ctx.deferredOf ctx.isDeferredId c [] |> Result.isOk
    let writes (c: IRCallable) = ctx.mayWrite c.Body
    { Stored = ctx.storedBase prms x |> Result.isOk
      Writes = ctx.mayWrite seed || Option.exists writes kernel || Option.exists writes mapKernel
      ForeignRead = ctx.readsForeign (seed :: refs)
      Repro = inRepro || Blade.Toolchain.fpReproEnabled () || Option.exists ctx.reproVetoed kernel
      Total = Option.forall total kernel
      MapTotal = Option.forall total mapKernel }

/// FORM B of the fold absorption, the fused terminal (lifted from normalizeTransposesModule, cleanup
/// item 2): the setup through the context.
let private tnAbsorbFoldCompute (ctx: TnContext) (subject: string) (inRepro: bool) (prms: Set<IRId>) (comp: IRExpr) (k: IRExpr) (seed: IRExpr) : IRExpr =
    let { kernelOf = kernelOf; nameOfExpr = nameOfExpr; rank2Dense = rank2Dense; foldLicence = foldLicence;
          resolveExpr = resolveExpr; deferredOf = deferredOf; isDeferredId = isDeferredId; mayWrite = mayWrite;
          readsForeign = readsForeign; storedBase = storedBase; absorbedRecord = absorbedRecord; builder = builder } = ctx
    let asWritten = IRReduceCompute (comp, k, seed)
    match comp with
    | IRApplyCombinator mi when (match mi.Arrays with [ IRTranspose _ ] -> true | _ -> false) ->
        let (x, d1, d2) = match mi.Arrays with [ IRTranspose (x, d1, d2) ] -> (x, d1, d2) | _ -> Blade.Failure.unreachable "optimizer (transpose)" "an operand list its guard excluded"
        let kernel = kernelOf k
        let kname = match kernel with Some c -> $"`{c.SourceName}`" | None -> "its kernel"
        let consumer = $"the fused fold reduce(method_for(transpose({nameOfExpr x}, [{d1}, {d2}])) <@> .., {kname}, seeded)"
        let keep (why: string) =
            recordTransposeNF subject (Blade.Effects.Declined why)
                [ $"{consumer} keeps the transposed copy and folds it in ITS ascending storage order" ]
            asWritten
        match rank2Dense (try typeOf x with _ -> IRTUnit), (match mi.Loop with IRMethodFor mf -> Some mf | _ -> None) with
        | None, _ -> keep "v1 absorbs a transpose into a fold only over a dense rank-2 operand (two plain axes)"
        | _, None -> keep "the map is not a method_for application"
        | Some (ix0, ix1), Some mf ->
        if mi.IsCoIteration || mi.HasReynolds || mi.KernelInputRanks <> [ 0 ] || mi.KernelOutputRank <> 0 then
            keep "v1 absorbs only a one-operand scalar-cell map under the fold"
        else
        match foldLicence kname kernel None inRepro with
        | Error why -> keep why
        | Ok licence ->
        match kernelOf mi.Kernel with
        | None -> keep "the map kernel does not resolve to a callable"
        | Some mk ->
        match IRTotality.auditCallable resolveExpr deferredOf isDeferredId mk [] with
        | Error why -> keep $"the map kernel `{mk.SourceName}` is not proved total ({why}): its evaluations would move with the traversal"
        | Ok () ->
        match admission {
                  do! tnMapKernelNoWrite (mayWrite mk.Body) mk
                  do! require (not (mayWrite seed)) "the fold's seed may write (the transposed copy was taken before it ran)"
                  do! require (not (readsForeign [ k; mi.Kernel; seed ])) "the kernel or seed reads a value bound in another module (its writes are not audited here)" } with
        | Error why -> keep why
        | Ok () ->
        match storedBase prms x, stripUnits (try typeOf x with _ -> IRTUnit) with
        | Error why, _ -> keep why
        | Ok baseHow, ArrayElem xat ->
            let traversal = $"the map iterates {nameOfExpr x} itself, so the fused fold reads it forward and contiguously in its ascending SOURCE order (the map kernel `{mk.SourceName}` is total, so moving its evaluations moves no failure)"
            absorbedRecord subject consumer (nameOfExpr x) licence ix0 ix1 baseHow traversal (fun () ->
                let ident = coIterIdentityOf builder x
                let outElem = match stripUnits mi.OutputType with ArrayElem oat -> oat.ElemType | t -> t
                let out' =
                    match mi.OutputType with
                    | IRTUnitAnnotated (_, u) -> IRTUnitAnnotated (mkArrayArrow xat.IndexTypes outElem None, u)
                    | _ -> mkArrayArrow xat.IndexTypes outElem None
                let mf' = { mf with Arrays = [ x ]; Identities = [ ident ]; ArrayTypes = [ xat ] }
                let candidate =
                    IRReduceCompute (IRApplyCombinator { mi with Loop = IRMethodFor mf'; Arrays = [ x ]; Identities = [ ident ]; ArrayTypes = [ xat ]; OutputType = out' }, k, seed)
                let facts = foldPolicy ctx prms x inRepro seed kernel (Some mk) [ k; mi.Kernel ]
                candidate, ComputationReplay.foldCompute facts kernelOf mi k seed candidate)
            |> Option.defaultValue asWritten
        | Ok _, _ -> keep "the transposed base has no array type"
    | _ -> asWritten

/// FORM A of the fold absorption, the rank-K desugar's nest (lifted from normalizeTransposesModule,
/// cleanup item 2): the setup through the context.
let private tnAbsorbFoldNest (ctx: TnContext) (subject: string) (inRepro: bool) (prms: Set<IRId>) (src: IRId) (tv: IRExpr) (body: IRExpr) : IRExpr option =
    let { kernelOf = kernelOf; nameOfExpr = nameOfExpr; rank2Dense = rank2Dense; foldLicence = foldLicence;
          mayWrite = mayWrite; readsForeign = readsForeign; storedBase = storedBase; extentTxt = extentTxt;
          enabled = enabled; strictRule = strictRule; absorbedRecord = absorbedRecord } = ctx
    match tv, body with
    | IRTranspose (x, d1, d2),
      IRLet (acc, seed,
             IRLet (dA, IRForRange (a, (IRLit (IRLitInt 0L) as loA), hiA,
                                    IRLet (dB, IRForRange (b, (IRLit (IRLitInt 0L) as loB), hiB,
                                                           IRLet (dC, IRAssign (IRVar (acc2, accTy), comb), IRLit IRLitUnit)),
                                           IRLit IRLitUnit)),
                    (IRVar (acc3, _) as res)))
        when acc = acc2 && acc = acc3 ->
        let readOf (e: IRExpr) =
            match e with
            | IndexOfNamed (s, _, [ IRVar (ia, ta); IRVar (ib, tb) ], _) when s = src && ia = a && ib = b -> Some (ta, tb)
            | _ -> None
        let shape =
            match comb with
            | IRBinOp (mode, op, IRVar (acc4, at), rd, loc) when acc4 = acc ->
                readOf rd |> Option.map (fun (ta, tb) -> (None, Some op, ta, tb, fun (newRead: IRExpr) -> IRBinOp (mode, op, IRVar (acc4, at), newRead, loc)))
            | IRApp (kf, [ IRVar (acc4, at); rd ], rt) when acc4 = acc ->
                readOf rd |> Option.map (fun (ta, tb) -> (Some kf, None, ta, tb, fun (newRead: IRExpr) -> IRApp (kf, [ IRVar (acc4, at); newRead ], rt)))
            | _ -> None
        match shape with
        | None -> None
        | Some (kf, op, ta, tb, rebuildComb) ->
        let kernel = kf |> Option.bind kernelOf
        let kname =
            match kernel, op with
            | Some c, _ -> $"`{c.SourceName}`"
            | None, Some o -> $"`{operatorFunctionName o}`"
            | _ -> "its kernel"
        let consumer = $"the full fold reduce(transpose({nameOfExpr x}, [{d1}, {d2}]), {kname}) (the rank-2 accumulator nest)"
        let keep (why: string) =
            recordTransposeNF subject (Blade.Effects.Declined why)
                [ $"{consumer} keeps the transposed copy and folds it in ITS ascending storage order" ]
            Some (IRLet (src, tv, body))
        match rank2Dense (try typeOf x with _ -> IRTUnit) with
        | None -> keep "v1 absorbs a transpose into a fold only over a dense rank-2 operand (two plain axes)"
        | Some (ix0, ix1) ->
        let project strict candidate =
            let facts = foldPolicy ctx prms x inRepro seed kernel None (Option.toList kf)
            let facts =
                match op with
                | Some (IRAdd | IRMul | IRAnd | IROr) | None -> facts
                | _ -> { facts with Total = false }
            ComputationReplay.foldNest facts strict kernelOf src tv body candidate
        match foldLicence kname kernel (if kf.IsNone then op else None) inRepro with
        | Error why ->
            // PM25 (round 4 wave 3, B2): the STRICT fold's EXACT CHAIN. A
            // strict fold of transpose(X) must visit the transposed copy's
            // cells in ITS ascending order -- outer over X's second axis,
            // inner over its first -- and that sequence is X(b, a) read in
            // the SAME nest: the same terms, the same order, the same seed
            // and association, the same kernel applications (so the same
            // failures, in the same order), bitwise in every build. Only
            // the copy goes: legal when nothing the fold runs can write X
            // (the copy shielded the fold from such a write): a
            // write-free kernel and seed, and a base proved stored.
            match admission {
                      do! tnLicenceDeclineStands (kf.IsSome && kernel.IsNone) why
                      return! tnExactChainToo why (admission {
                          do! tnKernelNoWriteShield (match kernel with Some c -> mayWrite c.Body | None -> false) kname
                          do! require (not (mayWrite seed)) "the fold's seed may write (the transposed copy was taken before it ran)"
                          do! require (not (readsForeign ((Option.toList kf) @ [ seed ]))) "the kernel or seed reads a value bound in another module (its writes are not audited here)"
                          return! storedBase prms x }) } with
            | Error why2 -> keep why2
            | Ok baseHow ->
            let ev =
                [ $"the strict fold keeps its exact chain: the nest still runs outer {extentTxt ix1} x inner {extentTxt ix0} -- the transposed copy's ascending order -- reading {nameOfExpr x}(b, a) in place (a strided walk); the same terms in the same order from the same seed, with the same association and the same kernel applications, so bitwise the copy's fold in every build (no reorder licence is used: {why})"
                  baseHow
                  $"the kernel {kname} and the seed write nothing, so no write can reach {nameOfExpr x} between the copy point and any read"
                  "no transpose copy, no pool" ]
            if not enabled then
                recordTransposeNF subject (Blade.Effects.Declined "disabled by BLADE_TRANSPOSE_ELIDE") ev
                Some (IRLet (src, tv, body))
            else
                let xRead = match x with IRVar _ -> x | _ -> IRVar (src, typeOf x)
                let comb' = rebuildComb (IRIndex (xRead, [ IRVar (b, tb); IRVar (a, ta) ], None))
                let nest' =
                    IRLet (dA, IRForRange (a, loA, hiA,
                                           IRLet (dB, IRForRange (b, loB, hiB,
                                                                  IRLet (dC, IRAssign (IRVar (acc, accTy), comb'), IRLit IRLitUnit)),
                                                  IRLit IRLitUnit)),
                           res)
                let inner = IRLet (acc, seed, nest')
                if acceptComputation subject (project true inner) ($"transpose absorbed into {consumer} (strict exact chain)" :: ev) then
                    Some (match x with IRVar _ -> inner | _ -> IRLet (src, x, inner))
                else Some (IRLet (src, tv, body))
        | Ok licence ->
        match admission {
                  do! tnFoldKernelResolves (kf.IsSome && kernel.IsNone) strictRule
                  do! require (not (mayWrite seed)) "the fold's seed may write (the transposed copy was taken before it ran)"
                  do! require (not (readsForeign ((Option.toList kf) @ [ seed ]))) "the kernel or seed reads a value bound in another module (its writes are not audited here)" } with
        | Error why -> keep why
        | Ok () ->
        match storedBase prms x with
        | Error why -> keep why
        | Ok baseHow ->
        let traversal = $"the nest runs over {nameOfExpr x}'s own axes, outer {extentTxt ix0} x inner {extentTxt ix1}, reading it forward and contiguously in its ascending SOURCE order instead of the transposed copy's order"
        absorbedRecord subject consumer (nameOfExpr x) licence ix0 ix1 baseHow traversal (fun () ->
            let xRead = match x with IRVar _ -> x | _ -> IRVar (src, typeOf x)
            let comb' = rebuildComb (IRIndex (xRead, [ IRVar (b, tb); IRVar (a, ta) ], None))
            let nest' =
                IRLet (dA, IRForRange (b, loB, hiB,
                                       IRLet (dB, IRForRange (a, loA, hiA,
                                                              IRLet (dC, IRAssign (IRVar (acc, accTy), comb'), IRLit IRLitUnit)),
                                              IRLit IRLitUnit)),
                       res)
            let inner = IRLet (acc, seed, nest')
            (match x with IRVar _ -> inner | _ -> IRLet (src, x, inner)), project false inner)
        |> Option.orElseWith (fun () -> Some (IRLet (src, tv, body)))
    | _ -> None

/// Rewrite every transpose chain of the module to its normal form (rule 1
/// above), including a chain THROUGH a named binding (`let C = transpose(M,
/// ..)` read by `transpose(C, ..)`, rule 1b). `foreignRefs`: the ids other
/// modules name (the closure's check). `singleModule`: the program is this
/// one module (a print selection then names its bindings, which decides
/// whether a named chain's intermediate is still printed).
let normalizeTransposesModule (builder: IRBuilder) (programFuncs: IRCallable list) (foreignRefs: Set<IRId>) (singleModule: bool) (modul: IRModule) : IRModule =
    let enabled = transposeElideEnabled ()
    let byId = modul.Bindings |> List.map (fun b -> (b.Id, b)) |> Map.ofList
    let indexOf = modul.Bindings |> List.mapi (fun i b -> (b.Id, i)) |> Map.ofList
    let chainOf = freshStoredChain modul
    let analysis = lazy (aliasAnalysis programFuncs foreignRefs modul)
    let closure = lazy (fst analysis.Value)
    // Replay the type checker's selected value against the pre-rewrite IR.
    // This separate channel also runs when the transpose gate is disabled.
    let incoming, remaining =
        (plans ()).IdentityInputs |> List.partition (fun item -> item.Scope = modul.Name)
    let stability seeds : ProofObligations.Stability =
        { Graph = (snd analysis.Value).Value; Seeds = Set.toList seeds }
    if not incoming.IsEmpty then
        let capture (item: StructuralReplay.Pending) : ProofObligations.Site =
            let evidence =
                match item.Proposal with
                | Error why -> ProofObligations.Unsupported why
                | Ok p ->
                    match StructuralReplay.reconcile byId p with
                    | None -> ProofObligations.Unsupported "typed view is not a direct lowered structural chain"
                    | Some ids ->
                        let seeds = Set.ofList ids
                        match closure.Force() seeds with
                        | Error why -> ProofObligations.Unsupported $"unproved IR storage interval: {why}"
                        | Ok _ -> ProofObligations.Supported (ProofObligations.TypedIdentity (p, stability seeds))
            { Subject = item.Subject; Evidence = evidence }
        let proofs = List.map capture incoming
        updatePlans (fun p -> { p with IdentityInputs = remaining; IdentitySites = List.rev proofs @ p.IdentitySites })
    // the names a cost line spells (P5 step 2): bindings, then parameters
    let tnfNameOf =
        let m =
            (modul.Functions |> List.collect (fun f -> f.Params |> List.map (fun pp -> (pp.VarId, pp.Name))))
            @ (modul.Bindings |> List.map (fun b -> (b.Id, b.Name)))
            |> Map.ofList
        fun (id: IRId) -> match Map.tryFind id m with Some n -> n | None -> $"__v{id}"
    // P5 step 2: the legality clause every applied chain record carries
    let tnfLegality =
        Blade.CostModel.legalityLine "transpose permutation composition, T_s(T_r U) = T_(r o s) U rebuilt as its minimal swaps, an even count of payload actions cancelling exactly (an exact IR normal form every lane and the interpreter consume); an identity's storage by the evidence above"
    // NAMED CHAINS (rule 1b): a module binding whose (normalized) value is a
    // chain over an EARLIER module binding: id -> (ops over the root, the
    // root expression, the intermediate bindings from the root's side, self
    // last). A later chain over the name may splice the ops in.
    let declarations = System.Collections.Generic.Dictionary<IRId, IRExpr>()
    let mutable named : Map<IRId, TnfOp list * IRExpr * IRId list> = Map.empty
    // intermediate id -> the subjects whose chain spliced through it
    let mutable splicedThrough : Map<IRId, string list> = Map.empty
    // `copyBind` (in `go`): the node is the WHOLE value of an assignable array
    // binding or let, which deep-copies an existing array in every lane.
    let copyOnBind (b: IRBinding) =
        (b.IsMutable || modul.MutableArrayLets.Contains b.Id) && aliasableArrayType b.Type
    // ---- RULE 3, ABSORPTION into a consumer (plan section 3) ---------------
    let funcs =
        (modul.Functions @ programFuncs) |> List.distinctBy _.Id |> List.map (fun f -> (f.Id, f)) |> Map.ofList
    let kernelOf (k: IRExpr) : IRCallable option =
        match k with
        | IRVar (kid, _) -> Map.tryFind kid funcs
        | _ -> None
    let mayWrite = scheduleMayWriteIn programFuncs modul
    // Does code reachable from `roots` (through every resolved callee's body)
    // read a value bound in ANOTHER module? The shared write analysis sees
    // this module's lets only, so a foreign DEFERRED binding whose kernel
    // writes the transposed base would go unseen (B2 review): such a fold
    // keeps the copy (fail closed). Known = this module's bindings, every
    // let / parameter / loop or pattern variable of this module's callables,
    // and the binders inside the visited callee bodies.
    let moduleKnown =
        let s = System.Collections.Generic.HashSet<IRId>()
        for b in modul.Bindings do s.Add b.Id |> ignore
        let note (e: IRExpr) =
            iterIRExpr (fun n ->
                match n with
                | IRLet (id, _, _) | IRForRange (id, _, _, _) -> s.Add id |> ignore
                | IRMatch (_, cases) -> for c in cases do for v in patternBoundIds c.Pattern do s.Add v |> ignore
                | _ -> ()) e
        for b in modul.Bindings do for e in bindingPayload modul b do note e
        for f in modul.Functions do
            for p in f.Params do s.Add p.VarId |> ignore
            note f.Body
        s
    let readsForeign (roots: IRExpr list) : bool =
        let seen = System.Collections.Generic.HashSet<IRId>()
        let bound = System.Collections.Generic.HashSet<IRId>()
        let refs = ResizeArray<IRId>()
        let rec visit (e: IRExpr) =
            iterIRExpr (fun n ->
                match n with
                | IRLet (id, _, _) | IRForRange (id, _, _, _) -> bound.Add id |> ignore
                | IRMatch (_, cases) -> for c in cases do for v in patternBoundIds c.Pattern do bound.Add v |> ignore
                | IRVar (id, _) ->
                    (match Map.tryFind id funcs with
                     | Some c ->
                        if seen.Add id then
                            for p in c.Params do bound.Add p.VarId |> ignore
                            for cap in c.Captures do refs.Add cap.Id
                            visit c.Body
                     | None -> refs.Add id)
                | _ -> ()) e
        roots |> List.iter visit
        refs |> Seq.exists (fun id -> not (bound.Contains id) && not (moduleKnown.Contains id))
    let builtinOp (c: IRCallable) : IRBinOp option =
        match c.Params, c.Body with
        | [ p0; p1 ], IRBinOp (_, op, IRVar (a, _), IRVar (b, _), _)
            when (match op with IRAdd | IRMul | IRAnd | IROr -> true | _ -> false)
                 && ((a = p0.VarId && b = p1.VarId) || (a = p1.VarId && b = p0.VarId)) -> Some op
        | _ -> None
    // `foldReorderLicensed`'s rule (CodeGenExprSupport), restated over this
    // module's table as the sibling-fold pass restates it: a `where repro`
    // kernel (or the eta wrapper of one) vetoes; a writing kernel never
    // reaches the licence (its write declines first).
    let reproVetoed (c: IRCallable) =
        c.IsRepro
        || (match c.Body with
            | CallOfNamed (fid, _, _, _) -> (match Map.tryFind fid funcs with Some g -> g.IsRepro | None -> false)
            | _ -> false)
    let licenceText (c: IRCallable) =
        match builtinOp c with
        | Some op -> $"a builtin `{operatorFunctionName op}`" + (if c.IsOmpParallel then " under `where omp`" else "")
        | None when not c.CommGroups.IsEmpty -> "a `comm`-licensed kernel"
        | None -> "a commutative kernel"
    let rank2Dense (t: IRType) : (IRIndexType * IRIndexType) option =
        match stripUnits t with
        | ArrayElem at when not at.IsVirtual ->
            match at.IndexTypes with
            | [ a; b ] when [ a; b ] |> List.forall (fun ix -> ix.IxKind = IxKPlain && ix.Symmetry = SymNone && ix.Rank = 1) -> Some (a, b)
            | _ -> None
        | _ -> None
    let extentTxt (ix: IRIndexType) = match ix.Extent with IRLit (IRLitInt n) -> string n | _ -> "n"
    let nameOfExpr (e: IRExpr) =
        match e with
        | IRVar (id, _) when byId.ContainsKey id -> $"`{byId[id].Name}`"
        | IRVar (id, _) -> $"`__v{id}`"
        | _ -> "its operand"
    // A transpose base that is STORED (a fold reads each of its cells once,
    // exactly as the transposed copy did, and its producer -- if any -- already
    // ran, so no failure moves past the seed; a deferred map, directly or
    // through an alias, would run its kernel in a different place): a module
    // binding with a PROVED fresh stored root through any alias chain
    // (`freshStoredChain`), a non-virtual function parameter (`params`), or a
    // fresh value. Anything else -- a block-local let (it may be an unforced
    // map), a call result -- fails closed (Codex review of the wave-3 pass:
    // `let e = d` over a deferred `d` passed the old one-level test and moved
    // d's division past the seed's).
    let storedBase (prms: Set<IRId>) (b: IRExpr) : Result<string, string> =
        match b with
        | IRVar (id, _) when byId.ContainsKey id ->
            match chainOf (byId[id]) with
            | Ok (how, _) -> Ok $"`{byId[id].Name}` is {how}"
            | Error why -> Error $"the transposed base is not proved stored: {why}"
        | IRVar (id, t) when prms.Contains id ->
            (match stripUnits t with
             | ArrayElem at when not at.IsVirtual -> Ok $"`__v{id}` is a parameter of the function (a stored array)"
             | _ -> Error "the transposed base has no stored cells")
        | IRVar _ -> Error "the transposed base is a local binding v1 does not prove stored (it may be an unforced map)"
        | e ->
            match freshRootForm e with
            | Some how -> Ok $"the transposed base is {how}, evaluated once either way"
            | None -> Error "the transposed base is neither a stored array nor a fresh value"
    // THE FOLD'S LICENCE under plan section 3's fold-order rule: Ok (what
    // licenses the permutation) or Error (the decline, naming the rule for a
    // strict fold). `kernel`: the fold kernel's callable, or None for a
    // builtin operator the rank-k desugar inlined (`op`). `inRepro`: the fold
    // sits in a `where repro` function's body.
    let strictRule = "plan section 3's FOLD-ORDER RULE: `reduce` is a left fold in ascending storage order of its operand, so a strict fold keeps the transpose unless an exact-order traversal is proved -- the consumer's operand sequence, association, seed, empty-input behaviour and failures preserved -- and none is (the base's source order is another operand sequence; an unrestricted strided walk is not admitted)"
    let resolveExpr (e: IRExpr) = kernelOf e
    let deferredOf (id: IRId) = match Map.tryFind id byId with Some b when isDeferredForm b.Value -> Some b.Value | _ -> None
    let isDeferredId = widenDeferred modul (modul.Functions @ programFuncs) (fun (id: IRId) -> (deferredOf id).IsSome)
    let foldLicence (kname: string) (kernel: IRCallable option) (op: IRBinOp option) (inRepro: bool) : Result<string, string> =
        match tnStrictFold strictRule (admission {
                  do! require (not (Blade.Toolchain.fpReproEnabled ())) "BLADE_FP_REPRO=1: every fold keeps its serial association"
                  do! require (not inRepro) "it sits in a `where repro` function's body" }) with
        | Error why -> Error why
        | Ok () ->
        match kernel, op with
        | None, Some o ->
            if (match o with IRAdd | IRMul | IRAnd | IROr -> true | _ -> false) then
                Ok $"the fold's operator is a builtin `{operatorFunctionName o}` (commutative and associative: a builtin section's own licence, formalism 2.4), total"
            else Error $"a strict fold (the operator `{operatorFunctionName o}` has no reorder licence): {strictRule}"
        | Some c, _ ->
            match tnStrictFold strictRule (admission {
                      do! tnKernelNoReproDemand (reproVetoed c) kname
                      do! tnKernelNoOrderedWrite (mayWrite c.Body) kname
                      do! tnKernelLicensed (foldClauseLicensed c || (builtinOp c).IsSome) kname }) with
            | Error why -> Error why
            | Ok () ->
            match IRTotality.auditCallable resolveExpr deferredOf isDeferredId c [] with
            | Error why -> Error $"the kernel {kname} is licensed but not proved total ({why}): a reordered fold would change which failure fires first"
            | Ok () -> Ok $"the kernel {kname} is {licenceText c} (no `where repro`, no write, total), which admits any permutation of the fold's operands"
        | None, None -> Error $"the fold kernel does not resolve to a callable, so its licence cannot be read: {strictRule}"
    let absorbedRecord (subject: string) (consumer: string) (baseTxt: string) (licence: string) (ix0: IRIndexType) (ix1: IRIndexType) (baseHow: string) (traversal: string) make =
        let ev =
            [ traversal
              $"licence: {licence}, and this build reorders licensed folds (BLADE_FP_REPRO unset)"
              $"the logical domain is unchanged: the same {extentTxt ix0} x {extentTxt ix1} cells of {baseTxt}, each folded once, the same seed; an empty operand is empty either way"
              baseHow
              "no transpose copy, no pool" ]
        if not enabled then
            recordTransposeNF subject (Blade.Effects.Declined "disabled by BLADE_TRANSPOSE_ELIDE") ev
            None
        else
            let candidate, proof = make ()
            if acceptComputation subject proof ($"transpose absorbed into {consumer}" :: ev) then Some candidate
            else None
    // FORM A, THE RANK-K DESUGAR (TypeCheckInfer.inferReduceCore's
    // `rankKDesugar`): a full fold of a dense rank-2 array with literal
    // extents is a block `let __rksrc = transpose(X); let mut acc = seed;
    // for a { for b { acc = acc OP __rksrc(a, b) } }; acc` (OP a builtin
    // section inlined, or a call of the kernel). Absorbed: the nest runs over
    // X's own axes -- `for b { for a { acc = acc OP X(b, a) } }` -- so X is read
    // forward and contiguously, in its source order. Some = the rewrite or the
    // kept form (with its record); None = not this shape.
    let ctx : TnContext =
        { builder = builder; enabled = enabled; byId = byId; chainOf = chainOf; closure = closure;
          kernelOf = kernelOf; mayWrite = mayWrite; readsForeign = readsForeign; rank2Dense = rank2Dense;
          extentTxt = extentTxt; nameOfExpr = nameOfExpr; storedBase = storedBase; strictRule = strictRule;
          resolveExpr = resolveExpr; deferredOf = deferredOf; isDeferredId = isDeferredId;
          storage = stability
          reproVetoed = reproVetoed
          foldLicence = foldLicence; absorbedRecord = absorbedRecord }
    let absorbFoldNest = tnAbsorbFoldNest ctx
    // FORM B, THE FUSED TERMINAL: `reduce(transpose(X), k, s, axes = 2)` with
    // a `where omp` (or otherwise deferred-path) kernel is
    // `reduce(method_for(transpose(X)) <@> id, k, s)`: absorbed, the map
    // iterates X itself, so the fused fold reads X forward and contiguously.
    // The map kernel's evaluations move with the traversal, so it must be
    // proved total (a failure's coordinate would otherwise change).
    let absorbFoldCompute = tnAbsorbFoldCompute ctx
    // POINTWISE ABSORPTION (rule 3b): a computed top-level map whose operands
    // are dense rank-2 arrays, one or more of them `transpose(X, [0, 1])`,
    // read once per cell by a scalar kernel (`transpose(M, [0, 1]) + B` is
    // `method_for(zip(transpose(M), B)) <@> (+)`). No order question: each
    // output cell is the kernel on the same operand values in every build. The
    // rewrite is the range map over the OUTPUT's axes whose kernel reads X at
    // the swapped coordinate and every other operand at the cell's own:
    // `method_for(range<I, J>) <@> lambda(i, j) -> k(X(j, i), B(i, j))` -- the
    // surviving traversal is the output's row-major nest, forward and
    // contiguous over the output and over each untransposed operand (a zip's
    // operands share the output's index space); X is gathered. Minted
    // kernels: (origin kernel id, lambda).
    let mintedKernels = ResizeArray<IRId * IRCallable>()
    let absorbPointwise = tnAbsorbPointwise ctx mintedKernels
    // `site`: Some b = a module binding, None = a function body (subject = the
    // function's source name; `locals` = its parameters).
    let rewriteIn (subject: string) (site: IRBinding option) (locals: Set<IRId>) (inRepro: bool) (rootCopy: bool) (root: IRExpr) : IRExpr =
        // The normal form of `ops` over `base1` standing for the chain node `e`.
        let outcome (splice: (IRId list * Set<IRId>) option) (destination: IRId option) (ops: TnfOp list) (base1: IRExpr) (e: IRExpr) : TnfOutcome =
            let copyBind = destination.IsSome
            if ops.Length < 2 then TnfKeep
            else
            let chainTxt = tnfChainText ops
            match dimCount (try typeOf base1 with _ -> IRTUnit) with
            | None -> TnfDecline ("the chain's base has no array type the normalizer can read", $"chain {chainTxt}")
            | Some rank ->
            let (p, nf, ok) = tnfNormal rank ops
            let nfExpr = tnfRebuild nf base1
            let sameType =
                match axisIds (try typeOf e with _ -> IRTUnit), axisIds (try typeOf nfExpr with _ -> IRTUnit) with
                | Some a, Some b -> a = b
                | _ -> false
            let count (pred: TnfOp -> bool) = ops |> List.filter pred |> List.length
            let nSwaps = count (function TnfSwap _ -> true | _ -> false)
            let nNeg = count (fun o -> o = TnfNeg)
            let nConj = count (fun o -> o = TnfConj)
            let shape =
                if nNeg = 0 && nConj = 0 then
                    let permTxt = p |> Array.map string |> String.concat ", "
                    if nf.IsEmpty then $"chain {chainTxt} ({nSwaps} swaps) composes to the IDENTITY permutation: the value is the base itself, {nSwaps} copies -> 0"
                    else $"chain {chainTxt} ({nSwaps} swaps) composes to the permutation [{permTxt}] = {nf.Length} swap(s) {tnfChainText nf}: {nSwaps} copies -> {nf.Length}"
                else
                    let actionNote (n: int) (what: string) (law: string) =
                        if n = 0 then []
                        elif n % 2 = 0 then [ $"{n} {what}s cancel ({law})" ]
                        else [ $"{n} {what}(s) leave ONE (kept: today's materialization into a fresh pool)" ]
                    let notes =
                        (if nSwaps = 0 then []
                         elif (nf |> List.exists (function TnfSwap _ -> true | _ -> false)) then [ $"{nSwaps} swap(s) compose to {nf |> List.filter (function TnfSwap _ -> true | _ -> false) |> List.length}" ]
                         else [ $"{nSwaps} swaps compose to the identity permutation" ])
                        @ actionNote nNeg "negation" "-(-x) = x exactly on every stored cell: a sign flip twice, signed zeros and NaN payloads included, integer negation wraps and wraps back; an antisymmetric group's implicit diagonal zero is never stored, so no read changes representation"
                        @ actionNote nConj "conjugation" "conj(conj(z)) = z exactly on every stored cell: the imaginary sign flipped twice; the identity on a real element"
                    let notesTxt = notes |> String.concat "; "
                    if nf.IsEmpty then $"chain {chainTxt} ({ops.Length} nodes) composes to the IDENTITY map and action -- {notesTxt}: the value is the base itself, {ops.Length} copies -> 0"
                    else $"chain {chainTxt} ({ops.Length} nodes) composes to {tnfChainText nf} -- {notesTxt}: {ops.Length} copies -> {nf.Length}"
            let hasSwap = nf |> List.exists (function TnfSwap _ -> true | _ -> false)
            let hasAction = nf |> List.exists (function TnfSwap _ -> false | _ -> true)
            if not ok || not sameType then TnfDecline ("internal: the normal form does not reproduce the chain's permutation or axis types", shape)
            elif nf.Length >= ops.Length then TnfAlready (shape, nf.Length)
            elif hasSwap && hasAction then
                TnfDecline ("a surviving coordinate permutation AND payload action keep their written order (v1 rebuilds a chain only when one of the two cancels)", shape)
            else
            // Only the identity normal form changes which storage the
            // reader sees; a surviving node is still a fresh copy.
            let evidence : Result<string, string> =
                if not nf.IsEmpty then Ok "each surviving node is still an eager fresh copy, evaluated where the chain's innermost copy was"
                else
                match freshRootForm base1 with
                | Some how -> Ok $"the base is {how}: a fresh value no binding names"
                | None ->
                let copyTxt = "the binding keeps its copy-on-bind contract (an assignable array let deep-copies its source in every lane), so it still owns fresh storage"
                match site, base1 with
                | None, IRVar (vid, _) when copyBind && locals.Contains vid ->
                    Ok $"{copyTxt}; the base is a parameter of the function"
                | None, _ when copyBind -> Error "the base is not a parameter of the function (a body-local base may be a staging pool the C++ lane lets the binding alias)"
                | None, _ -> Error "inside a function body v1 admits the identity only over a fresh base or as an assignable let's whole value (a returned operand would alias the caller's argument)"
                | Some _, IRVar (vid, _) when byId.ContainsKey vid ->
                    match chainOf (byId[vid]) with
                    | Error why -> Error $"the base {why}"
                    | Ok (how, chain) ->
                        if copyBind then Ok $"{copyTxt}; the base is {how}; the alias plan decides whether that copy is needed"
                        else
                            match closure.Force() (chain |> List.map _.Id |> Set.ofList) with
                            | Ok why -> Ok $"the base is {how}, read in place: {why}"
                            | Error why -> Error $"the base is read in place by a larger expression, and {why}"
                | Some _, _ -> Error "the base is neither a fresh value nor a stored top-level array"
            match evidence with
            | Error why -> TnfDecline (why, shape)
            // Replay only this local rule (proof link transpose-normal-form).
            // Check actual source and rebuilt IR before committing the rewrite.
            // A splice changes the root, and an empty chain can change storage.
            | Ok why ->
                let outside reason = TnfApply (nfExpr, shape, why, ProofObligations.Unsupported reason)
                let checkedRewrite result =
                    match result with
                    | Error problem ->
                        recordEvidence subject (ProofObligations.Rejected problem)
                        TnfDecline ($"IR replay rejected the replacement: {problem}", shape)
                    | Ok obligation ->
                        let link = Blade.ProofLinks.evidence "transpose-normal-form"
                        TnfApply (nfExpr, shape, $"{why}; IR replay checked the base, axes and permutation; {link}",
                                  ProofObligations.Supported obligation)
                let copy dst (chain: TransposeReplay.Witness) : ProofObligations.Copy =
                    { Binding = { Scope = modul.Name; Source = chain.Replacement.Root; Destination = dst }
                      Chain = chain }
                let structural () =
                    let path, watch =
                        match splice, destination, nf.IsEmpty, base1 with
                        | Some (ids, seeds), _, _, _ ->
                            ids |> List.map (fun id -> id, declarations[id]), Some seeds
                        | None, None, true, IRVar (id, _) when byId.ContainsKey id ->
                            match chainOf byId[id] with
                            | Ok (_, chain) -> [], Some (chain |> List.map _.Id |> Set.ofList)
                            | Error _ -> [], None
                        | _ -> [], None
                    if nf.IsEmpty && destination.IsNone && watch.IsNone then
                        outside "no stable storage for the read site"
                    elif not path.IsEmpty && not nf.IsEmpty then
                        outside "named chain with residual materialization"
                    else
                        match StructuralReplay.check modul.Name path e nfExpr with
                        | Error StructuralReplay.OutsideFragment -> outside "unsupported structural operand"
                        | Error (StructuralReplay.InvalidProjection problem) -> checkedRewrite (Error problem)
                        | Ok (key, parts, tail) ->
                            let binding : ProofObligations.Binding option =
                                destination |> Option.map (fun dst ->
                                    { Scope = modul.Name; Source = key.Version; Destination = dst })
                            if binding |> Option.exists (fun b -> b.Destination = b.Source) then
                                checkedRewrite (Error "the structural copy overwrites its own source")
                            else
                                checkedRewrite (Ok (ProofObligations.StructuralUse
                                    { Key = key; Path = parts; Tail = tail; Storage = Option.map stability watch
                                      Destination = binding }))
                if not enabled then outside "disabled"
                elif nSwaps <> ops.Length then
                    match TransposeReplay.payloadEncoding base1, splice, destination, nf.IsEmpty with
                    | Some encoding, None, Some dst, true when nNeg = 0 || encoding = TransposeReplay.Anti64 ->
                        TransposeReplay.checkPayload subject encoding dst None e nfExpr
                        |> Result.map (fst >> copy dst >> ProofObligations.BindingCopy)
                        |> checkedRewrite
                    | Some TransposeReplay.Anti64, Some ([ mid ], seeds), Some dst, true when ops.Length = 2 ->
                        TransposeReplay.checkPayload subject TransposeReplay.Anti64 dst (Some (mid, declarations[mid])) e nfExpr
                        |> Result.bind (function
                            | chain, Some (inner, outer) ->
                                Ok (ProofObligations.NamedSplice
                                        { Copy = copy dst chain; Inner = inner; Outer = outer
                                          Storage = { Graph = (snd analysis.Value).Value; Seeds = Set.toList seeds } })
                            | _ -> Error "missing payload splice")
                        |> checkedRewrite
                    | _ -> structural ()
                elif not (TransposeReplay.denseRoot base1) then outside "base outside the dense variable fragment"
                else
                    match splice, destination, nf.IsEmpty with
                    | Some ([ mid ], seeds), Some dst, true ->
                        TransposeReplay.checkSplice subject dst mid declarations[mid] e nfExpr
                        |> Result.map (fun (chain, inner, outer) ->
                            ProofObligations.NamedSplice
                                { Copy = copy dst chain; Inner = inner; Outer = outer
                                  Storage = { Graph = (snd analysis.Value).Value; Seeds = Set.toList seeds } })
                        |> checkedRewrite
                    | Some _, _, _ -> structural ()
                    | None, Some dst, true ->
                        TransposeReplay.checkCopy subject dst e nfExpr
                        |> Result.map (copy dst >> ProofObligations.BindingCopy)
                        |> checkedRewrite
                    | None, None, true -> structural ()
                    | None, _, false ->
                        TransposeReplay.check subject e nfExpr
                        |> Result.map ProofObligations.TransposeNormalization
                        |> checkedRewrite
        // A fold of every row of a transpose, in a function body.
        let storedHere =
            lazy (
                let mutable acc = locals
                iterIRExpr (fun n -> match n with IRLet (id, (IRCompute _ as v), _) when (try aliasableArrayType (typeOf v) with _ -> false) -> acc <- acc.Add id | _ -> ()) root
                acc)
        let bodyWrites = lazy (mayWrite root)
        let decided = System.Collections.Generic.Dictionary<IRExpr, IRExpr option>(HashIdentity.Reference)
        let rowFold (info: ApplyInfo) : IRExpr option =
            if site.IsSome || (match info.Arrays with [ IRTranspose _ ] -> false | _ -> true) then None
            else
                match decided.TryGetValue info.Kernel with
                | true, r -> r
                | _ ->
                    let r = tnRowFoldOfTranspose ctx mintedKernels subject bodyWrites.Value storedHere.Value info
                    decided[info.Kernel] <- r
                    r
        let letFolds = System.Collections.Generic.Dictionary<IRId, IRExpr option>()
        let letFold (id: IRId) (t: IRExpr) (body: IRExpr) : IRExpr option =
            match letFolds.TryGetValue id with
            | true, r -> r
            | _ ->
                // (a map repeats its operand in its Loop record: a map over t is one reader, any other name is another)
                let mutable elsewhere = false
                let mutable maps = 0
                // counts the readers of one name
                let rec scan (e: IRExpr) =
                    match e with
                    | IRVar (x, _) when x = id -> elsewhere <- true
                    | IRApplyCombinator { Arrays = [ IRVar (x, _) ]; Kernel = k } when x = id ->
                        maps <- maps + 1
                        scan k
                    | _ -> childrenOf e |> List.iter scan
                scan body
                let captured = funcs |> Map.exists (fun _ f -> f.Captures |> List.exists (fun c -> c.Id = id))
                let mutable taken = false
                let body' =
                    if elsewhere || maps <> 1 || captured then body
                    else
                        body |> mapIRExpr (fun n ->
                            match n with
                            | IRApplyCombinator ({ Arrays = [ IRVar (x, _) ] } as info) when x = id ->
                                let info' = { info with Arrays = [ t ] }
                                if (rowFold info').IsSome then taken <- true
                                IRApplyCombinator info'
                            | n -> n)
                let r = if taken then Some body' else None
                letFolds[id] <- r
                r
        let rec go (destination: IRId option) (e: IRExpr) : IRExpr =
            let copyBind = destination.IsSome
            match e with
            | IRTranspose _ | IRArrayNegate _ | IRArrayConjugate _ ->
                let (ops0, base0) = tnfPeel e
                let base1 = go None base0
                let asWritten () = tnfRebuild ops0 base1
                // P5 step 2: the cost basis of a rebuilt chain -- every written
                // node is a pool copy (k), the normal form keeps m of them, plus
                // the copy-on-bind an identity chain's assignable binding still
                // makes (wave-3 merge: re-placed inside the wave-3 rewrite).
                let tnfCost (ops: TnfOp list) (baseExpr: IRExpr) =
                    let bty = (try typeOf baseExpr with _ -> IRTUnit)
                    let m =
                        match dimCount bty with
                        | Some rank -> let (_, nf, _) = tnfNormal rank ops in nf.Length
                        | None -> ops.Length
                    let bindCopies = if m = 0 && copyBind && (freshRootForm baseExpr).IsNone then 1 else 0
                    let baseName = match baseExpr with IRVar (vid, _) -> tnfNameOf vid | _ -> "the base"
                    Blade.CostModel.transposeChainLine tnfNameOf bty baseName ops.Length m bindCopies subject
                // RULE 1b, THE NAMED CHAIN: the base is a module binding whose
                // value is itself a chain over an earlier stored root. Splicing
                // its ops in reads the root instead; sound when nothing can
                // write the intermediates or the root (the closure), so the
                // intermediate's cells at this read are its chain of the root's.
                let spliced : (TnfOp list * IRExpr * string * IRId list * Set<IRId>) option =
                    match site, base1 with
                    | Some _, IRVar (cid, _) when named.ContainsKey cid ->
                        let (opsC, rootExpr, mids) = named[cid]
                        let cName = byId[cid].Name
                        let rootName = match rootExpr with IRVar (rid, _) when byId.ContainsKey rid -> byId[rid].Name | _ -> "?"
                        let through = $"through `{cName}` (`{cName}` = {tnfChainText opsC} of `{rootName}`)"
                        let combined = opsC @ ops0
                        let rankOf () = dimCount (try typeOf rootExpr with _ -> IRTUnit)
                        match rankOf () with
                        | None -> None
                        | Some rank ->
                        let (_, nfC, _) = tnfNormal rank combined
                        let (_, nf0, _) = tnfNormal rank ops0
                        let declineSplice (why: string) =
                            recordTransposeNF subject (Blade.Effects.Declined $"the chain {through} is not spliced: {why}")
                                [ $"chain {tnfChainText ops0} over `{cName}` keeps reading `{cName}`'s storage" ]
                        // the chain is the identity on its own: nothing to splice
                        if nf0.IsEmpty then None
                        elif nfC.Length >= nf0.Length then
                            let nfTxt = if nfC.IsEmpty then "the root itself" else tnfChainText nfC
                            declineSplice $"its normal form over `{rootName}` ({nfTxt}) is no shorter than over `{cName}`"
                            None
                        else
                        match rootExpr with
                        | IRVar (rid, _) when byId.ContainsKey rid ->
                            match chainOf (byId[rid]) with
                            | Error why -> declineSplice $"the root {why}"; None
                            | Ok (how, chain) ->
                                let seeds = Set.ofList (mids @ (chain |> List.map _.Id))
                                match closure.Force() seeds with
                                | Error why -> declineSplice why; None
                                | Ok why ->
                                    Some (combined, rootExpr,
                                          $"named chain {through}: `{rootName}` is {how}; {why}, so at this read `{cName}` holds exactly its chain of `{rootName}`", mids, seeds)
                        | _ -> declineSplice "its root is not a stored top-level array"; None
                    | _ -> None
                let viaSplice =
                    match spliced with
                    | None -> None
                    | Some (ops, rootExpr, ev, mids, seeds) ->
                        match outcome (Some (mids, seeds)) destination ops rootExpr e with
                        | TnfApply (nfExpr, shape, why, proof) when enabled ->
                            recordApplied subject proof [ shape; ev; why; tnfLegality; tnfCost ops rootExpr ]
                            for m in mids do
                                splicedThrough <- splicedThrough.Add (m, subject :: (Map.tryFind m splicedThrough |> Option.defaultValue []))
                            Some nfExpr
                        | TnfApply (_, shape, why, _) ->
                            recordTransposeNF subject (Blade.Effects.Declined "disabled by BLADE_TRANSPOSE_ELIDE") [ shape; ev; why; tnfLegality; tnfCost ops rootExpr ]
                            Some (asWritten ())
                        | TnfDecline (why, shape) ->
                            recordTransposeNF subject (Blade.Effects.Declined $"the chain through the named binding is not spliced: {why}") [ shape; ev ]
                            None
                        | TnfAlready _ | TnfKeep -> None
                match viaSplice with
                | Some r -> r
                | None ->
                match outcome None destination ops0 base1 e with
                | TnfKeep ->
                    (match ops0 with
                     | [ (TnfNeg | TnfConj) as a ] ->
                        let what = if a = TnfNeg then "negation (an antisymmetric transpose, `negate_pool`)" else "conjugation (a Hermitian transpose or `conj`, `conjugate_pool`)"
                        recordTransposeNF subject
                            (Blade.Effects.Declined $"a single whole-array {what} is kept: one payload action is today's materialization into a fresh pool (each stored cell's exact image -- `-0.0` stays what it is today; nothing is applied to an unstored implicit zero); only a chain whose actions cancel loses it")
                            [ $"action {tnfOpText a}" ]
                     | _ -> ())
                    asWritten ()
                | TnfAlready (shape, n) ->
                    recordTransposeNF subject (Blade.Effects.Declined $"already normal: the chain's normal form needs {n} node(s)") [ shape ]
                    asWritten ()
                | TnfDecline (why, shape) ->
                    recordTransposeNF subject (Blade.Effects.Declined why) [ shape ]
                    asWritten ()
                | TnfApply (_, shape, why, _) when not enabled ->
                    recordTransposeNF subject (Blade.Effects.Declined "disabled by BLADE_TRANSPOSE_ELIDE") [ shape; why; tnfLegality; tnfCost ops0 base1 ]
                    asWritten ()
                | TnfApply (nfExpr, shape, why, proof) ->
                    recordApplied subject proof [ shape; why; tnfLegality; tnfCost ops0 base1 ]
                    nfExpr
            | IRCompute (IRApplyCombinator info) when site.IsNone && (rowFold info).IsSome -> (rowFold info).Value
            | IRApplyCombinator info when site.IsNone && (rowFold info).IsSome -> (rowFold info).Value
            | IRReduceCompute (comp, k, seed) ->
                absorbFoldCompute subject inRepro locals (go None comp) (go None k) (go None seed)
            // RULE 4, A STRUCTURAL-MAP RELATION in the sharing partition (plan
            // 2.2, 3): `f(A, transpose(A, [0, 1]))` into an identity-sensitive
            // callee (a comm / anticomm group over the two positions) hands f
            // ONE root under two maps. Not exchangeable, so the partition is
            // all-distinct and the transpose keeps its copy -- the checker
            // already decided so; this records why. (A SymIdx operand's
            // transpose is erased by its certificate at typecheck: that call
            // IS `f(A, A)`, the shared instance, and never reaches here.)
            | IRApp ((IRVar (fid, _) as h), args, rt) ->
                let args' = args |> List.map (go None)
                (match Map.tryFind fid funcs with
                 | Some callee when not (callee.CommGroups.IsEmpty && callee.AntisymGroups.IsEmpty) ->
                    let groups = callee.CommGroups @ callee.AntisymGroups
                    let indexed = args' |> List.indexed
                    for (p, a) in indexed do
                        match tnfPeel a with
                        | (ops, IRVar (rid, _)) when not ops.IsEmpty && ops |> List.forall (function TnfSwap _ -> true | _ -> false) ->
                            for (q, a2) in indexed do
                                match a2 with
                                | IRVar (rid2, _) when rid2 = rid && q <> p
                                                      && groups |> List.exists (fun g -> List.contains p g && List.contains q g) ->
                                    let rn = nameOfExpr (IRVar (rid, IRTUnit))
                                    let pn = (List.item p callee.Params).Name
                                    let qn = (List.item q callee.Params).Name
                                    recordTransposeNF subject
                                        (Blade.Effects.Declined $"`{callee.SourceName}`'s arguments {rn} (`{qn}`) and transpose({rn}, {tnfChainText ops}) (`{pn}`) share ONE root under two coordinate maps: a transposed argument is its own class of the sharing partition (plan sections 2.2 and 3: the same root with a different oriented key is not exchangeable), so the call keeps the all-distinct elaboration (the generic `{callee.SourceName}`) and the transpose its copy")
                                        [ "a symmetric certificate (a SymIdx operand, whose transpose is the identity) erases the transpose at typecheck: that call IS the shared-root call and takes the shared instance (rule `sharing-partition`)" ]
                                | _ -> ()
                        | _ -> ()
                 | _ -> ())
                IRApp (h, args', rt)
            // A block let's value: an assignable ARRAY let (MutableArrayLets)
            // deep-copies an existing array (genVarAliasBinding, Interp.Core,
            // EmitLlvm.bindNamed), like an assignable module binding.
            // `let t = transpose(X)` whose one reader is a row fold over t: the reader takes the transpose in place
            | IRLet (id, (IRTranspose _ as t), body) when site.IsNone && (letFold id t body).IsSome -> go None (letFold id t body).Value
            | IRLet (id, v, body) ->
                let isCopy =
                    modul.MutableArrayLets.Contains id
                    && (try aliasableArrayType (typeOf v) with _ -> false)
                let v' = go (if isCopy then Some id else None) v
                let body' = go None body
                match absorbFoldNest subject inRepro locals id v' body' with
                | Some r -> r
                | None -> IRLet (id, v', body')
            | ExprShape ([], _) -> e
            | ExprShape (children, rebuild) -> rebuild (children |> List.map (go None))
        go (if rootCopy then site |> Option.map _.Id else None) root
    let bindings' =
        modul.Bindings |> List.map (fun b ->
            let v' = rewriteIn b.Name (Some b) Set.empty false (copyOnBind b) b.Value |> absorbPointwise b
            // Register a named chain over an earlier stored module binding.
            let plain =
                not (modul.ProviderReads.ContainsKey b.Id) && not (modul.CompoundInits.ContainsKey b.Id)
                && not (modul.SparseInits.ContainsKey b.Id) && not (modul.RandomInits.ContainsKey b.Id)
                && (try aliasableArrayType b.Type with _ -> false)
            (match tnfPeel v' with
             | (ops, (IRVar (rid, _) as rootExpr)) when plain && not ops.IsEmpty
                                                       && byId.ContainsKey rid && indexOf[rid] < indexOf[b.Id] ->
                let entry =
                    match Map.tryFind rid named with
                    | Some (opsR, rootR, midsR) -> (opsR @ ops, rootR, midsR @ [ b.Id ])
                    | None -> (ops, rootExpr, [ b.Id ])
                declarations[b.Id] <- v'
                named <- named.Add (b.Id, entry)
             | _ -> ())
            { b with Value = v' })
    let functions' =
        modul.Functions |> List.map (fun f ->
            let locals = f.Params |> List.map _.VarId |> Set.ofList
            { f with Body = rewriteIn f.SourceName None locals f.IsRepro false f.Body })
    // RULE 1c, THE SPLICED INTERMEDIATE: once every chain through `C` reads
    // its root, C is dead when nothing else reads it -- no binding payload,
    // function body, provider write or other module -- and it is not printed:
    // without a print selection every top-level binding prints (so C is
    // materialized anyway); a single-module selection (BLADE_PRINT / --print)
    // that excludes C licenses dropping it. Its value is a transpose chain of
    // a stored array: no failure, no effect, so dropping it is unobservable.
    let printSelection =
        if not singleModule then None
        else
        Blade.PrintSelection.names ()
    // a type whose extents name the binding (a run-time extent read) is a reader too
    let typeNames (cid: IRId) (t: IRType) =
        match stripUnits t with
        | ArrayElem at -> at.IndexTypes |> List.exists (fun ix -> (collectVarRefsIR ix.Extent).Contains cid)
        | _ -> false
    let mutable bindingsOut = bindings'
    // every reader of a module binding: binding payloads and types, function
    // bodies and captures, the range kernels minted above, provider writes,
    // other modules
    let readersOf (cid: IRId) : string list =
        (bindingsOut |> List.filter (fun b -> b.Id <> cid && (bindingPayload modul b |> List.exists (fun p -> (collectVarRefsIR p).Contains cid) || typeNames cid b.Type))
                     |> List.map (fun b -> $"`{b.Name}`"))
        @ (functions' |> List.filter (fun f -> (collectVarRefsIR f.Body).Contains cid || (f.Captures |> List.exists (fun c -> c.Id = cid)))
                      |> List.map (fun f -> $"function `{f.SourceName}`"))
        @ (mintedKernels |> Seq.filter (fun (_, k) -> (collectVarRefsIR k.Body).Contains cid) |> Seq.map (fun (_, k) -> $"`{k.SourceName}`") |> List.ofSeq)
        @ (modul.ProviderWrites |> Map.toList |> List.filter (fun (_, w) -> w.SourceId = cid) |> List.map (fun _ -> "a provider write"))
        @ (if foreignRefs.Contains cid then [ "another module" ] else [])
    let mutable pending = splicedThrough |> Map.toList |> List.map fst |> List.sortDescending
    let mutable decided : Set<IRId> = Set.empty
    let mutable progress = true
    while progress do
        progress <- false
        for cid in pending do
            if not (decided.Contains cid) then
                match bindingsOut |> List.tryFind (fun b -> b.Id = cid) with
                | None -> decided <- decided.Add cid
                | Some cb ->
                    let readers = readersOf cid
                    let through = splicedThrough[cid] |> List.rev |> List.distinct |> List.map (fun s -> $"`{s}`") |> String.concat ", "
                    let ev = $"the chain(s) of {through} spliced through `{cb.Name}` and read its root"
                    match readers, printSelection with
                    // decided below, once no further elision can free it (a
                    // reader may itself be an intermediate this loop drops)
                    | _ :: _, _ -> ()
                    | [], None ->
                        let multiTxt = if singleModule then "" else "; a multi-module program has none"
                        recordTransposeNF cb.Name (Blade.Effects.Declined $"`{cb.Name}` is kept: every top-level binding is printed (no print selection, BLADE_PRINT / --print, excludes it{multiTxt})") [ ev ]
                        decided <- decided.Add cid
                    | [], Some sel when Blade.PrintSelection.mayName sel cb.Name ->
                        recordTransposeNF cb.Name (Blade.Effects.Declined $"`{cb.Name}` is kept: the print selection names it") [ ev ]
                        decided <- decided.Add cid
                    | [], Some _ ->
                        recordApplied cb.Name (ProofObligations.Unsupported "unused binding elision")
                            [ $"`{cb.Name}` is elided: no reader is left, the print selection (BLADE_PRINT / --print) excludes it, and its value is a transpose chain of a stored array (no failure, no effect): no allocation, no copy"; ev ]
                        bindingsOut <- bindingsOut |> List.filter (fun b -> b.Id <> cid)
                        decided <- decided.Add cid
                        progress <- true
    // the intermediates still read by something
    for cid in pending do
        if not (decided.Contains cid) then
            match bindingsOut |> List.tryFind (fun b -> b.Id = cid) with
            | None -> ()
            | Some cb ->
                let readers = readersOf cid
                let through = splicedThrough[cid] |> List.rev |> List.distinct |> List.map (fun s -> $"`{s}`") |> String.concat ", "
                recordTransposeNF cb.Name (Blade.Effects.Declined $"""`{cb.Name}` is kept: it is still read by {readers |> List.distinct |> String.concat ", "} (its storage is needed there)""")
                    [ $"the chain(s) of {through} spliced through `{cb.Name}` and read its root" ]
    // Minted range-map kernels sit right after the kernel they call (the
    // IRModule.DerivedFuncOrigins contract: emitted at its program point).
    let functionsOut =
        if mintedKernels.Count = 0 then functions'
        else
            let byOrigin = mintedKernels |> Seq.groupBy fst |> Seq.map (fun (o, cs) -> (o, cs |> Seq.map snd |> List.ofSeq)) |> Map.ofSeq
            let own = functions' |> List.map _.Id |> Set.ofList
            let loose = mintedKernels |> Seq.filter (fun (o, _) -> not (own.Contains o)) |> Seq.map snd |> List.ofSeq
            (functions' |> List.collect (fun f -> match Map.tryFind f.Id byOrigin with Some cs -> f :: cs | None -> [ f ])) @ loose
    let derivedOut =
        mintedKernels |> Seq.fold (fun acc (o, c) -> if functions' |> List.exists (fun f -> f.Id = o) then Map.add c.Id o acc else acc) modul.DerivedFuncOrigins
    { modul with Bindings = bindingsOut; Functions = functionsOut; DerivedFuncOrigins = derivedOut }

/// THE STORED ROOT of a top-level alias chain for the read-only alias plan:
/// `freshStoredChain`'s fresh roots, and -- plan 2.1's second step, so that
/// every alias the CHECKER gives its root's identity is one this plan may
/// share storage for (TypeCheckSupport.storedRootForm admits it) -- a CALL of
/// a resolvable callable. A call's result may share storage with what the
/// call reaches (an argument the callee returns, a module array it captures),
/// so a call root also returns its REACH: every module binding and callable
/// the root's payload names, transitively through module payloads and
/// callable bodies and captures. The reach joins the never-written closure's
/// seeds; with all of it never written, sharing is unobservable. Returns how
/// the root is stored, the chain (the named binding first, the root last) and
/// the reach (empty for a fresh root).
let private aliasPlanChain (programFuncs: IRCallable list) (modul: IRModule) : IRBinding -> Result<string * IRBinding list * Set<IRId>, string> =
    let fresh = freshStoredChain modul
    let arr = List.toArray modul.Bindings
    let indexOf = arr |> Array.mapi (fun i b -> (b.Id, i)) |> Map.ofArray
    let payloadOf = intervalPayloadOf modul
    let payById = arr |> Array.map (fun b -> (b.Id, payloadOf b.Id b.Value)) |> Map.ofArray
    let callables = (modul.Functions @ programFuncs) |> List.distinctBy _.Id
    let funcsById = callables |> List.map (fun f -> (f.Id, f)) |> Map.ofList
    // The reach, or the ids it cannot account for. A reference that is
    // neither this module's binding, a callable, nor a binder local to a
    // visited body (a parameter, a let, a match or loop binder) is another
    // module's binding or something unjudged: the reach FAILS CLOSED on it
    // (Codex review of this rule, finding 3: `Lib.get()` returning Lib's own
    // array, written by `Lib.poke()`, used to drop out of the reach). Two
    // things are accounted for:
    //   * a binder of ANY visited body, not of the naming one alone: a lambda
    //     lifted out of `scale` reads `scale`'s parameter as a capture, and
    //     the parameter's argument is in the reach already. Read as unknown it
    //     was a BL9001 on a program with no import (gap G611);
    //   * a number of another module: it has no cells to share. An array of
    //     one stays unknown (its writes are judged in its own module only).
    let boundIn (e: IRExpr) : Set<IRId> =
        let mutable s = Set.empty
        iterIRExpr (fun n ->
            match n with
            | BinderShape (_, scopes) -> for (ids, _) in scopes do s <- Set.union s ids
            | _ -> ()) e
        s
    let cellFree (t: IRType) = try holdsNoStorage t with _ -> false
    let reachOf (root: IRExpr) : Result<Set<IRId>, Set<IRId>> =
        let mutable seen = Set.empty
        let mutable open_ = Set.empty
        let mutable bound = Set.empty
        let rec visitBody (e: IRExpr) =
            bound <- Set.union bound (boundIn e)
            let mutable numbers = Set.empty
            iterIRExpr (fun n -> match n with IRVar (id, t) when cellFree t -> numbers <- numbers.Add id | _ -> ()) e
            for r in collectVarRefsIR e do visit (numbers.Contains r) r
        and visit (isNumber: bool) (id: IRId) =
            if not (seen.Contains id) then
                match Map.tryFind id payById, Map.tryFind id funcsById, CallableLetProgram.callableOf id with
                | Some p, _, _ ->
                    seen <- seen.Add id
                    visitBody p
                | None, Some f, _ ->
                    seen <- seen.Add id
                    bound <- Set.union bound (f.Params |> List.map _.VarId |> Set.ofList)
                    visitBody f.Body
                    for c in f.Captures do visit (cellFree c.Type) c.Id
                | None, None, Some fid when funcsById.ContainsKey fid ->
                    seen <- seen.Add id
                    visit false fid
                | None, None, _ ->
                    if not isNumber then open_ <- open_.Add id
        visitBody root
        let unknown = Set.difference open_ bound
        if unknown.IsEmpty then Ok seen else Error unknown
    // WALKER: whitelist -- follows aliases to a call of a module callable or a non-fresh compute and computes its fail-closed reach; default None = "not admitted", safe because aliasPlanChain then returns freshStoredChain's Error (the copy stays)
    let rec callRoot (seen: Set<IRId>) (b: IRBinding) : Result<string * IRBinding list * Set<IRId>, string> option =
        match b.Value with
        | IRVar (aid, _) ->
            match Map.tryFind aid indexOf, Map.tryFind b.Id indexOf with
            | Some ai, Some bi when ai < bi && not (seen.Contains aid) ->
                callRoot (seen.Add b.Id) (arr[ai])
                |> Option.map (Result.map (fun (how, chain, reach) -> ($"an alias of `{arr[ai].Name}`, {how}", b :: chain, reach)))
            | _ -> None
        | v when not (Map.containsKey b.Id modul.ProviderReads)
                 && not (modul.CompoundInits.ContainsKey b.Id || modul.SparseInits.ContainsKey b.Id || modul.RandomInits.ContainsKey b.Id) ->
            // A call whose computed arguments were hoisted into a let prelude
            // (`f(xs + 0)`) is still that call: the prelude's binders are local
            // to the value (reachOf skips them), its result is the call's, and
            // aliasWriteClosure audits the reach the prelude names. The
            // checker's root form (TypeCheckSupport.storedRootForm) admits the
            // same call, so without this the identity cross-check failed.
            // WALKER: spine -- follows let preludes to the value's own form; any other node is that form, which the match below admits only as a named call or a compute
            let rec preludeBody (e: IRExpr) =
                match e with
                | IRLet (_, _, body) -> preludeBody body
                | e -> e
            let how =
                match preludeBody v with
                | CallOfNamed (fid, _, _, _) when funcsById.ContainsKey fid ->
                    Some $"a call of `{funcsById[fid].SourceName}` (its reach is never written either)"
                // A `|> compute` that is no fresh pool (freshStoredChain
                // declined it): it may be the identity on what it names.
                | IRCompute inner when (match inner with IRVar _ -> false | _ -> true) ->
                    Some "a `|> compute` that may share what it names (its reach is never written either)"
                | _ -> None
            let isVirtual = match stripUnits b.Type with ArrayElem at -> at.IsVirtual | _ -> false
            match how with
            | Some how when not isVirtual ->
                match reachOf v with
                | Ok reach -> Some (Ok (how, [ b ], reach))
                | Error unknown ->
                    let ids = unknown |> Set.toList |> List.map (fun i -> $"__v{i}") |> String.concat ", "
                    Some (Error $"`{b.Name}`'s value reaches storage this module cannot judge ({ids}: another module's binding or an unscoped binder)")
            | _ -> None
        | _ -> None
    fun (b: IRBinding) ->
        match fresh b with
        | Ok (how, chain) -> Ok (how, chain, Set.empty)
        | Error why ->
            match callRoot Set.empty b with
            | Some r -> r
            | None -> Error why

/// THE READ-ONLY ALIAS PLAN'S ADMISSION of one candidate, gate-independent:
/// alias id `aid` of type `aty` bound to module binding `src`. Ok evidence or
/// Error first failed condition. Shared by planAliasElision and the
/// identity cross-check (recordAliasIdentity).
let private aliasPlanAdmission (programFuncs: IRCallable list) (foreignRefs: Set<IRId>) (modul: IRModule) =
    let chainOf = aliasPlanChain programFuncs modul
    let analysis = lazy (aliasAnalysis programFuncs foreignRefs modul)
    let closure = lazy (fst analysis.Value)
    fun (aid: IRId) (aty: IRType) (src: IRBinding) ->
        if not (aliasableArrayType aty) then Error "the alias is not a plain or compact stored array (compound, sparse, ragged, orbit and virtual shapes keep their own path)"
        else
        match chainOf src with
        | Error why -> Error why
        | Ok (how, chain, reach) ->
            let seeds = Set.union reach (Set.add aid (chain |> List.map _.Id |> Set.ofList))
            match closure.Force() seeds with
            | Error why -> Error $"the copy keeps the two independent: {why}"
            | Ok why ->
                let evidence = [ $"storage of `{src.Name}`: {how}"; why; "main's top level: the shared pool lives to program exit" ]
                let proof = lazy (
                    if not reach.IsEmpty then ProofObligations.Unsupported "alias of a call or deferred storage root"
                    else
                        let binding : ProofObligations.Binding =
                            { Scope = modul.Name; Source = src.Id; Destination = aid }
                        ProofObligations.Supported (ProofObligations.ReadOnlyAlias
                            (binding, { Graph = (snd analysis.Value).Value; Seeds = Set.toList seeds })))
                Ok (evidence, proof)

/// Plan the read-only aliases of the module's top-level bindings (rule 2
/// above): every ASSIGNABLE `let X = Y` over a stored array records a
/// decision; an admitted one reaches AliasElideTable.
let planAliasElision (programFuncs: IRCallable list) (foreignRefs: Set<IRId>) (modul: IRModule) : unit =
    let enabled = transposeElideEnabled ()
    let byId = modul.Bindings |> List.map (fun b -> (b.Id, b)) |> Map.ofList
    let admission = aliasPlanAdmission programFuncs foreignRefs modul
    // One candidate: alias id `aid` (named `aname` in the record) bound to
    // module binding `src`; `rootChain` = the module bindings whose storage
    // it would share (src's alias chain to its fresh root).
    let decide (subject: string) (aid: IRId) (aname: string) (aty: IRType) (src: IRBinding) =
        let where = if byId.ContainsKey aid then "" else $" (a block let of `{subject}`)"
        let what = $"`{aname} = {src.Name}`{where}: a read-only alias of `{src.Name}`'s storage (no allocation, no pool copy)"
        let decision = admission aid aty src
        // P5 step 2: the legality clause and the cost basis (the copy-on-bind
        // copy is the materialized baseline)
        let extra =
            [ Blade.CostModel.legalityLine "the never-written closure (aliasWriteClosure: no assignment, writing statement, writing callee or other module names either side), so the copy is unobservable"
              Blade.CostModel.aliasCopyLine (fun id -> match Map.tryFind id byId with Some b -> b.Name | None -> $"__v{id}") aty src.Name aname ]
        match decision with
        | Error why -> recordTransposeNF subject (Blade.Effects.Declined why) [ $"`{aname} = {src.Name}` deep-copies (copy-on-bind)" ]
        | Ok (ev, _) when not enabled -> recordTransposeNF subject (Blade.Effects.Declined "disabled by BLADE_TRANSPOSE_ELIDE") ((what :: ev) @ extra)
        | Ok (ev, proof) ->
            AliasElideTable.record aid
            recordApplied subject proof.Value ((what :: ev) @ extra)
    let isArray (t: IRType) = match stripUnits t with ArrayElem _ -> true | _ -> false
    for b in modul.Bindings do
        match b.Value with
        | IRVar (srcId, _) when byId.ContainsKey srcId
                               && (b.IsMutable || modul.MutableArrayLets.Contains b.Id)
                               && isArray b.Type ->
            decide b.Name b.Id b.Name b.Type (byId[srcId])
        | _ ->
            // The binding's top-level let CHAIN (a block value: genLetChainBinding
            // emits each let at main's top level, nothing scope-freed): an
            // assignable block let over a module array copies like a binding.
            // WALKER: spine -- collects a binding's top-level let chain; default [] = "end of the chain", safe because planAliasElision plans only lets it lists, and an unlisted let keeps its copy-on-bind
            let rec chainLets (e: IRExpr) =
                match e with
                | IRLet (id, v, rest) -> (id, v) :: chainLets rest
                | _ -> []
            for (id, v) in chainLets b.Value do
                match v with
                | IRVar (srcId, vty) when byId.ContainsKey srcId
                                          && modul.MutableArrayLets.Contains id
                                          && isArray vty ->
                    decide b.Name id $"__v{id}" vty (byId[srcId])
                | _ -> ()

// ===========================================================================
// LU COLUMN-MAJOR COMPANION (BLADE_LU_COMPANION, plan rule `lu-companion v1`;
// round 4 wave 4 lane K, gap G109 / PM32 "factor once, stream RHS"). On the
// LAPACK route `m.lu(A)` runs `?getrf` on a column-major scratch and stores
// the row-major (LU, piv) VALUE; every `m.lu_solve[_t](f, b)` then rebuilt
// the column-major factor from that value (8 n^2 transient bytes and an
// O(n^2) strided transpose per right-hand side) because `?getrs` cannot read
// the row-major factor in place (viewed column-major it is the transpose of
// L\U, the reverse of `?getrs`' layout -- `trans` does not help, and a
// row-major `?trsv` runs another kernel, losing bitwise `m.solve`).
//
// The factor KEEPS the `?getrf` scratch (and LAPACK's pivots) as a companion
// object beside the value, and each admitted solve hands that buffer to
// `?getrs`. The value is an exact copy of the scratch and the old per-solve
// rebuild was its exact inverse, so every solve's bits are unchanged (bitwise
// `m.solve` = `?gesv` = `?getrf` + `?getrs`, as before). SOUND only while the
// factor value equals the companion, i.e. nothing ever writes it: the
// never-written closure (`aliasWriteClosure`, the read-only alias plan's
// proof) over the factor binding -- any assignment to it, to a view / alias /
// projection of it (`let L = f[0]; L(0, 0) = 9.0`), a writing statement or
// callee naming any of them, or another module naming them declines. Main's
// top level only (the factor is a module binding, never scope-freed, and the
// companion is a main-scope object); a solve is admitted when it is the whole
// value of a later top-level binding whose two factor operands are the
// factor's projections (`m.lu_solve(f, b)`, or the destructured `LU` / `piv`
// names of the same tuple). The companion is released right after the LAST
// admitted solve; a solve the emitter reaches after the release (or a factor
// whose routed arm did not build it) answers through the copy, so a schedule
// the plan did not foresee costs the copy, never a value.
//
// The NATIVE route (the default: BLADE_BLAS off) already solves against the
// row-major factor in place -- nothing to save, recorded as a decline. The
// LLVM lane refuses `IRLu` (recorded, C++ fallback); the interpreter runs the
// native twin. Declined, with a gap row: a factor in a function body, a solve
// nested inside a larger expression.
// ===========================================================================

/// THE ALIAS IDENTITY RECORD (docs/plans/plan-identity-transpose-compute.md
/// 2.1 second step, rule `alias-identity v1`): every top-level `let B = A`
/// over a module array that the CHECKER judged for identity transparency
/// (Types.StoredAliasIdentity, TypeCheckSupport.recordStoredAliasMember) is
/// recorded here, applied with the checker's evidence or declined with its
/// first failed condition. An applied one is CROSS-CHECKED against the
/// read-only alias plan's own admission (aliasPlanAdmission, gate-
/// independent): the checker's never-written proof is meant to be stricter
/// than the plan's at every point, so the plan admitting it is part of the
/// evidence; a decline there would be named (the identity would still be
/// sound -- both names hold the same cells -- but the storage would be
/// copied). Identity is a language fact: BLADE_TRANSPOSE_ELIDE changes the
/// storage decision only, never this record's outcome.
let recordAliasIdentity (programFuncs: IRCallable list) (foreignRefs: Set<IRId>) (modul: IRModule) : unit =
    let entries = Blade.Types.StoredAliasIdentity.all ()
    if not entries.IsEmpty then
        let byId = modul.Bindings |> List.map (fun b -> (b.Id, b)) |> Map.ofList
        // The checker judged the program as it is written. The NaN rule (NanPoison.sortKey) has since put a call
        // of the key into a function of its own where the program only hands the key to `sort`, and a call of an
        // unknown function counts as a write: read here as the key's name again, as `sort(xs, key)` is.
        let programFuncs, modul =
            if not (Blade.Knobs.nanPoisonOn ()) then programFuncs, modul
            else
                let asWritten (f: IRCallable) =
                    { f with
                        Body =
                            f.Body |> mapIRExpr (function
                                | IRUnaryOp (IRNanTest (NanDecides (what, _), _), IRApp (key, args, _)) when what = nanSortKey -> IRTuple (key :: args)
                                | e -> e) }
                programFuncs |> List.map asWritten, { modul with Functions = modul.Functions |> List.map asWritten }
        let admission = aliasPlanAdmission programFuncs foreignRefs modul
        for e in entries do
            match Map.tryFind e.AliasId byId with
            | None -> ()
            | Some b ->
                let record outcome evidence =
                    if Blade.Effects.Decisions.active () then
                        Blade.Effects.Decisions.record
                            { Blade.Effects.Rule = "alias-identity"; Version = 1
                              Span = declSpanOf b.Name; Subject = b.Name
                              Outcome = outcome; Evidence = evidence }
                match e.Verdict with
                | Error why ->
                    record (Blade.Effects.Declined why)
                        [ $"`{e.Alias}` keeps its own identity: a copy of `{e.Root}`, a second array for the identity groups and the comm witness" ]
                | Ok ev ->
                    let storage =
                        match b.Value with
                        | IRVar (srcId, _) when byId.ContainsKey srcId ->
                            match admission b.Id b.Type (byId[srcId]) with
                            | Ok _ ->
                                "storage: the read-only alias plan admits the same alias (it shares the pool unless BLADE_TRANSPOSE_ELIDE=0; the identity does not depend on that knob)"
                            | Error why ->
                                // AN INVARIANT, not a record (Codex review of
                                // the rule: both disagreements it found were an
                                // unsound identity). The checker's proof is
                                // built to be stricter than the plan's; a
                                // decline here means it admitted a write the
                                // plan sees, and the program's types may rest
                                // on a false equality. Fail loudly.
                                Blade.Failure.internalError "optimizer (alias identity)" $"stored-alias identity disagreement: the checker gave `{e.Alias}` the identity of `{e.Root}` (never written), but the read-only alias plan declines the same alias: {why}"
                        | _ -> "storage: after lowering the binding is no plain alias the read-only alias plan reads"
                    record Blade.Effects.Applied (ev @ [ storage ])
