// Copy elision: a second name of an array that nobody writes is the array (gap G1313).
module Blade.OptimizeCopyElision

open Blade.Types

open Blade.Ast
open Blade.IR
open Blade.OptimizeGates
open Blade.OptimizeAnalysis
open Blade.OptimizeTranspose

// ===========================================================================
// COPY ELISION (opt-in: BLADE_COPY_ELIDE=1, plan rule `copy-elision v1`).
//
// `let b = a` is a copy (formalism 2.7), so inside a function every such line
// was an allocation and a pass over the array. Where neither name is written
// while b lives, nothing can tell the copy from the array: the let goes and b
// is spelled a. (At main's top level the read-only alias plan does the same,
// `transpose-normal-form v1`.) Before every other pass, so those see one
// array, and before every lane.
//
// The rewritten program is one the user could have written, with a in b's
// place. It means the same when, in b's scope:
//   * a is a parameter or a let of the function. A module's array may be written by
//     a waiting argument that runs inside the body, and the passes that read a
//     vector in place take a let of the body, not a name from outside;
//   * every store goes to storage the function itself made (a fresh array or a
//     copy, by a let of its own), and never to a or b; a function called there,
//     or a kernel, stores only to its own (judged the same way), and no waiting map
//     or loop object bound outside the scope runs in it. So no parameter's array is
//     written;
//   * a is stored (a waiting map would run at each use) and, when anything is
//     stored to in the scope, no view of another array, but for a row of one the
//     function made of which only other rows are written: a recursion's step
//     reads row n - 1 while it writes row n;
//   * nothing that may hold b outlives its scope (`escapes`, the one place that says
//     what may: b, a view or a waiting map of it, a closure or a partial application
//     that keeps it; as a result, a member of a tuple or a struct, an assigned value);
//   * the renaming reaches every use of b. It walks the scope and the kernels that
//     capture b. It does not reach a length inside a type (`0..extents(b)`: the
//     range's index type holds it), the module's side tables (what a `compound`, a
//     `sparse` or a random fill of a body reads), or a kernel that two functions
//     share, as the instances of one over a pack do (gap G1318);
//   * no loop, call or contraction names both: two arrays and one array twice
//     are different index spaces to `comm`.
// Anything else keeps the copy.
// ===========================================================================

/// OPT-IN: BLADE_COPY_ELIDE=1|on elides; unset / 0 / off keeps every copy. Read per call.
/// (Off by default since four holes were found in it in one day: gaps G1318 and G1319, which say what a
/// default-on version needs.)
let copyElideEnabled () = Blade.Toolchain.envFlag Blade.Knobs.copyElide false

/// The array a store goes to: the name under its indexing.
// WALKER: spine -- an assignment target down to its name; default None = "no name", which declines
let rec private storeRoot (target: IRExpr) : IRId option =
    match target with
    | IRVar (id, _) -> Some id
    | IRIndex (a, _, _) | IRCurry (a, _, _) -> storeRoot a
    | _ -> None

let private isArray (ty: IRType) = match stripUnits ty with ArrayElem _ -> true | _ -> false

/// The value of `let b = a`, also where statements of its own come first
/// (`let b = { let t = ..; t }`, which is how a row of a recursion arrives). Not a
/// block that builds the array it ends in: that one is b's own, a recursion's among them.
let private (|CopyOf|_|) (v: IRExpr) =
    match Blade.IRLift.peelLetChain v with
    | ahead, IRVar (a, ty) when ahead |> List.forall (fun (_, _, v) -> not (existsIRExpr (function IRForRange _ | IRAssign _ | IRUninit _ -> true | _ -> false) v))
                                && (ahead.IsEmpty || ahead |> List.exists (fun (id, _, v) -> id = a && (match v with IRIndex _ | IRIf _ | IRVar _ -> true | _ -> false))) -> Some (ahead, a, ty)
    | _ -> None

let elideLocalCopies (programFuncs: IRCallable list) (modul: IRModule) : IRModule =
    let copies (id: IRId) = modul.MutableArrayLets.Contains id
    let record (f: IRCallable) (outcome: Blade.Effects.DecisionOutcome) (evidence: string list) =
        Blade.Effects.Decisions.record
            { Blade.Effects.Rule = "copy-elision"; Version = 1; Span = declSpanOf f.SourceName; Subject = f.SourceName
              Outcome = outcome; Evidence = evidence }
    let candidates =
        modul.Functions |> List.filter (fun f ->
            f.Body |> existsIRExpr (function
                | IRLet (id, CopyOf (_, _, ty), _) -> copies id && isArray ty
                | _ -> false))
    if candidates.IsEmpty then modul
    elif not (copyElideEnabled ()) then
        for f in candidates do
            record f (Blade.Effects.Declined "opt-in (BLADE_COPY_ELIDE=1): gaps G1318 and G1319 say what a default needs") [ "`let b = a` copies the array" ]
        modul
    else
    let all = (modul.Functions @ programFuncs) |> List.distinctBy _.Id
    let byId = all |> List.map (fun f -> (f.Id, f)) |> Map.ofList
    let callable (id: IRId) = Map.tryFind id byId |> Option.orElseWith (fun () -> CallableLetProgram.callableOf id |> Option.bind (fun f -> Map.tryFind f byId))
    let deferred = programDeferredId modul all Seq.empty
    let noStorage (ty: IRType) = try holdsNoStorage ty with ex when not (Blade.Failure.mustSurface ex) -> false
    let letsOf (e: IRExpr) =
        let lets = System.Collections.Generic.Dictionary<IRId, IRExpr>()
        iterIRExpr (function IRLet (id, v, _) -> lets[id] <- v | _ -> ()) e
        lets
    // storage a let of the body made: a copy of what it names, or a new pool
    let made (lets: System.Collections.Generic.Dictionary<IRId, IRExpr>) (id: IRId) =
        match lets.TryGetValue id with
        | true, IRVar _ -> copies id
        | true, v -> v.IsIRUninit || (not (isDeferredForm v) && isFreshPoolFormWith (fun _ -> false) v)
        | _ -> false
    let bodyLets = System.Collections.Generic.Dictionary<IRId, System.Collections.Generic.Dictionary<IRId, IRExpr>>()
    let letsOfCallable (f: IRCallable) =
        match bodyLets.TryGetValue f.Id with
        | true, lets -> lets
        | _ -> (let lets = letsOf f.Body in bodyLets[f.Id] <- lets; lets)
    /// The arrays `e` stores to, all made by `lets`; None = it may store elsewhere.
    // WALKER: channel -- the bodies of the callables an expression names; the expression itself is walked whole (iterIRExpr), so the default is "this node stores nothing"
    let rec storesWithin (seen: System.Collections.Generic.HashSet<IRId>) lets (e: IRExpr) : Set<IRId> option =
        let mutable stores = Some Set.empty
        let bound = lazy (System.Collections.Generic.HashSet<IRId>((letsOf e).Keys))
        let fail () = stores <- None
        let visit (n: IRExpr) =
            match n with
            | IRAssign (target, _) ->
                (match target, storeRoot target with
                 | IRVar (_, ty), _ when noStorage ty -> ()       // a number of the scope
                 | _, Some root when made lets root -> stores <- stores |> Option.map (Set.add root)
                 | _ -> fail ())
            | IRVar (id, ty) ->
                (match callable id with
                 | Some f ->
                    if seen.Add f.Id && (storesWithin seen (letsOfCallable f) f.Body).IsNone then fail ()
                 | None when isFunctionTyped ty -> fail ()
                 // (a waiting map or a loop object bound elsewhere: its kernels run where it is used)
                 | None when deferred id && not (bound.Value.Contains id) -> fail ()
                 | None -> ())
            | IRParam (_, _, ty) when isFunctionTyped ty -> fail ()
            | IRBeginPoolScope _ | IRReleasePools _ -> fail ()
            | _ -> ()
        for root in e :: embeddedExtentExprs e do iterIRExpr visit root
        stores
    let names (id: IRId) (e: IRExpr) = e |> existsIRExpr (function IRVar (i, _) -> i = id | _ -> false)
    // THE ESCAPE RULE: what may still name b's cells when its scope is over. `heldBy` closes over the ids that
    // may hold them: b, a let of a view or a waiting map of one, a callable that reads one. `escapes` asks whether
    // any of those is left where the scope's end does not end it: the result, a member of a tuple, an array or a
    // struct, an assigned value, a function value (a closure, a partial application), or a call whose result may
    // keep an argument. The kernel of a loop or a fold and the callee of a call run there and keep nothing.
    let numbers (e: IRExpr) = try holdsNoStorage (typeOf e) with ex when not (Blade.Failure.mustSurface ex) -> false
    let arrayOfNumbers (e: IRExpr) =
        try (match stripUnits (typeOf e) with ArrayElem at -> not (isFunctionTyped (typeOf e)) && holdsNoStorage at.ElemType | _ -> false)
        with ex when not (Blade.Failure.mustSurface ex) -> false
    let mentions (held: System.Collections.Generic.HashSet<IRId>) (e: IRExpr) =
        e :: embeddedExtentExprs e |> List.exists (existsIRExpr (function IRVar (id, _) -> held.Contains id | _ -> false))
    // WALKER: whitelist -- numbers and stored fresh arrays hold nothing (a call may hand back its argument); default = "holds what it names", which declines
    let rec holds (held: System.Collections.Generic.HashSet<IRId>) (e: IRExpr) =
        StackGuard.check "value of a scope" Blade.Ast.noSpan
        match e with
        | IRVar (id, _) -> held.Contains id
        | IRLet (_, _, body) -> holds held body
        | _ when numbers e -> false
        | IRCompute inner when isDeferredForm inner && arrayOfNumbers e -> false
        | _ when not (isDeferredForm e) && arrayOfNumbers e && isFreshPoolFormWith (fun _ -> false) e -> false
        | _ -> mentions held e
    /// The ids that may hold b in its scope, and the bodies of the callables among them.
    let heldBy (functions: IRCallable list) (self: IRId) (b: IRId) (scope: IRExpr) =
        let held = System.Collections.Generic.HashSet<IRId>([ b ])
        let bodies = System.Collections.Generic.Dictionary<IRId, IRExpr>()
        let mutable before = 0
        while held.Count > before do
            before <- held.Count
            for f in functions do
                if f.Id <> self && not (held.Contains f.Id) && (f.Captures |> List.exists (fun c -> held.Contains c.Id) || mentions held f.Body) then
                    held.Add f.Id |> ignore
                    bodies[f.Id] <- f.Body
            for e in scope :: List.ofSeq bodies.Values do
                iterIRExpr (function
                    | IRLet (id, v, _) when not (copies id && v.IsIRVar) && holds held v -> held.Add id |> ignore
                    | _ -> ()) e
        (held, List.ofSeq bodies.Values)
    let escapes (functions: IRCallable list) (self: IRId) (b: IRId) (scope: IRExpr) =
        let (held, bodies) = heldBy functions self b scope
        // (the kernel of a loop or a fold; anything but a name is a value like any other)
        let rec kernel (e: IRExpr) =
            match e with
            | IRVar _ -> false
            | IRTuple ks -> List.exists kernel ks
            | IRReynolds (k, _) -> kernel k
            | _ -> left e
        // (every node is visited; the arms say where a held name is left behind)
        and left (e: IRExpr) : bool =
            StackGuard.check "escape of a copy" Blade.Ast.noSpan
            let inside () = childrenOf e |> List.exists left
            match e with
            | IRVar (id, ty) -> held.Contains id && (isFunctionTyped ty || (callable id).IsSome)
            | IRApplyCombinator info ->
                (match info.Loop with IRObjectFor o -> kernel o.Kernel | loop -> left loop) || kernel info.Kernel || List.exists left info.Arrays
            | IRReduce (array, k, init) -> left array || kernel k || Option.exists left init
            | IRReduceCompute (computation, k, init) -> left computation || kernel k || left init
            | IRApp (f, args, _) ->
                (not (numbers e || arrayOfNumbers e) && mentions held e) || (match f with IRVar _ -> false | _ -> left f) || List.exists left args
            | IRTuple es | IRArrayLit (es, _) -> List.exists (holds held) es || inside ()
            | IRTupleCons _ -> childrenOf e |> List.exists (holds held) || inside ()
            | IRStructLit (_, fields) -> fields |> List.exists (snd >> holds held) || inside ()
            | IRAssign (_, v) -> holds held v || inside ()
            | _ -> inside ()
        // (what a kernel or a callee ends in is copied into a cell or an array, unless it is neither)
        holds held scope || left scope || bodies |> List.exists (fun body -> left body || (holds held body && not (numbers body || arrayOfNumbers body)))
    let together (a: IRId) (b: IRId) (scope: IRExpr) =
        scope |> existsIRExpr (fun n ->
            match n with
            | IRMethodFor _ | IRComposeApply _ | IRArrayProduct _ | IRGram _ | IRGramApply _ | IRMatmul _ | IRZip _ | IRParallel _ | IRFusion _ ->
                names a n && names b n
            | IRApp (_, args, _) -> args |> List.exists (names a) && args |> List.exists (names b)
            | _ -> false)
    // WHERE THE RENAMING DOES NOT REACH (gap G1318). Ids named by a length in some type of the
    // module, or by a side table.
    let outOfReach =
        lazy (
            let ids = System.Collections.Generic.HashSet<IRId>()
            let add (e: IRExpr) = for id in collectVarRefsIR e do ids.Add id |> ignore
            let lengths (e: IRExpr) = for x in embeddedExtentExprs e do add x
            let ofType (t: IRType) = for x in irTypeExtentExprs t do (add x; lengths x)
            let payload (e: IRExpr) = add e; lengths e
            for f in all do
                lengths f.Body
                ofType f.RetType
                for p in f.Params do ofType p.Type
                for c in f.Captures do ofType c.Type
            for b in modul.Bindings do lengths b.Value; ofType b.Type
            for KeyValue(_, (dense, mask)) in modul.CompoundInits do payload dense; payload mask
            for KeyValue(_, values) in modul.SparseInits do payload values
            for KeyValue(_, fill) in modul.RandomInits do
                match fill with
                | FillModulus m -> payload m
                | RandGen (_, key, pars, weights, address) ->
                    payload key
                    List.iter payload pars
                    weights |> Option.iter (fst >> payload)
                    address |> Option.iter (fun (stream, offset) -> payload stream; payload offset)
            for KeyValue(_, w) in modul.ProviderWrites do ids.Add w.SourceId |> ignore
            ids)
    // How many bodies bind each id: the instances of one function share the ids of its lets, and its kernels.
    let binders =
        lazy (
            let count = System.Collections.Generic.Dictionary<IRId, int>()
            let visit (e: IRExpr) =
                for id in (letsOf e).Keys do
                    count[id] <- (match count.TryGetValue id with | true, n -> n + 1 | _ -> 1)
            for f in all do visit f.Body
            for b in modul.Bindings do visit b.Value
            count)
    // the kernels that read b as a capture are spelled anew with it
    let mutable functions = modul.Functions
    let captures (id: IRId) (f: IRCallable) = f.Captures |> List.exists (fun c -> c.Id = id)
    let rename (b: IRId) (a: IRId) (e: IRExpr) =
        mapIRExpr (function IRVar (id, ty) when id = b -> IRVar (a, ty) | n -> n) e
    // An index as a name and a literal distance from it: `n - 1`.
    // (sums with a literal down to a name; anything else is not of that form)
    let rec distance (lets: System.Collections.Generic.Dictionary<IRId, IRExpr>) (scope: IRExpr) (e: IRExpr) : (IRId * int64) option =
        let assigned (id: IRId) = scope |> existsIRExpr (function IRAssign (IRVar (t, _), _) -> t = id | _ -> false)
        match e with
        | IRBinOp (_, IRAdd, x, IRLit (IRLitInt c), _) -> distance lets scope x |> Option.map (fun (k, d) -> (k, d + c))
        | IRBinOp (_, IRSub, x, IRLit (IRLitInt c), _) -> distance lets scope x |> Option.map (fun (k, d) -> (k, d - c))
        | IRVar (k, _) when assigned k -> None
        | IRVar (k, _) ->
            (match lets.TryGetValue k with
             | true, (IRBinOp _ as v) -> distance lets scope v |> Option.orElse (Some (k, 0L))
             | _ -> Some (k, 0L))
        | _ -> None
    // Is `a` a row of an array of the body's own, of which the scope writes other rows only? The step of a recursion
    // reads row n - 1 and writes row n.
    let otherRow (lets: System.Collections.Generic.Dictionary<IRId, IRExpr>) (scope: IRExpr) (stores: Set<IRId>) (a: IRId) =
        // (`prefix(n - 1)` is guarded: row n - 1 where there is one, a row of zeros before the start)
        let row (guards: IRExpr list) (e: IRExpr) =
            match e with
            | IRIndex (IRVar (t, _), i :: _, _) ->
                let i = match i with IRIf (c, x, _) when List.contains c guards -> x | i -> i
                distance lets scope i |> Option.map (fun at -> (t, at))
            | _ -> None
        // (the arms of a guarded row and the names for one; anything else may be written, which keeps the copy)
        let rec apart (guards: IRExpr list) (e: IRExpr) : bool =
            StackGuard.check "row of a recursion" Blade.Ast.noSpan
            match e with
            | IRIf (c, x, y) -> apart (c :: guards) x && apart guards y
            | IRLet (_, _, x) -> apart guards x
            | IRVar (z, _) when made lets z -> not (stores.Contains z)
            | IRVar (z, _) when z <> a && lets.ContainsKey z -> apart guards lets[z]
            | _ ->
                match row guards e with
                | Some (t, (k, d)) when made lets t ->
                    let mutable others = true
                    iterIRExpr (function
                        | IRAssign (target, _) when storeRoot target = Some t ->
                            (match row [] target with
                             | Some (_, (k', d')) when k' = k && d' <> d -> ()
                             | _ -> others <- false)
                        | _ -> ()) scope
                    others
                | _ -> false
        match lets.TryGetValue a with
        | true, v -> apart [] v
        | _ -> false
    let decide (self: IRId) (parameters: Set<IRId>) (lets: System.Collections.Generic.Dictionary<IRId, IRExpr>) (b: IRId) (a: IRId) (ty: IRType) (scope: IRExpr) : Result<unit, string> =
        if not (try aliasableArrayType ty with ex when not (Blade.Failure.mustSurface ex) -> false) then
            Error "the array is not a plain or compact stored one"
        elif not (parameters.Contains a || lets.ContainsKey a) then Error "the array is a module's, or one a closure reads: a copy the function keeps is stored for its loops, the array is not"
        elif deferred a then Error "the array it copies is a waiting map"
        elif outOfReach.Force().Contains b then
            Error "a length in a type or a side table of the module names the copy, and the renaming does not reach those"
        elif binders.Force()[b] > 1 && functions |> List.exists (captures b) then
            Error "instances of one function share the kernel that reads the copy"
        elif escapes (functions @ programFuncs) self b scope then
            Error "the copy leaves its scope, or something that may outlive it keeps it (a member, a closure, a partial application, a waiting map)"
        elif together a b scope then Error "a loop or a call names both arrays, which are two index spaces"
        elif functions |> List.exists (fun f -> (captures b f && captures a f) || (not (captures b f) && f.Id <> self && names b f.Body)) then
            Error "a kernel reads both arrays, or reads the copy in a way that is not followed"
        else
            match storesWithin (System.Collections.Generic.HashSet<IRId>()) lets scope with
            | None -> Error "something in its scope may store to an array the function did not make"
            | Some stores when stores.Contains a || stores.Contains b -> Error "one of the two is written while both live"
            | Some stores when not stores.IsEmpty && not (parameters.Contains a || made lets a || otherRow lets scope stores a) ->
                Error "the array may be a view, and something in its scope is stored to"
            | Some _ -> Ok ()
    for id in modul.Functions |> List.map _.Id do
        let f = functions |> List.find (fun f -> f.Id = id)
        let parameters = f.Params |> List.map _.VarId |> Set.ofList
        let lets = letsOf f.Body
        let mutable elided = 0
        let mutable declined : string list = []
        let body =
            f.Body |> mapIRExpr (fun n ->
                match n with
                | IRLet (b, CopyOf (ahead, a, ty), scope) when copies b && a <> b && isArray ty ->
                    (match decide f.Id parameters lets b a ty scope with
                     | Error why -> declined <- why :: declined; n
                     | Ok () ->
                        functions <- functions |> List.map (fun g ->
                            if captures b g then
                                { g with
                                    Captures = g.Captures |> List.map (fun c -> if c.Id = b then { c with Id = a } else c)
                                    Body = rename b a g.Body }
                            else g)
                        elided <- elided + 1
                        List.foldBack (fun (id, _, v) rest -> IRLet (id, v, rest)) ahead (rename b a scope))
                | _ -> n)
        if elided > 0 then
            functions <- functions |> List.map (fun g -> if g.Id = id then { g with Body = body } else g)
            record f Blade.Effects.Applied [ $"{elided} copy(ies) `let b = a` of an array that nobody writes while b lives: no allocation, no pass over it" ]
        for why in List.distinct declined do
            record f (Blade.Effects.Declined why) [ "`let b = a` copies the array" ]
    if obj.ReferenceEquals(functions, modul.Functions) then modul else { modul with Functions = functions }
