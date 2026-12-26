/// What a function returns, rewritten before the C++ of a module is written so that
/// every array in it is storage the CALLER is proved to own (gaps G712, G715, G716, G963).
///
/// The proofs (CodeGenLoopNest.computeFreshReturnFacts) read a few forms: a name, a
/// call, a choice between those, a tuple or struct literal over them. This pass brings
/// other returns into those forms instead of teaching every reader one more:
///   * a VIEW of an array the body made (`let s = r(1); s`, `(r(1), 1.0)`) is copied
///     into an array of its own, so the array behind it dies with the body;
///   * an ARM of a returned choice that needs statements (`dbl(x * 2.0)`, a row, a
///     map, a literal of arrays) becomes a function of its own over the names it reads,
///     so each arm is a name or a call and frees what it made for itself;
///   * a choice between TUPLES or structs is bound to a name, and the return is the
///     literal of its members.
/// Values and their order are the same, and where a part cannot be rewritten the return
/// stays as it was written: a leak, never a wrong free. An array that is, or may be, a
/// `mut` parameter is never copied: the function hands it back as the caller's own
/// (formalism 2.7).
module Blade.CodeGenReturns

open System.Collections.Generic
open Blade.Types
open Blade.IR
open Blade.CodeGenState
open Blade.CodeGenExprSupport
open Blade.CodeGenExpr
open Blade.CodeGenLoopNest

/// What the rewriting of one module accumulates.
type private Returns =
    { FreshId: unit -> IRId
      /// The `mut` parameters of the module's functions.
      Lent: Set<IRId>
      /// The module's waiting values: a body evaluates one where it names it, so an
      /// arm that names one stays in its body.
      Waiting: Set<IRId>
      /// The functions made from arms, which are rewritten in turn.
      Made: ResizeArray<IRFuncDef>
      /// The lets that copy the array they name (IRModule.MutableArrayLets).
      Copies: HashSet<IRId> }

let private isArray (e: IRExpr) = match stripUnits (inferExprType e) with ArrayElem _ -> true | _ -> false

/// An array this pass can copy: plain dense, its cells free of storage.
let private isCopyable (e: IRExpr) =
    match inferExprType e with
    | ArrayElem at as ty -> isPlainDensePool ty && namesNoStorage false at.ElemType
    | _ -> false

let private isCarrier (e: IRExpr) =
    match stripUnits (inferExprType e) with
    | IRTTuple _ | IRTNamed _ as ty -> not (namesNoStorage false ty)
    | _ -> false

/// Everything an expression names, the captures of its callables among it.
let private namesOf (e: IRExpr) : Map<IRId, IRType> =
    let found = Dictionary<IRId, IRType>()
    // every name below `e`, then those the callables among them capture, theirs in turn
    let pending = Queue<IRExpr>(allSubExprsWithExtents e)
    while pending.Count > 0 do
        let x = pending.Dequeue ()
        match x with
        | IRVar (id, ty) when found.TryAdd (id, ty) ->
            (match resolveCallable x with
             | Some c -> for cap in c.Captures do pending.Enqueue (IRVar (cap.Id, cap.Type))
             | None -> ())
        | _ -> ()
    found |> Seq.map (fun kv -> (kv.Key, kv.Value)) |> Map.ofSeq

let private boundIn (e: IRExpr) : Set<IRId> =
    allSubExprsWithExtents e |> List.collect (fun x ->
        match x with
        | IRLet (id, _, _) -> [ id ]
        | IRMatch (_, cases) -> cases |> List.collect (fun c -> patternBoundIds c.Pattern |> Set.toList)
        | IRForRange (id, _, _, _) -> [ id ]
        | _ -> [])
    |> Set.ofList

/// May a function take this value as a parameter: a number, an array with storage, or a
/// tuple or struct of those? (Not a closure, a grouping, or a value still waiting.)
let private isPassable (lets: (IRId * IRExpr) list) (id: IRId, ty: IRType) : bool =
    let rec passes (t: IRType) =
        match stripUnits t with
        | IRTScalar _ -> true
        | IRTIdxTagged (t, _) -> passes t
        | ArrayElem at -> not at.IsVirtual && namesNoStorage false at.ElemType
        | IRTTuple ts -> not ts.IsEmpty && ts |> List.forall passes
        | IRTNamed _ -> namesNoStorage true t
        | _ -> false
    passes ty
    && lets |> List.forall (fun (l, v) ->
        l <> id || not (Blade.IRLift.isDeferredValueForm v || Blade.IRLift.isArrayStage v || v.IsIRGroupBy
                        || returnedMembers v |> List.exists (snd >> Blade.IRLift.isDeferredValueForm)))

/// A member read off a call (`pair(a)[0]`), the call named: what it makes besides the
/// member then has an owner in the function that returns it.
let private namedCall (r: Returns) (e: IRExpr) : IRExpr =
    // WALKER: spine -- the members down to the call; default None = "read off no call"
    let rec root (e: IRExpr) : (IRExpr * (IRExpr -> IRExpr)) option =
        match e with
        | IRApp (f, _, _) when not f.IsIRObjectFor -> Some (e, id)
        | IRTupleProj (b, i, flat) -> root b |> Option.map (fun (c, over) -> (c, fun x -> IRTupleProj (over x, i, flat)))
        | IRFieldAccess (b, name) -> root b |> Option.map (fun (c, over) -> (c, fun x -> IRFieldAccess (over x, name)))
        | _ -> None
    match e, root e with
    | (IRTupleProj _ | IRFieldAccess _), Some (call, over) ->
        let id = r.FreshId ()
        IRLet (id, call, over (IRVar (id, inferExprType call)))
    | _ -> e

/// An arm of the function `f` as a call of a function of its own over the names it reads.
/// `lets`: the lets of f's body; `locals`: every name bound in it; `isLent`: may the arm
/// be storage of a `mut` parameter?
let private outlineArm (r: Returns) (f: IRFuncDef) (lets: (IRId * IRExpr) list) (locals: Lazy<Set<IRId>>) (isLent: IRExpr -> bool)
                       (armTy: IRType) (arm: IRExpr) : IRExpr option =
    let valueOf (id: IRId) = match lets |> List.filter (fun (l, _) -> l = id) with [ (_, v) ] -> Some v | _ -> None
    let names = namesOf arm
    let inside = boundIn arm
    let reads = names |> Map.toList |> List.filter (fun (id, _) -> locals.Value.Contains id && not (inside.Contains id))
    // Does the arm write through nothing but names of its own (`{ let mut t = f(a); t(0) =
    // 1.0; t }`)? An array is handed over by reference, so the cells written are the same.
    let writesOwn () =
        arm |> existsIRExpr (fun n ->
            match n with
            | IRAssign (target, _) ->
                // WALKER: spine -- a target down to the name it is stored through; default false = "another place"
                let rec own (t: IRExpr) =
                    match t with
                    | IRVar (id, _) -> inside.Contains id
                    | IRIndex (b, _, _) | IRTupleProj (b, _, _) | IRFieldAccess (b, _) -> own b
                    | _ -> false
                not (own target)
            | n -> resolveCallable n |> Option.exists callableMayWrite)
        |> not
    if (exprMayWrite arm && not (writesOwn ())) || isLent arm || names |> Map.exists (fun id _ -> r.Waiting.Contains id) || not (reads |> List.forall (isPassable lets)) then None
    else
        let types =
            reads |> List.map (fun (id, seen) ->
                match f.Params |> List.tryFind (fun p -> p.VarId = id), valueOf id with
                | Some p, _ -> (id, p.Name, p.Type)
                | None, Some v -> (id, localVarName id, inferExprType v)
                | None, None -> (id, localVarName id, seen))
        let id = r.FreshId ()
        r.Made.Add
            { f with
                Id = id; Name = $"{f.Name}__arm{id}"
                Params = types |> List.mapi (fun i (id, name, ty) -> { Name = name; Type = ty; Index = i; VarId = id; Stated = [] })
                RetType = armTy; Body = namedCall r arm; Captures = []
                IsStatic = false; IsCommutative = false; CommGroups = []; AntisymGroups = []; Parallelism = []; IsOmpParallel = false
                IsCudaKernel = false; IsMpiParallel = false; IsArityPoly = false; ArityParam = None; SignParities = []
                // the arm is code of `f`: its failures are reported there
                HoistFrame = Some false }
        Some (IRApp (IRVar (id, mkFuncArrow (types |> List.map (fun (_, _, ty) -> ty)) armTy),
                     types |> List.map (fun (id, _, ty) -> IRVar (id, ty)), armTy))

/// The return of one function, rewritten; None when nothing in it has to be.
/// `ownAll`: the function is an arm made here, whose parameters are the arrays of the
/// body it came from, so what it hands back of one is copied too.
let private rewriteReturn (r: Returns) (ownAll: bool) (f: IRFuncDef) : IRFuncDef option =
    let (lets, retExpr) = deepUnrollBody f.Body
    let valueOf (id: IRId) = match lets |> List.filter (fun (l, _) -> l = id) with [ (_, v) ] -> Some v | _ -> None
    let isLocal (id: IRId) = lets |> List.exists (fun (l, _) -> l = id)
    let isLent (e: IRExpr) =
        not r.Lent.IsEmpty && namesOf e |> Map.exists (fun id _ -> mayBeLentWith r.Lent (fun _ -> false) lets id)
    let locals =
        lazy (f.Params |> List.map _.VarId |> List.append (f.Captures |> List.map _.Id) |> List.append (lets |> List.map fst)
              |> Set.ofList |> Set.union (boundIn f.Body))
    // lets put after the body's own, in the order of the members they stand for, and
    // the lets of the body given another value
    let added = ResizeArray<IRId * IRExpr>()
    let changed = Dictionary<IRId, IRExpr>()
    let name (v: IRExpr) =
        let id = r.FreshId ()
        added.Add ((id, v))
        IRVar (id, inferExprType v)
    let copy (e: IRExpr) =
        let source = match e with IRVar _ -> e | _ -> name e
        let id = r.FreshId ()
        r.Copies.Add id |> ignore
        added.Add ((id, source))
        IRVar (id, inferExprType e)
    // Is `e` a row or a part of an array this body made, or of one a call made for it?
    // WALKER: spine -- second names and views down to the array; default false = "an array of its own, or storage of another origin", which the proofs judge
    let rec isViewOfOwn (seen: Set<IRId>) (e: IRExpr) : bool =
        match e with
        | IRVar (id, _) when not (seen.Contains id) -> valueOf id |> Option.exists (isViewOfOwn (seen.Add id))
        | IRIndex (base', _, _) when isCopiedSlice e ->
            (match base' with
             | IRVar (id, _) -> isLocal id
             | IRApp _ -> true
             | _ -> false)
        | _ -> false
    // Is `e` storage that came in from outside: a parameter, a capture, a part of one?
    // WALKER: spine -- names, members and rows down to where the storage comes from; default false = "made here", which the proofs judge
    let rec isForeign (seen: Set<IRId>) (e: IRExpr) : bool =
        match e with
        | IRVar (id, _) when seen.Contains id || added.Exists (fun (l, _) -> l = id) -> false
        | IRVar (id, _) -> not (isLocal id) || valueOf id |> Option.exists (isForeign (seen.Add id))
        | IRTupleProj (b, _, _) | IRFieldAccess (b, _) | IRIndex (b, _, _) -> isForeign seen b
        | _ -> false
    let outline = outlineArm r f lets locals isLent
    /// The arms of a choice, each a name or a call. `calls`: calls only.
    let settleArms (calls: bool) (choice: IRExpr) : IRExpr option =
        let ty = inferExprType choice
        // WALKER: spine -- the arms of the choice under its ifs and matches; default = one arm
        let rec go (bound: Set<IRId>) (e: IRExpr) : IRExpr option =
            StackGuard.check "returned choice" Blade.Ast.noSpan
            match e with
            | IRIf (c, a, b) -> Option.map2 (fun a b -> IRIf (c, a, b)) (go bound a) (go bound b)
            | IRMatch (s, cases) ->
                let bodies = cases |> List.map (fun c -> go (Set.union bound (patternBoundIds c.Pattern)) c.Body)
                if bodies |> List.forall Option.isSome then
                    Some (IRMatch (s, List.map2 (fun (c: IRMatchCase) (body: IRExpr option) -> { c with Body = body.Value }) cases bodies))
                else None
            | IRVar (id, _) when not calls && not (bound.Contains id) -> Some e
            | IRApp _ when isPlainCallArm e -> Some e
            | _ -> outline ty e
        let before = r.Made.Count
        let settled = go Set.empty choice
        // (an arm that cannot leaves the others where they are too)
        if settled.IsNone then r.Made.RemoveRange (before, r.Made.Count - before)
        settled
    let arms (choice: IRExpr) = returnedArms choice
    /// Does some arm bring an array of its own, so that the caller has something to own?
    let bringsArrays (choice: IRExpr) =
        arms choice |> List.exists (fun arm ->
            match arm with
            | IRVar (id, _) -> isLocal id && not (valueOf id |> Option.exists (fun v -> v.IsIRIndex || v.IsIRVar) && not (isViewOfOwn Set.empty arm))
            | IRIndex _ -> isViewOfOwn Set.empty arm
            | IRApp _ -> true
            | IRTupleProj _ | IRFieldAccess _ | IRParam _ -> not (isArray arm) || ownAll
            | _ -> true)
    let isChoice (e: IRExpr) = e.IsIRIf || e.IsIRMatch
    /// Arms that are neither names nor calls already.
    let needsArms (calls: bool) (choice: IRExpr) =
        // WALKER: spine -- the arms of the choice under its ifs and matches; default true = "an arm to settle"
        let rec bad (bound: Set<IRId>) (e: IRExpr) =
            StackGuard.check "returned choice" Blade.Ast.noSpan
            match e with
            | IRIf (_, a, b) -> bad bound a || bad bound b
            | IRMatch (_, cases) -> cases |> List.exists (fun c -> bad (Set.union bound (patternBoundIds c.Pattern)) c.Body)
            | IRVar (id, _) -> calls || bound.Contains id
            | IRApp _ -> not (isPlainCallArm e)
            | _ -> true
        bad Set.empty choice
    let forced (e: IRExpr) =
        match e with
        | IRGuard _ | IRChoice _ | IRFallback _ | IRSequence _ when forcedChoiceOwnsItsPool (IRCompute e) -> Some (IRCompute e)
        | _ -> None
    /// A choice of arrays: as it stands when its arms are ready, else with them settled.
    let choiceOfArrays (calls: bool) (e: IRExpr) : IRExpr =
        let calls = calls && not (arms e |> List.forall _.IsIRVar)
        if isLent e || not (bringsArrays e) || not (needsArms calls e) then e
        else settleArms calls e |> Option.defaultValue e
    /// `two(k)[1]`: the member off a name for what the call made, so that the array left
    /// behind is this body's to free (gap G981).
    let rec memberOfCall (e: IRExpr) : IRExpr =
        // WALKER: spine -- the selections down to the call selectsCall found; default = its name
        match e with
        | IRTupleProj (b, i, isFlat) -> IRTupleProj (memberOfCall b, i, isFlat)
        | IRFieldAccess (b, f) -> IRFieldAccess (memberOfCall b, f)
        | _ -> name e
    // WALKER: spine -- the selections down to a call; default false = "a member of no call", which stays as it is written
    let rec selectsCall (e: IRExpr) =
        match e with
        | IRTupleProj (b, _, _) | IRFieldAccess (b, _) -> selectsCall b
        | IRApp _ -> isCarrier e
        | _ -> false
    /// One array of the return. `whole`: the return itself, whose own forms (a row, a
    /// computation, a call) the body's return emits as they are.
    /// Any other value stays as it is, and the proofs judge it as written.
    let array (whole: bool) (e: IRExpr) : IRExpr =
        match e with
        | _ when (forced e).IsSome -> (forced e).Value
        | IRVar (id, _) ->
            (match valueOf id with
             | Some v when (forced v).IsSome -> changed[id] <- (forced v).Value; e
             // the arms of a named choice are settled where it stands
             | Some v when isChoice v && isCopyable e ->
                 let settled = choiceOfArrays true v
                 if not (obj.ReferenceEquals (settled, v)) then changed[id] <- settled
                 e
             | _ when isCopyable e && (isViewOfOwn Set.empty e || (ownAll && isForeign Set.empty e)) && not (isLent e) -> copy e
             | _ -> e)
        | IRIndex _ when isCopyable e && isCopiedSlice e && not (isLent e) && (ownAll || (not whole && isViewOfOwn Set.empty e)) -> copy e
        | IRTupleProj _ | IRFieldAccess _ when selectsCall e && not (isLent e) -> memberOfCall e
        | IRTupleProj _ | IRFieldAccess _ when ownAll && isCopyable e && isForeign Set.empty e && not (isLent e) -> copy e
        | IRIf _ | IRMatch _ when isCopyable e -> choiceOfArrays false e
        // a map in an arm that became a body of its own
        | IRApplyCombinator _ | IRComposeApply _ when ownAll && whole -> IRCompute e
        | _ -> e
    /// A tuple or a struct of the return.
    // WALKER: rule -- one tuple or struct of the return; default = the value as it is, safe because the proofs then judge it as written
    let rec carrier (whole: bool) (e: IRExpr) : IRExpr =
        StackGuard.check "returned carrier" Blade.Ast.noSpan
        let members (e: IRExpr) =
            match literalOfMembers e with
            | IRTuple _ | IRStructLit _ as literal when ownAll && isForeign Set.empty e -> carrier false literal
            | literal -> literal
        match e with
        | IRTuple es -> IRTuple (es |> List.map part)
        | IRStructLit (n, fs) -> IRStructLit (n, fs |> List.map (fun (f, e) -> (f, part e)))
        | IRIf _ | IRMatch _ when not (isLent e) ->
            (match (if needsArms true e then settleArms true e else Some e) with
             | Some choice -> members (name choice)
             | None -> e)
        | IRApp _ when not whole -> members (name e)
        | IRVar (id, _) ->
            (match valueOf id with
             | Some v when isChoice v && not (isLent v) ->
                 (match (if needsArms true v then settleArms true v else Some v) with
                  | Some choice ->
                      if not (obj.ReferenceEquals (choice, v)) then changed[id] <- choice
                      literalOfMembers e
                  | None -> e)
             | Some (IRApp _) when not whole -> literalOfMembers e
             | _ when ownAll && not (isLent e) -> members e
             | _ -> e)
        | _ -> e
    and part (e: IRExpr) : IRExpr =
        if isArray e then array false e
        elif isCarrier e then carrier false e
        else e
    // the parts of a literal move into lets ahead of the ones written before them
    let ordered = not (retExpr.IsIRTuple || retExpr.IsIRStructLit) || not (exprMayWrite retExpr)
    let ret =
        if not ordered then retExpr
        elif isArray retExpr then array true retExpr
        elif isCarrier retExpr then carrier true retExpr
        else retExpr
    if added.Count = 0 && changed.Count = 0 && ret = retExpr then None
    else
        let lets = lets |> List.map (fun (id, v) -> match changed.TryGetValue id with | true, v' -> (id, v') | _ -> (id, v))
        let all = lets @ List.ofSeq added
        Some { f with Body = Blade.IRLift.wrapLets (all |> List.map (fun (id, v) -> (id, inferExprType v, v))) ret }

/// THE ARMS OF A CHOICE THAT IS NOT RETURNED (`let w = if k > 0 then { let t = f(a); t }
/// else a`, gap G1107). Whoever holds the choice frees what its calls made and compares
/// what it only names (CodeGenExprSupport.handingBackParts). An arm that is a block
/// ending in an array of its own, or a row or a member read off a call, is neither a name
/// nor a call: it becomes a function's, whose result has an owner. An arm that cannot
/// stays as it is (a leak).
let private settleHeldArms (r: Returns) (f: IRFuncDef) : IRFuncDef =
    // WALKER: spine -- a block to its value; default false = "a value of another kind", left where it stands
    let rec bringsOwn (inside: Set<IRId>) (e: IRExpr) =
        match e with
        | IRLet (id, _, rest) -> bringsOwn (inside.Add id) rest
        | IRVar (id, _) -> inside.Contains id
        | IRIndex (b, _, _) | IRTupleProj (b, _, _) | IRFieldAccess (b, _) -> bringsOwn inside b
        | IRApp (g, _, _) -> not g.IsIRObjectFor
        | IRIf (_, a, b) -> bringsOwn inside a || bringsOwn inside b
        | IRMatch (_, cases) -> cases |> List.exists (fun c -> bringsOwn inside c.Body)
        | IRArrayLit _ | IRCompute _ -> true
        | _ -> false
    let holdable (e: IRExpr) =
        match inferExprType e with
        | ArrayElem at as ty -> not at.IsVirtual && namesNoStorage false at.ElemType && (isPlainDensePool ty || isFreeableSparseArrayType at || isTwoLevelRagged at)
        | _ -> false
    let toSettle (e: IRExpr) =
        match e with
        | IRLet _ | IRIndex _ | IRTupleProj _ | IRFieldAccess _ -> bringsOwn Set.empty e
        | _ -> false
    // WALKER: spine -- a name, a row or a member down to its root; default false = "no name a pattern binds"
    let rec isPatternName (bound: Set<IRId>) (e: IRExpr) =
        match e with
        | IRVar (id, _) -> bound.Contains id
        | IRIndex (b, _, _) | IRTupleProj (b, _, _) | IRFieldAccess (b, _) -> isPatternName bound b
        | _ -> false
    // WALKER: spine -- the arms of a choice under its ifs and matches; default = one arm
    let rec armsToSettle (e: IRExpr) =
        match e with
        | IRIf (_, a, b) -> armsToSettle a || armsToSettle b
        | IRMatch (_, cases) -> cases |> List.exists (fun c -> armsToSettle c.Body)
        | e -> toSettle e
    // A name a pattern binds cannot be compared where the match has ended: beside an arm
    // that makes an array it is a call of a copy.
    // WALKER: spine -- the arms of a choice; default false = "makes no array of its own"
    let rec makes (e: IRExpr) =
        match e with
        | IRIf (_, a, b) -> makes a || makes b
        | IRMatch (_, cases) -> cases |> List.exists (fun c -> makes c.Body)
        | IRApp _ -> true
        | e -> toSettle e
    // WALKER: spine -- the same arms with what their patterns bind; default = a name bound there, or not
    let rec namesOfPatterns (bound: Set<IRId>) (e: IRExpr) =
        match e with
        | IRIf (_, a, b) -> namesOfPatterns bound a || namesOfPatterns bound b
        | IRMatch (_, cases) -> cases |> List.exists (fun c -> namesOfPatterns (Set.union bound (patternBoundIds c.Pattern)) c.Body)
        | e -> isPatternName bound e
    let armsToSettle (e: IRExpr) = armsToSettle e || (makes e && namesOfPatterns Set.empty e)
    if not (f.Body |> existsIRExpr (fun e -> (e.IsIRIf || e.IsIRMatch) && holdable e && armsToSettle e)) then f
    else
        // every let of the body, those of its blocks and arms among them
        let lets = allSubExprsWithExtents f.Body |> List.choose (function IRLet (id, v, _) -> Some (id, v) | _ -> None) |> List.distinctBy fst
        let locals =
            lazy (f.Params |> List.map _.VarId |> List.append (f.Captures |> List.map _.Id)
                  |> Set.ofList |> Set.union (boundIn f.Body))
        let isLent (e: IRExpr) =
            not r.Lent.IsEmpty && namesOf e |> Map.exists (fun id _ -> mayBeLentWith r.Lent (fun _ -> false) lets id)
        let settle (choice: IRExpr) =
            let ty = inferExprType choice
            let brings = makes choice
            // WALKER: spine -- the same arms, each settled where it can be; default = the arm as written
            let rec go (bound: Set<IRId>) (e: IRExpr) =
                match e with
                | IRIf (c, a, b) -> IRIf (c, go bound a, go bound b)
                | IRMatch (s, cases) -> IRMatch (s, cases |> List.map (fun c -> { c with Body = go (Set.union bound (patternBoundIds c.Pattern)) c.Body }))
                | e when toSettle e || (brings && isPatternName bound e) -> outlineArm r f lets locals isLent ty e |> Option.defaultValue e
                | e -> e
            go Set.empty choice
        { f with Body = f.Body |> mapIRExpr (fun e -> if (e.IsIRIf || e.IsIRMatch) && holdable e && armsToSettle e then settle e else e) }

/// The module with what each function returns in the forms the proofs of the caller's
/// ownership read; and the waiting maps of the module such a return computes
/// (EmissionFacts.ComputedModuleMaps).
let placeReturns (freshId: unit -> IRId) (modul: IRModule) : IRModule * Set<IRId> =
    let returns =
        { FreshId = freshId; Lent = Blade.Lowering.lentParamIds modul
          Waiting = Blade.IRLift.computeDeferredIds modul.Bindings |> Set.ofSeq
          Made = ResizeArray<IRFuncDef>(); Copies = HashSet<IRId>() }
    let (placed, maps) = placeReturnedCarriers freshId returns.Copies modul
    let holdsArray (f: IRFuncDef) =
        match stripUnits f.RetType with
        | ArrayElem _ -> true
        | IRTTuple _ | IRTNamed _ as ty -> not (namesNoStorage false ty)
        | _ -> false
    let rewrite (ownAll: bool) (f: IRFuncDef) =
        if not (holdsArray f) || f.IsCudaKernel || f.IsMpiParallel then f
        else rewriteReturn returns ownAll f |> Option.defaultValue f
    let held (f: IRFuncDef) = if f.IsCudaKernel || f.IsMpiParallel then f else settleHeldArms returns f
    let functions = placed.Functions |> List.map (rewrite false >> held)
    // the arms, made while the functions before them were rewritten; they call each other never, so any order serves
    let rec settle (made: IRFuncDef list) (maps: Set<IRId>) =
        if made.Length = returns.Made.Count then (List.rev made, maps)
        else
            let arm = returns.Made[made.Length]
            let (alone, more) = placeReturnedCarriers freshId returns.Copies { modul with Functions = [ arm ] }
            settle (held (rewrite true alone.Functions.Head) :: made) (Set.union maps more)
    let (arms, maps) = settle [] maps
    let result =
        if arms.IsEmpty && returns.Copies.Count = 0 && List.forall2 (fun (a: IRFuncDef) (b: IRFuncDef) -> obj.ReferenceEquals (a, b)) placed.Functions functions then placed
        else
            { placed with
                Functions = arms @ functions
                MutableArrayLets = Set.union placed.MutableArrayLets (Set.ofSeq returns.Copies) }
    (result, maps)
