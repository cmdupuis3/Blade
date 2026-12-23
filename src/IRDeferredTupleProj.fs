// A projection of a NAMED wholly-deferred tuple IS its member (formalism 10.2,
// "by substitution"; gap G326, borrow round lane x, found by lane o's program
// generator, seed 1 program 12). One IR normalization, run once by Lowering
// before the write and ordering judgments, so every lane (C++, LLVM, the
// interpreter) and the borrow rule read the use of `t[k]` as that use of the
// member.
module Blade.IRDeferredTupleProj

open Blade.Types
open Blade.IR
open Blade.IRLift

/// THE CLASS. `t[k]` (a structural projection, never a join tuple's flat leaf
/// index) where t names a top-level binding of the module that
/// IRLift.computeDeferredIds calls deferred and whose value is a tuple
/// (IRLift.deferredTupleMembersOf: through top-level aliases `let ta = t`,
/// `|> compute` wrappers, and nested projections `t[0][1]` of a tuple member
/// that is itself such a tuple), and whose k-th member is a NAMED binder of an
/// uncomputed array value (deferred, array-typed, not itself a tuple). The
/// projection is replaced by that binder: a fold over it fuses, a subscript
/// forces it under its own name, a call argument or a map operand reads it,
/// exactly as the member written there would -- same failure position, same
/// print set (R5, R6). A k-th member that is a NAMED deferred TUPLE is
/// replaced by its name too, and a let whose whole value is a projection has
/// its base canonicalized to the named tuple (K10 finding F3, below). Anything
/// else is left alone: a member written inline in
/// the tuple (an anonymous map), a value tuple's projection (a copy of a member
/// evaluated at construction), a projection of a block- or body-local tuple,
/// another module's tuple.
///
/// WHERE. Every top-level binding value and the body of every callable with NO
/// captures (a named function reads module bindings by name). A callable that
/// captures (a lambda, a kernel) reads t through its capture list, which the
/// type checker computed; rewriting its body would read a member it does not
/// capture, so its body is left as written (the C++ lane refuses such a capture
/// of a deferred tuple with a coded BL7004). A let whose WHOLE value is the
/// projection (`let v = t[1]`) is already the member's alias (IRLift's alias
/// classes, every lane's projection arm) and is left as written. Walks the
/// generic ExprShape children: types and the extents they carry, module side
/// tables and match patterns are not rewritten (none holds a projection of a
/// deferred tuple a lane evaluates).
// WALKER: spine -- follows nested structural projections `t[i][j]`; default delegates to IRLift.deferredTupleMembersOf (None = left as written), which follows a binder's value through aliases, tuples and projections
let rec private membersOfWith (dv: DeferredView) (e: IRExpr) : IRExpr list option =
    match e with
    | IRTupleProj (b, k, false) ->
        (match membersOfWith dv b with
         | Some ms when k >= 0 && k < ms.Length -> membersOfWith dv ms[k]
         | _ -> None)
    | _ -> deferredTupleMembersOf dv e

/// The NAMED deferred tuple a projection's base denotes, when the base is not
/// already that name: `t[0]` whose member 0 is the binder p, or a name q
/// bound to such a projection (`let q = t[0]`). K10 finding F3 (ledger G348):
/// a let whose whole value is a projection is the member's alias in every
/// lane only when its base NAMES the tuple (`let v = p[1]`); `let w =
/// t[0][1]` and `let v = q[1]` were BL9002 in the C++ lane (the LLVM lane
/// evaluated w at its binding and printed it). Their base is canonicalized to
/// the name (`p[1]`), so they are that alias. None when the base already
/// names the tuple, or the member is not a named deferred tuple.
// WALKER: spine -- follows a projection's base through projections and projection-valued names to the named tuple it denotes; default None = "the base is as written", safe because the projection is then left exactly as before
let rec private namedTupleBase (dv: DeferredView) (seen: Set<IRId>) (b: IRExpr) : IRExpr option =
    match b with
    | IRTupleProj (inner, k, false) ->
        (match membersOfWith dv inner with
         | Some ms when k >= 0 && k < ms.Length ->
             (match ms[k] with
              | IRVar (m, _) as mv when (deferredTupleMembersOf dv mv).IsSome && not (seen.Contains m) ->
                  Some (namedTupleBase dv (seen.Add m) mv |> Option.defaultValue mv)
              | _ -> None)
         | _ -> None)
    | IRVar (id, _) when dv.IsDeferred id && not (seen.Contains id) ->
        (match dv.ValueOf id with
         | Some (IRTupleProj (_, _, false) as v) -> namedTupleBase dv (seen.Add id) v
         | _ -> None)
    | _ -> None

/// A let's whole value that is a structural projection: when the projected
/// member is itself a NAMED deferred tuple (`let q = t[0]`, member p), the
/// value is that name -- q is p's alias, as `let q = p` is (the interpreter
/// could not build `(q, 1.0)` from the projection: "an array component holds
/// no array value"); otherwise its base canonicalized to the named tuple
/// (namedTupleBase); the same value when neither applies.
let private canonicalProjection (dv: DeferredView) (v: IRExpr) : IRExpr =
    let namedTupleMember (b: IRExpr) (k: int) : IRExpr option =
        match membersOfWith dv b with
        | Some ms when k >= 0 && k < ms.Length ->
            (match ms[k] with
             | IRVar _ as mv when (deferredTupleMembersOf dv mv).IsSome -> Some mv
             | _ -> None)
        | _ -> None
    match v with
    | IRTupleProj (b, k, false) when (namedTupleMember b k).IsSome -> (namedTupleMember b k).Value
    | IRTupleProj (b, k, false) ->
        (match namedTupleBase dv Set.empty b with
         | Some nb -> IRTupleProj (nb, k, false)
         | None -> v)
    | _ -> v

let private rewriteWith (dv: DeferredView) (isMember: IRId -> bool) (value: IRExpr) : IRExpr =
    let membersOf = membersOfWith dv
    let mutable changed = false
    let rec f (e: IRExpr) : IRExpr voption =
        match e with
        // the whole value of a let: the member's alias already (its base
        // canonicalized to the named tuple, F3)
        | IRLet (id, (IRTupleProj _ as v), body) ->
            let v' = canonicalProjection dv v
            if not (obj.ReferenceEquals (v', v)) then changed <- true
            ValueSome (IRLet (id, v', rewriteTopDown f body))
        | IRTupleProj (b, k, false) ->
            (match membersOf b with
             | Some ms when k >= 0 && k < ms.Length ->
                 (match ms[k] with
                  | IRVar (src, _) as m when isMember src ->
                      changed <- true
                      ValueSome m
                  // a member that is itself a NAMED deferred tuple is that name
                  // (`(t[0], 1.0)` is `(p, 1.0)`, F3; it was BL9002 in C++)
                  | IRVar _ as m when (deferredTupleMembersOf dv m).IsSome ->
                      changed <- true
                      ValueSome m
                  | _ -> ValueNone)
             | _ -> ValueNone)
        | _ -> ValueNone
    let value' = rewriteTopDown f value
    if changed then value' else value

/// A BLOCK-LOCAL wholly-deferred tuple (`{ let tp = (bad, bad2); .. tp[0](0) .. }`
/// in a function body, a lambda, a kernel, a top-level block, or a block inside
/// one): a tuple whose every member NAMES a module's uncomputed array binder (or
/// a named deferred tuple) stays deferred (formalism 10.2, G58), so a
/// projection `tp[k]` in the let's own scope IS member k -- a subscript forces
/// it there, under its own name, and the member never projected is never
/// evaluated. A let whose whole value is such a projection (a destructured
/// member, `let (p, q) = tp`) is left as written (every lane's projection arm
/// binds it as a deferred record), and each read of the name in its scope is
/// the member itself (not when the name is assigned). The members are
/// written in the same body, so a capturing callable already captures them;
/// a projection in a NESTED callable (which captures tp itself) is left as
/// written. Decision-6 round, reviewer finding F2: the C++ lane read the
/// tuple's undeclared name (BL9002) where the LLVM lane and the interpreter ran.
let private rewriteLocalTuples (isMemberName: IRExpr -> bool) (value: IRExpr) : IRExpr =
    let mutable changed = false
    let assignedIn (id: IRId) (body: IRExpr) =
        existsIRExpr (fun x ->
            match x with
            | IRAssign (target, _) -> (collectVarRefsIR target).Contains id
            | _ -> false) body
    let rec go (scope: Map<IRId, IRExpr list>) (aliases: Map<IRId, IRExpr>) (e: IRExpr) : IRExpr =
        rewriteTopDown (fun x ->
            match x with
            | IRLet (tid, (IRTuple elems as tv), body) when not elems.IsEmpty && List.forall isMemberName elems ->
                ValueSome (IRLet (tid, tv, go (Map.add tid elems scope) aliases body))
            // a let whose WHOLE value is the projection (a destructured member,
            // `let (p, q) = tp`) stays as written -- every lane's projection arm
            // binds it as a deferred record, evaluating nothing -- and each READ
            // of the name in its scope is the member itself, so a use of p is a
            // use of the module map it names (placed or refused like one, never
            // forced where no use runs); not when the name is assigned
            | IRLet (id, (IRTupleProj (IRVar (tid, _), k, false) as v), body) when scope.ContainsKey tid ->
                let ms = scope[tid]
                let aliases' =
                    if k >= 0 && k < ms.Length && not (assignedIn id body) then Map.add id ms[k] aliases
                    else aliases
                ValueSome (IRLet (id, v, go scope aliases' body))
            | IRVar (aid, _) when aliases.ContainsKey aid ->
                changed <- true
                ValueSome aliases[aid]
            | IRTupleProj (IRVar (tid, _), k, false) ->
                (match Map.tryFind tid scope with
                 | Some ms when k >= 0 && k < ms.Length ->
                     changed <- true
                     ValueSome ms[k]
                 | _ -> ValueNone)
            | _ -> ValueNone) e
    let value' = go Map.empty Map.empty value
    if changed then value' else value

/// One module: its top-level deferred table, then the rewrite of its binding
/// values and capture-free callable bodies (and, in every body, the
/// projections of a block-local wholly-deferred tuple).
let substituteModule (m: IRModule) : IRModule =
    let deferredIds = computeDeferredIds m.Bindings
    let valueOf = m.Bindings |> List.map (fun b -> (b.Id, b.Value)) |> Map.ofList
    let typeOfBinder = m.Bindings |> List.map (fun b -> (b.Id, b.Type)) |> Map.ofList
    let hasTuple =
        m.Bindings |> List.exists (fun b ->
            deferredIds.Contains b.Id && (match b.Value with IRTuple _ -> true | _ -> false))
    let localTupleLet (e: IRExpr) =
        existsIRExpr (fun x ->
            match x with
            | IRLet (_, IRTuple (IRVar (src, _) :: _), _) -> deferredIds.Contains src
            | _ -> false) e
    let hasLocalTuple =
        not deferredIds.IsEmpty
        && (m.Bindings |> List.exists (fun b -> localTupleLet b.Value)
            || m.Functions |> List.exists (fun f -> localTupleLet f.Body))
    if not hasTuple && not hasLocalTuple then m else
    let dv : DeferredView =
        { IsDeferred = deferredIds.Contains
          ValueOf = (fun id -> Map.tryFind id valueOf)
          TypeOfExpr = typeOf }
    // a NAMED uncomputed array binder that is not itself a tuple
    let isMember (src: IRId) =
        deferredIds.Contains src
        && (match Map.tryFind src typeOfBinder with
            | Some ty -> (match stripUnits ty with ArrayElem _ -> true | _ -> false)
            | None -> false)
        && (deferredTupleMembersOf dv (IRVar (src, IRTUnit))).IsNone
    let isMemberName (e: IRExpr) =
        match e with
        | IRVar (src, _) -> isMember src || (deferredTupleMembersOf dv e).IsSome
        | _ -> false
    let local (e: IRExpr) = if hasLocalTuple then rewriteLocalTuples isMemberName e else e
    let bindings =
        m.Bindings |> List.map (fun b ->
            match b.Value with
            | IRTupleProj _ ->
                let v' = canonicalProjection dv b.Value
                if obj.ReferenceEquals (v', b.Value) then b else { b with Value = v' }
            | v ->
                let v' = rewriteWith dv isMember (local v)
                if obj.ReferenceEquals (v', v) then b else { b with Value = v' })
    let functions =
        m.Functions |> List.map (fun f ->
            let body0 = local f.Body
            let body' = if not f.Captures.IsEmpty then body0 else rewriteWith dv isMember body0
            if obj.ReferenceEquals (body', f.Body) then f else { f with Body = body' })
    { m with Bindings = bindings; Functions = functions }

/// The whole program, module by module (a tuple is judged by its own module's
/// table; another module's tuple is left alone).
let substituteModules (modules: IRModule list) : IRModule list =
    modules |> List.map substituteModule
