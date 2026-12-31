// Where a small array of fixed shape lives: the decision, made on the IR and read by both compiled lanes.
module Blade.OptimizeSmallStorage

open Blade.Types
open Blade.Ast
open Blade.IR
open Blade.OptimizeAnalysis
open Blade.OptimizeEscape

// ===========================================================================
// SMALL ARRAYS IN THE FRAME (BLADE_STACK_CELLS, plan rules `stack-cells v2` and `stack-cells-llvm v2`; card RV8,
// gap G685, decision G685 design).
//
// An array of at most `maxCells` cells that dies with its block needs no heap block. This file answers one
// question of the IR, for each let: does everything the let's value makes die with the let's scope, under one name
// and unmoved? Yes when
//   * nothing that may hold the array outlives the scope (OptimizeEscape: a result, a member, a stored value, a
//     closure, a call that keeps or hands back its argument);
//   * no name that may stand for it is given another array, anywhere: cells of a frame cannot be freed or moved.
// Anything the rule does not know answers no, with the reason.
//
// THE ANSWER IS NOT ENOUGH BY ITSELF. Copy elision rested on such a rule alone and was wrong (gap G1319). Who frees
// an array is decided in each lane by the emitter (allocation frames, owned moves, scratch reuse, early releases,
// `frame_pools`). So the lane takes an array into the frame only when BOTH say so: this file, and the emitter by
// having written the array's plain free in the array's own block. An array whose free is not there, for whatever
// reason, stays on the heap. The lanes' halves are CodeGenSmallStorage.settleCpp and settleLlvm.
//
// The size, the kind of the cells and the budget of a body are asked here too, of the lengths the lane allocates
// with (a declared length does not prove how many cells an array has).
// ===========================================================================

/// The largest array kept in the frame, in cells.
let maxCells = 64L
/// What the small arrays of one body may take of its frame, in bytes.
let maxBodyBytes = 8192L

/// BLADE_STACK_CELLS=0|off keeps every small array on the heap. Read per call.
let stackCellsEnabled () = Blade.OptimizeGates.gateOn Blade.Knobs.stackCells

/// Ok, or why the array stays on the heap.
type Verdict = Result<unit, string>

let allows (v: Verdict) : bool = match v with Ok () -> true | Error _ -> false

/// The decisions of one module. They are made when first asked for.
type SmallStorage =
    { /// The array the let names, or those of the tuple or struct it names.
      OfLet: IRId -> Verdict
      /// The arrays the let's value makes on the way, which have no name in the program. Asked of a callable: those
      /// of its whole body.
      OfTemporaries: IRId -> Verdict
      /// A scope as a lane writes it: with the lets that lane adds when it names the parts of a statement, and with
      /// the lets of a nested block moved out of it. `self`: the callable whose body it belongs to. The lets of such
      /// a scope are judged in it.
      NoteScope: IRId option -> (IRId * IRExpr) list -> IRExpr -> unit
      /// Is there a let of this id in the program, or in a scope that a lane noted?
      IsLet: IRId -> bool
      /// Is the name given another array anywhere?
      Moved: IRId -> bool
      /// Is this callable on a cycle of calls, or reached from one?
      Recursive: IRId -> bool }

let recursionReason = "a recursion reaches this function, and its frames stay small"

/// The nodes on a cycle of `edges`, and everything a cycle reaches.
let reachedByRecursion (edges: System.Collections.Generic.Dictionary<'k, System.Collections.Generic.HashSet<'k>>) : System.Collections.Generic.HashSet<'k> =
    let reach (start: 'k) =
        let seen = System.Collections.Generic.HashSet<'k>()
        let pending = System.Collections.Generic.Stack<'k>()
        let enter (n: 'k) =
            match edges.TryGetValue n with
            | true, next -> for m in next do if seen.Add m then pending.Push m
            | _ -> ()
        enter start
        while pending.Count > 0 do enter (pending.Pop())
        seen
    let found = System.Collections.Generic.HashSet<'k>()
    for KeyValue(n, _) in edges do
        if not (found.Contains n) then
            let r = reach n
            if r.Contains n then
                found.Add n |> ignore
                found.UnionWith r
    found


/// `makesResult` and `copiesInPlace` are the lane's own facts: every array this call returns is the caller's; this
/// whole assignment copies the cells and moves no pointer.
let decideSmallStorage (makesResult: IRExpr -> bool) (copiesInPlace: IRExpr -> IRExpr -> bool) (modul: IRModule) : SmallStorage =
    let functions = modul.Functions |> List.distinctBy _.Id
    let known = System.Collections.Generic.HashSet<IRId>(functions |> List.map _.Id)
    let readings = functions |> List.map reading
    let recursive =
        lazy (
            let edges = System.Collections.Generic.Dictionary<IRId, System.Collections.Generic.HashSet<IRId>>()
            for r in readings do
                let calls = System.Collections.Generic.HashSet<IRId>(r.Reads.Value)
                calls.IntersectWith known
                edges[r.Callable.Id] <- calls
            reachedByRecursion edges)
    let retains = lazy (scheduleMayRetainIn [] modul)
    let keeps = System.Collections.Generic.Dictionary<IRExpr, bool>(HashIdentity.Reference)
    // the names bound to something else than a number, in the program and in a lane's own scopes (NoteScope)
    let names = namesOf functions (modul.Bindings |> List.map (fun b -> (b.Id, b.Value))) []
    let noStorage (e: IRExpr) = isNumber names e
    let facts : EscapeFacts =
        { Functions = readings
          IsCallable = known.Contains
          // (a lane that gives b the array itself, where a is not read again, asks about b too)
          IsCopy = modul.MutableArrayLets.Contains
          Names = names
          MakesResult = makesResult
          KeepsArguments =
            fun call ->
                match keeps.TryGetValue call with
                | true, k -> k
                | _ ->
                    let k = retains.Value Set.empty Set.empty call
                    keeps[call] <- k
                    k }
    // every let, with the scopes it stands in: the instances of one function share the ids of its lets
    let scopes = System.Collections.Generic.Dictionary<IRId, ResizeArray<struct (IRId * IRExpr * IRExpr)>>()
    // ... those of a lane's own scopes (NoteScope)
    let laneScopes = System.Collections.Generic.HashSet<IRId>()
    // the names given another array somewhere, or a member of whose value is
    let repointed = System.Collections.Generic.HashSet<IRId>()
    // WALKER: spine -- a stored member down to the name that holds it; default None = "no name", an element store, which moves no pointer of the name
    let rec carrierOf (target: IRExpr) =
        match target with
        | IRFieldAccess (b, _) | IRTupleProj (b, _, _) -> carrierOf b
        | IRVar (id, _) -> Some id
        | _ -> None
    let note (self: IRId) (e: IRExpr) =
        e |> iterIRExpr (function
            | IRLet (id, v, rest) ->
                (match scopes.TryGetValue id with
                 | true, at -> at.Add (struct (self, v, rest))
                 | _ -> scopes[id] <- ResizeArray [ struct (self, v, rest) ])
            | IRAssign (target, v) when not (noStorage v) && not (copiesInPlace target v) ->
                carrierOf target |> Option.iter (repointed.Add >> ignore)
            | _ -> ())
    for f in functions do
        for e in f.Body :: embeddedExtentExprs f.Body do note f.Id e
    for f in functions do
        // (what a body makes outside its lets dies with the call when the call returns no array)
        scopes[f.Id] <- ResizeArray [ struct (f.Id, f.Body, f.Body) ]
    for b in modul.Bindings do
        for payload in bindingPayload modul b do note b.Id payload
        scopes[b.Id] <- ResizeArray [ struct (b.Id, b.Value, b.Value) ]
    let ofScope (self: IRId) (id: IRId) (v: IRExpr) (scope: IRExpr) : Verdict =
        if noStorage v then Ok ()
        elif self = id then Error "it is, or may be part of, what the function returns or the program keeps"
        elif isFunctionTyped (try typeOf v with ex when not (Blade.Failure.mustSurface ex) -> IRTUnit) then Error "it belongs to a closure"
        elif repointed.Contains id then Error "the name is given another array"
        else
        match escapeOf facts self id scope with
        | Some how -> Error $"it may outlive its block: {how}"
        | None ->
            // a second name or a member's name that is given another array may free the one it had
            let (held, _) = heldBy facts self id scope
            let mutable moved = false
            scope |> iterIRExpr (function
                | IRLet (h, (IRVar _ | IRFieldAccess _ | IRTupleProj _), _) when held.Contains h && repointed.Contains h -> moved <- true
                | _ -> ())
            if moved then Error "a second name for it is given another array" else Ok ()
    let all (id: IRId) (judge: struct (IRId * IRExpr * IRExpr) -> Verdict) : Verdict =
        match scopes.TryGetValue id with
        | true, at ->
            at |> Seq.fold (fun known scope -> match known with Ok () -> judge scope | why -> why) (Ok ())
        | _ -> Error "its let is not one of the program's"
    let verdicts = System.Collections.Generic.Dictionary<IRId, Verdict>()
    let ofLet (id: IRId) : Verdict =
        match verdicts.TryGetValue id with
        | true, v -> v
        | _ ->
            let v = all id (fun (struct (self, value, scope)) -> ofScope self id value scope)
            verdicts[id] <- v
            v
    // A statement that gives an array to a name may give the one it just made. Otherwise what it makes goes with
    // its value, or dies in it.
    let ofTemporaries (id: IRId) : Verdict =
        all id (fun (struct (_, value, _)) ->
            let gives =
                value |> existsIRExpr (function
                    | IRAssign (target, v) -> not (noStorage v) && not (copiesInPlace target v)
                    | _ -> false)
            // (an array without a name that a call or a kernel stores has no name to be found by)
            let stored = lazy (facts.KeepsArguments value || value |> existsIRExpr (function IRApp _ as call -> facts.KeepsArguments call | _ -> false))
            if gives then Error "the statement gives an array to a name"
            elif stored.Value then Error "a call or a kernel may store what the statement makes"
            elif noStorage value then Ok ()
            else ofLet id)
    { OfLet = ofLet
      OfTemporaries = ofTemporaries
      NoteScope =
        fun self lets result ->
            let self = defaultArg self -1
            let known = names.Storage.Count
            addNames names [] lets
            if names.Storage.Count <> known then verdicts.Clear ()
            List.foldBack (fun (id, v) rest ->
                (if laneScopes.Add id then scopes[id] <- ResizeArray()
                 scopes[id].Add (struct (self, v, rest)))
                verdicts.Remove id |> ignore
                IRLet (id, v, rest)) lets result |> ignore
      IsLet = scopes.ContainsKey
      Moved = repointed.Contains
      Recursive = fun id -> recursive.Value.Contains id }
