// The escape rule: may anything still name an array's cells when the scope of its let is over?
module Blade.OptimizeEscape

open Blade.Types
open Blade.Ast
open Blade.IR
open Blade.OptimizeAnalysis

// ===========================================================================
// Two passes ask it: copy elision (OptimizeCopyElision, opt-in) and the storage of small arrays
// (OptimizeSmallStorage). The first version of it was wrong four times in one day (gap G1319: a closure, a partial
// application, a call that hands its argument back, a loop object of the module), so neither pass may rest on it
// alone: copy elision is off by default, and an array goes into the frame only where the emitter frees it too.
//
// `heldBy` closes over the ids that may hold the array b: b, a let of a view or a waiting map of one, a callable
// that reads one. `escapes` asks whether any of those is left where the scope's end does not end it: the result, a
// member of a tuple, an array or a struct, an assigned value, a function value (a closure, a partial application),
// a call whose result may keep an argument, or a statement that runs something that stores what it is given
// (KeepsArguments). Else the kernel of a loop or a fold and the callee of a call run there and keep nothing. Whatever
// it does not know holds what it names.
// ===========================================================================

/// A callable and every id its body and the lengths in its types read, found once.
type Reading = { Callable: IRCallable; Reads: System.Lazy<System.Collections.Generic.HashSet<IRId>> }

let reading (c: IRCallable) : Reading =
    { Callable = c
      Reads =
        lazy (
            let ids = System.Collections.Generic.HashSet<IRId>()
            for cap in c.Captures do ids.Add cap.Id |> ignore
            for e in c.Body :: embeddedExtentExprs c.Body do
                iterIRExpr (function IRVar (id, _) -> ids.Add id |> ignore | _ -> ()) e
            ids) }

/// What the names of a program are bound to, as far as "is it a number?" asks.
type Names =
    { /// The values of each let (the instances of one function share the ids of its lets).
      Values: System.Collections.Generic.Dictionary<IRId, ResizeArray<IRExpr>>
      /// The lets whose value is no number, whatever type a use of them has.
      Storage: System.Collections.Generic.HashSet<IRId>
      /// The callables whose body ends in no number, whatever type a call of them has.
      Results: System.Collections.Generic.HashSet<IRId>
      /// What isNumber said of a member or a field read off a name (`t[0]`), so that a chain of tuples is walked once.
      Known: System.Collections.Generic.Dictionary<IRExpr, bool> }

/// Is this value a number, or numbers, and so nothing that holds storage?
///
/// THE RULE IS A LIST, AND EVERY OTHER KIND OF NODE HOLDS STORAGE, whatever its type says, a kind added later too. The
/// type of a node is not enough: `f <$> x`, `m >>= f`, a range, a guard, a choice or a fallback over one of them, a
/// mask, a transpose or an `ungroup` over an array that has such a type: each has the type of ONE CELL of what it is
/// (guard-combinators/463: an array that a function returned was taken for a number); a grouping, and a field or a
/// member that cannot be looked up, have the type of nothing at all.
///   * literals, sizes and ranks, a random draw by address, membership: a number by definition;
///   * arithmetic, comparisons, casts and tuples, `pure` and `compute`: when every operand is one;
///   * a cell: of a value that has an array's type, all axes subscripted (so the type is a cell's);
///   * a fold: `prodsum` always; a fold of a waiting map gives one accumulator a leaf, of its seed's kind; `reduce` of a
///     value that has an array's type, or of a range of one axis;
///   * a call: its result type, which the checker gave, when the body of a callee we know ends in a number (one we do not
///     know is a function value, whose C++ type has the result's type in it);
///   * a name: its type, when what it is bound to is a number; a member or a field, of what it is read off;
///   * a block, an `if`, a `match`: when every value it may have is one.
// WALKER: whitelist -- forms whose own type is their value's; default false = "it may hold storage", which declines
let rec private isNumberOf (names: Names) (asked: Set<IRId>) (e: IRExpr) : bool =
    StackGuard.check "a number of a scope" Blade.Ast.noSpan
    let number = isNumberOf names asked
    let typed (test: IRType -> bool) (x: IRExpr) =
        try test (stripUnits (typeOf x)) with ex when not (Blade.Failure.mustSurface ex) -> false
    let byType = typed (fun t -> not t.IsIRTUnit && holdsNoStorage t)
    let isArray = typed (function ArrayElem _ -> true | _ -> false)
    // the values a name may stand for. None where a name is met again (`let t = a; a = b; b = t` leads back to a): the
    // rule does not follow a circle, and the callers take that for "it may hold storage"
    // WALKER: spine -- a name to its values, a block to its last value; default Some [ x ] = "itself", which the callers judge by its kind
    let rec boundTo (seen: System.Collections.Generic.HashSet<IRId>) (x: IRExpr) : IRExpr list option =
        StackGuard.check "the values of a name" Blade.Ast.noSpan
        match x with
        | IRVar (id, _) when not (seen.Add id) -> None
        | IRVar (id, _) ->
            (match names.Values.TryGetValue id with
             | true, vs ->
                let all = vs |> List.ofSeq |> List.map (boundTo seen)
                if all |> List.forall Option.isSome then Some (all |> List.collect Option.get) else None
             | _ -> Some [ x ])
        | IRLet (_, _, body) -> boundTo seen body
        | _ -> Some [ x ]
    // a member or a field of such a value. `asked`: the names whose members are being asked about: one that is reached
    // again (`a = (a[0] + 1.0, a[1])`) is no number to the rule
    let part (of': IRExpr) (pick: (IRExpr -> bool) -> IRExpr -> IRExpr option) =
        match names.Known.TryGetValue e with
        | true, known -> known
        | _ ->
            let seen = System.Collections.Generic.HashSet<IRId>()
            let values = boundTo seen of'
            let answer =
                byType e && not (seen.Overlaps asked)
                && (let number = isNumberOf names (Set.union asked (Set.ofSeq seen))
                    values |> Option.exists (List.forall (fun v ->
                        match v with
                        | IRTuple _ | IRStructLit _ -> (match pick number v with Some m -> number m | None -> false)
                        // (read off a value whose own type says what it holds)
                        | IRVar _ | IRParam _ | IRApp _ | IRIndex _ | IRTupleProj _ | IRFieldAccess _ -> true
                        | _ -> number v)))
            names.Known[e] <- answer
            answer
    match e with
    | IRLit _ -> true
    | IRParam _ | IRArity _ | IRNth | IRRank _ | IRExtent _ | IRHaloUnhash _ | IRRandAt _ | IRContains _ | IRProdSum _ -> byType e
    | IRVar (id, _) -> not (names.Storage.Contains id) && byType e
    | IRApp ((IRVar _ as f), _, ret) ->
        holdsNoStorage ret && boundTo (System.Collections.Generic.HashSet()) f |> Option.exists (List.forall (function IRVar (g, _) -> not (names.Results.Contains g) | _ -> true))
    // (a function value read off something)
    | IRApp ((IRFieldAccess _ | IRTupleProj _ | IRIndex _ | IRApp _), _, ret) -> holdsNoStorage ret
    | IRBinOp (_, _, a, b, _) | IRComplex (a, b) -> number a && number b
    | IRUnaryOp (_, a) | IRCompute a | IRPure a -> number a
    | IRFma (a, b, c) -> number a && number b && number c
    | IRTuple es -> List.forall number es
    | IRIndex (array, _, _) -> isArray array && byType e
    | IRTupleProj (of', i, flat) ->
        part of' (fun number -> function
            | IRTuple es when not flat || es |> List.forall (typed (fun t -> not t.IsIRTTuple)) -> List.tryItem i es
            | v when number v -> Some v
            | _ -> None)
    | IRFieldAccess (of', field) ->
        part of' (fun _ -> function IRStructLit (_, fields) -> fields |> List.tryPick (fun (f, v) -> if f = field then Some v else None) | _ -> None)
    | IRReduce (IRRange ([ _ ], _), _, _) -> byType e
    | IRReduce (array, _, _) -> isArray array && byType e
    | IRReduceCompute (_, _, seed) -> number seed && byType e
    // (the seed of a fold that was given none: of the accumulator's type, which the checker gave)
    | IRUnseededSeed (_, ty, _) -> holdsNoStorage ty
    | IRNonEmptySeed seed -> number seed
    | IRLet (_, _, body) -> number body
    | IRIf (_, a, b) -> number a && number b
    | IRMatch (_, cases) -> not cases.IsEmpty && cases |> List.forall (fun c -> number c.Body)
    // a statement, which is no value
    | IRAssign _ | IRForRange _ | IRBeginPoolScope _ | IRReleasePools _ | IRConstraintCheck _ | IRBreakIf _ | IRReplayRow _ -> true
    | _ -> false

let isNumber (names: Names) (e: IRExpr) : bool = isNumberOf names Set.empty e

/// The names of these bodies and lets. `add` more of them, and the answers follow (a set that only grows).
let addNames (names: Names) (callables: (IRId * IRExpr) list) (lets: (IRId * IRExpr) seq) : unit =
    let found = ResizeArray<struct (IRId * IRExpr)>()
    for (id, v) in lets do
        found.Add (struct (id, v))
        match names.Values.TryGetValue id with
        | true, vs -> if not (vs |> Seq.exists (fun w -> obj.ReferenceEquals (w, v))) then vs.Add v
        | _ -> names.Values[id] <- ResizeArray [ v ]
    let mutable before = -1
    while names.Storage.Count + names.Results.Count > before do
        before <- names.Storage.Count + names.Results.Count
        names.Known.Clear ()
        for (id, body) in callables do
            if not (names.Results.Contains id) && not (isNumber names body) then names.Results.Add id |> ignore
        for (struct (id, v)) in found do
            if not (names.Storage.Contains id) && not (isNumber names v) then names.Storage.Add id |> ignore
    names.Known.Clear ()

/// ... of a program's callables, of the names bound to these other values, and of every let and assignment in them.
let namesOf (callables: IRCallable list) (bound: (IRId * IRExpr) list) (others: IRExpr list) : Names =
    let names = { Values = System.Collections.Generic.Dictionary(); Storage = System.Collections.Generic.HashSet(); Results = System.Collections.Generic.HashSet()
                  Known = System.Collections.Generic.Dictionary(HashIdentity.Reference) }
    let lets = ResizeArray<IRId * IRExpr>(bound)
    for root in (callables |> List.map _.Body) @ (bound |> List.map snd) @ others do
        root |> iterIRExpr (function
            | IRLet (id, v, _) -> lets.Add ((id, v))
            | IRAssign (IRVar (id, _), v) -> lets.Add ((id, v))
            | _ -> ())
    addNames names (callables |> List.map (fun c -> (c.Id, c.Body))) lets
    names

/// What the rule has to be told.
type EscapeFacts =
    { /// Every callable of the program.
      Functions: Reading list
      IsCallable: IRId -> bool
      /// May this let copy the array it names (IRModule.MutableArrayLets)? Whether it must: copyIsReal.
      IsCopy: IRId -> bool
      Names: Names
      /// Is every array this call returns, whole or as a member, proved to be the caller's own? `false` when unsure.
      /// (What the cells of such an array hold is this rule's question: ownArraysOnly.)
      MakesResult: IRExpr -> bool
      /// May running this leave a reference to an array it reads somewhere that outlives it? `true` when unsure.
      KeepsArguments: IRExpr -> bool }

let private arrayOfNumbers (e: IRExpr) =
    try (match stripUnits (typeOf e) with ArrayElem at -> not (isFunctionTyped (typeOf e)) && holdsNoStorage at.ElemType | _ -> false)
    with ex when not (Blade.Failure.mustSurface ex) -> false

// Can a value of this type name no storage beside its own arrays? Not where a function value or an array lies in a
// cell: the array of closures a call returns is new, and its closures still read the call's arguments.
// Yes only to arrays of plain cells and to tuples and structs of such; any other type can.
let private ownArraysOnly (e: IRExpr) =
    let rec only (seen: Set<string>) (t: IRType) =
        StackGuard.check "a type of a scope" Blade.Ast.noSpan
        match stripUnits t with
        | ArrayElem at -> holdsNoStorage at.ElemType
        | IRTTuple ts -> List.forall (only seen) ts
        | IRTNamed n when not (seen.Contains n) ->
            (match tryLookupStructFieldsByName n with
             | Some fields -> fields |> List.forall (snd >> only (seen.Add n))
             | None -> false)
        | t -> holdsNoStorage t
    try not (isFunctionTyped (typeOf e)) && only Set.empty (typeOf e) with ex when not (Blade.Failure.mustSurface ex) -> false

let private makesOwn (facts: EscapeFacts) (call: IRExpr) = facts.MakesResult call && ownArraysOnly call

let private mentions (held: System.Collections.Generic.HashSet<IRId>) (e: IRExpr) =
    e :: embeddedExtentExprs e |> List.exists (existsIRExpr (function IRVar (id, _) -> held.Contains id | _ -> false))

// WALKER: whitelist -- numbers and stored fresh arrays hold nothing (a call may hand back its argument); default = "holds what it names", which declines
let rec private holds (facts: EscapeFacts) (held: System.Collections.Generic.HashSet<IRId>) (e: IRExpr) : bool =
    StackGuard.check "value of a scope" Blade.Ast.noSpan
    match e with
    | IRVar (id, _) -> held.Contains id
    | IRLet (_, _, body) -> holds facts held body
    | _ when isNumber facts.Names e -> false
    | IRCompute inner when isDeferredForm inner && arrayOfNumbers e -> false
    | _ when not (isDeferredForm e) && arrayOfNumbers e && isFreshPoolFormWith (fun _ -> false) e -> false
    | IRApp _ when makesOwn facts e -> false
    | _ -> mentions held e

/// The values of a block's lets in order, and the block's last value. (A loop: a body may have thousands.)
let private statementsOf (block: IRExpr) : IRExpr list =
    let found = ResizeArray<IRExpr>()
    let mutable rest = block
    while rest.IsIRLet do
        match rest with
        | IRLet (_, v, body) ->
            found.Add v
            rest <- body
        | _ -> ()
    found.Add rest
    List.ofSeq found

/// Must `let b = a` copy, whatever a lane would like to leave out? Yes when the program could tell: after it a cell of
/// the one is written and the other is read later, and neither name is given another array. Else b may be the array a
/// itself (a lane leaves out a copy that nothing can see), and what becomes of b becomes of a.
let private copyIsReal (b: IRId) (a: IRId) (body: IRExpr) : bool =
    let statements = statementsOf body
    // WALKER: spine -- a stored cell down to the array's name; default None = "no name", no write that forces the copy
    let rec arrayOf (target: IRExpr) =
        match target with
        | IRIndex (array, _, _) -> arrayOf array
        | IRVar (id, _) -> Some id
        | _ -> None
    let assigns (test: IRExpr -> bool) (e: IRExpr) = e |> existsIRExpr (function IRAssign (target, _) -> test target | _ -> false)
    let writes (x: IRId) = assigns (fun target -> target.IsIRIndex && arrayOf target = Some x)
    // (named, and not only as the array that a store goes to)
    let reads (x: IRId) (e: IRExpr) =
        let mutable named = 0
        e |> iterIRExpr (function
            | IRVar (id, _) when id = x -> named <- named + 1
            | IRAssign (target, _) when arrayOf target = Some x -> named <- named - 1
            | _ -> ())
        named > 0
    let rec forced (rest: IRExpr list) =
        match rest with
        | s :: later -> (writes b s && List.exists (reads a) later) || (writes a s && List.exists (reads b) later) || forced later
        | [] -> false
    not (assigns (function IRVar (id, _) -> id = a || id = b | _ -> false) body) && forced statements

/// The ids that may hold `b` in its scope, and the bodies of the callables among them. `self`: the callable whose
/// body the scope is part of (it reads b by definition).
let heldBy (facts: EscapeFacts) (self: IRId) (b: IRId) (scope: IRExpr) =
    let held = System.Collections.Generic.HashSet<IRId>([ b ])
    let bodies = System.Collections.Generic.Dictionary<IRId, IRExpr>()
    let mutable before = 0
    while held.Count > before do
        before <- held.Count
        for r in facts.Functions do
            let f = r.Callable
            if f.Id <> self && not (held.Contains f.Id) && r.Reads.Value.Overlaps held then
                held.Add f.Id |> ignore
                bodies[f.Id] <- f.Body
        for e in scope :: List.ofSeq bodies.Values do
            iterIRExpr (function
                | IRLet (id, IRVar (a, _), body) when facts.IsCopy id && not (held.Contains id) && held.Contains a && copyIsReal id a body -> ()
                | IRLet (id, v, _) when holds facts held v -> held.Add id |> ignore
                | _ -> ()) e
    (held, List.ofSeq bodies.Values)

/// What holds `b` and may outlive its scope, in words; None = nothing does.
let escapeOf (facts: EscapeFacts) (self: IRId) (b: IRId) (scope: IRExpr) : string option =
    let (held, bodies) = heldBy facts self b scope
    let holds = holds facts held
    let first (parts: (unit -> string option) list) = parts |> List.tryPick (fun part -> part ())
    let says (test: bool) (why: string) () = if test then Some why else None
    // (the kernel of a loop or a fold; anything but a name is a value like any other)
    let rec kernel (e: IRExpr) : string option =
        StackGuard.check "a kernel of a scope" Blade.Ast.noSpan
        match e with
        | IRVar _ -> None
        | IRTuple ks -> List.tryPick kernel ks
        | IRReynolds (k, _) -> kernel k
        | _ -> left e
    // (every node is visited; the arms say where a held name is left behind)
    and left (e: IRExpr) : string option =
        StackGuard.check "escape of an array" Blade.Ast.noSpan
        let inside () = childrenOf e |> List.tryPick left
        let member' (es: IRExpr list) = first [ says (List.exists holds es) "a tuple, a struct or an array may keep it"; inside ]
        match e with
        | IRVar (id, ty) -> if held.Contains id && (isFunctionTyped ty || facts.IsCallable id) then Some "a function value may read it" else None
        | IRApplyCombinator info ->
            first [ (fun () -> match info.Loop with IRObjectFor o -> kernel o.Kernel | loop -> left loop)
                    (fun () -> kernel info.Kernel)
                    (fun () -> List.tryPick left info.Arrays) ]
        | IRReduce (array, k, init) -> first [ (fun () -> left array); (fun () -> kernel k); (fun () -> Option.bind left init) ]
        | IRReduceCompute (computation, k, init) -> first [ (fun () -> left computation); (fun () -> kernel k); (fun () -> left init) ]
        | IRApp (f, args, _) ->
            first [ says (mentions held e && not (isNumber facts.Names e || arrayOfNumbers e) && not (makesOwn facts e)) "a call's result may keep it"
                    says (mentions held e && facts.KeepsArguments e) "a call may store it"
                    (fun () -> match f with IRVar _ -> None | _ -> left f)
                    (fun () -> List.tryPick left args) ]
        | IRTuple es | IRArrayLit (es, _) -> member' es
        | IRTupleCons _ -> member' (childrenOf e)
        | IRStructLit (_, fields) -> member' (List.map snd fields)
        | IRAssign (_, v) -> first [ says (holds v) "another name is given it"; inside ]
        | _ -> inside ()
    // Does something that a statement runs store what it is given (memfree/078: a kernel that gives an array of the
    // program each row it gets)? Asked of the whole statement, so that no kind of node that runs a kernel, a comparison
    // or a predicate has to be known here.
    let rec stores (e: IRExpr) : string option =
        StackGuard.check "statements of a scope" Blade.Ast.noSpan
        match statementsOf e with
        | [ last ] -> if mentions held last && facts.KeepsArguments last then Some "a kernel or a call may store it" else None
        | several -> List.tryPick stores several
    // (what a kernel or a callee ends in is copied into a cell or an array, unless it is neither)
    first [ says (holds scope) "it may be what its block ends in"
            (fun () -> left scope)
            (fun () -> bodies |> List.tryPick (fun body -> first [ (fun () -> left body); says (holds body && not (isNumber facts.Names body || arrayOfNumbers body)) "a function that reads it may return it" ]))
            (fun () -> scope :: bodies |> List.tryPick stores) ]

/// May something that holds `b` outlive its scope?
let escapes (facts: EscapeFacts) (self: IRId) (b: IRId) (scope: IRExpr) : bool = (escapeOf facts self b scope).IsSome
