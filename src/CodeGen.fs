// Blade-DSL C++ Code Generation
// Transforms IR structures into C++ source code
// Generates complete, compilable C++ programs

module Blade.CodeGen

open Blade.IR
open Blade.IRLoopStructure
open Blade.IRStorage
open Blade.IRLift
open Blade.IRMono
open Blade.IRPrint
open Blade.IRValidate
open Blade.Types
open Blade.EmitCpp
open Blade.ReynoldsCore
open Blade.CodeGenState
open Blade.CodeGenExprSupport
open Blade.CodeGenExpr
open Blade.CodeGenLoopNest
open Blade.CodeGenCuda
open Blade.CodeGenFusion
open Blade.CodeGenBinding
open Blade.CodeGenSmallStorage

// Re-exports: the split moved these to CodeGenState/CodeGenLoopNest, but
// Build.fs, the interpreter, and the test suites address them as
// CodeGen.* -- keep that surface stable.
let isRaggedArrayType = CodeGenState.isRaggedArrayType
let isRaggedRowType = CodeGenState.isRaggedRowType
let isDepIdxArrayType = CodeGenState.isDepIdxArrayType
let isCompoundArrayType = CodeGenState.isCompoundArrayType
let isSparseArrayType = CodeGenState.isSparseArrayType
let arrayRank = CodeGenState.arrayRank
let inferExprType = CodeGenState.inferExprType
let memcheckEnabled = CodeGenState.memcheckEnabled
let foldLaneCount = CodeGenState.foldLaneCount
let ompThreadEmissionEnabled = CodeGenState.ompThreadEmissionEnabled
let setCudaEmitMode = CodeGenState.setCudaEmitMode
let setMpiEmitMode = CodeGenState.setMpiEmitMode
let setSplitTimingMode = CodeGenState.setSplitTimingMode
let setSplitTimingOnlyBinding = CodeGenState.setSplitTimingOnlyBinding
let setKeepUncalled = CodeGenState.setKeepUncalled
let setOmpTestMode = CodeGenState.setOmpTestMode
let takeUnhandledIRNodeDiagnostics = CodeGenState.takeUnhandledIRNodeDiagnostics
let takeCodegenRefusalDiagnostics = CodeGenState.takeCodegenRefusalDiagnostics
let canonicalKey = CodeGenLoopNest.canonicalKey
let exprToCppWithSubst = CodeGenLoopNest.exprToCppWithSubst
let runtimeHeaderNames = CodeGenLoopNest.runtimeHeaderNames
let runtimeHeaderText = CodeGenLoopNest.runtimeHeaderText
let deployRuntimeHeaders = CodeGenLoopNest.deployRuntimeHeaders
let compoundArrayNamesOf = CodeGenLoopNest.compoundArrayNamesOf
let genForLoopHeader = CodeGenLoopNest.genForLoopHeader
let genElementBindingNew = CodeGenLoopNest.genElementBindingNew
let compoundOutputSubscript = CodeGenLoopNest.compoundOutputSubscript
let genNestPragma = CodeGenLoopNest.genNestPragma
let peelRowPragma = CodeGenLoopNest.peelRowPragma

/// Re-spell a FLAT tuple local as the NESTED shape the function's declared C++
/// return type has, or hand back `flatName` unchanged when there is nothing to
/// reconcile.
///
/// Two conventions meet at a `return`, and only here do they have to agree on
/// one C++ TYPE rather than merely on which leaf is which:
///   - every fusion emitter builds ONE FLAT tuple (`std::make_tuple(t_0, t_1,
///     t_2)`) and registers its leaf names in ctx.TupleChildren;
///   - the function's C++ signature is `irTypeToCpp` of the IR type, which is
///     the LEFT-NESTED pair tree `<&!>`/`<&>` parse -- `std::tuple<std::tuple<
///     double, double>, double>` for three legs.
/// Inside a body that mismatch is invisible (a destructure resolves through
/// TupleChildren and never names the tuple); across the call boundary it is a
/// hard type error in the CALLEE -- returning a flat 3-tuple as a nested one.
/// Two legs are exempt because nested and flat coincide at width 2, which is
/// why this only ever showed up at three.
///
/// Rebuilding at the return keeps the FLAT convention everywhere the emitters
/// own (accumulators, TupleChildren, destructures) and pays the one nesting
/// exactly where the ABI demands it. The caller needs no change: its
/// destructure already navigates the nested declared type (TypeCheckIde's
/// tuplePatternLeaves paths and CodeGen's flatTupleProjection agree on it),
/// which is precisely why it was the RETURN that was wrong, not the read.
///
/// Applicability is deliberately narrow -- a registered flat-children entry
/// whose width equals the type's leaf count. A genuine nested `IRTuple` value
/// registers no children and renders nested already, so it falls through.
let private nestedTupleReturn (retTy: IRType) (flatName: string) (children: Map<string, string list>) : string =
    let isNested =
        match retTy with
        | IRTTuple ts -> ts |> List.exists (_.IsIRTTuple)
        | _ -> false
    match (if isNested then Map.tryFind flatName children else None) with
    | Some leaves when leaves.Length = (IR.flattenTupleLeaves retTy).Length ->
        // Consume leaf names left-to-right along the type's structure -- the
        // same order flattenTupleLeaves produces them in, so leaf i of the
        // emission lands at leaf i of the type by construction.
        let rec build (ty: IRType) (remaining: string list) : string * string list =
            match ty with
            | IRTTuple ts ->
                let (parts, rest) =
                    ts |> List.fold (fun (acc, rem) t ->
                        let (s, rem') = build t rem
                        (acc @ [s], rem')) ([], remaining)
                ($"""std::make_tuple({(parts |> String.concat ", ")})""", rest)
            | _ ->
                match remaining with
                | l :: rest -> (l, rest)
                | [] -> (flatName, [])   // width-checked above; unreachable
        fst (build retTy leaves)
    | _ -> flatName

/// The IRTGroupKeys type of a function-body `let gk = group_keys(...)`, which
/// picks the bucketing regime (positional / EnumIdx / dynamic).
///
/// A module binding carries that type in its record; a body let is a bare
/// (id, value) pair and the IRGroupKeys node itself carries nothing, so the
/// regime has to come from somewhere else. It comes from the USES: every legal
/// mention of a grouping is the bare `gk` name (BL3017 refuses every
/// indirection), and Lowering stamps those IRVar references with the type the
/// typechecker inferred from the key array's element type -- the same
/// inference, in the same module env, that a module-scope spelling gets.
///
/// Reading it back matters for correctness, not speed: dynamic discovery
/// answers a DIFFERENT question than positional bucketing (buckets in
/// first-occurrence order over the observed keys, versus bucket = key value
/// over the declared Idx<N>, empty groups included), so guessing dynamic would
/// make `group_bucket`/`extents` inside a function disagree with the identical
/// source text outside it. `None` (no typed use, or an unresolved extent) keeps
/// the dynamic form, which is what every un-annotated key array gets anyway.
let private groupKeysTypeInScope (id: IRId) (scope: IRExpr list) : IRType option =
    let rec scan (e: IRExpr) : IRType option =
        match e with
        | IRVar (vid, (IRTGroupKeys _ as ty)) when vid = id -> Some ty
        | ExprShape (children, _) -> children |> List.tryPick scan
    scope |> List.tryPick scan

/// Function-body emission proper: the per-let statement fold plus the return-arm
/// dispatch, over an already-unrolled let chain. Split out of genFuncBody so the
/// deterministic-deallocation frame can be pushed and popped around it inside a
/// `try ... finally` WITHOUT adding a closure layer over the mutable `currentNames`
/// the fold threads (see setAllocOwner's note on that hazard).
/// PM03 same-cell RETURN, the C++ realization (round 4 A06). The semantic
/// proof is Blade.SameCellReturn's certificate over the ORIGINAL callable
/// (shared with the LLVM lane's A04); `Decided` says the return arm recorded
/// this function's `same-cell-return-cpp` outcome.
type internal SameCellCandidate =
    { Proof: Blade.SameCellReturn.Certificate
      Subject: string
      Decided: bool ref }

let internal recordSameCellCpp (subject: string) (fid: IRId) (outcome: Blade.Effects.DecisionOutcome) (evidence: string list) =
    Blade.Effects.Decisions.record
        { Blade.Effects.Rule = "same-cell-return-cpp"; Version = 1; Span = declSpanOf subject; Subject = subject
          Outcome = outcome; Evidence = ($"function v{fid}; the shared same-cell certificate (Blade.SameCellReturn, A04's admission), no generic return donor" :: evidence) }

/// The ACTUAL allocation-frame check, immediately before the tail is emitted:
/// the body the frame renders is exactly the certified original spine, the
/// live frame is the function's own depth-one SFunc holding exactly ONE
/// registration -- the donor's dense pool, owned by the donor let, its free
/// the dense `deallocate` mirror, no owned dynamic extents, not escaping, not
/// suppressed -- whose declaration is the one plain dense allocation over a
/// static constexpr extents table of the certified extent, and every scalar
/// snapshot the kernel reads is an emitted name. Read-only: nothing is
/// emitted, forced or freed here. Ok = the donor's C++ name, the loop's four
/// temporaries (pool pointer, cell count, index, old cell) -- each chosen so
/// it is no emitted binding name and no identifier already in the body (a
/// Blade name may itself be `__sc_old`; review A06-1) -- and the rendered
/// cell expression over the old-cell temporary.
let private sameCellRealization (proof: Blade.SameCellReturn.Certificate) (lets: (IRId * IRExpr) list)
                                (info: ApplyInfo) (names: Map<IRId, string>) (stmts: string list)
                                : Result<string * (string * string * string * string) * string, string> =
    let rec spineIds e = match e with IRLet (id, _, b) -> id :: spineIds b | _ -> []
    if lets |> List.map fst <> spineIds proof.Body then Error "the emitted body's let spine is not the certified original spine"
    elif info <> proof.Tail then Error "the emitted return is not the certified tail"
    else
    match Map.tryFind proof.Donor names with
    | None -> Error "the donor has no emitted name"
    | Some dn ->
    let frameOk =
        allocScopeDepth () = 1 &&
        (match currentAllocScope () with
         | Some frame when frame.Kind = SFunc ->
             (match frame.Allocs with
              | [ PoolAlloc (n, "deallocate", "typename promote<double, 1>::type, nullptr", None, Some owner) ] ->
                  n = dn && owner = proof.Donor && not (frame.Escapes.Contains proof.Donor) && not (frame.SuppressNames.Contains dn)
              | _ -> false)
         | _ -> false)
    if not frameOk then Error "the donor is not the frame's sole tracked dense allocation (owner, routine, extents, escape or suppression differ)"
    else
    let decl = denseDecl "" "double" 1 dn ($"{dn}_extents")
    let ext = $"static constexpr const size_t {dn}_extents[1] = {{ {proof.Extent} }};"
    let count (needle: string) = stmts |> List.filter (fun l -> l.Trim() = needle) |> List.length
    if count decl <> 1 || count ext <> 1 then Error "the donor's declaration is not the one plain dense allocation over its static extents table"
    elif proof.Snapshots |> Set.exists (fun id -> not (Map.containsKey id names)) then Error "a scalar snapshot is not an emitted binding"
    else
    match resolveCallable info.Kernel with
    | Some k when k.Params.Length = 1 ->
        let leaf = k.Params.Head.VarId
        let taken = names |> Map.toSeq |> Seq.map snd |> Set.ofSeq
        let body = String.concat "\n" stmts
        let used = System.Collections.Generic.HashSet<string>()
        let free (stem: string) =
            let rec pick i =
                let cand = if i = 0 then stem else $"{stem}{i}"
                if taken.Contains cand || used.Contains cand || containsIdentToken body cand then pick (i + 1)
                else (used.Add cand |> ignore; cand)
            pick 0
        let temps = (free "__sc_pool", free "__sc_cells", free "__sc_k", free "__sc_old")
        let (_, _, _, oldName) = temps
        Ok (dn, temps, exprToCpp (Map.add leaf oldName names) k.Body)
    | _ -> Error "the return kernel does not resolve to its certified one-parameter callable"

/// Does a struct type hold array storage in a field, at any depth? Returned by
/// value, its array fields still point into the pools they were built over.
let private structHoldsArray (ty: IRType) : bool =
    let rec go (seen: Set<string>) (t: IRType) =
        match IR.stripUnits t with
        | ArrayElem _ -> true
        | IRTTuple ts -> ts |> List.exists (go seen)
        | IRTNamed n when not (seen.Contains n) ->
            (match IR.tryLookupStructFieldsByName n with
             | Some fields -> fields |> List.exists (snd >> go (seen.Add n))
             | None -> false)
        | _ -> false
    go Set.empty ty

/// The compositions a module binds (`let both = f >> g`), known to every
/// function body as well: a `<$>` stage that names one is applied as its stages
/// in order (expandStage; gap G339), and a function is emitted from the
/// module's own context, before main's fold has recorded them.
let private withModuleStageCompositions (modul: IRModule) (ctx: CodeGenContext) : CodeGenContext =
    (ctx, modul.Bindings) ||> List.fold (fun c b ->
        match b.Value with
        | IRCompose _ -> { c with StageCompositions = Map.add b.Id b.Value c.StageCompositions }
        | _ -> c)

/// What a function's own return owes its caller about shape tables
/// (returnedTypeOwnsTable), and whether the return arm that ran has settled it.
/// Only a function's body has one: the arms and blocks genFuncBody also renders
/// return to that body, not to a caller that frees.
type internal ReturnedTables =
    { Function: IRId
      /// The array returned whole brings a heap table of its own.
      Whole: bool
      /// The members of a returned tuple or struct that bring one each.
      Members: FreshReturnMember list
      /// Every array member is the caller's (FreshMembers), so one written in
      /// place gets a let of its own (liftReturnedMembers).
      OwnsMembers: bool
      /// The array returned whole is the caller's (FreshPool): of a carrier it is a
      /// member of, this body frees the rest.
      OwnsWhole: bool
      /// The array returned may be new or a parameter's (LentOrNew), and a new one
      /// brings a heap table of its own.
      LendsWithTable: bool
      mutable Settled: bool }

let private returnedTablesOf (id: IRId) : ReturnedTables option =
    let callee = IRVar (id, IRTUnit)
    match freshReturnOf callee with
    | FreshMembers members ->
        Some { Function = id; Whole = false; OwnsMembers = true; OwnsWhole = false; LendsWithTable = false; Settled = false
               Members = members |> List.filter (fun (path, ty) -> memberOwnsTable id path ty) |> List.map fst }
    | FreshPool ->
        let whole = returnsOwnTable callee
        Some { Function = id; Whole = whole; OwnsMembers = false; OwnsWhole = true; LendsWithTable = false; Members = []; Settled = not whole }
    | LentOrNew (_, true) when resolveCallable callee |> Option.exists (fun c -> returnedTypeOwnsTable c.RetType) ->
        Some { Function = id; Whole = false; OwnsMembers = false; OwnsWhole = false; LendsWithTable = true; Members = []; Settled = true }
    | _ -> None

/// Does the storage this frame registered under `name` bring a heap table of its
/// own, and does the frame leave both alone? (A static table, or an operand's, is
/// registered as none.)
let private leavesWithOwnTable (frame: AllocScope) (name: string) : bool =
    let spared (owner: IRId option) =
        frame.SuppressNames.Contains name || (owner |> Option.exists frame.Escapes.Contains)
    let registered =
        frame.Allocs |> List.choose (fun a ->
            match a with
            | PoolAlloc (n, _, _, Some _, owner) | RawArrayData (n, Some _, owner) when n = name -> Some owner
            | _ -> None)
    if registered.IsEmpty then frame.HeapTables.Contains (name + "_extents")
    else registered |> List.exists spared

/// Keep the promise of returnedTypeOwnsTable at the one exit of a function's body:
/// an array whose table the return arm did not settle, and the frame does not know
/// to be its own, gets a copy of it. A table nobody can free (static storage, or an
/// operand's) stays where it is.
let private settleReturnedTable (tables: ReturnedTables) (frame: AllocScope) (lets: (IRId * IRExpr) list) (retExpr: IRExpr) (lines: string list) : string list =
    let exit = List.last lines
    let ind = exit.Substring(0, exit.Length - exit.TrimStart().Length)
    let text = exit.Trim()
    if tables.Settled || not (tables.Whole || not tables.Members.IsEmpty) then lines
    // the caller frees that table: an exit without one would hand it a static one
    elif not (text.StartsWith "return ") then
        Blade.Failure.unreachable "function body return" "the body of a function whose caller owns the shape table ends in its return"
    else
        let value = text.Substring("return ".Length).TrimEnd(';')
        // a recursion is bound twice (`let w = { let buf = uninit; ..; buf }`): the
        // storage is registered under its first name
        let aliased =
            match retExpr with
            | IRVar (id, _) when not (frame.Allocs |> List.exists (fun a -> trackedAllocName a = value)) ->
                lets |> List.tryPick (fun (l, v) -> match v with IRVar (src, _) when l = id -> Some (localVarName src) | _ -> None)
            | _ -> None
        // (one that an assignment pointed at another array brings that one's table, which
        // may be static, or the end of the call's to free)
        let repointed =
            match retExpr with
            | IRVar (id, _) -> (reboundVarIdsCell ()).Value.Contains id && not ((ownedMoveAssignsCell ()).Value |> Map.exists (fun _ t -> t = id))
            | _ -> false
        let owns =
            (not repointed && leavesWithOwnTable frame value)
            || (aliased |> Option.exists (leavesWithOwnTable frame))
            || (match retExpr with IRApp (f, _, _) -> returnsOwnTable f | _ -> false)
        if tables.Whole then
            if owns then lines
            else (lines |> List.take (lines.Length - 1)) @ [ $"{ind}return nested_array_utilities::with_own_extents({value});" ]
        else
            let carrier = "__carrier"
            // (what a callee handed on brings its own table already)
            let copies =
                tables.Members |> List.filter (fun path ->
                    match retExpr, freshReturnOf (match retExpr with IRApp (f, _, _) -> f | e -> e) with
                    | IRApp _, FreshMembers members ->
                        not (members |> List.exists (fun (p, ty) -> p = path && returnsMemberTable retExpr p ty))
                    | _ -> true)
                |> List.map (fun path ->
                    let m = returnedMemberText carrier path
                    $"{ind}{m} = nested_array_utilities::with_own_extents({m});")
            if copies.IsEmpty then lines
            else (lines |> List.take (lines.Length - 1)) @ [ $"{ind}auto {carrier} = {value};" ] @ copies @ [ $"{ind}return {carrier};" ]

/// The statements that bind `rv` to the copy of a returned choice (copiedChoice):
/// the arm taken by the stored-copy form every other copy of such an array uses; or,
/// where an arm is a call that makes its array (gap G640), one select whose named
/// arms are each copied inside their own arm. `ownTable`: the caller frees the
/// result's shape table, so an arm without one of its own gets one.
let private returnedChoiceCopy (render: IRExpr -> string) (names: Map<IRId, string>) (ownTable: bool) (rv: string) (choice: IRExpr) : string list =
    // the statements, and whether `name` brings a heap table of its own
    let copyOf (name: string) (source: IRExpr) : string list * bool =
        match inferExprType source with
        | ArrayElem at as ty ->
            // the dense copy reads its source more than once
            let (bind, source) =
                match source with
                | IRVar _ | IRParam _ -> ([], source)
                | _ when not (isPlainDensePool ty) -> ([], source)
                | _ -> ([ $"auto {name}_source = {render source};" ], IRParam (name + "_source", 0, ty))
            (match materializeArrayCopyForm emptySubst names name (elemTypeToCpp at.ElemType) source with
             | Some (copy, allocs) ->
                 (bind @ copy, allocs |> List.exists (function MatPoolSpec (_, _, _, _, _, _, Some _) -> true | _ -> false))
             | None -> Blade.Failure.unreachable "function body return" "a returned choice of arrays has a stored-copy form")
        | _ -> Blade.Failure.unreachable "function body return" "a returned choice is an array"
    let copies = ref 0
    let settled (owns: bool) (text: string) =
        if ownTable && not owns then $"nested_array_utilities::with_own_extents({text})" else text
    // WALKER: evaluator -- the arms copiedChoiceArms admitted (calls, nested ifs, names); default = a name, copied
    let rec select (e: IRExpr) : string =
        StackGuard.check "returned choice" Blade.Ast.noSpan
        match e with
        | IRMatch _ -> matchOverText render select e
        | IRIf (c, a, b) -> $"(({render c}) ? {select a} : {select b})"
        | IRApp (f, _, _) -> settled (returnsOwnTable f) (render e)
        | _ ->
            let name = $"{rv}_c{copies.Value}"
            copies.Value <- copies.Value + 1
            let (copy, owns) = copyOf name e
            $$"""([&]() { {{joinedStmts copy}} return {{settled owns name}}; }())"""
    // WALKER: whitelist -- the nested ifs of the choice; default = the arm itself, a call or not
    let rec hasCall (e: IRExpr) =
        match e with
        | IRIf (_, a, b) -> hasCall a || hasCall b
        | IRMatch (_, cases) -> cases |> List.exists (fun c -> hasCall c.Body)
        | _ -> e.IsIRAppAt
    if hasCall choice then [ $"auto {rv} = {select choice};" ]
    else
        let (copy, owns) = copyOf rv choice
        if ownTable && not owns then copy @ [ $"{rv} = nested_array_utilities::with_own_extents({rv});" ] else copy

/// The members of a returned value that are still waiting (a map of the module or
/// of this body, a member of a waiting tuple, such a tuple whole), each computed by
/// a let of its own that owns the storage: a caller receives values (formalism
/// 10.2), and two members that name one map are two arrays.
let private computeReturnedWaiting (ctx: CodeGenContext) (freshId: unit -> IRId) (lets: (IRId * IRExpr) list) (retExpr: IRExpr)
        : (IRId * IRExpr) list * IRExpr =
    // the tuples of nothing but waiting values, and every waiting name, the module's and this body's
    let ofModule = ctx.DeferredComputations |> Map.toList
    let (tuples, names) =
        ((ofModule |> List.filter (fun (_, v) -> v.IsIRTuple) |> List.map fst |> Set.ofList, ofModule |> List.map fst |> Set.ofList), lets)
        ||> List.fold (fun (tuples, names) (id, v) ->
            match v with
            | IRTuple (_ :: _ as es) when es |> List.forall (IRLift.isDeferredTupleMember names.Contains) -> (Set.add id tuples, Set.add id names)
            | IRVar (src, _) when Set.contains src tuples -> (Set.add id tuples, Set.add id names)
            | IRTupleProj (IRVar (src, _), _, _) when Set.contains src tuples -> (tuples, Set.add id names)
            | _ -> (tuples, names))
    let holdsArray (e: IRExpr) = match inferExprType e with ArrayElem _ | IRTTuple _ -> true | _ -> false
    let isWaiting (e: IRExpr) =
        match IRLift.stripComputes e with
        | IRVar (id, _) as v -> names.Contains id && holdsArray v
        | IRTupleProj (IRVar (id, _), _, _) as v -> tuples.Contains id && holdsArray v
        | _ -> false
    let added = ResizeArray<IRId * IRExpr>()
    let compute (e: IRExpr) =
        let (id, waiting) = (freshId (), IRLift.stripComputes e)
        added.Add((id, IRCompute waiting))
        IRVar (id, inferExprType waiting)
    // WALKER: spine -- the members of a returned tuple; default = a member that is a value already, or is computed where it stands
    let rec members (e: IRExpr) =
        match e with
        | IRTuple es -> IRTuple (List.map members es)
        | e when isWaiting e -> compute e
        | e -> e
    let retExpr =
        match retExpr with
        | IRTuple _ -> members retExpr
        | (IRVar (id, _) | IRCompute (IRVar (id, _))) when tuples.Contains id -> compute retExpr
        | e -> e
    (List.ofSeq added, retExpr)

/// The C++ text of a returned choice whose arms are storage handed back or arrays
/// of this body and its callees (LentOrNew), where a new one must bring a heap table
/// of its own: an arm that is new and has another table gets a copy of it. `own`:
/// the arms that name arrays of this body.
let private lentChoiceText (render: IRExpr -> string) (frame: AllocScope) (own: IRId list) (choice: IRExpr) : string =
    let hasTable (name: string) =
        let tables = frame.Allocs |> List.choose (function PoolAlloc (n, _, _, ex, _) | RawArrayData (n, ex, _) when n = name -> Some ex | _ -> None)
        if tables.IsEmpty then frame.HeapTables.Contains (name + "_extents") else tables |> List.exists Option.isSome
    // WALKER: evaluator -- the arms the fact admitted; default = storage handed back, as it is
    let rec select (e: IRExpr) : string =
        StackGuard.check "returned choice" Blade.Ast.noSpan
        match e with
        | IRIf (c, a, b) -> $"(({render c}) ? {select a} : {select b})"
        // (a name for a call that may have made its array settled its table there)
        | IRVar (id, _) when List.contains id own && not (frame.Guards.ContainsKey (render e)) ->
            if hasTable (render e) then render e else $"nested_array_utilities::with_own_extents({render e})"
        | IRApp (f, _, _) when freshReturnOf f = FreshPool && not (returnsOwnTable f) ->
            $"nested_array_utilities::with_own_extents({render e})"
        | _ -> render e
    select choice

/// Does this member of a returned literal bring a heap table of its own: one its call
/// gave it, or one its join made under the member's own name (`children`)?
let private memberBringsTable (lets: (IRId * IRExpr) list) (names: Map<IRId, string>) (children: Map<string, string list>) (e: IRExpr) : bool =
    match memberOrigin lets e with
    // (a member the body stored to brings whatever its new array has)
    | Some (carrier, _) when isStoredTo lets carrier -> false
    | Some (carrier, path) ->
        (match lets |> List.tryFind (fun (id, _) -> id = carrier), path, currentAllocScope () with
         | Some (_, call), _, _ when (membersMade call).IsSome ->
             (membersMade call).Value |> List.exists (fun (p, ty) -> p = path && returnsMemberTable call p ty)
         | Some _, [ TupleReturnMember i ], Some frame ->
             Map.tryFind carrier names |> Option.bind (fun name -> Map.tryFind name children) |> Option.bind (List.tryItem i)
             |> Option.exists (leavesWithOwnTable frame)
         | _ -> false)
    | None -> false

/// `let (a, b) = kept(x); (b, a(0))`: the arrays of a carrier the return leaves behind
/// become the frame's to free (gap G963). Asked where every array member returned is
/// proved the caller's (FreshMembers), and with it that nothing else names a member of
/// the carrier it comes from.
let private ownUnreturnedMembers (lets: (IRId * IRExpr) list) (names: Map<IRId, string>) (children: Map<string, string list>) (retExpr: IRExpr) : unit =
    let returned =
        (match returnedMembers retExpr with [] -> [ retExpr ] | members -> members |> List.map snd)
        |> List.choose (memberOrigin lets)
    // (what a carrier with a member stored to held is freed when the call ends)
    for carrier in returned |> List.map fst |> List.distinct |> List.filter (isStoredTo lets >> not) do
        let leaves (path: FreshReturnMember) = returned |> List.contains (carrier, path)
        match lets |> List.tryFind (fun (id, _) -> id = carrier), Map.tryFind carrier names with
        | Some (_, call), Some name when (membersMade call).IsSome ->
            (membersMade call).Value |> List.filter (fst >> leaves >> not)
            |> registerReturnedMembers "" names name call (IRVar (carrier, inferExprType call)) |> ignore
        | Some _, Some name ->
            Map.tryFind name children |> Option.defaultValue []
            |> List.iteri (fun i child -> if not (leaves [ TupleReturnMember i ]) then disownAlloc child)
        | _ -> ()

let rec private genFuncBodyScoped
        (ctx: CodeGenContext) (builder: IRBuilder) (names: Map<IRId, string>) (indent: string)
        (sameCell: SameCellCandidate option) (tables: ReturnedTables option)
        (lets: (IRId * IRExpr) list) (retExpr: IRExpr) : string list =
    let mutable currentNames = names
    let memberOwners = ownedReturnMembers lets retExpr
    // Grouped-array registrations made by THIS body's lets (group_by ->
    // group_keys name map). genGroupByBinding records them in its returned
    // ctx; at module level the binding fold threads that ctx forward, and the
    // grouped-zip peel reads it to recognize co-iterable operands. The
    // function-body fold below constructs a fresh bodyCtx per let, so the
    // registrations must be accumulated here and spliced into every bodyCtx --
    // dropping them makes `method_for(zip(gt, gs))` inside a function body
    // fall past the peel into the multi-array refusal.
    let mutable currentGrouped = ctx.GroupedArrays
    // Deferred computations bound by THIS body's lets. Only a REDUCTION-JOIN
    // operand gets to stay deferred inside a body (S2 forces everything else,
    // and the arm below is a hard error for anything that arrives unforced
    // without being one); the join's emitter resolves the operand through this
    // map to inline it as a shared per-iteration local.
    let mutable currentDeferred = ctx.DeferredComputations
    // the deferred-alias records that go with currentDeferred (a projection
    // of a deferred tuple: G190 (b))
    let mutable currentAliasOf = ctx.DeferredAliasOf
    // Ids S2 deliberately left unforced: bound to a bare combinator and read
    // ONLY as a join operand. Computed over the whole body at once, because
    // the accounting that makes the exemption safe is global.
    let joinDeferredIds = Blade.Lowering.joinDeferrableIdsMany ((lets |> List.map snd) @ [retExpr])
    // S2's other exemption: a closed-form domain map the fold that consumed it
    // spliced (and streams itself), now read by nothing.
    let unreadDomainIds = Blade.Lowering.unreadDomainMapIdsOfLets lets retExpr
    // Flat-tuple child names registered by THIS body's lets, threaded for the
    // same reason as currentGrouped above. EVERY tuple this file emits is FLAT
    // (`std::make_tuple(x_0, x_1, x_2)` -- tryGenMergedCompute, genParallelTree
    // and genReduceComputeBinding's fused arm all share that convention), while
    // the tuple's IR TYPE is the left-nested pair tree the `<&!>`/`<&>` parse
    // built. TupleChildren is what reconciles the two: a destructure resolves
    // through it straight to the accumulator names. Dropping it sent the
    // projection to genScalarBinding's std::get fallback, which navigates the
    // NESTED type -- `std::get<0>(std::get<0>(t))` against a flat 3-tuple, an
    // uncompilable C++ that only two leaves (where nested == flat) survived.
    //
    // A REDUCTION JOIN (`object_for(<&!>) <@> (...)`) answers a flat Tuple<k>
    // and so never needs this reconciliation; the binary `<&!>` chain, whose
    // typing IS nested, still does.
    let mutable currentTupleChildren = ctx.TupleChildren
    // The context a statement's arms are rendered in (below): the body's own,
    // less the deferred maps the statement has forced already.
    let mutable armBase = ctx
    // A conditional's arm that needs statements (statementArmsOf, gap G591:
    // `1.0 + (if p then tot(guard(q, a)) else 0.0)`, a `match` case, an `if` a let
    // binds) is emitted as a body of its own, with its own allocation scope,
    // inside a lambda called in its place, as the arms of a returned scalar `if`
    // are. An expression without one renders as it always did.
    let renderArm (scope: Map<IRId, string>) (arm: IRExpr) : string =
        let armCtx = { armBase with VarNames = scope; GroupedArrays = currentGrouped; TupleChildren = currentTupleChildren }
        calledLambda (statementArmType (inferExprType arm)) (genFuncBody armCtx builder scope "" arm)
    let exprToCpp (names: Map<IRId, string>) (e: IRExpr) : string = exprToCppWithArms renderArm names e
    // Indentation for genApplyCombinator emissions: the function body lives one
    // level deeper than the function declaration's ctx.Indent.
    let bodyIndent = ctx.Indent + 1
    // THE BODY'S SCOPE, as every emitter below takes it: one record of the names,
    // the groupings and the WAITING values in force at this point -- the module's
    // and the ones this body bound, less what the statement being emitted has
    // forced (emitBodyLet) -- as the binding fold's context is at module level.
    // No arm builds its own (gap G961: arms that passed only the module's waiting
    // values named a member of this body's tuple in C++ without declaring it).
    let bodyScope () : CodeGenContext =
        { ctx with VarNames = currentNames; Indent = bodyIndent; GroupedArrays = currentGrouped; TupleChildren = currentTupleChildren
                   DeferredComputations = currentDeferred; DeferredAliasOf = currentAliasOf }
    // A projection of a waiting tuple inside a value reads the member by its name,
    // as at module level; a member written in place is named here, once per body.
    let nameMembers (value: IRExpr) : IRExpr =
        let (named, value) = nameProjectedMembers (bodyScope ()) builder value
        currentNames <- named.VarNames
        currentDeferred <- named.DeferredComputations
        value
    // A function-body `let` bound to a STILL-DEFERRED combinator emits no
    // statement (the IRApplyCombinator arm below), yet any later statement that
    // reads it POSITIONALLY -- `prodsum(s, e)`, `e[i]`, `extents(e)`, `f(e)` --
    // renders it BY NAME and names an identifier that was never declared.
    // Module level solves this through ctx.DeferredComputations + the forcing
    // helpers; a function body never populates that map, so decide it here with
    // the SAME by-name rule: seed a probe ctx with the deferred lets and ask
    // collectDeferredPositionalReads which of them a consumer names. Only those
    // materialize -- a binding that is merely absorbed (fused into a reduce,
    // forced later by `|> compute`, or unused) stays deferred exactly as before.
    let deferredLets =
        lets |> List.choose (fun (id, v) ->
            match v with
            | IRApplyCombinator _ | IRComposeApply _ -> Some (id, v)
            | _ -> None)
    let forcedDeferredIds =
        if List.isEmpty deferredLets then Set.empty
        else
            let probeCtx = { ctx with DeferredComputations = Map.ofList deferredLets }
            let read =
                ((lets |> List.map snd) @ [retExpr])
                |> List.collect (collectDeferredPositionalReads probeCtx)
                |> Set.ofList
            // `return e` naming a deferred local is a by-name read too. The
            // collector deliberately does NOT note a bare IRVar (at module level
            // that shape is a deliberately-deferred ALIAS binding), but a
            // function RETURN has to hand the caller a materialized array.
            match retExpr with
            | IRVar (rid, _) when deferredLets |> List.exists (fun (i, _) -> i = rid) ->
                Set.add rid read
            | _ -> read
    let emitBodyLetCore (id: IRId, value: IRExpr) : string list =
        // Every allocation emitted while THIS let renders is owned by it (see
        // setAllocOwner); the fold overwrites the stamp each iteration.
        setAllocOwner (Some id)
        armBase <- { bodyScope () with Indent = ctx.Indent }
        let varName = (localVarName id)
        // Collapse stacked IRCompute wrappers before dispatching. `compute` is
        // idempotent at inference, but IR construction can stack the user's
        // `|> compute` on a node that already carries its own wrap (measured:
        // `reduce(g <@> k, (+)) |> compute` in a function body arrives as
        // IRCompute(IRCompute(..))), and every arm below matches exactly ONE
        // wrapper -- the nested form fell to the default arm's inline
        // rendering and its sentinel.
        let value =
            // WALKER: spine -- strips stacked IRCompute(IRCompute ..) to one wrapper; default e = "not a stacked compute", safe because the let dispatch below then matches the value as written (one wrapper or none)
            let rec collapse e =
                match e with
                | IRCompute (IRCompute _ as inner) -> collapse inner
                // a call's own array is made when the call is done: the call's let
                // (site 3b below) owns it, forced by name or not (gap G700)
                | IRCompute (IRApp (f, _, _) as call) when freshReturnOf f = FreshPool -> call
                | e -> e
            collapse value
        match value with
        | IRBeginPoolScope call ->
            currentNames <- Map.add id varName currentNames
            [ $"{indent}// A01: begin inline pool scope: {call}" ]
        | IRReleasePools (_, pools, call) ->
            let lines = releaseInlinePools indent currentNames pools call
            currentNames <- Map.add id varName currentNames
            lines
        | IRForRange (vid, lo, hi, forBody) ->
            // Route through genForRangeBinding -- the recursive binding-level
            // renderer -- so nested for-in loops (and any statement form its
            // genBinding dispatch supports) work inside FUNCTION bodies
            // exactly as they do at module level. The old inline renderer
            // here was flat: a nested IRForRange fell through exprToCpp and
            // emitted an unsupported-expression marker.
            let bodyCtx = bodyScope ()
            let tempBinding = {
                Id = id; Name = varName; Type = IRTUnit
                Value = value; IsConst = true; IsMutable = false
            }
            let (code, _) = genForRangeBinding bodyCtx tempBinding builder vid lo hi forBody
            currentNames <- Map.add id varName currentNames
            code
        | IRAssign (target, v) ->
            currentNames <- Map.add id varName currentNames
            // A compact-group target folds to its canonical cell (the write
            // twin of the lazy read, `renderIndexStore`); rendering the target
            // through `exprToCpp` would spell the READ lambda, which is no
            // lvalue, and a raw subscript lands in the wrong packed cell.
            match (match target with
                   | LVIndex _ when (match inferExprType target with ArrayElem _ -> true | _ -> false) -> renderRowStore emptySubst currentNames target v
                   | LVIndex (arr, idxs) -> renderIndexStore emptySubst currentNames arr idxs (exprToCpp currentNames v)
                   | _ -> None) with
            | Some store -> [$"{indent}{store};"]
            | None ->
            let targetStr =
                match target with
                | LVVar tid -> Map.tryFind tid currentNames |> Option.defaultValue ((localVarName tid))
                // a rebindable name whose subscripts may rebind it: the store
                // target's own spelling (the read renderer then orders its base
                // and is no lvalue)
                | LVIndex (arr, idxs) when nameReadBeforeWrites arr idxs -> renderDenseStoreTarget emptySubst currentNames arr idxs
                | _ -> exprToCpp currentNames target
            // Copy-in-place (see exprToCppCore's IRAssign arm): sole-owner mut keeps
            // ONE pool; the RHS temp stays iteration-owned and its scope frees it.
            match copyInPlaceAssign target v with
            | Some (_, rid, n) ->
                let rhsStr = Map.tryFind rid currentNames |> Option.defaultValue ((localVarName rid))
                [$"{indent}std::copy_n(pool_base({rhsStr}.data), {n}, pool_base({targetStr}.data));"]
            | None ->
            // Owned move (gap G92): free T's previous pool, then take R's.
            match ownedMoveAssign target v with
            | Some (tid, rid) ->
                let rhsStr = Map.tryFind rid currentNames |> Option.defaultValue (localVarName rid)
                let staticShape = ownedMoveStaticShape target
                [$"{indent}{((emission ()).Facts.OwnedMoveRenderer (tid, rid) targetStr rhsStr staticShape)};"]
            | None ->
                [$"{indent}{targetStr} = {(exprToCpp currentNames (keepAssignedChoice target v))};"]
        | IRConstraintCheck (cond, blCode, message, span) ->
            currentNames <- Map.add id varName currentNames
            [ $$"""{{indent}}if (!({{(exprToCpp currentNames cond)}})) {"""
              $"{indent}    {checkPanic blCode message span};"
              $"{indent}}}" ]
        | IRLit IRLitUnit ->
            // Skip unit literals (side effects already emitted)
            currentNames <- Map.add id varName currentNames
            []
        | IRMethodFor _ | IRObjectFor _ ->
            // Loop objects are compile-time only -- they're resolved when <@> is processed
            currentNames <- Map.add id varName currentNames
            []
        | IRTuple elems when IRLift.isWhollyDeferredTupleOf
                                { IsDeferred = (fun i -> Map.containsKey i currentDeferred)
                                  ValueOf = (fun i -> Map.tryFind i currentDeferred)
                                  TypeOfExpr = inferExprType } elems ->
            // A WHOLLY DEFERRED TUPLE bound in a function body (gap G58): every
            // member is a deferred computation -- a module map the body has not
            // forced, an inline map, or another deferred tuple of this body --
            // so the tuple is itself deferred, exactly as at module level
            // (genScalarExprBinding's arm; IRLift.isWhollyDeferredTupleOf is the
            // shared judgment, the lowering pass's and the interpreter's twin).
            // Binding it evaluates nothing; a projection reads one member
            // (resolved through currentDeferred). It used to fall to the default
            // arm's `std::make_tuple(g, g)`, naming a module map this body never
            // declared (BL9002 at g++).
            currentNames <- Map.add id varName currentNames
            currentDeferred <- Map.add id value currentDeferred
            [$"{indent}// {varName} = <deferred computation tuple>"]
        | IRVar (src, _) when (match Map.tryFind src currentDeferred with Some (IRTuple _) -> true | _ -> false) ->
            // another name of that tuple is that tuple (formalism 10.2)
            currentNames <- Map.add id varName currentNames
            currentDeferred <- Map.add id currentDeferred[src] currentDeferred
            [$"{indent}// {varName} = <deferred computation tuple>"]
        | IRApplyCombinator info when Set.contains id forcedDeferredIds ->
            // Still-deferred combinator that a LATER statement reads BY NAME.
            // Materialize it here, through the same statement-form path the
            // `|> compute` arm below uses, or the read names an identifier
            // this arm never declared.
            let bodyCtx = bodyScope ()
            let code = genApplyCombinator bodyCtx varName info builder
            currentNames <- Map.add id varName currentNames
            code
        | IRApplyCombinator _ when Set.contains id unreadDomainIds ->
            // A closed-form domain map no statement reads: the fold that
            // consumed it streams the affine nest itself (docs/plans/
            // structural/06), so there is nothing to build here.
            [$"{indent}// {varName} = <closed-form domain map, streamed by its fold>"]
        | IRApplyCombinator _ when Set.contains id joinDeferredIds ->
            // REDUCTION-JOIN OPERAND: the one body-level let that legitimately
            // stays deferred. A later join in this same body inlines it as a
            // per-iteration `const` in the joint nest, so materializing it here
            // would build (and read back) a whole array per outer cell -- the
            // cost the join exists to remove. Nothing else may read it: S2's
            // exemption only fires when every reference is a join operand.
            currentNames <- Map.add id varName currentNames
            currentDeferred <- Map.add id value currentDeferred
            [$"{indent}// {varName} = <deferred computation (reduction-join operand)>"]
        | IRApplyCombinator _ | IRComposeApply _ ->
            // WAS: "unevaluated computations -- deferred until |> compute forces
            // them", registering the name and emitting NOTHING. That premise is
            // true at MODULE level (genComputeBinding peels IRCompute and the
            // forcing site consumes the deferred node) and FALSE here: a
            // function/lambda body has no forcing site, so the name entered
            // currentNames and every downstream read spelled a C++ identifier
            // that was never declared -- the `'__v27' was not declared` bug
            // (docs/plan-kernel-body-materialization.md section 2), with the
            // dropped node's kernel emitted as a free function and never called.
            //
            // Stage S2's Lowering half (Lowering.forceBareCombinatorLets) now
            // forces every such let at the source of the IR, so this arm is
            // unreachable. Keep it as a LOUD invariant rather than a silent
            // drop: a bare combinator arriving here again means a body-lowering
            // path bypassed the force, and the symptom of the silent form is an
            // undeclared identifier hundreds of lines away.
            Blade.Failure.internalError "C++ generator" (sprintf "a function-body let (id %d) bound a bare, unforced \
IRApplyCombinator/IRComposeApply. Lowering.forceBareCombinatorLets must wrap every \
body-level let RHS of that shape in IRCompute; emitting nothing here would register \
'%s' as a name with no declaration behind it." id varName)
        | IRCompute (IRApplyCombinator info) ->
            // Function-body let-binding of `method_for(...) <@> kernel |> compute`.
            // Use the statement-form genApplyCombinator, which emits the full
            // sequence (extents declaration, allocation, loop nest) with
            // `varName_extents` etc. as proper C++ identifiers -- so any
            // downstream operation that uses the companion-array convention
            // (reduce's inline IIFE, extents() runtime read, etc.) finds them.
            //
            // The inline genApplyCombinatorExpr can't preserve that convention
            // through an IIFE boundary (companion arrays would be lambda-local,
            // not visible in the enclosing scope) and only handles the 2-array
            // accumulation form anyway. Routing through genApplyCombinator here
            // mirrors what genBinding does at the module level.
            let bodyCtx = bodyScope ()
            // Hot-row fold scheduling: hand the plan to the apply emitter by
            // the output's NAME (it never sees the let id), for the duration
            // of this one emission.
            (match Blade.Optimize.HotRowTable.tryProducer id with
             | Some plan -> plan.EmittedCpp.Value <- None; (hotRowPendingCell ())[varName] <- plan
             | None -> ())
            (match Blade.Optimize.CompactRowTable.tryProducer id with
             | Some plan -> plan.EmittedCpp.Value <- None; plan.DeclinedCpp.Value <- false; (compactRowPendingCell ())[varName] <- plan
             | None -> ())
            let code =
                // Aggregate-only grouping (Blade.Optimize.planGroupAggregate):
                // a planned peel reads its state from the grouping's one pass.
                match genGroupAggPeelCpp bodyCtx id varName with
                | Some lines -> lines
                | None ->
                try genApplyCombinator bodyCtx varName info builder
                finally
                    (hotRowPendingCell ()).Remove varName |> ignore
                    (compactRowPendingCell ()).Remove varName |> ignore
            currentNames <- Map.add id varName currentNames
            // G90: a per-group row map emitted as a grouped value reads its
            // row lengths through its operand's grouping (see genBindingDispatch).
            (match tryGroupRowMap varName with
             | Some gkName when (match info.OutputType with
                                 | ArrayElem a -> a.IndexTypes |> List.exists (fun ix -> ix.IxKind = IxKGroupMember)
                                 | _ -> false) ->
                 noteGroupedBinding id varName gkName
                 currentGrouped <- Map.add varName gkName currentGrouped
             | _ -> ())
            code
        | IRCompute (IRVar (gid, _)) when Map.containsKey gid currentDeferred ->
            // `let c = g |> compute` over a MODULE map another use keeps under
            // its own name: a copy of the computation bound to c, as at module
            // level (`auto c = g` named a map this body never declares).
            let bodyCtx = bodyScope ()
            let code =
                match memoSlotServing gid ctx.MemoCallable with
                // (the memo has its cells, or keeps them now: c is a copy of the slot)
                | Some slot when not (memoFillActive ()) -> memoSlotCopy bodyCtx builder slot gid varName
                | _ ->
                    let tempBinding = { Id = id; Name = varName; Type = inferExprType value; Value = value; IsConst = true; IsMutable = false }
                    fst (genBinding bodyCtx tempBinding builder)
            currentNames <- Map.add id varName currentNames
            code
        | IRCompute (IRVar (gid, _) as stored) when (emission ()).Facts.ComputedModuleMaps.Value.Contains gid ->
            // ... and where the map has been evaluated already, c is a copy of its cells:
            // the array is this body's own either way
            (match inferExprType stored with
             | ArrayElem at ->
                 (match materializeArrayCopyForm emptySubst currentNames varName (elemTypeToCpp at.ElemType) stored with
                  | Some (copy, allocs) ->
                      registerMaterializedAllocs allocs
                      currentNames <- Map.add id varName currentNames
                      copy |> List.map (fun s -> indent + s)
                  | None -> Blade.Failure.unreachable "function body" "a computed map of the module is a dense array")
             | _ -> Blade.Failure.unreachable "function body" "a computed map of the module is an array")
        | IRCompute (IRComposeApply _ | IRFusion _ | IRParallel _) ->
            // (a computed JOIN, `(m1 <&!> m2) |> compute`, gap G821: one nest, its arrays registered with this
            // body's frame, the names of its members threaded through TupleChildren)
            // The IRComposeApply half of the arm above. `(o1 >>@ o2) <@> A` as a
            // body-level let now arrives forced (Lowering.forceBareCombinatorLets
            // wraps both combinator shapes), and genBinding's genComputeBinding
            // peels the IRCompute and routes to genComposeApply -- the same
            // statement form module level uses. exprToCpp has no expression
            // rendering for it.
            let bodyCtx = bodyScope ()
            let tempBinding = {
                Id = id; Name = varName; Type = inferExprType value
                Value = value; IsConst = false; IsMutable = true
            }
            let (code, ctxAfter) = genBinding bodyCtx tempBinding builder
            currentTupleChildren <- ctxAfter.TupleChildren
            currentNames <- Map.add id varName currentNames
            code
        | IRReduceCompute _ ->
            // Fused reduce over a deferred computation (`reduce(A <@> k, (+))`)
            // as a body-level let. Statement-shaped -- it declares scalar
            // accumulators and a loop nest -- so it routes through genBinding's
            // genReduceComputeBinding exactly as at module level. exprToCpp has
            // no expression form for it and would emit its sentinel.
            //
            // (A REDUCTION JOIN resolves an operand this body left deferred
            // through the scope, and shares it per iteration; a binary-chain
            // join's destructure finds the per-leaf accumulator names there.)
            let bodyCtx = bodyScope ()
            let tempBinding = {
                Id = id; Name = varName; Type = inferExprType value
                Value = value; IsConst = false; IsMutable = true
            }
            let (code, ctxAfter) = genBinding bodyCtx tempBinding builder
            currentTupleChildren <- ctxAfter.TupleChildren
            currentNames <- Map.add id varName currentNames
            code
        | IRApp (IRObjectFor _, _, _) ->
            // A hoisted (or directly let-bound) synthesized loop
            // application -- route through genBinding, whose
            // IRApp(IRObjectFor) arm expands the full loop nest, exactly as
            // at module level. Capture forwarding for the kernel resolves
            // through currentNames (the hoisted scalar lets precede this
            // entry in dependency order).
            let bodyCtx = bodyScope ()
            let tempBinding = {
                Id = id; Name = varName; Type = inferExprType value
                Value = value; IsConst = false; IsMutable = true
            }
            let (code, ctxAfter) = genBinding bodyCtx tempBinding builder
            currentTupleChildren <- ctxAfter.TupleChildren
            currentNames <- Map.add id varName currentNames
            code
        | _ when (let rec chainTail e =
                      match e with
                      | IRCompute inner | IRLet (_, _, inner) -> chainTail inner
                      | e -> e
                  match chainTail value with
                  | IRApp (IRObjectFor _, _, _) -> true
                  | _ -> false) ->
            // An IRLet-WRAPPED loop application (possibly under the user's
            // `|> compute`): the direct-lowered scalar<*>array broadcast form,
            // `IRLet(s, scalar, IRApp(IRObjectFor kernel, [A]))`. It arises in
            // a body when the scalar side is an unresolved kernel param at
            // typing time (the `scalarish` gate skips the compute re-synthesis
            // -- see Lowering's broadcast arm), so none of the IRCompute(...)
            // arms above match. The default arm's inline rendering walks into
            // the chain and hits exprToCpp's loop-object sentinel; module
            // level routes the identical shape through genLetChainBinding.
            // Do the same here, stripping a leading IRCompute first (compute
            // over an already-eager chain is the identity -- computeWrap's
            // rule, which does not reach this form because the wrap sits
            // OUTSIDE the let chain).
            let bare = (match value with IRCompute inner -> inner | v -> v)
            let bodyCtx = bodyScope ()
            let tempBinding = {
                Id = id; Name = varName; Type = inferExprType bare
                Value = bare; IsConst = false; IsMutable = true
            }
            let (code, ctxAfter) = genBinding bodyCtx tempBinding builder
            currentTupleChildren <- ctxAfter.TupleChildren
            currentNames <- Map.add id varName currentNames
            code
        | IRArrayLit _ ->
            // Array literal as a function-body let (e.g. a locally built
            // buffer that loops then fill): route through genBinding, whose
            // IRArrayLit arm emits the statement form (extents + allocate +
            // per-element init). The default arm's exprToCpp has no inline
            // rendering for array literals.
            let bodyCtx = bodyScope ()
            let tempBinding = {
                Id = id; Name = varName; Type = inferExprType value
                Value = value; IsConst = false; IsMutable = true
            }
            let (code, ctxAfter) = genBinding bodyCtx tempBinding builder
            currentTupleChildren <- ctxAfter.TupleChildren
            currentNames <- Map.add id varName currentNames
            code
        | IRRange _ | IRCompute (IRRange _) ->
            // A BARE range as a function-body let -- written (`let xs = 0..n`,
            // with or without `|> compute`) or minted by the lift pass's
            // reduce-operand hoist. Statement-shaped (extents table + allocate
            // + fill), so route through genBinding's IRRange arm exactly as at
            // module level; the default arm's exprToCpp has no inline
            // rendering for a standalone range.
            let bodyCtx = bodyScope ()
            let tempBinding = {
                Id = id; Name = varName; Type = inferExprType value
                Value = value; IsConst = false; IsMutable = true
            }
            let (code, ctxAfter) = genBinding bodyCtx tempBinding builder
            currentTupleChildren <- ctxAfter.TupleChildren
            currentNames <- Map.add id varName currentNames
            code
        | IRVar (srcId, _) when (flatTupleIdsCell ()).Value.Contains srcId ->
            // Gap G42: an alias of a FLAT join tuple (`let u = t`). Route
            // through genBinding (genVarAliasBinding: `auto&` plus the source's
            // TupleChildren) so the alias is registered flat too and an inline
            // `u[0][1]` reads the flat leaf, as `t[0][1]` does.
            let bodyCtx = bodyScope ()
            let tempBinding = {
                Id = id; Name = varName; Type = inferExprType value
                Value = value; IsConst = true; IsMutable = false
            }
            let (code, ctxAfter) = genBinding bodyCtx tempBinding builder
            currentTupleChildren <- ctxAfter.TupleChildren
            currentNames <- Map.add id varName currentNames
            code
        | IRVar _ when Set.contains id ctx.MutableArrayLets ->
            // Function-body `let mut a = Z` over an array: route through
            // genBinding so genVarAliasBinding's mut-copy path runs (fresh
            // alloc + pool copy). The default arm's `auto` alias would share
            // Z's storage and let mutations through `a` corrupt it.
            //
            // UNLESS Z is a scope-local staging let that solely owns a fresh
            // pool (canAliasStagingLet): nothing else names that storage, so
            // there is no Z to corrupt and the copy is the same double
            // materialization genLetChainBinding elides at module level. A
            // `let rec` written INSIDE a function body arrives here rather than
            // at genLetChainBinding because genFuncBody's deepUnroll flattens
            // the block's chain into this let list, leaving the block's value
            // as an ordinary `let traj = <staging>` sibling. Suppressing the
            // marks routes genVarAliasBinding to its plain-alias arm; it checks
            // MutableArrayLets independently of IsMutable, so both must go.
            let aliasStaging =
                match value with
                | IRVar (srcId, _) -> canAliasStagingLet lets (Some id) srcId [retExpr]
                | _ -> false
            let bodyCtx = bodyScope ()
            let bodyCtx =
                if aliasStaging
                then { bodyCtx with MutableArrayLets = Set.remove id bodyCtx.MutableArrayLets }
                else bodyCtx
            let tempBinding = {
                Id = id; Name = varName; Type = inferExprType value
                Value = value; IsConst = false; IsMutable = not aliasStaging
            }
            let (code, ctxAfter) = genBinding bodyCtx tempBinding builder
            currentTupleChildren <- ctxAfter.TupleChildren
            // An owned move frees and takes pools by the names of its two sides, so a
            // side that is this alias answers for the storage from here on (gap G971);
            // nothing reads the staging let again (canAliasStagingLet).
            (match value with
             | IRVar (srcId, _) when aliasStaging && (ownedMoveAssignsCell ()).Value |> Map.exists (fun r t -> r = id || t = id) ->
                 handOverAlloc (Map.tryFind srcId currentNames |> Option.defaultValue (localVarName srcId)) varName id
             | _ -> ())
            currentNames <- Map.add id varName currentNames
            code
        | (IRReduce _ | IRCompute (IRReduce _)) when
            (let inner = (match value with IRCompute e -> e | e -> e)
             match inferExprType inner with
             | ArrayElem _ -> true
             // G55: a SCALAR fold let whose kernel asks for a team
             // (`let s = reduce(x, lambda(p, q) where omp -> p + q, 0.0)`)
             // IS its own let: route it through the statement fold path
             // (genReduceBinding: the team, the census line, the K-lane /
             // Path B forms) exactly as at module level, instead of the
             // inline IIFE's expression-position decline. A scalar fold with
             // no request keeps the IIFE (the same K-lane form either way).
             | IRTScalar _ ->
                 (match inner with
                  | IRReduce (_, k, _) ->
                      (match resolveCallable k with
                       | Some c -> c.Params.Length = 2 && c.IsOmpParallel
                       | None -> false)
                  | _ -> false)
             | _ -> false) ->
            // An ARRAY-VALUED reduce (axis fold: rank-2 -> rank-1, lswosa's
            // per-frequency segment fold `reduce(ls_e <@> mag2, (+)) |> compute`)
            // as a function-body let, with or without the user's IRCompute
            // wrapper. Statement-shaped -- it allocates the folded output and
            // runs a nest -- so route through genBinding (genComputeBinding
            // peels the wrapper, genReduceBinding emits) as at module level.
            // The default arm's inline exprToCpp rendering only serves the
            // SCALAR fold (a self-contained IIFE), which is why scalar reduces
            // deliberately stay below.
            let bodyCtx = bodyScope ()
            let tempBinding = {
                Id = id; Name = varName
                Type = inferExprType (match value with IRCompute e -> e | e -> e)
                Value = value; IsConst = false; IsMutable = true
            }
            // G55's plan subject: a SCALAR fold let's decisions -- the applied
            // `[omp]` record (subjected by the emitted `__v<id>`) and every
            // decline (subjected by the function) -- are ONE subject,
            // `<function>.<let name>`. The let's name is its fold kernel's
            // scope: Lowering names an anonymous lambda in a let's value
            // `lambda in <let>` (lowerBoundValue). A NAMED kernel (a function,
            // a separately bound local lambda) carries no let name -- IRLet has
            // none and Lowering records none (gap G55) -- so the subject is
            // `<function>.<fold k>`, the k-th scalar fold let of this body in
            // source order: distinct per fold, the same in every outcome, and a
            // spelling no let name can take (`<` / space are no identifier
            // characters), so it never collides with a real `<function>.<let>`.
            let subjectCell = localDecisionSubjectCell ()
            let priorSubject = subjectCell.Value
            (match tempBinding.Type with
             | IRTScalar _ ->
                 let owner = (currentDeclCell ()).Value
                 let fnShown = shownDeclName owner
                 let letName =
                     match (match value with IRCompute e -> e | e -> e) with
                     | IRReduce (_, k, _) ->
                         (match resolveCallable k with
                          | Some c ->
                              let sn = c.SourceName
                              let at = sn.LastIndexOf " in "
                              if at > 0 && sn.StartsWith "lambda in " then
                                  let scope = sn.Substring(at + 4)
                                  if scope <> fnShown && scope <> "" then Some scope else None
                              else None
                          | None -> None)
                     | _ -> None
                 let isScalarFoldLet (v: IRExpr) =
                     match v with
                     | IRReduce _ | IRCompute (IRReduce _) ->
                         (match inferExprType (match v with IRCompute e -> e | e -> e) with
                          | IRTScalar _ -> true
                          | _ -> false)
                     | _ -> false
                 let ordinal =
                     1 + (lets |> List.takeWhile (fun (i, _) -> i <> id) |> List.filter (snd >> isScalarFoldLet) |> List.length)
                 let shown = match letName with Some n -> fnShown + "." + n | None -> $"{fnShown}.<fold {ordinal}>"
                 subjectCell.Value <- Some (varName, owner, shown)
             | _ -> ())
            let (code, ctxAfter) =
                try genBinding bodyCtx tempBinding builder
                finally subjectCell.Value <- priorSubject
            currentTupleChildren <- ctxAfter.TupleChildren
            currentNames <- Map.add id varName currentNames
            code
        | IRGroupKeys _ | IRGroupBy _ ->
            // group_keys/group_by as FUNCTION-BODY lets (lswosa's
            // `family_spectra` shape: the whole segmentation pipeline lives
            // inside a named function). Statement-shaped with a name-suffix
            // ABI (`<name>__ngroups`/`__offsets`/`__perm`, read by name
            // downstream), so route through genBinding's
            // genGroupKeysBinding/genGroupByBinding exactly as at module
            // level; the suffixes derive from the mapped `__v<id>` name, so
            // downstream consumers (the grouped peel, IRGroupBy itself)
            // resolve them through currentNames unchanged.
            //
            // Two module-level facts have no function-body counterpart and are
            // reconstructed here:
            //  - genGroupKeysBinding dispatches its three cases on the
            //    BINDING's IRTGroupKeys type, which only a typechecked module
            //    binding record carries (a body let is a bare (id, value)
            //    pair, and inferExprType says IRTUnit for the opaque node).
            //    groupKeysTypeInScope reads it back off this body's typed
            //    references to the grouping, so an annotated key array picks
            //    the SAME regime it would at module scope; only a grouping
            //    with no typed use left falls back to dynamic discovery.
            //  - genGroupByBinding registers name -> gk in GroupedArrays via
            //    its returned ctx; capture it into currentGrouped so the
            //    grouped-zip peel sees it.
            let tempType =
                match value with
                | IRGroupKeys _ ->
                    match groupKeysTypeInScope id ((lets |> List.map snd) @ [retExpr]) with
                    | Some ty -> ty
                    | None ->
                        let dynIdx = {
                            Id = 0; Rank = 1
                            Extent = IRParam ("__fnbody_group_n", 0, IRTNat None)
                            Symmetry = SymNone; Tag = None; IxKind = IxKPlain
                            Kind = SDimension; Dependencies = []
                        }
                        IRTGroupKeys (dynIdx, dynIdx, None)
                | _ -> inferExprType value
            let bodyCtx = bodyScope ()
            let tempBinding = {
                Id = id; Name = varName; Type = tempType
                Value = value; IsConst = false; IsMutable = true
            }
            let (code, ctxAfter) = genBinding bodyCtx tempBinding builder
            currentGrouped <- ctxAfter.GroupedArrays
            currentTupleChildren <- ctxAfter.TupleChildren
            currentNames <- Map.add id varName currentNames
            code
        | IRGroupBucket _ | IRGroupSizes _ ->
            // The two GROUPING ACCESSORS as function-body lets, the companions of
            // the arm above: a body that builds its own `group_keys` should be
            // able to read the grouping back out in the same scope. Both are
            // statement-shaped (extents table + allocate + one pass over the CSR
            // tables), so exprToCpp has only its unhandled-node sentinel for
            // them -- the BL7001 an in-function `group_bucket(gk)` used to raise.
            //
            // Unlike group_keys, neither emitter consults the BINDING's type
            // (they answer a plain rank-1 Int64 array whose length is a `<gk>__`
            // local), so `inferExprType` suffices and no type has to be
            // reconstructed. What they DO need is the gk name, and that resolves
            // through currentNames exactly as at module level: the grouping's own
            // let precedes this one and registered `__v<id>`, off which the
            // `__ngroups`/`__offsets`/`__perm`/`__nsrc` suffixes hang.
            let bodyCtx = bodyScope ()
            let tempBinding = {
                Id = id; Name = varName; Type = inferExprType value
                Value = value; IsConst = false; IsMutable = true
            }
            let (code, ctxAfter) = genBinding bodyCtx tempBinding builder
            currentTupleChildren <- ctxAfter.TupleChildren
            currentNames <- Map.add id varName currentNames
            code
        | IRTupleProj _ ->
            // Destructure of a tuple bound EARLIER IN THIS BODY -- the
            // `let (sc, ss, cc) = reduce(k1 <&!> k2 <&!> k3, (+))` shape, whose
            // producer is the fused-reduce arm above. Route through genBinding
            // (genTupleProjBinding) so the projection resolves through the
            // currentTupleChildren threaded from that producer, straight to the
            // per-leaf accumulator names -- exactly what module level does.
            //
            // The default arm below renders IRTupleProj inline instead, and
            // inline rendering has only the tuple's IR TYPE to navigate: it
            // walks the nested pair tree the `<&!>` parse built and emits
            // `std::get<0>(std::get<0>(t))` against a FLAT `std::make_tuple`.
            // Two leaves survived that (nested and flat agree at width 2);
            // three or more did not compile. genTupleProjBinding keeps the
            // std::get form as its own fallback for tuples with no registered
            // children (a callee's returned tuple), so nothing that worked
            // before is rerouted. A projection of a deferred tuple this body
            // bound (gap G58) resolves to its member through the scope.
            let bodyCtx = bodyScope ()
            let tempBinding = {
                Id = id; Name = varName; Type = inferExprType value
                Value = value; IsConst = true; IsMutable = false
            }
            let (code, ctxAfter) = genBinding bodyCtx tempBinding builder
            currentTupleChildren <- ctxAfter.TupleChildren
            currentNames <- Map.add id varName currentNames
            // G190 (b): a projection of a DEFERRED tuple binds a deferred
            // member (genTupleProjBinding records it, emitting a comment); keep
            // that record, or a later statement reading the member names an
            // undeclared `__v<id>` (`let member = pair[0]; member(0)` over a
            // module `let pair = (delayed, delayed)`, Codex design review).
            (match Map.tryFind id ctxAfter.DeferredComputations with
             | Some v ->
                 currentDeferred <- Map.add id v currentDeferred
                 currentAliasOf <- ctxAfter.DeferredAliasOf
             | None -> ())
            code
        | IRMask _ | IRIntersect _ | IRUnion _ | IRSort _ | IRUnique _ | IRTranspose _ | IRDecompact _ | IRArrayNegate _ | IRArrayConjugate _ | IRGram _ | IRGramApply _ | IRMatmul _ | IREigh _ | IRSolve _ | IRLu _ | IRLuSolve _
        | IRStack _ | IRJoin _ | IRSubset _ ->
            // The lift pass can place an inline form as a let value at
            // function-body level. The same materialization helper used by
            // exprToCpp's IRLet (for kernel-body IIFEs) produces format-
            // neutral statement lines; here we emit them with the function
            // body's indent rather than space-joined inline.
            let elemStr = lazy (inferInlineElemTypeStr "lambda-body inline form" value)
            match materializeInlineForm emptySubst currentNames varName elemStr value with
            | Some (matStmts, allocs) ->
                // Statement position inside a live function frame: register.
                registerMaterializedAllocs allocs
                currentNames <- Map.add id varName currentNames
                matStmts |> List.map (fun s -> indent + s)
            | None ->
                // Defensive: shouldn't fire for the patterns we matched.
                let valStr = exprToCpp currentNames value
                currentNames <- Map.add id varName currentNames
                [$"{indent}auto {varName} = {valStr};"]
        // (a `<$>` stage over an array, gap G339, is one more: S2 computes it at
        // its binding, and genBinding gives it the staged array's type)
        | v when isStatementShapedValue v || Blade.IRLift.isArrayStage v ->
            // UNIFIED statement-shaped routing. Every arm above this point
            // names ONE form and does the same three things: build a temp
            // IRBinding, call genBinding, thread the returned ctx. This arm is
            // the general case, and it exists because the list of forms that
            // needed it kept growing one BL7001 at a time.
            //
            // It is deliberately placed LAST among the shaped arms rather than
            // replacing them: first-match-wins means every existing arm keeps
            // its exact behavior (several do more than bind-and-emit -- the
            // group_keys type reconstruction, the mut-alias suppression, the
            // materializeInlineForm route just above), and this arm picks up
            // only what fell through. What actually reaches it today is the
            // DEFERRING family: `<|:>` (BL7004 in a body let) and sequence /
            // choice / guard (BL7001).
            //
            // `forceDeferringForm` is what makes those four legal here. Bound
            // BARE they would reach genFallbackBinding / genSequenceBinding /
            // genChoiceBinding / genGuardBinding, each of which emits a
            // `// <deferred ...>` comment and registers the id in
            // DeferredComputations -- correct at MODULE level, where a later
            // `|> compute` reaches genComputeBinding, and wrong here, because
            // a function body has no forcing site and the name would be spelled
            // by a downstream read that nothing ever declared. Wrapping in
            // IRCompute routes straight to the materializing emitter, which is
            // also the semantically right answer: the callee is the last scope
            // that can force, since its caller receives a VALUE.
            let bodyCtx = bodyScope ()
            let forced = forceDeferringForm v
            let tempBinding = {
                Id = id; Name = varName; Type = inferExprType v
                Value = forced; IsConst = false; IsMutable = true
            }
            let (code, ctxAfter) = genBinding bodyCtx tempBinding builder
            currentGrouped <- ctxAfter.GroupedArrays
            currentTupleChildren <- ctxAfter.TupleChildren
            currentNames <- Map.add id varName currentNames
            code
        // The proved fresh members of a non-escaping carrier: the carrier owns
        // their pools, all projected wrappers borrow them until this frame exits.
        | IRApp _ | IRIf _ | IRMatch _ when Map.containsKey id memberOwners ->
            let valStr = exprToCpp currentNames value
            currentNames <- Map.add id varName currentNames
            let tests = registerReturnedMembers indent currentNames varName value (IRVar (id, inferExprType value)) memberOwners[id]
            [$"{indent}auto {varName} = {valStr};"] @ tests
        // Deterministic deallocation, site 3b: the FUNCTION-BODY twin of
        // site 3 (`let r = f(a)` where the CALLEE allocated the pool).
        // Sparse owns both data and index; dense keeps the nullptr guard.
        // FreshPool callees only (a
        // NotFresh return may hand back its own parameter, so registering
        // the binding would double-free), dense + nullptr only (the one
        // storage combination whose free cannot disagree with the callee's
        // allocate). Emission is the fall-through arm's `auto` line
        // unchanged -- only the scope registration is new. Without this arm
        // such lets fell through unregistered and every intermediate of a
        // chained-step helper leaked per call (measured on 08_burgers_les:
        // dns10's nine burgers_step intermediates, 512 B each, every call).
        | IRApp (fn, _, _) when
            freshReturnOf fn = FreshPool
            && (match inferExprType value with ArrayElem at -> isFreeableKeyedArrayType at | _ -> false) ->
            let valStr = exprToCpp currentNames value
            registerShapedAlloc varName "deallocate_sparse" varName
            currentNames <- Map.add id varName currentNames
            [$"{indent}auto {varName} = {valStr};"]
        // ... and a returned ragged literal or elementwise map: the caller owns
        // its pool and row table (gaps G595, G628).
        | IRApp _ | IRIf _ | IRMatch _ when ownsReturnedRagged value || choosesReturnedRagged value ->
            let valStr = exprToCpp currentNames value
            registerReturnedRagged varName
            currentNames <- Map.add id varName currentNames
            [$"{indent}auto {varName} = {valStr};"]
        // ... and one that made its array or handed an argument's back (gap G964)
        // (one an owned move takes is told apart at the move)
        // ... or a choice between such an array and a new one (gap G1107)
        | IRApp _ | IRIf _ | IRMatch _ when (mayBeNewCall value).IsSome && not ((emission ()).Facts.OwnedMoveLent.Value.Contains id) ->
            let valStr = exprToCpp currentNames value
            let tested = registerMayBeNew indent (exprToCpp currentNames) varName value (mayBeNewCall value).Value
            currentNames <- Map.add id varName currentNames
            [$"{indent}auto {varName} = {valStr};"] @ tested
        | IRApp (fn, _, _) when
            (match inferExprType value with
             | ArrayElem at ->
                 freshReturnOf fn = FreshPool
                 && isFreeableDenseArrayType at
                 && classifyOutputStorage (inferExprType value) = AllocDense
                 && not (hasRealSymmetry (buildSymmVec (inferExprType value)))
             | _ -> false) ->
            let valStr = exprToCpp currentNames value
            let (extentBind, ownedExtents) = bindReturnedTable indent (returnsOwnTable fn) varName
            (match inferExprType value with
             | ArrayElem at ->
                 registerPoolAlloc AllocDense (elemTypeToCpp at.ElemType) (arrayRank at)
                     "nullptr" (varName + "_extents") varName ownedExtents
             | _ -> ())
            currentNames <- Map.add id varName currentNames
            [$"{indent}auto {varName} = {valStr};"] @ extentBind
        // ... and an `if` between such calls (gap G701): one arm runs, so the
        // array is that call's, whichever it is.
        | IRIf _ | IRMatch _ when returnsFreshChoice value
                      && (match inferExprType value with ArrayElem at -> isFreeableKeyedArrayType at | _ -> false) ->
            let valStr = exprToCpp currentNames value
            currentNames <- Map.add id varName currentNames
            registerShapedAlloc varName "deallocate_sparse" varName
            [$"{indent}auto {varName} = {valStr};"]
        | IRIf _ | IRMatch _ when returnsFreshChoice value && isPlainDensePool (inferExprType value) ->
            let (valStr, ownsTable) = freshChoiceText (exprToCpp currentNames) value
            let (extentBind, ownedExtents) = bindReturnedTable indent ownsTable varName
            (match inferExprType value with
             | ArrayElem at ->
                 registerPoolAlloc AllocDense (elemTypeToCpp at.ElemType) (arrayRank at)
                     "nullptr" (varName + "_extents") varName ownedExtents
             | _ -> ())
            currentNames <- Map.add id varName currentNames
            [$"{indent}auto {varName} = {valStr};"] @ extentBind
        // ... and a packed pool, under the free its callee recorded (gap G981).
        | IRApp (fn, _, _) when packedOwnedType (inferExprType value) && freshReturnOf fn = FreshPool ->
            let valStr = exprToCpp currentNames value
            registerReturnedPacked fn None varName
            currentNames <- Map.add id varName currentNames
            [$"{indent}auto {varName} = {valStr};"]
        // Deterministic deallocation, partial SPARSE reads: the FUNCTION-BODY
        // twin of genScalarBinding's gather registration. `let g = S((k, _))`
        // renders as a make_*sparse_gather* call that deep-copies into storage
        // the binding owns outright; the teardown is that producer's own
        // routine (CodeGenExpr.sparseGatherRoutines pairs them). Emission is
        // the fall-through arm's `auto` line unchanged -- only the scope
        // registration is new. Without it every call leaked the gather.
        | IRIndex _ & GatherTeardown routine ->
            let valStr = exprToCpp currentNames value
            registerShapedAlloc varName routine varName
            currentNames <- Map.add id varName currentNames
            [$"{indent}auto {varName} = {valStr};"]
        // An Int64 let is declared `int64_t`, as a module-level binding is
        // (genScalarBinding), never `auto`: a literal-folded extent renders
        // `4L`, which `auto` makes a 32-bit `long` on LLP64 (Windows), and a
        // lifted callable capturing the let takes it as `int64_t&` -- the call
        // forwarding it was a g++ rejection ("cannot bind non-const lvalue
        // reference of type 'int64_t&' to a value of type 'long'"), e.g.
        // `reduce(x, lambda(a, b) -> a + b + Float64(n))` with `n = extents(x)`.
        | IRIf _ | IRMatch _ | IRApp _ when isUnitValue value ->
            currentNames <- Map.add id varName currentNames
            [ indent + renderUnitStmtsWithArms renderArm currentNames value ]
        | _ when (match inferExprType value with AnyPrimElem ETInt64 -> true | _ -> false) ->
            let valStr = exprToCpp currentNames value
            currentNames <- Map.add id varName currentNames
            [$"{indent}int64_t {varName} = {valStr};"]
        | _ ->
            let valStr = exprToCpp currentNames value
            currentNames <- Map.add id varName currentNames
            [$"{indent}{letDeclType id value} {varName} = {valStr};"]
    // Sibling maps (Optimize.planSiblingMaps): each let renders inside the
    // group protocol -- the first member preflights the group, the last
    // flushes any stash its apply never reached (CodeGenLoopNest).
    // G190 (b): THE STATEMENT PRE-PASS OF A BODY'S PRIVATE FORCES. A module
    // deferred map (still in the function-entry ctx.DeferredComputations) that
    // a body statement names BY NAME -- a positional read anywhere in it
    // (collectDeferredPositionalReads: a scalar let `forcing(0) * x`, a loop
    // step, a fold seed), or a CAPTURE of a callable the statement references
    // (a map kernel `lambda(i) -> x * forcing(0)`, whose lifted body takes the
    // capture by reference) -- is forced HERE, at the body's scope, before the
    // statement, and the statement renders with it stored (dropped from its
    // deferred maps, its holder in VarNames). Re-forced per reading statement:
    // a function-body force is private and re-evaluated (G75, the
    // interpreter's FunctionCallDepth arm), so a later statement never reads
    // a holder an earlier one filled (two statements of one call may see
    // different inputs); the holder of each re-force is fresh
    // (bodyForceHolderName). The arms that force by themselves (the loop and
    // return pre-passes, genComputeBinding's capture prelude) used to do so
    // only for SOME statements, each under the module name, and their ctx was
    // dropped: a scalar let or a body map left `forcing` undeclared, and the
    // forward and reverse sweeps of a derivative declared it twice. The order
    // is the existing pre-pass order (the force runs before the statement,
    // not at the read inside it): the C++ / interpreter divergence inside
    // callable bodies stays OPEN under G60 / G77 (formalism 10.2).
    // G279: the body closures whose captures were forced at their formation
    // (closureFormationForces below); filled as the lets are emitted
    let formedClosures = System.Collections.Generic.HashSet<IRId>()
    let moduleDeferredReadParts (value: IRExpr) : IRId list * IRId list * IRId list * IRId list =
        if Map.isEmpty currentDeferred then ([], [], [], []) else
        let probe = bodyScope ()
        let positional = collectDeferredPositionalReads probe value
        let captured = System.Collections.Generic.List<IRId>()
        let operands = System.Collections.Generic.List<IRId>()
        let seenCallables = System.Collections.Generic.HashSet<IRId>()
        // only a callable the statement APPLIES (a map / fold kernel, a
        // called function, a callable handed to a call): binding a lambda or
        // building an unapplied loop object evaluates none of its captures
        // (Codex design review round 2: `let unused = object_for(lambda ..)`
        // must not force the deferred map its kernel captures)
        let note (k: IRExpr) =
            match k with
            // a body closure whose captures were forced at its FORMATION (G279,
            // closureFormationForces): its closure object -- and a direct
            // call's forward, which names the formation holder, declared at
            // the body's scope under the binder's own name (the body's first
            // force of it) -- read that holder; a re-force here would be a
            // dead second evaluation with no reader
            | IRVar (h, _) when formedClosures.Contains h -> ()
            | _ ->
            match resolveKernel k with
            | Some rk when seenCallables.Add rk.Callable.Id ->
                for cap in rk.Callable.Captures do
                    if Map.containsKey cap.Id currentDeferred && not (isDeferredCaptureMarker cap.Id) && not (captured.Contains cap.Id) then
                        captured.Add cap.Id
            | _ -> ()
        // every callable REFERENCE the statement evaluates may run (a call
        // head, a map / fold kernel, a sort key, a callable argument: Codex
        // diff review round 2), except the value of a `let` that only binds a
        // callable and an unapplied loop object
        let rec walk (e: IRExpr) =
            match e with
            | IRObjectFor _ | IRMethodFor _ | IRComposeObj _ | IRComposeMeth _ | IRCompose _ -> ()
            | IRLet (_, IRVar _, b) -> walk b
            | IRVar _ -> note e
            | IRApplyCombinator info ->
                // its Loop child may be an applied object_for: its kernel runs
                note info.Kernel
                (match info.Loop with IRObjectFor oi -> note oi.Kernel | _ -> ())
                childrenOf e |> List.iter walk
            // an APPLIED composition runs every stage kernel (gap G242)
            | IRComposeApply info ->
                composeStagesForcedAtPrelude probe info.Composition |> List.iter note
                info.InputArrays |> List.iter walk
            | _ -> childrenOf e |> List.iter walk
        // a statement that only BINDS a callable (`let unused = lambda ..`,
        // flattened into a bare reference here) evaluates none of its
        // captures (Codex diff review round 3)
        (match value with
         | IRVar _ -> ()
         | _ -> walk value)
        // A deferred map that is an OPERAND of a MATERIALIZED map -- the
        // statement's whole value, `method_for(d) <@> k |> compute` (or an
        // applied composition over d) -- is read by name by the body's map
        // emitter: forced for THIS statement, before the kernel captures (the
        // map's own order: inputs, then captures). Gap G256 / G239 member: the
        // statement used to read the holder an EARLIER statement had filled (a
        // stale snapshot after a write of its input) or, with no earlier force,
        // an undeclared name. A fold or a join over a map of d is NOT this
        // consumer: fold / join consumers keep their existing prelude
        // behaviour; the remaining operand / capture order divergence there is
        // tracked under G239 (Codex diff review 5f64f352 rounds 3-4).
        let rec stripC (e: IRExpr) = match e with IRCompute x -> stripC x | e -> e
        (match stripC value with
         | IRApplyCombinator info ->
             for a in info.Arrays do
                 match a with
                 | IRVar (aid, _) when Map.containsKey aid currentDeferred && not (operands.Contains aid) -> operands.Add aid
                 | _ -> ()
         | IRComposeApply info ->
             for a in info.InputArrays do
                 match a with
                 | IRVar (aid, _) when Map.containsKey aid currentDeferred && not (operands.Contains aid) -> operands.Add aid
                 | _ -> ()
         | _ -> ())
        // (A fold over a deferred value never reaches a body by name any more: the
        // type checker splices a lambda's fold over a captured module map as it does
        // a named function's, and a fold over a block map folds its `__bfa` helper --
        // lane f, bc099421. The spine-fold force that stood here is gone.)
        value |> visitStatementSpine (fun e ->
            match e with
            // a TUPLE MEMBER that is a deferred value: a member is evaluated at the tuple's
            // construction (formalism 10.2), and a function body holds no deferred tuple
            // (F1), so it is forced privately here too (lead's F3: `function f() = (g, q)`
            // over a module map named an undeclared `g`, BL9002)
            // (a tuple ALL of whose members are deferred stays a deferred tuple: nothing
            // evaluates it at its binding, tuples/068)
            | IRTuple es when not (isWhollyDeferredTuple probe es) ->
                for m in es do
                    match m with
                    | IRVar (aid, _) when Map.containsKey aid currentDeferred && not (operands.Contains aid) -> operands.Add aid
                    | _ -> ()
            | _ -> ()) ignore
        // G246: the STRUCTURAL SOURCE of a range index the statement builds --
        // the keys of a `range<SparseIdx<keys>>`, the mask of a
        // `range<CompoundIdx<m>>` -- that is a module deferred map is read BY
        // NAME by the range driver's index build: forced with the captures and
        // after them (genComputeBinding's G225 order at module level)
        // ... only of a range that is EVALUATED: an unapplied loop object
        // (`let unused = method_for(range<SparseIdx<keys>>)`) builds no index
        // (the walk's boundaries above; Codex diff review)
        let structural =
            let acc = System.Collections.Generic.List<IRId>()
            let noteRange (ixs: IRIndexType list) =
                for ix in ixs do
                    match ix.Extent with
                    | IRSparseKeys (SkRuntime (IRVar (kid, _), _)) when Map.containsKey kid currentDeferred && not (acc.Contains kid) -> acc.Add kid
                    | IRCompoundMask (IRVar (mid, _), _) when Map.containsKey mid currentDeferred && not (acc.Contains mid) -> acc.Add mid
                    | IRSparseKeys _ | IRCompoundMask _ -> ()
                    // a run-time BOUND (`method_for(0..e(1))`) reads the map by position
                    | bound -> collectDeferredPositionalReads probe bound |> List.iter (fun id -> if not (acc.Contains id) then acc.Add id)
            let rec scan (e: IRExpr) =
                match e with
                | IRObjectFor _ | IRMethodFor _ | IRComposeObj _ | IRComposeMeth _ | IRCompose _ -> ()
                | IRApplyCombinator info ->
                    for a in info.Arrays do
                        match a with
                        | IRRange (ixs, _) -> noteRange ixs
                        | _ -> scan a
                | IRRange (ixs, _) -> noteRange ixs
                | _ -> childrenOf e |> List.iter scan
            (match value with
             | IRVar _ -> ()
             | _ -> scan value)
            List.ofSeq acc
        (List.ofSeq operands, positional, List.ofSeq captured, structural)
    // G279 (borrow round): the captures of a body closure the C++ lane would
    // forward undeclared -- a module deferred map main has not stored before
    // this function and no earlier statement of this body has forced (no
    // holder of this body carries its name, bodyForceNamesCell) -- forwarded
    // as the G279 refusal sentinel (BL7004; functions/1178) or an undeclared
    // name -- that CANNOT FAIL (CodeGenBinding.deferredBinderIsTotal). Only
    // such a capture is forced (closureFormationForces below), so every
    // program that compiled keeps its emission; a map that may fail stays
    // refused.
    let unstoredTotalCaptures (cl: IRCallable) : IRId list =
        cl.Captures
        |> List.filter (fun c ->
            Map.containsKey c.Id currentDeferred && not (isDeferredCaptureMarker c.Id)
            && not (match (bodyForceNamesCell ()).Value with
                    | top :: _ -> top.Contains (captureForwardName currentNames c)
                    | [] -> false)
            && deferredBinderIsTotal (bodyScope ()) c.Id)
        |> List.map _.Id
    let moduleDeferredReadsOf (value: IRExpr) : IRId list =
        let (operands, positional, captured, structural) = moduleDeferredReadParts value
        (operands @ positional @ captured @ structural) |> List.distinct
    // T18 (borrow round): the named explicit computes (`m |> compute` over a
    // module deferred map) a statement holds in by-name slots that its own
    // pre-pass does not force -- each rendered as an undeclared `m` (BL9002).
    let namedComputeSlotsOfStmt (value: IRExpr) : IRId list =
        if Map.isEmpty currentDeferred then [] else
        let probe = bodyScope ()
        namedComputeSlotsIn probe (forcedAliasClosure probe (moduleDeferredReadsOf value)) value
    // G279: the FORMATION of such a closure (`let h = lambda(i) -> d(i)`)
    // renders a closure object that copies its captures too, so the same
    // force applies at the forming let -- only when the closure never leaves
    // this body's direct calls (callableLetEscapes: the holder is freed at
    // the body's exit, and a returned or stored closure value would outlive
    // it).
    let callableLetEscapes (hid: IRId) : bool =
        let mutable esc = false
        let rec visit (e: IRExpr) : bool =
            if esc then false else
            match e with
            | IRApp (IRVar (f, _), args, _) when f = hid ->
                // the head is the call itself: only the arguments are walked
                for a in args do visitTopDown visit a
                false
            | IRVar (v, _) when v = hid -> esc <- true; false
            | _ ->
                (match resolveCallable e with
                 | Some cl when cl.Captures |> List.exists (fun c -> c.Id = hid) -> esc <- true
                 | _ -> ())
                not esc
        for (_, v) in lets do visitTopDown visit v
        visitTopDown visit retExpr
        esc
    let closureFormationForces (id: IRId) (value: IRExpr) : IRId list =
        match value with
        // the name a waiting module map is held under while its lengths are compared (G720)
        | IRVar (v, ArrayElem _) when Map.containsKey v currentDeferred && not (Set.contains id ctx.MutableArrayLets) -> [ v ]
        | IRVar _ when not (Map.isEmpty currentDeferred) ->
            (match resolveCallable value |> Option.map unstoredTotalCaptures with
             | Some (_ :: _ as ids) when not (callableLetEscapes id) -> ids
             | _ -> [])
        | _ -> []
    // The owner of what a statement's pre-pass evaluates (setAllocOwner): the let
    // itself, whose value may hold that storage -- except an array literal over
    // cells that hold none: it copies them, so the frame frees the holders even
    // when the literal escapes.
    let preludeOwner (id: IRId) (value: IRExpr) : IRId option =
        match value with
        | IRArrayLit (_, at) when Optimize.holdsNoStorage at.ElemType -> None
        | _ -> Some id
    let rec emitBodyLet (id: IRId, value: IRExpr) : string list =
        // (`let p = t[0]` itself is genTupleProjBinding's)
        let value = if value.IsIRTupleProj then value else nameMembers value
        if not (List.isEmpty (namedComputeSlotsOfStmt value)) then emitBodyComputeLet (id, value) else
        let formed = closureFormationForces id value
        if not formed.IsEmpty && (match value with IRVar (_, ArrayElem _) -> false | _ -> true) then formedClosures.Add id |> ignore
        let ids = (moduleDeferredReadsOf (outsideStatementArms currentNames value) @ formed) |> List.distinct
        if List.isEmpty ids then emitBodyLetCore (id, value) else
        setAllocOwner (preludeOwner id value)
        let (preCode, ctxF) = forceDeferredBindingIds (bodyScope ()) builder $"__v{id}__def" ids
        let forcedNow =
            currentDeferred |> Map.toList |> List.map fst
            |> List.filter (fun i -> not (Map.containsKey i ctxF.DeferredComputations))
        let saved = forcedNow |> List.map (fun i -> (i, Map.tryFind i currentNames, currentDeferred[i], Map.tryFind i currentAliasOf))
        for i in forcedNow do
            match Map.tryFind i ctxF.VarNames with
            | Some n -> currentNames <- Map.add i n currentNames
            | None -> ()
        currentDeferred <- ctxF.DeferredComputations
        currentAliasOf <- ctxF.DeferredAliasOf
        let lines = emitBodyLetCore (id, value)
        // the holder is this statement's: a later statement re-forces
        for (i, name, waiting, aliasOf) in saved do
            currentNames <- (match name with Some n -> Map.add i n currentNames | None -> Map.remove i currentNames)
            currentDeferred <- Map.add i waiting currentDeferred
            aliasOf |> Option.iter (fun a -> currentAliasOf <- Map.add i a currentAliasOf)
        preCode @ lines
    // T18 (borrow round): a body statement holding named explicit computes
    // (namedComputeSlotsOfStmt) -- `run() = h(bump(o), seen, good |> compute)`,
    // `h1(good |> compute) + 1`, a block's tail -- each rendered as an
    // undeclared module map (BL9002). Only a SCALAR statement is admitted (a
    // temporary an array result may alias would need the escape analysis
    // to see it). Two routes, the module level's own:
    //  - a ROOT call with such an argument takes genOrderedCallBinding
    //    (genScalarExprBinding's dispatch), every argument evaluated left to
    //    right at its own position: the compute into a temporary copy, a bare
    //    deferred argument and an argument's positional read forced there --
    //    so those are NOT forced at the statement's start (the pre-pass keeps
    //    only the captures, operands and structural sources it forces for any
    //    statement);
    //  - otherwise each compute is evaluated before the statement
    //    (CodeGenBinding.hoistNamedComputeSlots; refused, BL7004, only when
    //    its map may fail and the slot sits in a branch of the statement:
    //    decision 6), and the statement renders as any other.
    and emitBodyComputeLet (id: IRId, value: IRExpr) : string list =
        setAllocOwner (preludeOwner id value)
        let varName = localVarName id
        let probe = bodyScope ()
        let (operands, positional, captured, structural) = moduleDeferredReadParts value
        let ids = (operands @ positional @ captured @ structural) |> List.distinct
        let excluded = forcedAliasClosure probe ids
        match scalarElemOf (inferExprType value), value with
        // (a whole-value form copies its operands' cells into fresh storage, so
        // no temporary outlives it; a struct's field, alone or in a tuple, keeps
        // the temporary, whose owner is this let, so it escapes with the value)
        | None, _ when (startReadsOf probe value).IsNone && (match value with IRTuple _ -> false | _ -> true) ->
            currentNames <- Map.add id varName currentNames
            codegenError probe indent
                "an `m |> compute` of a module map inside an array-valued (or unit-valued) statement of a function body is not built (review row T18): bind `let c = m |> compute` in a statement of its own first and read `c`"
        | Some _, IRApp (f, args, _) when args |> List.exists (fun a -> (namedComputeSlotOf probe excluded a).IsSome) ->
            let inF = Set.ofList (collectDeferredPositionalReads probe f)
            let argReads = positional |> List.filter (fun i -> not (inF.Contains i)) |> Set.ofList
            let keep = Set.ofList (operands @ captured @ structural)
            let preIds = ids |> List.filter (fun i -> keep.Contains i || not (argReads.Contains i))
            let (preCode, ctxF) = forceDeferredBindingIds probe builder $"__v{id}__def" preIds
            let tempBinding = { Id = id; Name = varName; Type = inferExprType value; Value = value; IsConst = false; IsMutable = true }
            let (code, _) = genBinding ctxF tempBinding builder
            currentNames <- Map.add id varName currentNames
            preCode @ code
        | _ ->
            match hoistNamedComputeSlots probe builder varName excluded value with
            | Error why ->
                currentNames <- Map.add id varName currentNames
                codegenError probe indent why
            | Ok None -> emitBodyLetCore (id, value)
            | Ok (Some (hoistCode, ctxH, value')) ->
                // the temporaries' names (fresh ids) join this body's scope
                for KeyValue (i, n) in ctxH.VarNames do
                    if not (Map.containsKey i currentNames) && not (Map.containsKey i currentDeferred) then
                        currentNames <- Map.add i n currentNames
                hoistCode @ emitBodyLet (id, value')
    let emitStatement (id: IRId, value: IRExpr) : string list =
        let value = keepUnownedChoice id value
        siblingArmBegin id (localVarName id) siblingPreflight
        blockedMapBegin id (localVarName id)
        let mark = allocRegistrationMark ()
        let lines = emitBodyLet (id, value)
        lines @ siblingArmEnd id (localVarName id) @ holdPinned indent mark
        @ (if memberOwners.ContainsKey id then [] else holdReturnedMembers indent currentNames (localVarName id) id value)
    let stmts = lets |> List.collect emitStatement
    let retExpr = nameMembers retExpr
    // T18: a RETURN holding named explicit computes is bound to a body let
    // first (the routes above), and the body returns that let.
    let (lets, stmts, retExpr) =
        if List.isEmpty (namedComputeSlotsOfStmt retExpr) then (lets, stmts, retExpr)
        else
            let rid = builder.FreshId()
            (lets @ [ (rid, retExpr) ], stmts @ emitStatement (rid, retExpr), IRVar (rid, inferExprType retExpr))
    let retExpr = keepReturnedCalls retExpr
    // Scratch reuse: a let the plan gave a donor takes the donor's pool -- its
    // `allocate<>` declaration is rewritten into an alias of the donor's data
    // (its own extents table stays), and its scope free is spared; the donor's
    // registration frees the storage once, at scope exit (or never, when the
    // reuser escapes: computeScopeEscapes carries an escaping reuser over to
    // its donor). Only a rewrite that MATCHED spares the free.
    let stmts =
        lets |> List.fold (fun (acc: string list) (id, _) ->
            match Blade.OptimizePlans.PoolReuseTable.tryDonor id with
            | Some d ->
                (match Map.tryFind d currentNames with
                 | Some dn ->
                     let name = (localVarName id)
                     let (acc', matched) = rewritePoolAlias acc name dn
                     // the backing goes with the donor; an owned run-time extents
                     // table (PM60) is still the reuser's to free
                     if matched then spareReusedBacking name
                     // PM60: a RUN-TIME-shaped pair (the reuser's extents are not
                     // a static table) is proved equal by the planner; the
                     // emitted belt checks it before the first store and fails
                     // loudly (an internal error) rather than overrun the pool
                     let staticExt = acc' |> List.exists (fun l -> l.TrimStart().StartsWith $"static constexpr const size_t {name}_extents[")
                     if matched && not staticExt then
                         let tag = $"/* pool reuse: {name} takes {dn}'s dead pool */"
                         let rank =
                             acc' |> List.tryPick (fun l ->
                                 let m = System.Text.RegularExpressions.Regex.Match(l, @"Array<.+?, (\d+)> " + System.Text.RegularExpressions.Regex.Escape name + " = ")
                                 if m.Success && l.Contains tag then Some (int (m.Groups[1].Value)) else None)
                         match rank with
                         | Some r ->
                             let cond = [ 0 .. r - 1 ] |> List.map (fun d -> $"{name}_extents[{d}] == {dn}.extents[{d}]") |> String.concat " && "
                             acc' |> List.collect (fun l ->
                                 if l.Contains tag then
                                     let ind = l.Substring(0, l.Length - l.TrimStart().Length)
                                     [ l; $"{ind}if (!({cond})) {{ blade_rt::panic(\"BL9002\", \"internal: run-time scratch reuse over unequal extents ({name} <- {dn})\", nullptr, 0); }}" ]
                                 else [ l ])
                         | None -> acc'
                     else acc'
                 | None -> acc)
            | None -> acc) stmts
    returnBegins ()
    // Return-arm emissions carry NO owner: a __retN temporary must not be matched
    // against some let's escape status by accident. It is exempted by NAME below.
    setAllocOwner None
    if isUnitExpr retExpr then
        // Void function: no return statement, so the frees close the body.
        stmts @ popAllocScopeFrees indent
    else
        // If the return expression is `compute(applyCombinator)`, synthesize
        // an internal let binding so the statement-form genApplyCombinator
        // emits the full sequence (extents/alloc + loop nest for array
        // output, scalar accumulator + loop nest for scalar output) and we
        // return the bound name. This unifies both shapes through the same
        // LoopNestCodeGen machinery; without it, exprToCpp would route
        // through the inline expression-form genApplyCombinatorExpr -- which
        // is still a hardcoded 2-array IIFE special case kept for inline
        // expression contexts that lack a surrounding statement scope (a
        // separate cleanup will fold that into a wrapper around this path).
        // The BARE combinator return takes the same arm: a function's caller
        // receives a VALUE (its return type is an array or scalar, never a
        // loop object), so laziness cannot cross the boundary -- the callee
        // is the last scope that can force. Without this, a body ending in
        // `omegas <@> lambda(w) -> ...` with no `|> compute` fell through to
        // the inline-expression sentinel (UNEVALUATED_COMPUTATION_USED_AS_
        // VALUE) even though the statement-form emitter handles it exactly
        // as it handles the computed spelling.
        // PM03 same-cell return (A06): the certified tail fills the donor's
        // own pool -- old cell to a scalar, then the same-index store -- and
        // returns it; any realization failure takes the fresh return below,
        // once, nothing emitted or evaluated before it.
        let sameCellArm =
            match retExpr, sameCell with
            | IRCompute (IRApplyCombinator info), Some cand when not cand.Decided.Value ->
                cand.Decided.Value <- true
                match sameCellRealization cand.Proof lets info currentNames stmts with
                | Error why ->
                    recordSameCellCpp cand.Subject cand.Proof.Function (Blade.Effects.Declined why) []
                    None
                | Ok (dn, (pool, cells, k, old), cell) ->
                    let i2 = indent + "    "
                    let i3 = i2 + "    "
                    let code =
                        [ $"{indent}// same-cell return (A06, PM03): function v{cand.Proof.Function} donor v{cand.Proof.Donor} -- filled in {dn}'s own pool, each old cell loaded before its same-index store; no result pool"
                          $"{indent}{{"
                          $"{i2}double* {pool} = nested_array_utilities::pool_base({dn}.data);"
                          $"{i2}const size_t {cells} = {cand.Proof.Extent}UL;"
                          $"{i2}BLADE_IVDEP"
                          $"{i2}for (size_t {k} = 0; {k} < {cells}; {k}++) {{"
                          $"{i3}const double {old} = {pool}[{k}];"
                          $"{i3}{pool}[{k}] = {cell};"
                          $"{i2}}}"
                          $"{indent}}}" ]
                    // The donor's pool leaves with the value (its static
                    // constexpr extents survive the frame); nothing else owns it.
                    suppressAllocName dn
                    recordSameCellCpp cand.Subject cand.Proof.Function Blade.Effects.Applied
                        [ $"donor v{cand.Proof.Donor} (`{dn}`), the frame's sole tracked dense pool, returned; one pool, no result allocation, no in-callee free"
                          "old cell loaded into a scalar before the same-index store; the kernel, its operand order and every scalar snapshot unchanged"
                          "serial; no restricted second access path" ]
                    Some (stmts @ code @ popAllocScopeFrees indent @ [$"{indent}return {dn};"])
            | _ -> None
        match sameCellArm with
        | Some lines -> lines
        | None ->
        match retExpr with
        | IRCompute (IRApplyCombinator info) | IRApplyCombinator info ->
            let retVarName = $"__ret{builder.FreshId()}"
            // G190 (b): the statement pre-pass for a RETURNED map (Codex diff
            // review: its kernel's capture of a deferred module map was never
            // forced -- `'delayed' was not declared`)
            let (retForce, ctxF) =
                forceDeferredBindingIds (bodyScope ()) builder "__retdef" (moduleDeferredReadsOf retExpr)
            let stmts = stmts @ retForce
            let bodyCtx = { bodyScope () with VarNames = ctxF.VarNames
                                              DeferredComputations = ctxF.DeferredComputations; DeferredAliasOf = ctxF.DeferredAliasOf }
            // A borrowed sparse index may belong to an operand temporary
            // materialized here (no IR binding for escape seeds to name).
            let sparseReturnMark =
                match info.OutputType with
                | ArrayElem at when isSparseArrayType at && not (sparseMapOwnsIndex info) -> allocRegistrationMark ()
                | _ -> None
            let combCode = genApplyCombinator bodyCtx retVarName info builder
            // Scratch reuse at the RETURN position: the returned value takes
            // its donor's pool, which leaves with it, so the donor's scope
            // free is spared exactly like the `__retN` name below -- but only
            // when the declaration actually rewrote.
            let combCode =
                match Blade.OptimizePlans.PoolReuseTable.currentReturnDonor () |> Option.bind (fun d -> Map.tryFind d currentNames) with
                | Some dn ->
                    let (rewritten, matched) = rewritePoolAlias combCode retVarName dn
                    if matched then suppressAllocName dn
                    rewritten
                | None -> combCode
            // ROW DESTINATION (OptimizeRowDest): the returned array is the
            // caller's row when one was passed.
            let combCode =
                match ctx.MemoCallable |> Option.bind Blade.OptimizeRowDest.RowDestTable.tryCallee with
                | Some p -> writeIntoRowDest combCode retVarName (rowDestElem p) p.Cells.Length
                | None -> combCode
            // Keep generated sparse operand holders as well as the wrapper:
            // a shared index must outlive the return even without freshness.
            suppressAllocsSince sparseReturnMark
            // The returned pool leaves with the value; free everything else.
            suppressAllocName retVarName
            stmts @ combCode @ popAllocScopeFrees indent @ [$"{indent}return {retVarName};"]
        | (IRIf _ | IRMatch _) when branchingReturnMaterializes retExpr
                                    && not (retExpr.IsIRIf && (match inferExprType retExpr with IRTScalar _ -> true | _ -> false)) ->
            // A BRANCHING return whose arms each materialize an array
            // (`if flag then xs <@> k1 else xs <@> k2`). S4's return force
            // reaches these leaves, but the emitter cannot: every materializing
            // arm above binds a `__retN` with its OWN allocation and extents,
            // and a C++ ternary has nowhere to put two of them -- they need one
            // destination declared before the branch, with the branch lowered to
            // a STATEMENT if/else and each arm's pool spared from the scope's
            // frees. That is a separate piece of work (S3's output-sizing
            // machinery is the natural home for the shared destination).
            //
            // This program never compiled: before S4 the arms were bare
            // combinators and `exprToCppCore` refused them with
            // UNEVALUATED_COMPUTATION_USED_AS_VALUE. Refuse it HERE instead, so
            // the message names the actual limitation rather than an unrelated
            // inline-combinator ceiling reached three layers down.
            let errLines =
                codegenError ctx indent
                    "a branching return (if/match) whose arms each materialize an array is not supported yet: \
each arm needs its own allocation and there is no shared destination to write them into. \
Bind the branches to a let first (`let r = if c then ... else ...` over already-computed arrays), \
or return a scalar and materialize at the call site"
            stmts @ errLines
        | IRCompute (IRComposeApply _) ->
            // The IRComposeApply half of the arm above. S4 forces a bare
            // `(o1 >>@ o2) <@> A` in RETURN position exactly as it forces a bare
            // apply, so this shape now arrives here; genBinding's
            // genComputeBinding peels the IRCompute and routes to
            // genComposeApply -- the same statement form module level uses.
            // exprToCpp has no expression rendering for it.
            let retVarName = $"__ret{builder.FreshId()}"
            let bodyCtx = bodyScope ()
            let tempBinding = {
                Id = builder.FreshId(); Name = retVarName; Type = inferExprType retExpr
                Value = retExpr; IsConst = false; IsMutable = true
            }
            let sparseReturnMark =
                match tempBinding.Type with
                | ArrayElem at when isSparseArrayType at -> allocRegistrationMark ()
                | _ -> None
            let (compCode, _) = genBinding bodyCtx tempBinding builder
            suppressAllocsSince sparseReturnMark
            suppressAllocName retVarName
            stmts @ compCode @ popAllocScopeFrees indent @ [$"{indent}return {retVarName};"]
        | IRCompute (IRFusion _ | IRParallel _) ->
            // A computed JOIN returned (gap G821): every member's array is the caller's.
            let retVarName = $"__ret{builder.FreshId()}"
            let bodyCtx = bodyScope ()
            let tempBinding = {
                Id = builder.FreshId(); Name = retVarName; Type = inferExprType retExpr
                Value = retExpr; IsConst = false; IsMutable = true
            }
            let (compCode, ctxAfter) = genBinding bodyCtx tempBinding builder
            let rec spare (name: string) =
                match Map.tryFind name ctxAfter.TupleChildren with
                | Some members when not (List.contains name members) -> members |> List.iter spare
                | _ -> suppressAllocName name
            spare retVarName
            let retName = nestedTupleReturn (inferExprType retExpr) retVarName ctxAfter.TupleChildren
            stmts @ compCode @ popAllocScopeFrees indent @ [$"{indent}return {retName};"]
        | IRReduceCompute _ ->
            // Same reason as the IRCompute(IRApplyCombinator) arm above, for the
            // fused-reduce terminal: `reduce(A <@> k, (+))` in RETURN position of
            // a kernel/function body. Statement-shaped, so bind it to a __retN
            // through genBinding and return the name; exprToCpp's IRReduceCompute
            // arm is a sentinel. Reached by every kernel body whose tail is a
            // reduce over a body-local computation (plan section 1, M-A).
            let retVarName = $"__ret{builder.FreshId()}"
            let bodyCtx = bodyScope ()
            let tempBinding = {
                Id = builder.FreshId(); Name = retVarName; Type = inferExprType retExpr
                Value = retExpr; IsConst = false; IsMutable = true
            }
            let (redCode, ctxAfter) = genBinding bodyCtx tempBinding builder
            // A JOINED reduce (`reduce(k1 <&!> k2 <&!> k3, (+))`) yields a flat
            // tuple of accumulators, which the signature declares nested -- see
            // nestedTupleReturn. Unjoined folds and two-leg joins pass through
            // it unchanged.
            let retName = nestedTupleReturn (inferExprType retExpr) retVarName ctxAfter.TupleChildren
            // A reduce yields a SCALAR: nothing to spare from the frees, and the
            // value is already in a local, so the frees may close before return.
            stmts @ redCode @ popAllocScopeFrees indent @ [$"{indent}return {retName};"]
        | r when isStatementShapedValue r ->
            // UNIFIED statement-shaped RETURN. This one arm replaces the four
            // that used to sit here -- IRTranspose, IRGroupBucket/IRGroupSizes,
            // and IRArrayLit -- each of which had been added the same way, one
            // BL7001 report at a time, and each of which did character-for-
            // character the same thing: mint a `__retN`, emit the form through
            // its statement generator, spare the pool from the scope frees, and
            // return the name. (The IRArrayLit arm called `genArrayLiteral`
            // directly; `genBinding`'s own IRArrayLit arm is that same call, so
            // folding it in changes nothing but the number of places to edit.)
            //
            // What it newly ACCEPTS is the rest of the family, all of which
            // were hard refusals in return position until now: gram, decompact,
            // matmul, solve, eigh, stack, join, sort, mask, the set ops, negate
            // and conjugate (BL7001), and `<|:>` (BL7004). Note that Phase 0's
            // regression tests reach those forms only through a body LET that
            // is then returned as a plain IRVar; the DIRECT return -- `function
            // g(x) = { gram(x, x) }`, no let -- landed here and died.
            //
            // `forceDeferringForm` for the same reason as in the let fold: the
            // <|:> / sequence / choice / guard emitters DEFER when bound bare,
            // and a return is the one position where deferring is provably
            // wrong, since the caller's type is an array or a scalar and
            // laziness cannot cross the boundary.
            //
            // Extents outlive the frame by construction. Every one of these
            // emitters now builds its table through `emitExtentsTable` (static
            // constexpr where all dims are literal, `new size_t[R]` otherwise),
            // which is what commit 7905b36 established for the materialize*Form
            // builders and what this change extends to genFallbackMaterialize
            // and the IRSequence arm -- the last two that were still handing
            // back a shape their frame owned.
            let retVarName = $"__ret{builder.FreshId()}"
            let bodyCtx = bodyScope ()
            // The deferred maps the value reads by name are forced as the
            // statement pre-pass of a `let` of it would, ahead of the mark
            // below: their holders are this frame's, freed at the return.
            let (retForce, bodyCtx) =
                forceDeferredBindingIds bodyCtx builder "__retdef" (startReadsOf bodyCtx r |> Option.defaultValue [])
            let stmts = stmts @ retForce
            let tempBinding = {
                Id = builder.FreshId(); Name = retVarName; Type = inferExprType r
                Value = forceDeferringForm r; IsConst = false; IsMutable = true
            }
            // so does a ragged literal's own storage (gap G595)
            noteLeavingLets (Set.singleton tempBinding.Id)
            // EVERY allocation this binding registers leaves with the value;
            // free everything the frame held before it. Sparing the delta
            // rather than the NAME `__retN` is what covers the multi-pool
            // members of the family, and covers them without a per-form list:
            //
            //   * IREigh declares `__retN__q` / `__retN__lam` and binds
            //     `__retN` to a make_tuple of those two wrappers. Freeing them
            //     here returned a tuple of dangling pointers (live only on the
            //     BLAS route -- the Jacobi fallback never reaches this arm).
            //   * IRSequence ALIASES its inputs rather than copying them: the
            //     emitter assembles `<name>[i] = <name>_i`, so the returned
            //     array's cells ARE the per-child pools (`isFreshPoolForm`
            //     documents exactly this, which is why it refuses to call a
            //     sequence a fresh-pool barrier).
            //
            // Both used to need their own suffix-reconstructing arm here; the
            // mark/spare pair in `allocRegistrationMark` states the rule once
            // and the next multi-pool form inherits it.
            let allocMark = allocRegistrationMark ()
            let (retCode, _) = genBinding bodyCtx tempBinding builder
            // ROW DESTINATION (OptimizeRowDest): a step that ends in a stack
            // fills the caller's row when one was passed.
            let retCode =
                match r, ctx.MemoCallable |> Option.bind Blade.OptimizeRowDest.RowDestTable.tryCallee with
                | IRStack _, Some p -> writeIntoRowDest retCode retVarName (rowDestElem p) p.Cells.Length
                | _ -> retCode
            suppressAllocsSince allocMark
            stmts @ retCode @ popAllocScopeFrees indent @ [$"{indent}return {retVarName};"]
        | IRIf (cond, thenE, elseE)
            when (match inferExprType retExpr with IRTScalar _ -> true | _ -> false)
                 && not (kernelBodyIsExpressionShaped thenE && kernelBodyIsExpressionShaped elseE) ->
            // A SCALAR branching return whose arm holds a statement-shaped node
            // -- `if k > 0 then sqrt(reduce(d * d, (+))) else 0.0`, whose fused
            // reduce the lift pass bound to a let INSIDE the arm (hoisting it
            // past the branch would run reads the condition guards). A ternary
            // has no room for that let, so each arm is emitted as a body of its
            // own (the same generator, its own allocation scope) inside an
            // immediately-invoked lambda, and the ternary picks one. A scalar
            // needs no shared destination, which is what keeps array-valued
            // arms refused above.
            let retTy = irTypeToCpp (inferExprType retExpr)
            let armIife (arm: IRExpr) =
                genFuncBody { bodyScope () with Indent = ctx.Indent } builder currentNames "" arm
                |> calledLambda retTy
            // The CONDITION runs on every call: a deferred module value it reads
            // by name (a whole-array argument `h(g)`, a positional read -- the
            // body of a fused composition stage `st1` substituted into `st2`'s
            // `if`) is forced privately before the ternary, as the return arms
            // above force their own reads; each arm still forces what it reads
            // inside its own body (gap: failure-contract/426, BL9002 "'g' was
            // not declared", the memo's holder sat only in the else arm).
            let (condForce, condNames) =
                armBase <- { bodyScope () with Indent = ctx.Indent }
                match moduleDeferredReadsOf (outsideStatementArms currentNames cond) with
                | [] -> ([], currentNames)
                | ids ->
                    let (code, ctxF) =
                        forceDeferredBindingIds (bodyScope ()) builder "__retdef" ids
                    armBase <- ctxF
                    (code, ctxF.VarNames)
            let retStr = $"(({exprToCpp condNames cond}) ? {armIife thenE} : {armIife elseE})"
            let retVarName = $"__ret{builder.FreshId()}"
            stmts @ condForce @ [$"{indent}{retTy} {retVarName} = {retStr};"] @ popAllocScopeFrees indent @ [$"{indent}return {retVarName};"]
        | _ ->
            // Return-extent ABI (supersedes the stage-2b guard): a
            // loop-materialized array CAN now be returned. The former guard
            // existed because `Array<T,R>` holds only a POINTER to its
            // extents table, and the hoisted materialization declared that
            // table as a frame-local `size_t[R]` -- returning the wrapper
            // handed the caller a dangling shape pointer, so `c.extents[d]`
            // read garbage even though the data pool (heap) was intact.
            // genObjectForApplication now heap-allocates the table (matching
            // genApplyCombinator, whose array returns already worked for
            // exactly this reason), which makes the wrapper self-describing
            // across the call boundary. No caller-side change is needed: the
            // caller already binds the returned wrapper and reads shape off
            // it (`c.extents[0]`), never off a companion `c_extents`.
            //
            // A MODULE-LEVEL deferred map the returned expression reads by
            // name (`function f(n) = lazy(1) + n`, gap G75) is forced HERE,
            // inside the body, at the body's indent -- block-scoped and
            // unprinted, re-evaluated per call, exactly as a body-local map
            // kernel's capture of it is (formalism 10.2). It used to reach
            // the return as an undeclared `lazy` (BL9002).
            // G190 (b): the capture half of the statement pre-pass too.
            let (retForce, retCtx) =
                forceDeferredBindingIds (bodyScope ()) builder "__retdef"
                    // a returned deferred member of this body (a projection
                    // of a deferred module tuple) is forced too: the return
                    // hands the caller a value (Codex diff review). So is a
                    // MODULE deferred map returned whole (`function hb() =
                    // forcing`): moduleDeferredReadsOf skips a bare name, and
                    // the return named a module map main never declares
                    // (BL9002); it is forced here like any other read of it.
                    ((moduleDeferredReadsOf (outsideStatementArms currentNames retExpr))
                     @ (match retExpr with
                        | IRVar (rid, _) | IRCompute (IRVar (rid, _)) when Map.containsKey rid currentDeferred -> [ rid ]
                        | _ -> []))
            let stmts = stmts @ retForce
            armBase <- retCtx
            let currentNames = retCtx.VarNames
            let retStr = exprToCpp currentNames retExpr
            // `return t` where a body let bound `t` to a JOINED reduce: the
            // local is the emitters' flat tuple, the signature says nested.
            // Same reconciliation as the IRReduceCompute arm above, one step
            // later -- the join is a LET here, so it is the plain identifier
            // that reaches the return rather than a __retN. Everything else
            // (a genuine IRTuple, an array, a scalar) passes through untouched.
            //
            // Re-spelling before the suppress-by-token loop below is deliberate
            // and strictly better: for an ARRAY-leaf join it is the per-leaf
            // names that are the REGISTERED allocations, so the rewritten text
            // spares exactly the pools that leave with the value, where the
            // flat tuple's own name matched nothing.
            let retStr = nestedTupleReturn (inferExprType retExpr) retStr currentTupleChildren
            // The returned EXPRESSION may name a registered allocation directly
            // (`return r;`, `return std::make_tuple(r0, r1);`). Whole-token match,
            // so `r_extents` / `rows` do not spuriously spare `r`. Anything the
            // returned value merely READS from is handled by the escape seeds.
            //
            // SCALAR returns take the value-first shape instead: evaluate the
            // return expression into a local BEFORE the frees, so a fold that
            // reads a registered temp in the return statement
            // (`return reduce(t)/N;`) does not spare the temp -- the read
            // happens before the delete, and a scalar cannot smuggle an array
            // out. Without this, every fold-returning helper leaked its
            // whole working set (the memfree-stress gate's failure mode).
            // Array/tuple returns keep the suppress-by-token belt: their
            // frees still sit before `return`, so anything the return names
            // must survive.
            match inferExprType retExpr with
            // A FreshPool-call ARRAY return takes the value-first shape too:
            // the callee's wrapper is a fresh pool (own extents) that can
            // alias none of this scope's bindings, so the call is evaluated
            // into a local BEFORE the frees and the bindings it consumed are
            // genuinely freed. The suppress-by-token belt below would instead
            // spare every binding the return text names -- a per-call leak
            // (measured on 09_qg_atmosphere: `return tendency(.., uq, vq, ph)`
            // sparing three 64x64 fields per H_single call, every timestep).
            // Works with the matching retSeeds narrowing in
            // computeScopeEscapes; NotFresh callees keep the old shape.
            | ArrayElem _ when (match retExpr with
                                | IRApp (f, _, _) -> freshReturnOf f = FreshPool
                                | e -> returnsFreshChoice e) ->
                let retStr =
                    match tables with
                    | Some t when t.Whole && not retExpr.IsIRAppAt ->
                        let (text, ownsTable) = freshChoiceText (exprToCpp currentNames) retExpr
                        t.Settled <- ownsTable
                        text
                    | _ -> retStr
                let frees = popAllocScopeFrees indent
                if List.isEmpty frees then
                    stmts @ [$"{indent}return {retStr};"]
                else
                    let rv = $"__retv{builder.FreshId()}"
                    stmts
                    @ [$"{indent}auto {rv} = {retStr};"]
                    @ frees
                    @ [$"{indent}return {rv};"]
            // A choice between arrays (gaps G527, G625, G706): the arm taken is
            // copied, by the stored-copy form every other copy of such an array
            // uses, and the copy leaves with the value.
            | ArrayElem _ when copiedChoice lets retExpr ->
                let rv = $"__ret{builder.FreshId()}"
                let ownTable = match tables with Some t when t.Whole -> t.Settled <- true; true | _ -> false
                let copy = returnedChoiceCopy (exprToCpp currentNames) currentNames ownTable rv retExpr
                stmts @ (copy |> List.map (fun s -> indent + s)) @ popAllocScopeFrees indent @ [ $"{indent}return {rv};" ]
            // A choice between storage handed back and arrays of this body (gap G964):
            // evaluated first, then each array of the body it did not take is freed.
            | ArrayElem _ when not (returnedOwnArms lets retExpr (freshReturnFactsCell ()).Value).IsEmpty
                               || (retExpr.IsIRIf && tables |> Option.exists _.LendsWithTable) ->
                let own = returnedOwnArms lets retExpr (freshReturnFactsCell ()).Value
                let text =
                    match tables, currentAllocScope () with
                    | Some t, Some frame when t.LendsWithTable -> lentChoiceText (exprToCpp currentNames) frame own retExpr
                    | _ -> retStr
                let rv = $"__retv{builder.FreshId()}"
                for id in own do
                    let name = Map.tryFind id currentNames |> Option.defaultValue (localVarName id)
                    for n in allocNamesOwnedBy id do guardAllocFree n $"{rv}.data != {name}.data"
                for arm in returnedArms retExpr |> List.distinct do
                    match arm with
                    | IRVar (id, _) when List.contains id own -> ()
                    | _ when (lentLocals lets (freshReturnFactsCell ()).Value arm).IsSome -> ()
                    | _ ->
                        let armText = exprToCpp currentNames arm
                        for n in registeredAllocNames () do
                            if containsIdentToken armText n then suppressAllocName n
                let frees = popAllocScopeFrees indent
                if frees.IsEmpty then stmts @ [ $"{indent}return {text};" ]
                else stmts @ [ $"{indent}auto {rv} = {text};" ] @ frees @ [ $"{indent}return {rv};" ]
            // The tuple or struct a call made (gap G963): the call reads this body's
            // arrays and hands none of them on, so it runs before the frees.
            | _ when retExpr.IsIRAppAt && makesItsMembers lets retExpr ->
                let rv = $"__retv{builder.FreshId()}"
                let frees = popAllocScopeFrees indent
                if frees.IsEmpty then stmts @ [ $"{indent}return {retStr};" ]
                else stmts @ [ $"{indent}auto {rv} = {retStr};" ] @ frees @ [ $"{indent}return {rv};" ]
            // A tuple or struct LITERAL is evaluated into a local before the frees
            // (gaps G640, G715), so what its members merely READ is freed: a member
            // that is a choice (above) is copied first, and only the storage the
            // other array members name leaves with the value.
            | _ when isReturnedLiteral retExpr ->
                let rv = $"__ret{builder.FreshId()}"
                if tables |> Option.exists _.OwnsMembers then
                    ownUnreturnedMembers lets currentNames currentTupleChildren retExpr
                let copied = copiedChoiceMembers lets retExpr |> List.mapi (fun i path -> (path, $"{rv}_m{i}"))
                for m in handedOnMembers (copied |> List.map fst) retExpr do
                    let memberText = exprToCpp currentNames m
                    for n in registeredAllocNames () do
                        if containsIdentToken memberText n then suppressAllocName n
                let ownsTableAt (path: FreshReturnMember) =
                    match tables with
                    | Some t -> t.Settled <- true; List.contains path t.Members
                    | None -> false
                let choices = ResizeArray<string>()
                // (a copy is this call's array as well: the caller's holder gets it)
                let handsUp = currentAllocScope () |> Option.exists _.HandsUp
                let literal =
                    returnedMembers retExpr |> List.fold (fun lit (path, e) ->
                        let ownTable = ownsTableAt path
                        match copied |> List.tryFind (fun (p, _) -> p = path), currentAllocScope () with
                        | Some (_, name), _ ->
                            let ownTable = ownTable || (handsUp && returnedTypeOwnsTable (inferExprType e))
                            choices.AddRange (returnedChoiceCopy (exprToCpp currentNames) currentNames ownTable name e)
                            if handsUp then choices.Add (holdWholeArray (inferExprType e) ownTable name)
                            replaceReturnedMember lit path (IRParam (name, 0, inferExprType e))
                        | None, Some frame when ownTable && not (leavesWithOwnTable frame (exprToCpp currentNames e)) && not (memberBringsTable lets currentNames currentTupleChildren e) ->
                            replaceReturnedMember lit path
                                (IRParam ($"nested_array_utilities::with_own_extents({exprToCpp currentNames e})", 0, inferExprType e))
                        | _ -> lit) retExpr
                let text = nestedTupleReturn (inferExprType retExpr) (exprToCpp currentNames literal) currentTupleChildren
                // an array of this body that a member's call may have handed back stays
                // behind unless it is that member (gap G964)
                let spelled (id: IRId) = Map.tryFind id currentNames |> Option.defaultValue (localVarName id)
                for (m, locals) in lentMembers lets retExpr (freshReturnFactsCell ()).Value do
                    for id in locals do
                        for n in allocNamesOwnedBy id do guardAllocFree n $"{spelled m}.data != {spelled id}.data"
                let frees = popAllocScopeFrees indent
                stmts
                @ (choices |> Seq.filter ((<>) "") |> Seq.map (fun s -> indent + s) |> List.ofSeq)
                @ (if frees.IsEmpty then [ $"{indent}return {text};" ]
                   else [ $"{indent}auto {rv} = {text};" ] @ frees @ [ $"{indent}return {rv};" ])
            // An INTERIOR VIEW of a scope-local array, materialized. `return
            // traj(9999)` hands back a wrapper into the trajectory's pool, and
            // nothing can free that pool afterwards -- not this scope (the view
            // still reads it) and not the caller (it never sees the base). The
            // suppress-by-token belt below would only make that official.
            // Copy the slice into its OWN pool first; the base then falls to
            // the ordinary frees, and the value the caller gets is
            // self-contained. computeScopeEscapes drops the matching return
            // seed and computeFreshReturnFacts promotes the callee to
            // FreshPool, both off this same predicate.
            | ArrayElem sat when (returnedInteriorView lets retExpr).IsSome ->
                let retVarName = $"__ret{builder.FreshId()}"
                let viewName = retVarName + "_vw"
                let extentsName = retVarName + "_extents"
                let rank = arrayRank sat
                let elemStr = elemTypeToCpp sat.ElemType
                // Return-extent ABI (see the IRTranspose arm): a frame-local
                // `size_t[R]` table dangles the moment the wrapper crosses the
                // call boundary. emitExtentsTable gives a static-constexpr
                // table where every extent is literal and a heap one otherwise
                // -- both outlive the frame. The heap table is deliberately NOT
                // registered: it leaves with the return value.
                let dims =
                    [ for d in 0 .. rank - 1 ->
                        match literalExtentOfArray sat d with
                        | Some n -> (string n, true)
                        | None -> ($"{viewName}.extents[{d}]", false) ]
                let (extentsDecl, leavesWithValue) = emitExtentsTable indent extentsName rank dims
                tables |> Option.iter (fun t -> t.Settled <- leavesWithValue.IsSome)
                let allocRhs =
                    match emitAllocRhs AllocDense elemStr rank "nullptr" extentsName with
                    | Ok rhs -> rhs
                    | Error msg -> recordCodegenRefusal msg; $"{{ nullptr, {extentsName} }};\n#error \"{msg}\""
                // The slice is a CONTIGUOUS sub-block of a dense pool
                // (returnedInteriorView proved the leading-prefix, all-scalar,
                // unsymmetric shape), so `pool_base` on the sub-skeleton lands
                // on its first cell and one flat copy_n moves the whole slice.
                let matCode =
                    [ $"{indent}{denseType elemStr rank} {viewName} = {retStr};" ]
                    @ extentsDecl
                    @ [ $"{indent}{denseType elemStr rank} {retVarName} = {allocRhs};"
                        $"{indent}size_t {retVarName}_n = count_leaves<typename promote<{elemStr}, {rank}>::type, nullptr>({extentsName});"
                        $"{indent}std::copy_n(pool_base({viewName}.data), {retVarName}_n, pool_base({retVarName}.data));" ]
                stmts @ matCode @ popAllocScopeFrees indent
                @ [$"{indent}return {retVarName};"]
            // ... and a struct with an array field, which may be storage of this
            // frame the returned call was handed (`mk(e, k)`)
            // (a tuple of values without storage is a value like a scalar, below)
            | ty when not (Blade.Optimize.holdsNoStorage ty)
                      && (match ty with ArrayElem _ | IRTTuple _ -> true | _ -> structHoldsArray ty) ->
                (match tables with
                 | Some t when t.OwnsWhole ->
                     ownUnreturnedMembers lets currentNames currentTupleChildren retExpr
                     // (its call gave the member the table it leaves with)
                     if t.Whole && memberBringsTable lets currentNames currentTupleChildren retExpr then t.Settled <- true
                 | _ -> ())
                spareReturnedName lets retExpr retStr (fun id -> Map.tryFind id currentNames |> Option.defaultValue (localVarName id))
                for n in registeredAllocNames () do
                    if containsIdentToken retStr n then suppressAllocName n
                stmts @ popAllocScopeFrees indent @ [$"{indent}return {retStr};"]
            | _ ->
                let frees = popAllocScopeFrees indent
                if List.isEmpty frees then
                    stmts @ [$"{indent}return {retStr};"]
                else
                    let rv = $"__retv{builder.FreshId()}"
                    stmts
                    @ [$"{indent}auto {rv} = {retStr};"]
                    @ frees
                    @ [$"{indent}return {rv};"]

/// Emit a function body's statements. Wraps genFuncBodyScoped in the
/// deterministic-deallocation FUNCTION scope: every allocation the body emits
/// registers into that frame and is freed immediately before the single exit,
/// unless the escape analysis (or a return-name suppression) spares it.
and genFuncBody (ctx: CodeGenContext) (builder: IRBuilder) (names: Map<IRId, string>) (indent: string) (body: IRExpr) : string list =
    genFuncBodyWith ctx builder names indent None None body

/// genFuncBody with the ordinary function return's same-cell candidate (A06):
/// only genFuncDefCore passes one; every other body renderer passes None. `tables`
/// is passed for a whole function's body, by both of its renderers.
and internal genFuncBodyWith (ctx: CodeGenContext) (builder: IRBuilder) (names: Map<IRId, string>) (indent: string)
                             (sameCell: SameCellCandidate option) (tables: ReturnedTables option) (body: IRExpr) : string list =
    // Deep unroll: flatten all nested IRLet chains into a flat list
    // WALKER: spine -- flattens the body's IRLet chain (and lets nested in a let VALUE) into a flat list; default ([], expr) = "end of the chain", safe because genFuncBodyWith renders that expr as the return value through the general path
    let rec deepUnroll (expr: IRExpr) : (IRId * IRExpr) list * IRExpr =
        match expr with
        | IRLet (id, value, body) ->
            // Check if value itself contains nested IRLets
            let (innerLets, innerFinal) = deepUnroll value
            let (restLets, restFinal) = deepUnroll body
            // If value had nested lets, emit those first, then bind the final value
            match innerLets with
            | [] -> ((id, value) :: restLets, restFinal)
            | _ -> (innerLets @ [(id, innerFinal)] @ restLets, restFinal)
        | _ -> ([], expr)
    let (lets0, retExpr0) = deepUnroll body
    // ORDERED CALL ARGUMENTS (gap G79; Codex review of W4B-A, finding 4): a
    // body let's value, or the returned value, that is a call two or more of
    // whose arguments may fail has those arguments bound to lets of their own,
    // in source order, BEFORE any hoisting below -- the loop-app and fresh-pool
    // hoists lift array-valued arguments ahead of the others, so a later
    // argument would otherwise run first (C++ also leaves argument order
    // unspecified). Each argument let then takes its ordinary arm (a fresh-pool
    // call result is registered with the frame there); the call names them.
    // A bare map argument is bound under `|> compute` (a body let must be
    // forced; the call would materialize it anyway).
    // A computed `<$>` stage over an array in the argument slot (gap G590) has no
    // C++ expression either: its call is split even when it is the one argument
    // that may fail.
    let isStageArg (a: IRExpr) = a.IsIRCompute && (Blade.IRLift.arrayStageInPlace a).IsSome
    let argType (a: IRExpr) = if isStageArg a then computedMemberType ctx a else inferExprType a
    let splitOrderedArgs (v: IRExpr) : (IRId * IRExpr) list * IRExpr =
        match v with
        | IRApp (f, args, ty) when callNeedsArgumentOrder ctx args || List.exists isStageArg args ->
            let (pre, args') =
                args |> List.indexed |> List.fold (fun (pre, acc) (k, a) ->
                    if memberMayFail ctx a then
                        let tmp = builder.FreshId()
                        let bound =
                            match a with
                            | IRApplyCombinator _ | IRComposeApply _ -> IRCompute a
                            | a -> a
                        (pre @ [ (tmp, bound) ], acc @ [ IRVar (tmp, argType a) ])
                    // a rebindable name before an argument that may write is
                    // read at its position too (nameReadBeforeLaterWrite: L10,
                    // reviewer N1); the body let of a name is the `auto` alias
                    // of the default arm below, so an array keeps its storage
                    elif nameReadBeforeLaterWrite args k then
                        let tmp = builder.FreshId()
                        (pre @ [ (tmp, a) ], acc @ [ IRVar (tmp, inferExprType a) ])
                    else (pre, acc @ [ a ])) ([], [])
            (pre, IRApp (f, args', ty))
        | v -> ([], v)
    let lets0 = lets0 |> List.collect (fun (id, v) -> let (pre, v') = splitOrderedArgs v in pre @ [ (id, v') ])
    let (retPre, retExpr0) = splitOrderedArgs retExpr0
    let lets0 = lets0 @ retPre
    // Expression-position loop materialization. Synthesized
    // elementwise/broadcast loops (IRApp over IRObjectFor) are statement-
    // shaped: at module level genBinding materializes them, but inside a
    // function body they would otherwise fall through exprToCpp's "loop
    // object used as value" sentinel whenever they sit in return or argument
    // position (`center(a) = a - mymean(a)`, `mymean((a-..)*(b-..))`).
    // Hoist every such application -- and any IRLet chain wrapping one, e.g.
    // the broadcast's hoisted-scalar let -- bottom-up into the flat let list,
    // dependencies first, leaving an IRVar in its place. The let-dispatch
    // below then routes each through genBinding exactly like the
    // IRArrayLit/IRForRange arms. Recursion stays within eager value
    // positions (apps, binops, tuples, unary, index); other shapes keep
    // their existing behavior.
    // SIBLING ORDER of the hoist (LEAD.md L10 / L20, decision-6 reviewer N1):
    // a let hoisted out of a LATER sibling (a checked subscript's `__sub` let,
    // a block operand's statements) runs ahead of the whole statement, so an
    // EARLIER sibling that is a name some assignment rebinds would be read
    // after it -- `arr(swp(q))` read the rebound array. Such a name is bound
    // first, at its own position, when a later sibling's hoisted lets may write
    // (CodeGenExprSupport.nameReadBeforeWrites); its body let is the `auto`
    // alias of the default arm, so an array keeps its storage.
    let orderHoisted (parts: ((IRId * IRExpr) list * IRExpr) list) : (IRId * IRExpr) list * IRExpr list =
        // per part: the values hoisted out of the parts AFTER it
        let hoistedAfter =
            List.tail (List.scanBack (fun (ls: (IRId * IRExpr) list, _: IRExpr) (acc: IRExpr list) -> (ls |> List.map snd) @ acc) parts [])
        let placed =
            List.map2 (fun (ls: (IRId * IRExpr) list, r: IRExpr) (later: IRExpr list) ->
                if not later.IsEmpty && nameReadBeforeWrites r later then
                    let tmp = builder.FreshId()
                    (ls @ [ (tmp, r) ], IRVar (tmp, inferExprType r))
                else (ls, r)) parts hoistedAfter
        (placed |> List.collect fst, placed |> List.map snd)
    // WALKER: whitelist -- hoists IRApp(IRObjectFor) only through eager value positions (let, app, binop, unary, tuple, index); default ([], e) = "not hoisted", safe because the node keeps source order and exprToCppCore renders it or refuses it loudly ("loop object used as value")
    let rec hoistLoopApps (e: IRExpr) : (IRId * IRExpr) list * IRExpr =
        match e with
        | IRLet (id, v, b) ->
            let (lv, v') = hoistLoopApps v
            let (lb, b') = hoistLoopApps b
            (lv @ [(id, v')] @ lb, b')
        | IRApp (IRObjectFor info, args, ty) ->
            let (ls, args') = orderHoisted (args |> List.map hoistLoopApps)
            let tmp = builder.FreshId()
            (ls @ [(tmp, IRApp (IRObjectFor info, args', ty))],
             IRVar (tmp, ty))
        | IRApp (f, args, ty) ->
            // the callee is a sibling too (a rebindable function-typed name)
            (match orderHoisted (([], f) :: (args |> List.map hoistLoopApps)) with
             | (ls, f' :: args') -> (ls, IRApp (f', args', ty))
             | _ -> Blade.Failure.unreachable "function body hoist" "orderHoisted: the callee and its arguments in, as many out")
        | IRBinOp (m, op, l, r, loc) ->
            (match orderHoisted [ hoistLoopApps l; hoistLoopApps r ] with
             | (ls, [ l'; r' ]) -> (ls, IRBinOp (m, op, l', r', loc))
             | _ -> Blade.Failure.unreachable "function body hoist" "orderHoisted: two operands in, two out")
        | IRUnaryOp (op, i) ->
            let (li, i') = hoistLoopApps i
            (li, IRUnaryOp (op, i'))
        | IRTuple es ->
            let (ls, es') = orderHoisted (es |> List.map hoistLoopApps)
            (ls, IRTuple es')
        | IRIndex (a, idxs, ident) ->
            (match orderHoisted (hoistLoopApps a :: (idxs |> List.map hoistLoopApps)) with
             | (ls, a' :: idxs') -> (ls, IRIndex (a', idxs', ident))
             | _ -> Blade.Failure.unreachable "function body hoist" "orderHoisted: the base and its subscripts in, as many out")
        | _ -> ([], e)
    let lets =
        (lets0 |> List.collect (fun (id, v) ->
            let (lv, v') = hoistLoopApps v
            lv @ [(id, v')]))
    let (retLets, retExpr) = hoistLoopApps retExpr0
    let lets = lets @ retLets
    // A composition bound in this body (`let both = f >> g`) is what a stage
    // naming it applies (expandStage), as a module-level one is.
    let ctx =
        match lets |> List.choose (fun (id, v) -> match v with IRCompose _ -> Some (id, v) | _ -> None) with
        | [] -> ctx
        | comps -> { ctx with StageCompositions = comps |> List.fold (fun m (id, v) -> Map.add id v m) ctx.StageCompositions }
    let (lets, retExpr) =
        let (members, value) = computeReturnedWaiting ctx builder.FreshId lets retExpr
        (lets @ members, value)
    // The array members of a returned literal the caller owns, each under a name
    // of its own (gap G715).
    let (lets, retExpr) =
        match tables with
        | Some t when t.OwnsMembers ->
            let (members, literal) = liftReturnedMembers builder.FreshId retExpr
            (lets @ members, literal)
        | _ when returnsStatementMember retExpr ->
            let (members, literal) = liftReturnedMembers builder.FreshId retExpr
            (lets @ members, literal)
        | _ -> (lets, retExpr)
    // Second hoist: FreshPool calls buried in ARGUMENT position (g(f(x))),
    // whose temporaries the scope tracker could otherwise never register.
    // Runs before computeScopeEscapes so the minted lets are in its domain.
    let lets =
        lets |> List.collect (fun (id, v) ->
            let (hv, v') = hoistFreshPoolCallArgs ctx builder v
            hv @ [(id, v')])
    let (retHoist, retExpr) = hoistReturnedCallArgs ctx builder retExpr
    let lets = lets @ retHoist
    let (retNumbers, retExpr) = nameReturnedNumbers ctx builder lets retExpr
    let lets = lets @ retNumbers
    // G190 (e): a body RETURNING a bare range (`function make(n: Int64) =
    // 0..n`) had no rendering (BL7001, "no rule for IRRange in expression
    // position"); a let of one is statement-shaped and handled (the IRRange
    // arm of genFuncBodyScoped), so the range is bound to a let and that is
    // returned -- the same cells, a fresh pool that leaves with the value.
    let (lets, retExpr) =
        match retExpr with
        | IRRange (ixs, _) | IRCompute (IRRange (ixs, _)) ->
            let tmp = builder.FreshId()
            // the materialized cells' ARRAY type (a range's own expression
            // type reads as its element), so the return takes the array arm
            // and the escape analysis lets the pool leave with the value
            let arrTy = mkArrayArrow ixs (IRTScalar ETInt64) None
            (lets @ [ (tmp, retExpr) ], IRVar (tmp, arrTy))
        // A returned `<$>` STAGE over an array (`function s(a, b) = { let c = a
        // <|> b; f <$> c |> compute }`, gap G339) is a statement as well, and its
        // node types as the stage's scalar result: bound to a let, whose arm
        // stores it, and returned under the array's type.
        | IRFunctorMap _ | IRCompute (IRFunctorMap _) when (stagedArrayType ctx retExpr).IsSome ->
            let tmp = builder.FreshId()
            let value = match retExpr with IRCompute _ -> retExpr | e -> IRCompute e
            (lets @ [ (tmp, value) ], IRVar (tmp, (stagedArrayType ctx retExpr).Value))
        // A returned literal with a STRUCT in it that reads a deferred map (`P {
        // v = e }`, `[P { v = e |> compute }]`): the field keeps the storage the
        // map is evaluated into, so the literal is bound to a let that owns it
        // and escapes (the literal copies an array's cells, never a struct's).
        // (one with copied members is evaluated whole before the frees: G640)
        | IRStructLit _ | IRArrayLit _ | IRTuple _
            when not (Map.isEmpty ctx.DeferredComputations)
                 && (copiedChoiceMembers lets retExpr).IsEmpty
                 && existsIRExpr (function IRStructLit _ -> true | _ -> false) retExpr
                 && existsIRExpr (function IRVar (id, _) -> Map.containsKey id ctx.DeferredComputations | _ -> false) retExpr ->
            let tmp = builder.FreshId()
            (lets @ [ (tmp, retExpr) ], IRVar (tmp, inferExprType retExpr))
        | _ -> (lets, retExpr)
    // A body that returns nothing ends in a STATEMENT -- a write, a loop, an `if`
    // or `match` of writes, a call of another such function -- and a statement is
    // a let of the chain: the return arm of a void body emits no text, so a write
    // left there was dropped (`function wr(a: mut T^1, i) = { a(i) = 1.0 }`
    // compiled to an empty function), and an `if` of writes was `return`ed.
    let (lets, retExpr) =
        match retExpr with
        | IRLit IRLitUnit -> (lets, retExpr)
        | IRCompute e when isUnitValue e -> (lets @ [ (builder.FreshId(), e) ], IRLit IRLitUnit)
        | _ when isUnitValue retExpr -> (lets @ [ (builder.FreshId(), retExpr) ], IRLit IRLitUnit)
        | _ -> (lets, retExpr)
    let escapes =
        computeScopeEscapes ctx (FuncScope (if isUnitExpr retExpr then None else Some retExpr)) lets
    let allocDepth = allocScopeDepth ()
    pushAllocScope SFunc escapes
    holdHere lets retExpr
    noteLeavingLets (literalsLeavingScope ctx (FuncScope (if isUnitExpr retExpr then None else Some retExpr)) lets)
    // G190 (b): this body's private forces of module deferred maps declare
    // their holders in ONE C++ scope; track the names so a re-force renames.
    let forceNames = bodyForceNamesCell ()
    let forceNamesBefore = forceNames.Value
    forceNames.Value <- System.Collections.Generic.HashSet<string>() :: forceNamesBefore
    let frame = currentAllocScope ()
    keepGivenUpHere lets escapes (Some retExpr) (fun ret -> computeScopeEscapes ctx (FuncScope ret) lets)
    try
        let lines = genFuncBodyScoped ctx builder names indent sameCell tables lets retExpr
        let lines = givenUpStores indent frame @ lines
        match tables, frame with
        | Some t, Some f when not (isUnitExpr retExpr) ->
            if t.OwnsMembers then noteReturnedPackedMembers t.Function lets retExpr lines
            settleReturnedTable t f lets retExpr lines
        | _ -> lines
    finally
        forceNames.Value <- forceNamesBefore
        truncateAllocScopeStack allocDepth

// Shadow-stack frames: emission markers and panic-reachability resolution
//
// Every emitted function body opens with a `BLADE_FRAME` so a runtime panic
// can print a Blade call stack. The shadow stack is WRITTEN only by
// `blade_rt::Scope`, READ only by `blade_rt::panic`, so a frame is observable
// exactly when a panic is REACHABLE while it's live -- a body reaching no
// panic never appears in a trace, and dropping its frame is invisible.
//
// Worth doing: the frame sits in the hot loop of every inlined arithmetic
// kernel. Measured (ucrt64 g++ 15.2): 1.81 ns/element framed vs 1.24 unframed
// -- the gap is the per-element store to `stack[]`, which the compiler can't
// prove doesn't alias the user pool, blocking vectorization. The 8-lane
// Path B fold calls its kernel wrapper K times per iteration, so a surviving
// frame is paid K times over.
//
// Reachability is a whole-module property, so emission can't decide it
// locally: each body opens with a MARKER carrying its C++ name, and
// `resolveShadowFrames` fixpoints over every emitted bucket, rewriting each
// marker into a `BLADE_FRAME` statement or nothing. genModule/genModuleSplit
// are the only producers and both resolve before returning.
//
// The analysis reads EMITTED TEXT, not the IR, on purpose: this file has 20+
// panic-emitting sites reached through as many paths, and a new one keeps its
// frames automatically instead of needing a mirror-image rule to rot.
//
// A frame that IS observable need not be pushed on the way in. A body whose
// only way to a panic is its OWN failure sites (a checked subscript, an extent
// check: a `blade_rt::panic(` in its text, and no callee that reaches one) is
// LAZY: it gets no `BLADE_FRAME`, and each of its sites is written
// `blade_rt::panic_in(<its frame>, ..)`, which pushes the frame on the failing
// path and reports. The trace is the same, frame for frame: every caller of a
// lazy body keeps its own frame (its callee reaches a panic), and nothing a
// lazy body calls has one. Measured on bench/rvsearch (gap G1157): four small
// functions called at every time step of a filter, 1.12 s to 0.96 s.

/// C++ keywords that are followed by `(` but are not calls.
let private cppNonCallKeywords =
    Set.ofList [ "if"; "for"; "while"; "switch"; "do"; "else"; "return"; "case";
                 "catch"; "throw"; "sizeof"; "alignof"; "decltype"; "noexcept";
                 "and"; "or"; "not"; "new"; "delete" ]

/// Namespaces whose functions this file does not generate, and which therefore
/// cannot reach `blade_rt::panic`. That is a real source-tree invariant, not an
/// assumption: the panic-containment tripwire in tests/Test_Diagnostics.fs
/// fails if any header under src/cpp other than blade_runtime.hpp gains a
/// panic call. `blade_rt::` is deliberately absent -- panic itself lives there.
let private panicFreeNamespaces =
    [ "std::"; "thrust::"; "nested_array_utilities::"; "orbit_wreath_utilities::"
      "blade_linalg::"; "blade_lapack::"; "blade_rand::"; "linearized_storage::"
      "symmetric::"; "antisymmetric::"
      // The panic-free half of the arithmetic contract (exact integer powers,
      // real `^`, the run-time libm); its faulting forms live in blade_rt.
      // Both are in blade_runtime.hpp, whose tripwire (tests/Test_Diagnostics.fs)
      // checks that neither namespace names a panic.
      "blade_arith::"; "blade_libm::"; "blade_own::"
      "blade_dense::"; "blade_fft::"
      // The fold kernels of blade_fold_lanes.hpp (`blade_fold::chain<T, N>::dot`):
      // a header the same tripwire scans. A kernel one of them is handed is
      // written in the calling body, where this scan reads it.
      "blade_fold::" ]

/// Call-shaped tokens in emitted C++: an optionally-qualified `ns::name(`,
/// plus the three spellings that name no identifier before the paren --
/// `f<T>(x)` (template call), `(*fp)(x)` / `g()(x)` (functor call through a
/// value). A LAMBDA HEADER `[&](` is deliberately NOT call-shaped: it
/// defines, it does not call. Its body text is inline in this same scanned
/// body, so a panic inside it is caught by the direct substring check and
/// its calls are collected as this body's callees by this same scan; the
/// escaping-lambda case is covered on the RECEIVING side, where a
/// function-typed parameter forces the frame (shadowFrameOpen). Before the
/// lookbehind, every let-block's IIFE marked its function Unknown, keeping
/// a shadow frame on every block-bodied function -- and the frame's RAII
/// destructor takes a recursive call out of tail position: measured 3.2x on
/// a self-recursive escape-time kernel g++ otherwise turns into a register
/// loop. `table[i](x)` (call through an indexed slot) stays call-shaped.
let private callShapedRe =
    System.Text.RegularExpressions.Regex(
        @"(?<mem>(?:\.|->)\s*)?(?<qual>(?:[A-Za-z_][A-Za-z0-9_]*::)+)?(?<id>[A-Za-z_][A-Za-z0-9_]*)\s*\(|(?<ind>(?:[>)]|(?<!\[&)\])\s*\()",
        System.Text.RegularExpressions.RegexOptions.Compiled)

/// The C++ named casts, through the `(` of their operand. The template
/// argument may itself be a template (`static_cast<std::complex<double>>(`):
/// the lazy run stops at the first `>` that a `(` follows.
let private namedCastRe =
    System.Text.RegularExpressions.Regex(
        @"\b(?:static_cast|reinterpret_cast|const_cast)\s*<[^;(){}]*?>\s*\(",
        System.Text.RegularExpressions.RegexOptions.Compiled)

/// A C cast to a built-in number type, through the `(` of its operand: the
/// extent comparisons are written `(int64_t)(a.extents[0])`. The `)(` reads as
/// a call through a value, and it calls nothing. No value is spelled as one of
/// these types (keywords, and typedef names the name table moves).
let private builtinCastRe =
    System.Text.RegularExpressions.Regex(
        @"\((?:u?int(?:8|16|32|64)_t|size_t|ptrdiff_t|double|float|bool|int|long long)\)\s*\(",
        System.Text.RegularExpressions.RegexOptions.Compiled)

/// The row table of a small array kept in the frame, `__cells_<name>.rows()`
/// (CodeGenSmallStorage): a member of the runtime's blade_fixed_cells. The
/// receiver is an emitter name no user spelling takes (the `__cells_@` family
/// of CodeGenEmitterNames), so this is that member and no field of the program.
let private fixedCellsRowsRe =
    System.Text.RegularExpressions.Regex(
        @"\b__cells_[A-Za-z0-9_]+\.rows\(\)",
        System.Text.RegularExpressions.RegexOptions.Compiled)

/// The end of a lambda written in parentheses and called on the spot with no
/// argument, `([&](){ ..; })()`: the form of a subscript's bounds check. A `}`
/// that closes a block of statements and meets a `)` can only close a lambda
/// (the emitters write no statement expression), and its text is in the
/// scanned body, so the `)()` calls nothing the scan has not read.
let private calledLambdaEndRe =
    System.Text.RegularExpressions.Regex(
        @";\s*\}\s*\)\s*\(\s*\)",
        System.Text.RegularExpressions.RegexOptions.Compiled)

/// A template argument list with no nested list or parenthesis in it,
/// touching the name it follows (the emitters write a comparison with spaces):
/// `chain<double, 4>::dot(` and `allocate<typename promote<double, 2>::type,
/// nullptr>(` are calls of `chain::dot` and `allocate`, removed innermost
/// first. One whose arguments hold a parenthesis stays, and its `>(` reads as
/// a call through a value, as before.
let private templateArgsRe =
    System.Text.RegularExpressions.Regex(
        @"(?<=[A-Za-z0-9_])<[^<>;(){}]*>",
        System.Text.RegularExpressions.RegexOptions.Compiled)

/// The text the call scan reads: the body's CODE (no comment, no literal: a
/// message `"a position outside Epoch (0 .. 199)"` and a note `inner loop (..)`
/// read as calls of `Epoch` and `loop`), with the spellings above that call
/// nothing taken out.
let private frameScanText (body: string) : string =
    let rec noTemplateArgs (t: string) =
        let u = templateArgsRe.Replace(t, "")
        if u.Length = t.Length then t else noTemplateArgs u
    let t = blankCppLiterals body
    // A named cast first: its template argument may itself be a template.
    let t = namedCastRe.Replace(t, "(")
    let t = builtinCastRe.Replace(t, "(")
    let t = fixedCellsRowsRe.Replace(t, "0")
    let t = calledLambdaEndRe.Replace(t, "; } )")
    noTemplateArgs t

/// What one emitted body does that bears on whether its frame is observable.
type private FrameFacts = {
    /// The signature admits an indirect call.
    Forced: bool
    /// The body holds a failure site of its own, a `blade_rt::panic(`.
    Direct: bool
    /// The body calls something this analysis cannot follow, so it must be
    /// assumed to reach a panic.
    Unknown: bool
    /// The other emitted functions the body names, by C++ name.
    Callees: Set<string>
    /// A failure site of the body may run where the body's own frame would not
    /// be the innermost of the running thread: in a closure that copies its
    /// captures (`[=](..)`, `[=, &b = b](..)`: it may outlive the call), or on a
    /// worker of a thread team the body opens. Such a body keeps its frame on
    /// the way in.
    Elsewhere: bool
}

let private noFrameFacts =
    { Forced = false; Direct = false; Unknown = false; Callees = Set.empty; Elsewhere = false }

/// Classify a body's calls. A call is FOLLOWED when it names another emitted
/// function, IGNORED when it lands in a panic-free namespace, is a keyword, or
/// is a hoisted runtime name (CodeGenState.isHoistedRuntimeName), a FAILURE
/// SITE when it is `blade_rt::panic(`, and UNKNOWN otherwise -- an unqualified
/// name this analysis cannot resolve is assumed to reach a panic, because a
/// call through a function-typed parameter (`kern(x, y)`, where `kern` is a
/// `std::function` argument) looks exactly like one and CAN reach a panic in
/// whatever it was bound to. So is every member (`s.f(x)`: a field may hold a
/// function).
///
/// Every emitted function the body NAMES is followed, called there or not: one
/// handed on as a value (`auto k = __lambda_7;`, an argument of a runtime
/// function) is called by whoever received it, under this body's frame.
let private scanBodyCalls (peers: Set<string>) (body: string) : FrameFacts =
    // A named cast (`static_cast<double>(e)`) ends in the `>(` the functor
    // alternative reads as a call through a value, which made every body that
    // converts a number UNKNOWN and kept its frame: phi(i, j) =
    // `static_cast<double>(i - j) / ...` kept a BLADE_FRAME whose stack store,
    // inlined into a domain fold's cell loop, was one of the things stopping
    // g++ from vectorizing it (bench gap G30). A cast calls nothing; its
    // operand stays in the text and is scanned like any other. frameScanText
    // takes it out, with the other spellings that call nothing (gap G1157).
    let text = frameScanText body
    let ms = callShapedRe.Matches text
    let mutable unknown = false
    let mutable direct = false
    for i in 0 .. ms.Count - 1 do
        let m = ms[i]
        if m.Groups["ind"].Success then unknown <- true
        else
            let qual = m.Groups["qual"].Value
            let id = m.Groups["id"].Value
            let isMember = m.Groups["mem"].Success
            if qual <> "" then
                if qual = "blade_rt::" && id = "panic" && not isMember then direct <- true
                elif isMember || not (panicFreeNamespaces |> List.exists (fun ns -> qual.StartsWith ns)) then
                    unknown <- true
            elif isMember then unknown <- true
            elif Set.contains id cppNonCallKeywords then ()
            elif Set.contains id peers then ()
            elif isHoistedRuntimeName id then ()
            else unknown <- true
    let named = System.Collections.Generic.HashSet<string>()
    // (a member of that spelling, `s.base`, is no emitted function)
    let isMemberAt (at: int) =
        let mutable k = at - 1
        while k >= 0 && text[k] = ' ' do k <- k - 1
        k >= 0 && (text[k] = '.' || (text[k] = '>' && k > 0 && text[k - 1] = '-'))
    visitCppIdentifiers text (fun at id ->
        if Set.contains id peers && not (isMemberAt at) then named.Add id |> ignore)
    { Forced = false; Direct = direct; Unknown = unknown; Callees = Set.ofSeq named
      Elsewhere = text.Contains "[=" || text.Contains "#pragma omp" || text.Contains "BLADE_OMP_PARALLEL" }

/// Open an emitted function body with a resolvable shadow-frame marker.
/// `forced` covers what the body text alone cannot see: a function-typed
/// parameter or capture can be CALLED, reaching a panic in a callee this body
/// never names.
let private shadowFrameOpen (funcDef: IRFuncDef) (bodyInd: string) : string list =
    let forced =
        (funcDef.Params |> List.exists (fun p -> match p.Type with FuncElem _ -> true | _ -> false))
        || (funcDef.Captures |> List.exists (fun c -> match c.Type with FuncElem _ -> true | _ -> false))
    // The marker carries the emitted name (the reachability analysis joins
    // it against call sites); the FRAME says the name the program wrote --
    // a specialization or an array instance prints as its declaration
    // (IRCallable.SourceName), exactly as the interpreter's frame does.
    // A kernel-invariant hoist helper whose kernel this lane INLINES per cell
    // (IRCallable.HoistFrame = Some false) is inline code moved out of the
    // nest, so it never pushes a frame (flag `N`: the body is still scanned,
    // the statement always dropped; gap G151).
    let flag =
        if funcDef.HoistFrame = Some false then "N"
        elif forced then "1"
        else "0"
    [ sprintf "%s%s %s %s BLADE_FRAME(\"%s\", nullptr, 0);"
        bodyInd frameMarkBegin (sanitizeCppName funcDef.Name)
        flag (cppStrEscape funcDef.SourceName) ]

/// Close a marked body. Delimiting the body explicitly keeps the scan exact:
/// without it a body would run to the next marker and pick up the following
/// function's signature line as a phantom call.
let private shadowFrameClose (bodyInd: string) : string list = [bodyInd + frameMarkEnd]

/// The frame's name as the C++ literal a marker's statement carries
/// (`BLADE_FRAME("<name>", nullptr, 0);`), quotes included.
let private frameNameLiteral (statement: string) : string option =
    let head = "BLADE_FRAME("
    let tail = ", nullptr, 0);"
    let s = statement.Trim()
    if s.StartsWith head && s.EndsWith tail && s.Length > head.Length + tail.Length
    then Some (s.Substring(head.Length, s.Length - head.Length - tail.Length))
    else None

/// `line` with each of its failure sites pushing the frame `name` (a C++
/// literal) first: `blade_rt::panic(` becomes `blade_rt::panic_in(<name>, `.
/// Only in code: a string that spells a panic call is the program's text.
let private pushFrameAtFailureSites (name: string) (line: string) : string =
    if not (line.Contains "blade_rt::panic(") then line else
    let qualifier = "blade_rt::"
    let sites = ResizeArray<int>()
    visitCppIdentifiers line (fun at id ->
        if id = "panic" && at >= qualifier.Length
           && System.String.CompareOrdinal(line, at - qualifier.Length, qualifier, 0, qualifier.Length) = 0
           && at + id.Length < line.Length && line[at + id.Length] = '(' then sites.Add at)
    let sb = System.Text.StringBuilder(line)
    for at in Seq.rev sites do
        sb.Remove(at, "panic(".Length).Insert(at, $"panic_in({name}, ") |> ignore
    sb.ToString()

/// Resolve every frame marker in `buckets`: compute panic reachability over the
/// emitted call graph, then give each body its `BLADE_FRAME` statement (a
/// callee of it reaches a panic), or its frame at its own failure sites (only
/// they do: a LAZY body), or nothing (no panic is reachable), dropping every
/// marker. Buckets are analyzed together and rewritten separately, because a
/// file-scope function and a main-local lambda land in different ones but call
/// each other.
let private resolveShadowFrames (buckets: string list list) : string list list =
    // Pass 1: carve out each marked body and record its name and whether its
    // signature forces the frame.
    let facts = System.Collections.Generic.Dictionary<string, FrameFacts>()
    let bodies = ResizeArray<string * string>()   // name, body text
    for bucket in buckets do
        let mutable current : (string * bool * ResizeArray<string>) option = None
        for line in bucket do
            let t = line.TrimStart()
            if t.StartsWith frameMarkBegin then
                let parts = t.Split([|' '|], 4)
                // parts = [| marker; cppName; forcedFlag; statement |]
                if parts.Length = 4 then current <- Some (parts[1], parts[2] = "1", ResizeArray())
            elif t.StartsWith frameMarkEnd then
                match current with
                | Some (name, forced, acc) ->
                    bodies.Add((name, String.concat "\n" acc))
                    // MERGE, never overwrite: two emitted functions can share a
                    // C++ name (a file-scope one and a main-local one, or two
                    // modules merged). A call site naming it might reach either,
                    // so the node must carry the union of what both do -- taking
                    // just the last would let a panic-free twin drop the frame
                    // off a body that panics.
                    let prev = match facts.TryGetValue name with | true, p -> p | _ -> noFrameFacts
                    facts[name] <- { prev with Forced = prev.Forced || forced }
                    current <- None
                | None -> ()
            else
                match current with
                | Some (_, _, acc) -> acc.Add line
                | None -> ()
    // Pass 2: classify calls now that every emitted name is known.
    let peers = facts.Keys |> Set.ofSeq
    for (name, body) in bodies do
        let scan = scanBodyCalls peers body
        let f = facts[name]
        // Union here too, for the shared-name case (see pass 1).
        facts[name] <- { f with Direct = f.Direct || scan.Direct
                                Unknown = f.Unknown || scan.Unknown
                                Callees = Set.union f.Callees scan.Callees
                                Elsewhere = f.Elsewhere || scan.Elsewhere }
    // The least set holding `seed` and every function that names a member.
    let closure (seed: FrameFacts -> string -> bool) =
        let found = System.Collections.Generic.HashSet<string>()
        for KeyValue(name, f) in facts do
            if seed f name then found.Add name |> ignore
        let mutable changed = true
        while changed do
            changed <- false
            for KeyValue(name, f) in facts do
                if not (found.Contains name) && f.Callees |> Set.exists found.Contains then
                    found.Add name |> ignore
                    changed <- true
        found
    // Pass 3: least fixpoint of `reaches(f) = forced(f) || unknown(f) ||
    // direct(f) || exists g in callees(f). reaches(g)`: a panic is reachable
    // while f runs. A function that only recurses into itself does not force
    // its own frame.
    let reaches = closure (fun f _ -> f.Forced || f.Unknown || f.Direct)
    // The functions under which a recursion may run. A stack overflow reports
    // the innermost frame the shadow stack holds (blade_runtime.hpp, BL8017),
    // so a body that may be that frame keeps it on the way in.
    let recurses = closure (fun f name -> f.Callees.Contains name)
    // A LAZY body: every panic it reaches is a failure site of its own text,
    // run by the thread that runs the body, while the body runs.
    let isLazy (name: string) =
        match facts.TryGetValue name with
        | true, f ->
            f.Direct && not f.Forced && not f.Unknown && not f.Elsewhere
            && not (recurses.Contains name) && not (f.Callees |> Set.exists reaches.Contains)
        | _ -> false
    // Pass 4: rewrite.
    buckets
    |> List.map (fun bucket ->
        let out = ResizeArray<string>()
        // the frame the failure sites of the body being written push
        let mutable atSites : string option = None
        for line in bucket do
            let t = line.TrimStart()
            if t.StartsWith frameMarkBegin then
                atSites <- None
                let parts = t.Split([|' '|], 4)
                if parts.Length = 4 && parts[2] <> "N" && reaches.Contains (parts[1]) then
                    match (if isLazy (parts[1]) then frameNameLiteral (parts[3]) else None) with
                    | Some name -> atSites <- Some name
                    | None -> out.Add (line.Substring(0, line.Length - t.Length) + parts[3])
            elif t.StartsWith frameMarkEnd then atSites <- None
            else
                match atSites with
                | Some name -> out.Add (pushFrameAtFailureSites name line)
                | None -> out.Add line
        List.ofSeq out)

/// Does the emitted text spell the identifier `name`?
let private spellsIdentifier (name: string) (text: string) : bool =
    let found = ref false
    if text.Contains(name, System.StringComparison.Ordinal) then
        visitCppIdentifiers text (fun _ id -> if id = name then found.Value <- true)
    found.Value

/// A lifted callable's CAPTURE PARAMETERS, as (C++ type, name) pairs, in the
/// order every call site forwards them (`captureForwardArgs`): the captures,
/// then the grouped captures' gk side-state pairs. ONE rendering for the
/// three places that declare them -- a file-scope definition (genFuncDef),
/// its forward declaration (genForwardDecl) and a main-local closure
/// (genFuncDefAsLambda) -- so a call site cannot disagree with any of them.
///
/// Captures are passed by reference so mutation propagates and lifetimes tie
/// to the wrapper's `[&]` capture at the use site: `T&` for plain types,
/// `Array<T, N>&` for arrays. A GROUPED capture (a `group_by` result -- see
/// the grouped-capture forwarding block) is typed as the row-pointer table it
/// actually is, `Array<T*, 1>&`; the IR rank-2 rendering would not bind to
/// the call site's value. Function-typed captures use `const
/// std::function<...>&`: Blade's top-level `function name(args) = body` emits
/// an ordinary C++ function, whose name denotes a function reference, not a
/// std::function value -- a non-const reference param can't bind to that
/// rvalue, but a const reference can.
///
/// Every other non-array capture is `const T&` for the same reason (gap G932):
/// a kernel's parameter is spelled as the cell it stands for, which the flat and
/// tiled nests read through a `const T*`, and may be a computed cell, an rvalue.
/// Only a binding some assignment REBINDS (computeReboundVarIds) is `T&`, a function
/// variable too: the write goes through it, and such a binding is always a variable
/// (letDeclType).
let private captureParamDecls (caps: CaptureInfo list) : (string * string) list =
    let rebound = (reboundVarIdsCell ()).Value
    let one (cap: CaptureInfo) =
        match cap.Type with
        | ArrayElem arr when (groupedCaptureGkOf cap).IsSome ->
            ($"Array<{(elemTypeToCpp arr.ElemType)}*, 1>&", cap.Name)
        | ArrayElem arr -> ($"{(cppArrayTypeStr arr)}&", cap.Name)
        | _ when Set.contains cap.Id rebound -> ($"{(irTypeToCpp cap.Type)}&", cap.Name)
        | _ -> ($"const {(irTypeToCpp cap.Type)}&", cap.Name)
    // a deferred-module-value MARKER is no parameter (L22 (3); captureForwardArgs
    // forwards none): the body evaluates the map privately
    let caps = caps |> List.filter (fun c -> not (isDeferredCaptureMarker c.Id))
    (caps |> List.map one) @ gkSidecarParams caps @ framePoolsParam caps

/// A callable body's deferred maps: its deferred-module-value MARKER captures (L22 (3))
/// are the module's deferred values in the body too, whatever main has stored by
/// the time the body is emitted: the body evaluates them privately where its
/// executing statement uses them -- the named-function body path (genFuncBodyScoped's
/// statement pre-pass, a fused fold, the read helpers).
let private withDeferredCaptureMarkers (caps: CaptureInfo list) (deferred: Map<IRId, IRExpr>) : Map<IRId, IRExpr> =
    // a marker alias (`let a = g`) brings its source, also a marker
    let rec add (d: Map<IRId, IRExpr>) (id: IRId) =
        match deferredCaptureValue id with
        | Some v when not (Map.containsKey id d) ->
            let d = Map.add id v d
            (match v with IRVar (src, _) -> add d src | _ -> d)
        | _ -> d
    caps |> List.fold (fun d c -> add d c.Id) deferred

/// The C++ names of a function's PARAMETERS (gap G224). A parameter is
/// spelled by its source name unless that name is also the C++ name of a
/// DIFFERENT binding the body reads -- directly, or as a capture of a
/// callable it names (a resolve-at-apply kernel lambda `lambda(x) -> x *
/// scale` inlined into `function apply(scale: Float64, ..)`, or a default
/// argument such a lambda elaborates): the inlined kernel spells its capture
/// by NAME, so the parameter shadowed the module binding and the C++ lane
/// read the parameter where the LLVM lane and the interpreter read the
/// binding visible at the lambda's definition. Such a parameter is renamed
/// `<name>__p<id>`, so every reference resolves by binding identity.
let private paramCppNames (ctx: CodeGenContext) (funcDef: IRFuncDef) : Map<IRId, string> =
    let paramIds = funcDef.Params |> List.map _.VarId |> Set.ofList
    let pnames = funcDef.Params |> List.map _.Name |> Set.ofList
    let clashing = ctx.VarNames |> Map.filter (fun id n -> pnames.Contains n && not (paramIds.Contains id))
    let plain = funcDef.Params |> List.map (fun p -> (p.VarId, p.Name)) |> Map.ofList
    if clashing.IsEmpty then plain else
    let refs = System.Collections.Generic.HashSet<IRId>()
    let seen = System.Collections.Generic.HashSet<IRId>()
    let rec walk (e: IRExpr) =
        iterIRExpr (fun n ->
            match n with
            | IRVar (id, _) ->
                refs.Add id |> ignore
                (match resolveCallable n with
                 | Some cl when seen.Add cl.Id ->
                     for cap in cl.Captures do refs.Add cap.Id |> ignore
                     walk cl.Body
                 | _ -> ())
            | _ -> ()) e
    walk funcDef.Body
    funcDef.Params
    |> List.map (fun p ->
        let shadows = clashing |> Map.exists (fun id n -> n = p.Name && refs.Contains id)
        (p.VarId, (if shadows then avoidUserSpelled $"{p.Name}__p{p.VarId}" else p.Name)))
    |> Map.ofList

/// Render a function's body with the `frame_pools` it hands arrays to (Facts.ClosedFrames,
/// CodeGenLoopNest.holdPinned): its own, declared ahead of the body when something names
/// it, or its maker's, which a closure gets as an argument. The destructor frees them
/// after the returned value is made; a returned array is taken out first.
let private withFramePools (funcDef: IRFuncDef) (retType: string) (ind: string) (render: unit -> string list) : string list =
    let facts = (emission ()).Facts
    let scope = (emission ()).Scope
    let returned = match funcDef.RetType with IRTInfer _ -> inferExprType funcDef.Body | t -> t
    let handed = funcDef.Captures |> List.choose (fun c -> facts.FrameTargets.Value |> Map.tryFind c.Id)
    let handsUp = facts.HandsUp.Value.Contains funcDef.Id
    let shared = facts.ClosureFrames.Value.Contains funcDef.Id
    let foreign = shared && holdsForeignClosures funcDef.Body
    // (the caller's holder takes them)
    let caller = if handsUp then ", __fr_caller" else ""
    let pools : FramePools option =
        // (what a closure returns is its caller's to free, and stays out of its maker's pools)
        if not handed.IsEmpty then Some { AnyShape = handed |> List.forall id; HandsUp = false; Shared = false; Holder = OtherHolder; Chain = Set.empty; BodyOpen = true; Held = Set.empty; Reports = [] }
        elif facts.ClosedFrames.Value.Contains funcDef.Id || handsUp || shared then
            Some { AnyShape = isUnitExpr funcDef.Body || holdsNoDenseArray returned; HandsUp = handsUp; Shared = shared; Holder = (if shared || handsUp then OtherHolder else StackHolder); Chain = Set.empty; BodyOpen = false; Held = Set.empty; Reports = [] }
        else None
    let saved = scope.FramePools
    scope.FramePools <- pools
    let body = try render () finally scope.FramePools <- saved
    settleFramePools pools
    noteReturnedPacked funcDef body
    // the arrays of the value `e`, as statements that leave them to the caller
    let rec leaves (e: string) (t: IRType) : string list =
        match stripUnits t with
        | ty when namesNoStorage false ty -> []
        | ArrayElem at when shared ->
            let whole = if isFreeableKeyedArrayType at || isTwoLevelRagged at then "leave_whole_shared" else "leave_shared"
            [ $"""{ind}__fr_pools->{whole}(__fr_own, {e}, {if handsUp then "__fr_caller" else "nullptr"});""" ]
        | ArrayElem at when isFreeableKeyedArrayType at || isTwoLevelRagged at -> [ $"{ind}__fr_pools->leave_whole({e}{caller});" ]
        | ArrayElem _ -> [ $"{ind}__fr_pools->leave({e}{caller});" ]
        | FuncElem _ when foreign -> [ $"{ind}{e} = nested_array_utilities::keep_alive({irTypeToCpp t}({e}), __fr_own);" ]
        | IRTTuple ts -> ts |> List.mapi (fun i t -> leaves $"std::get<{i}>({e})" t) |> List.concat
        | IRTNamed n ->
            IR.tryLookupStructFieldsByName n |> Option.defaultValue []
            |> List.collect (fun (f, t) -> leaves $"{e}.{fieldCppName f}" t)
        | _ -> []
    if pools.IsNone || not handed.IsEmpty || not (body |> List.exists (fun l -> spellsIdentifier "__fr_pools" l || spellsIdentifier "__fr_own" l)) then body
    else
        recordCodegenDecision "frame-pools" funcDef.SourceName Blade.Effects.Applied
            ("arrays that an assignment, a view or a closure of the call may name after the statement that made them are freed when the call ends"
             :: (if shared then [ "a closure it returns may read them after that: the closures share them, and the last copy frees them" ] else [])
             @ (if handsUp then [ "what it returns may be an array of the call or one handed in, and no rule tells the caller which: each array of the call that leaves is handed to the caller's holder, which frees it" ] else []))
        let last = List.last body
        let exit = last.Trim()
        let body =
            if exit.StartsWith "return " && not (isUnitExpr funcDef.Body) && not (leaves "" returned).IsEmpty then
                let value = exit.Substring("return ".Length).TrimEnd(';')
                (body |> List.take (body.Length - 1))
                @ [ $"{ind}{retType} __fr_value = {value};" ] @ leaves "__fr_value" returned @ [ $"{ind}return __fr_value;" ]
            else body
        (if shared then
            [ $"{ind}const auto __fr_own = std::make_shared<nested_array_utilities::frame_pools>();   // shared with the closures made here"
              $"{ind}auto* const __fr_pools = __fr_own.get();" ]
         else
            // (StackHolder: the one holder whose arrays may live in the frame)
            [ $"{ind}nested_array_utilities::frame_pools __fr_held;"
              $"{ind}auto* const __fr_pools = &__fr_held;" ])
        @ body

/// The body of a library kernel that has a NATIVE one (IRCallable.NativeBody: `m.inv`,
/// `m.det`, `m.cholesky`, `m.qr`, and the transforms of `spectra`): a call into
/// blade_dense.hpp or blade_fft.hpp, in place of the Blade source that defines the
/// kernel. Taken in licensed builds only, and never under `where repro`: the two
/// agree to rounding. The interpreter and the LLVM lane always run the source.
///
/// The lines have the shape every array-returning body has (one `allocate`d pool a
/// result, returned by name), so the passes over the finished text treat them alike.
/// A solver of size 8 or less goes to the straight-line form (`blade_dense::fixed`).
let private nativeFuncBody (builder: IRBuilder) (funcDef: IRFuncDef) (names: Map<IRId, string>) (ind: string) : string list option =
    let sizes =
        match funcDef.Params with
        | [ { Type = ArrayElem at } ] ->
            at.IndexTypes |> List.map (fun ix ->
                match ix.Extent with
                | IRLit (IRLitInt n) when ix.Rank = 1 && ix.IxKind = IxKPlain -> n
                | _ -> 0L)
        | _ -> []
    match funcDef.NativeBody, funcDef.Params with
    | Some kernel, [ p ] when nativeBodiesEnabled () && not funcDef.IsRepro && not sizes.IsEmpty && List.forall (fun n -> n > 0L) sizes ->
        let real = match p.Type with ArrayElem at when at.ElemType = IRTScalar ETFloat32 || at.ElemType = IRTScalar ETComplex64 -> "float" | _ -> "double"
        let a = Map.tryFind p.VarId names |> Option.defaultValue (sanitizeCppName p.Name)
        let result (elem: string) (dims: int64 list) =
            let name = $"__ret{builder.FreshId()}"
            let text = dims |> List.map string |> String.concat ", "
            (name, [ $"{ind}static constexpr const size_t {name}_extents[{dims.Length}] = {{ {text} }};"
                     denseDecl ind elem (dims.Length) name ($"{name}_extents") ])
        let pool (name: string) = $"nested_array_utilities::pool_base({name}.data)"
        // a solver call up to its first argument, the matrix as its row pointers
        let solver (n: int64) (f: string) =
            if n <= 8L then $"blade_dense::fixed::{f}<{n}, {real}>({tableOf a}" else $"blade_dense::{f}<{real}>({n}UL, {tableOf a}"
        // The kernel reports a refusal by its result, and it is raised here, with the location `at`.
        let refusing (n: int64) (call: string) (code: string, message: string, at: string) =
            let (r, decl) = result real [ n; n ]
            decl @ [ $"{ind}if (!{call}, {pool r})) {{ blade_rt::panic(\"{code}\", \"{message}\", {at}); }}"
                     $"{ind}return {r};" ]
        // The refusal the defining source writes itself (`sConverged`): its code, its text and its call site's line, so
        // the two definitions abort with the same report.
        let sourceRefusal () =
            let mutable found = None
            iterIRExpr (function
                | IRConstraintCheck (_, code, message, span) when found.IsNone -> found <- Some (code, message, panicSpanArgs span)
                | _ -> ()) funcDef.Body
            found
        // a transform: the tables of its length are built once per site
        let transform (planType: string) (dir: string) (elem: string) =
            let (r, decl) = result elem sizes
            let args = sizes |> List.map (fun n -> $"{n}UL") |> String.concat ", "
            decl @ [ $"{ind}static const blade_fft::{planType}<{real}> __plan({args});"
                     $"{ind}__plan.{dir}({tableOf a}, {tableOf r});"
                     $"{ind}return {r};" ]
        let body =
            match kernel, sizes with
            | "det", [ m; n ] when m = n -> Some [ $"""{ind}return {solver n "det"});""" ]
            | "inv", [ m; n ] when m = n ->
                // (raised in the source by the `lu` inside, at the declaration this copy was made for: Lowering.placeRoutines)
                Some (refusing n (solver n "inverse") ("BL8007", "lu(A): the matrix is SINGULAR -- LU factorization found an exactly-zero pivot", declPanicArgs ()))
            | "cholesky", [ m; n ] when m = n -> sourceRefusal () |> Option.map (refusing n $"blade_dense::cholesky<{real}>({n}UL, {tableOf a}")
            | "qr", [ m; n ] ->
                let (q, qDecl), (r, rDecl) = result real [ m; min m n ], result real [ min m n; n ]
                Some (qDecl @ rDecl
                      @ [ $"{ind}blade_dense::qr<{real}>({m}UL, {n}UL, {tableOf a}, {pool q}, {pool r});"
                          $"{ind}return std::make_tuple({q}, {r});" ])
            | "fft", [ _ ] -> Some (transform "real_plan" "forward" $"std::complex<{real}>")
            | "ifft", [ _ ] -> Some (transform "real_plan" "inverse" real)
            | "fft2", [ _; _ ] -> Some (transform "plane_plan" "forward" $"std::complex<{real}>")
            | "ifft2", [ _; _ ] -> Some (transform "plane_plan" "inverse" real)
            | _ -> None
        body |> Option.iter (fun _ ->
            let spectral = kernel.EndsWith "fft" || kernel.EndsWith "fft2"
            (if spectral then fftUsedCell () else denseUsedCell ()).Value <- true
            let shape = sizes |> List.map string |> String.concat " x "
            let header = if spectral then "blade_fft.hpp" else "blade_dense.hpp"
            recordCodegenDecision "native-body" funcDef.SourceName Blade.Effects.Applied
                [ $"{kernel} of {shape}: {header} in place of the defining source (licensed build; the interpreter runs the source)" ])
        body
    | _ -> None

let rec genFuncDef (ctx: CodeGenContext) (builder: IRBuilder) (funcDef: IRFuncDef) : string list * CodeGenContext =
    // A body the closed-form domain cell loops reach renders `Float64(x)` of
    // an Int64 as the vectorizable split; every other body the plain cast
    // (CodeGenExprSupport, "WHERE `Float64(x)` of an Int64 takes the split").
    withI64SplitScope (i64SplitReaches funcDef.Id) (fun () -> genFuncDefCore ctx builder funcDef)

and private genFuncDefCore (ctx: CodeGenContext) (builder: IRBuilder) (funcDef: IRFuncDef) : string list * CodeGenContext =
    let ind = indentStr ctx
    let bodyInd = ind + "    "

    // Array parameters are wrappers. Body reads shape via
    // `<name>.extents[d]`, `<name>.lens[d]`, `<name>.offsets[d]`. No need
    // for separate body-level aliases -- the wrapper IS the binding.
    let paramStr (name: string) (ty: IRType) : string =
        match ty with
        | ArrayElem arr -> $"{(cppArrayTypeStr arr)} {name}"
        | _ -> $"{(irTypeToCpp ty)} {name}"
    let pnames = paramCppNames ctx funcDef
    let regularParams = funcDef.Params |> List.map (fun p -> paramStr (pnames[p.VarId]) p.Type)
    // Captures are appended after the regular params (captureParamDecls).
    let captureParams = (captureParamDecls funcDef.Captures @ rowDestParams funcDef.Id @ handUpParams funcDef.Id) |> List.map (fun (t, n) -> $"{t} {n}")
    let paramList = (regularParams @ captureParams) |> String.concat ", "

    // Use declared return type, or infer from body as fallback
    let retType = 
        match funcDef.RetType with
        | IRTInfer _ -> irTypeToCpp (inferExprType funcDef.Body)  // Should not happen with typed IR
        | ArrayElem arr -> cppArrayTypeStr arr
        | t -> irTypeToCpp t

    // Build name map: regular params + captures both contribute, so the
    // body's IRVar references to captured variables resolve to the same
    // C++ name the signature declared.
    let bodyNames =
        funcDef.Params
        |> List.fold (fun m p -> Map.add p.VarId (pnames[p.VarId]) m) ctx.VarNames
    let bodyNames =
        withCaptureNames CapturesAreParameters funcDef.Captures bodyNames

    // Generate proper C++ function
    let safeName = sanitizeCppName funcDef.Name
    // Grouped captures: seed the body context so the peels resolve per-row
    // lengths through the forwarded `__gk<id>__*` params exactly as they
    // resolve them in the frame that built the group (grouped-capture
    // forwarding, requirement 3).
    //
    // The stem is ALWAYS `__gk<id>` here, because that is what
    // `gkSidecarParams` names the params this signature declares. It used to
    // be `gkSidecarStem ctx.VarNames gkId`, which only lands on `__gk<id>`
    // when the gk is absent from the name map -- true for a gk local to an
    // enclosing function, false for a MODULE-level one, which the map spells
    // `seg`. Then the body read `seg__ngroups`, a main() local this free
    // function cannot see, while the forwarded `__gk<id>__ngroups` sat unused.
    let bodyCtx =
        funcDef.Captures
        |> List.fold (fun c cap ->
            match groupedCaptureGkOf cap with
            | Some gkId ->
                { c with GroupedArrays = Map.add cap.Name $"__gk{gkId}" c.GroupedArrays }
            | None -> c)
            // The body's parameters, for the co-iteration extent guard
            // (CodeGenContext.ParamIds). A CAPTURE arrives as a parameter the
            // caller materialized (every call site forces a deferred capture
            // before forwarding it by name), so inside the body it is a stored
            // array, not the module's deferred computation: a fold in the body
            // must read it, never re-force it into a temporary of the body's
            // own (which would spell the producer's module-level inputs).
            { ctx with
                ParamIds = funcDef.Params |> List.map _.VarId |> Set.ofList
                MemoCallable = Some funcDef.Id
                DeferredComputations =
                    funcDef.Captures |> List.fold (fun d cap -> Map.remove cap.Id d) ctx.DeferredComputations
                    |> withDeferredCaptureMarkers funcDef.Captures }
    // A captured GROUPING (`group_keys` / `segments` / `tiles` ...) is refused
    // rather than emitted into g++'s "was not declared in this scope". The
    // binding is an opaque `void*` sentinel whose state lives in locals named
    // after it (`<gk>__ngroups`, `__offsets`, `__perm`, `__at`, grid bounds)
    // in the scope that bound it, and a body can only use a grouping through
    // that state (`group_by(x, gk)`, the gk accessors) -- so a free function
    // capturing one has never compiled, called or not, and refusing it takes
    // nothing that worked. A captured group_by RESULT is different and fine:
    // its row table is a real value and its gk's ngroups/offsets are
    // forwarded (grouped-capture forwarding, seeded above).
    //
    // A named function using a grouping works, because it is emitted as a
    // `[&]` closure in main() (genFuncDefAsLambda) that resolves the state by
    // name. A lifted kernel is main-local only when it calls something that
    // is (computeMainLocalFuncIds); its captures, a grouping's included, are
    // otherwise forwarded to a file-scope function, which is the case refused
    // here. Both steers in the message compile and run.
    //
    // NOT refused here: a captured STREAMED variable. A lifted function that
    // merely receives it as `Array<T, N>& A` compiles, and is dead code
    // whenever the consumer inlines the kernel (the streamed halo stencil) --
    // what breaks is a CALLER that names the never-materialized `A`, which is
    // a different site.
    let unforwardableCaptureRefusal =
        funcDef.Captures |> List.tryPick (fun cap ->
            match cap.Type with
            | IRTGroupKeys _ ->
                let outer = captureForwardName ctx.VarNames cap
                Some ($"a kernel body captures the grouping '{outer}', but the body is compiled as a separate "
                      + "C++ function and a grouping's state lives in locals named after its binding "
                      + $"(`{outer}__ngroups`, `{outer}__offsets`, ...) that the function cannot see. Group "
                      + $"outside the kernel (`let g = group_by(x, {outer})`) and use `g` inside it -- a "
                      + "group_by result IS forwarded, and grouping once beats regrouping on every "
                      + "iteration -- or move the body into a named function")
            | _ -> None)
    // A captured `.stream` variable IS an array in this body -- the signature
    // receives it as a parameter -- so it reads by name here, and no
    // stream-eligible consumer in the body may take the store-reading route
    // (whose state is main() locals). What cannot work is FORWARDING it from
    // a scope that never materialized it; captureForwardArgs refuses that at
    // the call site. A lifted kernel whose consumer inlines it instead (the
    // streamed halo stencil) is dead code and costs nothing.
    let streamedCaptureNames = funcDef.Captures |> List.choose (fun c -> streamedBindingName c.Id)
    use _captureMask = maskStreamedNames streamedCaptureNames
    // every capture is a PARAMETER of this body: a deferred map it captures is
    // declared here under its forwarded name (gap G279's sentinel must not fire)
    use _deferredMask = maskDeferredNames (funcDef.Captures |> List.collect (fun cap -> [ captureForwardName ctx.VarNames cap; cap.Name ]))
    let bodyCtx =
        { bodyCtx with
            StreamedArrays = streamedCaptureNames |> List.fold (fun m n -> Map.remove n m) bodyCtx.StreamedArrays }
    // `where repro`: the body emits inside the routing veto scope (no
    // BLAS/LAPACK/cuBLAS classification while depth > 0), and the definition
    // carries BLADE_REPRO_FN (noinline + fp-contract off on GCC). try/finally
    // so a codegen exception cannot leave the scope stuck on.
    // Scratch reuse: the plan's donor for THIS body's return position, read
    // by genFuncBody's return arm; cleared after so no other body sees it.
    Blade.OptimizePlans.PoolReuseTable.setCurrentReturnDonor (if (rowDestParams funcDef.Id).IsEmpty then Blade.OptimizePlans.PoolReuseTable.tryReturnDonor funcDef.Id else None)
    // PM03 same-cell return (A06): the shared certificate over THIS original
    // callable, read only by this ordinary function return (every other body
    // renderer passes None). An array return with a generic return donor is
    // the generic path's; any other array return records why it declines.
    let sameCell =
        match funcDef.RetType with
        | ArrayElem _ when (Blade.OptimizePlans.PoolReuseTable.tryReturnDonor funcDef.Id).IsNone && unforwardableCaptureRefusal.IsNone
                           && (rowDestParams funcDef.Id).IsEmpty ->
            let callables = (IR.currentAnalysisCtx ()).Callables
            match Blade.SameCellReturn.certify callables (Blade.SameCellReturn.reachesSelf callables) funcDef with
            | Error why ->
                recordSameCellCpp funcDef.SourceName funcDef.Id (Blade.Effects.Declined why) []
                None
            | Ok proof when proof.Function = funcDef.Id && proof.Body = funcDef.Body ->
                Some { Proof = proof; Subject = funcDef.SourceName; Decided = ref false }
            | Ok _ ->
                recordSameCellCpp funcDef.SourceName funcDef.Id (Blade.Effects.Declined "the certificate belongs to a different function/body") []
                None
        | _ -> None
    let bodyStmts =
      withFramePools funcDef retType bodyInd (fun () ->
        try
            match unforwardableCaptureRefusal with
            | Some msg -> codegenError ctx bodyInd msg
            | None ->
            if funcDef.IsRepro then
                (Blade.LinAlgPatterns.reproScopeDepth ()).Value <-
                    (Blade.LinAlgPatterns.reproScopeDepth ()).Value + 1
                let attr = (emission ()).Unit.ReproAttrDepth
                attr.Value <- attr.Value + 1
                try genFuncBodyWith bodyCtx builder bodyNames bodyInd sameCell (returnedTablesOf funcDef.Id) funcDef.Body
                finally
                    attr.Value <- attr.Value - 1
                    (Blade.LinAlgPatterns.reproScopeDepth ()).Value <-
                        (Blade.LinAlgPatterns.reproScopeDepth ()).Value - 1
            else
                match nativeFuncBody builder funcDef bodyNames bodyInd with
                | Some lines -> lines
                | None -> genFuncBodyWith bodyCtx builder bodyNames bodyInd sameCell (returnedTablesOf funcDef.Id) funcDef.Body
        finally Blade.OptimizePlans.PoolReuseTable.setCurrentReturnDonor None)
    // a certified body whose return arm was never reached (an emitted spine
    // the frame did not render as certified) records its decline here
    (match sameCell with
     | Some cand when not cand.Decided.Value ->
         recordSameCellCpp cand.Subject cand.Proof.Function (Blade.Effects.Declined "the certified return arm was not reached by the emitted body") []
     | _ -> ())
    // Shadow-stack frame: named as the Blade function so a runtime
    // panic prints a Blade call stack. file/line are nullptr/0 because
    // IRCallable carries no span (adding one touches TypeCheck.fs's IRCallable
    // constructions) -- the function name is the main win. Host-only via the
    // BLADE_FRAME macro's CUDA guard.
    // Emitted as a MARKER, not the statement: whether this body can reach a
    // panic depends on what its callees do. resolveShadowFrames settles it.
    let reproAttr = if funcDef.IsRepro then "BLADE_REPRO_FN " else ""
    let reproNote =
        if funcDef.IsRepro
        then [$"{bodyInd}// [repro] contraction off, noinline; library routing and reorder licences vetoed in this body"]
        else []
    let code =
        [$$"""{{ind}}{{reproAttr}}{{retType}} {{safeName}}({{paramList}}) {"""]
        @ reproNote
        @ shadowFrameOpen funcDef bodyInd
        @ bodyStmts
        @ shadowFrameClose bodyInd
        @ [$"{ind}}}"]

    let ctx' = addVarName funcDef.Id funcDef.Name ctx
    (code, ctx')

/// Generate a function as a C++ lambda (for functions that capture module-level bindings)
let rec genFuncDefAsLambda (ctx: CodeGenContext) (builder: IRBuilder) (funcDef: IRFuncDef) : string list * CodeGenContext =
    // Same split scope as genFuncDef.
    withI64SplitScope (i64SplitReaches funcDef.Id) (fun () -> genFuncDefAsLambdaCore ctx builder funcDef)

and private genFuncDefAsLambdaCore (ctx: CodeGenContext) (builder: IRBuilder) (funcDef: IRFuncDef) : string list * CodeGenContext =
    let ind = indentStr ctx

    // Array params are wrappers; same approach as genFuncDef.
    let pnames = paramCppNames ctx funcDef
    let paramList =
        funcDef.Params
        |> List.map (fun p ->
            match p.Type with
            | ArrayElem arr -> $"{(cppArrayTypeStr arr)} {pnames[p.VarId]}"
            | _ -> $"{(irTypeToCpp p.Type)} {pnames[p.VarId]}")
        |> String.concat ", "

    let retType =
        match funcDef.RetType with
        | IRTInfer _ -> irTypeToCpp (inferExprType funcDef.Body)
        | ArrayElem arr -> cppArrayTypeStr arr
        | t -> irTypeToCpp t

    // A source-level `function` always has Captures = [], but the
    // main-locality fixpoint routes a LIFTED callable with captures here too,
    // and every call site of one forwards its captures as trailing arguments
    // (captureForwardArgs) -- the same ones a file-scope definition declares.
    // So the closure declares them as well (captureParamDecls): a closure
    // taking only the surface params was a g++ rejection at every such call
    // ("no match for call to '(std::function<double(double)>) (double&,
    // Array<double, 1>&)'"). The parameters shadow the `[&]`-captured names,
    // which is harmless -- the caller forwards the very same objects.
    let captureDecls = captureParamDecls funcDef.Captures @ rowDestParams funcDef.Id @ handUpParams funcDef.Id
    let paramList =
        if captureDecls.IsEmpty then paramList
        else
            (if paramList = "" then [] else [ paramList ]) @ (captureDecls |> List.map (fun (t, n) -> $"{t} {n}"))
            |> String.concat ", "
    let bodyNames = funcDef.Params |> List.fold (fun m p -> Map.add p.VarId (pnames[p.VarId]) m) ctx.VarNames
    // Parity with genFuncDef (which folds captures in alongside params): the
    // body's IRVar references to captures resolve to the declared names.
    let bodyNames = withCaptureNames CapturesAreParameters funcDef.Captures bodyNames
    let safeName = sanitizeCppName funcDef.Name
    // std::function type: one param type per Blade param, then the captures'.
    let paramTypeList =
        (funcDef.Params
         |> List.map (fun p ->
             match p.Type with
             | ArrayElem arr -> cppArrayTypeStr arr
             | _ -> irTypeToCpp p.Type))
        @ (captureDecls |> List.map fst)
        |> String.concat ", "
    // The declared type every use of the closure as a VALUE needs (a call's
    // argument, a capture slot, a ternary's arm, an array's cell). A closure
    // the finished unit only ever calls is re-declared `auto`, so its call
    // inlines (noteBoundClosure below; settleCallables).
    let funcType = $"std::function<{retType}({paramTypeList})>"
    // Statement-form body via genFuncBody -- the same renderer proper C++
    // functions use -- so for-in loops, local array literals, and element
    // assignment work in captured functions too. A bare `return <exprToCpp
    // body>` form would silently DROP loop and assignment statements: a
    // captured function containing a for-in would compile to just its final
    // expression.
    let bodyInd = ind + "    "
    let bodyCtx = { ctx with VarNames = bodyNames; Indent = ctx.Indent + 1; MemoCallable = Some funcDef.Id; DeferredComputations = withDeferredCaptureMarkers funcDef.Captures ctx.DeferredComputations }
    // Grouped captures: the gk side state arrives through the declared
    // `__gk<id>__*` params, exactly as in genFuncDef.
    let bodyCtx =
        funcDef.Captures
        |> List.fold (fun c cap ->
            match groupedCaptureGkOf cap with
            | Some gkId ->
                { c with GroupedArrays = Map.add cap.Name $"__gk{gkId}" c.GroupedArrays }
            | None -> c) bodyCtx
    // `where repro` on a MAIN-LOCAL function: the routing veto scope still
    // applies (no library dispatch in this body), but a std::function lambda
    // cannot carry the GCC `optimize` attribute, so the contraction half of
    // the demand is NOT dischargeable here. Say so in the emitted text --
    // never silently -- rather than refuse the whole program.
    // Scratch reuse: the plan's donor for THIS body's return position, read
    // by genFuncBody's return arm; cleared after so no other body sees it.
    Blade.OptimizePlans.PoolReuseTable.setCurrentReturnDonor (if (rowDestParams funcDef.Id).IsEmpty then Blade.OptimizePlans.PoolReuseTable.tryReturnDonor funcDef.Id else None)
    let bodyStmts =
      withFramePools funcDef retType bodyInd (fun () ->
        try
            if funcDef.IsRepro then
                (Blade.LinAlgPatterns.reproScopeDepth ()).Value <-
                    (Blade.LinAlgPatterns.reproScopeDepth ()).Value + 1
                try genFuncBodyWith bodyCtx builder bodyNames bodyInd None (returnedTablesOf funcDef.Id) funcDef.Body
                finally
                    (Blade.LinAlgPatterns.reproScopeDepth ()).Value <-
                        (Blade.LinAlgPatterns.reproScopeDepth ()).Value - 1
            else
                match nativeFuncBody builder funcDef bodyNames bodyInd with
                | Some lines -> lines
                | None -> genFuncBodyWith bodyCtx builder bodyNames bodyInd None (returnedTablesOf funcDef.Id) funcDef.Body
        finally Blade.OptimizePlans.PoolReuseTable.setCurrentReturnDonor None)
    let reproNote =
        if funcDef.IsRepro
        then [$"{bodyInd}{reproClosureNote}: routing vetoed, but the contraction attribute cannot attach to a lambda -- bind this function's inputs at module level to restore the full guarantee"]
        else []
    // `where repro` keeps the type-erased binding: a lambda cannot carry the
    // attribute (above), and the indirect call is what keeps the body from
    // being inlined into a caller whose contraction licence would re-fuse it.
    noteBoundClosure
        { Name = safeName; Erased = funcType
          KeepErased = funcDef.IsRepro || bodyStmts |> List.exists (spellsIdentifier safeName) }
    // Shadow-stack frame; see genFuncDef. Name-only (nullptr/0),
    // and marker-form so resolveShadowFrames can drop it if no panic is
    // reachable from this body.
    let code =
        [$$"""{{ind}}{{funcType}} {{safeName}} = [&]({{paramList}}) -> {{retType}} {"""]
        @ reproNote
        @ shadowFrameOpen funcDef bodyInd
        @ bodyStmts
        @ shadowFrameClose bodyInd
        @ [$"{ind}}};"]
    let ctx' = addVarName funcDef.Id funcDef.Name ctx
    (code, ctx')

/// The forward declaration of a file-scope function. Factored out so genModule
/// and genModuleSplit share one source of truth. Signature uses Array<T,N> /
/// Ragged<T> wrappers; captures appear after regular params as additional
/// reference-typed args, matching genFuncDef's emission.
let private genForwardDecl (funcDef: IRFuncDef) : string =
    let paramList =
        funcDef.Params
        |> List.map (fun p ->
            match p.Type with
            | ArrayElem arr -> $"{(cppArrayTypeStr arr)} {p.Name}"
            | _ -> $"{(irTypeToCpp p.Type)} {p.Name}")
    let captureList = (captureParamDecls funcDef.Captures @ rowDestParams funcDef.Id @ handUpParams funcDef.Id) |> List.map (fun (t, n) -> $"{t} {n}")
    let allParams = (paramList @ captureList) |> String.concat ", "
    let retType =
        match funcDef.RetType with
        | IRTInfer _ -> irTypeToCpp (inferExprType funcDef.Body)
        | ArrayElem arr -> cppArrayTypeStr arr
        | t -> irTypeToCpp t
    let safeName = sanitizeCppName funcDef.Name
    // Attribute on the declaration too: GCC wants function
    // attributes visible at the first declaration.
    let reproAttr = if funcDef.IsRepro then "BLADE_REPRO_FN " else ""
    $"{reproAttr}{retType} {safeName}({allParams});"

// ---------------------------------------------------------------------------
// The callables of the finished unit (settleCallables)
// ---------------------------------------------------------------------------

/// One item of a module's emitted C++, kept apart from its neighbours until the
/// assembler holds the whole unit.
type private EmittedItem =
    { /// The C++ name of the callable this item DEFINES and does nothing else:
      /// a function, or a top-level `let` of a lambda. The assembler leaves it
      /// out when nothing names it. None: a binding's statements, always written.
      Callable: string option
      /// A file-scope function's forward declaration; "" for any other item.
      Forward: string
      Lines: string list }

/// A module's emitted C++. `Setup` is empty unless split timing asked for it.
type private EmittedModule =
    { /// The memo slots and their readers, ahead of every function.
      Preamble: string list
      Functions: EmittedItem list
      Setup: EmittedItem list
      Compute: EmittedItem list }

let private itemLines (items: EmittedItem list) : string list = items |> List.collect _.Lines

/// The file-scope text of a module: preamble, forward declarations, functions.
let private fileScopeLines (m: EmittedModule) : string list =
    let forwards = m.Functions |> List.filter (fun f -> f.Forward <> "") |> List.map _.Forward
    m.Preamble @ (if forwards.IsEmpty then [] else forwards @ [ "" ]) @ itemLines m.Functions

/// Small arrays of fixed shape move into the frame that frees them, and a second
/// body of a function writes its result in place (CodeGenSmallStorage.settleCpp).
let private settleSmallStorage (modul: IRModule) (m: EmittedModule) : EmittedModule =
    let types = modul.Types
    let decisions : Decisions =
        match (emission ()).Facts.SmallArrays.Value with
        | None -> { Array = (fun _ _ -> Error "the storage of small arrays was not decided"); Result = (fun _ _ -> false) }
        | Some small ->
            let owners = (emission ()).Tables.PoolOwners
            // `__v<id>` is the let `id`'s own array; a longer name is one that let's statement makes on the way.
            // No other emitter family begins with `__v` and a digit (CodeGenEmitterNames). A program may spell such a
            // name: that one is no let of ours, and localVarName steps aside for it.
            let letOf (name: string) =
                let m = System.Text.RegularExpressions.Regex.Match(name, @"^__v(\d+)")
                if m.Success && avoidUserSpelled name = name then Some (int m.Groups[1].Value) else None
            let returns = System.Collections.Generic.Dictionary<string, IRExpr>()
            for f in modul.Functions do returns[sanitizeCppName f.Name] <- IRVar (f.Id, IRTUnit)
            for b in modul.Bindings do returns[bindingCppName b] <- IRVar (b.Id, b.Type)
            { Array =
                fun self name ->
                    let judged =
                        match letOf name, owners.TryGetValue name with
                        | Some id, _ when localVarName id = name -> small.OfLet id
                        | _ when (emission ()).Tables.ScratchArrays.Contains name -> Ok ()
                        | _, (true, Some owner) -> small.OfTemporaries owner
                        | Some id, _ -> small.OfTemporaries id
                        | None, _ -> Error "it has no name in the program"
                    match judged, self with
                    // whatever a function makes that returns no array and gives none away dies with the call
                    | Error why, Some f when (letOf name |> Option.forall (fun id -> not (small.IsLet id))) ->
                        (match returns.TryGetValue f with
                         | true, IRVar (id, _) -> small.OfTemporaries id |> Result.mapError (fun _ -> why)
                         | _ -> judged)
                    | _ -> judged
              Result =
                fun f name ->
                    (match returns.TryGetValue f with
                     | true, callee -> (match freshReturnOf callee with FreshPool | FreshMembers _ -> true | _ -> false)
                     | _ -> false)
                    && (match letOf name with Some id when localVarName id = name -> not (small.Moved id) | _ -> true) }
    // the fields of each struct, in the order its literal gives them
    let structs =
        types |> List.choose (function
            | IRTDStruct (name, fields) -> Some (typeCppName name, fields |> List.map (fst >> fieldCppName))
            | _ -> None)
        |> Map.ofList
    let settle (section: int) (items: EmittedItem list) =
        items |> List.map (fun it -> (section, { CppItem.Name = it.Callable; Forward = it.Forward; Lines = it.Lines }))
    let settled = settleCpp decisions structs (settle 0 m.Functions @ settle 1 m.Setup @ settle 2 m.Compute)
    let section (k: int) =
        settled |> List.choose (fun (s, it) -> if s = k then Some { Callable = it.Name; Forward = it.Forward; Lines = it.Lines } else None)
    { m with Functions = section 0; Setup = section 1; Compute = section 2 }

/// The NaN rule's tests leave the loops they can (CodeGenNanLoops.settle; BLADE_NAN_POISON, BLADE_CHECK_REPLAY).
let private settleNanLoops (modul: IRModule) (m: EmittedModule) : EmittedModule =
    if not (Knobs.nanPoisonOn ()) || not (Blade.OptimizeGates.checkReplayEnabled ()) then m
    else
        let outcomes = ResizeArray<string option>()
        // (an audited function is arithmetic on its arguments: it writes nothing, and only its NaN tests can stop it)
        let audited =
            let resolve (f: IRExpr) = resolveCallable f |> Option.map (fun c -> { c with Body = withoutLiteralDivisions (withoutNanTests c.Body) })
            modul.Functions
            |> List.filter (fun f ->
                f.Captures.IsEmpty
                && Blade.IRTotality.auditCallable resolve (fun _ -> None) (fun _ -> false) { f with Body = withoutLiteralDivisions (withoutNanTests f.Body) } [] = Ok ())
            |> List.map (fun f -> sanitizeCppName f.Name) |> Set.ofList
        let settle (items: EmittedItem list) = items |> List.map (fun it -> { it with Lines = Blade.CodeGenNanLoops.settle audited.Contains outcomes.Add it.Lines })
        let settled = { m with Functions = settle m.Functions; Setup = settle m.Setup; Compute = settle m.Compute }
        if Blade.Effects.Decisions.active () && outcomes.Count > 0 then
            let kept = outcomes |> Seq.choose id |> List.ofSeq
            let deferred = outcomes.Count - kept.Length
            let evidence = kept |> List.countBy id |> List.map (fun (why, n) -> $"{n} kept their stop: {why}")
            Blade.Effects.Decisions.record
                { Rule = "nan-deferred"; Version = 1; Span = Blade.Ast.noSpan; Subject = "inner loops"
                  Outcome = (if deferred > 0 then Blade.Effects.Applied else Blade.Effects.Declined "every loop with a NaN test keeps its stop")
                  Evidence = [ $"{deferred} loops test with a flag, read once behind the loop" ] @ evidence }
        settled

/// resolveShadowFrames over a module's items, all analyzed together (a
/// file-scope function and a main-local lambda call each other).
let private settleFrames (modul: IRModule) (m: EmittedModule) : EmittedModule =
    let m = settleNanLoops modul (settleSmallStorage modul m)
    let settled =
        List.map2 (fun (it: EmittedItem) lines -> { it with Lines = lines })
            (m.Functions @ m.Setup @ m.Compute)
            (resolveShadowFrames (m.Functions @ m.Setup @ m.Compute |> List.map _.Lines))
    let (functions, rest) = List.splitAt m.Functions.Length settled
    let (setup, compute) = List.splitAt m.Setup.Length rest
    { m with Functions = functions; Setup = setup; Compute = compute }

/// The item of a module binding. One whose whole code is a closure's definition
/// (`let f = lambda(..) -> ..`: a copy of its captures, no other effect) is that
/// callable's.
let private bindingItem (binding: IRBinding) (code: string list) : EmittedItem =
    let name = bindingCppName binding
    let definesClosure (line: string) =
        boundClosures () |> List.exists (fun c ->
            c.Name = name && line.TrimStart().StartsWith($"{c.Erased} {name} = [", System.StringComparison.Ordinal))
    let callable =
        match code with
        | [ line ] when line.Contains "std::function<" && definesClosure line -> Some name
        | _ -> None
    { Callable = callable; Forward = ""; Lines = code @ [ "" ] }

/// An `[omp]` census line in emitted text: the phrase without its comment marks.
let private ompCensusRe =
    System.Text.RegularExpressions.Regex(
        @"\[omp\][^\r\n]*?(?=\s*\*/|\s*[\r\n]|\s*$)", System.Text.RegularExpressions.RegexOptions.Compiled)

/// A name a closure can be reached by: the local it is bound to (under a declared
/// type, or as a block's plain `auto` in the text numbered `text`), or a parameter
/// (by position) of a file-scope function that is handed one.
[<Struct>]
type private ClosureName =
    | BoundAs of local: string
    | BlockLocal of text: int * name: string
    | HandedTo of callee: string * position: int

/// A parameter of a file-scope function declared under a closure's type.
type private ClosureParam = { Param: string; Type: string; ByReference: bool }

let private closureParamRe =
    System.Text.RegularExpressions.Regex(@"^(const )?(std::function<.*>)(&)? (\w+)$", System.Text.RegularExpressions.RegexOptions.Compiled)
/// What a body whose parameter's type is a template's may not spell: there it
/// would need a `template` or `typename` of its own.
let private needsDependentWordRe =
    System.Text.RegularExpressions.Regex(@"\bdecltype\(|(?:\.|->)\w+<\w", System.Text.RegularExpressions.RegexOptions.Compiled)

/// The parameters of a file-scope function that take a closure, by position, and
/// how many parameters it has. None when it takes none, or its text cannot be a
/// template's (a `where repro` function keeps the call that is not inlined).
let private closureParamsOf (name: string) (it: EmittedItem) : (Map<int, ClosureParam> * int) option =
    match it.Lines with
    | header :: body when it.Forward <> "" && header.Contains "std::function<" && not (header.StartsWith "BLADE_REPRO_FN") ->
        let at = header.IndexOf($" {name}(", System.StringComparison.Ordinal)
        if at < 0 || body |> List.exists needsDependentWordRe.IsMatch then None else
        listPieces header (at + name.Length + 2)
        |> Option.map (fun pieces ->
            let taken =
                pieces |> List.indexed |> List.choose (fun (i, (_, p)) ->
                    let m = closureParamRe.Match p
                    if m.Success && m.Groups[1].Success = m.Groups[3].Success then
                        Some (i, { Param = m.Groups[4].Value; Type = m.Groups[2].Value; ByReference = m.Groups[3].Success })
                    else None)
            (Map.ofList taken, pieces.Length))
        |> Option.filter (fun (taken, _) -> not taken.IsEmpty)
    | _ -> None

/// The signature of `name` with the parameters at `positions` typed by a template.
let private templateSignature (name: string) (positions: Map<int, ClosureParam>) (signature: string) : string =
    let typeAt (i: int) = $"__Fn{i}"
    let retyped =
        positions |> Map.fold (fun (s: string) i p ->
            let was = if p.ByReference then $"const {p.Type}& {p.Param}" else $"{p.Type} {p.Param}"
            let now = if p.ByReference then $"{typeAt i}& {p.Param}" else $"{typeAt i} {p.Param}"
            let list = s.IndexOf($" {name}(", System.StringComparison.Ordinal)
            let at = s.IndexOf(was, list, System.StringComparison.Ordinal)
            s.Substring(0, at) + now + s.Substring(at + was.Length)) signature
    let types = positions |> Map.toList |> List.map (fun (i, _) -> $"class {typeAt i}") |> String.concat ", "
    $"template <{types}> {retyped}"

/// THE CALLABLES OF THE FINISHED UNIT. Emission writes every function of the
/// module; what the program does with each is only settled once all of it is
/// written, so it is read off the TEXT -- the one place every channel that names
/// a callable ends in (a call, a value, a kernel wrapper, a forwarded capture,
/// an extent a type carries, a planned rewrite, a print statement).
///
///   1. A callable is WRITTEN when something written names it, starting from the
///      statements of main, the print statements and the file-scope declarations
///      (`outside`). A name the scan over-reads (a parameter or a field spelled
///      like a function) keeps a function too many; one it could not see is an
///      undeclared name at g++, never another value.
///   2. A file-scope function has INTERNAL linkage (`static`), so g++ may
///      inline it away. One the device unit (`device`, the .cu text) names stays
///      external.
///   3. A closure bound under its `std::function` type is re-declared `auto` when
///      every use of its name is a call: the parameter list and the return type
///      are spelled in the closure either way, so each call converts the same
///      arguments to the same types, and the definition already precedes every
///      use. Handing the name to a file-scope function counts as a call when
///      that parameter is itself only called (or handed on in the same way) and
///      every call of the function hands it a closure by name: the parameter's type
///      is then a template's, so the closure is called directly there too (the
///      step of a recursion that calls a local function, G1152). A name used any
///      other way, or in its own body, keeps the type. A block's own closure is
///      `auto` already; handed to such a parameter it is no longer converted to a
///      `std::function` built, and freed, at every call.
///
/// WHAT A DROPPED FUNCTION LEAVES BEHIND. Its body was emitted, so its
/// warnings, refusals and plan decisions are recorded already. A body holding a
/// refusal is written regardless: the drivers deliver one only when the unit
/// carries it. Its `[omp]` census lines are kept as comments.
let private settleCallables (outside: string list) (device: string list) (m: EmittedModule) : EmittedModule =
    let items = m.Functions @ m.Setup @ m.Compute
    let definitions = System.Collections.Generic.Dictionary<string, ResizeArray<EmittedItem>>()
    for it in items do
        match it.Callable with
        | Some name ->
            (match definitions.TryGetValue name with
             | true, its -> its.Add it
             | _ -> definitions[name] <- ResizeArray<EmittedItem>([ it ]))
        | None -> ()
    // closure name -> the declared types of its definitions (two blocks can
    // each bind a closure of one name)
    let closures = System.Collections.Generic.Dictionary<string, System.Collections.Generic.HashSet<string>>()
    let keptErased = System.Collections.Generic.HashSet<string>()
    for c in boundClosures () do
        (match closures.TryGetValue c.Name with
         | true, types -> types.Add c.Erased |> ignore
         | _ -> closures[c.Name] <- System.Collections.Generic.HashSet<string>([ c.Erased ]))
        if c.KeepErased then keptErased.Add c.Name |> ignore
    // the file-scope functions handed closures: name -> (parameters, how many)
    let takers = System.Collections.Generic.Dictionary<string, Map<int, ClosureParam> * int>()
    let literals = closureLiterals () |> List.groupBy _.Callee |> Map.ofList
    if closures.Count > 0 || not literals.IsEmpty then
        for it in m.Functions do
            match it.Callable with
            | Some name when definitions[name].Count = 1 -> closureParamsOf name it |> Option.iter (fun ps -> takers[name] <- ps)
            | _ -> ()
    // where each name is handed on (None: used in some other way), and what each
    // parameter is handed (None: something that is no such name)
    let uses = System.Collections.Generic.Dictionary<ClosureName, ResizeArray<ClosureName option>>()
    let sources = System.Collections.Generic.Dictionary<ClosureName, ResizeArray<ClosureName option>>()
    let note (table: System.Collections.Generic.Dictionary<ClosureName, ResizeArray<ClosureName option>>) (key: ClosureName) (entry: ClosureName option) =
        match table.TryGetValue key with
        | true, entries -> entries.Add entry
        | _ -> table[key] <- ResizeArray<ClosureName option>([ entry ])
    let refuseTaker (name: string) =
        for KeyValue (i, _) in fst takers[name] do note uses (HandedTo (name, i)) None
    let written = System.Collections.Generic.HashSet<EmittedItem>(HashIdentity.Reference)
    let pending = System.Collections.Generic.Queue<EmittedItem>()
    let write (it: EmittedItem) = if written.Add it then pending.Enqueue it
    // is the name at `start` the declarator of `<erased> <name> = [`?
    let declares (text: string) (start: int) (name: string) (erased: string) =
        let at = start - 1 - erased.Length
        at >= 0 && text[start - 1] = ' '
        && System.String.CompareOrdinal(text, at, erased, 0, erased.Length) = 0
        && System.String.CompareOrdinal(text, start + name.Length, " = [", 0, 4) = 0
    // the closure literal the declaration `auto <name> = ..` at `start` binds
    let boundLiteral (text: string) (start: int) (name: string) : ClosureLiteral option =
        let from = start + name.Length + 3
        if start < 5 || System.String.CompareOrdinal(text, start - 5, "auto ", 0, 5) <> 0
           || System.String.CompareOrdinal(text, from - 3, " = [", 0, 4) <> 0 then None
        else
            let callOf = " { return "
            let at = text.IndexOf(callOf, from, System.StringComparison.Ordinal)
            let paren = if at < 0 then -1 else text.IndexOf('(', at + callOf.Length)
            if paren < 0 then None else
            Map.tryFind (text.Substring(at + callOf.Length, paren - at - callOf.Length)) literals
            |> Option.bind (List.tryFind (fun l ->
                System.String.CompareOrdinal(text, from, l.Text, 0, l.Text.Length) = 0
                && from + l.Text.Length < text.Length && text[from + l.Text.Length] = ';'))
    // the closures a block binds, with the types they convert to
    let blockLocals = System.Collections.Generic.Dictionary<ClosureName, System.Collections.Generic.HashSet<string>>()
    let mutable texts = 0
    // `owner`: the function whose text this is, with the length of its header
    let read (owner: (string * int) option) (text: string) =
        texts <- texts + 1
        let here = texts
        let ownParams =
            match owner with
            | Some (f, _) when takers.ContainsKey f -> [ for KeyValue (i, p) in fst takers[f] -> (p.Param, HandedTo (f, i)) ]
            | _ -> []
        let nameOf (name: string) : ClosureName option =
            match ownParams |> List.tryFind (fun (p, _) -> p = name) with
            | Some (_, handed) -> Some handed
            | None ->
                if blockLocals.ContainsKey (BlockLocal (here, name)) then Some (BlockLocal (here, name))
                elif closures.ContainsKey name then Some (BoundAs name)
                else None
        let headerEnd = match owner with Some (_, n) -> n | None -> 0
        // the places in this text where a name is an argument, and whose
        let handedAt = System.Collections.Generic.Dictionary<int, ClosureName>()
        visitCppIdentifiers text (fun start name ->
            (match definitions.TryGetValue name with
             | true, its -> for it in its do write it
             | _ -> ())
            if start < headerEnd then () else
            let next = start + name.Length
            let called = next < text.Length && text[next] = '('
            (match takers.TryGetValue name with
             | true, (ps, count) ->
                (match (if called then listPieces text (next + 1) else None) with
                 | Some args when args.Length = count ->
                    for KeyValue (i, _) in ps do
                        let (at, arg) = args[i]
                        let handed = nameOf arg
                        note sources (HandedTo (name, i)) handed
                        if handed.IsSome then handedAt[at] <- HandedTo (name, i)
                 | _ -> refuseTaker name)
             | _ -> ())
            let bound = if takers.Count = 0 || called then None else boundLiteral text start name
            match bound with
            | Some literal ->
                let key = BlockLocal (here, name)
                (match blockLocals.TryGetValue key with
                 | true, types -> types.Add literal.Erased |> ignore
                 | _ -> blockLocals[key] <- System.Collections.Generic.HashSet<string>([ literal.Erased ]))
            | None ->
            match nameOf name with
            | Some key when not called ->
                let declared =
                    match key with
                    | BoundAs _ -> closures[name] |> Seq.exists (declares text start name)
                    | BlockLocal _ | HandedTo _ -> false
                if not declared then
                    note uses key (match handedAt.TryGetValue start with
                                   | true, handed -> Some handed
                                   | _ -> None)
            | _ -> ())
    let deviceNames = System.Collections.Generic.HashSet<string>()
    visitCppIdentifiers (String.concat "\n" device) (fun _ name -> deviceNames.Add name |> ignore)
    let namedByDevice (it: EmittedItem) = match it.Callable with Some name -> deviceNames.Contains name | None -> false
    let refuses (it: EmittedItem) =
        it.Lines |> List.exists (fun l -> l.Contains "#error" || l.Contains "BLADE_CODEGEN_ERROR_")
    let keepAll = keepUncalledEnabled ()
    read None (String.concat "\n" (outside @ m.Preamble))
    for it in items do
        if keepAll || it.Callable.IsNone || namedByDevice it || refuses it then write it
    while pending.Count > 0 do
        let it = pending.Dequeue()
        let owner =
            match it.Callable, it.Lines with
            | Some name, header :: _ when it.Forward <> "" -> Some (name, header.Length)
            | _ -> None
        read owner (String.concat "\n" it.Lines)
    for name in List.ofSeq takers.Keys do
        if deviceNames.Contains name then refuseTaker name
    // the names that are only called, directly or where they are handed: what is
    // left when no use, source or type speaks against one (a block's own closure
    // is `auto` whatever its uses are)
    let direct = System.Collections.Generic.HashSet<ClosureName>()
    for KeyValue (name, _) in closures do
        if not (keptErased.Contains name) then direct.Add (BoundAs name) |> ignore
    for key in blockLocals.Keys do direct.Add key |> ignore
    for KeyValue (name, (ps, _)) in takers do
        for KeyValue (i, _) in ps do
            if sources.ContainsKey (HandedTo (name, i)) then direct.Add (HandedTo (name, i)) |> ignore
    let typeOf (key: ClosureName) : string option =
        match key with
        | BoundAs name -> (match List.ofSeq closures[name] with [ t ] -> Some t | _ -> None)
        | BlockLocal _ -> (match List.ofSeq blockLocals[key] with [ t ] -> Some t | _ -> None)
        | HandedTo (f, i) -> fst takers[f] |> Map.tryFind i |> Option.map _.Type
    let sameType (key: ClosureName) (other: ClosureName) = (typeOf key).IsSome && typeOf key = typeOf other
    let holds (key: ClosureName) =
        let all (table: System.Collections.Generic.Dictionary<ClosureName, ResizeArray<ClosureName option>>) (ok: ClosureName -> bool) =
            match table.TryGetValue key with
            | true, entries -> entries |> Seq.forall (function Some other -> sameType key other && ok other | None -> false)
            | _ -> true
        // a source that keeps its declared type is one more type for the template
        all uses direct.Contains && all sources (fun _ -> true)
    let rec settleDirect () =
        match direct |> Seq.filter (holds >> not) |> List.ofSeq with
        | [] -> ()
        | gone ->
            direct.ExceptWith gone
            settleDirect ()
    settleDirect ()
    let templated =
        [ for KeyValue (name, (ps, _)) in takers do
            let positions = ps |> Map.filter (fun i _ -> direct.Contains (HandedTo (name, i)))
            if not positions.IsEmpty then yield (name, positions) ]
        |> Map.ofList
    let called =
        [ for KeyValue (name, types) in closures do
            if direct.Contains (BoundAs name) then
                for erased in types do
                    yield ($"{erased} {name} = [", $"auto {name} = [") ]
    let redeclare (line: string) =
        if called.IsEmpty || not (line.Contains "std::function<") then line
        else called |> List.fold (fun (l: string) (erased: string, plain: string) -> l.Replace(erased, plain)) line
    let settle (it: EmittedItem) : EmittedItem =
        let lines = it.Lines |> List.map redeclare
        match lines with
        | header :: body when it.Forward <> "" && not (namedByDevice it) ->
            let signature (text: string) =
                match it.Callable |> Option.bind (fun name -> Map.tryFind name templated |> Option.map (fun ps -> (name, ps))) with
                | Some (name, positions) -> templateSignature name positions ("static " + text)
                | None -> "static " + text
            { it with Forward = signature it.Forward; Lines = signature header :: body }
        | _ -> { it with Lines = lines }
    let keep (its: EmittedItem list) = its |> List.filter written.Contains |> List.map settle
    let census =
        items
        |> List.filter (written.Contains >> not)
        |> List.collect (fun it ->
            ompCensusRe.Matches(String.concat "\n" it.Lines)
            |> Seq.cast<System.Text.RegularExpressions.Match>
            |> Seq.map (fun phrase -> $"// {phrase.Value}")
            |> List.ofSeq)
    let censusItems =
        if census.IsEmpty then []
        else [ { Callable = None; Forward = ""; Lines = "// Thread census of the functions nothing in this program calls (they are not written):" :: census @ [ "" ] } ]
    { m with Functions = keep m.Functions @ censusItems; Setup = keep m.Setup; Compute = keep m.Compute }

/// Classify a binding as a "computation" (forced combinator / compute) vs
/// "data setup" (array literals, scalar lets, plain values). Used only by the
/// split-timing path to decide which timing phase a binding's emitted code
/// belongs to. Walks past IRLet/IRCompute wrappers to the operative form.
// WALKER: spine -- follows the let-body chain to the operative form and admits the combinator family; default false = "data-setup phase", safe because isComputeBinding feeds only the split-timing report's phase label
let rec private isComputeBindingExpr (e: IRExpr) : bool =
    match e with
    | IRCompute _ -> true
    | IRApplyCombinator _ | IRComposeApply _ | IRReynolds _
    | IRMethodFor _ | IRObjectFor _ | IRBind _ | IRParallel _
    | IRFusion _ | IRChoice _ | IRFallback _ | IRArrayProduct _ | IRComposeObj _
    | IRComposeMeth _ | IRCompose _ | IRFunctorMap _ | IRPure _
    | IRReplicate _ | IRSequence _ -> true
    | IRLet (_, _, body) -> isComputeBindingExpr body
    | _ -> false

let private isComputeBinding (b: IRBinding) : bool =
    isComputeBindingExpr b.Value

/// The names the bounds of the ranges in `e` spell. The emitter writes a bound into the body, a
/// call in it too (`method_for(0..note(n))`), and `collectVarRefsIR` does not look into the
/// lengths of a range (gap G1453).
let private rangeBoundRefs (e: IRExpr) : Set<IRId> =
    let acc = System.Collections.Generic.HashSet<IRId>()
    e |> Blade.IRLift.iterWithTypeChannel (fun n ->
        match n with
        | IRRange _ -> for bound in Blade.IRLift.nodeExtentExprs n do acc.UnionWith (collectVarRefsIR bound)
        | _ -> ())
    Set.ofSeq acc

/// Compute the set of functions that must be emitted INSIDE main() as
/// std::function lambda bindings (genFuncDefAsLambda) rather than as free
/// C++ functions (genFuncDef). A function is main-local if its body has a
/// free variable naming a module-level binding (that binding only exists as
/// a local inside main), or -- transitively -- if it references another
/// main-local function: a free C++ function calling a main()-local
/// std::function fails compilation with "'<name>' was not declared in this
/// scope". References a function already receives as explicit capture
/// parameters (lifted lambdas with function-typed captures) do NOT
/// propagate -- the call-site wrapper closes over those inside main, so the
/// callee's main-locality never leaks into the lifted function's body.
///
/// A body's free variables are not just the ones it SPELLS. By the time this
/// runs, a kernel lambda has been lifted into its own IRCallable and the body
/// retains only `IRVar(lambdaId)` -- so a module binding the kernel reads
/// survives only in that callable's `Captures`, and `collectVarRefsIR` (a
/// syntactic id walk) cannot see it. Whoever NAMES the callable is the one
/// that has to supply those captures, whether the callee is inlined into this
/// body's loop nest or called through a genCallableWrapper that forwards them
/// as arguments. So a body also inherits the capture obligations of every
/// callable it names, split by kind: module-binding captures make it
/// main-local outright, function-typed captures become extra edges for the
/// fixpoint below. That is the opposite direction from the paragraph above --
/// there, a callee's main-locality must not leak outward into a lifted body;
/// here, a caller inherits its callee's UNMET obligations.
let private computeMainLocalFuncIds (modul: IRModule) (ctx0: CodeGenContext) : Set<IRId> =
    let collectCallRefs (body: IRExpr) = Set.union (collectVarRefsIR body) (rangeBoundRefs body)
    let funcIds = modul.Functions |> List.map (_.Id) |> Set.ofList
    let capturesById =
        modul.Functions
        |> List.map (fun f -> (f.Id, f.Captures |> List.map (_.Id) |> Set.ofList))
        |> Map.ofList
    // The callables a body NAMES, as opposed to receives: intersecting with
    // funcIds drops params (a param's VarId is never a function id) and
    // subtracting the body's own captures drops function-typed captures.
    let uncapturedFuncRefs =
        modul.Functions
        |> List.map (fun f ->
            let captureIds = f.Captures |> List.map (_.Id) |> Set.ofList
            (f.Id, Set.difference (Set.intersect (collectCallRefs f.Body) funcIds) captureIds))
        |> Map.ofList
    let inheritedCaptures (funcDef: IRFuncDef) =
        uncapturedFuncRefs[funcDef.Id]
        |> Set.fold (fun acc g ->
            Set.union acc (Map.tryFind g capturesById |> Option.defaultValue Set.empty)) Set.empty
    // A deferred-module-value MARKER capture (decision 6, L22 (3)) is no parameter:
    // the body evaluates the map privately from the names its value reads. A
    // module binding among them is served by the S0 declaration promotion; a
    // TEMPORARY of main (a let the lift hoisted out of the map's inline operand,
    // `method_for([1, 2, 0]) <@> k`, emitted at the map's binding) is a main()
    // local nothing promotes, so such a callable is main-local.
    let moduleBindingIds = modul.Bindings |> List.map _.Id |> Set.ofList
    let markerReadsMainTemporaries (id: IRId) : bool =
        let rec go (seen: Set<IRId>) (id: IRId) =
            if seen.Contains id then false
            // a map local to a top-level block (installDeferredCaptureValues)
            elif isDeferredCaptureMarker id && not (moduleBindingIds.Contains id) then true
            else
            match deferredCaptureValue id with
            | Some (IRVar (src, _)) -> go (seen.Add id) src
            | Some v -> collectVarRefsIR v |> Set.exists (fun r -> not (moduleBindingIds.Contains r) && not (funcIds.Contains r))
            | None -> false
        go Set.empty id
    let capturesModuleBinding (funcDef: IRFuncDef) =
        let paramIds = funcDef.Params |> List.map (_.VarId) |> Set.ofList
        let captureIds = funcDef.Captures |> List.map (_.Id) |> Set.ofList
        let bound = Set.unionMany [paramIds; captureIds; funcIds]
        // G246: a name a TYPE in the body carries (the keys of a
        // range<SparseIdx<keys>>, a CompoundIdx mask) is read there too
        let bodyRefs = Set.union (collectVarRefsIR funcDef.Body) (Blade.Optimize.embeddedExtentExprs funcDef.Body |> List.map collectVarRefsIR |> Set.unionMany)
        let spelled = Set.difference bodyRefs bound
        // Subtract `bound` AFTER the fold, never inside it: a self-recursive
        // lifted callable names itself, and a callee whose captures are all
        // params of THIS function is already satisfied here. Both would
        // false-positive otherwise. Subtracting funcIds is load-bearing too --
        // function ids are in ctx0.VarNames, so a function-typed capture would
        // otherwise flag every caller; those are handled as edges instead.
        let inherited = Set.difference (inheritedCaptures funcDef) bound
        Set.union spelled inherited |> Set.exists (fun id -> Map.containsKey id ctx0.VarNames)
        || funcDef.Captures |> List.exists (fun c -> markerReadsMainTemporaries c.Id)
    // Function-typed captures of a named callee, as fixpoint edges. Note the
    // deliberate asymmetry with `capturesModuleBinding`: that one subtracts the
    // full `bound` (funcIds included), this one keeps funcIds -- they are the
    // whole point -- and subtracts only what is genuinely bound locally.
    let inheritedFuncRefs =
        modul.Functions
        |> List.map (fun f ->
            let localBound =
                Set.union
                    (f.Params |> List.map (_.VarId) |> Set.ofList)
                    (f.Captures |> List.map (_.Id) |> Set.ofList)
            (f.Id, Set.difference (Set.intersect (inheritedCaptures f) funcIds) localBound))
        |> Map.ofList
    let refEdges (id: IRId) = Set.union (uncapturedFuncRefs[id]) (inheritedFuncRefs[id])
    // A callable that captures another FUNCTION'S PARAMETER can never be a
    // main-local sibling, whatever its module captures say.
    //
    // Main-locality works by lexical `[&]` capture: the callable is emitted as
    // a `std::function` local in main(), so every name it closes over must be
    // in scope THERE. Module bindings are (they are main's locals). A function
    // parameter is not -- it exists only inside that function's body -- so the
    // emitted closure names an undeclared identifier
    // ("'shift' was not declared in this scope").
    //
    // Such a callable is a lifted kernel of an enclosing function: it belongs
    // at namespace scope, receiving those captures as ordinary capture params
    // forwarded at the call site inside its parent. Its MODULE captures are
    // then served by the S0 declaration promotion
    // (computeModuleCaptureHoistIds), which exists for exactly this shape --
    // the two mechanisms are alternative answers to "a module binding is a
    // main() local", and only promotion can serve a namespace-scope referrer.
    //
    // Measured on examples/lswosa.blade: `family_spectra`'s grid kernel
    // captures the enclosing function's `shift`/`seg_span`/`freqs`/`t_zero`
    // AND transitively inherits `two_pi` from `wosa_lsdft`, so the inherited
    // module binding alone would have made it main-local.
    let allParamIds =
        modul.Functions
        |> List.collect (fun f -> f.Params |> List.map (_.VarId))
        |> Set.ofList
    // Tested on captures AND spelled body references, because main-local
    // emission drops the capture params entirely (that is the point of `[&]`),
    // so a clone can reach an enclosing param either way. Own params are
    // subtracted -- they are bound here.
    let usesEnclosingParam (funcDef: IRFuncDef) =
        let ownParams = funcDef.Params |> List.map (_.VarId) |> Set.ofList
        let referenced =
            Set.union
                (funcDef.Captures |> List.map (_.Id) |> Set.ofList)
                (collectVarRefsIR funcDef.Body)
        Set.difference (Set.intersect referenced allParamIds) ownParams |> Set.isEmpty |> not
    // Excluded from main-locality ENTIRELY -- not just from `direct`. The
    // fixpoint below promotes any caller of a main-local callee, and this
    // kernel calls one (`wosa_lsdft`, which captures `two_pi` directly), so
    // filtering only the seed left it re-added one round later.
    let cannotBeMainLocalSeed =
        modul.Functions |> List.filter usesEnclosingParam |> List.map (_.Id) |> Set.ofList
    // Propagated DOWNWARD along the reference edges: a namespace-scope C++
    // function cannot call a `std::function` local of main(), so everything
    // reachable from something that cannot be main-local must also stay at
    // namespace scope. (The main-local fixpoint below propagates the opposite
    // way, caller-wards, which is why both directions are needed and why they
    // are computed as separate closures.) Whatever module bindings these
    // callees capture are served by the S0 declaration promotion instead.
    //
    // Measured on examples/lswosa.blade: with only the seed excluded, the grid
    // kernel became a namespace-scope function calling `hanning`, which had
    // stayed a main-local closure because it captures `two_pi`.
    let cannotBeMainLocal =
        let rec grow (acc: Set<IRId>) =
            let acc' =
                acc |> Set.fold (fun s id ->
                    match Map.tryFind id uncapturedFuncRefs with
                    | Some _ -> Set.union s (refEdges id)
                    | None -> s) acc
            if acc' = acc then acc else grow acc'
        grow cannotBeMainLocalSeed
    let direct =
        modul.Functions
        |> List.filter capturesModuleBinding
        |> List.map (_.Id)
        |> Set.ofList
        |> fun s -> Set.difference s cannotBeMainLocal
    let rec close (acc: Set<IRId>) =
        let acc' =
            modul.Functions
            |> List.fold (fun s f ->
                if Set.contains f.Id s || Set.contains f.Id cannotBeMainLocal then s
                elif not (Set.isEmpty (Set.intersect (refEdges f.Id) s)) then Set.add f.Id s
                else s) acc
        if acc' = acc then acc else close acc'
    close direct

/// THE MARKER TABLE (decision 6, L18 / L22 (3); CodeGenState.DeferredCaptureValues):
/// every module binding THE shared classification calls deferred
/// (`IRLift.computeDeferredIds`, the one Lowering's rewrite, the interpreter and the
/// LLVM lane read) whose type is an ARRAY -- a map, an applied composition, a functor
/// stage, a choice / fallback / guard, a zip, a sequence, a bind, a `@>>`, a map whose
/// inline operand the lift hoisted into a let chain, an alias of one, a projection of
/// a wholly deferred tuple -- with the value a body evaluates privately: the final
/// form of a let chain (its lets are main's statements, emitted at the binding), and
/// for a member of an alias class its class root (an alias, as `let g2 = g`). The one
/// filter on the shared set is the type: a deferred value that is not an array (a
/// tuple of maps, a loop object) is forwarded as a parameter, as before. A writing
/// map is no such value (Lowering stores it at its definition, G45).
///
/// A MAP LOCAL TO A TOP-LEVEL BLOCK (decision 6: "a deferred module map, or a map
/// local to a top-level block") is a marker too, judged by the same classification
/// (its let appended after the module's bindings), when its value reads only module
/// bindings and callables: a callable capturing it is then main-local
/// (computeMainLocalFuncIds), emitted ahead of the block, and evaluates the map
/// privately from those names. One whose value reads another of the block's lets
/// stays a parameter, forced where the closure is formed (the lets it reads exist
/// only from the block's position on).
let private installDeferredCaptureValues (modul: IRModule) : unit =
    let moduleIds = modul.Bindings |> List.map _.Id |> Set.ofList
    let funcIds = modul.Functions |> List.map _.Id |> Set.ofList
    let blockLets : IRBinding list =
        modul.Bindings |> List.collect (fun b ->
            let acc = ResizeArray<IRBinding>()
            iterIRExpr (fun n ->
                match n with
                | IRLet (id, v, _) ->
                    acc.Add { Id = id; Name = ""; Type = inferExprType v; Value = v; IsConst = true; IsMutable = false }
                | _ -> ()) b.Value
            List.ofSeq acc)
    // what a value reads, through the captures of the callables it names (a
    // kernel capturing a block let, `lambda(v) -> d / v`, reads `d`)
    let capturesOf = modul.Functions |> List.map (fun f -> (f.Id, f.Captures |> List.map _.Id)) |> Map.ofList
    let readsOf (v: IRExpr) : Set<IRId> =
        let rec grow (acc: Set<IRId>) (frontier: IRId list) =
            match frontier with
            | [] -> acc
            | id :: rest ->
                let caps = Map.tryFind id capturesOf |> Option.defaultValue [] |> List.filter (fun c -> not (acc.Contains c))
                grow (Set.union acc (Set.ofList caps)) (caps @ rest)
        let direct = collectVarRefsIR v
        grow direct (Set.toList direct)
    let deferred = Blade.IRLift.computeDeferredIds (modul.Bindings @ blockLets)
    let classes = Blade.IRLift.deferredAliasClasses modul.Bindings deferred
    let moduleMarkers =
        modul.Bindings
        |> List.fold (fun (acc: Map<IRId, IRExpr>) b ->
            match stripUnits b.Type with
            | ArrayElem _ when deferred.Contains b.Id ->
                let value =
                    match Map.tryFind b.Id classes with
                    | Some (root :: _) when root <> b.Id -> IRVar (root, b.Type)
                    | _ -> snd (Blade.IRLift.peelLetChain b.Value)
                Map.add b.Id value acc
            | _ -> acc) Map.empty
    blockLets
    |> List.fold (fun (acc: Map<IRId, IRExpr>) b ->
        match stripUnits b.Type with
        | ArrayElem _ when deferred.Contains b.Id && not (moduleIds.Contains b.Id) ->
            let value = snd (Blade.IRLift.peelLetChain b.Value)
            if readsOf value |> Set.forall (fun r -> moduleIds.Contains r || funcIds.Contains r) then Map.add b.Id value acc
            else acc
        | _ -> acc) moduleMarkers
    |> setDeferredCaptureValues

/// THE PRIVATE MEMO'S SLOTS IN THE C++ LANE (decision 6, private-memo v1;
/// m_scratch EMISSION.md). For every plan `OptimizePrivateMemo` admitted, the lane
/// builds the slot when the map's storage is a dense pool of a plain element (an
/// `Array<E, R>` the runtime allocates with `allocate<.., nullptr>`); any other map
/// is declined in THIS lane only -- its uses evaluate privately, as with the gate
/// off -- with the census line `[private-memo-emit v1] <map>: declined -- not
/// built in the C++ lane (<reason>)`. A built slot serves the plan's listed
/// callables and the callables IRMono derived from them (DerivedFuncOrigins).
let private installPrivateMemoSlots (modul: IRModule) : unit =
    let plans = if Blade.Optimize.privateMemoEnabled () then Blade.OptimizePrivateMemo.allPlans () else []
    let byId = modul.Bindings |> List.map (fun b -> (b.Id, b)) |> Map.ofList
    // every callable whose origin chain (DerivedFuncOrigins) reaches a listed
    // one, with that listed callable (a listed callable is its own)
    let listedOrigins (listed: Set<IRId>) : Map<IRId, IRId> =
        let originIn (id: IRId) =
            let mutable cur = id
            let mutable fuel = Map.count modul.DerivedFuncOrigins + 1
            let mutable hit = if listed.Contains cur then Some cur else None
            while hit.IsNone && fuel > 0 do
                fuel <- fuel - 1
                match Map.tryFind cur modul.DerivedFuncOrigins with
                | Some o when o <> cur -> cur <- o; (if listed.Contains cur then hit <- Some cur)
                | _ -> fuel <- 0
            hit
        let derived = modul.Functions |> List.choose (fun f -> originIn f.Id |> Option.map (fun o -> (f.Id, o)))
        (listed |> Set.toList |> List.map (fun l -> (l, l))) @ derived |> Map.ofList
    let census (p: Blade.OptimizePlans.PrivateMemoPlan) (outcome: Blade.Effects.DecisionOutcome) (evidence: string list) =
        recordCodegenDecision "private-memo-emit" p.MapName outcome evidence
    let slots =
        plans |> List.choose (fun p ->
            let declined (why: string) =
                census p (Blade.Effects.Declined $"not built in the C++ lane ({why}); its private uses evaluate the map privately") []
                None
            match Map.tryFind p.MapId byId with
            | None -> declined "the map's binding is not a binding of the module being emitted"
            | Some root ->
                match stripUnits root.Type with
                | ArrayElem at ->
                    let dense = at.IndexTypes |> List.forall Blade.TypeLower.isPlainDenseIx
                    // a COMPACT pool (lead ruling L25): plain-kind index types whose
                    // groups are symmetric, antisymmetric or Hermitian -- the storage
                    // `allocate` gives the map's own index types
                    let compact =
                        not dense
                        && at.IndexTypes |> List.forall (fun ix ->
                            ix.IxKind = IxKPlain
                            && (match ix.Symmetry with
                                | SymNone -> ix.Rank <= 1
                                | SymSymmetric | SymAntisymmetric | SymHermitian -> true
                                | SymWreath -> false))
                    let kindOf () =
                        at.IndexTypes |> List.tryPick (fun ix ->
                            if ix.IxKind = IxKCompound then Some "a compound (CompoundIdx) pool"
                            elif ix.IxKind = IxKSparse then Some "a sparse (SparseIdx) key table"
                            elif isRaggedFamilyKind ix.IxKind then Some "a ragged pool"
                            elif ix.Symmetry = SymWreath then Some "an orbit (OrbIdx wreath) pool"
                            elif ix.IxKind <> IxKPlain then Some "a keyed or dependent index type"
                            else None)
                        |> Option.defaultValue "a storage kind with no slot form"
                    if at.IndexTypes.IsEmpty then declined "a rank-0 array"
                    elif not dense && not compact then declined $"its storage is {kindOf ()}; v1 builds a dense or compact (SymIdx / AntisymIdx / HermitianIdx) slot"
                    elif p.ElemBytes.IsNone then declined "its element has no plain width (a struct, tuple, string or nested value); v1 builds a slot of a plain element"
                    else
                    let s = $"__blade_memo{p.MapId}"
                    let origins = listedOrigins (p.Uses |> List.map _.Callable |> Set.ofList)
                    // does anything still read the map whole once rewriteOneCellReads
                    // ran (this module is the rewritten one)? A served callable whose
                    // body, extents or captures name a member of the alias class, a
                    // listed use outside the module's functions, or a module-level
                    // force. When nothing does, every private read is one cell of a
                    // total map and no slot is declared (L3): a slot left out is only
                    // ever private evaluation, never a wrong value
                    let funcById = modul.Functions |> List.map (fun f -> (f.Id, f)) |> Map.ofList
                    let namesMember (f: IRFuncDef) =
                        let refs =
                            Set.unionMany
                                [ collectVarRefsIR f.Body
                                  Blade.Optimize.embeddedExtentExprs f.Body |> List.map collectVarRefsIR |> Set.unionMany
                                  f.Captures |> List.map _.Id |> Set.ofList ]
                        p.AliasClass |> List.exists refs.Contains
                    let readWhole =
                        p.ModuleForceAt.IsSome
                        || origins |> Map.exists (fun id _ -> match Map.tryFind id funcById with Some f -> namesMember f | None -> true)
                    if not readWhole then
                        census p (Blade.Effects.Declined "no slot: every private read of the map is one cell of a total map, evaluated at the read (one-cell-read v1), and nothing reads it whole") []
                        None
                    else
                        let slot =
                            { Plan = p; Type = root.Type; Slot = s; Flag = s + "_f"; Ext = s + "_ext"
                              Elem = elemTypeToCpp at.ElemType
                              Rank = at.IndexTypes |> List.sumBy (fun ix -> max 1 ix.Rank)
                              CppType = cppArrayTypeStr at
                              Compact = compact
                              Free = ref ""
                              // (a library's uses are its callers', not only the ones this file shows: every fill is guarded)
                              Locked = (p.FillMode <> Blade.OptimizePlans.MemoFillEager && (p.FillMode <> Blade.OptimizePlans.MemoFillLazy || (libraryBuildCell ()).Value))
                              Eager = (p.FillMode = Blade.OptimizePlans.MemoFillEager)
                              Served = origins |> Map.keys |> Set.ofSeq
                              CopyIn =
                                  origins |> Map.filter (fun _ o -> Blade.OptimizePrivateMemo.mustCopyIn p.MapId o)
                                  |> Map.keys |> Set.ofSeq }
                        let how =
                            match p.FillMode with
                            | Blade.OptimizePlans.MemoFillLazy -> "every use tests the slot's flag and the first executed one fills it"
                            | Blade.OptimizePlans.MemoFillEager -> "filled once at the map's binding in its module's top-level code, unguarded (the whole fill cannot fail): the map is evaluated there even when no use of it executes (an uncalled function, an untaken arm, a zero-cell traversal), at most once; no flag is declared and every use reads the slot with no test, as a stored array"
                            | Blade.OptimizePlans.MemoFillLocked -> "every use tests an atomic flag and the first executing one fills it under `#pragma omp critical`; a failing fill panics there"
                        census p Blade.Effects.Applied
                            [ $"""applied (C++, {Blade.OptimizePrivateMemo.fillModeName p.FillMode}): file-scope slot `{s}` ({slot.Elem}, rank {slot.Rank}, {(if compact then "a compact pool" else "a dense pool")}), freed at main's exit"""
                              how
                              (if slot.Eager then "a listed use reads the slot in place, or a deep copy of it where the plan says the value escapes (mustCopyIn); any other force (main's statements, an unlisted callable) reads a deep copy"
                               else "a use reads the slot in place, or a deep copy of it where the plan says the value escapes (mustCopyIn)")
                              (if slot.Eager then "a module-level force of the map reads the slot (a copy under the map's name)"
                               else "a module-level force of the map fills the slot from its own cells when no private use filled it first") ]
                        Some slot
                | _ -> declined "the map's type is not an array type")
    slots
    |> List.collect (fun s -> s.Plan.AliasClass |> List.map (fun id -> (id, s)))
    |> Map.ofList
    |> setMemoSlots

/// The file-scope declarations of every built slot (ahead of every function).
let private memoSlotDecls () : string list =
    match memoSlots () with
    | [] -> []
    | slots -> (slots |> List.collect memoSlotDeclLines) @ [ "" ]

/// THE SLOT READERS (run-time loop versioning, CodeGenState.memoVersionedLoop):
/// for every read helper the rewrite left as written -- its body `d(i, ..)` of a
/// deferred module map by its own parameters -- that a built slot of `d`'s class
/// serves, a file-scope `static inline` function of the helper's parameters
/// returning the same subscript of the SLOT (no flag test, no fill: called only
/// where the slot's flag was found set). The slot is a stored array of the map's
/// own type, so the subscript reads it as a stored read of that kind does
/// (compact canonicalization included). Installs the table and returns the
/// definitions (after the slot declarations, ahead of every function).
let private installMemoSlotReaders (modul: IRModule) : string list =
    let readers =
        if (memoSlots ()).IsEmpty then []
        else
            let helpers = readHelperMaps ()
            modul.Functions |> List.choose (fun f ->
                match f.Body with
                | IRIndex (IRVar (d, dty), idxs, ident) when helpers.ContainsKey f.Id && f.Captures.IsEmpty ->
                    match memoSlotServing d (Some f.Id) with
                    // an eager slot has no flag: its helper is already a plain read
                    | Some slot when not slot.Eager ->
                        let reader = $"{slot.Slot}_at{f.Id}"
                        let pnames = f.Params |> List.mapi (fun k p -> (p.VarId, $"__blade_memo_k{k}"))
                        let names = Map.ofList ((d, slot.Slot) :: pnames)
                        let ret = irTypeToCpp f.RetType
                        let ps = List.zip f.Params pnames |> List.map (fun (p, (_, n)) -> $"{irTypeToCpp p.Type} {n}") |> String.concat ", "
                        let read = exprToCpp names (IRIndex (IRVar (d, dty), idxs, ident))
                        let test = if slot.Locked then $"{slot.Flag}.load(std::memory_order_acquire)" else slot.Flag
                        Some ((sanitizeCppName f.Name, reader, test), $"static inline {ret} {reader}({ps}) {{ return {read}; }}")
                    | _ -> None
                | _ -> None)
    setMemoSlotReaders (readers |> List.map fst)
    match readers with
    | [] -> []
    | rs -> (rs |> List.map snd) @ [ "" ]

/// ONE CELL OF A TOTAL MAP (lead ruling L25 (2)). A `__bfr` read helper's body is
/// `d(i, ..)` of a deferred module map `d`: a private evaluation builds the whole
/// map to fetch one cell. When `d` cannot fail (CodeGenBinding.deferredBinderIsTotal,
/// the IRTotality.auditApply reading the memo planner and Lowering's binderTotal
/// apply) and its value is a plain map -- one resolvable kernel, no Reynolds wrapper,
/// no co-iteration, a scalar kernel result, operands that are stored arrays,
/// parameters or one-slot ranges -- the helper's body becomes the kernel applied at
/// that cell: the operands read at the cell's subscripts, operand by operand (each
/// stored read canonicalizes its own compact storage), and the map's own compact
/// rank-2 groups canonicalized as a stored read of that kind reads them (symmetric:
/// the ordered pair; antisymmetric: the ordered pair with its sign, zero on the
/// diagonal; Hermitian: the ordered pair, conjugated when swapped). The map is never
/// built there. Returns the module with those helper bodies replaced, and records
/// `one-cell-read v1` either way. Runs ahead of the callables table, so every
/// analysis of the emission reads the new body.
/// THE CALLABLES WHOSE BODY CAN RUN MORE THAN ONCE IN ONE STATEMENT, with the
/// reason each one can (the one-cell read's cost condition, lead ruling of the
/// review's cost defect). A callable can when it is
///   - named anywhere but the head of a call: a map, fold, join, stage, sort or
///     group kernel, a callback argument, a stored, bound or returned value (the
///     traversal or the callee holding it may run it per cell -- not followed
///     further: fail towards "repeatedly");
///   - called inside a loop of the program's own (a let-rec step, a while guard,
///     a replicate: IRForRange / IRReplicate);
///   - recursive (a cycle of calls through it);
///   - called by a callable that can.
/// A name bound to a callable (a binding or a let whose value is the plain name)
/// is the callable: its calls are calls of it.
let private repeatableCallables (modul: IRModule) : Map<IRId, string> =
    let funcById = modul.Functions |> List.map (fun f -> (f.Id, f)) |> Map.ofList
    let aliases = System.Collections.Generic.Dictionary<IRId, IRId>()
    for b in modul.Bindings do
        match b.Value with
        | IRVar (x, _) -> aliases[b.Id] <- x
        | _ -> ()
    let noteLets (root: IRExpr) =
        iterIRExpr (fun n -> match n with IRLet (id, IRVar (x, _), _) -> aliases[id] <- x | _ -> ()) root
    for b in modul.Bindings do noteLets b.Value
    for f in modul.Functions do noteLets f.Body
    let resolve (id: IRId) : IRId option =
        let mutable cur = id
        let mutable result = None
        let mutable steps = 0
        while result.IsNone && steps < 256 do
            steps <- steps + 1
            if funcById.ContainsKey cur then result <- Some cur
            else
                match aliases.TryGetValue cur with
                | true, next when next <> cur -> cur <- next
                | _ -> steps <- 256
        result
    let reasons = System.Collections.Generic.Dictionary<IRId, string>()
    let calls = System.Collections.Generic.Dictionary<IRId, System.Collections.Generic.HashSet<IRId>>()
    let mark (c: IRId) (why: string) = if not (reasons.ContainsKey c) then reasons[c] <- why
    let shownOf (c: IRId) = match Map.tryFind c funcById with Some f -> f.SourceName | None -> string c
    let rec walk (container: IRId option) (inLoop: bool) (e: IRExpr) : unit =
        StackGuard.check "one-cell read (repeat analysis)" Blade.Ast.noSpan
        match e with
        | IRApp (IRVar (h, _), args, _) | IRAppAt (IRVar (h, _), args, _, _) when (resolve h).IsSome ->
            let c = (resolve h).Value
            (match container with
             | Some k -> (match calls.TryGetValue k with
                          | true, s -> s.Add c |> ignore
                          | _ -> calls[k] <- System.Collections.Generic.HashSet<IRId>([ c ]))
             | None -> ())
            if inLoop then mark c "it is called inside a loop of the program (a let-rec step, a while guard or a replicate)"
            for a in args do walk container inLoop a
        | IRVar (id, _) ->
            match resolve id with
            | Some c ->
                mark c "it is named as a value (a kernel, a stage, a callback or a stored function), which may run it once per cell"
            | None -> ()
        | IRLet (_, IRVar (x, _), body) when (resolve x).IsSome -> walk container inLoop body
        | IRForRange (_, lo, hi, body) ->
            walk container inLoop lo
            walk container inLoop hi
            walk container true body
        | IRReplicate (count, body) ->
            walk container inLoop count
            walk container true body
        | _ -> childrenOf e |> List.iter (walk container inLoop)
    for b in modul.Bindings do
        match b.Value with
        | IRVar (x, _) when (resolve x).IsSome -> ()
        | v -> walk None false v
    for f in modul.Functions do walk (Some f.Id) false f.Body
    // recursion: a callable that reaches itself through calls
    let callees (c: IRId) = match calls.TryGetValue c with | true, s -> List.ofSeq s | _ -> []
    for f in modul.Functions do
        let seen = System.Collections.Generic.HashSet<IRId>()
        let stack = System.Collections.Generic.Stack<IRId>(callees f.Id)
        let mutable cyc = false
        while not cyc && stack.Count > 0 do
            let c = stack.Pop()
            if c = f.Id then cyc <- true
            elif seen.Add c then for d in callees c do stack.Push d
        if cyc then mark f.Id "it is recursive"
    // a callee of a callable that can run repeatedly can too
    let work = System.Collections.Generic.Queue<IRId>(reasons.Keys |> List.ofSeq)
    while work.Count > 0 do
        let c = work.Dequeue()
        for d in callees c do
            if not (reasons.ContainsKey d) then
                // the root reason, carried down the chain: "it is ..." -> "`c` is ..."
                reasons[d] <- $"it is called from `{shownOf c}`, which {reasons[c].Substring 3}"
                work.Enqueue d
    reasons |> Seq.map (fun kv -> (kv.Key, kv.Value)) |> Map.ofSeq

let private rewriteOneCellReads (modul: IRModule) : IRModule =
    let deferred = Blade.IRLift.computeDeferredIds modul.Bindings
    let byId = modul.Bindings |> List.map (fun b -> (b.Id, b)) |> Map.ofList
    let valueOf = modul.Bindings |> List.filter (fun b -> deferred.Contains b.Id) |> List.map (fun b -> (b.Id, b.Value)) |> Map.ofList
    setReadHelperMaps Map.empty
    if valueOf.IsEmpty then modul else
    let repeatable = repeatableCallables modul
    let probe = { emptyContext () with DeferredComputations = valueOf }
    // WALKER: spine -- follows a deferred alias chain to its root binder; default id = "this binder is the root", safe because the caller then reads that binder's value and rewrites only a plain map
    let rec root (seen: Set<IRId>) (id: IRId) =
        match Map.tryFind id valueOf with
        | Some (IRVar (src, _)) when not (seen.Contains src) && valueOf.ContainsKey src -> root (seen.Add id) src
        | _ -> id
    let record (name: string) (outcome: Blade.Effects.DecisionOutcome) (evidence: string list) =
        recordCodegenDecision "one-cell-read" name outcome evidence
    let le a b = IRBinOp (IRElementwise, IRLe, a, b, SrcLoc.Nowhere)
    let lt a b = IRBinOp (IRElementwise, IRLt, a, b, SrcLoc.Nowhere)
    let eq a b = IRBinOp (IRElementwise, IREq, a, b, SrcLoc.Nowhere)
    let cellBody (info: ApplyInfo) (idxs: IRExpr list) : Result<IRExpr, string> =
        // THE OPERAND'S VALUE AT THE CELL whose subscripts (this operand's share,
        // `mine`) are positions 0 .. extent - 1 of the map's slots:
        //   a stored array or a parameter -- its own stored read at those
        //     positions, `a(mine)` (the operand's slots ARE the map's slots, so the
        //     read is the one the traversal makes, compact canonicalization included);
        //   a one-slot plain range whose start and extent are compile-time integers
        //     -- the range's value at position k, `lo + k` (lo = 0 for `range<I>`
        //     and `0..n`), the int64 the traversal computes
        //     (CodeGenExprSupport.rangeBoundLines: `lo + position`);
        //   anything else is declined: a range with a bound known only at run time,
        //     a range over several slots or over a compact or keyed domain (a struct
        //     domain such as `range<Band>`, a CompoundIdx / SparseIdx space: keyed,
        //     not positional), a halo window, a reversed view, a deferred operand.
        let operandAt (a: IRExpr) : Result<IRExpr list -> IRExpr, string> =
            match a with
            | IRVar (aid, _) when valueOf.ContainsKey aid -> Error "a deferred operand (its cells are another map's)"
            | IRVar _ | IRParam _ -> Ok (fun mine -> IRIndex (a, mine, None))
            | IRRange ([ ix ], offset) ->
                if ix.Tag |> Option.exists (fun t -> t.StartsWith haloWinTagPrefix) then Error "a halo window operand"
                elif ix.IxKind <> IxKPlain then Error "a range over a keyed or constrained domain (its cells are keys, not positions)"
                elif ix.Rank <> 1 || ix.Symmetry <> SymNone then Error "a range over a compact (SymIdx / AntisymIdx / HermitianIdx) index type"
                else
                    let lo = match offset with None -> Some 0L | Some o -> tryEvalIntIR o
                    match lo, tryEvalIntIR ix.Extent with
                    | Some 0L, Some _ -> Ok (fun mine -> mine.Head)
                    | Some l, Some _ -> Ok (fun mine -> IRBinOp (IRElementwise, IRAdd, IRLit (IRLitInt l), mine.Head, SrcLoc.Nowhere))
                    | _ -> Error "a range whose bounds are known only at run time"
            | IRRange _ -> Error "a range over several slots"
            | _ -> Error "an operand that is not a stored array, a parameter or a one-slot range"
        let operands = info.Arrays |> List.map operandAt
        match stripUnits info.OutputType with
        | _ when info.IsCoIteration -> Error "a co-iteration (zip)"
        | _ when info.HasReynolds -> Error "a Reynolds kernel"
        | _ when info.KernelOutputRank <> 0 || not info.KernelTDims.IsEmpty -> Error "an array-valued kernel"
        | _ when operands |> List.exists Result.isError ->
            Error (operands |> List.pick (function Error why -> Some why | Ok _ -> None))
        | _ when info.SDimsPerArray.Length <> info.Arrays.Length || List.sum info.SDimsPerArray <> idxs.Length -> Error "the read's subscripts do not cover the traversed slots"
        | ArrayElem at ->
            match resolveKernel info.Kernel with
            | None -> Error "an unresolved kernel"
            | Some rk when rk.Reynolds.HasReynolds -> Error "a Reynolds kernel"
            | Some _ ->
            let groups = at.IndexTypes |> List.map (fun ix -> (max 1 ix.Rank, ix.Symmetry, ix.IxKind))
            if groups |> List.sumBy (fun (r, _, _) -> r) <> idxs.Length then Error "the map's index types do not match the read's subscripts"
            elif groups |> List.exists (fun (r, s, k) -> k <> IxKPlain || s = SymWreath || (r > 2 && s <> SymNone) || (r = 2 && s = SymNone)) then
                Error "a storage kind other than dense or a rank-2 compact group"
            else
            let zero =
                match stripUnits at.ElemType with
                | IRTScalar ETFloat64 -> Some (IRLit (IRLitFloat 0.0))
                | IRTScalar ETFloat32 -> Some (IRLit (IRLitFloat32 0.0f))
                | IRTScalar (ETInt64 | ETInt32 | ETNat32 | ETNat64) -> Some (IRLit (IRLitInt 0L))
                | _ -> None
            if groups |> List.exists (fun (_, s, _) -> s = SymAntisymmetric) && zero.IsNone then Error "an antisymmetric map of a non-real element" else
            // the kernel at the cell whose flat subscripts are `slots`
            let cell (slots: IRExpr list) =
                let (args, _) =
                    // every operand is Ok here (an Error declined above)
                    List.zip (operands |> List.choose (function Ok valueAt -> Some valueAt | Error _ -> None)) info.SDimsPerArray
                    |> List.fold (fun (acc, rest: IRExpr list) (valueAt, s) ->
                        let mine = List.take s rest
                        (acc @ [ valueAt mine ], List.skip s rest)) ([], slots)
                IRApp (info.Kernel, args, at.ElemType)
            // the compact groups' first slot positions, in order
            let compactAt =
                groups |> List.fold (fun (acc, pos) (r, s, _) ->
                    ((if r = 2 && s <> SymNone then acc @ [ (pos, s) ] else acc), pos + r)) ([], 0) |> fst
            let rec canon (gs: (int * SymmetryClass) list) (slots: IRExpr list) =
                match gs with
                | [] -> cell slots
                | (p, s) :: rest ->
                    let i = slots[p]
                    let j = slots[p + 1]
                    let swapped = slots |> List.mapi (fun k e -> if k = p then j elif k = p + 1 then i else e)
                    match s with
                    | SymSymmetric -> IRIf (le i j, canon rest slots, canon rest swapped)
                    | SymAntisymmetric -> IRIf (lt i j, canon rest slots, IRIf (eq i j, zero.Value, IRUnaryOp (IRNeg, canon rest swapped)))
                    | _ -> IRIf (le i j, canon rest slots, IRUnaryOp (IRConj, canon rest swapped))
            Ok (canon compactAt idxs)
        | _ -> Error "the map's type is not an array type"
    let helperMaps = System.Collections.Generic.Dictionary<IRId, IRExpr>()
    // a read helper of map root `r` the rewrite would serve one cell at a time
    let helperRoot (f: IRFuncDef) : (IRId * IRExpr list) option =
        match f.Body with
        | IRIndex (IRVar (d, _), idxs, _)
            when valueOf.ContainsKey d && f.Captures.IsEmpty && idxs.Length = f.Params.Length
                 && List.forall2 (fun (ix: IRExpr) (p: IRParam) -> match ix with IRVar (pid, _) -> pid = p.VarId | _ -> false) idxs f.Params ->
            Some (root Set.empty d, idxs)
        | _ -> None
    let oneCellServes (f: IRFuncDef) : IRId option =
        match helperRoot f with
        | Some (r, idxs) when Blade.OptimizeGates.oneCellReadEnabled () && not (repeatable.ContainsKey f.Id) ->
            match Map.tryFind r valueOf with
            | Some (IRApplyCombinator info) when deferredBinderIsTotal probe r && Result.isOk (cellBody info idxs) -> Some r
            | _ -> None
        | _ -> None
    // THE EAGER SLOT WINS (L30 item 4): a map whose plan is eager and that some use
    // reads whole (a use not served one cell at a time, or a module-level force)
    // has its slot filled at its binding anyway; there a slot read is one load, so
    // its one-cell-served helpers read the slot instead of evaluating the kernel
    let eagerSlotRoots : Set<IRId> =
        let funcById = modul.Functions |> List.map (fun f -> (f.Id, f)) |> Map.ofList
        (if Blade.Optimize.privateMemoEnabled () then Blade.OptimizePrivateMemo.allPlans () else [])
        |> List.filter (fun p ->
            p.FillMode = Blade.OptimizePlans.MemoFillEager
            && (p.ModuleForceAt.IsSome
                || p.Uses |> List.exists (fun u ->
                    match Map.tryFind u.Callable funcById with
                    | Some f -> oneCellServes f <> Some p.MapId
                    | None -> true)))
        |> List.map _.MapId
        |> Set.ofList
    let funcs =
        modul.Functions |> List.map (fun f ->
            match f.Body with
            // a read helper's shape (Lowering's `__bfr`): no captures, the body one
            // subscript of a deferred binder by exactly its own parameters, in order
            | IRIndex ((IRVar (d, _) as binder), idxs, _)
                when valueOf.ContainsKey d && f.Captures.IsEmpty && idxs.Length = f.Params.Length
                     && List.forall2 (fun (ix: IRExpr) (p: IRParam) -> match ix with IRVar (pid, _) -> pid = p.VarId | _ -> false) idxs f.Params ->
                helperMaps[f.Id] <- binder
                let r = root Set.empty d
                let shown = match Map.tryFind r byId with Some b -> b.Name | None -> string r
                match Map.tryFind r valueOf with
                | Some (IRApplyCombinator info) when deferredBinderIsTotal probe r ->
                    match cellBody info idxs with
                    // THE COST CONDITION: one kernel call per read wins only when
                    // the read runs a bounded number of times per statement; a read
                    // that can run per cell of a traversal or per step of a loop
                    // re-evaluates the kernel each time, where the slot pays the
                    // map's cells once
                    | Ok _ when repeatable.ContainsKey f.Id ->
                        record shown (Blade.Effects.Declined $"`{f.Name}` reads `{shown}` whole: the read can run repeatedly in one statement ({repeatable[f.Id]}), so the kernel would be evaluated per read; the map's cells are computed once instead") []
                        f
                    | Ok _ when eagerSlotRoots.Contains r ->
                        record shown (Blade.Effects.Declined $"`{f.Name}` reads `{shown}` whole: `{shown}` has an eager slot (another use reads it whole), filled at its binding, and a slot read is one load, cheaper than evaluating the kernel") []
                        f
                    | Ok _ when not (Blade.OptimizeGates.oneCellReadEnabled ()) ->
                        record shown (Blade.Effects.Declined $"`{f.Name}` reads `{shown}` whole: disabled by BLADE_ONE_CELL_READ") []
                        f
                    | Ok body ->
                        record shown Blade.Effects.Applied [ $"`{f.Name}` (a read in `{f.SourceName}`) evaluates `{shown}`'s kernel at the read cell; the map is not built (it cannot fail: IRTotality)" ]
                        { f with Body = body }
                    | Error why ->
                        record shown (Blade.Effects.Declined $"`{f.Name}` reads `{shown}` whole: {why}") []
                        f
                | Some (IRApplyCombinator _) ->
                    record shown (Blade.Effects.Declined $"`{f.Name}` reads `{shown}` whole: the map may fail (IRTotality), so its first failing cell must fail the read") []
                    f
                | _ ->
                    record shown (Blade.Effects.Declined $"`{f.Name}` reads `{shown}` whole: its value is not a plain map") []
                    f
            | _ -> f)
    setReadHelperMaps (helperMaps |> Seq.map (fun kv -> (kv.Key, kv.Value)) |> Map.ofSeq)
    if List.forall2 (fun (a: IRFuncDef) (b: IRFuncDef) -> obj.ReferenceEquals (a, b)) funcs modul.Functions then modul
    else { modul with Functions = funcs }

/// The module-level bindings that MUST be nameable at namespace scope -- S0 of
/// docs/plan-kernel-body-materialization.md section 6.
///
/// A callable's captures are forwarded (or, for an inlined kernel body, read
/// directly) in the scope of whoever references it. For a MAIN-LOCAL referrer
/// that scope is inside `main()`, where every module-level binding is already
/// a local, so nothing is needed. For a FILE-SCOPE referrer -- a top-level
/// `function`, or a lifted kernel emitted as a free C++ function -- the module
/// binding has no name at all, and the emitted call/loop names an undeclared
/// identifier.
///
/// So: for every file-scope callable `f`, every callable `c` that `f`'s body
/// references contributes its module-level captures, minus the ones `f` can
/// already name (its own params and its own capture params -- a lifted kernel
/// forwards its inner kernel's captures through its own signature, which is
/// why nesting terminates here rather than cascading).
///
/// The set is deliberately DEMAND-driven: a module binding captured only by
/// kernels whose call sites all sit in `main()` is left exactly where it was.
let private computeModuleCaptureHoistIds
        (modul: IRModule) (mainLocalFuncIds: Set<IRId>) : Set<IRId> =
    let moduleBindingIds = modul.Bindings |> List.map (_.Id) |> Set.ofList
    if Set.isEmpty moduleBindingIds then Set.empty
    else
    let byId = modul.Functions |> List.map (fun f -> (f.Id, f)) |> Map.ofList
    modul.Functions
    |> List.filter (fun f -> not (Set.contains f.Id mainLocalFuncIds))
    |> List.collect (fun f ->
        let nameable =
            Set.union
                (f.Params |> List.map (_.VarId) |> Set.ofList)
                (f.Captures |> List.map (_.Id) |> List.filter (isDeferredCaptureMarker >> not) |> Set.ofList)
        // G246: names carried by the body's types (range keys / masks) too
        Set.union (collectVarRefsIR f.Body) (Blade.Optimize.embeddedExtentExprs f.Body |> List.map collectVarRefsIR |> Set.unionMany)
        |> Set.toList
        |> List.collect (fun rid ->
            if rid = f.Id then []
            // The body's OWN read of a module binding. A function that reads
            // one is normally main-local, but not when it is reachable from a
            // kernel that captures an enclosing function's parameter
            // (`cannotBeMainLocal` in computeMainLocalFuncIds): then it is a
            // namespace-scope function spelling a main() local --
            // `sq(w, n)` reading `xs` from the kernel inside `loss(w)`.
            elif Set.contains rid moduleBindingIds && not (Set.contains rid nameable) then [ rid ]
            // a map local to a top-level block (installDeferredCaptureValues), which
            // this body evaluates privately. Its callable is main-local, unless it
            // captures an enclosing kernel's parameter (G940)
            elif not (Set.contains rid moduleBindingIds) && isDeferredCaptureMarker rid then [ rid ]
            else
                match Map.tryFind rid byId with
                | Some c ->
                    c.Captures
                    |> List.map (_.Id)
                    |> List.filter (fun cid ->
                        Set.contains cid moduleBindingIds && not (Set.contains cid nameable))
                | None -> []))
    |> Set.ofList
    // G190 (b), (d): a demanded DEFERRED module map is forced privately INSIDE
    // the namespace-scope body that reads it (genFuncBodyScoped's statement
    // pre-pass), so its producer runs there and spells ITS inputs -- the
    // module bindings its value and its kernels' captures name -- which must
    // be nameable at namespace scope too, transitively (a deferred map over
    // another deferred map). `let delayed = method_for(forcing) <@> ..` read
    // by such a body left `forcing` a main() local (BL9002 at g++).
    |> fun demanded ->
        let byBinding = modul.Bindings |> List.map (fun b -> (b.Id, b)) |> Map.ofList
        let isDeferredForm (v: IRExpr) =
            match v with
            | IRApplyCombinator _ | IRComposeApply _ | IRFunctorMap _ | IRChoice _ | IRFallback _ | IRGuard _
            | IRParallel _ | IRFusion _ | IRBind _ | IRZip _ | IRVar _ | IRTuple _ -> true
            | _ -> false
        let inputsOf (value: IRExpr) =
            // a run-time range's bounds stand in its index types (G982, as G246 above)
            let refs =
                Set.union (collectVarRefsIR value)
                          (Blade.Optimize.embeddedExtentExprs value |> List.map collectVarRefsIR |> Set.unionMany)
            let kernelCaps =
                refs |> Set.toList |> List.collect (fun r ->
                    match Map.tryFind r byId with
                    | Some c -> c.Captures |> List.map (_.Id)
                    | None -> [])
            Set.union refs (Set.ofList kernelCaps) |> Set.intersect moduleBindingIds
        // a deferred-module-value MARKER evaluates the value the marker table holds
        // (installDeferredCaptureValues: a projection of a wholly deferred tuple is
        // its member, a let chain its final form), so that value's inputs too
        let markerInputs (id: IRId) =
            match deferredCaptureValue id with
            | Some v -> inputsOf v
            | None -> Set.empty
        let rec grow (acc: Set<IRId>) (frontier: Set<IRId>) =
            let next =
                frontier |> Set.fold (fun s id ->
                    match Map.tryFind id byBinding with
                    | Some b when isDeferredForm b.Value -> Set.unionMany [ s; inputsOf b.Value; markerInputs id ]
                    | _ -> Set.union s (markerInputs id)) Set.empty
            let fresh = Set.difference next acc
            if Set.isEmpty fresh then acc else grow (Set.union acc fresh) fresh
        Set.intersect moduleBindingIds (grow demanded demanded)

/// Emit one module-level binding, promoting its DECLARATION to namespace scope
/// when `hoistIds` demands it and the emitted shape allows the split (see
/// `tryHoistModuleBindingDecl`). Falls back to the unmodified emission -- the
/// pre-S0 status quo -- for any binding whose definition is not a single
/// ordinary `TYPE NAME = RHS;` line.
let private genModuleBinding
        (ctx: CodeGenContext) (binding: IRBinding) (builder: IRBuilder)
        (hoistIds: Set<IRId>) : string list * CodeGenContext =
    let atBinding =
        { ctx with TopLevelProviderRead = if ctx.ProviderReads.ContainsKey binding.Id then Some binding.Id else None }
    // Sibling maps (Optimize.planSiblingMaps): the group protocol around
    // every module binding (CodeGenLoopNest.siblingArmBegin / siblingArmEnd)
    siblingArmBegin binding.Id (bindingCppName binding) siblingPreflight
    let (code, emittedCtx) =
        match ctx.PrivateSpoolRegion with
        | Some region when obj.ReferenceEquals(binding, region.Plan.Producer) && not region.Committed ->
            match Blade.CodeGenPrivateSpool.tryGenerate atBinding region.Plan with
            | Ok lines ->
                Blade.CodeGenPrivateSpool.record binding.Name Blade.Effects.Applied
                    ([ "private-statistic-spool-v1: exact stored F64 bits, serial/repro and contraction off"
                       "retained normal-window decode/input capacity; append faults drain original source windows"
                       "tracked workspace and serialized disk only; terminal publication follows replay/EOF/cleanup"
                       "route: spool (the resident intermediate exceeds the resident allowance)" ]
                     @ Blade.CodeGenPrivateSpool.selectionEvidence region.Plan (int64 region.Plan.Policy.BlockCells)
                     @ [ "run record: private_spool member (cells, blocks, payload bytes written / read, logical disk high water, planned reservation, grant)" ])
                lines, { atBinding with PrivateSpoolRegion = Some { region with Committed = true } }
            | Error why ->
                Blade.CodeGenPrivateSpool.record binding.Name (Blade.Effects.Declined why) []
                genBinding { atBinding with PrivateSpoolRegion = None } binding builder
        | Some region when region.Committed
                           && ([region.Plan.Statistic;region.Plan.Barrier;region.Plan.Terminal]
                               |> List.exists (fun b -> obj.ReferenceEquals(b,binding))) -> [], atBinding
        | _ -> genBinding atBinding binding builder
    let code = code @ siblingArmEnd binding.Id (bindingCppName binding)
    let ctx' = { emittedCtx with TopLevelProviderRead = ctx.TopLevelProviderRead }
    // THE EAGER FILL (lead ruling L30): a slot whose whole fill is proved total is
    // filled here, at the map's binding in its module's top-level code, once and
    // unguarded -- the map's cells exactly as a private force evaluates them.
    // Every use after this point in program order reads the slot with no test.
    let eagerFill =
        memoSlots ()
        |> List.filter (fun s -> s.Eager && s.Plan.MapId = binding.Id)
        |> List.collect (fun slot ->
            let ind = indentStr emittedCtx
            let head = [ $"{ind}// private-memo v1: the slot of `{slot.Plan.MapName}` filled at its binding (fill mode eager)" ]
            match Map.containsKey binding.Id emittedCtx.DeferredComputations, Map.tryFind binding.Id emittedCtx.VarNames with
            | false, Some cpp ->
                // the binding is stored under its own name: its cells are copied
                head @ memoGuarded ind slot (memoStoreInto (ind + "    ") slot cpp emittedCtx.VarNames)
            | true, _ -> head @ memoFillLines emittedCtx builder slot binding.Id
            | _ -> head @ memoFillLines { emittedCtx with DeferredComputations = Map.add binding.Id binding.Value emittedCtx.DeferredComputations } builder slot binding.Id)
    let code = code @ eagerFill
    if not (Set.contains binding.Id hoistIds) then (code, ctx')
    else
        // A demanded DEFERRED map whose value opens with lets (`let A =
        // method_for(v, -v) <@> k`: the lift pass binds the inline `-v` to a
        // let of A's own value). Those lets are emitted here, at the binding,
        // as main() locals, and the deferred form that names them is forced
        // privately inside the namespace-scope body that reads the map -- a
        // kernel nested in a kernel, lifted to a free function, spelled a
        // main() local (BL9002 at g++; ChatGPT review of 7c232bd6, finding
        // 1: a packed `reduce(A, (+), axes = 2)` is such a nest). Their
        // declarations move to namespace scope with the map's own; each is
        // still assigned at this program point, as before.
        // WALKER: spine -- the lets a module binding's value OPENS with are
        // exactly the names its emission declares in main() ahead of the
        // deferred form; any other node declares none here.
        let rec openingLets (e: IRExpr) : IRId list =
            match e with
            | IRLet (id, _, body) -> id :: openingLets body
            | _ -> []
        let code =
            if not (Map.containsKey binding.Id emittedCtx.DeferredComputations) then code
            else
                (code, openingLets binding.Value |> List.choose (fun id -> Map.tryFind id emittedCtx.VarNames))
                ||> List.fold (fun lines letName ->
                    match tryHoistModuleBindingDecl letName lines with
                    | Some (decl, rewritten) ->
                        (moduleGlobalDeclsCell ()).AppendDistinct decl
                        rewritten
                    | None -> lines)
        let name = bindingCppName binding
        match tryHoistModuleBindingDecl name code with
        | Some (decl, rewritten) ->
            let cell = moduleGlobalDeclsCell ()
            cell.AppendDistinct decl
            (rewritten, ctx')
        | None ->
            // Status quo, plus a breadcrumb: this binding stays a main() local
            // even though a namespace-scope body wants to name it. Nothing is
            // broken TODAY only because the call that would name it is not
            // generated yet; when it is, the C++ error lands here.
            (code @ [ sprintf "%s// (module binding '%s' is demanded at namespace scope but its emitted \
shape has no single `TYPE %s = ...;` definition line to split -- see tryHoistModuleBindingDecl)"
                              (indentStr ctx) name name ], ctx')

/// MEMBERSHIP HOISTING's placement around one module binding
/// (Optimize.planMembershipHoist): for each plan whose host is `binding`, the
/// build of its file-scope structure over the stored set -- emitted
/// immediately before the host's own code, the set's cells read once -- and
/// its free immediately after (the structure is BLADE_MEMBER_NONE again, so a
/// probe outside the host's window takes the as-written scan). Empty for any
/// other binding.
let private memberHoistBracket (ctx: CodeGenContext) (modul: IRModule) (binding: IRBinding) : string list * string list =
    let ind = indentStr ctx
    let pieces =
        Blade.Optimize.MemberHoistTable.plansOf binding.Id
        |> List.map (fun p ->
            // FAIL CLOSED (Codex diff review of W2-1, finding 2): the build
            // reads the set's STORED cells here, before the host's first
            // statement, so it is emitted only when this emission holds them:
            // the set is bound, not a deferred computation, not streamed, and
            // a rank-1 array. (A deferred map captured by the host is forced
            // in the host's own prelude, AFTER this point. An alias of one is
            // usually not deferred: an ordinary `let B = lazy` is assignable,
            // so genVarAliasBinding forces `lazy` and deep-copies B at B's own
            // site; only a NON-assignable alias propagates the deferral --
            // either way the map's entry tells.) Otherwise nothing is built
            // (the probes test `kind` and scan as written) and the plan says so.
            let unavailable =
                match modul.Bindings |> List.tryFind (fun b -> b.Id = p.SetId) with
                | None -> Some "it is not a binding of this module"
                | Some sb ->
                    if not (Map.containsKey sb.Id ctx.VarNames) then Some "it is not bound at the build point"
                    elif Map.containsKey sb.Id ctx.DeferredComputations then Some "it is a deferred computation at the build point (no stored cells)"
                    elif (streamedBindingName sb.Id).IsSome then Some "it is a streamed provider read (no stored cells)"
                    else
                        match sb.Type with
                        | ArrayElem at when at.IsVirtual -> Some "it is a virtual array (no stored cells)"
                        | ArrayElem at when at.IndexTypes.Length = 1 -> None
                        | _ -> Some "it is not a rank-1 array"
            match unavailable, modul.Bindings |> List.tryFind (fun b -> b.Id = p.SetId) with
            | None, Some sb ->
                let name = exprToCppCtx ctx (IRVar (sb.Id, sb.Type))
                let g = memberHoistGlobalName p.HostId p.SetId
                let compound =
                    match sb.Type with
                    | ArrayElem at -> isCompoundArrayType at
                    | _ -> false
                let (cells, m) =
                    if compound then ($"{name}.data", $"(int64_t)({name}.idx->cardinality)")
                    else ($"nested_array_utilities::pool_base({name}.data)", $"(int64_t)({literalOrRuntimeExtent sb.Type name 0})")
                let how =
                    if p.Forced = 0 then "the preferred representation chosen from (M, min, max)"
                    else $"BLADE_MEMBER_HOIST={Blade.Optimize.memberRepName p.Forced}"
                ([ $"{ind}// member-hoist v1: `{p.HostName}`'s probes of `{p.SetName}` read ONE search structure built here ({how}; blade_member.h; the build reports the actual representation)"
                   $"{ind}blade_member_build_i64(&{g}, {cells}, {m}, {p.Forced});"
                   $"{ind}blade_member_note_i64(&{g}, {escapeStringLit p.HostName}, {escapeStringLit p.SetName});" ],
                 [ $"{ind}blade_member_free_i64(&{g});" ])
            | why, _ ->
                let why = defaultArg why "it is not available"
                recordCodegenDecision "member-hoist" p.HostName
                    (Blade.Effects.Declined $"C++ emission: the planned build over `{p.SetName}` is not emitted -- {why}; the probes scan as written")
                    [ "fail closed: no structure without the set's stored cells at the build point" ]
                ([ $"{ind}// member-hoist v1: no structure over `{p.SetName}` for `{p.HostName}` -- {why}; the probes scan as written" ], []))
    (pieces |> List.collect fst, pieces |> List.collect snd)

/// The bindings-and-functions emission order, as ONE definition shared by
/// `genModule` and `genModuleSplit` so the two can never drift.
///
/// Order is by IRId -- a lower id was created earlier in the source -- with one
/// correction: a function a pass SYNTHESIZED from another (an entry in
/// `IRModule.DerivedFuncOrigins`, e.g. a shape specialization) is keyed
/// on its ORIGIN's id, not its own. Its own id is freshly minted and therefore
/// the largest in the module, which would sort it after every call site that
/// references it. That is fatal for anything `computeMainLocalFuncIds` puts
/// inside `main()` as a `std::function` local: those get no forward
/// declaration, so a use before the definition is "'<name>' was not declared in
/// this scope" rather than a link-time detail.
///
/// Producers place the copy immediately after its origin in `Functions`; this
/// key plus a STABLE sort then reproduces that adjacency in the merged stream,
/// so the copy is emitted at exactly the origin's program point and is in scope
/// for precisely the call sites the origin was in scope for.
///
/// A second correction, for MAIN-LOCAL functions only (`mainLocalFuncIds`):
/// one is moved up to just before the earliest binding that names it,
/// directly or through another main-local function. The case is a kernel
/// lambda lifted out of a binding's own expression -- its fresh id sorts
/// AFTER that binding -- that is main-local (it calls a function reading a
/// module binding) and that the nest CALLS by name rather than inlining (its
/// body is statement-shaped): `let z = x / sqrt(scale(x * x))` emitted `z`'s
/// loop, then the `std::function` it calls ("'__lambda_54' was not declared in
/// this scope"). Functions moved to the same point keep callees before
/// callers. Nothing a moved function reads can come later: its captures and
/// callees are named by the binding's own expression, which already follows
/// them. A file-scope function is never moved -- it is forward-declared.
/// A binding NAMES what its whole payload names (`bindingPayload`): the value
/// of a `compound(dense, mask)`, a `sparse(..)` or a random fill is a
/// placeholder, its operands sit in the module's side tables, and the
/// predicate lambda of `compound(arr, mask(arr, lambda(v) -> v > lim(0)))` is
/// named only there (G410: BL9002, "'__lambda_22' was not declared").
let private emissionOrderedItems (modul: IRModule) (mainLocalFuncIds: Set<IRId>) : (IRId * Choice<IRBinding, IRFuncDef>) list =
    // TRANSITIVELY, because derivation composes: shape monomorphization
    // specializes the copies HM monomorphization produced, so a
    // `f_HM_..._shape_...` names an HM spec as its origin, and that spec's own
    // id is itself freshly minted and sorts late. Following one link left the
    // shape copy after its call sites again -- the same
    // "'lswosa_HM_..._shape_...' was not declared in this scope" the one-level
    // rule was written to prevent. Bounded by the number of entries and
    // guarded against a cycle (which would be a producer bug, not a shape a
    // program can request).
    let orderKey (id: IRId) =
        let rec follow (cur: IRId) (fuel: int) =
            if fuel <= 0 then cur
            else
                match Map.tryFind cur modul.DerivedFuncOrigins with
                | Some originId when originId <> cur -> follow originId (fuel - 1)
                | _ -> cur
        follow id (Map.count modul.DerivedFuncOrigins + 1)
    let bindingItems = modul.Bindings |> List.map (fun b -> (b.Id, Choice1Of2 b))
    let funcItems = modul.Functions |> List.map (fun f -> (f.Id, Choice2Of2 f))
    // The main-local functions each binding and each main-local function
    // names (a function-typed capture is a name too).
    let mainLocal = modul.Functions |> List.filter (fun f -> Set.contains f.Id mainLocalFuncIds)
    let mainLocalRefs (e: IRExpr) = Set.intersect (Set.union (collectVarRefsIR e) (rangeBoundRefs e)) mainLocalFuncIds
    let funcRefs =
        mainLocal
        |> List.map (fun f ->
            let refs = Set.union (mainLocalRefs f.Body) (f.Captures |> List.map (_.Id) |> Set.ofList)
            (f.Id, Set.remove f.Id (Set.intersect refs mainLocalFuncIds)))
        |> Map.ofList
    // Earliest use: the smallest key of a binding naming the function, or of
    // the earliest use of a main-local function naming it (a fixpoint: uses
    // only move earlier, and are bounded by the binding keys).
    let earliest =
        let init =
            mainLocal |> List.map (fun f -> (f.Id, orderKey f.Id)) |> Map.ofList
        let fromBindings =
            modul.Bindings |> List.fold (fun (acc: Map<IRId, IRId>) b ->
                let k = orderKey b.Id
                Blade.Optimize.bindingPayload modul b |> List.map mainLocalRefs |> Set.unionMany |> Set.fold (fun a fid ->
                    match Map.tryFind fid a with
                    | Some cur when k < cur -> Map.add fid k a
                    | _ -> a) acc) init
        let rec settle (acc: Map<IRId, IRId>) (fuel: int) =
            let next =
                funcRefs |> Map.fold (fun (a: Map<IRId, IRId>) gid callees ->
                    let kg = a[gid]
                    callees |> Set.fold (fun a2 fid ->
                        match Map.tryFind fid a2 with
                        | Some cur when kg < cur -> Map.add fid kg a2
                        | _ -> a2) a) acc
            if next = acc || fuel <= 0 then next else settle next (fuel - 1)
        settle fromBindings (mainLocal.Length + 1)
    // Callee-before-caller among functions moved to one point: a function's
    // height is 1 + the largest height of a main-local function it names.
    let height =
        let memo = System.Collections.Generic.Dictionary<IRId, int>()
        let rec h (visiting: Set<IRId>) (id: IRId) : int =
            match memo.TryGetValue id with
            | true, v -> v
            | _ ->
                if Set.contains id visiting then 0
                else
                    let callees = Map.tryFind id funcRefs |> Option.defaultValue Set.empty
                    let v = 1 + (callees |> Seq.fold (fun m c -> max m (h (Set.add id visiting) c)) 0)
                    memo[id] <- v
                    v
        h Set.empty
    let sortKey (id: IRId, item: Choice<IRBinding, IRFuncDef>) =
        let k = orderKey id
        match item with
        | Choice2Of2 f when Set.contains f.Id mainLocalFuncIds && earliest[f.Id] < k ->
            (earliest[f.Id], 0, height f.Id)
        | _ -> (k, 1, 0)
    bindingItems @ funcItems |> List.sortBy sortKey

/// The module with what its functions return in the forms whose storage the caller is
/// proved to own (CodeGenReturns.placeReturns), and the callables table of it.
let private withReturnedCarriers (builder: IRBuilder) (modul: IRModule) : IRModule =
    let (placed, computedMaps) = Blade.CodeGenReturns.placeReturns builder.FreshId modul
    (emission ()).Facts.ComputedModuleMaps.Value <- computedMaps
    if not (obj.ReferenceEquals (placed, modul)) then
        IR.setCallablesContext (IRPrint.buildCallablesTableForModule placed) |> ignore
    placed

/// The whole-module facts of this emission (CodeGenState's `EmissionFacts`),
/// installed before any body is emitted, after the callables table. Shared by
/// genModuleCore and genModuleSplitCore, which carried this block twice: a
/// missing install in the split-timing entry would silently demote every callee
/// to NotFresh (leaks only, but a divergence between the two modes).
let private installModuleFacts (modul: IRModule) : unit =
    placeLambdas modul
    let facts = (emission ()).Facts
    // The bodies that take the Int64 -> Float64 split (needs the callables table).
    setI64SplitReach (i64SplitReachOf modul)

    // Deterministic deallocation: the fresh-return fixpoint resolves callees
    // through the callables table, so it must run AFTER it. The stack reset
    // is a belt (beginProgramAssembly resets too): a previous module that raised
    // mid-emission must not leave a frame active for this one's bindings.
    facts.ProgramLetValues.Value <- computeProgramLetValues modul
    facts.ProgramCallbackArgs.Value <- computeProgramCallbackArgs modul
    facts.ProgramMutableArrayLets.Value <- modul.MutableArrayLets
    facts.ReboundVarIds.Value <- computeReboundVarIds modul
    facts.ReboundLocalIds.Value <- computeReboundLocalIds modul facts.ReboundVarIds.Value
    // Fresh member proofs use the shared write/retention checker and its tables.
    facts.LentParamIds.Value <- Blade.Lowering.lentParamIds modul
    let (closedFrames, withoutLets, frameTargets) = computeClosedFrames modul
    facts.ClosedFrames.Value <- closedFrames
    facts.ClosedWithoutLets.Value <- withoutLets
    facts.FrameTargets.Value <- frameTargets
    // the buffers assigned by a copy keep the pool they started with, which the fresh
    // returns read; the mutable bindings of main need those facts
    let buffers = computeCopiedBuffers modul
    let settleReturns () =
        facts.CopyInPlaceMuts.Value <- buffers
        facts.FreshReturnFacts.Value <- computeFreshReturnFacts modul
        facts.FixedTableReturns.Value <- computeFixedTableReturns modul
        facts.CopyInPlaceMuts.Value <- computeCopyInPlaceMuts modul |> Map.fold (fun all id n -> Map.add id n all) buffers
    settleReturns ()
    // An array a function moves into and returns (`{ let mut a = ..; a = f(a); a }`) is
    // the caller's as well, and what such a function returns may be moved in turn.
    let installMoves (moves: OwnedMoves) =
        facts.OwnedMoveAssigns.Value <- moves.Moves
        facts.OwnedMoveLent.Value <- moves.Lent
        facts.OwnedMoveHeld.Value <- moves.Held
    foreseeOwnedMoves true modul (fun moves ->
        installMoves moves
        settleReturns ())
    facts.GroupedCaptureFacts.Value <- computeGroupedCaptureFacts modul
    facts.FunctionParamIds.Value <- computeFunctionParamIds modul
    // Also after the callables table: kernel bodies are resolved through it.
    facts.ExtentsOnlyGroupBys.Value <- computeExtentsOnlyGroupBys modul
    resetAllocScopeStack ()
    // G92 owned moves: after the write facts (callableMayWrite) and the
    // fresh-return facts it reads.

    let moves = computeOwnedMoveAssigns true true modul
    installMoves moves
    facts.OwnedMoveRenderer <- fun (tid, rid) -> renderOwnedMove tid moves.Subjects[tid] (moves.Captured.Contains tid) (moves.Lent.Contains rid) (moves.Held.Contains tid) (moves.Ragged.Contains tid)
    // the functions whose closures share their arrays, and those for which no fact above
    // says whose the returned array is
    facts.ClosureFrames.Value <- computeClosureFrames modul
    facts.HandsUp.Value <- computeHandsUp modul
    // Which small arrays may live in the frame (after the fresh-return facts and the copies).
    facts.SmallArrays.Value <-
        Some (Blade.OptimizeSmallStorage.decideSmallStorage
                (function
                 | IRApp (f, _, _) -> (match freshReturnOf f with FreshPool | FreshMembers _ -> true | _ -> false)
                 | _ -> false)
                (fun target value -> (copyInPlaceAssign target value).IsSome) modul)
    // PRINT REPLAY admission (after the write facts and callables table).
    planRecPrintReplays modul

/// A main-local or file-scope function's item (`forward`: "" for a main-local one).
let private functionItem (funcDef: IRFuncDef) (forward: string) (code: string list) : EmittedItem =
    { Callable = Some (sanitizeCppName funcDef.Name); Forward = forward; Lines = code @ [ "" ] }

let private genModuleCore (wholeProgram: bool) (spool: Blade.OptimizePrivateSpool.Plan option) (modul: IRModule) (builder: IRBuilder) : EmittedModule =
    builder.EnsureAtLeast(IRLift.highestId modul + 1)
    // Companion-array gap: populate the codegen-side struct fields
    // cache so inferExprType can resolve IRFieldAccess result types.
    setCodegenStructFieldsCache modul.Types

    // Install the callables table so exprAttrs walks (e.g., from the
    // mask renderer) can do cross-procedural probe analysis. Lambdas
    // and named functions are now handled uniformly: the IR-tree walk
    // descends into lambda bodies directly, and the CallablesTable
    // resolves named function IDs to their (params, body) so the IRApp
    // arm can walk them with parameter substitution.
    let callables = IRPrint.buildCallablesTableForModule modul
    IR.setCallablesContext callables |> ignore
    // one cell of a total map (lead ruling L25): read helpers rewritten first, so
    // the callables table and every fact below read the new bodies
    let modul =
        let rewritten = rewriteOneCellReads modul
        if obj.ReferenceEquals (rewritten, modul) then modul
        else
            IR.setCallablesContext (IRPrint.buildCallablesTableForModule rewritten) |> ignore
            rewritten
    let modul = withReturnedCarriers builder modul
    installModuleFacts modul

    let ctx0 = emptyContext ()
    let ctx0 = { ctx0 with ProviderReads = modul.ProviderReads; ProviderWrites = modul.ProviderWrites; RandomInits = modul.RandomInits; CompoundInits = modul.CompoundInits; SparseInits = modul.SparseInits; MutableArrayLets = modul.MutableArrayLets }
    // Revision reuse (docs/plans/structural/04): empty unless BLADE_TILE_CACHE is set.
    let (tilePlans, tileReads) = Blade.CodeGenTiles.planTiles modul
    let ctx0 = { ctx0 with TilePlans = tilePlans; TileReads = tileReads; StreamTerminalModule = if wholeProgram then Some modul else None }
    let ctx0 = { ctx0 with PrivateSpoolRegion = if wholeProgram then spool |> Option.map (fun p -> {Plan=p;Committed=false}) else None }

    // First pass: register ALL names (both bindings and functions) in context
    let ctx0 =
        modul.Bindings |> List.fold (fun c b -> addVarName b.Id b.Name c) ctx0
    let ctx0 =
        modul.Functions |> List.fold (fun c f -> addVarName f.Id f.Name c) ctx0
    let ctx0 = withModuleStageCompositions modul ctx0

    // Build a combined list of items in emission order (see
    // `emissionOrderedItems`: IRId order, with synthesized copies keyed on
    // their origin). Lifted lambdas live alongside source-level functions in
    // module.Functions and emit as ordinary top-level C++ functions:
    // genFuncDef appends captures as reference parameters, and lambda bodies
    // whose top form is IRApplyCombinator are wrapped in IRCompute at lift
    // time so genFuncBody's return-position handler renders them
    // correctly. Use sites reference the lifted callable through
    // IRVar(callable.Id) and call it through a thin wrapper closure
    // (genCallableWrapper) that hides the capture parameters from
    // consumers expecting the callable's surface arity.
    // Main-locality first: the emission order reads it (emissionOrderedItems).
    installDeferredCaptureValues modul
    installPrivateMemoSlots modul
    let mainLocalFuncIds = computeMainLocalFuncIds modul ctx0
    let allItems = emissionOrderedItems modul mainLocalFuncIds
    let ctx0 =
        Blade.CodeGenPrivateSpool.checkEmissionOrder ctx0
            (allItems |> List.choose (fun (_,item) -> match item with Choice1Of2 b -> Some b | _ -> None))

    // Generate in ID order (approximates source order).
    // First, collect file-scope functions to generate forward declarations.
    //
    // Explicit-pass capture: lifted callables receive their captures
    // as additional reference-typed parameters appended after the
    // regular params (see genFuncDef). For the
    // file-scope eligibility check, capture VarIds therefore count as
    // "param-like" -- they're in the function's actual C++ signature,
    // not its enclosing scope. Without including them in `paramIds`
    // here, `collectVarRefsIR funcDef.Body` reports them as free vars
    // and the function gets excluded from forward declarations. That's a
    // problem because `let f = lambda(...)` emits a wrapper closure
    // `auto f = [&](...) { return __lambda_X(..., captures); };`
    // at the binding's emission site, which may precede the lifted
    // function's definition in the file. Without a forward decl,
    // `__lambda_X` is unknown at the wrapper's site and the C++
    // compile fails with "not declared in this scope".
    //
    // Main-locality is TRANSITIVE (computeMainLocalFuncIds): a function
    // whose body references a main-local function is itself main-local,
    // since its free-function form couldn't name the main()-scoped
    // std::function it calls. (Computed above, before the emission order.)

    let fileScopeFuncs =
        allItems |> List.choose (fun (_, item) ->
            match item with
            | Choice2Of2 funcDef when not (Set.contains funcDef.Id mainLocalFuncIds) -> Some funcDef
            | _ -> None)

    // Generate forward declarations for all file-scope functions (shared
    // helper, also used by genModuleSplit). The private memo's slots first
    // (private-memo v1): every function may read one.
    let preamble = memoSlotDecls () @ installMemoSlotReaders modul
    let forwards = fileScopeFuncs |> List.map (fun f -> (f.Id, genForwardDecl f)) |> Map.ofList

    // S0 (plan section 6): module-level bindings a file-scope callable must be
    // able to NAME get their declaration promoted to namespace scope.
    let hoistIds = computeModuleCaptureHoistIds modul mainLocalFuncIds

    // One item per binding and per function, in emission order (the fold still
    // threads the context, which is what makes emission order-dependent).
    let functions = ResizeArray<EmittedItem>()
    let compute = ResizeArray<EmittedItem>()
    let finalCtx =
        allItems |> List.fold (fun c (_, item) ->
            match item with
            | Choice1Of2 binding ->
                setCurrentCodegenDecl binding.Name binding.Name
                (currentDeclIdCell ()).Value <- binding.Id
                let (memberBuild, memberFree) = memberHoistBracket c modul binding
                let (code, c') = StackGuard.at (Blade.IR.declSpanOf binding.Name) (fun () -> genModuleBinding c binding builder hoistIds)
                compute.Add (bindingItem binding (memberBuild @ code @ memberFree))
                c'
            | Choice2Of2 funcDef ->
                setCurrentCodegenDecl funcDef.Name funcDef.SourceName
                (currentDeclIdCell ()).Value <- funcDef.Id
                if Set.contains funcDef.Id mainLocalFuncIds then
                    let (code, c') = StackGuard.at (let s = Blade.IR.declSpanOf funcDef.Name in if s.StartLine > 0 then s else Blade.IR.declSpanOf funcDef.SourceName) (fun () -> genFuncDefAsLambda c builder funcDef)
                    compute.Add (functionItem funcDef "" code)
                    c'
                else
                    let (code, c') = StackGuard.at (let s = Blade.IR.declSpanOf funcDef.Name in if s.StartLine > 0 then s else Blade.IR.declSpanOf funcDef.SourceName) (fun () -> genFuncDef c builder funcDef)
                    functions.Add (functionItem funcDef (forwards[funcDef.Id]) code)
                    c'
        ) ctx0
    (currentDeclIdCell ()).Value <- -1

    // Merge context warnings into module-level collector
    let cell = exprWarningsCell ()
    cell.Value <- cell.Value @ finalCtx.Warnings.Value
    // main()'s flat tuples, for the print pass (moduleTupleChildrenCell).
    (moduleTupleChildrenCell ()).Value <- finalCtx.TupleChildren

    // Settle every shadow-frame marker before the code leaves this function:
    // every item is analyzed together (a file-scope function and a
    // main-local lambda call each other across them) and rewritten apart.
    settleFrames modul { Preamble = preamble |> List.map withoutFreeMarks; Functions = List.ofSeq functions; Setup = []; Compute = List.ofSeq compute }

/// Low-level callers supply one module without whole-program demand evidence:
/// (file-scope text, main's statements), every callable as emitted (the
/// assembler's settleCallables needs the whole unit).
let genModule (modul: IRModule) (builder: IRBuilder) : string list * string list =
    let m = IR.scopedAnalysisContext (fun () -> genModuleCore false None modul builder)
    (fileScopeLines m, itemLines m.Compute)

/// Split-timing variant of genModule: identical context-threaded emission, but
/// binding output is routed into TWO buckets -- `setupCode` (data-setup
/// bindings) and `computeCode` (forced computations) -- so the caller can place
/// a timing checkpoint between them. Functions stay in `funcCode`. Context is
/// still threaded through ALL items in ID order (later bindings reference
/// earlier ones), so only the OUTPUT is partitioned, never the evaluation
/// order.
let private genModuleSplitCore (wholeProgram: bool) (spool: Blade.OptimizePrivateSpool.Plan option) (modul: IRModule) (builder: IRBuilder) : EmittedModule =
    builder.EnsureAtLeast(IRLift.highestId modul + 1)
    setCodegenStructFieldsCache modul.Types
    let callables = IRPrint.buildCallablesTableForModule modul
    IR.setCallablesContext callables |> ignore
    // one cell of a total map (lead ruling L25): read helpers rewritten first, so
    // the callables table and every fact below read the new bodies
    let modul =
        let rewritten = rewriteOneCellReads modul
        if obj.ReferenceEquals (rewritten, modul) then modul
        else
            IR.setCallablesContext (IRPrint.buildCallablesTableForModule rewritten) |> ignore
            rewritten
    let modul = withReturnedCarriers builder modul
    installModuleFacts modul
    let ctx0 = emptyContext ()
    let ctx0 = { ctx0 with ProviderReads = modul.ProviderReads; ProviderWrites = modul.ProviderWrites; RandomInits = modul.RandomInits; CompoundInits = modul.CompoundInits; SparseInits = modul.SparseInits; MutableArrayLets = modul.MutableArrayLets }
    // Revision reuse (docs/plans/structural/04): empty unless BLADE_TILE_CACHE is set.
    let (tilePlans, tileReads) = Blade.CodeGenTiles.planTiles modul
    let ctx0 = { ctx0 with TilePlans = tilePlans; TileReads = tileReads; StreamTerminalModule = if wholeProgram then Some modul else None }
    let ctx0 = { ctx0 with PrivateSpoolRegion = if wholeProgram then spool |> Option.map (fun p -> {Plan=p;Committed=false}) else None }
    let ctx0 =
        modul.Bindings |> List.fold (fun c b -> addVarName b.Id b.Name c) ctx0
    let ctx0 =
        modul.Functions |> List.fold (fun c f -> addVarName f.Id f.Name c) ctx0
    let ctx0 = withModuleStageCompositions modul ctx0
    // Transitive main-locality -- same rule as genModule; see
    // computeMainLocalFuncIds.
    installDeferredCaptureValues modul
    installPrivateMemoSlots modul
    let mainLocalFuncIds = computeMainLocalFuncIds modul ctx0
    // Same emission order as genModule, from the same definition.
    let allItems = emissionOrderedItems modul mainLocalFuncIds
    let ctx0 =
        Blade.CodeGenPrivateSpool.checkEmissionOrder ctx0
            (allItems |> List.choose (fun (_,item) -> match item with Choice1Of2 b -> Some b | _ -> None))
    let fileScopeFuncs =
        allItems |> List.choose (fun (_, item) ->
            match item with
            | Choice2Of2 funcDef when not (Set.contains funcDef.Id mainLocalFuncIds) -> Some funcDef
            | _ -> None)
    let preamble = memoSlotDecls () @ installMemoSlotReaders modul
    let forwards = fileScopeFuncs |> List.map (fun f -> (f.Id, genForwardDecl f)) |> Map.ofList
    // S0 (plan section 6): same namespace-scope promotion as genModule.
    let hoistIds = computeModuleCaptureHoistIds modul mainLocalFuncIds
    // Single split point: emit in strict ID order (NO reordering), and once
    // the first compute binding is seen, every subsequent item stays in the
    // compute phase. This preserves all cross-binding dependencies -- a consumer
    // of a compute result (e.g. `decompact(sym,0)` reading `sym`) is emitted
    // AFTER its producer because it comes later in ID order and the phase flag
    // is already in compute. The setup phase is exactly the leading run of
    // data-declaration bindings before the first computation, matching the
    // archaic prototype's "input allocation" vs "calculation" split.
    //
    // (Per-binding classification was wrong: it floated a non-compute consumer
    // like decompact UP into setup, above the compute binding it depends on,
    // producing an out-of-order "'sym' was not declared" C++ error.)
    // Same items as genModule -- see the comment there. The phase flag and the
    // context are still threaded through the fold.
    let functions = ResizeArray<EmittedItem>()
    let setup = ResizeArray<EmittedItem>()
    let compute = ResizeArray<EmittedItem>()
    let (_seenCompute, finalCtx) =
        let onlyBinding = splitTimingOnlyBinding ()
        allItems |> List.fold (fun (seen, c) (_, item) ->
            match item with
            | Choice1Of2 binding ->
                // When a specific binding name is designated as the timed
                // kernel, the clock starts exactly at that binding (everything
                // prior -- producers, decompact chains -- is setup). Otherwise
                // fall back to "first compute binding starts the clock".
                let nowCompute =
                    match onlyBinding with
                    | Some target -> seen || binding.Name = target
                    | None -> seen || isComputeBinding binding
                setCurrentCodegenDecl binding.Name binding.Name
                (currentDeclIdCell ()).Value <- binding.Id
                let (memberBuild, memberFree) = memberHoistBracket c modul binding
                let (code, c') = StackGuard.at (Blade.IR.declSpanOf binding.Name) (fun () -> genModuleBinding c binding builder hoistIds)
                let item = bindingItem binding (memberBuild @ code @ memberFree)
                if nowCompute then
                    compute.Add item
                    (true, c')
                else
                    setup.Add item
                    (false, c')
            | Choice2Of2 funcDef ->
                setCurrentCodegenDecl funcDef.Name funcDef.SourceName
                (currentDeclIdCell ()).Value <- funcDef.Id
                if Set.contains funcDef.Id mainLocalFuncIds then
                    // Lambda-as-binding (closure definition): follows the
                    // current phase -- setup if before the first compute, else
                    // compute -- so it never floats across a dependency.
                    let (code, c') = StackGuard.at (let s = Blade.IR.declSpanOf funcDef.Name in if s.StartLine > 0 then s else Blade.IR.declSpanOf funcDef.SourceName) (fun () -> genFuncDefAsLambda c builder funcDef)
                    let item = functionItem funcDef "" code
                    if seen then
                        compute.Add item
                        (true, c')
                    else
                        setup.Add item
                        (false, c')
                else
                    // True top-level function: always the function-def bucket,
                    // emitted in the preamble (no effect on the phase flag).
                    let (code, c') = StackGuard.at (let s = Blade.IR.declSpanOf funcDef.Name in if s.StartLine > 0 then s else Blade.IR.declSpanOf funcDef.SourceName) (fun () -> genFuncDef c builder funcDef)
                    functions.Add (functionItem funcDef (forwards[funcDef.Id]) code)
                    (seen, c')
        ) (false, ctx0)
    (currentDeclIdCell ()).Value <- -1
    let cell = exprWarningsCell ()
    cell.Value <- cell.Value @ finalCtx.Warnings.Value
    (moduleTupleChildrenCell ()).Value <- finalCtx.TupleChildren
    // See genModule: markers are resolved across all the items at once.
    settleFrames modul { Preamble = preamble |> List.map withoutFreeMarks; Functions = List.ofSeq functions; Setup = List.ofSeq setup; Compute = List.ofSeq compute }

/// (file-scope text, setup statements, compute statements); see genModule.
let genModuleSplit (modul: IRModule) (builder: IRBuilder) : string list * string list * string list =
    let m = IR.scopedAnalysisContext (fun () -> genModuleSplitCore false None modul builder)
    (fileScopeLines m, itemLines m.Setup, itemLines m.Compute)

/// Generate a complete C++ program with main() from an IR module
let genStructDef (name: string) (fields: (string * IRType) list) : string list =
    let name = typeCppName name
    let fieldLines = fields |> List.map (fun (fname, fty) ->
        // Array-typed fields render as Array<T,N> / Ragged<T> wrappers so
        // the field carries its shape with it. Other types use the
        // standard irTypeToCpp rendering.
        let cppTy =
            match fty with
            | ArrayElem arr -> cppArrayTypeStr arr
            | _ -> irTypeToCpp fty
        $"    {cppTy} {(fieldCppName fname)};")
    [$$"""struct {{name}} {"""]
    @ fieldLines
    @ ["};"
       ""]

/// Generate type definitions for a module
let genTypeDefs (modul: IRModule) : string list =
    modul.Types |> List.collect (function
        | IRTDStruct (name, fields) -> genStructDef name fields
        | IRTDVariant (name, variants) ->
            // The type and every constructor through the one sanitizer (D11):
            // module A's `Red` is the global C++ name `A__Red` (plain enum
            // members and constructor functions are unscoped).
            let name = typeCppName name
            let variants = variants |> List.map (fun (v, d) -> (ctorCppName v, d))
            let hasData = variants |> List.exists (fun (_, d) -> d.IsSome)
            // (an array payload is held as its wrapper, as a struct's field is: a case hands it
            // to a function by the name it binds, gap G1160)
            let payloadCpp (ty: IRType) =
                match ty with
                | ArrayElem arr -> cppArrayTypeStr arr
                | _ -> irTypeToCpp ty
            if hasData then
                // Tagged union using std::variant. Wrapper structs use a _T
                // suffix to avoid a name clash with the constructor functions
                // below (both would otherwise want the variant's bare name).
                let variantStructs = variants |> List.collect (fun (vname, data) ->
                    match data with
                    | Some ty -> 
                        [$$"""struct {{vname}}_T { {{(payloadCpp ty)}} value; };"""]
                    | None -> 
                        [$$"""struct {{vname}}_T {};"""]
                )
                let variantTypes = variants |> List.map (fun (v, _) -> v + "_T") |> String.concat ", "
                let variantAlias = $"using {name} = std::variant<{variantTypes}>;"
                let ctorFuncs = variants |> List.collect (fun (vname, data) ->
                    match data with
                    | Some ty ->
                        [$$"""inline {{name}} {{vname}}({{(payloadCpp ty)}} v) { return {{vname}}_T{v}; }"""]
                    | None ->
                        [$$"""const {{name}} {{vname}} = {{vname}}_T{};"""]
                )
                variantStructs @ [variantAlias] @ ctorFuncs @ [""]
            else
                // Simple enum - use plain enum for unscoped names
                [$"""enum {name} {{ {(variants |> List.map fst |> String.concat ", ")} }};"""
                 ""]
        | IRTDAlias (name, ty) ->
            [$"using {(typeCppName name)} = {(irTypeToCpp ty)};"; ""]
        | IRTDIndexType (name, _) ->
            // Emit a typedef for the index type so foreign-key element types
            // (IRTIdxTagged (_, IRefNamed name)) can render as the alias
            // rather than bare int64_t. The alias is transparent --
            // int64_t-compatible -- but makes generated C++ self-documenting
            // and leaves a hook for future strong typing.
            //
            // The alias lands in the GLOBAL namespace, so the name goes
            // through typeCppName: a provider derives an index type per
            // store dimension, and `time` (the geoscience default) would
            // otherwise redeclare <ctime>'s `time`. irTypeToCpp's IRefNamed
            // arm applies the same function, so references still resolve.
            [$"using {(typeCppName name)} = int64_t;"; ""]
        | IRTDEnumIdx (name, _, values) ->
            // EnumIdx alias: render as the underlying runtime type. All-int
            // values -> int64_t; all-string values -> std::string. The chosen
            // C++ type must match what the Case 2 reverse-lookup dispatch
            // and any keys array stored under this type expect.
            let underlying = EnumValue.underlyingElemType values
            [$"using {(typeCppName name)} = {(primTypeToCpp underlying)};"; ""]
    )

// Every printer below takes the binding's SOURCE name and splits it in two:
// the `name = ...` LABEL keeps the source spelling (that is what the corpus
// EXPECT pins and the interpreter's twin printers read), while the C++
// expressions and temporaries go through `sanitizeCppName`, which is the
// spelling `bindingCppName` declared the binding under. The two differ only
// for a binding whose name is a C++ reserved word (`let final = ...`) or one
// the program's name table moved (`installCppNameTable`: `a_extents` beside
// an array `a`, a user `Lib__a` beside an imported `Lib.a`, `let EOF = ..`).

/// Generate code to print a scalar value
let genPrintScalar (name: string) : string list =
    [$"    cout << \"{name} = \" << blade_rt::pv({(sanitizeCppName name)}) << endl;"]

/// The print blocks' loop variables. HYGIENIC: a print block sits in the
/// scope of every top-level binding, so a loop var spelled like a user name
/// (`i`, `j`, `k`, ...) captured it -- a rank-2 binding named `j` printed as
/// `j[i][j]` and g++ rejected the program (BL9002). `__` names are the
/// compiler's own.
let private printLoopVar (d: int) : string = $"__pr{d}"

/// Rank-2 print in the NESTED form -- `name = [[a, b], [c, d]]` -- which is the
/// shape a rank-2 literal is written in, so the printed line round-trips as
/// source. `outerBound` / `innerBound` are C++ expressions; the inner one may
/// reference the outer loop var `printLoopVar 0` (a compact group's row shrinks with it),
/// which is why this takes bound TEXT rather than deriving `extents[d]` itself.
///
/// Rank 1 is already one level of brackets and ranks >= 3 stay flat: the pins
/// that read these lines check VALUES, and a three-deep nest buys a reader
/// nothing the extents don't already say. The interpreter's twin
/// (Interp/ArrayOps.emitNested2) must stay byte-identical to this.
let private genPrintNested2 (name: string) (outerBound: string) (innerBound: string) : string list =
    let v = sanitizeCppName name
    let firstVar = $"{v}__first"
    let i, j = printLoopVar 0, printLoopVar 1
    [ $"    cout << \"{name} = [\";"
      $$"""    for (size_t {{i}} = 0; {{i}} < {{outerBound}}; {{i}}++) {"""
      $"        if ({i}) cout << \", \";"
      "        cout << \"[\";"
      $"        bool {firstVar} = true;"
      $$"""        for (size_t {{j}} = 0; {{j}} < {{innerBound}}; {{j}}++) {"""
      $"            if (!{firstVar}) cout << \", \";"
      $"            {firstVar} = false;"
      $"            cout << blade_rt::pv({v}[{i}][{j}]);"
      "        }"
      "        cout << \"]\";"
      "    }"
      "    cout << \"]\" << endl;" ]

/// Generate code to print a dense array value. ONE regime for every rank:
/// rank 2 nests (genPrintNested2, the shape its literal is written in), every
/// other rank >= 1 prints FLAT -- a single row-major comma-separated run.
///
/// Flat past rank 2 is a decision, not a shortcut. The EXPECT harness treats a
/// flat run and a depth-2 nest as the same value (Expect.fs's flatten duality)
/// but parses nothing deeper, so a rank-r bracket nest would break every flat
/// pin while adding shape text the extents already carry; and no bracket
/// nesting makes a rank-3+ dump readable anyway. This regime replaced two
/// historical formats that made higher ranks UNPINNABLE: a rank-4 multi-line
/// `name[i][j] = [...]` grid (whose lines never parse as a `name = value`
/// pin) and a rank-5+ `<rank-N array>` placeholder that printed no values at
/// all -- while rank 3 printed flat, the inconsistency this retired.
let genPrintArrayFlat (name: string) (rank: int) : string list =
    let v = sanitizeCppName name
    let firstVar = $"{v}__first"
    if rank < 1 then
        [$"    cout << \"{name} = <rank-0>\" << endl;"]
    elif rank = 2 then
        genPrintNested2 name ($"{v}.extents[0]") ($"{v}.extents[1]")
    else
        // Loop-var names as genPrintArraySymAware spells them (printLoopVar).
        let loopVar d = printLoopVar d
        let opens = [
            $"    cout << \"{name} = [\";"
            $"    bool {firstVar} = true;" ]
        let loops =
            [ for d in 0 .. rank - 1 ->
                $"""    {(String.replicate d "    ")}for (size_t {(loopVar d)} = 0; {(loopVar d)} < {v}.extents[{d}]; {(loopVar d)}++) {{""" ]
        let inner =
            let ind = "    " + String.replicate rank "    "
            let idx = [ for d in 0 .. rank - 1 -> $"[{(loopVar d)}]" ] |> String.concat ""
            [ $"{ind}if (!{firstVar}) cout << \", \";"
              $"{ind}{firstVar} = false;"
              $"{ind}cout << blade_rt::pv({v}{idx});" ]
        let closes =
            [ for d in rank - 1 .. -1 .. 0 ->
                $"""    {(String.replicate d "    ")}}}""" ]
        let finish = [ "    cout << \"]\" << endl;" ]
        opens @ loops @ inner @ closes @ finish

/// How one field of a struct prints inside `name = [{f1: v1, f2: v2}, ...]`,
/// shared by both lanes (Interp/Print.fs reads the same classification).
type StructFieldPrint =
    /// `cout << row.field` -- a scalar (or anything else streamable).
    | FieldScalar
    /// A DENSE array of printable scalars: its values in the top-level array
    /// format (genPrintArrayFlat: rank 2 nested, every other rank one flat run).
    | FieldDenseArray of rank: int
    /// A DENSE array whose elements are not scalars (tuples, structs, sum
    /// types, functions): its values in the same format when the element has a
    /// print form of its own (aggregatePrintOfIn decides), else `text`.
    | FieldDenseCells of rank: int * text: string
    /// Any other array (compact/symmetric, ragged, compound, sparse, wreath): a
    /// fixed placeholder -- never the wrapper's data pointer, which is what
    /// `cout << row.field` streamed.
    | FieldOpaqueArray of text: string

let structFieldPrint (ftype: IRType) : StructFieldPrint =
    let rec scalarElem (t: IRType) =
        match t with
        | IRTScalar et -> (match et with ETUnit -> false | _ -> true)
        | Tagged inner -> scalarElem inner
        | _ -> false
    match IR.stripUnits ftype with
    | ArrayElem at ->
        let rank = arrayRank at
        let dense =
            not (isCompoundArrayType at || isSparseArrayType at || isRaggedArrayType at || isDepIdxArrayType at)
            && at.IndexTypes |> List.forall (fun ix -> ix.Symmetry = SymNone)
        if dense && rank >= 1 && scalarElem at.ElemType then FieldDenseArray rank
        elif dense && rank >= 1 then FieldDenseCells (rank, $"<rank-{rank} array>")
        else FieldOpaqueArray $"<rank-{rank} array>"
    | _ -> FieldScalar

/// The statements printing the dense array `expr` (a struct field, a tuple
/// component) in the top-level array format, no name and no newline: `[a, b]`,
/// `[[a], [b]]`. `cell` gives the statements printing one element from its C++
/// expression and the indent. Wrapped in its own `{ }` so several fields in one
/// row cannot collide; an array INSIDE an element of another names its loop
/// variables apart, because its `expr` reads the enclosing ones.
let genPrintFieldCells (cell: string -> string -> string list) (expr: string) (rank: int) (ind: string) : string list =
    let name (k: int) (d: int) = $"__f{k}_{d}"
    // (every nest subscripts with its axis-0 variable, at any rank)
    let level = Seq.initInfinite id |> Seq.find (fun k -> not (expr.Contains ("[" + name k 0)))
    let v d = name level d
    if rank = 2 then
        [ $"{ind}{{"
          $"{ind}    cout << \"[\";"
          $$"""{{ind}}    for (size_t {{v 0}} = 0; {{v 0}} < {{expr}}.extents[0]; {{v 0}}++) {"""
          $"{ind}        if ({v 0}) cout << \", \";"
          $"{ind}        cout << \"[\";"
          $$"""{{ind}}        for (size_t {{v 1}} = 0; {{v 1}} < {{expr}}.extents[1]; {{v 1}}++) {"""
          $"{ind}            if ({v 1}) cout << \", \";" ]
        @ cell $"{expr}[{v 0}][{v 1}]" $"{ind}            "
        @ [
          $"{ind}        }}"
          $"{ind}        cout << \"]\";"
          $"{ind}    }}"
          $"{ind}    cout << \"]\";"
          $"{ind}}}" ]
    else
        let loops =
            [ for d in 0 .. rank - 1 ->
                $$"""{{ind}}    {{String.replicate d "    "}}for (size_t {{v d}} = 0; {{v d}} < {{expr}}.extents[{{d}}]; {{v d}}++) {""" ]
        let idx = [ for d in 0 .. rank - 1 -> $"[{v d}]" ] |> String.concat ""
        let inner = ind + "    " + String.replicate rank "    "
        [ $"{ind}{{"
          $"{ind}    cout << \"[\";"
          $"{ind}    bool __ffirst = true;" ]
        @ loops
        @ [ $"{inner}if (!__ffirst) cout << \", \";"
            $"{inner}__ffirst = false;" ]
        @ cell $"{expr}{idx}" inner
        @ [ for d in rank - 1 .. -1 .. 0 -> $"""{ind}    {(String.replicate d "    ")}}}""" ]
        @ [ $"{ind}    cout << \"]\";"
            $"{ind}}}" ]

/// genPrintFieldCells over scalar elements.
let genPrintFieldArray (expr: string) (rank: int) (ind: string) : string list =
    genPrintFieldCells (fun e ind -> [ $"{ind}cout << blade_rt::pv({e});" ]) expr rank ind

/// The keys of the INTEGER EnumIdx a tag names (through aliases), in
/// position order: a value of it is a KEY represented as its POSITION (D2).
let intEnumKeysOfModule (types: IRTypeDef list) (tag: string) : int64 list option =
    let rec go (fuel: int) (t: string) =
        if fuel <= 0 then None else
        types |> List.tryPick (fun td ->
            match td with
            | IRTDEnumIdx (n, _, values) when n = t
                    && not values.IsEmpty && values |> List.forall (function EVInt _ -> true | _ -> false) ->
                Some (Some (values |> List.choose (function EVInt k -> Some k | _ -> None)))
            | IRTDAlias (n, IRTIdxTagged (_, IRefNamed t2)) when n = t && t2 <> t -> Some (go (fuel - 1) t2)
            | _ -> None)
        |> Option.flatten
    go 16 tag

/// THE DISPLAY FORM's unit (P3-26): the unit a value of type `t` prints after
/// it -- a quantity's own name (`speed`, declared `Unit speed: mps`), else the
/// unit checker's rendering of the dims (ppUnitSig: `meters / seconds`, also
/// for a plain alias such as `Unit mps = meters / seconds`, which carries no
/// quantity name); nothing for a dimensionless value.
/// An array's unit is its element's.
let rec displayUnitOf (t: IRType) : string option =
    match t with
    | IRTUnitAnnotated (inner, u) ->
        let n = Blade.Types.unitNormalize u
        if u.Nominal.IsSome then Some (Blade.Types.ppUnitSig u)
        elif Map.isEmpty n.Dims && Blade.Types.scaleIsOne n.Scale then displayUnitOf inner
        else Some (Blade.Types.ppUnitSig u)
    | IRTIdxTagged (inner, _) -> displayUnitOf inner
    | ArrayElem at -> displayUnitOf at.ElemType
    | _ -> None

/// How a top-level TUPLE or STRUCT value prints: spelled like its literal,
/// `t = (1, 2.0)`, `p = P { a = 1.0, b = 2.0 }`, nesting as the literal nests.
/// Shared by both lanes (Interp/Print.fs walks the same classification), so
/// the two cannot disagree about which aggregates print or how.
type AggregatePrint =
    /// `cout << x`: any printable scalar (an index-tagged or Nat value prints
    /// as its integer, a string verbatim, exactly like a scalar binding).
    | APScalar
    /// A value of an INTEGER EnumIdx: a key represented as its position (D2),
    /// printed as its key through the type's key table.
    | APKeyed of keys: int64 list
    /// A dense array of integer EnumIdx values: its KEYS, in the dense format.
    | APKeyedArray of rank: int * keys: int64 list
    /// A dense array of printable scalars: its values in the top-level array
    /// format (genPrintFieldArray -- rank 2 nested, every other rank flat).
    | APDenseArray of rank: int
    /// A dense array of aggregates (tuples, structs): each element spelled like
    /// its literal, in the same array format.
    | APArrayOf of rank: int * cell: AggregatePrint
    /// Any other array: the struct-field placeholder (`<rank-2 array>`).
    | APOpaque of text: string
    | APTuple of AggregatePrint list
    | APStruct of name: string * fields: (string * AggregatePrint) list
    /// A SUM-TYPE value (the DISPLAY print form only, P3-26): its constructor,
    /// with its payload when it has one -- `Circle(1.5)`, `Empty`. `hasData`:
    /// the C++ lane holds the type as a std::variant of payload structs (else a
    /// plain enum, genTypeDefs).
    | APVariant of name: string * ctors: (string * AggregatePrint option) list * hasData: bool
    /// A unit-carrying component (the DISPLAY form only, P3-26): its print, then
    /// `suffix` (` meters`) -- the binding-level rule applied to each leaf.
    | APUnits of AggregatePrint * suffix: string

/// The print form of a tuple- or struct-typed value, or None when it has none
/// (a component that is a function, a loop object, a variant, unit, ...). A
/// struct prints through its DECLARED field list (`types` = IRModule.Types);
/// a recursive struct reference has no finite literal and is None.
let aggregatePrintOfIn (variants: bool) (types: IRTypeDef list) (t: IRType) : AggregatePrint option =
    // (`variants`: the DISPLAY form -- sum types print, and a unit-carrying
    // leaf carries its unit, APUnits)
    let rec go (seen: Set<string>) (t: IRType) : AggregatePrint option =
        let core = goCore seen t
        match IR.stripUnits t with
        | IRTTuple _ | IRTNamed _ -> core
        | _ when variants ->
            (match displayUnitOf t with
             | Some u -> core |> Option.map (fun p -> APUnits (p, " " + u))
             | None -> core)
        | _ -> core
    and goCore (seen: Set<string>) (t: IRType) : AggregatePrint option =
        let all (xs: AggregatePrint option list) =
            if xs |> List.forall Option.isSome then Some (List.map Option.get xs) else None
        match IR.stripUnits t with
        | IRTScalar ETUnit -> None
        | IntTaggedIndex tag when (intEnumKeysOfModule types tag).IsSome ->
            Some (APKeyed (intEnumKeysOfModule types tag).Value)
        | IRTScalar _ | IRTIdxTagged _ | IRTNat _ -> Some APScalar
        | ArrayElem _ as at ->
            let keyedElem =
                match at with
                | ArrayElem a ->
                    (match IR.stripUnits a.ElemType with
                     | IntTaggedIndex tag -> intEnumKeysOfModule types tag
                     | _ -> None)
                | _ -> None
            (match structFieldPrint at, keyedElem with
             | FieldDenseArray rank, Some keys -> Some (APKeyedArray (rank, keys))
             | FieldDenseArray rank, None -> Some (APDenseArray rank)
             | FieldDenseCells (rank, text), _ ->
                 let cell =
                     match at with
                     | ArrayElem a -> (match IR.stripUnits a.ElemType with
                                       | FuncElem _ -> None
                                       | IRTTuple _ | IRTNamed _ -> go seen a.ElemType
                                       | _ -> None)
                     | _ -> None
                 (match cell with
                  | Some p -> Some (APArrayOf (rank, p))
                  | None -> Some (APOpaque text))
             | FieldOpaqueArray text, _ -> Some (APOpaque text)
             | FieldScalar, _ -> None)
        | IRTTuple ts when not ts.IsEmpty -> ts |> List.map (go seen) |> all |> Option.map APTuple
        | IRTNamed n when not (seen.Contains n) ->
            let fields =
                types |> List.tryPick (function
                    | IRTDStruct (m, fs) when m = n -> Some fs
                    | _ -> None)
            (match fields with
             | Some fs when not fs.IsEmpty ->
                 let seen' = seen.Add n
                 fs |> List.map (fun (_, ft) -> go seen' ft) |> all
                 |> Option.map (fun ps -> APStruct (n, List.zip (List.map fst fs) ps))
             | Some _ -> None
             | None when variants ->
                 // A sum type (the display form only): every payload must
                 // have a print form of its own.
                 let ctors =
                     types |> List.tryPick (function
                         | IRTDVariant (m, vs) when m = n -> Some vs
                         | _ -> None)
                 (match ctors with
                  | Some vs when not vs.IsEmpty ->
                      let seen' = seen.Add n
                      let parts =
                          vs |> List.map (fun (c, d) ->
                              match d with
                              | None -> Some (c, None)
                              // (a payload holding an ARRAY is stored as a raw pointer in
                              // the std::variant (genTypeDefs' irTypeToCpp): no shape to
                              // print it by, so the type keeps no print form -- Codex
                              // review of P3-26)
                              | Some dt when (IR.flattenTupleLeaves dt |> List.exists (fun lt -> match IR.stripUnits lt with ArrayElem _ -> true | _ -> false)) -> None
                              | Some dt -> go seen' dt |> Option.map (fun p -> (c, Some p)))
                      if parts |> List.forall Option.isSome then
                          Some (APVariant (n, List.map Option.get parts, vs |> List.exists (fun (_, d) -> d.IsSome)))
                      else None
                  | _ -> None)
             | None -> None)
        | _ -> None
    match IR.stripUnits t with
    | IRTTuple _ | IRTNamed _ -> go Set.empty t
    | _ -> None

/// The TEST form's classification (a sum type has no print form there).
let aggregatePrintOf (types: IRTypeDef list) (t: IRType) : AggregatePrint option =
    aggregatePrintOfIn false types t

/// The classification of the CURRENT print form (Blade.PrintForm): a sum type,
/// and an aggregate holding one, print in the display form only.
let aggregatePrintOfForm (types: IRTypeDef list) (t: IRType) : AggregatePrint option =
    aggregatePrintOfIn (Blade.PrintForm.current () = Blade.PrintForm.Display) types t

/// How one CELL of a top-level array prints. Every array printer below walks a
/// store and streams `blade_rt::pv(<cell>)`; an array whose elements are tuples
/// or structs is walked the same way, whatever its store (dense, compact,
/// ragged, grouped, compound, wreath), and each cell prints through the
/// aggregate formatter instead (`aggregateCellPrint`). Shared with the
/// interpreter's twin (Interp/Print.fs).
type CellPrint =
    | CellScalar
    | CellAggregate of AggregatePrint
    /// No printed form: a function, a sum type in the test form, a tuple or
    /// struct holding one.
    | CellFormless

let arrayCellPrint (types: IRTypeDef list) (elem: IRType) : CellPrint =
    match IR.stripUnits elem with
    | FuncElem _ -> CellFormless
    | IRTTuple _ | IRTNamed _ ->
        (match aggregatePrintOfForm types elem with
         | Some ap -> CellAggregate ap
         | None -> CellFormless)
    | _ -> CellScalar

/// The display spelling of a constructor name: its last dotted segment (a
/// module's constructor is written unqualified, like its literal).
let variantCtorDisplayName (c: string) : string =
    let s = Blade.Types.TypeOrigins.sourceName c
    match s.LastIndexOf '.' with
    | -1 -> s
    | i -> s.Substring(i + 1)

/// A bare top-level expression's carrier (`__expr<N>`, the last dotted
/// segment): the display form prints its value with no label.
let isExprCarrierName (name: string) : bool =
    let seg = match name.LastIndexOf '.' with -1 -> name | i -> name.Substring(i + 1)
    System.Text.RegularExpressions.Regex.IsMatch(seg, @"^__expr\d+$")

/// The label a binding's print opens with under the CURRENT form: `name = `,
/// or nothing for a bare expression in the display form.
let printLabelOf (name: string) : string =
    if Blade.PrintForm.current () = Blade.PrintForm.Display && isExprCarrierName name then ""
    else name + " = "

/// The text a binding's print closes with under the CURRENT form (before the
/// newline): ` <unit>` for a unit-carrying value in the display form.
let printUnitSuffixOf (t: IRType) : string =
    if Blade.PrintForm.current () = Blade.PrintForm.Display then
        match displayUnitOf t with
        | Some u -> " " + u
        | None -> ""
    else ""

/// The statements printing the aggregate `expr` (a C++ expression of the
/// value's type) in its literal spelling, no name and no newline.
let rec genPrintAggregate (ap: AggregatePrint) (expr: string) (ind: string) : string list =
    match ap with
    | APScalar -> [ $"{ind}cout << blade_rt::pv({expr});" ]
    | APKeyed keys ->
        let table = keys |> List.map (fun k -> $"{k}LL") |> String.concat ", "
        [ $"{ind}cout << std::array<int64_t, {keys.Length}>{{{{{table}}}}}[{expr}];" ]
    | APDenseArray rank -> genPrintFieldArray expr rank ind
    | APArrayOf (rank, cell) -> genPrintFieldCells (genPrintAggregate cell) expr rank ind
    | APKeyedArray (rank, keys) ->
        let table = keys |> List.map (fun k -> $"{k}LL") |> String.concat ", "
        genPrintFieldCells
            (fun e ind -> [ $"{ind}cout << std::array<int64_t, {keys.Length}>{{{{{table}}}}}[{e}];" ]) expr rank ind
    | APOpaque text -> [ $"{ind}cout << \"{text}\";" ]
    | APTuple parts ->
        [ $"{ind}cout << \"(\";" ]
        @ (parts |> List.mapi (fun i p ->
            (if i > 0 then [ $"{ind}cout << \", \";" ] else [])
            @ genPrintAggregate p $"std::get<{i}>({expr})" ind) |> List.concat)
        @ [ $"{ind}cout << \")\";" ]
    | APStruct (name, fields) ->
        // The SOURCE name (D11: module A's `P` prints `P { .. }`, as the
        // literal is written), in both lanes.
        let name = Blade.Types.TypeOrigins.sourceName name
        [ $"{ind}cout << \"{name} {{ \";" ]
        @ (fields |> List.mapi (fun i (f, p) ->
            let sep = if i > 0 then ", " else ""
            [ $"{ind}cout << \"{sep}{f} = \";" ]
            @ genPrintAggregate p $"{expr}.{(fieldCppName f)}" ind) |> List.concat)
        @ [ $"{ind}cout << \" }}\";" ]
    | APUnits (p, suffix) -> genPrintAggregate p expr ind @ [ $"{ind}cout << \"{suffix}\";" ]
    | APVariant (_, ctors, false) ->
        // A plain enum (no constructor carries data): its name by position.
        let table = ctors |> List.map (fun (c, _) -> $"\"{variantCtorDisplayName c}\"") |> String.concat ", "
        [ $"{ind}cout << std::array<const char*, {ctors.Length}>{{{{{table}}}}}[(int)({expr})];" ]
    | APVariant (_, ctors, true) ->
        // A std::variant of `<Ctor>_T` payload structs (genTypeDefs): the
        // alternative's name, and its payload in parentheses.
        [ $"{ind}switch (({expr}).index()) {{" ]
        @ (ctors |> List.mapi (fun k (c, payload) ->
            let nm = variantCtorDisplayName c
            match payload with
            | None -> [ $"{ind}case {k}: cout << \"{nm}\"; break;" ]
            | Some p ->
                [ $"{ind}case {k}: {{"
                  $"{ind}    cout << \"{nm}(\";" ]
                @ genPrintAggregate p $"std::get<{k}>({expr}).value" (ind + "    ")
                @ [ $"{ind}    cout << \")\";"
                    $"{ind}    break; }}" ]) |> List.concat)
        @ [ $"{ind}default: break;"
            $"{ind}}}" ]

/// The statements printing a tuple held FLAT (`std::make_tuple(t_0, t_1,
/// t_2)` under a left-nested type, moduleTupleChildrenCell): the parentheses
/// follow the classification's nesting, the components are `std::get<k>` of
/// the flat tuple, k counting leaves left to right (IR.flattenTupleLeaves'
/// order -- the order the emitters register the leaves in).
let rec private genPrintAggregateFlatLeaves (ap: AggregatePrint) (flat: string) (ind: string) (k: int) : string list * int =
    match ap with
    | APTuple parts ->
        let (lines, k') =
            parts |> List.indexed |> List.fold (fun (acc, k) (i, p) ->
                let sep = if i > 0 then [ $"{ind}cout << \", \";" ] else []
                let (ls, k') = genPrintAggregateFlatLeaves p flat ind k
                (acc @ sep @ ls, k')) ([], k)
        ([ $"{ind}cout << \"(\";" ] @ lines @ [ $"{ind}cout << \")\";" ], k')
    | leaf -> (genPrintAggregate leaf $"std::get<{k}>({flat})" ind, k + 1)

/// Generate print loop for arrays with per-dimension symmetry awareness.
/// Expands IRIndexType list into per-dimension loop structure:
///   - SymIdx<k,n>: k dims, first is free range, rest subtract prior vars in group
///   - Idx<n>: 1 dim, free range
/// This correctly handles mixed symmetry (e.g. SymIdx<2> + Idx).
let genPrintArraySymAware (name: string) (indexTypes: IRIndexType list) : string list =
    let v = sanitizeCppName name
    // Expand index types into per-dimension info: (loopVar, dimIdx, offsetVars)
    // offsetVars = list of loop vars to subtract from extent (empty for free dims)
    // Same refusal as the interpreter's emitSymAware, for the same reason: the
    // two printers must byte-match, and neither has a wreath walk. A triangular
    // walk here would emit C++ that prints a cell set nothing else agrees with.
    indexTypes |> List.iter (fun idx ->
        if idx.Symmetry = SymWreath then
            Blade.Failure.unsupported (orbitStorageUnsupported "compact print (genPrintArraySymAware)" (orbitLevelsOf idx)))
    let dims =
        indexTypes |> List.fold (fun (acc, dimIdx) idx ->
            let idxRank = max 1 idx.Rank
            let isSym = idx.Symmetry = SymSymmetric || idx.Symmetry = SymAntisymmetric || idx.Symmetry = SymHermitian
            // Antisymmetric storage is STRICT (i < j < ...): each successive
            // level in the group loses one more slot than the symmetric
            // (i <= j) case. The writer applies this as StrictOffset=1 per
            // triangular antisym level (genLoopHeader / IR strictOffset). The
            // reader must mirror it exactly, or it walks one element past the
            // end of each strict-packed row into adjacent/garbage memory --
            // precisely the antisym-Reynolds value mismatch. Symmetric stays
            // strictConst = 0 (left-justified bound n - i).
            let strictConst = if idx.Symmetry = SymAntisymmetric then 1 else 0
            let groupDims =
                [0 .. idxRank - 1] |> List.map (fun a ->
                    let loopVar = printLoopVar (dimIdx + a)
                    let offsets =
                        if isSym && a > 0 then
                            [0 .. a - 1] |> List.map (fun prev -> printLoopVar (dimIdx + prev))
                        else []
                    // Strict offset applies on every group level beyond the
                    // first (a > 0): level a subtracts a * strictConst.
                    let strict = if a > 0 then a * strictConst else 0
                    (loopVar, dimIdx + a, offsets, strict))
            (acc @ groupDims, dimIdx + idxRank)
        ) ([], 0) |> fst
    let rank = dims.Length
    // The bound at one dimension: extent minus the prior group vars minus the
    // strict constant (see the fold above). Shared by the nested rank-2 form
    // and the flat loop nest below so the two cannot drift.
    let boundAt (loopVar: string, dimIdx: int, offsets: string list, strict: int) =
        ignore loopVar
        match offsets @ (if strict > 0 then [string strict] else []) with
        | [] -> $"{v}.extents[{dimIdx}]"
        | subParts -> $"""{v}.extents[{dimIdx}] - {(String.concat " - " subParts)}"""
    if rank < 1 || rank > 8 then
        [$"    cout << \"{name} = <rank-{rank} array>\" << endl;"]
    elif rank = 2 then
        // A rank-2 compact group nests exactly as its literal does: the inner
        // bound carries the row shrink (`extents[1] - i`, or `- i - 1` when the
        // group is strict), and genPrintNested2's loop vars are the `i`/`j` the
        // offsets above name.
        genPrintNested2 name (boundAt (List.item 0 dims)) (boundAt (List.item 1 dims))
    else
        let firstVar = $"{v}__first"
        let opens = [
            $"    cout << \"{name} = [\";"
            $"    bool {firstVar} = true;" ]
        let loops =
            dims |> List.map (fun ((loopVar, _, _, _) as dim) ->
                let indent = "    " + String.replicate (dims |> List.findIndex (fun (v,_,_,_) -> v = loopVar)) "    "
                // Bound = extents[d] - (prior loop vars) - (strict constant):
                // a free dim is the bare extent, a symmetric group level is
                // extent - priorVars, an antisymmetric one also - a (strict).
                forLoop indent loopVar (boundAt dim))
        let innerIndent = "    " + String.replicate rank "    "
        let idx = dims |> List.map (fun (v,_,_,_) -> $"[{v}]") |> String.concat ""
        let inner = [
            $"{innerIndent}if (!{firstVar}) cout << \", \";"
            $"{innerIndent}{firstVar} = false;"
            $"{innerIndent}cout << blade_rt::pv({v}{idx});" ]
        let closes =
            [for d in rank - 1 .. -1 .. 0 ->
                $"""    {(String.replicate d "    ")}}}"""]
        let finish = ["    cout << \"]\" << endl;"]
        opens @ loops @ inner @ closes @ finish

/// Print an OrbIdx (iterated-wreath) pool: its cells in STORAGE order (=
/// `orb_visit` order = `OrbRank.visitStream` order = ascending-lex canonical),
/// the direct analogue of how a `SymIdx` array prints its triangle, with the
/// same `name = [c0, c1, ...]` framing every other array printer uses.
///
/// The bound is re-derived from the type (`orb_cell_count` over the record's
/// own level list and extent) rather than read from the emit site's
/// `<name>__orbcells`: the printer runs in a different function and must work
/// for any wreath binding, so re-deriving from the SAME header entry point
/// keeps the walked count equal to the allocated count.
///
/// Nothing here folds or transforms: a stored cell is canonical by
/// construction (character +1), and the mirrored read that would need one
/// stays refused.
let genPrintArrayWreath (name: string) (levels: (int * bool) list) (extent: int64) : string list =
    let levelArgs = orbLevelArgs levels
    let v = sanitizeCppName name
    let firstVar = $"{v}__first"
    [ $"    cout << \"{name} = [\";"
      $"    bool {firstVar} = true;"
      $"    for (int64_t __ok = 0; __ok < orbit_wreath_utilities::orb_cell_count<{levelArgs}>({extent}); __ok++) {{"
      $"        if (!{firstVar}) cout << \", \";"
      $"        {firstVar} = false;"
      $"        cout << blade_rt::pv({v}[__ok]);"
      "    }"
      "    cout << \"]\" << endl;" ]

/// Compute which binding IDs are deferred (no C++ code generated). The ONE
/// classification lives in IRLift (shared with the lowering refusals, the
/// interpreter and the llvm lane).
let computeDeferredIds (bindings: IRBinding list) : Set<int> = IRLift.computeDeferredIds bindings

/// Top-level bindings that hold a FUNCTION -- a binding of function type
/// (`let g = sq`), plus the generic-function aliases monomorphization removed
/// (IRModule.FunctionAliasNames). Neither lane prints a function, so a
/// `--print` selection naming one is refused (`functionPrintRefusal`). Shared
/// with the interpreter's twin (Interp/Print.checkAmbientSelection).
let functionValuedBindingNames (modul: IRModule) : Set<string> =
    modul.Bindings
    |> List.filter (fun b -> match IR.stripUnits b.Type with FuncElem _ -> true | _ -> false)
    |> List.map _.Name
    |> Set.ofList
    |> Set.union modul.FunctionAliasNames

/// The `--print` refusal for selected function-valued bindings, one text for
/// both lanes.
let functionPrintRefusal (names: string list) : string =
    let ns = String.concat ", " names
    let what = if names.Length = 1 then $"{ns} is a function" else $"{ns} are functions"
    $"--print: {what}, not a value, so there is nothing to print -- select a binding that applies it (e.g. `let y = {names.Head}(...)`)"

/// A destructuring carrier (`let (a, b) = e` binds `_(a, b)`, emitted as
/// `__tup_<id>`): the compiler's own binding, never printed -- its components
/// print under their own names.
let isDestructureCarrier (b: IRBinding) : bool = b.Name.StartsWith "_("

/// A binding an ELABORATOR introduced (`__ppl_cen_A`, `__dist_dx_k1`, ...): a
/// leading `__` marks an internal, non-API name. It is not echoed by default
/// -- a ppl program used to print a screenful of these around the user's own
/// bindings -- but prints when selected by name (`--print`). A bare top-level
/// expression's carrier `__expr<n>` is the user's value and always prints.
/// An IMPORTED module's bindings are qualified (`A.__sfj18`), so the test
/// reads the name's last dotted segment (round 4 wave 6, the class-closure
/// round of the top-level sibling folds: an imported module's join carriers
/// printed as `A.__sfj18`).
let isInternalBindingName (name: string) : bool = Blade.PrintSelection.isInternal name

/// The printed form of a COMPOUND array (G22: its extent is a run-time
/// cardinality, `Idx<?>`): Some false = one flat run of the present cells in
/// storage order (the compound record alone, or with two or more trailing
/// dims), Some true = nested rows (exactly one trailing dim: one row of
/// `trailing_stride` cells per present compound cell), None = no printed form
/// (an element without one). The print rank regime with the compound axis
/// counted as one axis; both lanes read it (Interp/ArrayOps.printCompoundCells).
let compoundPrintShape (types: IRTypeDef list) (arrType: IRArrayType) : bool option =
    let elemPrints =
        match IR.stripUnits arrType.ElemType with
        | IRTScalar et -> et <> ETUnit
        | IRTIdxTagged (IRTScalar et, _) -> et <> ETUnit
        | IRTTuple _ | IRTNamed _ -> (arrayCellPrint types arrType.ElemType).IsCellAggregate
        | _ -> false
    match arrType.IndexTypes with
    | head :: trailing when head.IxKind = IxKCompound && elemPrints
                            && trailing |> List.forall (fun ix -> ix.IxKind <> IxKCompound && ix.IxKind <> IxKSparse) ->
        Some (List.length trailing = 1)
    | _ -> None

/// Whether a binding that passes the printability gate (not deferred, not a
/// streamed read, not an unmaterialized loop value) still has NO printed form:
/// genPrintStatements' arms that emit only a C++ comment, decided from the
/// TYPE. Both lanes' `--print` refusals read it (Interp/Print.fs), so a
/// selected binding that would print nothing is refused by name instead of
/// leaving the run silent. The value-dependent comment arms (a ragged or
/// compound-row SUB-VIEW) are not covered: they hinge on codegen state the
/// interpreter does not share.
let hasNoPrintedForm (modul: IRModule) (b: IRBinding) : bool =
    match IR.stripUnits b.Type with
    | IRTScalar ETUnit | IRTUnit -> true
    | IRTScalar _ | IRTIdxTagged _ | IRTNat _ -> false
    | IRTTuple _ | IRTNamed _ -> (aggregatePrintOfForm modul.Types b.Type).IsNone
    | ArrayElem arrType ->
        let wreathUnprintable =
            arrType.IndexTypes |> List.exists (fun ix -> ix.Symmetry = SymWreath)
            && (match arrType.IndexTypes with
                | [ ix ] -> (match orbitBaseExtent ix with IRLit (IRLitInt _) -> false | _ -> true)
                | _ -> true)
        wreathUnprintable
        || (isCompoundArrayType arrType && (compoundPrintShape modul.Types arrType).IsNone)
        || isSparseArrayType arrType
        || (arrayCellPrint modul.Types arrType.ElemType).IsCellFormless
    | _ -> true

/// The `--print` refusal for selected bindings with no printed form, one text
/// for both lanes.
let formlessPrintRefusal (modul: IRModule) (names: string list) : string =
    let typeOfName n =
        modul.Bindings |> List.tryFind (fun b -> b.Name = n)
        |> Option.map (fun b -> Blade.IRPrint.ppIRType b.Type) |> Option.defaultValue "?"
    let described = names |> List.map (fun n -> $"{n} : {typeOfName n}") |> String.concat ", "
    let verb = if names.Length = 1 then "has no printed form" else "have no printed form"
    $"--print: {described} {verb}, so there is nothing to print -- select a binding derived from it"
/// The integer EnumIdx a binding's value (a scalar, or an array's element) is
/// of, with its keys.
let intEnumKeysOfBindingType (modul: IRModule) (ty: IRType) : int64 list option =
    let elemTag (t: IRType) =
        match IR.stripUnits t with
        | IntTaggedIndex tag -> Some tag
        | _ -> None
    match IR.stripUnits ty with
    | ArrayElem at -> elemTag at.ElemType
    | t -> elemTag t
    |> Option.bind (intEnumKeysOfModule modul.Types)

/// A binding of an integer EnumIdx type prints its KEYS: every streamed
/// value `v` of the printer becomes `__ek[v]` over a local key table.
let private intEnumKeyedPrint (modul: IRModule) (b: IRBinding) (lines: string list) : string list =
    match intEnumKeysOfBindingType modul b.Type with
    | Some keys when not lines.IsEmpty ->
        let v = System.Text.RegularExpressions.Regex.Escape (sanitizeCppName b.Name)
        let scalarRe = System.Text.RegularExpressions.Regex($@"<< blade_rt::pv\(({v})\) << endl;")
        // (`<v>.data[i]`: a COMPOUND array's compact buffer, its present cells
        // -- R3: it printed the positions.)
        let cellRe = System.Text.RegularExpressions.Regex($@"cout << blade_rt::pv\(({v}(\.data)?(\[[^\]]+\])+)\);")
        let table = keys |> List.map (fun k -> $"{k}LL") |> String.concat ", "
        let body =
            lines |> List.map (fun l ->
                let l = cellRe.Replace(l, "cout << __ek[$1];")
                scalarRe.Replace(l, "<< __ek[$1] << endl;"))
        [ $"    {{ static const int64_t __ek[] = {{{table}}};" ] @ body @ [ "    }" ]
    | _ -> lines

/// An array of TUPLES or STRUCTS: each streamed cell of its printer
/// (`cout << blade_rt::pv(<cell>);`, always a statement on its own line)
/// becomes the statements printing the cell like its literal.
let private aggregateCellPrint (modul: IRModule) (b: IRBinding) (lines: string list) : string list =
    match IR.stripUnits b.Type with
    | ArrayElem arrType ->
        (match arrayCellPrint modul.Types arrType.ElemType with
         | CellAggregate ap ->
             let streamed = "cout << blade_rt::pv("
             lines |> List.collect (fun l ->
                 let t = l.TrimStart ' '
                 if t.StartsWith streamed && t.EndsWith ");" then
                     genPrintAggregate ap (t.Substring(streamed.Length, t.Length - streamed.Length - 2))
                                       (l.Substring(0, l.Length - t.Length))
                 else [ l ])
         | CellScalar | CellFormless -> lines)
    | _ -> lines

/// A binding that prints as a ragged ROW: a rank-1 ragged-family sub-view
/// (`let row = r(i)`, `let g0 = grouped(i)`) is a RaggedRow<T> with an inline
/// `.len`, and so is a choice of such rows (genScalarBindingWith declares it as
/// one). Shared with the interpreter's printer.
let isPrintedRaggedRow (arrType: IRArrayType) (value: IRExpr) : bool =
    // WALKER: spine -- the arms of a choice of rows; default false = "no row binding", safe because it only withholds the print
    let rec isRow (v: IRExpr) =
        match v with
        | IRIndex _ | IRVar _ -> true
        | IRGuard (_, body) | IRCompute body -> isRow body
        | IRIf (_, t, e) -> declaresAsRaggedRow arrType && isRow t && isRow e
        | IRMatch (_, cases) -> declaresAsRaggedRow arrType && not cases.IsEmpty && cases |> List.forall (fun c -> isRow c.Body)
        | _ -> false
    isRaggedRowType arrType && isRow value

/// A binding that prints as the nested rows of a `Ragged<T>` wrapper, whose `lens` tell where they end: a two-level
/// ragged or dependent-index array, however it was made (a literal, a second name, a map, a guard, a choice, a
/// call). A row table read out of another array (`x(1)`) has no such wrapper, and a `group_by` result prints
/// through its grouping's offsets. Shared with the interpreter's printer.
let isPrintedRaggedRows (arrType: IRArrayType) (value: IRExpr) : bool =
    isRaggedRows arrType && not value.IsIRIndex

let genPrintStatements (modul: IRModule) : string list =
    let deferredIds = computeDeferredIds modul.Bindings
    // `--print <names>` (BLADE_PRINT, CodeGenState.printSelection): print only
    // the named bindings. A name that is not a top-level binding AT ALL is a
    // typo, and a typo that silently printed nothing would look exactly like a
    // program that computed nothing -- so it refuses, by name, listing what is
    // there. (A name that IS a binding but never prints -- a deferred loop
    // value, a streamed read -- prints nothing, as it does unselected.)
    let selection = printSelection ()
    // The refusal is SPLICED (refusalErrorLine), not merely recorded: the
    // channel delivers BL7004 only for a translation unit that carries a
    // marker, and a recorded-but-unspliced message would leave the typo
    // printing nothing and exiting 0 -- the very failure this guards.
    // A deferred binding that a consumer FORCED (forceDeferredArrayInput
    // materialized it under its own name at main's top level) is a real
    // array by program end and prints like any eager binding; one that
    // stayed deferred through the whole program prints nothing. The cell is
    // populated during genModule, so callers must assemble print code AFTER
    // body generation.
    let forcedOwn = (forcedDeferredIdsCell ()).Value
    // ALIAS CLASSES (gap G60, formalism 10.2): a deferred map and its
    // top-level aliases are ONE value, so the class prints under every name
    // as soon as any member was forced at main's top level. A member never
    // materialized under its own name there is declared as a reference to a
    // forced member just before the prints (the cells are the same: a write
    // through any member is refused at lowering). Shared with the interpreter
    // and the llvm lane (IRLift.deferredAliasClasses).
    let aliasClasses = IRLift.deferredAliasClasses modul.Bindings deferredIds
    let forcedIds =
        aliasClasses |> Map.fold (fun acc m cls ->
            if cls |> List.exists (fun x -> Set.contains x forcedOwn) then Set.add m acc else acc) forcedOwn
    let aliasDecls =
        modul.Bindings |> List.choose (fun b ->
            match Map.tryFind b.Id aliasClasses with
            | Some cls when Set.contains b.Id forcedIds && not (Set.contains b.Id forcedOwn) ->
                cls |> List.tryFind (fun x -> Set.contains x forcedOwn)
                |> Option.bind (fun rep -> modul.Bindings |> List.tryFind (fun r -> r.Id = rep))
                |> Option.map (fun r -> $"    auto& {sanitizeCppName b.Name} = {sanitizeCppName r.Name};")
            | _ -> None)
    // |> compute of a DEFERRED combinator is a forced materialization and
    // always prints; |> compute of anything ELSE prints exactly when the
    // wrapped value itself would (an eager reduce/scalar is unchanged by
    // compute -- `let s = reduce(xs, (+)) |> compute` must echo like the
    // computeless form). Unmaterialized loop values never print.
    // WALKER: evaluator -- decides whether a binding value prints; default true = "a value", safe because isPrintableBinding first drops deferred, unforced and streamed bindings, and the interpreter's Print mirrors the same rule
    let rec printableValue (v: IRExpr) =
        match v with
        | IRCompute (IRApplyCombinator _ | IRComposeApply _ | IRParallel _ | IRFusion _ | IRVar _ | IRFunctorMap _ | IRChoice _ | IRFallback _ | IRComposeMeth _ | IRBind _ | IRGuard _ | IRSequence _) -> true
        | IRCompute inner -> printableValue inner
        | IRMethodFor _ | IRObjectFor _ -> false
        | _ -> true
    let isPrintableBinding (b: IRBinding) =
        if Set.contains b.Id deferredIds && not (Set.contains b.Id forcedIds) then false
        // A STREAMED provider read has no materialized array (fiber
        // reads happen inside consuming nests) -- nothing to print.
        elif (match Map.tryFind b.Id modul.ProviderReads with
              | Some spec -> spec.Streamed
              | None -> false) then false
        else printableValue b.Value
    let selectionRefusal =
        match selection with
        | Some names ->
            let sep = ", "
            // An eliminated generic-function alias is still a binding the
            // source has; it is refused below as a function, not as a typo.
            // The masked read's hidden raw half (ProviderReadSpec.AllowMissing)
            // is NOT a selectable binding: printing it would expose exactly the
            // missing cells the boundary rule keeps out of the program.
            let declared =
                modul.Bindings
                |> List.filter (fun b ->
                    match Map.tryFind b.Id modul.ProviderReads with
                    | Some spec -> not spec.AllowMissing
                    | None -> true)
                |> List.map _.Name |> Set.ofList
                |> Set.union modul.FunctionAliasNames
            let unknown = Set.difference names declared |> Set.toList
            // A SELECTED binding holding a FUNCTION has no printed form in
            // either lane (a non-generic alias emitted no print line and the
            // run exited 0): asked for by name, that silence would read as
            // "computed nothing", so it is refused by name, like the rest.
            let functions = Set.intersect names (functionValuedBindingNames modul) |> Set.toList
            // A SELECTED binding that is a deferred loop value (or a streamed
            // read) would print nothing too: asked for by name, silence would
            // read as "computed nothing" -- same refusal, different cause.
            let silent =
                modul.Bindings
                |> List.filter (fun b -> Set.contains b.Name names && not (isPrintableBinding b))
                |> List.map _.Name |> List.distinct
            // A SELECTED binding of a kind with no printed form (a variant, a
            // compound array, a tuple holding a function, ...) prints nothing
            // either -- same refusal, third cause.
            let formless =
                modul.Bindings
                |> List.filter (fun b ->
                    Set.contains b.Name names && isPrintableBinding b && hasNoPrintedForm modul b)
                |> List.map _.Name |> List.distinct
                |> List.filter (fun n -> not (List.contains n functions))
            if unknown.IsEmpty && functions.IsEmpty && silent.IsEmpty && formless.IsEmpty then []
            elif not unknown.IsEmpty then
                let known = declared |> Set.toList |> List.filter (fun n -> not (n.StartsWith "__")) |> String.concat sep
                let missing = String.concat sep unknown
                let verb = if unknown.Length = 1 then "is not a top-level binding of this program" else "are not top-level bindings of this program"
                [ refusalErrorLine "    " $"--print: {missing} {verb} -- it has: {known}" ]
            elif not functions.IsEmpty then
                [ refusalErrorLine "    " (functionPrintRefusal functions) ]
            else
                let names = String.concat sep silent
                let verb = if silent.Length = 1 then "is a deferred loop value (or streamed read) that is never materialized" else "are deferred loop values (or streamed reads) that are never materialized"
                if not silent.IsEmpty then
                    [ refusalErrorLine "    " $"--print: {names} {verb}, so there is nothing to print -- materialize it with `|> compute` to print it" ]
                else
                    [ refusalErrorLine "    " (formlessPrintRefusal modul formless) ]
        | None -> []
    // The display form switches the float spelling here, AFTER the timing
    // line, so `completed in` reads the same in both forms (blade_runtime.hpp
    // print_display_flag).
    (if Blade.PrintForm.current () = Blade.PrintForm.Display then [ "    blade_rt::print_display_flag() = true;" ] else [])
    @ aliasDecls @ selectionRefusal @
    (let printLinesOf (b: IRBinding) : string list =
        let isPrintable = isPrintableBinding b
        
        let hasSymmetry =
            match IR.stripUnits b.Type with
            | ArrayElem arr ->
                arr.IndexTypes |> List.exists (fun idx ->
                    idx.Symmetry = SymSymmetric || idx.Symmetry = SymAntisymmetric || idx.Symmetry = SymHermitian)
            | _ -> false

        // The `--print` selection, applied exactly where the interpreter's
        // twin applies it (Interp/Print.printBindingsOnly's `wanted`).
        let wanted =
            match selection with
            | Some names -> Set.contains b.Name names
            | None -> not (isInternalBindingName b.Name)

        let replayPlan = (recReplayPlansCell ()).Value |> List.tryFind (fun p -> p.TargetId = b.Id)
        if isPrintable && wanted && replayPlan.IsSome then
            // PRINT REPLAY (rec-print-replay v1): the trajectory was never
            // stored; its sweep runs again, printing each row in the regime
            // below (rank 2 nested, every other rank flat).
            [ $"    cout << \"{b.Name} = [\";"
              $"    blade_rt::replay_sweep({replayPlan.Value.Sweep}, true);"
              "    cout << \"]\" << endl;" ]
        elif isPrintable && wanted then
            match IR.stripUnits b.Type with
            | IRTScalar (ETFloat64 | ETFloat32 | ETInt64 | ETInt32 | ETNat32 | ETNat64 | ETBool | ETComplex64 | ETComplex128 | ETString) ->
                genPrintScalar b.Name
            | IRTIdxTagged _ ->
                // Tagged int prints same as int
                genPrintScalar b.Name
            | IRTNat _ ->
                // Type-level natural in value position (e.g. a Nat tuple
                // component from destructuring) renders as size_t -- streams
                // like any integer scalar.
                genPrintScalar b.Name
            // No printed form for a cell, none for the array, in every store: a
            // function (std::function isn't streamable), a sum type in the test
            // form, a tuple or struct holding one. The value-checks around it
            // (`let r = funcs(1)(5.0)`) still print.
            | ArrayElem arrType when (arrayCellPrint modul.Types arrType.ElemType).IsCellFormless ->
                [$"    // (array '{b.Name}' not auto-printed: its elements have no printed form)"]
            // An OrbIdx (iterated-wreath) binding is a FLAT pool, not an
            // Array<T,N>: print its cells in storage order. Ahead of every
            // other array arm because those all reach for `.extents` or a
            // triangular walk, neither of which a wreath pool has.
            | ArrayElem arrType when arrType.IndexTypes |> List.exists (fun ix -> ix.Symmetry = SymWreath) ->
                (match arrType.IndexTypes with
                 | [ ix ] ->
                     (match orbitBaseExtent ix with
                      | IRLit (IRLitInt n) -> genPrintArrayWreath b.Name (orbitLevelsOf ix) n
                      | _ ->
                          [$"    // (OrbIdx array '{b.Name}' not auto-printed: a wreath pool needs a compile-time extent to size its cell count)"])
                 | _ ->
                     [$"    // (OrbIdx array '{b.Name}' not auto-printed: a wreath group combined with other index groups has no pool layout)"])
            | ArrayElem arrType when isCompoundArrayType arrType ->
                // A compound value (`compound(x, mask)`, a map over one, a
                // load_compound read) wraps a compact buffer plus a
                // compound_index_t pointer, and its extent is known only at run
                // time (`Idx<?>`, G22). It prints its PRESENT cells in storage
                // (lex rank) order, by the print rank regime with the compound
                // axis counted as ONE axis: alone (or with two or more trailing
                // dims) one flat run, with exactly one trailing dim nested rows.
                // The interpreter's twin is Interp/ArrayOps.printCompoundCells.
                match compoundPrintShape modul.Types arrType with
                | Some nested ->
                    let v = sanitizeCppName b.Name
                    let i, j = printLoopVar 0, printLoopVar 1
                    if nested then
                        [ $"    cout << \"{b.Name} = [\";"
                          $$"""    for (size_t {{i}} = 0; {{i}} < {{v}}.idx->cardinality; {{i}}++) {"""
                          $"        if ({i}) cout << \", \";"
                          "        cout << \"[\";"
                          $$"""        for (size_t {{j}} = 0; {{j}} < {{v}}.trailing_stride; {{j}}++) {"""
                          $"            if ({j}) cout << \", \";"
                          $"            cout << blade_rt::pv({v}.data[{i} * {v}.trailing_stride + {j}]);"
                          "        }"
                          "        cout << \"]\";"
                          "    }"
                          "    cout << \"]\" << endl;" ]
                    else
                        [ $"    cout << \"{b.Name} = [\";"
                          $$"""    for (size_t {{i}} = 0; {{i}} < {{v}}.size(); {{i}}++) {"""
                          $"        if ({i}) cout << \", \";"
                          $"        cout << blade_rt::pv({v}.data[{i}]);"
                          "    }"
                          "    cout << \"]\" << endl;" ]
                | None ->
                    [$"    // (compound array '{b.Name}' not auto-printed; its element type has no printed form)"]
            | ArrayElem arrType when isSparseArrayType arrType ->
                // Same rationale as the compound arm: Sparse<T,RANK> has no
                // operator<<; value-checks read cells via full-key access.
                [$"    // (sparse array '{b.Name}' not auto-printed; Sparse<T,RANK> has no operator<<)"]
            | ArrayElem arrType ->
                // (The cells of a tuple or struct array are spelled like their
                // literals in every store: aggregateCellPrint, over these lines.)
                let rank = arrayRank arrType
                // Distinguish three cases for ragged-tagged bindings, based on
                // what C++ metadata exists for each:
                //   (a) Ragged literal (Value is IRArrayLit): genArrayLiteral
                //       emitted both _lens and _extents -- ragged print loop.
                //   (b) Ragged-peel output (Value is IRApplyCombinator): only
                //       _extents was emitted, runtime shape is rank-1
                //       rectangular (one scalar per outer iteration) -- flat print.
                //   (c) Sub-view binding (Value is IRIndex, e.g. r(1)): neither
                //       was emitted; printing would reference undefined names -- skip.
                //   (d) Every other two-level value (isPrintedRaggedRows): a
                //       second name, a guard, a choice, a call's result.
                // Look through IRCompute wrappers (from |> compute) to find
                // the underlying combinator. Also check |> bind continuations
                // and other materialization wrappers as needed.
                // WALKER: spine -- peels IRCompute wrappers; default e = "the operative form", safe because isRaggedPeelOutput then tests only for IRApplyCombinator and every other form takes the ordinary print path
                let rec unwrapMaterialization (e: IRExpr) : IRExpr =
                    match e with
                    | IRCompute inner -> unwrapMaterialization inner
                    | _ -> e
                let isRaggedPeelOutput =
                    isRaggedArrayType arrType &&
                    (match unwrapMaterialization b.Value with
                     | IRApplyCombinator _ -> true
                     | _ -> false)
                let isRaggedRowBinding = isPrintedRaggedRow arrType b.Value
                // A GROUPED array (group_by, or a copy of one): rows are
                // slices of one CSR pool whose lengths live in the grouping's
                // offsets -- the value's own inner extent is the ragged
                // placeholder 0, which is why this printed `[[], [], []]`.
                // Nested rows, exactly like a ragged literal (and like the
                // interpreter's SRagged print).
                let grouped = Map.tryFind b.Id (groupedBindingsCell ()).Value
                if grouped.IsSome then
                    let (gv, gk) = grouped.Value
                    let firstVar = $"{gv}__first"
                    [
                        $"    cout << \"{b.Name} = [\";"
                        $$"""    for (size_t __ri = 0; __ri < {{gk}}__ngroups; __ri++) {"""
                        "        if (__ri) cout << \", \";"
                        "        cout << \"[\";"
                        $"        bool {firstVar} = true;"
                        $$"""        for (size_t __rj = 0, __rn = {{gk}}__offsets[__ri + 1] - {{gk}}__offsets[__ri]; __rj < __rn; __rj++) {"""
                        $"            if (!{firstVar}) cout << \", \";"
                        $"            {firstVar} = false;"
                        $"            cout << blade_rt::pv({gv}[__ri][__rj]);"
                        "        }"
                        "        cout << \"]\";"
                        "    }"
                        "    cout << \"]\" << endl;"
                    ]
                elif isRaggedRowBinding then
                    let bv = sanitizeCppName b.Name
                    let firstVar = $"{bv}__first"
                    [
                        $"    cout << \"{b.Name} = [\";"
                        $"    bool {firstVar} = true;"
                        $$"""    for (size_t __rk = 0; __rk < {{bv}}.len; __rk++) {"""
                        $"        if (!{firstVar}) cout << \", \";"
                        $"        {firstVar} = false;"
                        $"        cout << blade_rt::pv({bv}[__rk]);"
                        "    }"
                        "    cout << \"]\" << endl;"
                    ]
                elif isPrintedRaggedRows arrType b.Value || (isRaggedPeelOutput && rank >= 2) then
                    // Ragged wrapper with lens/offsets companions: a ragged
                    // LITERAL, or an ELEMENTWISE map output (shape-preserving
                    // Ragged<T> sharing the parent's metadata). Iterate rows
                    // via .lens; print as the flat value sequence the
                    // validation framework expects.
                    let bv = sanitizeCppName b.Name
                    let firstVar = $"{bv}__first"
                    // Nested, like every other rank-2 print (genPrintNested2):
                    // a ragged array's rows are the one thing its flat pool
                    // cannot show, and `lens[i]` is exactly the row boundary.
                    [
                        $"    cout << \"{b.Name} = [\";"
                        $$"""    for (size_t __ri = 0; __ri < {{bv}}.extents[0]; __ri++) {"""
                        "        if (__ri) cout << \", \";"
                        "        cout << \"[\";"
                        $"        bool {firstVar} = true;"
                        $$"""        for (size_t __rj = 0; __rj < {{bv}}.lens[__ri]; __rj++) {"""
                        $"            if (!{firstVar}) cout << \", \";"
                        $"            {firstVar} = false;"
                        $"            cout << blade_rt::pv({bv}[__ri][__rj]);"
                        "        }"
                        "        cout << \"]\";"
                        "    }"
                        "    cout << \"]\" << endl;"
                    ]
                elif isRaggedPeelOutput then
                    // Peel output is rank-1 rectangular at runtime; flat print
                    // works regardless of the type-level rank/tag.
                    genPrintArrayFlat b.Name 1
                elif isRaggedArrayType arrType then
                    // Sub-view binding: no metadata to drive a print loop.
                    // Skip rather than emit broken code. Scalar derivations
                    // from the sub-view still print normally.
                    [$"    // (sub-view of ragged array '{b.Name}' not printed; metadata not propagated)"]
                // Every symmetric rank routes to the sym-aware printer: its
                // internal guard emits the `<rank-N array>` placeholder past
                // rank 8, whereas genPrintArrayFlat now dense-walks EVERY rank
                // and would misread compact storage.
                elif hasSymmetry && rank >= 2 then
                    genPrintArraySymAware b.Name arrType.IndexTypes
                else
                    genPrintArrayFlat b.Name rank
            // A TUPLE or STRUCT prints spelled like its literal (`t = (1, 2.0)`,
            // `p = P { a = 1.0, b = 2.0 }`); one with no print form (a
            // variant, a component that is a function, ...) prints nothing,
            // and `--print` refuses it above (hasNoPrintedForm).
            | IRTTuple _ | IRTNamed _ when not (isDestructureCarrier b) ->
                (match aggregatePrintOfForm modul.Types b.Type with
                 | Some ap ->
                     let v = sanitizeCppName b.Name
                     let body =
                         match Map.tryFind v (moduleTupleChildrenCell ()).Value with
                         | Some leaves when leaves.Length = (IR.flattenTupleLeaves b.Type).Length ->
                             fst (genPrintAggregateFlatLeaves ap v "    " 0)
                         | _ -> genPrintAggregate ap v "    "
                     [ $"    cout << \"{b.Name} = \";" ] @ body @ [ "    cout << endl;" ]
                 | None -> [])
            | IRTTuple _ -> []
            | IRTNamed _ -> []
            | IRTUnit -> []
            | _ -> []
        else []
     // THE DISPLAY FORM's framing (P3-26; Blade.PrintForm): a bare
     // expression's line drops its `__exprN = ` label, and a unit-carrying
     // value closes with its unit (an array's after its closing bracket). The
     // test form's lines are untouched.
     let displayFraming (b: IRBinding) (lines: string list) : string list =
         if Blade.PrintForm.current () <> Blade.PrintForm.Display then lines
         else
             let lines =
                 if isExprCarrierName b.Name then
                     lines |> List.map (fun (l: string) -> l.Replace("\"" + b.Name + " = ", "\""))
                 else lines
             match printUnitSuffixOf b.Type with
             | "" -> lines
             | suffix ->
                 match lines |> List.tryFindIndexBack (fun (l: string) -> l.Contains "<< endl;") with
                 | Some i ->
                     lines |> List.mapi (fun k (l: string) ->
                         if k <> i then l
                         else
                             let j = l.LastIndexOf "<< endl;"
                             l.Substring(0, j) + $"<< \"{suffix}\" " + l.Substring(j))
                 | None -> lines
     modul.Bindings |> List.collect (fun b -> displayFraming b (intEnumKeyedPrint modul b (aggregateCellPrint modul b (printLinesOf b))))
    )

/// Assemble the main() function wrapper around binding code and print statements.
/// `mpi` = true (MPI emit mode + module uses mpi): main takes argc/argv,
/// brackets the body with MPI_Init/Finalize, and guards the timing + result
/// prints behind rank 0 -- every rank computes (SPMD), exactly one rank
/// reports, so output is deterministic and byte-comparable to a serial run.
/// `mpi` = false emits the historical wrapper byte-identically.
/// Does this module read or write through the netcdf provider?
///
/// Decided from the IR rather than by sniffing the emitted text, so it is
/// settled before a line is written. `providerIncludes` answers a related
/// question further down the file, but the main wrapper is emitted above it.
let moduleUsesNetcdf (modul: IRModule) : bool =
    let providerOf (specs: Map<_, _>) f = specs |> Map.toList |> List.map (snd >> f)
    (providerOf modul.ProviderReads (_.Provider)
     @ providerOf modul.ProviderWrites (_.Provider))
    |> List.exists (fun p -> p = "netcdf")

/// The teardown a netcdf program needs before it may return.
///
/// WHY A PROGRAM THAT HAS FINISHED CANNOT SIMPLY RETURN. Some libnetcdf builds
/// link a large closure -- MSYS2's pulls in libcurl and the AWS C++ SDK, whose
/// CRT runs an event-loop thread pool. `ExitProcess` (which is where returning
/// from main, `exit()` and even `_exit()` all end up) terminates every other
/// thread and THEN runs DLL_PROCESS_DETACH across that closure; a worker killed
/// while holding a lock a detach handler then wants is a deadlock, and the
/// process hangs forever having already printed every correct answer. Measured
/// on a GitHub Windows runner: returning hung, `_exit(0)` hung, `nc_finalize()`
/// then returning exited cleanly.
///
/// So this is not defensive tidying -- it is the difference between a program
/// that terminates and one that does not, on builds that happen to be linked
/// that way. Builds with a small closure (an MSVC netCDF pulls only hdf5 and
/// the CRT) never had the problem and are unaffected: the call is cheap and
/// ordinary.
///
/// Version-gated because nc_finalize arrived in netcdf-c 4.9. Absent the
/// macros -- an older netcdf, or one shipping no netcdf_meta.h -- nothing is
/// emitted and that build compiles exactly as it did before.
let private netcdfFinalizeLines : string list =
    [ ""
      "    __blade_nc_finalize();" ]

/// Registered FIRST, before any netcdf call can fail.
///
/// The end-of-main call alone was not enough: a failed nc_open leaves through
/// std::exit(1), which never reaches it -- and on a build whose netcdf
/// closure deadlocks at teardown, that path hangs exactly as the success path
/// did. std::exit runs atexit handlers before ExitProcess, so that
/// registration covers it. blade_rt::panic leaves through std::_Exit instead
/// (once, whatever number of OpenMP workers fail together), which runs no
/// atexit handler, so the finalize is registered with the runtime's own
/// failure-exit hooks as well. The helper is idempotent, so these and the
/// explicit call coexist.
let private netcdfRegisterLines : string list =
    [ "    std::atexit(__blade_nc_finalize);"
      "    blade_rt::on_failure_exit(__blade_nc_finalize);" ]

/// The run record's file-scope lines (Blade.RunRecord.cppLines): the input
/// manifest of this module -- its provider reads plus the folds this
/// compilation logged -- and the static writer. `emitted` is the program
/// text assembled so far, sniffed for the `rand` runtime so the record can
/// name the generator. Every program carries the record (a getenv at exit
/// when BLADE_RUN_RECORD is unset), so byte-identity across builds of the
/// same program is unaffected and no environment reaches the emitted text.
let private runRecordLines (modul: IRModule) (testName: string) (mpiOn: bool) (emitted: string list) : string list =
    let folds = Blade.ProviderStatics.drainFoldLog ()
    let entries = Blade.RunRecord.manifestOf [ modul ] folds
    let usesRng = emitted |> List.exists (fun (l: string) -> l.Contains "blade_rand::")
    let rankExpr = if mpiOn then "&__blade_mpi_rank" else "nullptr"
    Blade.RunRecord.cppLines testName Blade.RunRecord.bladeVersion usesRng rankExpr entries @ [ "" ]

/// Every CUDA runtime status a generated launch wrapper used to ignore is
/// checked: `cudaMalloc`, `cudaMemcpy`, `cudaSetDevice` and
/// `cudaDeviceSynchronize` statements are wrapped in blade_dll::ck
/// (blade_dll_panic.hpp), and every kernel launch is followed by a
/// `cudaGetLastError` check. A failure is the host's BL8005 through the panic
/// the host binds in (dllPanicBindLines) -- one report, the run record, exit
/// 1 -- where a wrapper used to copy an uninitialised device buffer back and
/// print it as the result. Applied to the whole .cu text in one place
/// (getCudaFileContent), so no wrapper emitter can forget it. `cudaFree`
/// stays unchecked (teardown), as does `cudaGetDeviceCount`, whose failure
/// the wrappers answer with a one-device fallback and whose real error the
/// following `cudaSetDevice` reports. Calls are matched as whole statements
/// at line end, which is how every wrapper emitter spells them.
let private cudaStatusCallRe =
    System.Text.RegularExpressions.Regex(
        @"^(?<pre>.*?)(?<call>(?<api>cudaMalloc|cudaMemcpy|cudaSetDevice|cudaDeviceSynchronize)\((?<args>.*)\));\s*$")
let private cudaLaunchRe =
    System.Text.RegularExpressions.Regex(@"^(?<ind>\s*)[A-Za-z_][A-Za-z0-9_]*<<<.*>>>\(.*\);\s*$")
let checkCudaStatuses (lines: string list) : string list =
    lines |> List.collect (fun (l: string) ->
        let m = cudaStatusCallRe.Match l
        if m.Success then
            let api = m.Groups["api"].Value
            let label =
                if api <> "cudaMemcpy" then api
                elif m.Groups["args"].Value.Contains "cudaMemcpyHostToDevice" then "cudaMemcpy H2D"
                else "cudaMemcpy D2H"
            let pre = m.Groups["pre"].Value
            let call = m.Groups["call"].Value
            [ $"{pre}blade_dll::ck({call}, \"{label}\");" ]
        else
            let k = cudaLaunchRe.Match l
            if k.Success then
                let ind = k.Groups["ind"].Value
                [ l; $"{ind}blade_dll::ck(cudaGetLastError(), \"kernel launch\");" ]
            else [ l ])

/// ONE FAILURE EXIT ACROSS A DLL BOUNDARY (src/cpp/blade_dll_panic.hpp). A
/// DLL Blade builds with nvcc -shared is its own image: it must not carry a
/// second copy of blade_runtime.hpp's state (its failure-exit hooks would be
/// empty, so a failure there wrote no run record), so it exports a binder and
/// fails through whatever panic the host binds. This is that binding, at the
/// host's static initialization -- after the implicitly linked DLL is loaded,
/// before main -- once per DLL the program links:
///   the cuBLAS shim (blade_linalg_cuda.hpp, linked whenever its include is
///     emitted: `cublasUsed`) exports `blade_cuda_bind_panic`;
///   every generated kernels .cu (getCudaFileContent) exports
///     CodeGenCuda.kernelsPanicBinder -- a DLL for the mpi+cuda hybrid
///     (Build.compileCudaMpiHybrid), an object linked into the executable on
///     the plain CUDA paths (compileCudaSplit). Binding through the same entry
///     point either way keeps ONE failure path for the wrappers' CUDA
///     statuses (checkCudaStatuses), whichever image they end up in.
/// Empty for every other program, so their text is unchanged.
let dllPanicBindLines (cudaDefs: string list) (cublasUsed: bool) : string list =
    let binders =
        [ if cublasUsed then yield "blade_cuda_bind_panic"
          if not (List.isEmpty cudaDefs) then yield kernelsPanicBinder ]
    binders
    |> List.collect (fun b ->
        [ $"extern \"C\" void {b}(void (*host_panic)(const char* code, const char* msg));"
          $"[[maybe_unused]] static const bool __{b}_bound = ({b}(&blade_rt::dll_panic), true);" ])

let genMainWrapper (mpi: bool, mpiThreaded: bool, netcdf: bool) (testName: string) (bodyIndented: string list) (printCode: string list) : string list =
    let header =
        if mpi then
            [ "int main(int argc, char** argv) {"
              "    cout << std::setprecision(15);"
              "    cout << std::boolalpha;"
              "    blade_rt::typed_float_print(cout);"
              (if mpiThreaded then
                  "    { int __blade_mpi_prov; MPI_Init_thread(&argc, &argv, MPI_THREAD_FUNNELED, &__blade_mpi_prov); if (__blade_mpi_prov < MPI_THREAD_FUNNELED) { std::cerr << \"error[BL8004]: MPI thread support below MPI_THREAD_FUNNELED\" << std::endl; MPI_Abort(MPI_COMM_WORLD, 14); } }"
               else
                  "    MPI_Init(&argc, &argv);")
              "    MPI_Comm_rank(MPI_COMM_WORLD, &__blade_mpi_rank);"
              "    MPI_Comm_size(MPI_COMM_WORLD, &__blade_mpi_size);"
              "    auto __blade_t0 = TIME;"
              "" ]
        else
            [ "int main() {"
              "    cout << std::setprecision(15);"
              "    cout << std::boolalpha;"
              "    blade_rt::typed_float_print(cout);"
              "    auto __blade_t0 = TIME;"
              "" ]
    let timing =
        if mpi then
            [ ""
              "    auto __blade_t1 = TIME;"
              "    double __blade_elapsed = 1e-9 * TIME_DIFF;"
              $"    if (__blade_mpi_rank == 0) {{ cout << \"{testName} completed in \" << __blade_elapsed << \"s\" << endl; }}"
              ""
              "    // Print results for verification (rank 0 only)"
              "    if (__blade_mpi_rank == 0) {" ]
        else
            [ ""
              "    auto __blade_t1 = TIME;"
              "    double __blade_elapsed = 1e-9 * TIME_DIFF;"
              $"    cout << \"{testName} completed in \" << __blade_elapsed << \"s\" << endl;"
              ""
              "    // Print results for verification" ]
    // private-memo v1: every filled slot is freed at main's exit (L16)
    let finalizeLines = (memoSlots () |> List.collect (memoSlotFreeLines "    ")) @ (if netcdf then netcdfFinalizeLines else [])
    let footer =
        if mpi then
            // After the rank guard closes, so every rank shuts its own netcdf
            // down, and before MPI_Finalize, because a parallel-enabled netcdf
            // is layered on MPI rather than beside it.
            [ "    }" ]
            @ finalizeLines
            @ [ ""
                "    MPI_Finalize();"
                "    return 0;"
                "}" ]
        else
            finalizeLines
            @ [ ""
                "    return 0;"
                "}" ]
    // Wrap the whole body in try/catch so C++ exceptions (bad_alloc, etc.)
    // route to blade_rt::panic_exception (BL8005, or the "[BLnnnn] " code a
    // runtime header put at the front of what()) instead of std::terminate. MPI
    // init/finalize straddle the try; a panic exits without MPI_Finalize,
    // acceptable on a failure path. Success-path output is byte-identical.
    let tryLine = [ "    try {" ]
    let catchClose =
        [ "    } catch (const std::exception& e) { blade_rt::panic_exception(e); }"
          "      catch (...) { blade_rt::panic(\"BL8005\", \"unknown exception\", nullptr, 0); }"
          "}" ]
    let footerBody = footer |> List.rev |> List.tail |> List.rev  // drop footer's closing "}"
    header @ (if netcdf then netcdfRegisterLines else []) @ tryLine @ bodyIndented @ timing @ printCode @ footerBody @ catchClose

/// Split-timing variant of genMainWrapper. `setupIndented` is input-data setup
/// (array literals, etc.); `computeIndented` is the computation. Emits two
/// checkpoints: "Input Allocation took <t>s" around setup, and the canonical
/// "<name> completed in <t>s" around ONLY the compute region -- so the harness's
/// existing "completed in" parser reads the compute time, not the whole body.
/// The clock variable is reused (start/end reset between phases) exactly as the
/// archaic Blade prototype did.
let genMainWrapperSplit (mpi: bool, mpiThreaded: bool, netcdf: bool) (testName: string) (setupIndented: string list) (computeIndented: string list) (printCode: string list) : string list =
    let header =
        if mpi then
            [ "int main(int argc, char** argv) {"
              "    cout << std::setprecision(15);"
              "    cout << std::boolalpha;"
              "    blade_rt::typed_float_print(cout);"
              (if mpiThreaded then
                  "    { int __blade_mpi_prov; MPI_Init_thread(&argc, &argv, MPI_THREAD_FUNNELED, &__blade_mpi_prov); if (__blade_mpi_prov < MPI_THREAD_FUNNELED) { std::cerr << \"error[BL8004]: MPI thread support below MPI_THREAD_FUNNELED\" << std::endl; MPI_Abort(MPI_COMM_WORLD, 14); } }"
               else
                  "    MPI_Init(&argc, &argv);")
              "    MPI_Comm_rank(MPI_COMM_WORLD, &__blade_mpi_rank);"
              "    MPI_Comm_size(MPI_COMM_WORLD, &__blade_mpi_size);"
              "    auto __blade_t0 = TIME;"
              "" ]
        else
            [ "int main() {"
              "    cout << std::setprecision(15);"
              "    cout << std::boolalpha;"
              "    blade_rt::typed_float_print(cout);"
              "    auto __blade_t0 = TIME;"
              "" ]
    let setupTiming =
        let line = $"cout << \"{testName} input allocation took \" << __blade_setup_elapsed << \"s\" << endl;"
        [ ""
          "    auto __blade_t1 = TIME;"
          "    double __blade_setup_elapsed = 1e-9 * TIME_DIFF;"
          (if mpi then $$"""    if (__blade_mpi_rank == 0) { {{line}} }""" else "    " + line)
          ""
          "    __blade_t0 = TIME;" ]
    let computeTiming =
        let line = $"cout << \"{testName} completed in \" << __blade_elapsed << \"s\" << endl;"
        if mpi then
            [ ""
              "    __blade_t1 = TIME;"
              "    double __blade_elapsed = 1e-9 * TIME_DIFF;"
              $$"""    if (__blade_mpi_rank == 0) { {{line}} }"""
              ""
              "    // Print results for verification (rank 0 only)"
              "    if (__blade_mpi_rank == 0) {" ]
        else
            [ ""
              "    __blade_t1 = TIME;"
              "    double __blade_elapsed = 1e-9 * TIME_DIFF;"
              "    " + line
              ""
              "    // Print results for verification" ]
    // private-memo v1: every filled slot is freed at main's exit (L16)
    let finalizeLines = (memoSlots () |> List.collect (memoSlotFreeLines "    ")) @ (if netcdf then netcdfFinalizeLines else [])
    let footer =
        if mpi then
            // After the rank guard closes, so every rank shuts its own netcdf
            // down, and before MPI_Finalize, because a parallel-enabled netcdf
            // is layered on MPI rather than beside it.
            [ "    }" ]
            @ finalizeLines
            @ [ ""
                "    MPI_Finalize();"
                "    return 0;"
                "}" ]
        else
            finalizeLines
            @ [ ""
                "    return 0;"
                "}" ]
    // See genMainWrapper: wrap the body in try/catch -> blade_rt::panic (BL8005).
    let tryLine = [ "    try {" ]
    let catchClose =
        [ "    } catch (const std::exception& e) { blade_rt::panic_exception(e); }"
          "      catch (...) { blade_rt::panic(\"BL8005\", \"unknown exception\", nullptr, 0); }"
          "}" ]
    let footerBody = footer |> List.rev |> List.tail |> List.rev  // drop footer's closing "}"
    header @ (if netcdf then netcdfRegisterLines else []) @ tryLine @ setupIndented @ setupTiming @ computeIndented @ computeTiming @ printCode @ footerBody @ catchClose

/// The .cu file content for the most recently assembled program, or None if no
/// CUDA kernel was emitted. Call AFTER genSelfContainedProgramFromIR (the
/// collector is populated during assembly).
let getCudaFileContent () : string option =
    match (cudaKernelDefsCell ()).Value with
    | [] -> None
    | defs ->
        // Complex kernels: <complex> for the extern "C" wrapper signatures
        // (std::complex, the host side of the boundary) and thrust/complex.h
        // for the device dialect in kernel bodies/buffers. Conditional so
        // non-complex programs keep the previous byte-identical .cu.
        let usesComplex =
            defs |> List.exists (fun (l: string) ->
                l.Contains "std::complex" || l.Contains "thrust::complex")
        let header =
            [ "// Generated CUDA kernels (.cu) -- compiled by nvcc, linked with the .cpp."
              "#include <cstddef>"
              "#include <cstdint>" ]
            @ (if usesComplex then ["#include <complex>"; "#include <thrust/complex.h>"] else [])
            // Device integer `^` (renderContractBinOp's device arm): exact
            // square-and-multiply in UNSIGNED arithmetic, so it wraps like the
            // host's blade_arith::ipow_nn (formalism section 2.4) rather than
            // going through a double `pow`. Emitted only when a kernel names it.
            @ (if defs |> List.exists (fun (l: string) -> l.Contains "blade_dev_ipow") then
                   [ "__host__ __device__ inline int64_t blade_dev_ipow64(int64_t b, int64_t e) { uint64_t r = 1, x = (uint64_t)b; while (e > 0) { if (e & 1) r *= x; x *= x; e >>= 1; } return (int64_t)r; }"
                     "__host__ __device__ inline int32_t blade_dev_ipow32(int32_t b, int64_t e) { uint32_t r = 1, x = (uint32_t)b; while (e > 0) { if (e & 1) r *= x; x *= x; e >>= 1; } return (int32_t)r; }" ]
               else [])
            // Failure exit: the wrappers' CUDA statuses are checked
            // (checkCudaStatuses) and fail through the panic the host binds
            // in through this binder (dllPanicBindLines binds it whenever this
            // .cu exists).
            @ [ "#include \"blade_dll_panic.hpp\""
                $"BLADE_DLL_EXPORT void {kernelsPanicBinder}(blade_dll::panic_fn host_panic) {{ blade_dll::bind(host_panic); }}"
                "" ]
        Some ((header @ checkCudaStatuses defs) |> String.concat "\n")

/// MODULE IDENTITY SURVIVES THE MERGE. Two file modules may each declare an
/// `f`; the checker keeps them apart (a qualified import binds `a.f` and
/// `b.f` to distinct VarIds) but the C++ TU is one namespace, and both used
/// to emit as `int64_t f(int64_t)` -- a g++ redefinition. A function whose
/// name another module also declares is emitted as `<module>__<name>`
/// unless it belongs to the LAST module (the program's main module keeps
/// its spelling). Call sites resolve through the Id-keyed VarNames map, so
/// the rename is total by construction; nothing emits a function by its
/// string name. Shared by both multi-module assembly sites.
///
/// Since module namespacing (Lowering.qualifyModuleNames) every non-main
/// member of a LOWERED program is already `<module>__<name>`, so this finds
/// no collision there and is a no-op; it stays as the backstop for an
/// IRProgram assembled some other way.
let private disambiguateModuleFunctions (modules: IRModule list) : IRModule list =
    let nameCounts =
        modules
        |> List.collect (fun m -> m.Functions |> List.map _.Name)
        |> List.countBy id
        |> Map.ofList
    let lastIdx = modules.Length - 1
    modules |> List.mapi (fun i m ->
        if i = lastIdx then m
        else
            let prefix = (if m.Name = "" then $"m{i}" else m.Name).Replace('.', '_')
            { m with
                Functions =
                    m.Functions |> List.map (fun f ->
                        match Map.tryFind f.Name nameCounts with
                        | Some n when n > 1 -> { f with Name = $"{prefix}__{f.Name}" }
                        | _ -> f) })

/// Provider-driven #include lines for a module: the union of each involved
/// provider's declared includes (registry-dispatched over the module's
/// reads and writes), plus linearized_storage.hpp when any provider-read or
/// -written array is packed (SymIdx/AntisymIdx) -- the unlinearize copy in
/// packed readers is index-type-driven, not provider-specific. Deduplicated,
/// provider order sorted for deterministic emission.
let providerIncludes (modul: IRModule) : string list =
    let readSpecs = modul.ProviderReads |> Map.toList |> List.map snd
    let writeSpecs = modul.ProviderWrites |> Map.toList |> List.map snd
    let providers =
        (readSpecs |> List.map (_.Provider))
        @ (writeSpecs |> List.map (_.Provider))
        |> List.distinct |> List.sort
    let fromProviders =
        providers |> List.collect (fun p ->
            match Blade.ProviderRegistry.tryFind p with
            | Some spec -> spec.Includes ()
            | None -> [])
    let isPackedArr (at: IRArrayType) =
        at.IndexTypes |> List.exists (fun ix -> ix.Symmetry <> SymNone && ix.Rank >= 2)
    let anyPacked =
        (readSpecs |> List.exists (fun s -> isPackedArr s.VarType))
        || (writeSpecs |> List.exists (fun s -> isPackedArr s.SourceType))
    (fromProviders @ (if anyPacked then ["#include \"linearized_storage.hpp\""] else []))
    |> List.distinct

/// THE VECTOR FORMS OF THE MATH FUNCTIONS (rule `vector-math v1`, BLADE_VECTOR_MATH; src/cpp/blade_vecmath.h). A
/// transcendental is the platform libm's value (formalism 2.4), so g++ may not call a vector library of its own choice.
/// blade_vecmath.h holds vector bodies with the scalar functions' bits and declares them as the vector forms of
/// `blade_libm_<fn>`; a loop that g++ vectorizes then calls them, and the text of the loop does not change. The header
/// costs compile time, so it is included for the functions the text calls, one BLADE_VEC_<FN> define each.
let private vectorMathIncludes (lines: string list) : string list =
    let forms =
        vectorMathFunctions |> List.map (fun fn ->
            fn, (if fn = "pow" then [ "blade_arith::fpow("; "blade_arith::fpowf(" ] else [ $"blade_libm::{fn}(" ]))
    let called =
        forms |> List.filter (fun (_, calls) ->
            lines |> List.exists (fun line -> calls |> List.exists (fun (c: string) -> line.Contains c)))
        |> List.map fst
    // Blade's own functions: their header holds the definition itself, so the knob takes only its vector forms away
    let own = Blade.IR.ownMathNames |> List.filter (fun fn -> lines |> List.exists (fun line -> line.Contains $"blade_own::{fn}(" || fn = "pow" && line.Contains "blade_own::fpow"))
    let kept = called |> List.filter (fun fn -> List.contains fn Blade.IR.ownMathNames)
    if not own.IsEmpty then
        recordCodegenDecision "math-functions" (String.concat ", " own) Blade.Effects.Applied
            [ "Blade's own function: the same bits in every lane, on every system and at every place in an array" ]
    if not kept.IsEmpty then
        let why =
            if Blade.Toolchain.fpReproEnabled () then "a repro build takes the platform libm's value"
            elif Blade.Toolchain.platformMath () then "BLADE_MATH=libm"
            else "a call in a `where repro` function, or over a complex number, takes the platform library's value"
        recordCodegenDecision "math-functions" (String.concat ", " kept) (Blade.Effects.Declined why) []
    let ownLines =
        if own.IsEmpty then [] else
        (if Blade.OptimizeGates.vectorMathEnabled () then [] else [ "#define BLADE_MATH_SCALAR_ONLY" ])
        @ (own |> List.map (fun fn -> $"#define BLADE_MATH_{fn.ToUpperInvariant ()}")) @ [ "#include \"blade_math.h\"" ]
    let names = String.concat ", " called
    let vectorLines =
        if called.IsEmpty then []
        elif not (Blade.OptimizeGates.vectorMathEnabled ()) then
            recordCodegenDecision "vector-math" names (Blade.Effects.Declined "disabled by BLADE_VECTOR_MATH")
                [ "every call is the scalar libm's" ]
            []
        else
            recordCodegenDecision "vector-math" names Blade.Effects.Applied
                [ "a loop that g++ vectorizes calls the four-cell or eight-cell form, with the scalar libm's bits (x86-64 glibc, AVX2 and FMA; elsewhere the calls stay scalar)" ]
            (called |> List.map (fun fn -> $"#define BLADE_VEC_{fn.ToUpperInvariant ()}")) @ [ "#include \"blade_vecmath.h\"" ]
    ownLines @ vectorLines

/// Assemble ONE (possibly merged) module into a translation unit. Every
/// per-program emission cell was reset by the caller,
/// genSelfContainedProgramFromIR (`beginProgramAssembly`): the collectors
/// genModule* fills (CUDA kernel defs read afterwards by getCudaFileContent,
/// namespace-scope symm decls, S0 module-global promotions, forced-deferred
/// ids read by genPrintStatements, the include flags read below) start empty,
/// and the deterministic-deallocation facts are reinstalled by genModule /
/// genModuleSplit (they need the callables table first).
/// `library`: the export request and the entry module's functions (`blade build-lib`), None for a program.
let private genSelfContainedProgram (library: (LibraryRequest * Set<IRId>) option) (planSpool: IRModule -> Blade.OptimizePrivateSpool.Plan option) (modul: IRModule) (testName: string) : string =
    let declared = library |> Option.map (fun (request, entryFunctions) -> Blade.CodeGenLibrary.keepDeclaredSignatures request entryFunctions modul) |> Option.defaultValue Set.empty
    let builder = IRBuilder()
    // Codegen-synthesized ids (sequence children, __s1 stages, __ret temps)
    // must not collide with typecheck/lowering ids arriving in the module --
    // a reused id re-registers the original variable's name in VarNames.
    // 2^30 is far above any real program's id count, and the module's own ids are asked all
    // the same (gap G1383): genModuleCore starts above the highest of them.
    builder.EnsureAtLeast(0x40000000)
    // The program's C++ name table (gap G252, CodeGenState.installCppNameTable):
    // colliding / reserved spellings move -- callables at IR level (so `modul`
    // is rebound), bindings through the raw-keyed rename table -- and the
    // emitter's minted names avoid the program's own spellings.
    let modul = installCppNameTable modul
    // Planned on the module that is emitted: the plan holds its objects by
    // identity, and a moved parameter above makes a new module.
    let spool = planSpool modul

    let includes =
        // Provider reads/writes emit provider-specific runtime calls (nc_*,
        // fstream chunk I/O, ...) needing their own headers. Added only when
        // the module actually has provider I/O, so non-provider programs gain
        // no extra dependency (registry-dispatched per provider).
        genIncludesExternal () @ providerIncludes modul
        @ (if spool.IsSome then ["#include \"blade_private_spool.hpp\"";"#include <memory>"] else [])
    // MPI scaffolding: only when the emit gate is on AND the module has an
    // mpi kernel (a PURE predicate -- includes are computed before genModule
    // runs, so an emission-time cell would not work here). Adds
    // <mpi.h> and the namespace-scope rank/size globals (loop nests are also
    // emitted inside top-level function bodies, so main() locals can't work).
    // Defaults 0/1 keep any pre-Init execution serially correct.
    let mpiOn = mpiEmitModeEnabled () && moduleUsesMpi modul
    setMpiProgramOn mpiOn
    let includes = if mpiOn then includes @ ["#include <mpi.h>"; "#include \"linearized_storage.hpp\""] else includes
    let mpiDecls =
        if mpiOn then
            [ "static int __blade_mpi_rank = 0;"
              "static int __blade_mpi_size = 1;" ]
        else []
    let typeDefs = genTypeDefs modul

    // Split-timing mode emits two clock checkpoints (input allocation vs
    // compute) via genModuleSplit + genMainWrapperSplit; default mode emits the
    // single whole-body clock. Both share the same CUDA-proto / symm-decl
    // preamble, computed after generation (genModule* populates the cells).
    // Print code is assembled AFTER body generation: genPrintStatements reads
    // the forced-deferred collector genModule* populates.
    let splitTiming = splitTimingModeEnabled ()
    let emitted =
        if splitTiming then genModuleSplitCore true spool modul builder
        else genModuleCore true spool modul builder
    let printCode = genPrintStatements modul
    // Everything the unit writes outside the module's own items is a root: the
    // main wrappers, the includes and the run record name no callable of it.
    let settled =
        settleCallables
            (typeDefs @ (symmDeclsCell ()).Value @ (moduleGlobalDeclsCell ()).Value @ printCode)
            (cudaKernelDefsCell ()).Value emitted
    let funcDefs = fileScopeLines settled
    let mainBody =
        let indented (items: EmittedItem list) = itemLines items |> List.map (fun s -> "    " + s)
        let wrapper = (mpiOn, mpiOn && moduleHybridMpiOmp modul, moduleUsesNetcdf modul)
        if splitTiming then genMainWrapperSplit wrapper testName (indented settled.Setup) (indented settled.Compute) printCode
        else genMainWrapper wrapper testName (indented settled.Compute) printCode
    // blade_linalg.hpp include only when a linalg route (gram / matmul) was
    // actually emitted this assembly (collector fills during genModule*;
    // Build.fs keys -DBLADE_HAS_BLAS + the -I/link flags off this include
    // line). Appended post-body like the CUDA prototypes below.
    let includes = if (linalgUsedCell ()).Value then includes @ ["#include \"blade_linalg.hpp\""] else includes
    // blade_tilecache.hpp only when a tiled binding was emitted (revision
    // reuse, docs/plans/structural/04); Build.fs keys -DBLADE_TOOLCHAIN_ID
    // off this include line.
    let includes = if (tilesUsedCell ()).Value then includes @ ["#include \"blade_tilecache.hpp\""] else includes
    // blade_packed_gemm.hpp only when the native matmul arm called it.
    let includes = if (packedGemmUsedCell ()).Value then includes @ ["#include \"blade_packed_gemm.hpp\""] else includes
    // A band plan is licensed; ordinary front rings keep identical includes.
    let includes =
        if not (Blade.OptimizePlans.plans ()).FrontBands.IsEmpty then
            includes @ ["#include \"blade_band_pipeline.hpp\""]
        else includes
    // blade_fold_lanes.hpp only when a fold took the explicit K-lane vector
    // form or the Path B partition called blade_fold::chunk_lo.
    let includes = if (foldLanesUsedCell ()).Value then includes @ ["#include \"blade_fold_lanes.hpp\""] else includes
    let includes = if (denseUsedCell ()).Value then includes @ ["#include \"blade_dense.hpp\""] else includes
    let includes = if (fftUsedCell ()).Value then includes @ ["#include \"blade_fft.hpp\""] else includes
    // blade_orbit_scatter.hpp only when a fold took the ordered orbit scatter.
    let includes = if (orbitScatterUsedCell ()).Value then includes @ ["#include \"blade_orbit_scatter.hpp\""] else includes
    // blade_member.h and one zero-initialized file-scope structure per
    // membership-hoist plan (Optimize.planMembershipHoist): declared for EVERY
    // plan of the program, built or not -- a probe tests `kind` first, so an
    // unbuilt structure is the as-written scan, never a dangling read.
    let memberPlans = Blade.Optimize.MemberHoistTable.all ()
    if not memberPlans.IsEmpty then (memberUsedCell ()).Value <- true
    let includes = if (memberUsedCell ()).Value then includes @ ["#include \"blade_member.h\""] else includes
    // blade_external_sort.hpp (and through it the private spool protocol) only
    // when a sort site emitted the grant-bound external form (ST14).
    let includes =
        if (externalSortUsedCell ()).Value then
            includes @ ["#include \"blade_external_sort.hpp\""]
        else includes
    let memberDecls =
        memberPlans |> List.map (fun p ->
            $"static blade_member_i64 {memberHoistGlobalName p.HostId p.SetId}; // member-hoist v1: the search structure over `{p.SetName}` for `{p.HostName}` (all-zero = BLADE_MEMBER_NONE, not built)")
    // blade_linalg_cuda.hpp: the DEVICE half of the same collect-then-append
    // shape, its OWN cell and its own build consequence -- Build.fs
    // sniffs THIS line to write the companion `.cu`, build it with nvcc and
    // link it in. A third cell rather than a shared one because under
    // `resolveNodeRoute`'s fallback chain one program can legitimately reach
    // both backends (a device matmul beside a host dot), and each dependency
    // surface must be advertised on its own.
    let includes = if (cudaLinalgUsedCell ()).Value then includes @ ["#include \"blade_linalg_cuda.hpp\""] else includes
    // blade_lapack.hpp: the same collect-then-append shape, its OWN cell and
    // its own define (-DBLADE_HAS_LAPACK). Separate from the line above so a
    // gram/matmul program never advertises a LAPACK dependency and an eigh
    // program never advertises a BLAS one.
    let includes = if (lapackUsedCell ()).Value then includes @ ["#include \"blade_lapack.hpp\""] else includes
    // <omp.h> only when a comm-licensed parallel fold emitted omp_* runtime
    // calls this assembly. Same collect-then-append shape as linalg; `#pragma
    // omp` alone needs no header, so every other program keeps its includes.
    let includes =
        if (ompApiUsedCell ()).Value
           && not (includes |> List.exists (fun (s: string) -> s.StartsWith "#include <omp.h>"))
        then includes @ ["#include <omp.h>  // comm-licensed parallel fold (omp_get_max_threads)"] else includes

    // extern "C" launch-wrapper prototypes for any CUDA kernels emitted: the
    // .cpp calls them across the linkage boundary (bodies live in the .cu).
    let cudaProtos =
        (cudaKernelDefsCell ()).Value
        |> List.filter (fun line -> line.StartsWith("extern \"C\"") && line.Contains("void __launch_"))
        |> List.map (fun sigLine ->
            // The hybrid (mpi+cuda) wrappers are dllexport'd in the .cu;
            // the host proto imports plainly (MinGW links the DLL exports).
            let trimmed = sigLine.Replace("__declspec(dllexport) ", "").TrimEnd()
            (if trimmed.EndsWith("{") then trimmed.Substring(0, trimmed.Length - 1).TrimEnd() else trimmed) + ";")
    let dllBinds = dllPanicBindLines (cudaKernelDefsCell ()).Value (cudaLinalgUsedCell ()).Value

    // Namespace-scope symm arrays hoisted out of main() (MSVC constant-address
    // requirement -- see hoistSymmDecl).
    let symmDecls = (symmDeclsCell ()).Value
    // S0: module-level bindings promoted to namespace scope (declaration only).
    let moduleGlobalDecls = (moduleGlobalDeclsCell ()).Value

    match library with
    | Some (request, entryFunctions) ->
        // A library: the file-scope functions, their failures caught in the workers, and the entry points. No `main`,
        // no run record, and no module-level code unless an export reads a module value.
        if mpiOn then Blade.Failure.unsupported "a library build does not support MPI kernels (--mpi)"
        if not cudaProtos.IsEmpty then Blade.Failure.unsupported "a library build does not support CUDA kernels (--cuda)"
        let problem = Blade.CodeGenLibrary.moduleProblem modul (tilesUsedCell ()).Value (itemLines emitted.Setup @ itemLines emitted.Compute)
        let (exports, skipped) = Blade.CodeGenLibrary.planExports request entryFunctions declared problem modul
        (libraryManifestCell ()).Value <- Blade.CodeGenLibrary.manifest exports skipped
        let entries = Blade.CodeGenLibrary.entryPoints exports
        if exports |> List.exists (fun e -> not e.ModuleValues.IsEmpty) then
            // The module's statements run before the first call. A function that reads one of their values is a closure
            // among them, and its entry point calls the copy `moduleInit` puts at namespace scope.
            let closures =
                exports |> List.choose (fun e ->
                    let name = sanitizeCppName e.Function.Name
                    emitted.Setup @ emitted.Compute
                    |> List.tryFind (fun it -> it.Callable = Some name)
                    |> Option.map (fun it ->
                        let head = it.Lines |> List.find (fun l -> l.TrimStart().StartsWith "std::function<")
                        (name, head.Substring(0, head.IndexOf($" {name} = [", System.StringComparison.Ordinal)).Trim())))
            let kept = settleCallables (typeDefs @ symmDecls @ moduleGlobalDecls @ entries @ (closures |> List.map (fun (name, _) -> name + "("))) [] emitted
            let init = Blade.CodeGenLibrary.moduleInit closures (itemLines kept.Setup @ itemLines kept.Compute)
            let includes = includes @ vectorMathIncludes (fileScopeLines kept @ init @ moduleGlobalDecls)
            let bodies = Blade.CodeGenLibrary.captureWorkerFailures ((String.concat "\n" (fileScopeLines kept @ init)).Replace("std::cerr", "blade_lib::detail()"))
            ("#include \"blade_library.hpp\"" :: includes @ [ "#include \"blade_library_entry.hpp\"" ] @ typeDefs @ [""] @ symmDecls @ moduleGlobalDecls @ memberDecls
             @ [""; bodies] @ entries) |> String.concat "\n" |> Blade.CodeGenLibrary.silenced
        else
        // The entry points are the roots: what they do not reach is left out, the module's own statements included.
        let kept = settleCallables (typeDefs @ symmDecls @ moduleGlobalDecls @ entries) [] { emitted with Setup = []; Compute = [] }
        // What the program form prints before a panic becomes part of the failure's message (blade_library.hpp, `detail`).
        let includes = includes @ vectorMathIncludes (fileScopeLines kept @ moduleGlobalDecls)
        let bodies = Blade.CodeGenLibrary.captureWorkerFailures ((String.concat "\n" (fileScopeLines kept)).Replace("std::cerr", "blade_lib::detail()"))
        ("#include \"blade_library.hpp\"" :: includes @ [ "#include \"blade_library_entry.hpp\"" ] @ typeDefs @ [""] @ symmDecls @ moduleGlobalDecls @ memberDecls
         @ [""; bodies] @ entries) |> String.concat "\n"
    | None ->
    // blade_vecmath.h: vector forms of the libm calls the program's text holds.
    let includes =
        includes @ vectorMathIncludes (funcDefs @ mainBody @ moduleGlobalDecls)

    // (the record reads the text as emitted, a function left out included)
    let rrLines = runRecordLines modul testName mpiOn (fileScopeLines emitted @ itemLines emitted.Setup @ itemLines emitted.Compute @ printCode)
    (includes @ typeDefs @ [""] @ mpiDecls @ rrLines @ symmDecls @ moduleGlobalDecls @ memberDecls @ [""] @ cudaProtos @ dllBinds @ [""] @ funcDefs @ mainBody) |> String.concat "\n"

/// Begin a program assembly: a FRESH emission state for the current flow (CodeGenState.newCppEmission,
/// every per-compilation cell of this lane: warnings and refusal channels -- back-end holes from a previous
/// assembly must not be attributed to this one; the driver drains them, but a caller that never drains, the
/// test harness, would otherwise accumulate across tests -- the decl collectors, the include flags, the
/// deallocation facts, the alloc scope stack), installed, never cleared in place: the one found may be a
/// parent flow's, shared with every sibling pipeline. The two resets after it are other phases' cells.
let beginProgramAssembly () : unit =
    beginEmission ()
    Blade.Diagnostics.EmitterWarnings.reset ()
    Blade.LinAlgPatterns.resetReproScope ()

/// DENSE ARRAYS WITHOUT A ROW TABLE (decision G1285, BLADE_FLAT_ROWS=1): one answer for
/// the program, before its first line, and what the plan says of it. A program with
/// device or rank-parallel kernels keeps its tables: that text was never compiled
/// without them (no CUDA here, and the MPI gather is not read for it).
let private decideFlatRows (library: bool) (program: IRProgram) (testName: string) : unit =
    if Blade.OptimizeGates.flatRowsEnabled () then
        let uses (test: IRCallable -> bool) = program.Modules |> List.exists (fun m -> m.Functions |> List.exists test)
        let declined =
            if library then Some "the build is a library, whose entry points hand over arrays with tables"
            elif cudaEmitModeEnabled () then Some "the build is for a device, whose text needs the tables"
            elif mpiEmitModeEnabled () then Some "the build is for several ranks, whose text needs the tables"
            elif uses _.IsCudaKernel then Some "the program has kernels for a device, whose text needs the tables"
            elif uses _.IsMpiParallel then Some "the program has kernels split across ranks, whose text needs the tables"
            else None
        (emission ()).Unit.FlatRowsDeclined.Value <- declined
        recordCodegenDecision "flat-rows" testName
            (match declined with Some why -> Blade.Effects.Declined why | None -> Blade.Effects.Applied)
            (if declined.IsSome then []
             else [ "every dense array of rank 2 and more is one block of cells: a row is an address computed from the lengths, and no table of pointers is built or read" ])

/// Generate a self-contained C++ program from an IR program: THE program
/// assembler (CLI, REPL, notebook and every test lane go through here).
let private genSelfContainedProgramFromIRWithOptionsUnguarded (options: ProgramEmissionOptions) (program: IRProgram) (testName: string) : string * string list =
    beginProgramAssembly ()
    (libraryBuildCell ()).Value <- options.Library.IsSome
    decideFlatRows options.Library.IsSome program testName
    // the totality reading's storage facts, from every module (deferredBinderIsTotal)
    installTopLevelStored program.Modules
    installTextIndexAliases program.Modules
    // The external stable sort's grant (round 4 wave 4 D1, ST14, rule
    // `external-sort v1`): the SAME explicit BLADE_PRIVATE_SPOOL policy, its
    // own site admission (CodeGenBinding.genSortBinding). A sort is exact in
    // every build, so no FP requirement; split timing and --mpi decline as for
    // the statistic spool (N ranks would share one grant).
    (match options.PrivateSpool with
     | Some policy when not (splitTimingModeEnabled ()) && not (mpiEmitModeEnabled ()) ->
         Blade.CodeGenPrivateSpool.validatePolicy policy
         (externalSortGrantCell ()).Value <- Some policy
     | _ -> ())
    let planSpool (program: IRProgram) =
        match options.PrivateSpool with
        | None -> None
        | Some policy ->
            Blade.CodeGenPrivateSpool.validatePolicy policy
            if splitTimingModeEnabled () then
                Blade.CodeGenPrivateSpool.record testName (Blade.Effects.Declined "split timing placement is not admitted") []
                None
            elif mpiEmitModeEnabled () then
                // `--mpi N` launches N copies of a non-MPI program: N spools
                // under one root with N times the grant. Not admitted.
                Blade.CodeGenPrivateSpool.record testName (Blade.Effects.Declined "MPI emit mode (--mpi) is not admitted: every rank would spool under the one grant") []
                None
            elif not (Blade.CodeGenPrivateSpool.fpSupported ()) then
                Blade.CodeGenPrivateSpool.record testName (Blade.Effects.Declined "requires reproducible serial folds and explicit BLADE_FP_CONTRACT=off") []
                None
            else
                match Blade.OptimizePrivateSpool.tryPlan policy (printSelection ()) program with
                | Error why ->
                    Blade.CodeGenPrivateSpool.record testName (Blade.Effects.Declined why) []
                    None
                | Ok plan ->
                // THE SELECTION (round 4 wave 3, E2): the certificate holds;
                // resolve the block (0 = the source chunk edge), then retain
                // when the resident intermediate fits the resident allowance,
                // else spool. Replay is a recorded candidate, never proved.
                match Blade.ZarrProvider.CppZarr.rank1TerminalChunk plan.SourceSpec with
                | Error why ->
                    Blade.CodeGenPrivateSpool.record plan.Producer.Name (Blade.Effects.Declined why) []
                    None
                | Ok (chunk, _) when chunk <= 0L || chunk > 1048576L ->
                    Blade.CodeGenPrivateSpool.record plan.Producer.Name
                        (Blade.Effects.Declined $"the source chunk edge {chunk} is outside the spool block range 1..1048576") []
                    None
                | Ok (chunk, _) ->
                let plan =
                    if policy.BlockCells = 0UL then { plan with Policy = { policy with BlockCells = uint64 chunk } }
                    else plan
                let evidence = Blade.CodeGenPrivateSpool.selectionEvidence plan chunk
                if plan.Policy.ResidentBytes > 0UL && 8UL * uint64 plan.Cells <= plan.Policy.ResidentBytes then
                    Blade.CodeGenPrivateSpool.record plan.Producer.Name
                        (Blade.Effects.Declined $"retain: the resident intermediate p ({8UL * uint64 plan.Cells} bytes) is within the resident allowance ({plan.Policy.ResidentBytes} bytes); the resident two-pass route runs") evidence
                    None
                else Some plan
    let cell = exprWarningsCell ()
    let libraryOf (entry: IRModule) = options.Library |> Option.map (fun request -> (request, entry.Functions |> List.map _.Id |> Set.ofList))
    let code =
        match program.Modules with
        | [] -> "// Empty program\nint main() { return 0; }\n"
        | [modul] -> genSelfContainedProgram (libraryOf modul) (fun m -> planSpool { program with Modules = [ m ] }) modul testName
        | modules ->
            planSpool program |> ignore // records why a program of several modules has none
            // Multi-module: merge all modules into one for code generation
            // Functions and bindings from earlier modules come first
            let modules = disambiguateModuleFunctions modules
            let merged = {
                Name = "merged"
                Types = modules |> List.collect (_.Types)
                Functions = modules |> List.collect (_.Functions)
                Bindings = modules |> List.collect (_.Bindings)
                StaticFunctionUsage = modules |> List.fold (fun acc m -> 
                    Map.fold (fun a k v -> Map.add k v a) acc m.StaticFunctionUsage) Map.empty
                ProviderReads = modules |> List.fold (fun acc m -> Map.fold (fun a k v -> Map.add k v a) acc m.ProviderReads) Map.empty
                ProviderWrites = modules |> List.fold (fun acc m -> Map.fold (fun a k v -> Map.add k v a) acc m.ProviderWrites) Map.empty
                RandomInits = modules |> List.fold (fun acc m -> Map.fold (fun a k v -> Map.add k v a) acc m.RandomInits) Map.empty
                CompoundInits = modules |> List.fold (fun acc m -> Map.fold (fun a k v -> Map.add k v a) acc m.CompoundInits) Map.empty
                SparseInits = modules |> List.fold (fun acc m -> Map.fold (fun a k v -> Map.add k v a) acc m.SparseInits) Map.empty
                MutableArrayLets = modules |> List.fold (fun acc m -> Set.union acc m.MutableArrayLets) Set.empty
                LetMutBinders = modules |> List.fold (fun acc m -> Set.union acc m.LetMutBinders) Set.empty
                // Ids are module-global (one builder), so the
                // union preserves every copy's origin key.
                DerivedFuncOrigins = modules |> List.fold (fun acc m -> Map.fold (fun a k v -> Map.add k v a) acc m.DerivedFuncOrigins) Map.empty
                FunctionAliasNames = modules |> List.fold (fun acc m -> Set.union acc m.FunctionAliasNames) Set.empty
                StaticTables = modules |> List.map _.StaticTables |> Set.unionMany
            }
            genSelfContainedProgram (libraryOf (List.last modules)) (fun _ -> None) merged testName
    // Expression-position refusals become real `#error` directives. They are
    // appended to the END of the translation unit rather than spliced at the
    // refusal site because the refusal site is an EXPRESSION and a preprocessor
    // directive cannot live inside one. Position does not matter for the
    // diagnostic: `#error` fires during preprocessing, before the bare
    // BLADE_CODEGEN_ERROR_ identifier is ever looked up, so this message -- not
    // g++'s "not declared in this scope" -- is what the user and the corpus
    // runner's REJECT-AT: codegen verdict see. A program with no expression
    // refusal appends nothing, so no currently-compiling program is affected.
    // A `.stream` binding rendered as a value: refused only if its sentinel
    // reached the unit (CodeGenState, "STREAMED VALUES NEVER REACH C++").
    let code = settleStreamedValueLeaks code
    let sentinels = (exprSentinelsCell ()).Value
    let code =
        if List.isEmpty sentinels then code
        else
            let directives =
                sentinels
                |> List.map (fun m -> sprintf "#error \"Blade codegen: %s\"" (m.Replace("\"", "'")))
            code + "\n" + (directives |> String.concat "\n") + "\n"
    // Wave 3 (E-G5): a threaded-step entry no time-loop emitter DECIDED (the
    // recursion reached an emitter without the hook -- an expression-position
    // loop, a cloned owner): its `where omp` request was inlined away with
    // the step's map, so the census is printed here, never nowhere.
    let code =
        match Blade.Optimize.RecStepTable.undecided () with
        | [] -> code
        | lost ->
            let lines =
                lost |> List.map (fun e ->
                    let why = $"rec-step-parallel: the planned time loop of `{e.Subject}` never reached the C++ time-loop emitter (the `where omp` request of `{e.KernelName}` was fused into the step and the recursion's steps run serially)"
                    "// " + Blade.CodeGenState.ompSuppressedPhrase why)
            code + "\n" + (lines |> String.concat "\n") + "\n"
    (code, cell.Value)

/// The C++ back end's entry, ONE COMPILE UNIT (TAILCALLS-OFF, StackGuard.compileUnit): a BL7006 raised out of the
/// generator, or swallowed by a catch-all inside it, is raised to the caller (every caller already turns
/// BladeDiagnosticException into its own coded failure) instead of returning C++ built on an unproven fact.
let genSelfContainedProgramFromIRWithOptions (options: ProgramEmissionOptions) (program: IRProgram) (testName: string) : string * string list =
    Blade.StackGuard.compileUnit (fun () ->
        // a span-less BL7006 from a whole-program pre-pass: at the deepest declaration (the per-declaration loop
        // in genModuleCore names its own)
        Blade.StackGuard.atWith (fun () -> Blade.IR.deepestDeclarationSpan program.Modules) (fun () ->
            Blade.IR.scopedAnalysisContext (fun () -> genSelfContainedProgramFromIRWithOptionsUnguarded options program testName)))
        (fun d -> raise (Blade.Diagnostics.BladeDiagnosticException d))

/// Existing callers never acquire disk authority. The explicit options entry
/// deliberately binds its validated policy to the generated artifact; optional
/// resident fallback does not implement an enforced global workspace limit.
let genSelfContainedProgramFromIR (program: IRProgram) (testName: string) : string * string list =
    genSelfContainedProgramFromIRWithOptions defaultProgramEmissionOptions program testName
