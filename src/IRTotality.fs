// The CLOSED purity/totality whitelist over IR bodies, lane-neutral: the ONE
// predicate both the C++ emitters (G35 row slots, G7 threaded joins:
// CodeGenBinding) and the optimizer (the sibling-fold pass's threaded-join
// admission: Optimize) apply, so a pre-codegen decision cannot admit a body the
// emitter later refuses. Parameterized by the callable resolver and the
// deferred-computation lookup each side owns.
module Blade.IRTotality

open Blade.Types
open Blade.IR

// THE ADMISSION is a CLOSED whitelist, because a team evaluates cells
// concurrently: `blade_rt::panic` is first-arriving-thread-wins
// (blade_runtime.hpp), so a body that can panic would report a racy failing
// coordinate, and a body that writes anything would race outright. Admitted:
// literals; level coordinates; immutable scalar and array reads; float
// `+ - * /` (IEEE, total) and integer `+ - *` (wrapping, total, formalism
// section 2.4); comparisons and `&&`/`||`; negation; libm intrinsics other
// than lgamma/digamma; `atan2`/`log_base`; casts other than float -> int;
// `if`, `let`, fma; subscripts PROVEN in range (every coordinate a level
// coordinate of exactly the subscripted index type -- a compact pool's group
// or a dense dimension); nested folds over `range<I>` sweeps of static extent;
// calls of resolved callables whose bodies pass the same whitelist. Anything
// else -- integer `/` `%`, a possibly negative integer `^`, a float -> int
// cast, lgamma/digamma, an unproven subscript, a write, an unresolved call,
// any array-level form -- declines with its name.

/// `x / n` and `x % n` by an integer literal n other than 0 and -1 cannot fail (BL8013
/// is the zero divisor, and only -1 overflows). The whitelist refuses every integer
/// division all the same, and its tests pin that. A pass that asks "can this
/// cell fail?" only to MOVE the cell may audit this copy instead, in which such
/// a division stands as a product of the same operands and type.
let literalDivisorsAsProducts (e: IRExpr) : IRExpr =
    e |> mapIRExpr (function
        | IRBinOp (mode, (IRDiv | IRMod), a, (IRLit (IRLitInt n) as d), loc) when n <> 0L && n <> -1L -> IRBinOp (mode, IRMul, a, d, loc)
        | other -> other)
/// `resolve` for such an audit: every callable it finds, with those divisions replaced.
let resolveLiteralDivisors (resolve: IRExpr -> IRCallable option) (k: IRExpr) : IRCallable option =
    resolve k |> Option.map (fun c -> { c with Body = literalDivisorsAsProducts c.Body })

/// Literal integer arithmetic (the narrow evaluator IRPrint.tryEvalIntIR
/// implements; repeated here because this module compiles before IRPrint).
// WALKER: whitelist -- literal integer arithmetic; default None = "not static", safe because sameIndex then answers false (subscript unproven -> Error) and rangeIx None (inner fold declined)
let rec evalInt (expr: IRExpr) : int64 option =
    match expr with
    | IRLit (IRLitInt n) -> Some n
    | IRBinOp (_, op, l, r, _) ->
        match evalInt l, evalInt r with
        | Some lv, Some rv ->
            match op with
            | IRAdd -> Some (lv + rv)
            | IRSub -> Some (lv - rv)
            | IRMul -> Some (lv * rv)
            | IRDiv when rv <> 0L -> Some (lv / rv)
            | IRMod when rv <> 0L -> Some (lv % rv)
            | _ -> None
        | _ -> None
    | IRUnaryOp (IRNeg, e) -> evalInt e |> Option.map (fun n -> -n)
    | _ -> None

/// The element type of a scalar (possibly index-tagged) IR type.
let rec scalarElem (t: IRType) : ElemType option =
    match t with
    | IRTScalar et -> Some et
    | IRTIdxTagged (inner, _) -> scalarElem inner
    | IRTUnitAnnotated (inner, _) -> scalarElem inner
    | _ -> None

let isFloat (et: ElemType) = (et = ETFloat64 || et = ETFloat32)
let isInt (et: ElemType) = (et = ETInt64 || et = ETInt32 || et = ETNat32 || et = ETNat64)
let isReal (et: ElemType) = isFloat et || isInt et

/// The unary math intrinsics audited TOTAL on real operands (libm in every
/// lane: a NaN or an infinity, never a panic). lgamma / digamma are refused
/// before this set is consulted; a name not listed declines.
let totalMath : Set<string> =
    Set.ofList [ "exp"; "log"; "log10"; "sqrt"; "sin"; "cos"; "tan"; "sinh"; "cosh"; "tanh"
                 "asin"; "acos"; "atan"; "floor"; "ceil"; "round"; "trunc"; "sign"; "abs"
                 "erf"; "log2"; "log1p"; "expm1" ]

/// Two index records name the same index space: equal tags (or the same
/// anonymous record) and the same static extent.
let sameIndex (a: IRIndexType) (b: IRIndexType) : bool =
    let tagsAgree =
        match a.Tag, b.Tag with
        | Some x, Some y -> x = y
        | None, None -> a.Id = b.Id
        | _ -> false
    tagsAgree
    && (match evalInt a.Extent, evalInt b.Extent with
        | Some x, Some y -> x = y
        | _ -> false)

/// One plain `range<I>` operand of static extent: its index record.
let rangeIx (arr: IRExpr) : IRIndexType option =
    match arr with
    | IRRange ([ ix ], None) when ix.Rank = 1 && ix.Symmetry = SymNone && ix.IxKind = IxKPlain
                                  && (evalInt ix.Extent).IsSome -> Some ix
    | _ -> None

/// Saturating add/mul for the work count (a gate, never an exact census).
let private sat (x: int64) = if x < 0L || x > (System.Int64.MaxValue / 4L) then System.Int64.MaxValue / 4L else x
let addSat (a: int64) (b: int64) = sat (a + b)
let mulSat (a: int64) (b: int64) =
    if a = 0L || b = 0L then 0L
    elif a > (System.Int64.MaxValue / 4L) / b then System.Int64.MaxValue / 4L
    else sat (a * b)

/// WHAT A MODULE-LEVEL MAP ADDS TO THE WHITELIST (gap G415). The private memo
/// asks whether the whole fill of a TOP-LEVEL map can fail, and there three more
/// facts are proofs, which no other caller may assume:
///  - the static extent of a top-level array's type is the array's WHERE ITS OWN
///    STATEMENT BUILDS THAT MANY CELLS (`Built`, the caller's proof). The type
///    alone proves nothing: `let s: Array<Float64 like Idx<4>> = unique(x)` is
///    accepted and may hold two cells (gap G1059), and monomorphization copies one
///    argument's extent onto another parameter;
///  - so a level of static extent n is in range of an ANONYMOUS plain slot of
///    static extent >= n (`let x = [1.0, 2.0]`), whose tag proves nothing;
///  - and an array-level form over rows of equal static extents (`prodsum`,
///    elementwise arithmetic) has no lengths to disagree.
/// An array whose length only the run knows (one read from a file, one a call
/// returned) has no such number, but its length is still ONE length: the array is
/// evaluated at its statement and its name never bound again (`Root`, the caller's
/// proof: the array the length comes from). So two rows of one array agree, and a
/// range up to `extents(xs)` stays inside `xs` (`LengthName`: the axis a scalar
/// name holds the length of).
/// The rows a callable's parameters hold are known from the arrays the map is
/// applied to (`Rows`: parameter -> length), never from the parameters' types.
/// The other callers use the audit to admit a body into a loop of their own (a
/// team, a fused nest) and rely on array-level forms being refused: they pass
/// None.
type ModuleMapFacts =
    { Rows: Map<IRId, RowLength>
      Built: IRId -> bool
      Root: IRId -> IRId option
      LengthName: IRId -> (IRId * int) option }

/// The proved length of a row: a number, or that of the axis (counted from 0) of a top-level array.
and RowLength =
    | Cells of int64
    | AxisOf of array: IRId * axis: int

let private plainSlot (ix: IRIndexType) = ix.Rank = 1 && ix.Symmetry = SymNone && ix.IxKind = IxKPlain

/// A level of the plain, zero-based range `lix` is in range of the plain slot
/// `ix`, one of the two being anonymous (two tags must agree: sameIndex).
let private anonymousSlotHolds (ix: IRIndexType) (lix: IRIndexType) : bool =
    let unnamed (x: IRIndexType) = match x.Tag with None | Some "__anon" -> true | _ -> false
    plainSlot ix && plainSlot lix && (unnamed ix || unnamed lix)
    && (match evalInt ix.Extent, evalInt lix.Extent with
        | Some cells, Some levels -> levels >= 0L && levels <= cells
        | _ -> false)

/// One plain, zero-based range operand of any extent: its index record (a module-level map's levels).
let private sweepIx (arr: IRExpr) : IRIndexType option =
    match arr with
    | IRRange ([ ix ], None) when plainSlot ix -> Some ix
    | _ -> None

/// The array axis whose length an extent expression is: `extents(xs)` written in place, or a name bound to it.
// WALKER: whitelist -- the three spellings of one axis's length; default None = "some other length", safe because a level is then not proved in range by it
let rec private axisMeasured (facts: ModuleMapFacts) (e: IRExpr) : (IRId * int) option =
    match e with
    | IRExtent (IRVar (g, _), k) -> facts.Root g |> Option.map (fun r -> (r, k))
    | IRVar (n, _) -> facts.LengthName n
    | IRBinOp (_, IRSub, x, IRLit (IRLitInt 0L), _) -> axisMeasured facts x
    | _ -> None

/// The proved length of the last axis of the top-level array `g` (its type `at`).
let private lastAxisLength (facts: ModuleMapFacts) (g: IRId) (at: IRArrayType) : RowLength option =
    let ix = List.last at.IndexTypes
    if not (plainSlot ix) then None
    elif facts.Built g then evalInt ix.Extent |> Option.map Cells
    elif at.IndexTypes |> List.forall plainSlot then facts.Root g |> Option.map (fun r -> AxisOf (r, at.IndexTypes.Length - 1))
    else None

/// The whitelist walk: Ok (inner fold steps) or Error (first refusal).
/// `resolve` resolves a callable reference; `deferredOf` looks a deferred
/// computation up by id (None: not one this side can see) and `isDeferred`
/// says whether an id IS one. `levels` maps a level coordinate (by VarId, and
/// by parameter name for the positional `IRParam` spelling) to its index
/// record; `bound` are let-bound and callee-parameter scalars; `visiting`
/// guards recursion through calls.
// WALKER: whitelist -- the closed purity/totality whitelist; every default arm is an Error or false = "declined", safe because auditCallable/auditApply callers then refuse
let rec private walkWith (moduleMap: ModuleMapFacts option)
             (resolve: IRExpr -> IRCallable option) (deferredOf: IRId -> IRExpr option) (isDeferred: IRId -> bool)
             (levels: Map<IRId, IRIndexType>) (levelNames: Map<string, IRIndexType>)
             (bound: Set<IRId>) (boundNames: Set<string>) (visiting: Set<IRId>) (e: IRExpr) : Result<int64, string> =
    let walk = walkWith moduleMap
    let go = walk resolve deferredOf isDeferred levels levelNames bound boundNames visiting
    let all (xs: IRExpr list) =
        xs |> List.fold (fun acc x ->
            match acc with
            | Error _ -> acc
            | Ok n -> (match go x with Ok m -> Ok (addSat n m) | Error why -> Error why)) (Ok 0L)
    let levelOf (x: IRExpr) =
        match x with
        | IRVar (id, _) -> Map.tryFind id levels
        | IRParam (nm, _, _) -> Map.tryFind nm levelNames
        | _ -> None
    let elemOf (x: IRExpr) = try scalarElem (typeOf x) with _ -> None
    let isBuilt (g: IRId) = (match moduleMap with Some f -> not (bound.Contains g) && f.Built g | None -> false)
    // A subscript of slot `k` of `g` without the run-time test the front end put around it, `0 <= i && i < extents(g)[k]`
    // (BL8006, where the length is not static): the proof below is that this test holds.
    let withoutTest (g: IRId) (k: int) (x: IRExpr) =
        match x with
        | IRLet (_, IRConstraintCheck (IRBinOp (_, IRAnd, _, IRBinOp (_, IRLt, i, IRExtent (IRVar (h, _), j), _), _), "BL8006", _, _), rest)
            when moduleMap.IsSome && h = g && j = k && (levelOf i).IsSome && levelOf i = levelOf rest -> rest
        | _ -> x
    // a coordinate proved in range of slot `k` of the array `g`
    let inRange (g: IRId) (k: int) (ix: IRIndexType) (x: IRExpr) =
        match levelOf (withoutTest g k x) with
        | Some lix ->
            sameIndex ix lix || (isBuilt g && anonymousSlotHolds ix lix)
            || (match moduleMap with
                | Some f when not (bound.Contains g) && plainSlot ix && plainSlot lix ->
                    (match axisMeasured f lix.Extent, f.Root g with
                     | Some (r, axis), Some root -> r = root && axis = k
                     | _ -> false)
                | _ -> false)
        | None -> false
    let allInRange (g: IRId) (ixs: IRIndexType list) (idxs: IRExpr list) =
        List.zip ixs idxs |> List.indexed |> List.forall (fun (k, (ix, x)) -> inRange g k ix x)
    // cells for the work count (it is not read for a module-level map)
    let cellsOf (len: RowLength) = match len with Cells n -> n | AxisOf _ -> 1L
    // A ROW of proved length (module-level maps only): its cells, its element and
    // the steps of evaluating it. A parameter the map binds to a row, a top-level
    // rank-1 array, a row view of a top-level array at levels proved in range, a
    // map of a total scalar kernel over rows of one length walked together.
    // Any other form is an Error, "not proved": walkWith then refuses the
    // array-level form.
    let rec rowOf (x: IRExpr) : Result<RowLength * ElemType * int64, string> =
        let unproved = Error "the body has array-level arithmetic over an operand whose length is not proved"
        let rowOfArray (f: ModuleMapFacts) (g: IRId) (at: IRArrayType) =
            match (if bound.Contains g then None else lastAxisLength f g at), scalarElem at.ElemType with
            | Some len, Some et when isReal et -> Ok (len, et, 0L)
            | _ -> unproved
        match moduleMap, x with
        | None, _ -> Error "the body has array-level arithmetic (only scalar arithmetic is admitted)"
        | Some f, IRVar (id, ArrayElem at) when f.Rows.ContainsKey id ->
            (match scalarElem at.ElemType with
             | Some et when isReal et -> Ok (f.Rows[id], et, 0L)
             | _ -> unproved)
        | Some f, IRVar (id, ArrayElem at) when not (isDeferred id) && not at.IsVirtual && at.IndexTypes.Length = 1 -> rowOfArray f id at
        | Some f, IndexOfNamed (g, ArrayElem at, idxs, _)
            when not (isDeferred g) && not at.IsVirtual && at.IndexTypes.Length = idxs.Length + 1
                 && allInRange g (List.take idxs.Length at.IndexTypes) idxs -> rowOfArray f g at
        // elementwise arithmetic is by now a map over the rows it walks together
        | Some _, (IRCompute (IRApplyCombinator inf) | IRApplyCombinator inf)
            when not inf.HasReynolds && inf.KernelOutputRank = 0 && inf.KernelInputRanks |> List.forall ((=) 0)
                 && (inf.IsCoIteration || inf.Arrays.Length = 1) ->
            (match resolve inf.Kernel with
             | Some cl when cl.Params.Length = inf.Arrays.Length && not (visiting.Contains cl.Id) ->
                 let rows = inf.Arrays |> List.map rowOf
                 (match rows |> List.tryPick (function Error why -> Some why | Ok _ -> None), scalarElem cl.RetType with
                  | Some why, _ -> Error why
                  | None, Some et when isReal et ->
                      let cells = rows |> List.choose (function Ok (n, _, _) -> Some n | Error _ -> None) |> List.distinct
                      let cb = cl.Params |> List.fold (fun (s: Set<IRId>) p -> s.Add p.VarId) bound
                      let cn = cl.Params |> List.fold (fun (s: Set<string>) p -> s.Add p.Name) boundNames
                      let ln = cl.Params |> List.fold (fun (m: Map<string, IRIndexType>) p -> m.Remove p.Name) levelNames
                      (match cells, walk resolve deferredOf isDeferred levels ln cb cn (visiting.Add cl.Id) cl.Body with
                       | _, Error why -> Error why
                       | [ n ], Ok steps ->
                           let inner = rows |> List.fold (fun acc r -> match r with Ok (_, _, st) -> addSat acc st | Error _ -> acc) 0L
                           Ok (n, et, addSat inner (mulSat (cellsOf n) (max 1L steps)))
                       | _ -> Error "body may panic (rows not proved equal in length: BL8011)")
                  | _ -> unproved)
             | _ -> unproved)
        | _ -> unproved
    // The steps of folding `cells` cells with `kernel`, its parameters plain values, and of the seed.
    let foldSteps (cells: int64) (kernel: IRExpr) (seed: IRExpr option) : Result<int64, string> =
        match resolve kernel with
        | Some foldCl when foldCl.Params.Length = 2 ->
            if visiting.Contains foldCl.Id then Error "the body recurses (a recursive callee is outside the row-slot whitelist)"
            else
            let foldBound = foldCl.Params |> List.fold (fun (s: Set<IRId>) p -> s.Add p.VarId) bound
            let foldNames = foldCl.Params |> List.fold (fun (s: Set<string>) p -> s.Add p.Name) boundNames
            let seedSteps = match seed with Some s -> go s | None -> Ok 0L
            (match walk resolve deferredOf isDeferred levels levelNames foldBound foldNames (visiting.Add foldCl.Id) foldCl.Body, seedSteps with
             | Error why, _ | _, Error why -> Error why
             | Ok k, Ok s -> Ok (addSat (mulSat cells (max 1L k)) s))
        | _ -> Error "an inner fold's kernel is not a resolved two-parameter callable"
    match e with
    | IRLit _ -> Ok 0L
    // (reading a length cannot fail)
    | IRExtent (IRVar _, _) when moduleMap.IsSome -> Ok 0L
    | IRVar (id, _) when levels.ContainsKey id || bound.Contains id -> Ok 0L
    | IRVar (id, _) when isDeferred id -> Error "the body reads a deferred computation (its evaluation is not audited)"
    | IRVar (_, ty) ->
        (match scalarElem ty, ty with
         | Some _, _ -> Ok 0L
         | None, ArrayElem _ -> Ok 0L
         | _ -> Error "the body reads a value that is neither a scalar nor an array")
    | IRParam (nm, _, _) when levelNames.ContainsKey nm || boundNames.Contains nm -> Ok 0L
    | IRParam _ -> Error "the body reads a parameter the row-slot form cannot place"
    | IRBinOp (_, op, a, b, _) ->
        (match elemOf a, elemOf b with
         | Some ea, Some eb ->
             let refuse why = Error $"body may panic ({why})"
             let ok () = all [ a; b ]
             (match op with
              | IRAdd | IRSub | IRMul when (isFloat ea && isFloat eb) || (isInt ea && isInt eb) -> ok ()
              | IRDiv when isFloat ea && isFloat eb -> ok ()
              | IRDiv -> refuse "integer /"
              | IRMod when isFloat ea && isFloat eb -> ok ()   // fmod: NaN for a zero divisor
              | IRMod -> refuse "%"   // two integers: a zero divisor is BL8013
              | IRCaret when isReal ea && isReal eb ->
                  (match b with
                   | IRLit (IRLitFloat _ | IRLitFloat32 _) -> ok ()
                   | IRLit (IRLitInt n) when n >= 0L -> ok ()
                   | _ when isFloat eb -> ok ()
                   | _ -> refuse "integer ^ with a possibly negative exponent")
              | IREq | IRNeq | IRLt | IRLe | IRGt | IRGe | IRAnd | IROr -> ok ()
              // the binary math NAMES are enumerated: only these are audited total
              | IRMath2 ("atan2" | "log_base" | "libm.log_base" | "hypot" | "min" | "max") when isReal ea && isReal eb -> ok ()
              | _ -> Error $"the body applies `{(operatorFunctionName op)}` outside the row-slot whitelist")
         | _ -> Error "the body has array-level arithmetic (only scalar arithmetic is admitted)")
    | IRCompute _ | IRApplyCombinator _ when moduleMap.IsSome -> rowOf e |> Result.map (fun (_, _, steps) -> steps)
    | IRProdSum args when moduleMap.IsSome && not args.IsEmpty ->
        let rows = args |> List.map rowOf
        (match rows |> List.tryPick (function Error why -> Some why | Ok _ -> None) with
         | Some why -> Error why
         | None ->
             let rows = rows |> List.choose (function Ok r -> Some r | Error _ -> None)
             let (n, et, _) = rows.Head
             if rows |> List.exists (fun (m, _, _) -> m <> n) then Error "body may panic (rows not proved equal in length: BL8011)"
             elif rows |> List.exists (fun (_, e2, _) -> e2 <> et) then Error "a `prodsum` over rows of different element types"
             else Ok (rows |> List.fold (fun acc (_, _, steps) -> addSat acc (addSat (cellsOf n) steps)) 0L))
    | IRUnaryOp (op, a) ->
        // Every admitted constructor ENUMERATED, each on a real scalar
        // operand (bool for `!`); anything else -- complex accessors,
        // unaudited names, a non-scalar operand -- declines.
        let operand = elemOf a
        let real = (match operand with Some et -> isReal et | None -> false)
        let refuseOp () = Error $"the body applies `{(unaryFunctionName op)}` outside the row-slot whitelist"
        (match op with
         | IRMath ("lgamma" | "digamma" as f) -> Error $"body may panic ({f})"
         | IRCast ((ETInt64 | ETInt32 | ETNat32 | ETNat64), _) when (match operand with Some et -> not (isInt et) | None -> true) ->
             Error "body may panic (float -> int cast)"
         | IRNeg when real -> go a
         | IRNot when operand = Some ETBool -> go a
         | IRMath f when real && totalMath.Contains (mathBaseName f) -> go a
         | IRCast ((ETFloat64 | ETFloat32 | ETInt64 | ETInt32 | ETNat32 | ETNat64), _) when real -> go a
         | _ -> refuseOp ())
    | IRIf (c, a, b) -> all [ c; a; b ]
    // a number out of a struct the body holds (a parameter record): a plain load (gap G1263)
    | IRFieldAccess (IRVar _, _) when (scalarElem (typeOf e)).IsSome -> Ok 1L
    | IRFma (a, b, c) -> all [ a; b; c ]
    // ONE addressed sample of a parameterless family (round 4 wave 4 B6):
    // blade_rand::uniform_at_one / normal_at_one (and the interpreter mirror)
    // compute a pure function of (key, stream, index) and never fail -- the
    // stream key is truncated to its counter word, the range checks are
    // separate statements before the map. Families with parameters (a NaN
    // poisson rate loops) and categorical (a weights scan) stay refused.
    | IRRandAt (("uniform_at" | "normal_at" | "uniform_at_f32" | "normal_at_f32"), args, None) -> all args
    // A let of a CALLABLE (`let h = lambda(x) -> a + x` in a kernel body): naming
    // a callable evaluates nothing, so the binding cannot fail; each application
    // through the name is audited at its call (IRApp), where the name resolves
    // to the callable it was bound to. (Without this arm the function-typed
    // name fell to "neither a scalar nor an array" and a fold whose kernel binds
    // a local lambda lost its reorder licence: corpus functions/552.)
    | IRLet (id, (IRVar (_, vty) as v), body)
        when (scalarElem vty).IsNone && (match vty with ArrayElem _ -> false | _ -> true) && (resolve v).IsSome ->
        let resolve' (f: IRExpr) =
            match f with
            | IRVar (fid, _) when fid = id -> resolve v
            | _ -> resolve f
        walk resolve' deferredOf isDeferred levels levelNames (bound.Add id) boundNames visiting body
    | IRLet (id, v, body) ->
        (match go v with
         | Error why -> Error why
         | Ok n ->
             // (a name bound to a row of proved length holds that many cells)
             let walkBody =
                 match moduleMap, (if (elemOf v).IsSome then None else Result.toOption (rowOf v)) with
                 | Some f, Some (cells, _, _) -> walkWith (Some { f with Rows = f.Rows.Add (id, cells) })
                 | _ -> walk
             match walkBody resolve deferredOf isDeferred levels levelNames (bound.Add id) boundNames visiting body with
             | Ok m -> Ok (addSat n m)
             | Error why -> Error why)
    | IndexOfNamed (g, _, _, _) when isDeferred g -> Error "the body reads a deferred computation (its evaluation is not audited)"
    | IndexOfNamed (g, gty, idxs, _) when not (isDeferred g) ->
        let proven =
            match gty with
            | ArrayElem at when not at.IsVirtual ->
                (match at.IndexTypes with
                 // a compact pool: every coordinate a level of the group's index space
                 | [ gix ] when gix.Rank >= 2 ->
                     idxs.Length = gix.Rank
                     && idxs |> List.forall (fun x ->
                         match levelOf x with
                         | Some lix -> sameIndex gix lix
                         | None -> false)
                 // a dense array: a FULL subscript, dimension by dimension
                 | ixs when ixs.Length = idxs.Length && ixs |> List.forall (fun ix -> ix.Rank = 1) ->
                     allInRange g ixs idxs
                 | _ -> false)
            | _ -> false
        if proven then Ok 0L
        else Error "body may panic (a subscript not proven in range: BL8006)"
    | IRReduceCompute (comp, kernel, seed) ->
        (match kernel, seed with
         | IRTuple _, _ | _, IRTuple _ -> Error "the body joins several folds (a tuple fold is outside the row-slot whitelist)"
         | _ ->
         let comp' =
             match comp with
             | IRVar (id, _) -> deferredOf id |> Option.defaultValue comp
             | _ -> comp
         match comp' with
         | IRApplyCombinator inf when not inf.HasReynolds && inf.KernelOutputRank = 0 ->
             let ixs = inf.Arrays |> List.map (if moduleMap.IsSome then sweepIx else rangeIx)
             if ixs |> List.exists Option.isNone || ixs.IsEmpty then
                 // a module-level map may fold rows of proved length: `reduce(a * b, (+))`
                 match (if moduleMap.IsSome then rowOf comp' |> Result.toOption else None) with
                 | Some (cells, _, steps) -> foldSteps (cellsOf cells) kernel (Some seed) |> Result.map (addSat steps)
                 | None -> Error "an inner fold is not over plain range<I> sweeps of static extent"
             else
             let ixs = ixs |> List.map Option.get
             match resolve inf.Kernel, resolve kernel with
             | Some mapCl, Some foldCl when mapCl.Params.Length = ixs.Length && foldCl.Params.Length = 2 ->
                 if visiting.Contains mapCl.Id || visiting.Contains foldCl.Id then
                     Error "the body recurses (a recursive callee is outside the row-slot whitelist)"
                 else
                 let cells =
                     ixs |> List.fold (fun acc ix -> mulSat acc (defaultArg (evalInt ix.Extent) 0L)) 1L
                 let levels' = List.fold2 (fun (m: Map<IRId, IRIndexType>) (p: IRParam) ix -> Map.add p.VarId ix m) levels mapCl.Params ixs
                 let names' = List.fold2 (fun (m: Map<string, IRIndexType>) (p: IRParam) ix -> Map.add p.Name ix m) levelNames mapCl.Params ixs
                 let visiting' = visiting.Add mapCl.Id
                 match walk resolve deferredOf isDeferred levels' names' bound boundNames visiting' mapCl.Body with
                 | Error why -> Error why
                 | Ok inner -> foldSteps (mulSat cells (max 1L inner)) kernel (Some seed)
             | _ -> Error "an inner fold's map or fold kernel is not a resolved callable"
         | _ -> Error "an inner fold is not over an unforced method_for(range<I>) application")
    // G51: a fold over a ROW VIEW `u(i)` of a STORED dense rank-2 array --
    // the bench stencil's input checksum, `reduce(u(i), op[, s])` -- and
    // nothing wider: the base is a non-deferred, non-virtual array whose two
    // axes are plain dense dimensions (rows contiguous); the ONE subscript is a
    // level coordinate of exactly the base's FIRST index type (index identity,
    // so the row read is proven in range); the folded axis is the base's second,
    // of static extent; the kernel is a resolved two-parameter callable whose
    // body passes this whitelist; a seed, when present, passes it too. An
    // UNSEEDED fold over an empty row panics BL8003, so it is admitted only
    // over a statically NON-EMPTY row (a statically empty one is BL3007 at the
    // front end anyway). Work: the row's cells x the kernel's own steps, plus
    // the seed's.
    | IRReduce (view, kernel, seed) ->
        let plainDense (ix: IRIndexType) = ix.Rank = 1 && ix.Symmetry = SymNone && ix.IxKind = IxKPlain
        let rowCells =
            match view with
            | IndexOfNamed (g, _, _, _) when isDeferred g ->
                Error "the body reads a deferred computation (its evaluation is not audited)"
            | IndexOfNamed (_, gty, [ x ], _) ->
                (match gty with
                 | ArrayElem at when not at.IsVirtual ->
                     (match at.IndexTypes with
                      | [ rowIx; colIx ] when plainDense rowIx && plainDense colIx ->
                          (match levelOf x with
                           | Some lix when sameIndex rowIx lix ->
                               (match evalInt colIx.Extent with
                                | Some n when n >= 0L -> Ok n
                                | _ -> Error "an inner fold's row view has no static extent")
                           | _ -> Error "body may panic (a row-view subscript not proven in range: BL8006)")
                      | _ -> Error "an inner fold is over a view of an array that is not dense rank 2 (only a row view of a stored dense rank-2 array is admitted)")
                 | _ -> Error "an inner fold's row view is not of a stored (non-virtual) array")
            | _ -> Error "an inner fold is not over a row view u(i) of a stored dense rank-2 array (nor an unforced method_for(range<I>) application)"
        // a module-level map's row is one of proved length, however it is spelled; one of a length only the run knows
        // may be empty (0 here)
        let rowCells =
            match (if moduleMap.IsSome then rowOf view |> Result.toOption else None) with
            | Some (Cells n, _, _) -> Ok n
            | Some (AxisOf _, _, _) -> Ok 0L
            | None -> rowCells
        (match rowCells with
         | Error why -> Error why
         | Ok n when seed.IsNone && n < 1L -> Error "body may panic (BL8003: an unseeded fold over an empty row)"
         | Ok n -> foldSteps n kernel seed)
    | IRApp (f, args, _) ->
        (match resolve f with
         | Some cl when visiting.Contains cl.Id -> Error "the body recurses (a recursive callee is outside the row-slot whitelist)"
         | Some cl when cl.Params.Length = args.Length ->
             (match all args with
              | Error why -> Error why
              | Ok n ->
                  let cb = cl.Params |> List.fold (fun (s: Set<IRId>) p -> s.Add p.VarId) bound
                  let cn = cl.Params |> List.fold (fun (s: Set<string>) p -> s.Add p.Name) boundNames
                  // (a parameter's name hides a level of the caller's)
                  let ln = cl.Params |> List.fold (fun (m: Map<string, IRIndexType>) p -> m.Remove p.Name) levelNames
                  // A module-level map: a parameter handed a level IS that level (it is
                  // never assigned: a write is refused), so a read helper's `w(i)` is
                  // proved like the read it stands for; one handed a row holds it.
                  let handed = if moduleMap.IsSome then List.zip cl.Params args else []
                  let handedLevels = handed |> List.choose (fun (p, a) -> levelOf a |> Option.map (fun ix -> (p, ix)))
                  let lv = handedLevels |> List.fold (fun m (p, ix) -> Map.add p.VarId ix m) levels
                  let ln = handedLevels |> List.fold (fun m (p, ix) -> Map.add p.Name ix m) ln
                  let walkCallee =
                      match moduleMap with
                      | None -> walk
                      | Some f ->
                          let rows =
                              handed |> List.fold (fun (m: Map<IRId, RowLength>) (p, a) ->
                                  match (if (elemOf a).IsSome then None else Result.toOption (rowOf a)) with
                                  | Some (n, _, _) -> m.Add (p.VarId, n)
                                  | None -> m) f.Rows
                          walkWith (Some { f with Rows = rows })
                  match walkCallee resolve deferredOf isDeferred lv ln cb cn (visiting.Add cl.Id) cl.Body with
                  | Ok m -> Ok (addSat n m)
                  | Error why -> Error why)
         | _ -> Error "the body calls a function that does not resolve to a callable")
    | other -> Error $"the body contains a form outside the row-slot whitelist ({other.GetType().Name})"

/// The whitelist walk of a body admitted into a caller's own loop (every caller
/// but the private memo): scalar forms only.
let walk (resolve: IRExpr -> IRCallable option) (deferredOf: IRId -> IRExpr option) (isDeferred: IRId -> bool)
         (levels: Map<IRId, IRIndexType>) (levelNames: Map<string, IRIndexType>)
         (bound: Set<IRId>) (boundNames: Set<string>) (visiting: Set<IRId>) (e: IRExpr) : Result<int64, string> =
    walkWith None resolve deferredOf isDeferred levels levelNames bound boundNames visiting e

let private auditCallableWith (moduleMap: ModuleMapFacts option)
                  (resolve: IRExpr -> IRCallable option) (deferredOf: IRId -> IRExpr option) (isDeferred: IRId -> bool)
                  (cl: IRCallable) (levels: (IRParam * IRIndexType) list) : Result<unit, string> =
    let lv = levels |> List.map (fun (p, ix) -> (p.VarId, ix)) |> Map.ofList
    let ln = levels |> List.map (fun (p, ix) -> (p.Name, ix)) |> Map.ofList
    let free = cl.Params |> List.filter (fun p -> not (lv.ContainsKey p.VarId))
    let b = free |> List.map _.VarId |> Set.ofList
    let n = free |> List.map _.Name |> Set.ofList
    walkWith moduleMap resolve deferredOf isDeferred lv ln b n (Set.singleton cl.Id) cl.Body |> Result.map ignore

/// G7: one callable audited with its parameters bound as plain values, except
/// those listed in `levels` (a parameter bound to a plain `range<I>` operand,
/// whose subscripts into that index space are then proven).
let auditCallable (resolve: IRExpr -> IRCallable option) (deferredOf: IRId -> IRExpr option) (isDeferred: IRId -> bool)
                  (cl: IRCallable) (levels: (IRParam * IRIndexType) list) : Result<unit, string> =
    auditCallableWith None resolve deferredOf isDeferred cl levels

let private applyLevels (ixOf: IRExpr -> IRIndexType option) (cl: IRCallable) (info: ApplyInfo) : (IRParam * IRIndexType) list =
    if cl.Params.Length <> info.Arrays.Length then []
    else List.zip cl.Params info.Arrays |> List.choose (fun (p, a) -> ixOf a |> Option.map (fun ix -> (p, ix)))

/// The kernel of a TOP-LEVEL map audited for the private memo (ModuleMapFacts). A
/// parameter of row type bound to a top-level array holds that array's last axis.
/// `facts` brings the proofs about top-level arrays (its `Rows` are set here).
/// `isDeferred` answers for the
/// reads the caller has not itself proved total.
let auditModuleMap (facts: ModuleMapFacts) (resolve: IRExpr -> IRCallable option) (deferredOf: IRId -> IRExpr option) (isDeferred: IRId -> bool)
                   (info: ApplyInfo) : Result<unit, string> =
    match resolve info.Kernel with
    | Some cl ->
        let rows =
            if cl.Params.Length <> info.Arrays.Length then Map.empty
            else
                List.zip cl.Params info.Arrays
                |> List.choose (fun (p, a) ->
                    match p.Type, a with
                    | ArrayElem pt, IRVar (aid, ArrayElem at) when not (isDeferred aid) && pt.IndexTypes.Length = 1 && at.IndexTypes.Length >= 2 && not at.IsVirtual ->
                        lastAxisLength facts aid at |> Option.map (fun len -> (p.VarId, len))
                    | _ -> None)
                |> Map.ofList
        auditCallableWith (Some { facts with Rows = rows }) resolve deferredOf isDeferred cl (applyLevels sweepIx cl info)
    | None -> Error "does not resolve to a callable (its effects cannot be audited)"

/// G7: a map application's kernel audited, each parameter whose operand is a
/// plain `range<I>` bound to that level.
let auditApply (resolve: IRExpr -> IRCallable option) (deferredOf: IRId -> IRExpr option) (isDeferred: IRId -> bool)
               (info: ApplyInfo) : Result<unit, string> =
    match resolve info.Kernel with
    | Some cl -> auditCallable resolve deferredOf isDeferred cl (applyLevels rangeIx cl info)
    | None -> Error "does not resolve to a callable (its effects cannot be audited)"


/// THE REASSOCIATED FOLD'S TOTALITY (decision 6, lead ruling L3; S4's G51 (b)).
/// A reassociated fold form -- K lanes, Path B's per-thread chunks, a
/// threaded partial combine, a brick walk -- applies the fold kernel to
/// operand pairs the serial chain never forms (a lane's own running value
/// against a later cell, two partials against each other). A reorder licence
/// (`comm`, a builtin body, `omp`) says the kernel's VALUES may be reordered;
/// it does not license a failure the serial chain does not have (RULING R3:
/// a failure no admissible evaluation reaches). So such a form is chosen only
/// when the fold kernel is proved unable to fail on ANY operands -- its
/// parameters bound as plain values; otherwise the fold keeps the serial chain.
/// Ok () or the first refusal (for the `fold-form` decline record).
///
/// THE SEED IS NOT AUDITED (L3 as amended): every form evaluates the seed
/// EXPRESSION exactly once, before the sweep, as the serial chain does
/// (corpus failure-contract/309-316 pin it form by form), so a seed failure is
/// the same failure of the same statement in every form and build; what a
/// reassociated form changes is only which operand pairs the kernel sees.
///
/// One kernel shape is proved here beyond `walk`, which enumerates only real
/// and Bool element types: a body that is EXACTLY `p op q` over the kernel's
/// two parameters (either order), `op` one of `+ * && ||` (the builtin fold
/// bodies, CodeGenExprSupport.foldKernelBuiltinOp), both parameters scalars.
/// Proof: no operand is evaluated before the op (the operands ARE the
/// parameters), and the op itself never panics at any scalar type the checker
/// admits for it (formalism 2.4): integer `+ *` wrap; float `+ *` are IEEE;
/// complex `+ *` are IEEE on the components; String `+` concatenates; `&&`
/// `||` take Bools. That is what keeps a complex or String `(+)` fold on its
/// lane form. Arrays are excluded: an elementwise op on two arrays can fail
/// on their extents.
let foldReassocAudit (resolve: IRExpr -> IRCallable option) (deferredOf: IRId -> IRExpr option) (isDeferred: IRId -> bool)
                     (kernel: IRCallable) : Result<unit, string> =
    let builtinScalarBody =
        match kernel.Params, kernel.Body with
        | [ p0; p1 ], IRBinOp (_, (IRAdd | IRMul | IRAnd | IROr), l, r, _)
            when (scalarElem p0.Type).IsSome && (scalarElem p1.Type).IsSome ->
            let slotOf (e: IRExpr) =
                match e with
                | IRVar (id, _) -> if id = p0.VarId then Some 0 elif id = p1.VarId then Some 1 else None
                | IRParam (_, idx, _) -> if idx = p0.Index then Some 0 elif idx = p1.Index then Some 1 else None
                | _ -> None
            (match slotOf l, slotOf r with
             | Some a, Some b -> a <> b
             | _ -> false)
        | _ -> false
    if builtinScalarBody then Ok ()
    else
    match auditCallable resolve deferredOf isDeferred kernel [] with
    | Ok () -> Ok ()
    | Error why -> Error $"the fold kernel may fail ({why})"
