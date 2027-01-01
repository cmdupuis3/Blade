// Monomorphization: HM-style type-variable specialization, arity-
// polymorphism specialization, array-binop lowering, the per-module
// drivers, and shape (symbolic-extent) monomorphization.
module Blade.IRMono

open Blade.Types
open Blade.IR

/// The placeholder standing for an extent on which the arguments of ONE call
/// that share a type variable do not agree (mergeSharedBinding). It lives only
/// in a call site's BINDINGS, where it separates (canonTypeKey) a call whose
/// arguments disagree from one whose arguments share a run-time extent; the
/// types a specialization or a caller carries never hold it (settleVarying,
/// ownParamExtents).
let private varyingExtentPrefix = "__hmvary"

let private isVaryingExtent (e: IRExpr) : bool =
    match e with
    | IRParam (n, _, _) -> n.StartsWith varyingExtentPrefix
    | _ -> false

let private hasVaryingExtent (ty: IRType) : bool =
    let mutable found = false
    Blade.IRLift.mapTypeExtentExprs (fun e -> (if isVaryingExtent e then found <- true); e) ty |> ignore
    found

/// A varying extent as a type outside the bindings spells it: an extent read
/// at run time, named for the variable and the axis.
let private settleVarying (ty: IRType) : IRType =
    if not (hasVaryingExtent ty) then ty
    else
        Blade.IRLift.mapTypeExtentExprs (fun e ->
            match e with
            | IRParam (n, i, t) when isVaryingExtent e -> IRParam ("__hm" + n.Substring varyingExtentPrefix.Length, i, t)
            | _ -> e) ty

/// PARAMETER `pos`'s OWN type, where its arguments disagree with the others'
/// (G534): each varying extent is named for the parameter and the axis, so no
/// two parameters claim one extent, the emitted walk reads the parameter's own
/// `.extents`, and shape specialization -- which decides by name -- bakes the
/// parameters whose arguments ARE static and leaves the others. Spelled with
/// `_inferred_n`, the mark of a compiler-minted size read from the operand
/// that carries it (Interp/Loops.fs, CodeGenCuda.fs `operandAxisCarrying`).
let private ownParamExtents (pos: int) (ty: IRType) : IRType =
    let mutable k = 0
    Blade.IRLift.mapTypeExtentExprs (fun e ->
        match e with
        | IRParam (n, i, t) when isVaryingExtent e ->
            k <- k + 1
            IRParam ($"__hm{n.Substring varyingExtentPrefix.Length}_p{pos}_inferred_n{k}", i, t)
        | _ -> e) ty

/// Do two index records of one rank and symmetry name the same STORAGE? The
/// same kind does; so do two kinds of plain dense axis. A masked, keyed,
/// orbit or ragged record is stored its own way and pairs only with its kind.
let private oneStorage (x: IRIndexType) (y: IRIndexType) : bool =
    let dense (ix: IRIndexType) =
        match ix.IxKind with
        | IxKPlain | IxKGroupOuter | IxKGroupMember | IxKSeq | IxKIrreps | IxKPgIrreps | IxKTree -> true
        | _ -> false
    x.IxKind = y.IxKind || (dense x && dense y)

/// Two types ONE call site's arguments bound to one type variable, as the
/// type every one of them has: the first, with each extent they disagree on
/// replaced by a varying placeholder. None when they are not one type.
///
/// A caret variable stands for the whole array type, but neither the extents
/// nor the index names are part of a `T^r` type's identity (formalism 4.2;
/// Unify.unify, TypeCheckSupport.firstAbstractVarConflict) --
/// `shift(v: T^1, w: T^1)` called with a 3-array and a 5-array typechecks, and
/// so does a named axis beside an unnamed one, or a literal beside a computed
/// range. Keeping the FIRST argument's type for both parameters specialized
/// `w` as a 3-array: a fold over `w` read 3 of its 5 cells (a silent wrong
/// value), or past the end of a shorter one. The records are therefore merged
/// whatever ELSE they differ in: a name both do not carry is dropped, and only
/// a different storage (oneStorage) is a disagreement of types.
let rec private mergeSharedBinding (varId: int) (a: IRType) (b: IRType) : IRType option =
    if a = b then Some a else
    match a, b with
    | IRTUnitAnnotated (ai, u), IRTUnitAnnotated (bi, _) -> mergeSharedBinding varId ai bi |> Option.map (fun t -> IRTUnitAnnotated (t, u))
    | IRTUnitAnnotated (ai, _), _ -> mergeSharedBinding varId ai b
    | _, IRTUnitAnnotated (bi, _) -> mergeSharedBinding varId a bi
    | ArrayElem aa, ArrayElem ba
        when aa.IsVirtual = ba.IsVirtual
             && aa.IndexTypes.Length = ba.IndexTypes.Length
             && List.forall2 (fun (x: IRIndexType) (y: IRIndexType) -> x.Rank = y.Rank && x.Symmetry = y.Symmetry && oneStorage x y)
                    aa.IndexTypes ba.IndexTypes ->
        mergeSharedBinding varId aa.ElemType ba.ElemType
        |> Option.map (fun elem ->
            let ixs =
                List.mapi2 (fun d (x: IRIndexType) (y: IRIndexType) ->
                    let x = if x.Tag = y.Tag then x else { x with Tag = None; IxKind = IxKPlain }
                    if extentsAgree x.Extent y.Extent then x
                    else { x with Extent = IRParam ($"{varyingExtentPrefix}{varId}_extent{d}", 0, IRTNat None) })
                    aa.IndexTypes ba.IndexTypes
            mkArrayLike { aa with ElemType = elem; IndexTypes = ixs })
    | IRTTuple xs, IRTTuple ys when xs.Length = ys.Length ->
        let ts = List.map2 (mergeSharedBinding varId) xs ys
        if List.forall Option.isSome ts then Some (IRTTuple (List.choose id ts)) else None
    | IRTIdxTagged (ai, _), IRTIdxTagged (bi, _) when ai = bi -> Some a
    | _ -> None

/// Unify a parameter type against an argument type, accumulating
/// (typeVarId, concreteType) bindings. Walks pairs structurally:
/// ArrayElem pairs ElemType, IRTTuple pairs elementwise, FuncElem
/// pairs args and ret. An IRTInfer on the param side absorbs whatever's
/// on the arg side. This is one-sided (not full unification) because at
/// HM call sites the arg type is fully concrete.
let rec unifyParamWithArg (paramTy: IRType) (argTy: IRType) (acc: Map<int, IRType>) : Map<int, IRType> =
    match paramTy, argTy with
    // A var-to-var pair teaches nothing concrete, and recording it first
    // would shadow a later argument that does (a generic FUNCTION argument's
    // open type ahead of a concrete scalar teaching the same variable).
    | IRTInfer _, IRTInfer _ -> acc
    | IRTInfer n, t when not (acc.ContainsKey n) -> Map.add n t acc
    // The same variable taught twice: one type whose extents may disagree
    // (mergeSharedBinding). Anything else keeps the first teaching.
    | IRTInfer n, t ->
        match mergeSharedBinding n (acc[n]) t with
        | Some m -> Map.add n m acc
        | None -> acc
    | ArrayElem pa, ArrayElem aa ->
        unifyParamWithArg pa.ElemType aa.ElemType acc
    | IRTTuple pts, IRTTuple ats when pts.Length = ats.Length ->
        List.zip pts ats |> List.fold (fun m (p, a) -> unifyParamWithArg p a m) acc
    | FuncElem (pas, pr), FuncElem (aas, ar) when pas.Length = aas.Length ->
        // FuncElem matches IRTArrow with all-SVal slots (function form).
        let acc' = List.zip pas aas |> List.fold (fun m (p, a) -> unifyParamWithArg p a m) acc
        unifyParamWithArg pr ar acc'
    | IRTComputation pt, IRTComputation at -> unifyParamWithArg pt at acc
    | IRTPoly (pb, _), IRTPoly (ab, _) -> unifyParamWithArg pb ab acc
    | IRTUnitAnnotated (pi, _), IRTUnitAnnotated (ai, _) -> unifyParamWithArg pi ai acc
    | IRTIdxTagged (pi, _), IRTIdxTagged (ai, _) -> unifyParamWithArg pi ai acc
    | IRTDist (po, pe, _), IRTDist (ao, ae, _) when po = ao -> unifyParamWithArg pe ae acc
    | IRTArrow (pSlots, pRet, _), IRTArrow (aSlots, aRet, _) when pSlots.Length = aSlots.Length ->
        // Generic IRTArrow-vs-IRTArrow: handles arrows with SIdx and/or
        // SIdxVirt slots (FuncElem above only matched all-SVal arrows).
        // Identity is ignored for unification -- it's metadata, not type.
        let unifySlot acc' (p, a) =
            match p, a with
            | SVal pt, SVal at -> unifyParamWithArg pt at acc'
            | SIdx _, SIdx _ -> acc'
            | SIdxVirt _, SIdxVirt _ -> acc'
            | _ -> acc'
        let acc' = List.zip pSlots aSlots |> List.fold unifySlot acc
        unifyParamWithArg pRet aRet acc'
    // A unit annotation on ONE side only. Last, so the both-annotated arm
    // above still wins; these mirror `Unify.unify`'s permissive asymmetric
    // unit arms, which is what lets a BARE value flow into an annotated
    // position in the first place -- `f(x: Float<day>)` accepts a bare
    // literal or a bare array. Learning bindings has to see through the
    // wrapper for the same reason: with a unit-carrying ABSTRACT parameter
    // (`T<day>^1`, whose element is `IRTUnitAnnotated (IRTInfer n, day)`) a
    // bare argument left `n` unlearned, so specialization never substituted
    // it and the var reached the IR validator as BL6001 "unresolved type
    // variable" -- a program that passed `blade check` and then died. No
    // unit CHECK is skipped here: compatibility is settled in TypeCheck, at
    // the call site, long before monomorphization runs.
    | IRTUnitAnnotated (pi, _), _ -> unifyParamWithArg pi argTy acc
    | _, IRTUnitAnnotated (ai, _) -> unifyParamWithArg paramTy ai acc
    | _ -> acc  // Concrete types or unhandled compound -- no bindings learned

/// `substTypesAtNode` over an expression and its type channel: a length written
/// with a value of the generic type (`0..extents(x)[0]`) holds types too.
let private substTypes (bindings: Map<int, IRType>) (e: IRExpr) : IRExpr =
    Blade.IRLift.mapWithTypeChannel (substTypesAtNode bindings) e

/// Walk a type collecting all IRTInfer IDs found inside (recursively).
let rec collectInferIds (ty: IRType) : Set<int> =
    match ty with
    | IRTInfer n -> Set.singleton n
    | IRTTuple ts -> ts |> List.fold (fun s t -> Set.union s (collectInferIds t)) Set.empty
    | IRTComputation t -> collectInferIds t
    | IRTPoly (b, _) -> collectInferIds b
    | IRTUnitAnnotated (i, _) -> collectInferIds i
    | IRTIdxTagged (i, _) -> collectInferIds i
    | IRTDist (_, e, _) -> collectInferIds e
    | IRTArrow (slots, ret, _) ->
        let slotIds =
            slots |> List.fold (fun s slot ->
                match slot with
                | SVal ty -> Set.union s (collectInferIds ty)
                | SIdx _ | SIdxVirt _ -> s) Set.empty
        Set.union slotIds (collectInferIds ret)
    | _ -> Set.empty

/// Does this function carry any unresolved type variables in its declared
/// signature (params or return type)? Boundary criterion for HM
/// monomorphization -- only such functions need specialization.
let hasTypeVarsInSignature (func: IRFuncDef) : bool =
    let paramIds =
        func.Params |> List.fold (fun s p -> Set.union s (collectInferIds p.Type)) Set.empty
    let retIds = collectInferIds func.RetType
    not (Set.isEmpty paramIds && Set.isEmpty retIds)

/// Does this function have type vars in its PARAMETERS specifically? Only such
/// functions need per-call-site specialization. A function whose type vars sit
/// ONLY in the return type (params fully concrete, e.g. `lambda(x) ->
/// rowsum(x)` echoing an HM helper's abstract return) must be KEPT -- body
/// call-site-rewritten, return type substituted from global bindings -- not
/// dropped-and-specialized; dropping it while referenced as a first-class
/// kernel value leaves a dangling VarId.
let hasTypeVarsInParams (func: IRFuncDef) : bool =
    func.Params
    |> List.exists (fun p -> not (Set.isEmpty (collectInferIds p.Type)))

// HM Monomorphization
//
// Generates specialized copies of functions with free type variables in
// their signatures, one per unique call-site type pattern. Sibling pass to
// Arity (Poly) monomorphization; runs before Poly so type-substitution
// happens at the abstract signature level before Poly expands param packs.
// Architecture mirrors specializePacks's 5-phase shape (identify, collect
// call sites with bindings, specialize, build rewrite map, rewrite all
// expressions); the key difference is SpecRequest carrying (typeVarId ->
// concreteType) bindings rather than a single arity int.

/// Comparison / logical binops produce Bool elements; every other elementwise
/// op keeps its operand's element type.
let private isCmpOrLogicalIROp (op: IRBinOp) =
    match op with
    | IREq | IRNeq | IRLt | IRLe | IRGt | IRGe | IRAnd | IROr -> true
    | _ -> false

/// The scalar a synthesized elementwise kernel computes in, for an array
/// operand's element type: the primitive, through a unit annotation or index
/// tag (both erase at codegen). A bare `PrimElem` match sent a unit-carrying
/// `Int64<m>` element to the Float64 fallback -- an integer product computed in
/// double. Float64 stays the fallback for a non-primitive (struct) element only.
let private arrayBinOpKernelElem (elem: IRType) : ElemType =
    match elem with
    | AnyPrimElem et -> et
    | _ -> ETFloat64

/// The array type `lowerArrayBinOpsModule` gives an elementwise binop over
/// operand types `lt` / `rt` (array-array: the left array's axes; array-scalar
/// either way round: the array's), or None when neither operand is an array --
/// and None for an arithmetic op whose array element is not yet a primitive
/// (an open variable): the rewrite would not see that node until the variable
/// is substituted, and answering its Float64 fallback here would mint a
/// phantom Float64 specialization.
let private arrayBinOpResultType (op: IRBinOp) (lt: IRType) (rt: IRType) : IRType option =
    let reshape (arrTy: IRType) (a: IRArrayType) =
        let ret =
            if isCmpOrLogicalIROp op then Some (IRTScalar ETBool)
            else
                match a.ElemType with
                | AnyPrimElem et -> Some (IRTScalar et)
                | _ -> None
        match ret, arrTy with
        | Some r, IRTArrow (slots, _, ident) -> Some (IRTArrow (slots, r, ident))
        | Some _, _ -> Some arrTy
        | None, _ -> None
    match lt, rt with
    | ArrayElem la, ArrayElem _ -> reshape lt la
    | ArrayElem la, IRTScalar _ -> reshape lt la
    | IRTScalar _, ArrayElem ra -> reshape rt ra
    | _ -> None

/// An operand's type as `lowerArrayBinOpsModule` reads it (its `operandType`:
/// node-carried, through `|> compute` and a `let`), plus a nested raw binop --
/// which that bottom-up rewrite will already have turned into a typed
/// combinator by the time it reaches the enclosing one.
// WALKER: whitelist -- types a raw elementwise binop through compute/let/carried leaves; default None = "type unknown", safe because hmArgType -> collectHMCallSites / collectHMCallSiteReturnBindings then learn nothing from that arg (no spec; BL6001 at validation)
let rec private rawBinOpOperandType (e: IRExpr) : IRType option =
    match e with
    | IRCompute inner -> rawBinOpOperandType inner
    | IRLet (_, _, body) -> rawBinOpOperandType body
    // An ARRAY choice between operands of one type, and a negation or
    // conjugation of an array operand (K10, ledger G351: `tot((if c then
    // args[0] else args[1]) + args[1])` and `tot(-args[0] + args[1])` taught
    // `tot` nothing and the caller was refused BL3009; the bottom-up rewrite
    // gives them exactly these types). Arrays only: scalars keep None.
    | IRIf (_, a, b) when (match rawBinOpOperandType a, rawBinOpOperandType b with
                           | Some (ArrayElem _ as ta), Some tb -> ta = tb
                           | _ -> false) -> rawBinOpOperandType a
    | IRUnaryOp ((IRNeg | IRConj), x) | IRArrayNegate x | IRArrayConjugate x
        when (match rawBinOpOperandType x with Some (ArrayElem _) -> true | _ -> false) -> rawBinOpOperandType x
    // `!m` over an array operand: the Bool array the rewrite's kernel builds.
    | IRUnaryOp (IRNot, x) when (match rawBinOpOperandType x with Some (ArrayElem _) -> true | _ -> false) ->
        rawBinOpOperandType x |> Option.bind (fun t -> arrayBinOpResultType IRAnd t (IRTScalar ETBool))
    // A math intrinsic lifted over an array operand (`tot(abs(row))`): the array the rewrite's kernel builds, its
    // element the intrinsic's of one cell (abLiftUnaryKernel).
    | IRUnaryOp ((IRMath _ as uop), x) ->
        (match rawBinOpOperandType x with
         | Some (IRTArrow (slots, _, ident) & ArrayElem at) ->
             let cell = IRVar (0, IRTScalar (arrayBinOpKernelElem at.ElemType))
             Some (IRTArrow (slots, typeOf (IRUnaryOp (uop, cell)), ident))
         | _ -> None)
    | CarriedType ty -> Some ty
    | IRBinOp (IRElementwise, op, l, r, _) ->
        match rawBinOpOperandType l, rawBinOpOperandType r with
        | Some lt, Some rt ->
            match arrayBinOpResultType op lt rt with
            | Some t -> Some t
            | None ->
                // SCALAR operands. Answered only where the C++ result type is
                // not in doubt: a comparison is Bool; equal scalars keep their
                // type; a LITERAL beside a scalar adopts it (the checker
                // flexed the literal into that type). The generic SELF-CALL
                // `cd(n - 1)` in a specialized body is the case: unanswered,
                // the call taught nothing, so it kept calling the abstract
                // original (one instance: a silently Float64-defaulted copy;
                // two instances: BL6001).
                match lt, rt with
                | IRTScalar _, IRTScalar _ when isCmpOrLogicalIROp op -> Some (IRTScalar ETBool)
                | IRTScalar a, IRTScalar b when a = b -> Some lt
                | IRTScalar _, IRTScalar _ when r.IsIRLit -> Some lt
                | IRTScalar _, IRTScalar _ when l.IsIRLit -> Some rt
                | _ -> None
        | _ -> None
    | _ -> None

/// A Float32 / Complex64 scalar computed beside float literals: the narrow type
/// (`x - 5.0` over a Float32 `x`). The literals are still doubles at this pass;
/// adaptFloatLiteralsModule narrows them after it, so the node's own type answers
/// Float64, and `sq(x - 5.0)` called the Float64 instance of `sq` with a Float32
/// (g++ refused it, BL9002). None where no such narrow type is certain.
let internal literalAdaptedScalar (e: IRExpr) : IRType option =
    // None = not decided here; Some None = float literals only; Some (Some t) = the type of the other leaves
    // WALKER: whitelist -- joins the leaf types of arithmetic, math, conditionals and lets; default the leaf's own known scalar type, else None = "not decided", from which the caller keeps the node's own type
    let rec leaves (e: IRExpr) : ElemType option option =
        let join a b =
            match a, b with
            | Some None, x | x, Some None -> x
            | Some (Some s), Some (Some t) when s = t -> a
            | _ -> None
        match e with
        | IRLit (IRLitFloat _) -> Some None
        | IRLet (_, _, body) -> leaves body
        | IRUnaryOp (IRNeg, x) -> leaves x
        | IRUnaryOp (IRMath _, x) ->
            (match leaves x with
             | Some (Some ETComplex64) -> None
             | t -> t)
        | IRBinOp (IRElementwise, (IRAdd | IRSub | IRMul | IRDiv), l, r, _) | IRIf (_, l, r) -> join (leaves l) (leaves r)
        | _ ->
            match exprTypeIfKnown e with
            | Some (AnyPrimElem et) -> Some (Some et)
            | _ -> None
    match leaves e with
    | Some (Some (ETFloat32 | ETComplex64 as et)) -> Some (IRTScalar et)
    | _ -> None

/// The type an HM call site's ARGUMENT is judged at: `exprTypeIfKnown`, plus
/// the one untyped form a generic body can pass -- an elementwise binop over
/// operands that were unshaped `T^k` variables at lowering. There `a * b`
/// cannot be recognized as an array op, so it stays a raw `IRBinOp` until
/// `lowerArrayBinOpsModule` rewrites it AFTER this pass; a raw binop carries
/// no type, so in `dot2(a: T^1, b: T^1) = tot(a * b)` the inner call taught
/// `tot` nothing, no spec was made, and dot2's result stayed tot's open
/// variable (BL6001). Once the enclosing spec has substituted the operands the
/// node's type is exactly the one that rewrite will give it, so answer that.
/// A scalar binop answers where its result type is not in doubt (see
/// rawBinOpOperandType): the generic self-call `cd(n - 1)`.
///
/// And an ARRAY guard, choice or fallback written in the argument slot, bare or
/// computed (`tot(guard(p, a))`, gap G331): it is an array of its body's type
/// (`typeOf`'s rule, TypeVia: a choice's left operand, a fallback's right one),
/// and unanswered it taught `tot` nothing (BL6001). So is an array-valued `if`,
/// `match` or block (gap G1061): its first arm's type, a block's result's. A
/// scalar one keeps None.
// WALKER: spine -- follows an array guard / choice / fallback / stage / `if` / `match` / block, under compute, to the operand that carries its type; default = the known or raw-binop type, else None = "type unknown", from which a call site learns nothing (BL6001 at validation)
let rec hmArgType (e: IRExpr) : IRType option =
    let arrayOnly (t: IRType option) =
        match t |> Option.map stripUnits with
        | Some (ArrayElem _) -> t
        | _ -> None
    match exprTypeIfKnown e with
    | Some (AnyPrimElem (ETFloat64 | ETComplex128)) as wide -> literalAdaptedScalar e |> Option.orElse wide
    | Some t -> Some t
    | None ->
        match e with
        | IRBinOp (IRElementwise, _, _, _, _) | IRUnaryOp ((IRNot | IRMath _), _) -> rawBinOpOperandType e
        | IRGuard (_, x) | IRChoice (x, _) | IRFallback (_, x) -> arrayOnly (hmArgType x)
        | IRCompute x | IRLet (_, _, x) -> arrayOnly (hmArgType x)
        | IRIf (_, t, f) -> arrayOnly (hmArgType t) |> Option.orElseWith (fun () -> arrayOnly (hmArgType f))
        | IRMatch (_, cases) -> cases |> List.tryPick (fun c -> arrayOnly (hmArgType c.Body))
        // a `<$>` stage over an array (gap G590) is an array of what the stage
        // returns; a stage whose own result is still a type variable teaches
        // nothing
        | IRFunctorMap (f, x) ->
            (match arrayOnly (hmArgType x) |> Option.map stripUnits, stageCellType f with
             | Some (ArrayElem arr), Some cell when isClosedCellType cell ->
                 Some (mkArrayLike { arr with ElemType = cell })
             | _ -> None)
        | _ -> None

/// Collect call sites of HM-polymorphic functions.
/// Returns list of (funcId, sortedBindings) pairs. Bindings are sorted
/// by ID to give a canonical key for deduplication across call sites.
let collectHMCallSites (hmFuncMap: Map<IRId, IRFuncDef>) (expr: IRExpr) : (IRId * (int * IRType) list) list =
    let results = System.Collections.Generic.List<_>()
    let walk e =
        match e with
        | CallOfNamed (funcId, _, args, _) when hmFuncMap.ContainsKey funcId ->
            let func = hmFuncMap[funcId]
            // Pair each param with its corresponding arg, unifying types
            let bindings =
                if args.Length <> func.Params.Length then Map.empty
                else
                    List.zip func.Params args
                    |> List.fold (fun acc (p, arg) ->
                        match hmArgType arg with
                        | Some argTy -> unifyParamWithArg p.Type argTy acc
                        | None -> acc) Map.empty
            // Convert to sorted list for canonical comparison
            let sortedBindings =
                bindings |> Map.toList |> List.sortBy fst
            results.Add((funcId, sortedBindings))
        | _ -> ()
    Blade.IRLift.iterIRExprAndExtents walk expr
    results |> Seq.toList

/// What a call site teaches about the CALLER's OWN type variables.
///
/// `collectHMCallSites` learns the CALLEE's vars from the argument types, which
/// is what a specialization is keyed and named on. It cannot learn the caller's,
/// and across a MODULE BOUNDARY those are a second, disjoint namespace:
/// TypeCheck instantiates an imported signature with fresh vars at the import
/// site, while the callee's `IRFuncDef` keeps the ones it was declared with. So
/// an imported `mean(row: T^1) -> T^0` specialized correctly to
/// `mean_HM_10001_double` while every expression AROUND the call still carried
/// the caller's `T?10007` -- which nothing then substituted, giving BL6001
/// "unresolved type variable" on a program whose types were all perfectly well
/// determined. Same-module calls share one namespace, which is why this was
/// invisible until a Blade-source stdlib started exporting generics.
///
/// The missing equation is the RETURN type: the callee's return, substituted
/// with what the arguments taught, IS the call's recorded result type, so
/// matching the two binds the caller-side vars. That is the exact mirror of the
/// param/arg direction, and it adds no new information about the callee.
///
/// Deliberately NOT folded into `collectHMCallSites`: these bindings must stay
/// out of the specialization KEY, or two call sites differing only in
/// caller-side var numbering would mint two identical specs under two names.
let collectHMCallSiteReturnBindings
    (hmFuncMap: Map<IRId, IRFuncDef>) (expr: IRExpr) : (int * IRType) list =
    let results = System.Collections.Generic.List<_>()
    let walk e =
        match e with
        | CallOfNamed (funcId, _, args, retTy) when hmFuncMap.ContainsKey funcId ->
            let func = hmFuncMap[funcId]
            if args.Length = func.Params.Length then
                let calleeBindings =
                    List.zip func.Params args
                    |> List.fold (fun acc (p, arg) ->
                        match hmArgType arg with
                        | Some argTy -> unifyParamWithArg p.Type argTy acc
                        | None -> acc) Map.empty
                let concreteRet = substTypeInIRType calleeBindings func.RetType
                unifyParamWithArg retTy concreteRet Map.empty
                |> Map.iter (fun k v -> results.Add((k, v)))
        | _ -> ()
    Blade.IRLift.iterIRExprAndExtents walk expr
    results |> Seq.toList

/// Occurrence-id-INDEPENDENT structural key for a type: same element, rank,
/// extent, and symmetry => same key, regardless of the per-occurrence index-type
/// `Id`s. Used BOTH to dedup HM specializations and to NAME them, so the two
/// stay consistent. Without this, one recursive poly kernel (`comoment_prod`)
/// specialized at the same arity from two call chains carried two different
/// index ids for the same `Array<double, Idx<3>>` -- distinct dedup keys but an
/// identical mangled name (a naive `mangleType` collapses every array to "T"),
/// which g++ rejects as a redefinition. Output is C++-identifier-safe.
let rec canonTypeKey (ty: IRType) : string =
    match ty with
    | IRTScalar ETFloat64 -> "double"
    | IRTScalar ETFloat32 -> "float"
    | IRTScalar ETInt64 -> "int64"
    | IRTScalar ETInt32 -> "int32"
    | IRTScalar ETNat32 -> "nat32"
    | IRTScalar ETNat64 -> "nat"
    | IRTScalar ETBool -> "bool"
    | IRTScalar ETString -> "string"
    | IRTScalar ETComplex64 -> "c64"
    | IRTScalar ETComplex128 -> "c128"
    // A spec NAME is built from this key (C++ identifier): a non-main
    // module's identity `A.P` sanitizes to `A__P` (D11).
    | IRTNamed n -> Blade.Types.TypeOrigins.cppName n
    | IRTUnit -> "unit"
    | IRTIdxTagged (inner, _) -> canonTypeKey inner
    | IRTUnitAnnotated (inner, _) -> canonTypeKey inner
    | IRTPoly (b, _) -> "poly_" + canonTypeKey b
    | IRTTuple ts -> "tup_" + (ts |> List.map canonTypeKey |> String.concat "_")
    | ArrayElem arr ->
        let symTag =
            function
            | SymNone -> "0" | SymSymmetric -> "s"
            | SymAntisymmetric -> "a" | SymHermitian -> "h"
            // The LEVEL LIST is part of a wreath class's identity, so this
            // monomorphization key has to carry it: [(2,+),(2,+)] and
            // [(2,-),(2,-)] are both Rank 4 and would otherwise share a
            // specialization. Rendered inline (w2p2p) rather than as a bare "w".
            | SymWreath -> "w"
        let idxKey (idx: IRIndexType) =
            let ext, levelTag =
                match idx.Extent with
                | IRLit (IRLitInt n) -> string n, ""
                | IROrbitClass (levels, n, _) ->
                    (match n with IRLit (IRLitInt v) -> string v | _ -> "d"),
                    (levels |> List.map (fun (r, p) -> $"""{r}{(if p then "p" else "m")}""")
                            |> String.concat "")
                // arguments of one call disagree on it (mergeSharedBinding)
                | e when isVaryingExtent e -> "v", ""
                | _ -> "d", ""
            $"r{idx.Rank}s{symTag idx.Symmetry}{levelTag}e{ext}"
        $"""arr_{(canonTypeKey arr.ElemType)}__{(arr.IndexTypes |> List.map idxKey |> String.concat "_")}"""
    // A FUNCTION bound to a variable (an arrow parameter's function instance,
    // TypeEnv.ArrowObligation): keyed by its signature, so two instances
    // taking different functions do not share a specialization.
    | FuncElem (args, ret) ->
        $"""fn_{(args |> List.map canonTypeKey |> String.concat "_")}__to_{(canonTypeKey ret)}"""
    | IRTInfer id -> $"v{id}"
    | _ -> "T"

/// The element a fold traverses, as far as the operand's own structure says (D4): its known type, or through an
/// elementwise abs (the real counterpart), sign, conjugate or math intrinsic of an operand whose element is known.
// WALKER: whitelist -- reads an operand's element through abs/neg/conj/math only; default None = "element unknown", safe
// because the caller then learns nothing (the kernel keeps the type the checker gave it)
let rec private foldOperandElem (a: IRExpr) : IRType option =
    let realOf (t: IRType) =
        match t with
        | IRTScalar ETComplex64 -> IRTScalar ETFloat32
        | IRTScalar ETComplex128 -> IRTScalar ETFloat64
        | t -> t
    match exprTypeIfKnown a with
    | Some (ArrayElem t) -> Some t.ElemType
    | Some (IRTScalar _ as t) -> Some t
    | _ ->
        match a with
        | IRUnaryOp (IRMath "abs", x) -> foldOperandElem x |> Option.map realOf
        | IRUnaryOp ((IRNeg | IRConj | IRMath _), x) -> foldOperandElem x
        | IRVar (_, ArrayElem t) -> Some t.ElemType
        | _ -> None
/// A declared generic function named at a CLOSED type of its own (hmValueRefRewrite).
/// Not a pack function: the name of an arity instance keeps the type of the pack
/// it came from (`Poly<T^1>`), which is no type of the instance's parameters.
let private closedUseOf (hmFuncMap: Map<IRId, IRFuncDef>) (e: IRExpr) : (IRFuncDef * IRType) option =
    match e with
    | IRVar (id, (FuncElem (ps, _) as own)) when not (ps |> List.exists _.IsIRTPoly) ->
        Map.tryFind id hmFuncMap
        |> Option.filter (fun f -> not (f.Name.StartsWith "__") && (collectInferIds own).IsEmpty)
        |> Option.map (fun f -> (f, own))
    | _ -> None

/// FUNCTION VALUES of HM-polymorphic functions (docs/plans/plan-call-judgment.md
/// section 9, F3/F7). Specialization is call-site driven, and a generic
/// function named WITHOUT being applied -- passed to a higher-order parameter
/// (`apply(idg, 2.0)`, `applyS(idg, "a")`) or composed (`sq >> idg`) -- was no
/// call site: no spec was requested, the open original survived to validation
/// (BL6001 "unresolved type variable"), or the checker had to bind the
/// declaration's own variables to the one use it could see. Each such
/// reference has a USE type fixed by its position, and that is a call site in
/// every sense the monomorphizer needs:
///   * an ARGUMENT, against the callee's parameter type at that position (the
///     callee's own bindings, learned from its other arguments, substituted
///     first, so `twice(idg, 2.0)` over `twice(g: (T) -> T, x: T)` works);
///   * the right operand of `l >> r`: r's parameter is l's return;
///   * the left operand: l's return is r's parameter.
/// A DECLARED function's name anywhere else -- a tuple member, a block's value, a
/// sort key, a stored binding -- carries the type of its own use (TypeCheckSupport.
/// instantiateGenericValueUse): closed, that type IS the instance.
/// `onRef hmId bindings` is asked for each such reference; it returns the
/// replacement (the spec's IRVar) or None. Collection passes a recorder
/// returning None; the rewrite passes the spec lookup.
let hmValueRefRewrite (hmFuncMap: Map<IRId, IRFuncDef>)
                      (onRef: IRId -> Map<int, IRType> -> IRExpr option)
                      (e: IRExpr) : IRExpr =
    let arrowOf (f: IRFuncDef) = mkFuncArrow (f.Params |> List.map _.Type) f.RetType
    let isHmRef (a: IRExpr) =
        match a with
        | IRVar (id, _) -> hmFuncMap.ContainsKey id
        | _ -> false
    let learn (hm: IRFuncDef) (expected: IRType) =
        unifyParamWithArg (arrowOf hm) expected Map.empty
    match closedUseOf hmFuncMap e with
    | Some (hm, own) -> onRef hm.Id (learn hm own) |> Option.defaultValue e
    | None ->
    match e with
    | IRApp (head, args, retTy) when args |> List.exists isHmRef ->
        let paramTys : IRType list option =
            match head with
            | IRVar (hid, _) when hmFuncMap.ContainsKey hid ->
                let hf = hmFuncMap[hid]
                if hf.Params.Length <> args.Length then None
                else
                    let hb =
                        List.zip hf.Params args
                        |> List.fold (fun acc (p, a) ->
                            if isHmRef a then acc
                            else
                                match hmArgType a with
                                | Some t -> unifyParamWithArg p.Type t acc
                                | None -> acc) Map.empty
                    Some (hf.Params |> List.map (fun p -> substTypeInIRType hb p.Type))
            | _ ->
                match exprTypeIfKnown head with
                | Some (FuncElem (ps, _)) -> Some ps
                | _ -> None
        match paramTys with
        | Some ps when ps.Length = args.Length ->
            let args' =
                List.zip args ps |> List.map (fun (a, pTy) ->
                    match a with
                    | IRVar (id, ownTy) when hmFuncMap.ContainsKey id ->
                        (match pTy, ownTy with
                         // The checker's own type of the reference, where the
                         // call decided all of it: the parameter's type here
                         // is learned from the OTHER arguments, which say
                         // nothing about a result variable of its own.
                         | _, FuncElem _ when (collectInferIds ownTy).IsEmpty ->
                             onRef id (learn (hmFuncMap[id]) ownTy) |> Option.defaultValue a
                         | FuncElem _, _ -> onRef id (learn (hmFuncMap[id]) pTy) |> Option.defaultValue a
                         // A parameter that does not NAME a function type
                         // (`function keep(f) = f`'s open `T`): the checker
                         // typed the reference at an instantiated copy its
                         // result's uses fixed, so its own type is the use.
                         | _, FuncElem _ -> onRef id (learn (hmFuncMap[id]) ownTy) |> Option.defaultValue a
                         | _ -> a)
                    | _ -> a)
            if List.forall2 (fun (x: IRExpr) y -> obj.ReferenceEquals (x, y)) args args' then e
            else withAppParts e (head, args', retTy)
        | _ -> e
    | IRCompose (l, r) when isHmRef l || isHmRef r ->
        let single (ps: IRType list) = match ps with [p] -> p | _ -> IRTTuple ps
        let r' =
            match r with
            | IRVar (rid, _) when hmFuncMap.ContainsKey rid ->
                (match exprTypeIfKnown l with
                 | Some (FuncElem (_, lRet)) ->
                     let hm = hmFuncMap[rid]
                     let b = unifyParamWithArg (single (hm.Params |> List.map _.Type)) lRet Map.empty
                     onRef rid b |> Option.defaultValue r
                 | _ -> r)
            | _ -> r
        let l' =
            match l with
            | IRVar (lid, _) when hmFuncMap.ContainsKey lid ->
                (match exprTypeIfKnown r' with
                 | Some (FuncElem (rps, _)) ->
                     let hm = hmFuncMap[lid]
                     let b = unifyParamWithArg hm.RetType (single rps) Map.empty
                     onRef lid b |> Option.defaultValue l
                 | _ -> l)
            | _ -> l
        if obj.ReferenceEquals (l, l') && obj.ReferenceEquals (r, r') then e else IRCompose (l', r')
    // A FOLD KERNEL (`reduce(xs, add)`): the checker typed the reference at an
    // instantiated copy of the signature, which the fold's element fixed
    // (TypeCheckInfer.inferReduceCore), so the reference's own type IS the use
    // type. Inside a still-generic body that type is open and the bindings
    // learned are not concrete; the fixpoint revisits the substituted spec body.
    | IRReduce (arr, IRVar (kid, (FuncElem (kps, _) as kTy)), init) when hmFuncMap.ContainsKey kid ->
        // A kernel type still open where the folded operand's element is concrete -- the real counterpart of a
        // generic element (`reduce(abs(b), (+))` over `b: T^1`, Subst.RealPartVar), which no parameter of the
        // enclosing spec names -- is the operand's element (D4).
        let kTy =
            match List.tryLast kps with
            | Some kElem when not (collectInferIds kTy).IsEmpty ->
                (match foldOperandElem arr with
                 | Some el when (collectInferIds el).IsEmpty ->
                     substTypeInIRType (unifyParamWithArg kElem el Map.empty) kTy
                 | _ -> kTy)
            | _ -> kTy
        (match onRef kid (learn (hmFuncMap[kid]) kTy) with
         | Some k' -> IRReduce (arr, k', init)
         | None -> e)
    | IRReduceCompute (comp, IRVar (kid, (FuncElem _ as kTy)), seed) when hmFuncMap.ContainsKey kid ->
        (match onRef kid (learn (hmFuncMap[kid]) kTy) with
         | Some k' -> IRReduceCompute (comp, k', seed)
         | None -> e)
    | _ -> e

/// `let g = total` -- a module-level ALIAS of an HM-polymorphic function. The
/// checker judges calls through the alias against the declaration
/// (calleeQuantifier follows the chain), but the IR call site names the
/// ALIAS's binding, which is no HM function, so no spec was requested and the
/// binding itself kept the open signature (BL6001 on `g`, `total`, and every
/// call). The alias is transparent: every reference is redirected to the
/// declaration (chains followed), and the binding -- a function value, which
/// no lane prints -- is removed. Runs over the whole program before the
/// merged HM pass, so the per-module binding counts that pass splits back on
/// are the post-removal ones.
/// `specialized` says which functions the pass about to run replaces by their
/// instances: those with a type variable (HM), or with a parameter pack (arity),
/// `let g = pk; g(3.0)` (gap G947). `capturing`: another name, inside a body, of a nested
/// function that captures goes too; what captured that name captures the function.
let private eliminateAliasesOf (specialized: IRFuncDef -> bool) (capturing: bool) (modules: IRModule list) : IRModule list =
    let hmIds =
        modules |> List.collect _.Functions |> List.filter specialized
        |> List.map (fun f -> (f.Id, f)) |> Map.ofList
    if hmIds.IsEmpty then modules
    else
        // Module-level `let g = total`, and the same alias bound INSIDE a
        // body (`{ let g = total; g(xs) }`, an IRLet) -- ids are
        // program-unique, so one map serves both.
        let localLets =
            let acc = System.Collections.Generic.List<IRId * IRId>()
            let scan (e: IRExpr) =
                iterIRExpr (fun n ->
                    match n with
                    | IRLet (id, IRVar (target, _), _) -> acc.Add((id, target))
                    | _ -> ()) e
            for m in modules do
                for f in m.Functions do scan f.Body
                for b in m.Bindings do scan b.Value
            List.ofSeq acc
        let direct =
            (modules |> List.collect _.Bindings
             |> List.choose (fun b ->
                 match b.Value with
                 | IRVar (target, _) -> Some (b.Id, target)
                 | _ -> None))
            @ localLets
            |> Map.ofList
        let rec resolve (fuel: int) (id: IRId) =
            if hmIds.ContainsKey id then Some id
            elif fuel <= 0 then None
            else Map.tryFind id direct |> Option.bind (resolve (fuel - 1))
        // A body-local let of a LIFTED LAMBDA (`let k = lambda(a) -> a * x`
        // lowers to the same IRLet shape) is not an alias to eliminate: the
        // lambda keeps its std::function-local form and its capture list, and
        // a generic one is cloned per specialization with its captures
        // substituted. Only a declared function (capture-free, user-named) is
        // made transparent from inside a body.
        let localIds = localLets |> List.map fst |> Set.ofList
        let declaredTarget (t: IRId) =
            let f = hmIds[t]
            (capturing || f.Captures.IsEmpty) && not (f.Name.StartsWith "__")
        let aliases =
            direct |> Map.toList
            |> List.choose (fun (bid, _) -> resolve 8 bid |> Option.map (fun t -> (bid, t)))
            |> List.filter (fun (bid, t) -> not (localIds.Contains bid) || declaredTarget t)
            |> Map.ofList
        if aliases.IsEmpty then modules
        else
            let redirect (e: IRExpr) =
                match e with
                | IRVar (id, t) when aliases.ContainsKey id ->
                    // (a value use keeps the type the checker gave THIS use, `ap(g, y)`:
                    // it is what hmValueRefRewrite specializes the declaration at)
                    let f = hmIds[aliases[id]]
                    match IR.stripUnits t with
                    | FuncElem (ps, _) when ps.Length = f.Params.Length -> IRVar (f.Id, t)
                    | _ -> IRVar (f.Id, mkFuncArrow (f.Params |> List.map _.Type) f.RetType)
                // A body-local alias: its references were redirected (the walk
                // is bottom-up, so the body is done), and the let goes.
                | IRLet (id, _, body) when aliases.ContainsKey id -> body
                | _ -> e
            // A lifted lambda that CAPTURED a body-local alias (`let t = total`
            // read inside a kernel) now names the function itself -- a
            // declared function is never a capture -- so the alias leaves its
            // capture list too (it would be forwarded by a name nothing binds).
            let dropAliasCaptures (f: IRFuncDef) =
                { f with
                    Captures =
                        f.Captures |> List.choose (fun c ->
                            match Map.tryFind c.Id aliases with
                            | None -> Some c
                            | Some t when hmIds[t].Captures.IsEmpty -> None
                            | Some t -> Some { c with Id = t; Name = hmIds[t].Name })
                        |> List.distinctBy _.Id }
            modules |> List.map (fun m ->
                { m with
                    // The removed top-level names stay KNOWN: `--print g`
                    // names a binding the source has (a function, which no
                    // lane prints), not a typo (CodeGen.genPrintStatements).
                    FunctionAliasNames =
                        m.Bindings
                        |> List.filter (fun b -> aliases.ContainsKey b.Id)
                        |> List.fold (fun acc b -> Set.add b.Name acc) m.FunctionAliasNames
                    Functions = m.Functions |> List.map (fun f -> dropAliasCaptures { f with Body = Blade.IRLift.mapWithTypeChannel redirect f.Body })
                    Bindings =
                        m.Bindings
                        |> List.filter (fun b -> not (aliases.ContainsKey b.Id))
                        |> List.map (fun b -> { b with Value = Blade.IRLift.mapWithTypeChannel redirect b.Value }) })

let eliminateGenericAliases (modules: IRModule list) : IRModule list = eliminateAliasesOf hasTypeVarsInParams false modules

/// A LIFTED CALLABLE THAT CAPTURED A NESTED FUNCTION A PASS REPLACES BY INSTANCES (`function
/// choose(z) = if big then ..`, a kernel or lambda calling `choose`) captured the
/// original, which is gone: its body now calls instances. What it must hand them is what
/// THEY capture (`big`), so each such capture (`isStale f c`) is replaced by the captures
/// of the instances the body names, transitively.
let private withInstanceCaptures (instanceById: Map<IRId, IRFuncDef>) (isStale: IRFuncDef -> CaptureInfo -> bool) (f: IRFuncDef) : IRFuncDef =
    let rec capturesOf (seen: Set<IRId>) (body: IRExpr) : CaptureInfo list =
        StackGuard.check "generic captures" Blade.Ast.noSpan
        collectVarRefsIR body |> Set.toList |> List.collect (fun id ->
            match Map.tryFind id instanceById with
            | Some s when not (seen.Contains id) ->
                (s.Captures |> List.filter (isStale s >> not)) @ capturesOf (seen.Add id) s.Body
            | _ -> [])
    let stale = isStale f
    if not (f.Captures |> List.exists stale) then f
    else
        let own = f.Params |> List.map _.VarId |> Set.ofList
        let kept = f.Captures |> List.filter (stale >> not)
        let gained = capturesOf (Set.singleton f.Id) f.Body |> List.filter (fun c -> not (own.Contains c.Id))
        { f with Captures = kept @ gained |> List.distinctBy _.Id }

/// The modules of a program as ONE, for a monomorphization driven by call sites:
/// a declaration of one module is called from another.
let private mergedModules (modules: IRModule list) : IRModule =
    { modules.Head with
        Functions = modules |> List.collect _.Functions
        Bindings = modules |> List.collect _.Bindings
        // (the side tables of every module: the reachability walk reads them)
        CompoundInits = modules |> List.fold (fun acc m -> m.CompoundInits |> Map.fold (fun a k v -> Map.add k v a) acc) Map.empty
        SparseInits = modules |> List.fold (fun acc m -> m.SparseInits |> Map.fold (fun a k v -> Map.add k v a) acc) Map.empty
        RandomInits = modules |> List.fold (fun acc m -> m.RandomInits |> Map.fold (fun a k v -> Map.add k v a) acc) Map.empty
        LetMutBinders = modules |> List.fold (fun acc m -> Set.union acc m.LetMutBinders) Set.empty
        DerivedFuncOrigins =
            modules |> List.fold (fun acc m ->
                m.DerivedFuncOrigins |> Map.fold (fun a k v -> Map.add k v a) acc) Map.empty }

/// The functions and bindings of `out`, a rewritten `mergedModules modules`, back in
/// their modules: a binding by its place (they are rewritten 1:1, in order), a
/// function by its id, a synthesized one with the function it came from (`originOf`)
/// or, without one, in the entry module.
let private splitModules (modules: IRModule list) (originOf: Map<IRId, IRId>) (out: IRModule) : IRModule list =
    let homeOf =
        modules
        |> List.mapi (fun i m -> m.Functions |> List.map (fun f -> (f.Id, i)))
        |> List.concat
        |> Map.ofList
    let lastIdx = modules.Length - 1
    let placementOf (f: IRFuncDef) =
        match Map.tryFind f.Id homeOf with
        | Some i -> i
        | None ->
            Map.tryFind f.Id originOf
            |> Option.bind (fun origin -> Map.tryFind origin homeOf)
            |> Option.defaultValue lastIdx
    let funcsByModule = out.Functions |> List.groupBy placementOf |> Map.ofList
    let mutable remainingBindings = out.Bindings
    modules
    |> List.mapi (fun i m ->
        let n = m.Bindings.Length
        let mine = remainingBindings |> List.truncate n
        remainingBindings <- remainingBindings |> List.skip (min n remainingBindings.Length)
        { m with
            Functions = Map.tryFind i funcsByModule |> Option.defaultValue []
            Bindings = mine })

/// `bindings` with every variable the checker DERIVED from a bound one (TypedProgram.DerivedTypeVars): the real
/// counterpart of a generic element, the element of a generic row. They are named by the relation itself, so no body has
/// to be read for them. A variable already bound keeps its binding.
let private bindDerivedVars (derived: Map<int, (int * DerivedKind) list>) (bindings: Map<int, IRType>) : Map<int, IRType> =
    if derived.IsEmpty then bindings
    else
        let rec cellsOf (kind: DerivedKind) (t: IRType) =
            match t with
            | IRTScalar et -> IRTScalar (derivedElem kind et)
            | IRTUnitAnnotated (inner, _) when kind = ComplexAngle -> cellsOf kind inner
            | IRTUnitAnnotated (inner, u) -> IRTUnitAnnotated (cellsOf kind inner, u)
            | ArrayElem arr -> mkArrayLike { arr with ElemType = cellsOf kind arr.ElemType; Identity = None }
            | t -> t
        let valueOf (kind: DerivedKind) (t: IRType) =
            match kind, stripUnits t with
            | (RealCounterpart | ComplexPart | ComplexAngle), _ -> Some (cellsOf kind t)
            | ElementOf, ArrayElem arr -> Some (stripUnits arr.ElemType)
            | ElementOf, _ -> None
            | CellOf, ArrayElem arr -> Some (stripUnits arr.ElemType)
            | CellOf, t -> Some t
        let rec from (b: Map<int, IRType>) (source: int) =
            match Map.tryFind source b, Map.tryFind source derived with
            | Some t, Some rs when (collectInferIds t).IsEmpty ->
                rs |> List.fold (fun b (r, kind) ->
                    match valueOf kind t with
                    | Some v when not (Map.containsKey r b) -> from (Map.add r v b) r
                    | _ -> b) b
            | _ -> b
        bindings |> Map.toList |> List.fold (fun b (v, _) -> from b v) bindings

/// Generate a specialized copy of a function for a given set of type-var
/// bindings. Substitutes types throughout params, return, and body, and
/// mangles the name to encode the binding pattern.
/// What the spec's INNER generic calls teach about the variables its body
/// carries beyond its own signature. A generic body calling a generic callee
/// with an argument the checker could not link to the callee's instantiated
/// copy (`m2(row: T^1) -> T^0 = tot(row) / extents(row)`, where tot's
/// parameter is already an array and m2's `T^1` is not yet shaped) types the
/// call's result -- and, through the body, m2's own return -- with the
/// CALLEE's declared variable. The spec's bindings never mention it, so every
/// instance of m2 carried tot's open variable (BL6001 at a second instance).
/// Here each inner call's argument types are concrete, so the callee's return
/// under them IS the call's result: the call's recorded type is matched
/// against it, as collectHMCallSiteReturnBindings does for the caller-side
/// variables at a module-level call. Iterated (a learned result can make the
/// next call's arguments concrete); only fully concrete teachings are kept,
/// and a variable already bound is never rebound.
let rec private learnFromInnerCallsAt (derived: Map<int, (int * DerivedKind) list>)
                                      (memo: System.Collections.Generic.Dictionary<string, Map<int, IRType>>)
                                      (depth: int) (func: IRFuncDef) (callables: Map<IRId, IRCallable>)
                                      (bindings: Map<int, IRType>) : Map<int, IRType> =
    let concrete (t: IRType) = Set.isEmpty (collectInferIds t)
    // The closures the body builds over its own parameters (and, transitively,
    // over theirs): an ARROW PARAMETER may be applied inside one
    // (`method_for(0..3) <@> lambda(i) -> c(i) * 2.0`), and its result
    // variable is then visible only in that callable's body.
    let closures =
        let paramIds = func.Params |> List.map _.VarId |> Set.ofList
        let found = System.Collections.Generic.List<IRCallable>()
        let seen = System.Collections.Generic.HashSet<IRId>()
        let rec scan (owners: Set<IRId>) (body: IRExpr) =
            iterIRExpr (fun e ->
                match e with
                | IRVar (id, _) when id <> func.Id && not (seen.Contains id) ->
                    (match Map.tryFind id callables with
                     | Some c when c.Captures |> List.exists (fun cap -> owners.Contains cap.Id) ->
                         seen.Add id |> ignore
                         found.Add c
                         scan (Set.union owners (c.Params |> List.map _.VarId |> Set.ofList)) c.Body
                     | _ -> ())
                | _ -> ()) body
        scan paramIds func.Body
        List.ofSeq found
    let pass (b: Map<int, IRType>) =
        let b = bindDerivedVars derived b
        let mutable acc = b
        // AN ARROW PARAMETER'S APPLICATION (TypeEnv.ArrowObligation): a call
        // in the generic declaration, its result typed by a variable no
        // argument mentions. Once the parameter's instance (a function -- an
        // array is handed to the declaration's array instance, TypeEnv.
        // ArrowVariant) is known, the result is the function's return.
        // A CHAINED application (`c(0)(1)`) is headed by the previous one,
        // whose result this same iteration learns first (fix re-substitutes).
        let learnArrowApp (e: IRExpr) =
            match e with
            | IRApp ((IRVar (_, headTy) | IRApp (_, _, headTy)), args, retTy) when not (concrete retTy) ->
                let res =
                    match headTy with
                    | FuncElem (ps, ret) when ps.Length = args.Length -> Some ret
                    | _ -> None
                match res with
                | Some r when concrete r ->
                    unifyParamWithArg retTy r Map.empty
                    |> Map.iter (fun k v ->
                        if not (acc.ContainsKey k) && concrete v then acc <- Map.add k v acc)
                | _ -> ()
            | _ -> ()
        for c in closures do
            iterIRExpr learnArrowApp (substTypeInIRExpr acc c.Body)
        iterIRExpr (fun e ->
            learnArrowApp e
            match e with
            | CallOfNamed (fid, _, args, retTy) when fid <> func.Id ->
                (match Map.tryFind fid callables with
                 | Some callee when (hasTypeVarsInParams callee || not (concrete retTy))
                                    && callee.Params.Length = args.Length ->
                     let cb =
                         List.zip callee.Params args
                         |> List.fold (fun m (p, a) ->
                             match hmArgType a with
                             | Some t -> unifyParamWithArg p.Type t m
                             | None -> m) Map.empty
                         |> bindDerivedVars derived
                     let ret = substTypeInIRType cb callee.RetType
                     // A RESULT ONLY THE CALLEE'S BODY DECIDES (D4): an arity
                     // instance's open result (`outer_arity_1`, its rank the
                     // instance's), or an element cast of a pack element's
                     // variable. Learn the callee at THIS call's bindings --
                     // what its own inner calls teach, recursively (arity
                     // instances bottom out at the scalar base arm) --
                     // memoized per (callee, bindings); a cycle (mutual
                     // recursion at one instance) sees only the call's own
                     // bindings, never loops.
                     let ret =
                         if concrete ret || depth >= 16 then ret
                         else
                             let key =
                                 cb |> Map.toList
                                 |> List.map (fun (k, t) -> $"{k}={canonTypeKey t}")
                                 |> String.concat ","
                                 |> fun s -> $"{callee.Id}|{s}"
                             let learned =
                                 match memo.TryGetValue key with
                                 | true, l -> l
                                 | _ ->
                                     memo[key] <- cb
                                     let l = learnFromInnerCallsAt derived memo (depth + 1) callee callables cb
                                     memo[key] <- l
                                     l
                             substTypeInIRType learned callee.RetType
                     if concrete ret then
                         unifyParamWithArg retTy ret Map.empty
                         |> Map.iter (fun k v ->
                             if not (acc.ContainsKey k) && concrete v then acc <- Map.add k v acc)
                 | _ -> ())
            | _ -> ()) (substTypeInIRExpr b func.Body)
        // A TYPE ONLY THE BODY DECIDES: a variable no argument mentions that
        // types a let-bound value or the function's result -- the element
        // cast `Float64(x)` over `x: T` (formalism 2.4), "T with element
        // Float64", whose shape is the instance's. Once the bindings above
        // make the value's type known (exprTypeIfKnown: a cast of a known
        // array is that array of the target), the variable is that type.
        let bodyNow = substTypeInIRExpr acc func.Body
        // exprTypeIfKnown plus the two shapes a generic body's element cast
        // builds once its operand is an array: the cast itself (the operand's
        // array with the target element, formalism 2.4) and that array beside
        // a scalar of its own element (`Float64(x) * 0.5`, the only array /
        // scalar mix the mixing rule admits). LOCAL to this learning step on
        // purpose: exprTypeIfKnown's HM call-site argument rule declines array
        // reconstruction (tests/Test_Shape.fs), and these answers are only
        // used to name a body-only variable, never to type an argument.
        // WALKER: evaluator -- array-instance types of cast/math/binop/outer/let built over a body; default exprTypeIfKnown e = the canonical node typing, safe because learnFrom then binds only concrete, not-yet-bound vars, None learns nothing
        let rec bodyTypeIfKnown (e: IRExpr) : IRType option =
            match e with
            | IRUnaryOp (IRCast (et, _), x) ->
                (match bodyTypeIfKnown x with
                 | Some (ArrayElem at) ->
                     let elem =
                         match getUnits at.ElemType with
                         | Some u -> IRTUnitAnnotated (IRTScalar et, u)
                         | None -> IRTScalar et
                     Some (mkArrayLike { at with ElemType = elem; Identity = None; IsVirtual = false })
                 | _ -> exprTypeIfKnown e)
            // A math intrinsic lifted over an array instance keeps the
            // array's shape (`Int64(floor(x))` over `x: T`: the cast's
            // operand is the floor, whose shape is x's). Only the SHAPE is
            // read off it -- the cast above replaces the element.
            | IRUnaryOp (IRMath _, x) ->
                (match bodyTypeIfKnown x with
                 | Some (ArrayElem _ as t) -> Some t
                 | _ -> exprTypeIfKnown e)
            | IRBinOp (IRElementwise, (IRAdd | IRSub | IRMul | IRDiv | IRMod), l, r, _) ->
                (match bodyTypeIfKnown l, bodyTypeIfKnown r with
                 | Some ((ArrayElem at) as aty), Some (AnyPrimElem e)
                 | Some (AnyPrimElem e), Some ((ArrayElem at) as aty)
                        when (match at.ElemType with AnyPrimElem ae -> ae = e | _ -> false) -> Some aty
                 | _ -> exprTypeIfKnown e)
            // A COMPARISON / LOGICAL op over an operand the instance made an
            // array is that array's shape of Bool (formalism 6.1: elementwise
            // at every rank) -- the result variable TypeCheck typed it with
            // (Subst.ElemBoolVar, the D1 ruling) is named here; lowering's
            // array-binop pass builds the Bool array after monomorphization.
            | IRBinOp (IRElementwise, (IREq | IRNeq | IRLt | IRLe | IRGt | IRGe | IRAnd | IROr), l, r, _) ->
                (match bodyTypeIfKnown l, bodyTypeIfKnown r with
                 | Some (ArrayElem at), _ | _, Some (ArrayElem at) ->
                     Some (mkArrayLike { at with ElemType = IRTScalar ETBool; Identity = None; IsVirtual = false })
                 | _ -> exprTypeIfKnown e)
            // `!` is the same (`let t = !(z > 1)`, gap G800).
            | IRUnaryOp (IRNot, x) ->
                (match bodyTypeIfKnown x with
                 | Some (ArrayElem at) ->
                     Some (mkArrayLike { at with ElemType = IRTScalar ETBool; Identity = None; IsVirtual = false })
                 | _ -> exprTypeIfKnown e)
            // AN OUTER PRODUCT (D4): rank A + rank B, the left element (the
            // arithmetic-outer convention; Bool for a comparison), axes the
            // left's then the right's. An array beside a scalar is that
            // array's shape (the scalar broadcasts). `head [*] outer(tail)`
            // at an arity instance, once the smaller instance is learned.
            | IRBinOp (IROuter, op, l, r, _) ->
                let elemOf (at: IRArrayType) =
                    if isCmpOrLogicalIROp op then IRTScalar ETBool else at.ElemType
                (match bodyTypeIfKnown l, bodyTypeIfKnown r with
                 | Some (ArrayElem la), Some (ArrayElem ra) ->
                     Some (mkArrayLike { la with IndexTypes = la.IndexTypes @ ra.IndexTypes
                                                 ElemType = elemOf la; Identity = None; IsVirtual = false })
                 | Some (ArrayElem at), Some (AnyPrimElem _)
                 | Some (AnyPrimElem _), Some (ArrayElem at) ->
                     Some (mkArrayLike { at with ElemType = elemOf at; Identity = None; IsVirtual = false })
                 | _ -> exprTypeIfKnown e)
            | IRLet (_, _, body) -> bodyTypeIfKnown body
            | _ -> exprTypeIfKnown e
        let learnFrom (declTy: IRType) (value: IRExpr) =
            if not (concrete declTy) then
                match bodyTypeIfKnown value with
                | Some t when concrete t ->
                    unifyParamWithArg declTy t Map.empty
                    |> Map.iter (fun k v ->
                        if not (acc.ContainsKey k) && concrete v then acc <- Map.add k v acc)
                | _ -> ()
        learnFrom (substTypeInIRType acc func.RetType) bodyNow
        iterIRExpr (fun e ->
            match e with
            | IRLet (id, value, body) ->
                let refTy : IRType option ref = ref None
                iterIRExpr (fun x ->
                    match x with
                    | IRVar (vid, t) when vid = id && refTy.Value.IsNone && not (concrete t) -> refTy.Value <- Some t
                    | _ -> ()) body
                refTy.Value |> Option.iter (fun t -> learnFrom t value)
            | _ -> ()) bodyNow
        acc
    let rec fix (b: Map<int, IRType>) (fuel: int) =
        let b' = pass b
        if fuel <= 0 || b'.Count = b.Count then b' else fix b' (fuel - 1)
    fix bindings 8

let private learnFromInnerCalls (derived: Map<int, (int * DerivedKind) list>) (func: IRFuncDef) (callables: Map<IRId, IRCallable>)
                                (bindings: Map<int, IRType>) : Map<int, IRType> =
    learnFromInnerCallsAt derived (System.Collections.Generic.Dictionary()) 0 func callables bindings

/// AN ARROW PARAMETER'S APPLICATION never meets an array here. TypeCheck leaves
/// an applied parameter generic (TypeEnv.ArrowObligation), and its application
/// is a CALL in the generic declaration; a call that hands it an array is a
/// call of the declaration's ARRAY INSTANCE instead (TypeEnv.ArrowVariant),
/// checked with the parameter typed as that array, so the application there
/// is a subscript from the start -- guarded, judged and lowered as one. A
/// specialization substituting an array for a still-applied variable would
/// be a call of an array (and an unchecked read if it were rewritten into a
/// subscript this late): refused as the internal error it is.
let internal refuseArrayApps (funcName: string) (e: IRExpr) : unit =
    iterIRExpr (fun e ->
        match e with
        | CallOfNamed (_, ArrayElem _, _, _) ->
            raise (Blade.Diagnostics.BladeDiagnosticException (Blade.Diagnostics.Codes.ice (
                $"'{funcName}': a specialization applies an array as a function -- an arrow parameter's array instance was not made at type checking (TypeEnv.ArrowVariant)")))
        | _ -> ()) e

/// `gram(x, x)` of one array is symmetric over a real element and Hermitian over a complex one. A generic body is
/// checked before its element is known, as symmetric, and every type built on that -- the function's result, a read's
/// mirror -- would drop the conjugate at a complex instance (`g(1, 0)` read as `g(0, 1)`). Refused by name, for a
/// sharing instance (`cross(z, z)`) too: a wrong number is the alternative.
let private refuseGenericHermitianGram (funcName: string) (bindings: Map<int, IRType>) (body: IRExpr) : unit =
    iterIRExpr (fun e ->
        match e with
        | IRGram (l, _, true) ->
            (match typeOf l with
             | ArrayElem a when not (collectInferIds a.ElemType).IsEmpty ->
                match stripUnits (substTypeInIRType bindings a.ElemType) with
                | IRTScalar (ETComplex64 | ETComplex128 as et) ->
                  let elem = castNameOf et
                  Blade.Failure.unsupported ($"`gram` of one array with itself, inside `{funcName}`, at elements of type {elem}: a function generic in the element "
                                             + $"type is checked as if the result were symmetric, and over {elem} it is Hermitian. Give the parameter its element type, "
                                             + $"`{elem}^2` or `Array<{elem} like I, J>`")
                | _ -> ()
             | _ -> ())
        | _ -> ()) body

let specializeHMFunction (derived: Map<int, (int * DerivedKind) list>) (func: IRFuncDef) (keyBindings: Map<int, IRType>) (builder: IRBuilder) (callables: Map<IRId, IRCallable>) : IRFuncDef * IRCallable list =
    // The spec is KEYED and NAMED by the call site's bindings; it is
    // SUBSTITUTED with those plus what its inner generic calls teach.
    let bindings = learnFromInnerCalls derived func callables keyBindings
    // A RESULT variable no parameter mentions and no call taught (the real counterpart of the element, `abs(x)` over
    // `x: T`, called where its result was still open -- a kernel body): the body, typed at the parameters, names it.
    let bindings =
        let retOpen = substTypeInIRType bindings func.RetType
        // An arity instance's result is decided by its own machinery (the arity-decided result, learnFromInnerCalls).
        if (collectInferIds retOpen).IsEmpty || func.Name.Contains "_arity_" then bindings
        else
            let bodyTy = typeOf (substTypeInIRExpr bindings func.Body)
            if (collectInferIds bodyTy).IsEmpty then unifyParamWithArg retOpen bodyTy bindings else bindings
    // A FOLD KERNEL typed at a variable no parameter mentions (the real counterpart of a generic element:
    // `reduce(abs(b), (+)) / x` over `b: T^1`, where the result does not name it either): the folded operand's
    // element, concrete at this instance, names it (D4).
    let bindings =
        if func.Name.Contains "_arity_" then bindings
        else
            let mutable learned = bindings
            let learn (e: IRExpr) =
                match e with
                | IRReduce (arr, IRVar (_, (FuncElem (kps, _) as kTy)), _)
                | IRReduceCompute (arr, IRVar (_, (FuncElem (kps, _) as kTy)), _) ->
                    let kTy = substTypeInIRType learned kTy
                    match List.tryLast kps with
                    | Some kElem when not (collectInferIds kTy).IsEmpty ->
                        match foldOperandElem arr with
                        | Some el when (collectInferIds el).IsEmpty ->
                            learned <- unifyParamWithArg (substTypeInIRType learned kElem) el learned
                        | _ -> ()
                    | _ -> ()
                | _ -> ()
            iterIRExpr learn (substTypeInIRExpr bindings func.Body)
            learned
    // A parameter whose type holds a varying extent is typed by its OWN
    // argument's shape; every other occurrence of the variable reads its
    // extent at run time.
    let ownTypes = func.Params |> List.mapi (fun pos p -> ownParamExtents pos (substTypeInIRType bindings p.Type))
    let ownTypeOf =
        List.zip func.Params ownTypes
        |> List.filter (fun (p, _) -> hasVaryingExtent (substTypeInIRType bindings p.Type))
        |> List.map (fun (p, t) -> (p.VarId, t))
        |> Map.ofList
    let bindings = bindings |> Map.map (fun _ t -> settleVarying t)
    let newParams =
        List.zip func.Params ownTypes |> List.map (fun (p, t) -> { p with Type = t; VarId = builder.FreshId() })
    // Rewrite body: substitute types AND remap old param VarIds to new ones
    let varIdRemap =
        List.zip func.Params newParams
        |> List.map (fun (oldP, newP) -> (oldP.VarId, newP.VarId))
        |> Map.ofList
    let bodyWithTypes = substTypes bindings func.Body
    refuseArrayApps func.Name bodyWithTypes
    refuseGenericHermitianGram func.SourceName bindings func.Body

    // Lifted lambdas capturing HM-polymorphic params must be cloned-and-
    // specialized alongside their enclosing function: the lambda lives in
    // `module.Functions`, so the `mapIRExpr` walk over `bodyWithTypes` only
    // reaches an `IRVar(lambdaId, _)` reference -- its own body and
    // Captures.Type still hold the unsubstituted T, and Captures.Id still
    // points at the pre-spec function's param VarIds, failing validation
    // (dangling VarId, unresolved IRTInfer). Fix: for each lifted callable
    // the body references whose captures intersect this function's params,
    // clone it -- fresh ids for its own params, captures' Ids/types remapped
    // via `varIdRemap`/`bindings`, body's IRVar refs via the combined map.
    // The original lambda stays in module.Functions unchanged.
    let origParamIds = func.Params |> List.map _.VarId |> Set.ofList
    // A NESTED FUNCTION BELONGS TO THIS INSTANCE when it captures one of this
    // function's parameters, a value typed at one of its variables, or another
    // nested function that does (`m(z) = n(z)` over `n(z) = z + q`): applied or
    // not, it is cloned, once per instance. A clone whose OWN variables are still
    // open is a generic function like any other: its calls specialize it
    // (monomorphizeHMFunctions adds it to the generic functions).
    let ownVars =
        func.Params |> List.fold (fun s p -> Set.union s (collectInferIds p.Type)) (keyBindings |> Map.toSeq |> Seq.map fst |> Set.ofSeq)
    let rec ofThisInstance (seen: Set<IRId>) (c: IRCallable) : bool =
        let mentions (t: IRType) = not (Set.isEmpty (Set.intersect ownVars (collectInferIds t)))
        c.Id <> func.Id
        && (c.Captures |> List.exists (fun cap ->
                origParamIds.Contains cap.Id || mentions cap.Type
                || (not (seen.Contains cap.Id)
                    && Map.tryFind cap.Id callables |> Option.exists (ofThisInstance (seen.Add cap.Id)))))
    let lambdaClones = System.Collections.Generic.Dictionary<IRId, IRCallable>()
    // Ids applied directly in a body (heads of IRApp). These go through the
    // module-level call-site rewrite + memoized spec path, so we must NOT
    // clone them into this parent -- doing so would bypass spec dedup and
    // leave any inner HM calls in the clone unrewritten. Computed per body,
    // since the discovery walk below visits clone bodies too.
    let appliedIdsOf (body: IRExpr) =
        let acc = System.Collections.Generic.HashSet<IRId>()
        Blade.IRLift.iterIRExprAndExtents (fun e ->
            match e with
            | CallOfNamed (id, _, _, _) -> acc.Add id |> ignore
            | _ -> ()) body
        acc
    // Ids passed as a direct ARGUMENT or composed (`applyG(toint, x)`, `f >>
    // toint`): hmValueRefRewrite treats those references as call sites and
    // specializes them at the use type, through the same memoized spec path
    // as an application -- so they are not cloned either. Cloning one with
    // THIS function's bindings (which never mention the referenced function's
    // own variables) produced `toint_HM_<id>` still carrying toint's open
    // variable (BL6001) when a generic body passed a generic function on.
    let valueRefIdsOf (body: IRExpr) =
        let acc = System.Collections.Generic.HashSet<IRId>()
        Blade.IRLift.iterIRExprAndExtents (fun e ->
            match e with
            | IRApp (_, args, _) ->
                for a in args do
                    match a with
                    | IRVar (id, _) -> acc.Add id |> ignore
                    | _ -> ()
            | IRCompose (l, r) ->
                for a in [ l; r ] do
                    match a with
                    | IRVar (id, _) -> acc.Add id |> ignore
                    | _ -> ()
            // ...and a FOLD KERNEL (`reduce(xs, add)` in a generic body), which
            // hmValueRefRewrite specializes at its use type the same way.
            | IRReduce (_, IRVar (id, _), _)
            | IRReduceCompute (_, IRVar (id, _), _) -> acc.Add id |> ignore
            // ...and a declared function's name at a closed type of its own.
            | _ -> closedUseOf callables e |> Option.iter (fun (f, _) -> acc.Add f.Id |> ignore)) body
        acc
    let needsClone (appliedIds: System.Collections.Generic.HashSet<IRId>)
                   (valueRefIds: System.Collections.Generic.HashSet<IRId>)
                   (enclosingRemap: Map<IRId, IRId>) (c: IRCallable) : bool =
        // (a) closures of this instance (ofThisInstance), or (b)
        // HM-polymorphic callables referenced as first-class values (e.g. an
        // operator-section lambda passed as a `reduce` kernel): the
        // module-level pass drops every un-applied HM function, so without a
        // clone the spec body would reference a deleted id. Applied HM
        // callees are excluded -- they specialize via the normal spec path --
        // and so is a value reference in argument / composition position
        // whose signature variables THIS spec's bindings do not mention: the
        // clone would substitute nothing (see valueRefIdsOf).
        let sigVars =
            Set.union (c.Params |> List.fold (fun s p -> Set.union s (collectInferIds p.Type)) Set.empty)
                      (collectInferIds c.RetType)
        let viaValueRef =
            valueRefIds.Contains c.Id && (sigVars |> Set.forall (fun v -> not (bindings.ContainsKey v)))
        ofThisInstance (Set.singleton c.Id) c
        // (c) closures capturing a PARAMETER of an enclosing lambda that was
        // itself cloned, i.e. rebound under a fresh id (`enclosingRemap`, see
        // the worklist below). Without a clone the inner closure, which is
        // otherwise concrete and would never be cloned, keeps capturing the
        // original lambda's id from inside the clone's body
        // (sql-group-by/034's zip kernel capturing the frequency lambda's `f`).
        // Gated like (b): an inner callable that is HM-polymorphic in its OWN
        // signature and is applied / passed as a value goes through the
        // memoized spec path, which these bindings would not specialize.
        || (c.Captures |> List.exists (fun cap -> enclosingRemap.ContainsKey cap.Id)
            && not (hasTypeVarsInSignature c && (appliedIds.Contains c.Id || viaValueRef)))
        || (hasTypeVarsInSignature c && not (appliedIds.Contains c.Id) && not viaValueRef)
    // Walk bodyWithTypes to identify referenced lambdas needing clones --
    // TRANSITIVELY. A lifted kernel can reference a SECOND callable as a value
    // (`__lambda_49`'s broadcast body holding `__lambda_48`), and that second
    // one is visible only from inside the first one's body. Scanning the
    // parent's body alone left it uncloned while the module-level filter
    // dropped it for having type vars in its params, so the clone referenced a
    // deleted id -- BL6001 "dangling VarId reference: v48" on `functions/055`.
    // Worklist over clone bodies, terminating because `lambdaClones` is keyed
    // by ORIGINAL id and each id is cloned at most once.
    //
    // Each queued body carries the PARAM REMAPS OF THE CLONES ENCLOSING IT
    // (empty for the function body itself). A closure discovered inside a
    // clone's body sits lexically inside that lambda and may capture its
    // PARAMETER (`frs <@> lambda(f) -> { ... method_for(...) <@> lambda(w) ->
    // B(w(0)) + f }`, loops/158): the enclosing clone rebinds `f` under a
    // fresh id, so the inner closure must be cloned too (needsClone (c)) and
    // its capture and body must follow the new id. Remapping through
    // `varIdRemap` alone (the FUNCTION's params) left the inner callable
    // capturing the ORIGINAL lambda's id -- a capture that names nothing in
    // scope. The compiled lane forwards captures by NAME and never noticed; the
    // interpreter resolves them by id and could not ("kernel capture 'f' not
    // resolvable by id", BL8004 unbound variable).
    //
    // SCOPED to the lexical chain, never pooled across the worklist: distinct
    // callables can share param VarIds (shape-monomorphized copies do), so a
    // remap learned from one clone must not leak into an unrelated one -- and
    // a callable's OWN fresh params always win over an inherited entry.
    let pendingBodies = System.Collections.Generic.Queue<IRExpr * Map<IRId, IRId>>()
    pendingBodies.Enqueue ((bodyWithTypes, Map.empty))
    while pendingBodies.Count > 0 do
        let (scanBody, enclosingRemap) = pendingBodies.Dequeue()
        let appliedIds = appliedIdsOf scanBody
        let valueRefIds = valueRefIdsOf scanBody
        // (the type channel too: a length can be written with a nested function
        // or a parameter, `0..m(k)`)
        Blade.IRLift.iterIRExprAndExtents (fun e ->
             match e with
             | IRVar (id, _) when callables.ContainsKey id && not (lambdaClones.ContainsKey id) ->
                 let lam = callables[id]
                 if needsClone appliedIds valueRefIds enclosingRemap lam then
                     let cloneId = builder.FreshId()
                     // Clone lambda's own params with fresh VarIds (independent
                     // of the parent's param remap). The combined remap
                     // covers both parent's captures-as-our-captures and
                     // our local params.
                     let paramRemap =
                         lam.Params |> List.map (fun p -> (p.VarId, builder.FreshId())) |> Map.ofList
                     // `addAll acc m`: m's entries win. This callable's own
                     // params win over the enclosing clones'; the function's
                     // param remap wins over both, as it always has.
                     let addAll (acc: Map<IRId, IRId>) (m: Map<IRId, IRId>) =
                         m |> Map.fold (fun a k v -> Map.add k v a) acc
                     let innerRemap = addAll enclosingRemap paramRemap
                     let combinedRemap = addAll innerRemap varIdRemap
                     // Names, and the lengths in types, are renamed in one walk: a length
                     // written with a renamed parameter follows it.
                     let renameExpr, renameTy =
                         Blade.IRLift.rewriterWithTypeChannel (fun e2 ->
                             match e2 with
                             | IRVar (id2, ty) when combinedRemap.ContainsKey id2 ->
                                 IRVar (combinedRemap[id2], Map.tryFind id2 ownTypeOf |> Option.defaultValue ty)
                             | _ -> e2)
                     let newCaps =
                         lam.Captures |> List.map (fun cap ->
                             let newId =
                                 match Map.tryFind cap.Id varIdRemap with
                                 | Some n -> n
                                 | None ->
                                     match Map.tryFind cap.Id enclosingRemap with
                                     | Some n -> n
                                     | None -> cap.Id
                             { cap with Id = newId
                                        Type = Map.tryFind cap.Id ownTypeOf |> Option.defaultWith (fun () -> renameTy (substTypeInIRType bindings cap.Type)) })
                     let newParams' =
                         lam.Params |> List.map (fun p ->
                             { p with VarId = paramRemap[p.VarId]
                                      Type = renameTy (substTypeInIRType bindings p.Type) })
                     let substBody = substTypes bindings lam.Body
                     refuseArrayApps lam.Name substBody
                     refuseGenericHermitianGram func.SourceName bindings lam.Body
                     let newBody = renameExpr substBody
                     let newRet = renameTy (substTypeInIRType bindings lam.RetType)
                     let clone =
                         { lam with
                             Id = cloneId
                             Name = $"{lam.Name}_HM_{cloneId}"
                             Params = newParams'
                             Captures = newCaps
                             Body = newBody
                             RetType = newRet }
                     lambdaClones[id] <- clone
                     pendingBodies.Enqueue ((newBody, innerRemap))
             | _ -> ()) scanBody

    // Point every reference at the CLONE. The parent's body needs its param
    // remap as well; clone bodies already had theirs applied at construction,
    // and only need the callable-id redirect -- but they DO need it, or a
    // clone keeps calling the about-to-be-deleted original (the other half of
    // the `functions/055` dangle).
    let redirectToClones (e: IRExpr) =
        match e with
        | IRVar (id, _) when lambdaClones.ContainsKey id ->
            let clone = lambdaClones[id]
            let funcTy = mkFuncArrow (clone.Params |> List.map _.Type) clone.RetType
            IRVar (clone.Id, funcTy)
        | _ -> e
    // (in the lengths types carry too: `0..extents(x)[0]` names the parameter)
    let renameExpr, renameTy =
        Blade.IRLift.rewriterWithTypeChannel (fun e ->
            match e with
            | IRVar (id, ty) when varIdRemap.ContainsKey id ->
                IRVar (varIdRemap[id], Map.tryFind id ownTypeOf |> Option.defaultValue ty)
            | _ -> redirectToClones e)
    let bodyRewritten = renameExpr bodyWithTypes
    let newParams = newParams |> List.map (fun p -> { p with Type = renameTy p.Type })
    let newRetType = renameTy (substTypeInIRType bindings func.RetType)
    for kv in lambdaClones |> Seq.toList do
        let c = kv.Value
        let redirectExpr, redirectTy = Blade.IRLift.rewriterWithTypeChannel redirectToClones
        lambdaClones[kv.Key] <-
            { c with Body = redirectExpr c.Body
                     RetType = redirectTy c.RetType
                     Params = c.Params |> List.map (fun p -> { p with Type = redirectTy p.Type })
                     Captures = c.Captures |> List.map (fun cap -> { cap with Type = redirectTy cap.Type }) }
    // Name-mangle by binding signature, using the occurrence-id-independent
    // canonTypeKey so the emitted name matches the HM dedup key exactly (arrays
    // don't collapse to a colliding "T"; see canonTypeKey).
    let suffix =
        keyBindings
        |> Map.toList
        |> List.sortBy fst
        |> List.map (fun (id, ty) -> $"_{id}_{canonTypeKey ty}")
        |> String.concat ""
    let spec =
        { func with
            Id = builder.FreshId()
            Name = $"{func.Name}_HM{suffix}"
            Params = newParams
            RetType = newRetType
            Body = bodyRewritten
            // A spec's captures carry types too (a lifted callable applied
            // directly is specialized here rather than cloned): substituted
            // with THIS spec's bindings, since the module-level pass can only
            // substitute the bindings that agree across every instance.
            Captures = func.Captures |> List.map (fun c -> { c with Type = substTypeInIRType bindings c.Type }) }
    let clonesList = lambdaClones.Values |> List.ofSeq
    (spec, clonesList)

/// Driver: monomorphize all HM-polymorphic functions in a module.
///
/// An *iterative* fixpoint, not single-pass: specialization can expose new
/// concrete types (specializing `twiceId(x: T) -> T = id(id(x))` with
/// `T -> Int64` makes the inner `id(x)` call's arg concrete, licensing
/// `id`'s own specialization). A single pass would see `id(x)`'s arg as
/// still-abstract `IRTInfer 10001`. The loop runs until no new
/// (funcId, bindings) keys appear.
///
/// Also (a) substitutes call-site-learned bindings into a binding's
/// *declared type* (TypeCheck leaves it `IRTInfer N` when the call site's
/// return was polymorphic), and (b) substitutes types throughout each spec
/// body so it's free of `IRTInfer`.
/// AN ARITY-DECIDED RESULT, JUDGED AT ITS CALL (D4). A pack function whose
/// result TypeCheck left open (its rank is the instance's: `head [*]
/// outer(tail)`) has each instance's result learned from the instance's body
/// (learnFromInnerCalls). Two ways that can fail, both refused (BL3009) rather
/// than handed to the back end as a value of the wrong rank:
///   * the instance's result could not be learned (a same-arity recursion
///     whose base arm sits behind a run-time guard) -- falling back to the
///     declaration's type would truncate it;
///   * the CALL was typed at another rank before the instance existed -- a
///     subscript or intrinsic applied to the open result at type checking
///     shapes it as the smallest array it could be.
let internal arityResultClash (span: Blade.Ast.Span) (origFunc: IRFuncDef) (spec: IRFuncDef) (callRetTy: IRType) : unit =
    if origFunc.Name.Contains "_arity_" then
        let paramIds =
            origFunc.Params |> List.fold (fun s p -> Set.union s (collectInferIds p.Type)) Set.empty
        let bodyOnly = collectInferIds origFunc.RetType |> Set.exists (fun v -> not (paramIds.Contains v))
        if bodyOnly then
            let n = origFunc.Params.Length
            let what = $"`{origFunc.SourceName}` at {n} pack element" + (if n = 1 then "" else "s")
            let rankOf (t: IRType) =
                match IR.stripUnits t with
                | ArrayElem a -> a.IndexTypes |> List.sumBy (fun ix -> max 1 ix.Rank)
                | _ -> 0
            let fail (msg: string) =
                raise (Blade.Diagnostics.BladeDiagnosticException (
                        Blade.Diagnostics.mkError "BL3009" Blade.Diagnostics.PhTypes span msg))
            if not (Set.isEmpty (collectInferIds spec.RetType)) then
                fail ($"the result of {what} has a rank only its instance decides (formalism 8.2), and this "
                      + "instance's body does not decide it -- its result reaches no arm a smaller instance or a "
                      + "base case types. Declare the function's return type (`-> T^k`) or give the recursion a "
                      + "literal-arity base arm")
            elif (match IR.stripUnits callRetTy with ArrayElem _ | IRTScalar _ -> true | _ -> false)
                 && rankOf callRetTy <> rankOf spec.RetType then
                fail ($"the result of {what} is a rank-{rankOf spec.RetType} value (its rank is decided per "
                      + $"instance, formalism 8.2), but this program uses it as rank {rankOf callRetTy}: a "
                      + "subscript or intrinsic applied to the result typed it before the instance existed. "
                      + "Annotate the binding with the instance's type (`let o: Array<...> = "
                      + $"{origFunc.SourceName}(..)`)")

let monomorphizeHMFunctions (derived: Map<int, (int * DerivedKind) list>) (modul: IRModule) (builder: IRBuilder) : IRModule =
    // 1. Identify functions with type vars in signature
    // Only functions with type vars in their PARAMETERS get dropped-and-
    // specialized per call site. Return-only-type-var functions (e.g. a former
    // kernel `lambda(x) -> hmHelper(x)` whose params are concrete but whose
    // return echoes the helper's abstract return) stay in newFunctions, where
    // their body is call-site-rewritten and their return type substituted.
    let declaredHmFuncs = modul.Functions |> List.filter hasTypeVarsInParams
    if declaredHmFuncs.IsEmpty then modul
    else
    // The generic functions of the program: the declared ones, and the clones of
    // nested functions an instance of their enclosing function made that are
    // generic in variables of their own (specializeHMFunction, ofThisInstance).
    let genericFuncs = System.Collections.Generic.List<IRFuncDef>(declaredHmFuncs)
    let mutable genericMap = declaredHmFuncs |> List.map (fun f -> (f.Id, f)) |> Map.ofList

    // 2. Iterate to fixpoint: each round inspects the original module's
    //    expressions AND earlier-round spec bodies (an HM call's arg types
    //    may only become concrete after substitution). Keyed by (funcId,
    //    canonical (varId, type-key) list) -- occurrence-id-independent
    //    (canonTypeKey), so the same specialization from two differently-
    //    numbered call chains dedups to one spec.
    let mutable specMap : Map<IRId * (int * string) list, IRFuncDef> = Map.empty
    // Cloned lambdas accumulated across spec generation.
    // See specializeHMFunction's clone logic.
    let lambdaClones = System.Collections.Generic.List<IRCallable>()
    // EMISSION ORDER for the functions this pass synthesizes, keyed on the
    // ORIGIN they were derived from (IRModule.DerivedFuncOrigins; the rule and
    // its rationale live at CodeGen.emissionOrderedItems). Shape
    // monomorphization has always registered its copies; HM specs and their
    // lambda clones did not, and their freshly-minted ids sort after every
    // call site that names them. That is invisible while the caller is a
    // namespace-scope C++ function -- a forward declaration covers it -- and
    // FATAL once the caller is one of the `std::function` locals
    // `computeMainLocalFuncIds` puts inside main(), which get no forward
    // declaration: "'family_spectra_HM_...' was not declared in this scope".
    // Measured on examples/lswosa.blade, whose whole call chain is main-local
    // (it captures module bindings) and HM-specialized at every level.
    let mutable derivedOrigins : Map<IRId, IRId> = Map.empty
    let mutable changed = true
    let mutable iterationGuard = 0
    let MAX_ITERATIONS = 16  // pathological safety net; real programs converge in 2-3
    while changed && iterationGuard < MAX_ITERATIONS do
        changed <- false
        iterationGuard <- iterationGuard + 1
        let hmFuncMap = genericMap

        // Sources of call sites: original module + already-generated specs.
        // Spec bodies need scanning because an outer spec's body, after type
        // substitution, may contain HM calls with newly-concrete arg types.
        let sitesFromFuncs =
            modul.Functions |> List.collect (fun f -> collectHMCallSites hmFuncMap f.Body)
        let sitesFromBindings =
            modul.Bindings |> List.collect (fun b -> collectHMCallSites hmFuncMap b.Value)
        let sitesFromSpecs =
            specMap |> Map.toList
                    |> List.collect (fun (_, spec) -> collectHMCallSites hmFuncMap spec.Body)
        // AND CLONE BODIES, for the same reason spec bodies are scanned. A
        // lifted kernel that calls an HM helper (`lambda(trow, srow) ->
        // hanning((trow, srow), ..)`) is cloned-and-substituted alongside its
        // enclosing spec, and only in the CLONE do that inner call's argument
        // types become concrete -- in the original the helper's own signature
        // vars are still bound to the enclosing function's vars. Without this
        // source the helper's concrete specialization was never requested, the
        // clone kept calling the (about-to-be-dropped) abstract original, and
        // its still-open var reached the validator as BL6001. Measured on
        // `examples/lswosa.blade`: `family_spectra`'s grid kernel, calling
        // `hanning` and `wosa_lsdft`.
        let sitesFromClones =
            lambdaClones |> Seq.collect (fun c -> collectHMCallSites hmFuncMap c.Body) |> List.ofSeq
        // Generic functions named as VALUES (hmValueRefRewrite): arguments to
        // higher-order parameters and composition operands.
        let valueSites =
            let acc = System.Collections.Generic.List<IRId * (int * IRType) list>()
            let record (id: IRId) (b: Map<int, IRType>) =
                acc.Add((id, b |> Map.toList |> List.sortBy fst)); None
            let scan (body: IRExpr) = Blade.IRLift.iterIRExprAndExtents (fun n -> hmValueRefRewrite hmFuncMap record n |> ignore) body
            for f in modul.Functions do scan f.Body
            for b in modul.Bindings do scan b.Value
            for (_, spec) in Map.toList specMap do scan spec.Body
            for c in lambdaClones do scan c.Body
            List.ofSeq acc
        // Dedup on the SPEC KEY (the canonTypeKey string form), not on raw
        // `IRType` trees: `List.distinct` had to structurally hash and compare
        // whole type trees -- extent expressions included -- once per call site
        // per fixpoint round. The key is what the loop body already computes and
        // what `specMap` is keyed on, so deduping on it is behaviour-preserving:
        // two sites sharing a key would have had the second one skipped by the
        // `Map.containsKey key specMap` test anyway, and `distinctBy` keeps the
        // same (first) occurrence `List.distinct` did. `allConcrete` and
        // `paramVarsCovered` are both functions of the key alone -- an `IRTInfer
        // n` renders as `vn` and nothing else does -- so key-equal sites never
        // disagree about whether they are specializable.
        let uniqueSites =
            (sitesFromFuncs @ sitesFromBindings @ sitesFromSpecs @ sitesFromClones @ valueSites)
            |> List.map (fun (funcId, sortedBindings) ->
                ((funcId, sortedBindings |> List.map (fun (id, ty) -> (id, canonTypeKey ty))),
                 (funcId, sortedBindings)))
            |> List.distinctBy fst

        for (key, (funcId, sortedBindings)) in uniqueSites do
            // Only generate specs whose bindings are entirely concrete. A
            // self-binding like (10001, IRTInfer 10002) means the call site
            // was inside a still-abstract context; the fixpoint revisits it
            // after the surrounding spec is generated and its types become
            // concrete.
            let allConcrete =
                sortedBindings |> List.forall (fun (_, v) ->
                    match v with IRTInfer _ -> false | _ -> true)
            // Also require the call site to have resolved every type var in
            // the callee's PARAMETERS -- an empty/partial binding means the
            // call sits inside a still-abstract enclosing function (e.g. a
            // pack element's not-yet-concrete type); the fixpoint revisits
            // once the enclosing function is specialized.
            let origFunc = hmFuncMap[funcId]
            let paramVarIds =
                origFunc.Params
                |> List.fold (fun s p -> Set.union s (collectInferIds p.Type)) Set.empty
            let boundIds = sortedBindings |> List.map fst |> Set.ofList
            let paramVarsCovered =
                paramVarIds |> Set.forall (fun id -> Set.contains id boundIds)
            if allConcrete && paramVarsCovered && not (Map.containsKey key specMap) then
                let bindingMap = sortedBindings |> Map.ofList
                let availableCallables =
                    modul.Functions @ (genericFuncs |> List.ofSeq) @ (lambdaClones |> List.ofSeq)
                    |> List.map (fun f -> (f.Id, f))
                    |> Map.ofList
                // A RESULT variable no parameter mentions (the real counterpart of the element, abs(x) over x: T,
                // the checker's Subst.RealPartVar) is decided by the call: its concrete result type names it. Learned
                // for the substitution only, never the key (the arguments decide it).
                let bindingMap =
                    let retOpen = substTypeInIRType bindingMap origFunc.RetType
                    if (collectInferIds retOpen).IsEmpty || origFunc.Name.Contains "_arity_" then bindingMap
                    else
                        let mutable learned = bindingMap
                        let learn (e: IRExpr) =
                            match e with
                            | CallOfNamed (fid, _, args, retTy) when fid = funcId && args.Length = origFunc.Params.Length
                                                                    && (collectInferIds retTy).IsEmpty ->
                                let b =
                                    List.zip origFunc.Params args
                                    |> List.fold (fun m (p, a) ->
                                        match hmArgType a with
                                        | Some t -> unifyParamWithArg p.Type t m
                                        | None -> m) Map.empty
                                if b.Count = bindingMap.Count && Map.forall (fun k v -> Map.tryFind k bindingMap |> Option.map canonTypeKey = Some (canonTypeKey v)) b then
                                    learned <- unifyParamWithArg retOpen retTy learned
                            | _ -> ()
                        modul.Functions |> List.iter (fun f -> iterIRExpr learn f.Body)
                        modul.Bindings |> List.iter (fun b -> iterIRExpr learn b.Value)
                        learned
                let (spec, clones) = specializeHMFunction derived origFunc bindingMap builder availableCallables
                specMap <- Map.add key spec specMap
                let genericClones, plainClones = clones |> List.partition hasTypeVarsInParams
                lambdaClones.AddRange(plainClones)
                genericFuncs.AddRange(genericClones)
                for c in genericClones do genericMap <- Map.add c.Id c genericMap
                // Both the spec and every lambda it cloned belong at the
                // ORIGIN's program point: the spec replaces calls the origin
                // served, and the clones are referenced only from the spec.
                // (The origin of a generic clone's instance is the clone's own.)
                let origin = Map.tryFind origFunc.Id derivedOrigins |> Option.defaultValue origFunc.Id
                derivedOrigins <- Map.add spec.Id origin derivedOrigins
                for c in clones do
                    derivedOrigins <- Map.add c.Id origin derivedOrigins
                changed <- true
    let hmFuncs = List.ofSeq genericFuncs
    let hmFuncMap = genericMap
    let hmFuncIdSet = hmFuncs |> List.map _.Id |> Set.ofList

    // The declaration a call being rewritten sits in, for the span of an
    // arity-decided result's refusal (arityResultClash).
    let mutable clashSpan = Blade.Ast.noSpan
    // 3. Build the call-site rewriter using the now-frozen specMap.
    //    Same logic as before, but operating against a complete spec map.
    let rewriteCallSite e =
        match e with
        | CallOfNamed (funcId, _, args, _) when hmFuncMap.ContainsKey funcId ->
            let func = hmFuncMap[funcId]
            let bindings =
                if args.Length <> func.Params.Length then Map.empty
                else
                    List.zip func.Params args
                    |> List.fold (fun acc (p, arg) ->
                        match hmArgType arg with
                        | Some argTy -> unifyParamWithArg p.Type argTy acc
                        | None -> acc) Map.empty
            let sortedBindings = bindings |> Map.toList |> List.sortBy fst
            let key = (funcId, sortedBindings |> List.map (fun (id, ty) -> (id, canonTypeKey ty)))
            match Map.tryFind key specMap with
            | Some spec ->
                arityResultClash clashSpan func spec (match e with IRApp (_, _, t) -> t | _ -> spec.RetType)
                withAppParts e (IRVar (spec.Id, mkFuncArrow (spec.Params |> List.map _.Type) spec.RetType),
                                args, spec.RetType)
            | None -> e
        | _ -> e
    let specRef (id: IRId) (b: Map<int, IRType>) : IRExpr option =
        let key = (id, b |> Map.toList |> List.sortBy fst |> List.map (fun (k, ty) -> (k, canonTypeKey ty)))
        Map.tryFind key specMap
        |> Option.map (fun spec -> IRVar (spec.Id, mkFuncArrow (spec.Params |> List.map _.Type) spec.RetType))
    let rewriteCallSite e = rewriteCallSite e |> hmValueRefRewrite hmFuncMap specRef

    // 4. Build a *global*, conflict-free type-var binding map for the whole
    //    module: a downstream binding like `let r = result(0)` references
    //    the same IRTInfer N as the upstream `let result = arr_id(xs)`
    //    (TypeCheck propagates a polymorphic return through dependents
    //    without generalizing top-level functions), so per-binding-local
    //    substitution alone wouldn't fix r.Type. If the same ID binds to
    //    different concrete types at different call sites, drop it from the
    //    global map -- the per-call-site rewrite still produces the right
    //    specs, and the per-binding fallback covers r.Type.
    let collectAllBindingsFromExpr (expr: IRExpr) : (int * IRType) list =
        let calleeSide =
            collectHMCallSites hmFuncMap expr
            |> List.collect (fun (_, sortedBindings) -> sortedBindings)
        // The caller's own vars, which a cross-module call site can only teach
        // through its return type (see collectHMCallSiteReturnBindings).
        // Substitution-only: these never reach a specialization key.
        let callerSide = collectHMCallSiteReturnBindings hmFuncMap expr
        // ...and through the SPEC's return, which can be more concrete than
        // the declaration's return under the call's own bindings: a spec also
        // substitutes what its inner generic calls taught (learnFromInnerCalls),
        // so `let a = m2(ints)` learns the Int64 its spec returns where m2's
        // declared return still names tot's variable.
        let specSide =
            let acc = System.Collections.Generic.List<int * IRType>()
            Blade.IRLift.iterIRExprAndExtents (fun e ->
                match e with
                | CallOfNamed (funcId, _, args, retTy) when hmFuncMap.ContainsKey funcId ->
                    let func = hmFuncMap[funcId]
                    if args.Length = func.Params.Length then
                        let b =
                            List.zip func.Params args
                            |> List.fold (fun m (p, a) ->
                                match hmArgType a with
                                | Some t -> unifyParamWithArg p.Type t m
                                | None -> m) Map.empty
                        let key = (funcId, b |> Map.toList |> List.sortBy fst |> List.map (fun (id, ty) -> (id, canonTypeKey ty)))
                        match Map.tryFind key specMap with
                        | Some spec ->
                            unifyParamWithArg retTy spec.RetType Map.empty
                            |> Map.iter (fun k v -> acc.Add((k, v)))
                        | None -> ()
                | _ -> ()) expr
            List.ofSeq acc
        calleeSide @ callerSide @ specSide
        |> List.choose (fun (k, v) ->
            match v with
            | IRTInfer _ -> None  // self-binding; ignore
            | _ -> Some (k, settleVarying v))
    let allObservedBindings : (int * IRType) list =
        let fromFns =
            modul.Functions |> List.collect (fun f -> collectAllBindingsFromExpr f.Body)
        let fromBindings =
            modul.Bindings |> List.collect (fun b -> collectAllBindingsFromExpr b.Value)
        let fromSpecs =
            specMap |> Map.toList
                    |> List.collect (fun (_, s) -> collectAllBindingsFromExpr s.Body)
        let fromClones =
            lambdaClones |> Seq.collect (fun c -> collectAllBindingsFromExpr c.Body) |> List.ofSeq
        fromFns @ fromBindings @ fromSpecs @ fromClones
    // Group by ID; keep only IDs whose observations all agree.
    let globalBindings : Map<int, IRType> =
        allObservedBindings
        |> List.groupBy fst
        |> List.choose (fun (id, pairs) ->
            let distinctTypes = pairs |> List.map snd |> List.distinct
            match distinctTypes with
            | [singleTy] -> Some (id, singleTy)
            | _ -> None)  // conflict -- leave alone, per-call-site rewrite handles each
        |> Map.ofList

    // Per-binding-local fallback: for a call sitting directly in a binding's
    // value, when global bindings don't already cover the IDs in its
    // declared type.
    let unionBindingsFromExpr (expr: IRExpr) : Map<int, IRType> =
        collectAllBindingsFromExpr expr
        |> List.fold (fun acc (k, v) ->
            match Map.tryFind k acc with
            | Some _ -> acc
            | None -> Map.add k v acc) Map.empty

    // 5. Rewrite all expressions; substitute binding declared types using
    //    the union of (global, per-binding-local) bindings, and rewrite call
    //    sites inside spec bodies. Local bindings win over global on
    //    conflict (each call site is locally consistent).
    let mergeBindings (local: Map<int, IRType>) : Map<int, IRType> =
        local |> Map.fold (fun acc k v -> Map.add k v acc) globalBindings
    // Calls pointed at their specs and residual type variables substituted, in
    // an expression and in the lengths its types carry (`0..h(n)`).
    let rewriteBody (bindings: Map<int, IRType>) (e: IRExpr) : IRExpr =
        Blade.IRLift.mapWithTypeChannel rewriteCallSite e |> substTypes bindings
    let rewriteType (bindings: Map<int, IRType>) (t: IRType) : IRType =
        Blade.IRLift.mapTypeExtentExprs (rewriteBody bindings) t |> substTypeInIRType bindings
    let rewriteCallable (f: IRFuncDef) : IRFuncDef =
        let bindings = mergeBindings (unionBindingsFromExpr f.Body)
        { f with Body = rewriteBody bindings f.Body
                 RetType = rewriteType bindings f.RetType
                 Params = f.Params |> List.map (fun p -> { p with Type = rewriteType bindings p.Type })
                 Captures = f.Captures |> List.map (fun c -> { c with Type = rewriteType bindings c.Type }) }
    // The ordinary rewrite every surviving function gets: inner HM calls
    // repointed at their specs, residual IRTInfer substituted out of the body,
    // signature and captures.
    let rewriteFunc (f: IRFuncDef) =
        clashSpan <- IR.declSpanOf f.SourceName
        rewriteCallable f
    // Captures carry types too (a former kernel captures the HM helper it
    // calls); leaving them abstract emits an unresolved-type sentinel in the
    // lifted lambda's signature -- see rewriteFunc.
    let newFunctions =
        modul.Functions
        |> List.filter (fun f -> not (Set.contains f.Id hmFuncIdSet))
        |> List.map rewriteFunc
    let boundTypes = System.Collections.Generic.Dictionary<IRId, IRType>()
    let newBindings =
        modul.Bindings
        |> List.map (fun b ->
            clashSpan <- IR.declSpanOf b.Name
            let bindings = mergeBindings (unionBindingsFromExpr b.Value)
            let newType = rewriteType bindings b.Type
            let valueWithSubstitutedTypes = rewriteBody bindings b.Value
            // A declaration variable shared by two different instances is
            // deliberately absent from globalBindings. Dependents still read
            // the concrete type of THEIR stored value, not that shared var.
            let value =
                valueWithSubstitutedTypes |> Blade.IRLift.mapWithTypeChannel (fun e ->
                    match e with
                    | IRVar (id, ty) when not (Set.isEmpty (collectInferIds ty)) ->
                        match boundTypes.TryGetValue id with
                        | true, concrete -> IRVar (id, concrete)
                        | _ -> e
                    | _ -> e)
            let resultBindings =
                match exprTypeIfKnown value with
                | Some ty when Set.isEmpty (collectInferIds ty) -> unifyParamWithArg newType ty Map.empty
                | _ -> Map.empty
            let finalType = substTypeInIRType resultBindings newType
            if Set.isEmpty (collectInferIds finalType) then boundTypes[b.Id] <- finalType
            { b with Type = finalType; Value = substTypes resultBindings value })
    // A BINDING OF AN ARITY-DECIDED RESULT APPLIED AT TYPE CHECKING (D4):
    // `let o = outer(x, y)` then `o(1)`. Its rank was unknown when `o(1)` was
    // typed, so the application was recorded as a call of an open value
    // (TypeEnv.ArrowApplication), and the instance has since made `o` an
    // array -- a subscript nothing checked. Refused, with the annotation that
    // types it up front (arityResultClash names the other half).
    (let decidedSpecs =
        specMap |> Map.toList |> List.choose (fun ((fid, _), spec) ->
            let f = hmFuncMap[fid]
            let paramIds = f.Params |> List.fold (fun s p -> Set.union s (collectInferIds p.Type)) Set.empty
            if f.Name.Contains "_arity_"
               && (collectInferIds f.RetType |> Set.exists (fun v -> not (paramIds.Contains v))) then
                Some (spec.Id, f)
            else None)
        |> Map.ofList
     // An instance whose result nothing learned is refused here whether or
     // not a call site was rewritten to it.
     for ((fid, _), spec) in Map.toList specMap do
        if decidedSpecs.ContainsKey spec.Id then arityResultClash (IR.declSpanOf (hmFuncMap[fid].SourceName)) (hmFuncMap[fid]) spec spec.RetType
     if not decidedSpecs.IsEmpty then
        let holders =
            newBindings |> List.choose (fun b ->
                match b.Value with
                | CallOfNamed (sid, _, _, _) when decidedSpecs.ContainsKey sid -> Some (b.Id, (b.Name, decidedSpecs[sid]))
                | _ -> None)
            |> Map.ofList
        if not holders.IsEmpty then
            let check (e: IRExpr) =
                iterIRExpr (fun n ->
                    match n with
                    | CallOfNamed (id, ArrayElem _, _, _) when holders.ContainsKey id ->
                        let (name, f) = holders[id]
                        raise (Blade.Diagnostics.BladeDiagnosticException (
                                Blade.Diagnostics.mkError "BL3009" Blade.Diagnostics.PhTypes (IR.declSpanOf name)
                                    ($"`{name}` holds the result of `{f.SourceName}`, whose rank only its instance "
                                     + "decides (formalism 8.2), and it is subscripted before that rank is known. "
                                     + $"Annotate the binding with the instance's type (`let {name}: Array<...> = "
                                     + $"{f.SourceName}(..)`)")))
                    | _ -> ()) e
            for b in newBindings do check b.Value
            for f in newFunctions do check f.Body)
    // Spec function bodies need the same treatment as ordinary function
    // bodies: their inner HM calls (e.g. `id(id(x))` inside `twiceId`'s spec)
    // must be rewritten to point at the inner specs, and any residual
    // IRTInfer in their expression-tree types substituted out.
    let specFuncs =
        specMap
        |> Map.toList
        |> List.map (fun (_, spec) -> rewriteCallable spec)

    // Clone bodies get the SAME treatment as ordinary and spec function
    // bodies, and for the same two reasons: their inner HM calls must be
    // rewritten to the specs the fixpoint generated for them (the abstract
    // originals are dropped from `newFunctions` just below), and any residual
    // IRTInfer -- in the body, the return type, the params, or a CAPTURE's
    // type -- substituted out. Appending them raw left an lswosa kernel clone
    // still calling the deleted `hanning` and carrying `T?10014` in both its
    // body and its captured function-value type.
    let cloneFuncs =
        lambdaClones
        |> List.ofSeq
        |> List.map rewriteCallable
    // ORPHAN RESCUE: an hmFunc that nothing replaced must not be deleted.
    //
    // Dropping the abstract originals is correct for a function whose call
    // sites were rewritten to specs -- but the collector only recognises a
    // call site as `IRApp (IRVar (funcId, _), args, _)`. A lifted callable
    // referenced ONLY as a first-class KERNEL VALUE (an IRApplyCombinator /
    // IRComposeApply kernel slot) is never such a call site, so no spec is
    // ever requested for it -- and it was dropped anyway, leaving the kernel
    // slot pointing at nothing:
    //
    //     error[BL6001]: dangling VarId reference: v23
    //     error[BL6001]: ApplyInfo: kernel slot is IRVar(v23) [id resolves in
    //                    neither CallablesTable nor synthetic registry]
    //
    // Reached by `reduce(cells, (+))` over a rank-2 returned from a function
    // with abstract params: the partial fold's synthesized row kernel takes
    // `T^1`, so `hasTypeVarsInParams` classifies it, and it is only ever named
    // from the fold's kernel slot.
    //
    // The rule is "keep what nothing replaced", decided on the REWRITTEN
    // module: every genuine call site has by now been repointed at its spec,
    // so a surviving `IRVar(f.Id)` means a reference the specialization could
    // not express. Such a function is kept and rewritten like any other -- its
    // residual type vars are the enclosing program's, which `globalBindings`
    // resolves. A truly dead abstract original is referenced by nothing and
    // still goes away, so this adds no unresolved-type signatures.
    //
    // Iterated to a fixpoint because a rescued function's own body can be the
    // only place another one is named.
    let rescuedHmFuncs =
        if Set.isEmpty hmFuncIdSet then []
        else
            let hmById = hmFuncs |> List.map (fun f -> (f.Id, f)) |> Map.ofList
            let referencedIn (e: IRExpr) =
                let acc = System.Collections.Generic.HashSet<IRId>()
                Blade.IRLift.iterIRExprAndExtents (fun n ->
                    match n with
                    | IRVar (id, _) when hmById.ContainsKey id -> acc.Add id |> ignore
                    | _ -> ()) e
                acc
            let seedRefs =
                let acc = System.Collections.Generic.HashSet<IRId>()
                for f in newFunctions do acc.UnionWith(referencedIn f.Body)
                for b in newBindings do acc.UnionWith(referencedIn b.Value)
                for f in specFuncs do acc.UnionWith(referencedIn f.Body)
                for c in cloneFuncs do acc.UnionWith(referencedIn c.Body)
                acc
            let mutable keep : Map<IRId, IRFuncDef> = Map.empty
            let mutable frontier = seedRefs |> List.ofSeq
            while not frontier.IsEmpty do
                let next = System.Collections.Generic.HashSet<IRId>()
                for id in frontier do
                    if not (Map.containsKey id keep) then
                        match Map.tryFind id hmById with
                        | Some f ->
                            let rewritten = rewriteFunc f
                            keep <- Map.add id rewritten keep
                            next.UnionWith(referencedIn rewritten.Body)
                        | None -> ()
                frontier <- next |> Seq.filter (fun i -> not (Map.containsKey i keep)) |> List.ofSeq
            // Original module order, so emission order is unchanged for them.
            hmFuncs |> List.choose (fun f -> Map.tryFind f.Id keep)

    let repairCaptures : IRFuncDef -> IRFuncDef =
        let rescued = rescuedHmFuncs |> List.map _.Id |> Set.ofList
        let replaced = Set.difference hmFuncIdSet rescued
        let instanceById = specFuncs @ cloneFuncs |> List.map (fun s -> (s.Id, s)) |> Map.ofList
        let functionIds = modul.Functions |> List.map _.Id |> Set.ofList
        // (a clone that captured a nested function cloned with it: its body names the clone)
        withInstanceCaptures instanceById (fun f ->
            let named = lazy (collectVarRefsIR f.Body)
            fun c ->
                replaced.Contains c.Id
                || (instanceById.ContainsKey f.Id && functionIds.Contains c.Id && not (named.Value.Contains c.Id)))

    // What only the generic ORIGINAL of an enclosing function reaches goes with it. The
    // original's body calls its nested functions too, at the types it wrote (`m(1)`), so
    // instances of them are made that no instance of the enclosing function names, and
    // they read the original's own parameter. A callable that captures is reachable only
    // from inside the scope it captures from.
    let functions =
        let all = newFunctions @ rescuedHmFuncs @ specFuncs @ cloneFuncs |> List.map repairCaptures
        let byId = all |> List.map (fun f -> (f.Id, f)) |> Map.ofList
        let reached = System.Collections.Generic.HashSet<IRId>()
        let pending = System.Collections.Generic.Queue<IRId>()
        let reach (ids: Set<IRId>) = for id in ids do if byId.ContainsKey id && reached.Add id then pending.Enqueue id
        // (A type may name a callable, and a compound's mask, a sparse value and a
        // fill's operands stand in the module's side tables: a predicate lambda that
        // captures was dropped here, and the generator then wrote a mask of all true.)
        let named (e: IRExpr) : Set<IRId> =
            let ids = System.Collections.Generic.HashSet<IRId>()
            e |> Blade.IRLift.iterWithTypeChannel (fun n -> match n with IRVar (id, _) -> ids.Add id |> ignore | _ -> ())
            Set.ofSeq ids
        for b in newBindings do
            for e in b.Value :: Blade.IRLift.typeExtentExprs b.Type @ Blade.IRLift.moduleSideOperands modul b.Id do reach (named e)
        for f in all do if f.Captures.IsEmpty then reach (Set.singleton f.Id)
        while pending.Count > 0 do
            let f = byId[pending.Dequeue()]
            for e in f.Body :: Blade.IRLift.callableTypeExtentExprs f do reach (named e)
            for c in f.Captures do reach (Set.singleton c.Id)
        all |> List.filter (fun f -> reached.Contains f.Id)

    { modul with
        Functions = functions
        Bindings = newBindings
        DerivedFuncOrigins =
            derivedOrigins
            |> Map.fold (fun acc k v -> Map.add k v acc) modul.DerivedFuncOrigins }

/// Whole-program driver for `monomorphizeHMFunctions`.
///
/// HM specialization is CALL-SITE driven, so a generic function DEFINED in one
/// module and CALLED from another had nowhere to learn its bindings. Run per
/// module, the defining module sees no call site at all (its generic is dropped
/// as an uninstantiated polymorph) and the calling module does not own the
/// callee, so the call survived carrying `IRTInfer` -- a guaranteed BL6001
/// "unresolved type variable" plus a dangling VarId. The practical consequence
/// was that a stdlib written in Blade source could not export anything generic;
/// `stdlib/plot.blade` says so in its own header and shares only String-typed
/// helpers because of it.
///
/// The fix is the one `shapeMonomorphizeModules` already applies for extents:
/// run the pass ONCE over a merged view of every module's functions and
/// bindings, then split the result back. Sound for the same two reasons given
/// there -- a module's EXPORTS are fixed by `lowerTypedModule` before any of
/// these passes run, so widening what this pass can see cannot change what a
/// later module resolves; and both back ends already merge modules before
/// consuming them (`CodeGen.genProgramFromIR`, `Interp.Run.printableModule`),
/// so which module a synthesized spec lands in is not observable.
///
/// SPLIT-BACK. Bindings are rewritten 1:1 and in order, so per-module counts
/// restore them exactly. A surviving function keeps its Id and returns to its
/// own module. A SYNTHESIZED function (spec or lambda clone) follows its origin
/// through `DerivedFuncOrigins`, mirroring shapeMonomorphizeModules' "record
/// the copy in the module that DEFINES its origin"; an unknown origin lands in
/// the entry module.
///
/// A single-module program takes the fast path and is bit-identical to before,
/// down to the ids the builder mints.
let monomorphizeHMFunctionsModules (derived: Map<int, (int * DerivedKind) list>) (modules: IRModule list) (builder: IRBuilder) : IRModule list =
    let modules = eliminateGenericAliases modules
    match modules with
    | [] -> []
    | [ single ] -> [ monomorphizeHMFunctions derived single builder ]
    | _ ->

    let out = monomorphizeHMFunctions derived (mergedModules modules) builder
    let lastIdx = modules.Length - 1
    splitModules modules out.DerivedFuncOrigins out
    |> List.mapi (fun i m ->
        // The whole derived-origin map rides on the entry module: codegen
        // and the interpreter both UNION these across modules, so one
        // carrier is enough and duplicating it would only invite drift.
        if i <> lastIdx then m
        else
            { m with
                DerivedFuncOrigins =
                    out.DerivedFuncOrigins
                    |> Map.fold (fun acc k v -> Map.add k v acc) m.DerivedFuncOrigins })

/// Post-monomorphization: every typed `zero` (`IRZero ty` -- lowered from a
/// `zero` whose type was still a variable, or whose type has no scalar
/// literal) becomes its instance's value. HM substitution has already
/// rewritten `ty` inside each specialization, so `addz(a: T^0) = a + zero`
/// reads `0` in the Int64 clone, `0.0f` in the Float32 one and the complex
/// zero in a Complex one (IR.zeroLiteralOf); a String instance reads "", and a
/// struct or tuple one the composite of its parts' zeros (IR.zeroValueOf,
/// which reads struct fields through `structFields` -- the whole program's
/// struct declarations, since a struct may be declared in another module).
///
/// A zero beside an UNSHAPED `T^k` operand kept its own variable (there was
/// no element to bind it to at typecheck; inferBinOp marked it polymorphic so
/// it survived zonk): it takes the element of the binop partner, which the
/// clone has made a concrete array. Runs before lowerArrayBinOpsModule, which
/// then broadcasts a literal of the right type. A zero still open after all
/// that (no partner, never specialized) keeps the Float64 default every
/// unpinned zero always had. A zero with no value at all (a sum type, an
/// array part with a runtime shape) is left as it was, for both back ends to
/// refuse with IR.zeroHasNoValueMessage.
let resolveTypedZerosModule (structFields: string -> (string * IRType) list option) (modul: IRModule) : IRModule =
    let isOpen (t: IRType) =
        match t with
        | IRTInfer _ | IRTUnitAnnotated (IRTInfer _, _) -> true
        | _ -> false
    let hasZero =
        let mutable hit = false
        let scan (b: IRExpr) =
            if not hit then
                iterIRExpr (fun e -> match e with IRZero _ | IRUnseededSeed _ -> hit <- true | _ -> ()) b
        modul.Functions |> List.iter (fun f -> scan f.Body)
        modul.Bindings |> List.iter (fun b -> scan b.Value)
        hit
    if not hasZero then modul
    else
    let valueOf = zeroValueOf structFields
    let partnerZero (partner: IRExpr) : IRExpr option =
        match exprTypeIfKnown partner with
        | Some (ArrayElem a) -> zeroLiteralOf a.ElemType
        | Some t -> zeroLiteralOf t
        | None -> None
    // A `T^0` specialized at an ARRAY (`addz(A)`, whose body runs
    // elementwise): the zero bound to `T` is now array-typed, but as a binop
    // OPERAND it is the scalar that broadcasts -- the element's zero, so the
    // binop rewrite below sees (array, scalar), not a zip over a `zero`
    // operand. A bare array-typed zero (no binop around it) is the whole
    // zero-filled array instead; see `bareArrayZero`.
    let elementZero (z: IRExpr) =
        match z with
        | IRZero (ArrayElem a) -> valueOf a.ElemType |> Option.defaultValue z
        | _ -> z
    let resolve (e: IRExpr) : IRExpr =
        match e with
        | IRZero ty ->
            (match zeroLiteralOf ty, ty with
             | Some lit, _ -> lit
             | None, ArrayElem _ -> e   // decided by the enclosing binop, or bareArrayZero
             | None, _ -> valueOf ty |> Option.defaultValue e)
        | IRBinOp (mode, op, l, (IRZero (ArrayElem _) as z), loc) -> IRBinOp (mode, op, l, elementZero z, loc)
        | IRBinOp (mode, op, (IRZero (ArrayElem _) as z), r, loc) -> IRBinOp (mode, op, elementZero z, r, loc)
        | IRBinOp (mode, op, l, (IRZero ty as z), loc) when isOpen ty ->
            IRBinOp (mode, op, l, partnerZero l |> Option.defaultValue z, loc)
        | IRBinOp (mode, op, (IRZero ty as z), r, loc) when isOpen ty ->
            IRBinOp (mode, op, partnerZero r |> Option.defaultValue z, r, loc)
        // A FOLD's seed still open (`reduce(row ^ 0, (+))` over `row: T^1`,
        // whose mapped element the checker typed with a variable of its
        // own): the accumulator is the specialized KERNEL's result, so the
        // seed is that type's zero. The Float64 fallback seeded an Int64
        // instance with 0.0 -- C++ converted it silently, the interpreter
        // folded in doubles and printed a VFloat where an Int64 was typed.
        | IRReduceCompute (comp, k, (IRZero ty as z)) when isOpen ty ->
            let fromKernel =
                match exprTypeIfKnown k with
                | Some (FuncElem (_, ret)) -> zeroLiteralOf ret
                | _ -> None
            match fromKernel |> Option.orElse (partnerZero comp) with
            | Some lit -> IRReduceCompute (comp, k, lit)
            | None -> IRReduceCompute (comp, k, z)
        // ...and the same open seed behind the UNSEEDED-fold mark (gap G74;
        // Lowering.lowerUnseededSeed): the BASE becomes the instance's zero
        // and the mark its type; the mark stays for
        // Lowering.resolveUnseededSeedsModule, which picks the route's seed.
        | IRReduceCompute (comp, k, IRUnseededSeed ((IRZero ty as z), uty, r)) when isOpen ty ->
            let fromKernel =
                match exprTypeIfKnown k with
                | Some (FuncElem (_, ret)) -> zeroLiteralOf ret |> Option.map (fun l -> (l, ret))
                | _ -> None
            let fromPartner () =
                match exprTypeIfKnown comp with
                | Some (ArrayElem a) -> zeroLiteralOf a.ElemType |> Option.map (fun l -> (l, a.ElemType))
                | Some t -> zeroLiteralOf t |> Option.map (fun l -> (l, t))
                | None -> None
            match fromKernel |> Option.orElse (fromPartner ()) with
            | Some (lit, t) -> IRReduceCompute (comp, k, IRUnseededSeed (lit, t, r))
            | None -> IRReduceCompute (comp, k, IRUnseededSeed (z, uty, r))
        | _ -> e
    let bareArrayZero (e: IRExpr) : IRExpr =
        match e with
        | IRZero (ArrayElem a as ty) ->
            (match valueOf ty with
             | Some v -> v
             | None -> valueOf a.ElemType |> Option.defaultValue e)
        | _ -> e
    let fallback (e: IRExpr) : IRExpr =
        match e with
        | IRZero ty when isOpen ty -> IRLit (IRLitFloat 0.0)
        | _ -> e
    let rewrite b = b |> mapIRExpr resolve |> mapIRExpr bareArrayZero |> mapIRExpr fallback
    { modul with
        Functions = modul.Functions |> List.map (fun f -> { f with Body = rewrite f.Body })
        Bindings = modul.Bindings |> List.map (fun b -> { b with Value = rewrite b.Value }) }

/// Post-monomorphization: `conj` of a REAL value is the value (a generic body writes `c * conj(c)` for |c|^2 so one
/// spelling serves real and complex instances, stdlib/stats.blade): at a real instance the conjugate is dropped, so
/// no conjugated copy is made and the product folds as `c * c` always did.
let elideRealConjugatesModule (modul: IRModule) : IRModule =
    let isReal (t: IRType) =
        match IR.stripUnits t with
        | IRTScalar (ETFloat32 | ETFloat64 | ETInt32 | ETInt64 | ETNat32 | ETNat64) -> true
        | _ -> false
    let resolve (e: IRExpr) : IRExpr =
        match e with
        | IRArrayConjugate x ->
            (match exprTypeIfKnown x with
             | Some (ArrayElem a) when isReal a.ElemType -> x
             | _ -> e)
        | IRUnaryOp (IRConj, x) ->
            (match exprTypeIfKnown x with
             | Some t when isReal t -> x
             | _ -> e)
        | _ -> e
    let has =
        let mutable hit = false
        let scan (b: IRExpr) = if not hit then iterIRExpr (fun e -> match e with IRArrayConjugate _ | IRUnaryOp (IRConj, _) -> hit <- true | _ -> ()) b
        modul.Functions |> List.iter (fun f -> scan f.Body)
        modul.Bindings |> List.iter (fun b -> scan b.Value)
        hit
    if not has then modul
    else
        { modul with
            Functions = modul.Functions |> List.map (fun f -> { f with Body = mapIRExpr resolve f.Body })
            Bindings = modul.Bindings |> List.map (fun b -> { b with Value = mapIRExpr resolve b.Value }) }

/// Post-monomorphization: each TYPE-VARIABLE CAST (`T(n)` in a generic body, IR.typeVarCastCarrier) becomes the
/// ordinary cast to its instance's element (formalism 2.4: defined for Float32, Float64, Complex64 and Complex128
/// instances; the call judgment refused any other, GOFloatInstanceCast). Its unit is the OPERAND's (a cast converts
/// the value type only), so a count converted at a `Float64<meters>` instance is a plain Float64. Runs right after
/// monomorphization, before any pass that reads an IRZero: no carrier survives it. A carrier whose result is still
/// open, or not a floating element, is refused here (BL3019) -- the backstop of the call judgment. An integer literal
/// (`T(0)`) is the instance's number at an integer element too (GOLiteralInstanceCast).
let resolveTypeVarCastsModule (modul: IRModule) : IRModule =
    // WALKER: whitelist -- admits the integer literal-only trees of the type checker (a literal, at the width it was typed, its negation and abs, a binary operator of two; TypeCheckSupport.isLiteralOnly); default false = "not a literal", safe because the two sets are equal, so an operand turned away here is one the call judgment refuses at an integer instance, and the caller refuses it with a code (BL3019)
    let rec integerLiteral (e: IRExpr) =
        match e with
        | IRLit (IRLitInt _) -> true
        | IRUnaryOp ((IRNeg | IRMath "abs"), x) -> integerLiteral x
        // the width a literal was typed at (Lowering.lowerTypedLiteral writes it with no place; a cast the program wrote has one)
        | IRUnaryOp (IRCast ((ETInt32 | ETInt64 | ETNat32 | ETNat64), loc), x) when isNull loc || loc.Span = Blade.Ast.noSpan -> integerLiteral x
        | IRBinOp (_, _, l, r, _) -> integerLiteral l && integerLiteral r
        | _ -> false
    let resolve (e: IRExpr) : IRExpr =
        match e with
        | TypeVarCast (arg, resultTy, loc) ->
            match IR.stripUnits resultTy with
            | IRTScalar ((ETFloat32 | ETFloat64 | ETComplex64 | ETComplex128) as et) -> IRUnaryOp (IRCast (et, loc), arg)
            | IRTScalar ((ETInt32 | ETInt64 | ETNat32 | ETNat64) as et) when integerLiteral arg -> IRUnaryOp (IRCast (et, loc), arg)
            // Still open: the generic declaration itself, which no instance runs (monomorphization replaced its uses;
            // an open carrier that reached a back end would be IRValidate's unresolved variable, BL6001).
            | other when not (collectInferIds other).IsEmpty -> e
            | other ->
                let span = if isNull loc then Blade.Ast.noSpan else loc.Span
                let shown = match other with IRTScalar et -> castNameOf et | _ -> "not a scalar"
                raise (Blade.Diagnostics.BladeDiagnosticException (
                    Blade.Diagnostics.mkError "BL3019" Blade.Diagnostics.PhTypes span
                        $"a type-variable cast converts to a floating-point instance (Float32, Float64, Complex64, Complex128), and an integer literal to an integer one too; this instance's element is {shown}. Convert the argument at the call (Float64(xs))"))
        | _ -> e
    let has =
        let mutable hit = false
        let scan (b: IRExpr) = if not hit then iterIRExpr (fun e -> match e with TypeVarCast _ -> hit <- true | _ -> ()) b
        modul.Functions |> List.iter (fun f -> scan f.Body)
        modul.Bindings |> List.iter (fun b -> scan b.Value)
        hit
    if not has then modul
    else
        { modul with
            Functions = modul.Functions |> List.map (fun f -> { f with Body = mapIRExpr resolve f.Body })
            Bindings = modul.Bindings |> List.map (fun b -> { b with Value = mapIRExpr resolve b.Value }) }

/// Post-monomorphization: a FUSED `(*)` FOLD's implicit seed, the identity
/// `1`, at its instance's type. The checker seeds a `(*)` fold over an
/// element still OPEN in a generic body (`reduce(method_for(v) <@> k, (*))`
/// over `v: T^1`) with the Float64 literal `1.0` -- the one value it can
/// spell without a type (the `(+)` twin has a typed `zero`, resolved in
/// resolveTypedZerosModule). At an Int64 instance that seeded an integer
/// accumulator with a double: C++ converted it silently, the interpreter
/// folded in doubles and printed `48.0` for an Int64 `48`. The specialized
/// KERNEL's result is the accumulator's type, so the seed is that type's one.
/// A user-written init is never rewritten: it unifies with the element at
/// type checking, so a Float64 init pins a Float64 kernel here.
let adaptFoldOneSeedsModule (modul: IRModule) : IRModule =
    let oneFor (ret: IRType) : IRExpr option =
        match IR.stripUnits ret with
        | IRTScalar (ETInt64 | ETInt32 | ETNat32 | ETNat64) -> Some (IRLit (IRLitInt 1L))
        | IRTScalar ETFloat32 -> Some (IRLit (IRLitFloat32 1.0f))
        | _ -> None
    let kernelRet (k: IRExpr) =
        match exprTypeIfKnown k with
        | Some (FuncElem (_, ret)) -> Some ret
        | _ -> None
    // the seed's `1.0`, bare or under the unseeded mark / guard a `(*)` fold
    // with no starting value carries (design-finding note 4): the mark stays
    let adapt (k: IRExpr) (s: IRExpr) : IRExpr =
        let one () = kernelRet k |> Option.bind oneFor
        match s with
        | IRLit (IRLitFloat 1.0) -> one () |> Option.defaultValue s
        | IRUnseededSeed (IRLit (IRLitFloat 1.0), ty, r) ->
            (match one () with Some o -> IRUnseededSeed (o, ty, r) | None -> s)
        | IRNonEmptySeed (IRLit (IRLitFloat 1.0)) ->
            (match one () with Some o -> IRNonEmptySeed o | None -> s)
        | _ -> s
    let resolve (e: IRExpr) : IRExpr =
        match e with
        | IRReduceCompute (comp, (IRTuple ks as kt), IRTuple seeds) when ks.Length = seeds.Length ->
            IRReduceCompute (comp, kt, IRTuple (List.map2 adapt ks seeds))
        | IRReduceCompute (comp, k, seed) ->
            let seed' = adapt k seed
            if obj.ReferenceEquals(seed', seed) then e else IRReduceCompute (comp, k, seed')
        | _ -> e
    { modul with
        Functions = modul.Functions |> List.map (fun f -> { f with Body = mapIRExpr resolve f.Body })
        Bindings = modul.Bindings |> List.map (fun b -> { b with Value = mapIRExpr resolve b.Value }) }

/// Post-monomorphization: a value of an INTEGER EnumIdx is a key represented
/// as its POSITION (D2); the type checker and zonk read the key wherever such
/// a value is computed on. A GENERIC body meets the type only here, when a
/// specialization substitutes it (`function f(x: T) = x + 1` handed an array
/// of keys): its arithmetic, negation or cast would compute on positions.
/// Refused, with the type checker's sentence, before either lane runs.
let refuseEnumKeyArithModule (programTypes: IRTypeDef list) (modul: IRModule) : unit =
    // EVERY module's declarations (R3, Codex review): a generic declared in an
    // imported module is specialized there, at a type the CALLER declares.
    let allTypes = programTypes @ modul.Types
    let intEnumTags =
        let direct =
            allTypes |> List.choose (fun td ->
                match td with
                | IRTDEnumIdx (n, _, values)
                    when not values.IsEmpty && values |> List.forall (function EVInt _ -> true | _ -> false) -> Some n
                | _ -> None) |> Set.ofList
        let rec close (tags: Set<string>) =
            let more =
                allTypes |> List.choose (fun td ->
                    match td with
                    | IRTDAlias (n, IRTIdxTagged (_, IRefNamed t)) when tags.Contains t && not (tags.Contains n) -> Some n
                    | _ -> None)
            if more.IsEmpty then tags else close (Set.union tags (Set.ofList more))
        close direct
    if not intEnumTags.IsEmpty then
        let isKey (e: IRExpr) =
            let elem (t: IRType) =
                match IR.stripUnits t with
                | IntTaggedIndex tag -> intEnumTags.Contains tag
                | _ -> false
            match exprTypeIfKnown e with
            | Some (ArrayElem at) -> elem at.ElemType
            | Some t -> elem t
            | None -> false
        // Located at the offending expression in the generic body (the
        // arithmetic / cast node's own source location).
        let refuse (loc: SrcLoc) =
            let span = if isNull loc then Blade.Ast.noSpan else loc.Span
            raise (Blade.Diagnostics.BladeDiagnosticException (
                Blade.Diagnostics.mkError "BL4003" Blade.Diagnostics.PhConstraints span
                    ("a generic function is specialized at an EnumIdx type and computes on its values (arithmetic, a "
                     + "negation or a cast): a value of an EnumIdx is a KEY, represented as its position, so the "
                     + "specialization would compute on positions. Spell the keys at the call -- f(Int64(c)), or "
                     + "f(method_for(xs) <@> lambda(c) -> Int64(c)) for an array.")))
        let check (e: IRExpr) =
            match e with
            | IRBinOp (_, (IRAdd | IRSub | IRMul | IRDiv | IRMod | IRCaret), l, r, loc) when isKey l || isKey r -> refuse loc
            | IRUnaryOp (IRCast (_, loc), x) when isKey x -> refuse loc
            | IRUnaryOp (IRNeg, x) when isKey x -> refuse SrcLoc.Nowhere
            | _ -> ()
        modul.Functions |> List.iter (fun f -> iterIRExpr check f.Body)
        modul.Bindings |> List.iter (fun b -> iterIRExpr check b.Value)
        // THE WHITELIST BACKSTOP (R3). A SPECIALIZED body (an HM clone, `_HM`
        // in its name: a generic declaration, or a generic lambda, substituted
        // at concrete types) was typed while its values' type was a variable,
        // so no observation in it was converted to the key. The type checker
        // hands an observing callee the KEYS (an Int64 instance:
        // TypeCheckSupport.observeEnumKeyArrayArgs and the scalar rule beside
        // it); whatever still reaches an instance at the EnumIdx may only
        // TRAVEL. Every node that consumes a value of an integer EnumIdx (a
        // scalar of it, or an array of them) in such a body must be one of:
        //   - a binding, an argument, a return, a tuple / struct / array
        //     member or component read, an `if` branch, a statement, an
        //     assignment (the value moves, it is not read);
        //   - a loop former or map operand, a compute / pure / bind, a
        //     structural rearrangement (zip, stack, join, transpose, slice,
        //     curry, subset, reverse), `extents` / rank, a mask / compound /
        //     grouping / unique source (the values are selected or moved);
        //   - a SUBSCRIPT of an array whose slot is that same EnumIdx (a
        //     position addresses the slot directly), or of the all-literal key
        //     table (the observation the checker already placed);
        //   - `==` / `!=` between two values of the SAME EnumIdx, and
        //     contains / intersect / union of two of them: equality of
        //     positions IS equality of keys (the key table is a bijection);
        //   - a fold whose kernel is a callable (a specialized kernel is
        //     judged here as its own body; any other was typed at the
        //     EnumIdx and observes through the checker's conversions).
        // Anything else -- arithmetic, an ordering, `==` against a value of
        // another type, a cast, a negation, an intrinsic, prodsum, a
        // contraction, a sort by the value itself, a literal pattern, a
        // display -- would read the positions and is refused, BL4003.
        let tagOf (t: IRType) =
            match IR.stripUnits t with
            | IntTaggedIndex tag when intEnumTags.Contains tag -> Some tag
            | _ -> None
        let structFields =
            allTypes |> List.choose (function IRTDStruct (n, fs) -> Some (n, fs) | _ -> None) |> List.distinctBy fst |> Map.ofList
        // The type a node carries, seeing through a tuple component and a
        // struct field (exprTypeIfKnown answers neither on its own) -- a value
        // of R inside a tuple or struct handed to a generic parameter reaches
        // the instance's arithmetic through exactly these.
        // (Structural first: in a body specialized at a tuple, the node's own
        // carried type can still be the generic body's defaulted one -- the
        // component of the SUBSTITUTED tuple type is the instance's.)
        // The specialized callable's parameter types (the substituted
        // signature): a reference to a parameter can still carry the generic
        // body's type.
        let paramTypes = System.Collections.Generic.Dictionary<IRId, IRType>()
        let letValues = System.Collections.Generic.Dictionary<IRId, IRExpr>()
        let letVisiting = System.Collections.Generic.HashSet<IRId>()
        let rec typeOf (e: IRExpr) : IRType option =
            let structural =
                match e with
                | IRVar (id, _) when paramTypes.ContainsKey id -> Some (paramTypes[id])
                // A let-bound local of the body (a match's scrutinee temp):
                // the type of the value it is bound to, through the same rules.
                | IRVar (id, _) when letValues.ContainsKey id && letVisiting.Add id ->
                    let r = typeOf (letValues[id])
                    letVisiting.Remove id |> ignore
                    r
                // `t[0]` over a generic `t: T` (a pack read, or an index the
                // instance made a tuple's): the component of the instance's tuple.
                | IRPolyIndex (x, IRLit (IRLitInt i))
                | IRIndex (x, [ IRLit (IRLitInt i) ], _) when (match typeOf x |> Option.map IR.stripUnits with
                                                              | Some (IRTTuple _) -> true
                                                              | _ -> false) ->
                    (match typeOf x |> Option.map IR.stripUnits with
                     | Some (IRTTuple ts) -> List.tryItem (int i) ts
                     | _ -> None)
                | IRTupleProj (x, i, flat) ->
                    let rec leaves (t: IRType) =
                        match IR.stripUnits t with
                        | IRTTuple ts -> ts |> List.collect leaves
                        | t -> [ t ]
                    (match typeOf x |> Option.map IR.stripUnits with
                     | Some (IRTTuple ts) -> List.tryItem i (if flat then ts |> List.collect leaves else ts)
                     | _ -> None)
                | IRFieldAccess (o, fld) ->
                    (match typeOf o |> Option.map IR.stripUnits with
                     | Some (IRTNamed sn) ->
                         Map.tryFind sn structFields
                         |> Option.bind (List.tryFind (fun (n, _) -> n = fld))
                         |> Option.map snd
                     | _ -> None)
                | _ -> None
            match structural with
            | Some t -> Some t
            | None -> exprTypeIfKnown e
        let keyTag (e: IRExpr) : string option =
            match typeOf e with
            | Some (ArrayElem at) -> tagOf at.ElemType
            | Some t -> tagOf t
            | None -> None
        let refuseIn (fname: string) (span: Blade.Ast.Span) (tag: string) (what: string) =
            raise (Blade.Diagnostics.BladeDiagnosticException (
                Blade.Diagnostics.mkError "BL4003" Blade.Diagnostics.PhConstraints span
                    ($"'{fname}' is specialized at the EnumIdx type '{displayTagName tag}' and uses its values in a way that reads "
                     + $"their POSITIONS ({what}): a value of an EnumIdx is a KEY, represented as its position. "
                     + "Spell the keys at the call -- f(Int64(c)), or f(Int64(xs)) for an array -- or in the body.")))
        let rec hasLitPattern (p: IRPattern) =
            match p with
            | IRPatLit _ -> true
            | IRPatWild | IRPatVar _ | IRPatVariant (_, _, None, _) -> false
            | IRPatTuple ps -> ps |> List.exists hasLitPattern
            | IRPatCons (h, t) -> hasLitPattern h || hasLitPattern t
            | IRPatVariant (_, _, Some q, _) -> hasLitPattern q
            | IRPatStruct (_, flds) -> flds |> List.exists (snd >> hasLitPattern)
        // An EnumIdx tag anywhere inside a type (a tuple component, a struct
        // field, an array element) -- fuel-bounded through struct fields.
        let rec containsKey (fuel: int) (t: IRType) : string option =
            if fuel <= 0 then None else
            match IR.stripUnits t with
            | ArrayElem at -> containsKey (fuel - 1) at.ElemType
            | IRTTuple ts -> ts |> List.tryPick (containsKey (fuel - 1))
            | IRTNamed sn ->
                Map.tryFind sn structFields
                |> Option.bind (List.tryPick (fun (_, u) -> containsKey (fuel - 1) u))
            | u -> tagOf u
        // A LITERAL pattern at a position of an EnumIdx type inside a matched
        // value -- `(100, _)` against a tuple whose first component is R
        // (Codex review round 2: a tuple scrutinee hid the R component from
        // the scalar check, and the literal compared with the position).
        // Where the pattern's sub-type cannot be followed, any literal under
        // a value that contains an EnumIdx counts (fail closed).
        let rec litAtKey (p: IRPattern) (t: IRType) : string option =
            match p, IR.stripUnits t with
            | IRPatLit _, u -> tagOf u
            | (IRPatWild | IRPatVar _), _ -> None
            | IRPatTuple ps, IRTTuple ts when ps.Length = ts.Length ->
                List.zip ps ts |> List.tryPick (fun (q, u) -> litAtKey q u)
            | IRPatStruct (_, flds), IRTNamed sn when structFields.ContainsKey sn ->
                let fs = structFields[sn]
                flds |> List.tryPick (fun (n, q) ->
                    match fs |> List.tryFind (fun (fn, _) -> fn = n) with
                    | Some (_, u) -> litAtKey q u
                    | None -> if hasLitPattern q then containsKey 8 t else None)
            | _, u -> if hasLitPattern p then containsKey 8 u else None
        // The slot each subscript of a read addresses, by tag: a rank-k compact
        // group read by its coordinates takes k of them.
        let slotTagsOf (arr: IRExpr) (idxs: IRExpr list) : string option list =
            match exprTypeIfKnown arr with
            | Some (ArrayElem at) when idxs.Length > at.IndexTypes.Length ->
                at.IndexTypes |> List.collect (fun ix -> List.replicate (max 1 ix.Rank) ix.Tag)
            | Some (ArrayElem at) -> at.IndexTypes |> List.map (_.Tag)
            | _ -> []
        let checkSpecialized (f: IRCallable) =
            let fname = f.SourceName
            paramTypes.Clear()
            f.Params |> List.iter (fun p -> paramTypes[p.VarId] <- p.Type)
            letValues.Clear()
            iterIRExpr (fun e ->
                match e with
                | IRLet (id, v, _) -> letValues[id] <- v
                | _ -> ()) f.Body
            // The bounds check on a subscript of a slot of R by a value of R
            // (Zonk.guardIndex) compares the ordinal with the extent: the position
            // is what it checks, so its two comparisons are no observation.
            let boundsChecks = System.Collections.Generic.HashSet<IRExpr>(HashIdentity.Reference)
            iterIRExpr (fun e ->
                match e with
                | IRIndex (arr, idxs, _) ->
                    let slots = slotTagsOf arr idxs
                    idxs |> List.iteri (fun k ix ->
                        match ix with
                        | IRLet (_, IRConstraintCheck (IRBinOp (_, IRAnd, lo, hi, _), "BL8006", _, _), IRVar _)
                        | IRLet (_, _, IRLet (_, IRConstraintCheck (IRBinOp (_, IRAnd, lo, hi, _), "BL8006", _, _), IRVar _))
                                when (keyTag ix).IsSome && List.tryItem k slots = Some (keyTag ix) ->
                            boundsChecks.Add lo |> ignore
                            boundsChecks.Add hi |> ignore
                        | _ -> ())
                | _ -> ()) f.Body
            let judge (e: IRExpr) =
                let (ExprShape (children, _)) = e
                (match e with
                 | IRMatch (scr, cases) ->
                     (match typeOf scr with
                      | Some st ->
                          cases |> List.iter (fun c ->
                              match litAtKey c.Pattern st with
                              | Some tag -> refuseIn fname Blade.Ast.noSpan tag "a literal pattern compares a position with a key"
                              | None -> ())
                      | None -> ())
                 | _ -> ())
                // A child that IS a value of R (or an array of them), or an
                // aggregate CONTAINING one (a tuple, a struct): either may only
                // travel (round 2: judging only the first let an aggregate's R
                // component reach an observing node unexamined).
                let rTagOf (c: IRExpr) =
                    match keyTag c with
                    | Some t -> Some t
                    | None -> typeOf c |> Option.bind (containsKey 8)
                match children |> List.tryPick (fun c -> rTagOf c |> Option.map (fun t -> (c, t))) with
                | None -> ()
                | Some (_, tag) ->
                    let sameTag (a: IRExpr) (b: IRExpr) =
                        match keyTag a, keyTag b with
                        | Some x, Some y -> x = y
                        | _ -> false
                    match e with
                    | IRLet _ | IRApp _ | IRTuple _ | IRStructLit _ | IRArrayLit _ | IRTupleCons _ | IRTupleProj _
                    | IRTupleDecons _ | IRFieldAccess _ | IRIf _ | IRSequence _ | IRAssignAt _ | IRCompute _ | IRPure _
                    | IRBind _ | IRMethodFor _ | IRObjectFor _ | IRApplyCombinator _ | IRZip _ | IRExtent _ | IRRank _
                    | IRMask _ | IRGroupKeys _ | IRGroupBy _ | IRUnique _ | IRStack _ | IRJoin _ | IRSubset _
                    | IRTranspose _ | IRCurry _ | IRReverse _ | IRPolyIndex _ | IRPolyTail _
                    | IRFusion _ | IRParallel _ | IRComposeApply _ | IRFunctorMap _ | IRGuard _ | IRFallback _
                    | IRForRange _ | IRConstraintCheck _ | IRBreakIf _ -> ()
                    | IRIndex (arr, idxs, _) ->
                        let keyTable =
                            match arr with
                            | IRArrayLit (elems, _) -> elems |> List.forall (function IRLit (IRLitInt _) -> true | _ -> false)
                            | _ -> false
                        let slots = slotTagsOf arr idxs
                        idxs |> List.iteri (fun k ix ->
                            match keyTag ix with
                            | Some t when not keyTable && List.tryItem k slots <> Some (Some t) ->
                                refuseIn fname Blade.Ast.noSpan t "a subscript of a slot of another type"
                            | _ -> ())
                    | IRBinOp (_, (IREq | IRNeq), l, r, _) when sameTag l r -> ()
                    // Two aggregates of ONE type (a tuple or struct holding values of R):
                    // componentwise equality of positions is equality of keys.
                    | IRBinOp (_, (IREq | IRNeq), l, r, _)
                        when (match typeOf l, typeOf r with
                              | Some a, Some b -> IR.stripUnits a = IR.stripUnits b && (keyTag l).IsNone
                              | _ -> false) -> ()
                    | IRContains (a, v) when sameTag a v -> ()
                    | (IRIntersect (a, b) | IRUnion (a, b)) when sameTag a b -> ()
                    | IRReduce (_, IRVar _, _) | IRReduceCompute (_, IRVar _, _) -> ()
                    | IRSort (_, key) ->
                        (match exprTypeIfKnown key with
                         | Some (FuncElem (_, ret)) when (tagOf ret).IsSome ->
                             refuseIn fname Blade.Ast.noSpan tag "a sort keyed by the value itself orders the positions"
                         | _ -> ())
                    | IRMatch (scr, cases) ->
                        if (keyTag scr).IsSome && cases |> List.exists (fun c -> hasLitPattern c.Pattern) then
                            refuseIn fname Blade.Ast.noSpan tag "a literal pattern compares a position with a key"
                    | IRBinOp (_, op, _, _, loc) ->
                        let span = if isNull loc then Blade.Ast.noSpan else loc.Span
                        refuseIn fname span tag $"the operator {op}"
                    | IRUnaryOp (op, _) -> refuseIn fname Blade.Ast.noSpan tag $"the operation {op}"
                    | _ ->
                        let kind = (Microsoft.FSharp.Reflection.FSharpValue.GetUnionFields(e, typeof<IRExpr>) |> fst).Name
                        refuseIn fname Blade.Ast.noSpan tag $"the operation {kind}"
            iterIRExpr (fun e -> if not (boundsChecks.Contains e) then judge e) f.Body
        modul.Functions |> List.filter (fun f -> f.Name.Contains "_HM") |> List.iter checkSpecialized

/// Post-monomorphization: the EMPTY-PACK ARM of an arity-polymorphic function (`| 0 -> 1.0` in `cp(a: Poly<T^1>)`)
/// is its own zero-parameter specialization (`cp_arity_0`), which no instance's types reach, so its literal stayed a
/// Float64 at a Float32 instance and g++ refused the narrowing (BL9002; ledger G455). When that body is a
/// literal-only expression, every call of it is replaced by the literal itself -- the value it returns -- which then
/// takes its partner's width like any literal beside a generic operand (adaptFloatLiteralsModule, next).
let inlineLiteralArityBasesModule (modul: IRModule) : IRModule =
    // WALKER: whitelist -- admits literal-only trees (a number, its negation, a math intrinsic, + - * / of them); default false =
    // "not a literal body", safe because such a call is simply left as the call it was
    let rec literalTree (e: IRExpr) =
        match e with
        | IRLit (IRLitFloat _ | IRLitFloat32 _ | IRLitInt _) -> true
        | IRUnaryOp ((IRNeg | IRMath _), x) -> literalTree x
        | IRBinOp (IRElementwise, (IRAdd | IRSub | IRMul | IRDiv), l, r, _) -> literalTree l && literalTree r
        | _ -> false
    let emptyPack = modul.Functions |> List.filter (fun f -> f.Name.Contains "_arity_" && f.Params.IsEmpty)
    let bases =
        emptyPack
        |> List.filter (fun f -> literalTree f.Body)
        |> List.map (fun f -> f.Id, f.Body)
        |> Map.ofList
    // An empty-pack arm that COMPUTES its Float64 value (not a literal) beside a Float32 instance's operand has no
    // width to take: refused, coded, instead of reaching g++ as a narrowing (BL9002).
    let computed =
        emptyPack
        |> List.filter (fun f -> not (literalTree f.Body) && IR.stripUnits f.RetType = IRTScalar ETFloat64)
        |> List.map (fun f -> f.Id, f)
        |> Map.ofList
    if not computed.IsEmpty then
        let narrow (e: IRExpr) =
            match exprTypeIfKnown e |> Option.map IR.stripUnits with
            | Some (IRTScalar (ETFloat32 | ETComplex64)) -> true
            | Some (ArrayElem a) -> (match IR.stripUnits a.ElemType with IRTScalar (ETFloat32 | ETComplex64) -> true | _ -> false)
            | _ -> false
        let check (e: IRExpr) =
            match e with
            | IRBinOp (_, _, (CallOfNamed (id, _, [], _)), other, loc)
            | IRBinOp (_, _, other, (CallOfNamed (id, _, [], _)), loc) when computed.ContainsKey id && narrow other ->
                let f = computed[id]
                let span = if isNull loc then Blade.Ast.noSpan else loc.Span
                raise (Blade.Diagnostics.BladeDiagnosticException (
                    Blade.Diagnostics.mkError "BL3020" Blade.Diagnostics.PhTypes span
                        $"implicit numeric conversion: the empty-pack arm of '{f.SourceName}' computes a Float64 value, and this instance's operands are Float32 -- write the arm as a literal (it then takes the instance's width) or convert the arguments to Float64"))
            | _ -> ()
        modul.Functions |> List.iter (fun f -> iterIRExpr check f.Body)
        modul.Bindings |> List.iter (fun b -> iterIRExpr check b.Value)
    if bases.IsEmpty then modul
    else
        let resolve (e: IRExpr) : IRExpr =
            match e with
            | CallOfNamed (id, _, [], _) when bases.ContainsKey id -> bases[id]
            | _ -> e
        { modul with
            Functions = modul.Functions |> List.map (fun f -> { f with Body = mapIRExpr resolve f.Body })
            Bindings = modul.Bindings |> List.map (fun b -> { b with Value = mapIRExpr resolve b.Value }) }

/// Post-monomorphization: FLOAT LITERALS ARE WIDTH-POLYMORPHIC (formalism
/// 2.4: `a32 * 1.0` stays Float32), and the checker adapts a literal to a
/// Float32 / Complex64 partner when it types the op (inferBinOp's
/// adaptFloatLit). In a GENERIC body the partner is still a signature
/// variable then (`function addone(x: T) = x + 1.0`, typed `T`), so the
/// literal stayed Float64 -- and a Float32 clone computed `x + 1.0` in double
/// and returned it as the float `T` (g++ -Werror=float-conversion, BL9002).
/// The clone's operand types are concrete here: the same adaptation, once
/// the partner is known. An elementwise op over a Float32 / Complex64 operand
/// (scalar, or an array of them that lowerArrayBinOpsModule broadcasts next)
/// and a bare Float64 literal (or its negation) takes the literal at Float32.
let adaptFloatLiteralsModule (modul: IRModule) : IRModule =
    let isNarrow (t: IRType option) =
        let narrowElem (t: IRType) =
            match IR.stripUnits t with
            | IRTScalar (ETFloat32 | ETComplex64) -> true
            | IRTIdxTagged (inner, _) ->
                (match IR.stripUnits inner with IRTScalar (ETFloat32 | ETComplex64) -> true | _ -> false)
            | _ -> false
        match t with
        | Some (ArrayElem a) -> narrowElem a.ElemType
        | Some t -> narrowElem t
        | None -> false
    // A LITERAL-ONLY float subtree (round 6, review core-1 S1: the checker
    // keeps `x * (0.1 + 0.2)` beside an open `x` at the wide width) is
    // rebuilt WHOLE at Float32 from its doubles -- not just a bare leaf -- so
    // a Float32 instance computes the constant in Float32, as the explicit
    // Float32 spelling does.
    // WALKER: whitelist -- admits int-literal-only trees (lit, neg, + - * / % ^); default false = "not a literal tree", safe because misfitAt / narrowLit / floatTree then neither narrow nor refuse, the literal keeps its width
    let rec intLiteralTree (e: IRExpr) =
        match e with
        | IRLit (IRLitInt _) -> true
        | IRUnaryOp (IRNeg, x) -> intLiteralTree x
        | IRBinOp (IRElementwise, (IRAdd | IRSub | IRMul | IRDiv | IRMod | IRCaret), l, r, _) ->
            intLiteralTree l && intLiteralTree r
        | _ -> false
    // WALKER: whitelist -- rebuilds a float-literal-only tree at Float32; default None = "not narrowable", safe because adapt then leaves the tree at its written width (admitted set equals floatTree's, misfit checked first)
    let rec narrowLit (e: IRExpr) : IRExpr option =
        match e with
        | IRLit (IRLitFloat v) -> Some (IRLit (IRLitFloat32 (float32 v)))
        | IRUnaryOp ((IRNeg | IRMath _) as u, x) -> narrowLit x |> Option.map (fun x' -> IRUnaryOp (u, x'))
        | IRBinOp (IRElementwise, (IRAdd | IRSub | IRMul | IRDiv | IRMath2 _ as op), l, r, loc) ->
            (match narrowLit l, narrowLit r with
             | Some l', Some r' -> Some (IRBinOp (IRElementwise, op, l', r', loc))
             | _ -> None)
        | IRBinOp (IRElementwise, IRCaret, l, r, loc) ->
            match narrowLit l, narrowLit r with
            | Some l', Some r' -> Some (IRBinOp (IRElementwise, IRCaret, l', r', loc))
            | Some l', None when intLiteralTree r -> Some (IRBinOp (IRElementwise, IRCaret, l', r, loc))
            | _ -> None
        | _ -> None
    // Integer trees need the same per-instance treatment. Cast EACH leaf,
    // so Int32 overflow happens before a later division, not at the result.
    // Existing casts are barriers: this only retypes width-flexible literals.
    // WALKER: whitelist -- casts each fitting int leaf of a literal-only tree to Int32; default None = "not narrowable", safe because adapt then leaves the tree wide; Some only when every leaf fits
    let rec narrowInt (et: ElemType) (e: IRExpr) : IRExpr option =
        let at32 x = IRUnaryOp (IRCast (et, SrcLoc.Nowhere), x)
        match e with
        | IRLit (IRLitInt n) when et = ETNat64 || LiteralDefaults.intFits et n -> Some (at32 e)
        | NegIntLit n when (et = ETNat32 || et = ETNat64) && n > 0L -> None
        | NegIntLit 2147483648L when et = ETInt32 -> Some (at32 (IRLit (IRLitInt -2147483648L)))
        | IRUnaryOp (IRNeg, x) -> narrowInt et x |> Option.map (fun x' -> IRUnaryOp (IRNeg, x'))
        | IRBinOp (IRElementwise, (IRAdd | IRSub | IRMul | IRDiv | IRMod | IRCaret as op), l, r, loc) ->
            match narrowInt et l, narrowInt et r with
            | Some l', Some r' -> Some (IRBinOp (IRElementwise, op, l', r', loc))
            | _ -> None
        | _ -> None
    // the integer types a flexible Int64 literal is narrowed to: Int32, Nat32 and Nat64
    let narrowIntOf ty =
        let ofElem t = match IR.stripUnits t with IRTScalar (ETInt32 | ETNat32 | ETNat64 as et) -> Some et | _ -> None
        match ty with
        | Some (ArrayElem a) -> ofElem a.ElemType
        | Some t -> ofElem t
        | None -> None
    // R19, THE INSTANCE HALF OF THE LITERAL-FIT RULE: narrowInt / narrowLit
    // narrow a literal-only tree only when every leaf fits the narrow width;
    // a tree of the right class with a leaf that does not fit was silently
    // left wide here (and wrapped / overflowed at the narrow slot it meets).
    // Every narrowing this pass would attempt instead REFUSES such a tree
    // (BL3020, LiteralDefaults.misfitMessage): the first leaf that does not
    // fit, a negated literal judged whole (`-2147483648` fits Int32).
    // WALKER: whitelist -- finds the first int leaf that does not fit Int32; default None, safe because misfitAt runs it only on trees intLiteralTree admitted, whose every node is a listed arm
    let rec intMisfit (et: ElemType) (e: IRExpr) : string option =
        match e with
        | IRLit (IRLitInt n) when et <> ETNat64 && not (LiteralDefaults.intFits et n) -> Some (LiteralDefaults.intText n)
        | NegIntLit n ->
            if LiteralDefaults.intFits et (-n) then None else Some (LiteralDefaults.negIntText n)
        | IRUnaryOp (IRNeg, x) -> intMisfit et x
        | IRBinOp (IRElementwise, _, l, r, _) -> intMisfit et l |> Option.orElseWith (fun () -> intMisfit et r)
        | _ -> None
    // WALKER: whitelist -- admits float-literal-only trees (lit, neg/math, + - * / math2, ^ int); default false = "not a literal tree", safe because adapt / misfitAt then neither refuse nor narrow (narrowLit admits the same set)
    let rec floatTree (e: IRExpr) =
        match e with
        | IRLit (IRLitFloat _) -> true
        | IRUnaryOp ((IRNeg | IRMath _), x) -> floatTree x
        | IRBinOp (IRElementwise, (IRAdd | IRSub | IRMul | IRDiv | IRMath2 _), l, r, _) -> floatTree l && floatTree r
        | IRBinOp (IRElementwise, IRCaret, l, r, _) -> floatTree l && (floatTree r || intLiteralTree r)
        | _ -> false
    // WALKER: whitelist -- finds the first float leaf that misfits Float32; default None, safe because adapt and misfitAt run it only on trees floatTree admitted, every node of which is a listed arm
    let rec floatMisfit (e: IRExpr) : string option =
        match e with
        | IRLit (IRLitFloat v) when not (LiteralDefaults.floatFits ETFloat32 v) -> Some (LiteralDefaults.floatText v)
        | IRUnaryOp (IRNeg, IRLit (IRLitFloat v)) when not (LiteralDefaults.floatFits ETFloat32 v) ->
            Some ("-" + LiteralDefaults.floatText v)
        | IRUnaryOp (_, x) -> floatMisfit x
        | IRBinOp (IRElementwise, IRCaret, l, r, _) when not (floatTree r) -> floatMisfit l
        | IRBinOp (IRElementwise, _, l, r, _) -> floatMisfit l |> Option.orElseWith (fun () -> floatMisfit r)
        | _ -> None
    let narrowElemOf (t: IRType option) =
        let elemOf (t: IRType) =
            match IR.stripUnits t with
            | IRTScalar et -> Some et
            | IRTIdxTagged (inner, _) -> (match IR.stripUnits inner with IRTScalar et -> Some et | _ -> None)
            | _ -> None
        match t with
        | Some (ArrayElem a) -> elemOf a.ElemType
        | Some t -> elemOf t
        | None -> None
    let mutable owner : string = ""
    let refuseMisfit (loc: SrcLoc) (target: IRType option) (text: string) =
        let span =
            if not (isNull loc) && loc.Span.StartLine > 0 then loc.Span
            else IR.declSpanOf owner
        let et = narrowElemOf target |> Option.defaultValue ETInt32
        raise (Blade.Diagnostics.BladeDiagnosticException (
            Blade.Diagnostics.mkError "BL3020" Blade.Diagnostics.PhTypes span (LiteralDefaults.misfitMessage et text)))
    // The narrowing a tree meets at a narrow position: Some misfit text when
    // the tree is literal-only of the position's class with a leaf that does
    // not fit (refused), None otherwise (narrowed, or not a literal tree).
    let misfitAt (target: IRType option) (intAllowed: bool) (tree: IRExpr) : string option =
        match narrowIntOf target with
        | Some et -> if intAllowed && intLiteralTree tree then intMisfit et tree else None
        | None ->
        if isNarrow target then
            if floatTree tree then floatMisfit tree else None
        else None
    // R19 (lane a2): a float literal whose SPELLING its double cannot hold
    // reaches the IR as Lowering's marker, an explicit Float64 cast carrying
    // the literal's span (Ast.DegenerateFloatLiterals). Met by a narrow
    // Float32 / Complex64 position at an instance, it is refused at the
    // literal: never narrowed, never handed to a Float32 slot as a Float64.
    // Refused exactly where a finite misfit at the same position is (the call
    // or the operator, refuseMisfit), so the two spellings agree.
    let degenerateAt (target: IRType option) (tree: IRExpr) : string option =
        if not (isNarrow target) then None
        else
            let marker (e: IRExpr) =
                match e with
                | IRUnaryOp (IRCast (ETFloat64, loc), IRLit (IRLitFloat v))
                    when not (isNull loc) && Blade.Ast.DegenerateFloatLiterals.isDegenerate loc.Span ->
                    Some (LiteralDefaults.floatTextAt v loc.Span)
                | _ -> None
            // (G275: the marker may sit anywhere in a literal-only tree --
            // `v * (1e-400 + 1.0)` -- and is judged by its own spelling there.)
            // WALKER: whitelist -- finds a degenerate-literal marker in a literal tree; default None, safe because degenerateAt runs it only when literalOnly admitted the tree, and literalOnly admits exactly find's arms
            let rec find (e: IRExpr) : string option =
                match marker e with
                | Some t -> Some t
                | None ->
                match e with
                | IRUnaryOp (IRNeg, inner) -> find inner |> Option.map (fun t -> if (marker inner).IsSome then "-" + t else t)
                | IRUnaryOp (IRMath _, inner) -> find inner
                | IRBinOp (_, (IRAdd | IRSub | IRMul | IRDiv | IRMath2 _ | IRCaret), l, r, _) ->
                    find l |> Option.orElseWith (fun () -> find r)
                | _ -> None
            // only inside a LITERAL-ONLY tree (a non-literal leaf is the
            // partner of its own operator, judged there)
            // WALKER: whitelist -- admits literal-only trees incl. the degenerate marker; default false = "has a non-literal leaf", safe because degenerateAt then defers to the leaf's own operator (adapt visits every binop) and narrowLit does not narrow such a tree
            let rec literalOnly (e: IRExpr) =
                match e with
                | IRLit (IRLitFloat _ | IRLitInt _) -> true
                | IRUnaryOp (IRCast (ETFloat64, _), IRLit (IRLitFloat _)) -> (marker e).IsSome
                | IRUnaryOp ((IRNeg | IRMath _), x) -> literalOnly x
                | IRBinOp (_, (IRAdd | IRSub | IRMul | IRDiv | IRMath2 _ | IRCaret), l, r, _) ->
                    literalOnly l && literalOnly r
                | _ -> false
            match marker tree with
            | Some t -> Some t
            | None -> if literalOnly tree then find tree else None
    // The literals a JOIN takes its value from -- an arm of an `if` or a `match`
    // seen through its lets, a cell, a seed -- at the width the instance gave the
    // join (the checker typed them as its variable, and judged them at the call:
    // GOLiteralJoin). None = no literal there to narrow.
    // WALKER: spine -- narrows the float literal trees an expression may yield; default None = "yields no bare literal", safe because the value then keeps its own width
    let rec narrowYield (e: IRExpr) : IRExpr option =
        match e with
        | _ when floatTree e -> narrowLit e
        | IRLet (id, v, body) -> narrowYield body |> Option.map (fun b -> IRLet (id, v, b))
        | IRIf (c, a, b) ->
            (match narrowYield a, narrowYield b with
             | None, None -> None
             | a', b' -> Some (IRIf (c, Option.defaultValue a a', Option.defaultValue b b')))
        | IRMatch (s, cases) ->
            let bodies = cases |> List.map (fun c -> narrowYield c.Body)
            if bodies |> List.forall Option.isNone then None
            else Some (IRMatch (s, List.map2 (fun (c: IRMatchCase) b -> { c with Body = Option.defaultValue c.Body b }) cases bodies))
        | _ -> None
    // The type of a value an expression may yield, where one is known narrow.
    // WALKER: spine -- finds a Float32 / Complex64 value among the arms of a join; default the node's own known type, safe because an unknown one narrows nothing
    let rec yieldsNarrow (e: IRExpr) : bool =
        match e with
        | IRLet (_, _, body) -> yieldsNarrow body
        | IRIf (_, a, b) -> yieldsNarrow a || yieldsNarrow b
        | IRMatch (_, cases) -> cases |> List.exists (fun c -> yieldsNarrow c.Body)
        | _ -> isNarrow (exprTypeIfKnown e)
    // What a kernel or lambda captures at a narrow type (a read its body has, not the block's).
    let narrowCaptures =
        lazy (modul.Functions |> List.collect _.Captures |> List.filter (fun c -> isNarrow (Some c.Type)) |> List.map _.Id |> Set.ofList)
    let adapt (e: IRExpr) : IRExpr option =
        match e with
        | IRIf _ | IRMatch _ when yieldsNarrow e -> narrowYield e
        | IRArrayLit (cells, ty) when isNarrow (Some ty.ElemType) ->
            let cells' = cells |> List.map narrowYield
            if cells' |> List.forall Option.isNone then None
            else Some (IRArrayLit (List.map2 Option.defaultValue cells cells', ty))
        // `let s: T = 0.5` in a generic body: the literal is of the type its reads have.
        | IRLet (id, v, body) when floatTree v
                                   && (narrowCaptures.Value.Contains id
                                       || existsIRExpr (function IRVar (i, t) when i = id -> isNarrow (Some t) | _ -> false) body) ->
            floatMisfit v |> Option.iter (refuseMisfit SrcLoc.Nowhere (Some (IRTScalar ETFloat32)))
            narrowLit v |> Option.map (fun v' -> IRLet (id, v', body))
        | IRReduce (arr, k, Some seed) when isNarrow (exprTypeIfKnown arr) ->
            narrowYield seed |> Option.map (fun s -> IRReduce (arr, k, Some s))
        | IRReduceCompute (comp, k, seed) when
                (match exprTypeIfKnown k |> Option.map IR.stripUnits with
                 | Some (FuncElem (acc :: _, _)) -> isNarrow (Some acc)
                 | _ -> isNarrow (exprTypeIfKnown comp)) ->
            narrowYield seed |> Option.map (fun s -> IRReduceCompute (comp, k, s))
        | IRBinOp ((IRElementwise | IROuter) as mode, op, l, r, loc) ->
            // R19 / G275 (2): a float literal tree beside a narrow partner is
            // judged BEFORE it is narrowed -- narrowLit rounds any double, so
            // `z * 1e100` over a Float32 `z` (a let-bound lambda's parameter
            // the first call decided) became an infinity silently.
            (let tl, tr = exprTypeIfKnown l, exprTypeIfKnown r
             if isNarrow tl then
                 degenerateAt tl r |> Option.iter (refuseMisfit loc tl)
                 if floatTree r then floatMisfit r |> Option.iter (refuseMisfit loc tl)
             if isNarrow tr then
                 degenerateAt tr l |> Option.iter (refuseMisfit loc tr)
                 if floatTree l then floatMisfit l |> Option.iter (refuseMisfit loc tr))
            (match narrowLit r, narrowLit l with
             | Some r', _ when isNarrow (exprTypeIfKnown l) -> Some (IRBinOp (mode, op, l, r', loc))
             | _, Some l' when isNarrow (exprTypeIfKnown r) -> Some (IRBinOp (mode, op, l', r, loc))
             | _ ->
                 let narrowed (partner: IRExpr) (e: IRExpr) =
                     if op = IRCaret then None
                     else narrowIntOf (exprTypeIfKnown partner) |> Option.bind (fun et -> narrowInt et e)
                 match narrowed l r, narrowed r l with
                 | Some r', _ -> Some (IRBinOp (mode, op, l, r', loc))
                 | _, Some l' -> Some (IRBinOp (mode, op, l', r, loc))
                 | _ ->
                     let tl, tr = exprTypeIfKnown l, exprTypeIfKnown r
                     degenerateAt tl r |> Option.iter (refuseMisfit loc tl)
                     degenerateAt tr l |> Option.iter (refuseMisfit loc tr)
                     match misfitAt tl (op <> IRCaret) r, misfitAt tr (op <> IRCaret) l with
                     | Some text, _ -> refuseMisfit loc tl text
                     | _, Some text -> refuseMisfit loc tr text
                     | _ -> None)
        | IRApp (f, args, retTy) ->
            match exprTypeIfKnown f |> Option.map IR.stripUnits with
            | Some (FuncElem (slots, _)) when slots.Length = args.Length ->
                let loc = match e with IRAppAt (_, _, _, l) -> l | _ -> SrcLoc.Nowhere
                List.iter2 (fun slot arg ->
                    degenerateAt (Some slot) arg |> Option.iter (refuseMisfit loc (Some slot))
                    match misfitAt (Some slot) true arg with
                    | Some text -> refuseMisfit loc (Some slot) text
                    | None -> ()) slots args
                let replacements =
                    List.map2 (fun slot arg ->
                        match narrowIntOf (Some slot) with
                        | Some et -> narrowInt et arg
                        | None ->
                        if isNarrow (Some slot) then narrowLit arg
                        else None) slots args
                if replacements |> List.exists Option.isSome then
                    Some (withAppParts e (f, List.map2 Option.defaultValue args replacements, retTy))
                else None
            | _ -> None
        | _ -> None
    let hit =
        let mutable hit = false
        let scan (b: IRExpr) =
            if not hit then
                iterIRExpr (fun e -> if not hit && (adapt e).IsSome then hit <- true) b
        modul.Functions |> List.iter (fun f -> owner <- f.SourceName; scan f.Body)
        modul.Bindings |> List.iter (fun b -> owner <- b.Name; scan b.Value)
        hit
    if not hit then modul
    else
    let rewrite b = b |> mapIRExpr (fun e -> adapt e |> Option.defaultValue e)
    { modul with
        Functions = modul.Functions |> List.map (fun f -> owner <- f.SourceName; { f with Body = rewrite f.Body })
        Bindings = modul.Bindings |> List.map (fun b -> owner <- b.Name; { b with Value = rewrite b.Value }) }

/// Post-monomorphization rewrite: a raw *elementwise* `IRBinOp` whose
/// operands are BOTH arrays becomes the `method_for(zip ..) <@> kernel |>
/// compute` co-iteration combinator -- the same shape TypeCheck.inferBinOp
/// synthesizes for a top-level `x + y`.
///
/// Pack-element operands can't be recognized at lowering/type-check time:
/// in `firstsum(A: Poly<T^1>) = A[0] + A[1]` the element type is
/// unresolved until Poly + HM specialization substitutes the concrete
/// `Array<..>` in. Running here (after BOTH monomorphizers) the operand
/// types are concrete. Without this the binop stays a raw `Array op Array`
/// with no C++ operator overload, and the interpreter rejects it (BL8010).
///
/// The synthesized `lambda(a, b) -> a op b` kernel closes over nothing.
/// Only Elementwise mode is rewritten (pack-element `A[i] + A[j]`); outer
/// products are left untouched. An array/scalar pair becomes the one-array
/// map TypeCheck synthesizes for it (`broadcastScalar` below).
///
/// `programFuncs` is every callable of the program: a name the scalar operand
/// reads is a CAPTURE of the synthesized kernel unless it is a callable, and
/// a callable may live in another module.
/// The array identity a co-iteration/map operand carries: one per distinct
/// operand variable, so codegen's symmetry deduction treats `A_0 + A_1` as two
/// different arrays (and `A_0 + A_0` as the same array). A NON-variable
/// operand (a pack element `A[0]`, a computed subexpression) has no key of its
/// own, so it gets a FRESH literal identity per operand: two such operands are
/// never one array (fail closed: an equal-looking expression is not proved the
/// same storage). Before docs/plans/plan-identity-transpose-compute.md 2.7 every
/// non-variable operand shared the constant `AIDVariable "__coi"`, so `A[0]`
/// and `A[1]` answered the SAME identity.
let internal coIterIdentityOf (builder: IRBuilder) (e: IRExpr) : ArrayIdentity =
    match e with
    | IRVar (id, _) -> AIDVariable $"__coi{id}"
    | _ -> AIDLiteral (builder.FreshId())

/// `method_for(arr) <@> kernel` over ONE array with a scalar kernel, as the
/// bare (deferred, unforced) combinator node. `lowerArrayBinOpsModule` wraps
/// it in `IRCompute`; Optimize's sibling-fold pass uses it bare as a join leaf.
let internal mapOneArrayApply (builder: IRBuilder) (arr: IRExpr) (la: IRArrayType) (kernel: IRExpr) (outputType: IRType) : IRExpr =
    let ident = coIterIdentityOf builder arr
    let sdims = la.IndexTypes.Length
    let mfInfo : MethodForInfo =
        { Arrays = [arr]; Identities = [ident]; ArrayTypes = [la]
          SDimsPerArray = [sdims]; TotalSDims = sdims; SharedIndexTypes = [] }
    let applyInfo : ApplyInfo =
        { Loop = IRMethodFor mfInfo
          Kernel = kernel
          Arrays = [arr]; Identities = [ident]; ArrayTypes = [la]
          SharedIndexTypes = []; SymcomStates = [SCNeither]; TriangularLevels = [false]
          SDimsPerArray = [sdims]; KernelInputRanks = [0]; KernelOutputRank = 0
          KernelTDims = []; SpeedupFactor = 1L; ReynoldsSpeedup = 1L; HasReynolds = false
          OutputType = outputType; IsCoIteration = false }
    IRApplyCombinator applyInfo

/// HYGIENIC REBINDING THROUGH THE CLOSURE GRAPH (gap G93). Renaming a body's
/// binders (`renames`: old id -> (fresh id, emitted name)) must also rename
/// every CAPTURE of them: a lambda lifted out of that body names a captured
/// binder in its Captures list and its own body, never in the body being
/// renamed, so a rename of the body alone left the nested callable naming a
/// binder that no longer exists (the interpreter: capture not resolvable;
/// LLVM: unbound variable; C++: undeclared). ONE renaming environment is
/// threaded through every callable reachable from the body (transitively,
/// through the bodies of the callables it names): a callable that captures a
/// renamed binder -- or names one that must be cloned -- is CLONED under a
/// fresh id with its captures, parameters and lets renamed (its own binders
/// join the environment, so a lambda nested in it that captures its
/// parameters is cloned too), and the reference is redirected to the clone.
/// A callable that needs no clone is shared. Returns the rewritten body and
/// the clones, which the caller registers beside its other minted callables.
/// `onFresh fresh original` is told every binder a CLONE freshened (its
/// parameters and lets), so a caller can carry per-binder declarations onto
/// the copies (IRModule.LetMutBinders: a `let mut` in a cloned lambda body is
/// still `let mut`; deep review R12).
let internal rebindThroughClosuresWith
        (onFresh: IRId -> IRId -> unit)
        (builder: IRBuilder) (resolve: IRId -> IRCallable option)
        (renames: Map<IRId, IRId * string>) (body: IRExpr) : IRExpr * IRCallable list =
    let env = System.Collections.Generic.Dictionary<IRId, IRId * string>()
    for KeyValue (k, v) in renames do env[k] <- v
    let cloneOf = System.Collections.Generic.Dictionary<IRId, IRCallable>()
    let clones = System.Collections.Generic.List<IRCallable>()
    let callablesOf = System.Collections.Generic.Dictionary<IRId, IRCallable list>()
    // (named in a length too, `0..m(k)`)
    let callablesIn (c: IRCallable) =
        match callablesOf.TryGetValue c.Id with
        | true, cs -> cs
        | _ ->
            let cs =
                c.Body :: Blade.IRLift.embeddedExtentExprs c.Body
                |> List.map collectVarRefsIR |> Set.unionMany |> Set.toList |> List.choose resolve
            callablesOf[c.Id] <- cs
            cs
    let rec needs (visiting: Set<IRId>) (c: IRCallable) : bool =
        cloneOf.ContainsKey c.Id
        || c.Captures |> List.exists (fun cap -> env.ContainsKey cap.Id)
        || (not (visiting.Contains c.Id)
            && callablesIn c |> List.exists (fun d -> d.Id <> c.Id && needs (Set.add c.Id visiting) d))
    // A new rewriter for every callable: `env` grows with the binders of each clone,
    // and the rewriter remembers the lengths it has renamed.
    // WALKER: rule -- renames one node (a name, a let); default n = "names no renamed binder", safe because rewriterWithTypeChannel applies it bottom-up to every node and every length
    let rec rewriter () : (IRExpr -> IRExpr) * (IRType -> IRType) =
        Blade.IRLift.rewriterWithTypeChannel (fun n ->
            match n with
            | IRVar (id, t) ->
                (match env.TryGetValue id with
                 | true, (nid, _) -> IRVar (nid, t)
                 | _ ->
                     match resolve id with
                     | Some c when needs Set.empty c -> IRVar ((cloneIt c).Id, t)
                     | _ -> n)
            | IRLet (id, v, b) ->
                (match env.TryGetValue id with
                 | true, (nid, _) -> IRLet (nid, v, b)
                 | _ -> n)
            | _ -> n)
    and cloneIt (c: IRCallable) : IRCallable =
        match cloneOf.TryGetValue c.Id with
        | true, k -> k
        | _ ->
            let cid = builder.FreshId()
            let ps =
                c.Params |> List.map (fun p ->
                    let nid = builder.FreshId()
                    env[p.VarId] <- (nid, $"__fz{nid}")
                    onFresh nid p.VarId
                    { p with VarId = nid; Name = $"__fz{nid}" })
            iterIRExpr (fun x ->
                match x with
                | IRLet (id, _, _) when not (env.ContainsKey id) ->
                    let nid = builder.FreshId()
                    env[id] <- (nid, $"__v{nid}")
                    onFresh nid id
                | _ -> ()) c.Body
            let caps =
                c.Captures |> List.map (fun cap ->
                    match env.TryGetValue cap.Id with
                    | true, (nid, nm) -> { cap with Id = nid; Name = nm }
                    | _ -> cap)
            // registered BEFORE its body is rewritten, so a self-reference
            // (or a cycle back to it) names the clone
            let shell = { c with Id = cid; Name = $"__lambda_{cid}"; Params = ps; Captures = caps }
            cloneOf[c.Id] <- shell
            let rewriteExpr, rewriteTy = rewriter ()
            let k =
                { shell with
                    Body = rewriteExpr c.Body
                    RetType = rewriteTy shell.RetType
                    Params = shell.Params |> List.map (fun p -> { p with Type = rewriteTy p.Type })
                    Captures = shell.Captures |> List.map (fun cap -> { cap with Type = rewriteTy cap.Type }) }
            cloneOf[c.Id] <- k
            clones.Add k
            k
    let body' = fst (rewriter ()) body
    body', List.ofSeq clones

let internal rebindThroughClosures
        (builder: IRBuilder) (resolve: IRId -> IRCallable option)
        (renames: Map<IRId, IRId * string>) (body: IRExpr) : IRExpr * IRCallable list =
    rebindThroughClosuresWith (fun _ _ -> ()) builder resolve renames body

/// Clone a callable's parameters with fresh ids (the same callable can be
/// spliced or inlined at more than one site; ids must stay unique), renaming
/// them `__fz<id>` for hygiene, and rewrite its body onto the fresh ids. The
/// body's own `let` binders are freshened too: a kernel that was itself fused
/// binds a repeated inner value once, and splicing that kernel twice must not
/// mint one binder twice. The renaming runs through the CLOSURE GRAPH
/// (`rebindThroughClosures`, gap G93): a callable reachable from the body
/// that captures a renamed binder is cloned onto the fresh ids, and the
/// clones are returned for the caller to register beside its other mints.
/// `resolve` names the program's callables.
let internal freshenCallableWith (builder: IRBuilder) (resolve: IRId -> IRCallable option) (ik: IRCallable) : IRParam list * IRExpr * IRCallable list =
    let mapping = ik.Params |> List.map (fun p -> p.VarId, builder.FreshId())
    let letBinders =
        let acc = System.Collections.Generic.List<IRId>()
        iterIRExpr (fun e -> match e with IRLet (id, _, _) -> acc.Add id | _ -> ()) ik.Body
        acc |> Seq.distinct |> Seq.map (fun id -> id, builder.FreshId()) |> List.ofSeq
    let renames =
        Map.ofList (
            (mapping |> List.map (fun (o, n) -> (o, (n, $"__fz{n}"))))
            @ (letBinders |> List.map (fun (o, n) -> (o, (n, $"__v{n}")))))
    let params' =
        ik.Params |> List.map (fun p ->
            let (nid, nm) = renames[p.VarId]
            { p with VarId = nid; Name = nm })
    let (body', clones) = rebindThroughClosures builder resolve renames ik.Body
    params', body', clones

/// Does a callable reachable from `c`'s body (transitively) CAPTURE one of
/// `c`'s own parameters or let binders? Such a body cannot be spliced by a
/// rename or a substitution that stops at the body (gap G93): a pass that
/// does not clone through `rebindThroughClosures` declines it.
let internal nestedCapturesOwnBinder (resolve: IRId -> IRCallable option) (c: IRCallable) : bool =
    let own = System.Collections.Generic.HashSet<IRId>()
    for p in c.Params do own.Add p.VarId |> ignore
    iterIRExpr (fun e -> match e with IRLet (id, _, _) -> own.Add id |> ignore | _ -> ()) c.Body
    let seen = System.Collections.Generic.HashSet<IRId>()
    let rec reach (x: IRExpr) =
        collectVarRefsIR x |> Set.exists (fun id ->
            match resolve id with
            | Some d when d.Id <> c.Id && seen.Add d.Id ->
                d.Captures |> List.exists (fun cap -> own.Contains cap.Id) || reach d.Body
            | _ -> false)
    reach c.Body
/// `freshenCallableWith` with NO closure graph: the renaming stops at the
/// body. Sound only for a callable whose body names no callable capturing
/// one of its binders -- both remaining callers (Optimize's call elision and
/// its kept one-level inline) refuse any capturing callable in the body
/// before they freshen it (gap G93's class audit).
let internal freshenCallable (builder: IRBuilder) (ik: IRCallable) : IRParam list * IRExpr =
    let (ps, body, _) = freshenCallableWith builder (fun _ -> None) ik
    ps, body
// ---- lowerArrayBinOpsModule's pieces ------------------------------------------
/// One run of lowerArrayBinOpsModule over a module: the operator kernels it
/// mints, the function or binding being rewritten, and the capture tables.
type private ArrayBinOps =
    { Builder: IRBuilder
      NewLambdas: System.Collections.Generic.List<IRCallable>
      /// The function or binding being rewritten (the old `let mutable scope`).
      Scope: string option ref
      CallableOf: System.Collections.Generic.Dictionary<IRId, IRCallable>
      SourceNames: System.Collections.Generic.Dictionary<IRId, string>
      LocalLets: System.Collections.Generic.HashSet<IRId> }

// The function or binding being rewritten: an operator kernel minted here
// prints as its operator's function in it (`(/) in r`), as Lowering's own
// operator kernels do -- never as its emitted `__lambda_<id>`.
let private abShownAs (ab: ArrayBinOps) (what: string) (lam: IRCallable) : IRCallable =
    { lam with SourceName = anonymousCallableName ab.Scope.Value what }
// Distinct identity per distinct operand var so codegen's symmetry
// deduction treats `A_0 + A_1` as two different arrays (and `A_0 + A_0` as
// the same array -- correct commutative collapse).
// Operand type, seeing through a `|> compute` wrapper so a *nested* array
// binop -- whose inner rewrite already produced `IRCompute(IRApplyCombinator)`
// (an array-typed, but not CarriedType-tagged, node) -- is still recognized
// as an array operand by the enclosing binop (`A[0] + A[1] + A[2]`).
// WALKER: spine -- follows compute/let to the yielded operand type (carried, else a scalar exprTypeIfKnown); default None = "not a known operand", safe because abRewrite / abIsArrayBinOpTrigger then leave the op raw (g++ BL9002, never a wrong rewrite)
let rec private abOperandType e =
    match e with
    | IRCompute inner -> abOperandType inner
    // See through a let (e.g. the scalar-materialization wrapper a nested
    // array-scalar broadcast produces) to the value it ultimately yields.
    | IRLet (_, _, body) -> abOperandType body
    // An `if` / `match` choosing between ARRAY operands of one type (`(if c
    // then args[0] else args[1]) + args[1]` over an array pack; K10 finding
    // G351): its arms' type. It answered None, the op stayed raw and reached
    // g++ (BL9002, "no match for 'operator+'") in both compiled lanes. Arrays
    // only: a scalar choice keeps the default's answer, as before.
    | IRIf (_, a, b) when (match abOperandType a, abOperandType b with
                           | Some (ArrayElem _ as ta), Some tb -> ta = tb
                           | _ -> false) -> abOperandType a
    | IRMatch (_, (c0 :: _ as cases)) when (match abOperandType c0.Body with
                                            | Some (ArrayElem _ as t0) -> cases |> List.forall (fun c -> abOperandType c.Body = Some t0)
                                            | _ -> false) -> abOperandType c0.Body
    // The whole-array negation / conjugation the unary lift below makes of
    // `-args[0]` (type-preserving): `-args[0] + args[1]` reached g++ the
    // same way (BL9002).
    | IRArrayNegate x | IRArrayConjugate x when (match abOperandType x with Some (ArrayElem _) -> true | _ -> false) ->
        abOperandType x
    // (Over every axis of the value, the ones a map's kernel contributed included: `a * m`
    // with m a map of rows took a row for a cell, BL9002, gap G1146.)
    | CarriedType ty -> Some (operandAxes ty)
    // A SCALAR operand that is a construction over known operands rather
    // than a node carrying a type -- `sqrt(lmean(v * v))` (a math
    // intrinsic over a call), `lmean(v) * lmean(u)` (a scalar binop) --
    // in a generic body where `lmean : T^1 -> T^0`. Its type is an
    // inference variable when the checker meets the op, so the checker
    // leaves the op for this pass; reading only `CarriedType` here
    // answered None, nothing rewrote it, and the raw `Array op double`
    // reached g++ (BL9002: "no match for 'operator/'"). exprTypeIfKnown's
    // scalar rules are the checker's own, and every leaf still comes
    // from a carried type. SCALARS ONLY: an array answer from it would
    // widen which array operands this pass rewrites.
    | e ->
        match exprTypeIfKnown e with
        | Some (AnyPrimElem et) -> Some (IRTScalar et)
        | _ -> None
// TRIGGER PRE-SCAN. `rewrite` below fires on exactly three operand-type
// pairs -- (array, array), (array, scalar), (scalar, array) -- so a module
// with no array-typed elementwise binop anywhere cannot be changed by this
// pass, and rebuilding every function body and binding value to discover
// that is pure waste (post-TypeCheck, almost every `x + y` over arrays is
// ALREADY a combinator; this pass exists only for pack elements whose array
// type resolves after monomorphization).
//
// Deliberately an OVER-approximation: `Some _, Some (ArrayElem _)` also
// admits pairs `rewrite` falls through on, which costs a no-op pass, never
// a missed rewrite. Nesting is covered because the pass is bottom-up: an
// outer binop only becomes array-typed once an INNER one was rewritten, and
// that inner one is itself a trigger in the un-rewritten tree.
let private abIsArrayBinOpTrigger (e: IRExpr) : bool =
    match e with
    | IRBinOp ((IRElementwise | IROuter), _, l, r, _) ->
        (match abOperandType l, abOperandType r with
         | Some (ArrayElem _), Some _ | Some _, Some (ArrayElem _) -> true
         | _ -> false)
    // The lowering-time broadcast's `let s = <scalar> in <map>` (see the
    // `rewrite` arm that rebuilds it).
    | IRLet (_, _, IRApp (IRObjectFor _, [ _ ], _)) -> true
    // A binary array op lowered before arity specialization may now
    // have a scalar base-case operand. Its original loop shape is stale.
    | IRApp (IRObjectFor _, [IRTuple [_; _]], _) -> true
    // A scalar unary op over an operand the clone made an array (abLiftUnary).
    | IRUnaryOp (_, x) ->
        (match abOperandType x with
         | Some (ArrayElem _) -> true
         | _ -> false)
    | _ -> false
// WHAT A KERNEL HOLDING `e` MUST CAPTURE -- or None when `e` cannot be
// moved into one. TypeCheck gets this from the surface expression (it
// embeds the scalar operand's source in the kernel so capture analysis
// sees its names); here the operand is already IR, so the free names are
// read off the tree: every variable not bound inside `e` is a capture,
// except a callable, which contributes the captures IT forwards.
// Over-reporting is safe (an unused capture is one more reference
// parameter); what is refused is a name this seam cannot vouch for --
// one that is neither a parameter, a capture, a module binding nor a
// `let` of this module (a match-pattern or loop variable, another
// module's binding), a deferred value, or a by-NAME node (IRParam and
// the pack forms), which only renders in the scope it was written in.
let private abIsIdent (n: string) =
    n <> "" && n <> "__bx"
    && (System.Char.IsLetter (n[0]) || n[0] = '_')
    && n |> Seq.forall (fun ch -> System.Char.IsLetterOrDigit ch || ch = '_')
let private abCapturesOf (ab: ArrayBinOps) (e: IRExpr) : CaptureInfo list option =
    let mutable ok = true
    let order = ResizeArray<CaptureInfo>()
    let seen = System.Collections.Generic.HashSet<IRId>()
    let add (c: CaptureInfo) = if seen.Add c.Id then order.Add c
    let rec walk (bound: Set<IRId>) (e: IRExpr) =
        if ok then
            match e with
            | IRParam _ | IRNth | IRArity _ | IRPolyIndex _ | IRPolyTail _ -> ok <- false
            | IRVar (id, _) when Set.contains id bound -> ()
            | IRVar (id, ty) ->
                (match ab.CallableOf.TryGetValue id with
                 | true, g -> for c in g.Captures do add c
                 | _ ->
                    match ty with
                    | IRTLoop _ | IRTComputation _ -> ok <- false
                    | _ ->
                        if ab.LocalLets.Contains id then
                            add { Id = id; Name = $"__v{id}"; Type = ty; IsMutable = false }
                        else
                            match ab.SourceNames.TryGetValue id with
                            | true, n -> add { Id = id; Name = (if abIsIdent n then n else $"__v{id}"); Type = ty; IsMutable = false }
                            | _ -> ok <- false)
            | BinderShape (unscoped, scopes) ->
                unscoped |> List.iter (walk bound)
                for (ids, children) in scopes do
                    let inner = Set.union bound ids
                    children |> List.iter (walk inner)
            | ExprShape (children, _) -> children |> List.iter (walk bound)
    walk Set.empty e
    if not ok then None
    else
        // A capture's Name is the kernel's own parameter spelling: two
        // captures sharing a source name (a shadowed `x`) need distinct ones.
        let used = System.Collections.Generic.HashSet<string>()
        Some (order |> Seq.map (fun c -> if used.Add c.Name then c else { c with Name = $"__v{c.Id}" }) |> List.ofSeq)
/// The sign of `e` when every variable of `ps` changes sign: Some true, it changes too; Some false, it does not.
/// An operation not listed is not shown to do either, and the map is refused.
let rec private abSignChanges (ps: Set<IRId>) (e: IRExpr) : bool option =
    let reads = existsIRExpr (function IRVar (id, _) -> ps.Contains id | _ -> false)
    match e with
    | _ when not (reads e) -> Some false
    | IRVar _ -> Some true
    | IRUnaryOp (IRNeg, a) -> abSignChanges ps a
    // a divisor that reads one is zero on the diagonal, which is not stored
    | IRBinOp (_, IRDiv, a, b, _) when not (reads b) -> abSignChanges ps a
    | IRBinOp (_, IRMul, a, b, _) -> Option.map2 (<>) (abSignChanges ps a) (abSignChanges ps b)
    | IRBinOp (_, (IRAdd | IRSub), a, b, _) ->
        (match abSignChanges ps a, abSignChanges ps b with
         | Some x, Some y when x = y -> Some x
         | _ -> None)
    | _ -> None
/// Does `e` become its conjugate when every variable of `ps` does? A subtree that reads none must be real.
// WALKER: rule -- an operation not listed is not shown to commute with conjugation, and the map is refused
let rec private abConjugates (ps: Set<IRId>) (e: IRExpr) : bool =
    let isReal (x: IRExpr) = match typeOf x with AnyPrimElem (ETComplex64 | ETComplex128) -> false | AnyPrimElem _ -> true | _ -> false
    match e with
    | _ when isReal e && not (existsIRExpr (fun n -> match n with IRVar (id, _) when ps.Contains id -> not (isReal n) | _ -> false) e) -> true
    | IRVar (id, _) -> ps.Contains id
    | IRComplex (_, (IRLit (IRLitFloat 0.0) | IRLit (IRLitFloat32 0.0f))) -> not (existsIRExpr (function IRVar (id, _) -> ps.Contains id | _ -> false) e)
    | IRUnaryOp ((IRNeg | IRConj | IRReal), a) -> abConjugates ps a
    | IRBinOp (_, (IRAdd | IRSub | IRMul | IRDiv), a, b, _) -> abConjugates ps a && abConjugates ps b
    | _ -> false
/// BL4015 AT THE INSTANCE. A map keeps the packed class of the array it walks, and a mirrored cell is read as the
/// negative or the conjugate of the stored one, so the kernel must commute with that (TypeCheckSupport.
/// compactClassInheritError). TypeCheck judges the maps whose operand types it sees; in a generic body the class
/// arrives here, unjudged: `shift(x) = x + 1.0` over an antisymmetric array read s(2, 0) as -(d(0, 2) + 1.0).
/// `operands`: each array with its kernel parameter. `together`: one walk over all of them (a co-iteration), whose
/// mirrored cells change together.
let private abRequireClassKept (ab: ArrayBinOps) (loc: SrcLoc) (together: bool) (operands: (IRArrayType * IRId) list) (body: IRExpr) : unit =
    let mirrored (m: StructuralTransform.Mirror) =
        operands |> List.filter (fun (arr, _) ->
            arr.IndexTypes |> List.exists (fun ix -> ix.Rank > 1 && StructuralTransform.inheritedMirror ix.Symmetry (orbitLevelsOf ix) = m))
        |> List.map snd
    let groups (ids: IRId list) = if ids.IsEmpty then [] elif together then [ Set.ofList ids ] else ids |> List.map Set.singleton
    let refuse (cls: string) (law: string) =
        let where = match ab.Scope.Value with Some s -> $" in `{s}`" | None -> ""
        let span = if isNull loc then Blade.Ast.noSpan else loc.Span
        raise (Blade.Diagnostics.BladeDiagnosticException (
                Blade.Diagnostics.mkError "BL4015" Blade.Diagnostics.PhTypes span
                    ($"an elementwise operation{where} is called with an array of {cls} class: its result would keep that storage, which is right only "
                     + $"for an operation that {law}. Pass a dense copy instead (`decompact(A, 0)`)")))
    if groups (mirrored StructuralTransform.Negate) |> List.exists (fun ps -> abSignChanges ps body <> Some true) then
        refuse "ANTISYMMETRIC (AntisymIdx)" "changes sign with its operand (`x * 2.0`, `x + y`, `-x`; not `x + 1.0`, `x * x` or a math function)"
    if groups (mirrored StructuralTransform.Conjugate) |> List.exists (fun ps -> not (abConjugates ps body)) then
        refuse "HERMITIAN (HermitianIdx)" "commutes with conjugation (`+ - * /` with real scalars or other Hermitian arrays; not a complex scalar or a math function)"
// `method_for(arr) <@> kernel |> compute` over ONE array with a scalar
// kernel: the map both broadcast rewrites below build.
let private abMapOneArray (builder: IRBuilder) (arr: IRExpr) (la: IRArrayType) (kernel: IRExpr) (outputType: IRType) : IRExpr =
    IRCompute (mapOneArrayApply builder arr la kernel outputType)
// Broadcast a scalar against an array (`arr op scalar` / `scalar op
// arr`): value-space twin of TypeCheck.inferBinOp's array-scalar path,
// for operands whose types only resolve post-monomorphization (a pack
// element -- `head - mean(head)` in a Poly<T^1> kernel -- or a scalar
// still typed by an inference variable in a generic body, `v - f(v)`
// with `f : T^1 -> T^0`).
//
// The twin is the SAME SHAPE: `method_for(arr) <@> lambda(__bx) -> __bx
// op <scalar> |> compute`, the scalar operand's own expression in the
// kernel. That is the op's meaning -- the scalar is evaluated per cell,
// so NOT AT ALL for an empty array -- and it is what the optimizer reads:
// fusion splices the kernel into a chain, and kernel-invariant hoisting
// (Optimize.hoistKernelInvariantsModule) binds a repeatable scalar once
// before the nest, under the nest's non-emptiness when it may abort.
// (This used to bind the scalar in a `let` around the map itself:
// evaluated once UNCONDITIONALLY, so `v - mean(v)` over an empty `v`
// raised BL8003 here and returned `[]` on the TypeCheck path, and an
// effectful scalar ran once here and per cell there.) The `let` form
// survives only for an operand `capturesOf` cannot move into a kernel.
let private abBroadcastScalar (ab: ArrayBinOps) op (arr: IRExpr) (arrTy: IRType) (la: IRArrayType)
                    (scalarE: IRExpr) (sElem: ElemType) (scalarOnLeft: bool) (loc: SrcLoc) : IRExpr =
    let arrElem = arrayBinOpKernelElem la.ElemType
    let kernelRet = if isCmpOrLogicalIROp op then IRTScalar ETBool else IRTScalar arrElem
    let xId = ab.Builder.FreshId()
    let xVar = IRVar (xId, IRTScalar arrElem)
    // The kernel's scalar operand, what the kernel captures for it, and
    // what goes around the forced map.
    let sOperand, caps, wrap =
        match abCapturesOf ab scalarE with
        | Some caps -> scalarE, caps, id
        | None ->
            let sId = ab.Builder.FreshId()
            let sTy = IRTScalar sElem
            let cap : CaptureInfo = { Id = sId; Name = $"__v{sId}"; Type = sTy; IsMutable = false }
            IRVar (sId, sTy), [ cap ], (fun body -> IRLet (sId, scalarE, body))
    // Kernel `lambda(__bx) -> __bx op s` (or `s op __bx`).
    let kbody =
        if scalarOnLeft then IRBinOp (IRElementwise, op, sOperand, xVar, SrcLoc.Nowhere)
        else IRBinOp (IRElementwise, op, xVar, sOperand, SrcLoc.Nowhere)
    // judged with the scalar as written: what is captured for it hides that it is real
    abRequireClassKept ab loc false [ (la, xId) ] (if scalarOnLeft then IRBinOp (IRElementwise, op, scalarE, xVar, loc) else IRBinOp (IRElementwise, op, xVar, scalarE, loc))
    let parms : IRParam list =
        [ { Name = "__bx"; Type = IRTScalar arrElem; Index = 0; VarId = xId; Stated = [] } ]
    let lam = mkLambdaCallable ab.Builder parms kbody kernelRet caps false [] [] false false 256 false
              |> abShownAs ab (operatorFunctionName op)
    ab.NewLambdas.Add lam
    ab.CallableOf[lam.Id] <- lam
    let kernelFuncType = IRTArrow ([SVal (IRTScalar arrElem)], kernelRet, None)
    let outputType =
        match arrTy with
        | IRTArrow (slots, _, id2) -> IRTArrow (slots, kernelRet, id2)
        | _ -> arrTy
    wrap (abMapOneArray ab.Builder arr la (IRVar (lam.Id, kernelFuncType)) outputType)
// THE LOWERING-TIME BROADCAST, REBUILT. When the ARRAY operand's type is
// already known at lowering but the scalar's is not (`scale(v) - f(v)` in
// a generic body, `A - mymean(A)` with an unannotated `mymean`),
// Lowering.lowerTypedBinOp emits
//
//     let s = <scalar> in object_for(lambda(x) -> x op s)(arr)
//
// -- the same unconditional `let` `broadcastScalar` used to build, with
// the same consequence: the scalar ran even when `arr` was empty. Here,
// with every type concrete, it becomes the map `broadcastScalar` builds:
// the kernel is the partial application with the scalar's own expression
// in place of the captured `s` (parameter and return types kept, so a
// mixed-type op promotes exactly as it did), over the one array. The
// `let` is left as written when `capturesOf` cannot move the scalar into
// a kernel, or when the shape is not the one lowering builds (its
// capture is named `__bc_s<id>`).
//
// A fixed operand that this instance made an ARRAY (`b * w` over a `b: U^1`
// whose variable has no shape yet beside an array `w`) is no scalar at all:
// `pairwise` makes the operation the two arrays mean.
let private abRebuildLoweredBroadcast (ab: ArrayBinOps) (pairwise: IRExpr -> IRExpr) (e: IRExpr) : IRExpr =
    match e with
    | IRLet (sId, scalarE, IRApp (IRObjectFor o, [ arr ], resTy)) ->
        (match o.Kernel, resTy with
         | IRVar (kid, kty), ArrayElem _ ->
            (match ab.CallableOf.TryGetValue kid with
             | true, k when k.Params.Length = 1
                            && (match k.Captures with
                                | [ c ] -> c.Id = sId && c.Name.StartsWith "__bc_s"
                                | _ -> false) ->
                (match abOperandType scalarE, k.Body with
                 | Some (ArrayElem _), IRBinOp (IRElementwise, op, a, b, loc) ->
                    (match a, b with
                     | IRVar (id, _), _ when id = sId -> pairwise (IRBinOp (IRElementwise, op, scalarE, arr, loc))
                     | _ -> pairwise (IRBinOp (IRElementwise, op, arr, scalarE, loc)))
                 | _ ->
                 // (`arr` stands where only an array can: a row view, `U(0)`,
                 // carries no type of its own, and its known one is read here)
                 let arrTy =
                     abOperandType arr
                     |> Option.orElseWith (fun () ->
                         match exprTypeIfKnown arr with
                         | Some (ArrayElem _) as t -> t
                         | _ -> None)
                 match arrTy, abCapturesOf ab scalarE with
                 | Some (ArrayElem la), Some caps ->
                    let body =
                        mapIRExpr (fun n ->
                            match n with
                            | IRVar (id, _) when id = sId -> scalarE
                            | _ -> n) k.Body
                    // The parameter takes the broadcast kernels' own
                    // name: lowering called it `x`, which a capture of
                    // the scalar may well be called too (`capturesOf`
                    // keeps clear of `__bx`).
                    let parms = k.Params |> List.map (fun p -> { p with Name = "__bx" })
                    abRequireClassKept ab SrcLoc.Nowhere false [ (la, k.Params.Head.VarId) ] body
                    // The same operator function lowering named.
                    let lam = { mkLambdaCallable ab.Builder parms body k.RetType caps false [] [] false false 256 false
                                  with SourceName = k.SourceName }
                    ab.NewLambdas.Add lam
                    ab.CallableOf[lam.Id] <- lam
                    abMapOneArray ab.Builder arr la (IRVar (lam.Id, kty)) resTy
                 | _ -> e)
             | _ -> e)
         | _ -> e)
    | _ -> e
// The scalar unary ops a generic body applies to a value of its own
// signature type (`-x`, `!x`, `sqrt(x)`, `Float64(x)`, `real(x)` over `x: T`):
// the checker typed each as a SCALAR op on an open variable, and a clone
// that makes `T` an array must lift it the way the checker lifts the op
// over a concrete array (TExprArrayNegate / TExprArrayConjugate, the
// `cos <@> A` map). Left raw, `-arr` and `std::sqrt(arr)` reached g++
// (BL9002) and the interpreter refused them; `!arr` answered `false`, the
// test of the array's pointer (gap G768).
// Negation and conjugation take the checker's whole-array nodes; the
// rest map a `lambda(__bx) -> op(__bx)` kernel over the one array, its
// result element the scalar op's own type.
let rec private abLiftUnary (ab: ArrayBinOps) (uop: IRUnaryOp) (x: IRExpr) (xt: IRType) (la: IRArrayType) : IRExpr =
    match uop with
    | IRNeg -> IRArrayNegate x
    | IRConj -> IRArrayConjugate x
    | _ -> abLiftUnaryKernel ab uop (fun v -> IRUnaryOp (uop, v)) x xt la
// `mkBody` builds the kernel body over the cell (one op, or the fused
// `Int64(floor(v))` -- see fuseRoundedCasts).
and private abLiftUnaryKernel (ab: ArrayBinOps) (uop: IRUnaryOp) (mkBody: IRExpr -> IRExpr) (x: IRExpr) (xt: IRType) (la: IRArrayType) : IRExpr =
        let elem = arrayBinOpKernelElem la.ElemType
        let xId = ab.Builder.FreshId()
        let kbody = mkBody (IRVar (xId, IRTScalar elem))
        abRequireClassKept ab SrcLoc.Nowhere false [ (la, xId) ] kbody
        let kernelRet = typeOf kbody
        let parms : IRParam list =
            [ { Name = "__bx"; Type = IRTScalar elem; Index = 0; VarId = xId; Stated = [] } ]
        let lam = mkLambdaCallable ab.Builder parms kbody kernelRet [] false [] [] false false 256 false
                  |> abShownAs ab (unaryFunctionName uop)
        ab.NewLambdas.Add lam
        ab.CallableOf[lam.Id] <- lam
        let kernelFuncType = IRTArrow ([SVal (IRTScalar elem)], kernelRet, None)
        let outputType =
            match xt with
            | IRTArrow (slots, _, id2) -> IRTArrow (slots, kernelRet, id2)
            | _ -> xt
        abMapOneArray ab.Builder x la (IRVar (lam.Id, kernelFuncType)) outputType
// An elementwise op over two array operands: the co-iteration map
// `method_for(zip(l, r)) <@> lambda(__zl, __zr) -> __zl op __zr |> compute`.
let private abCoIterationMap (ab: ArrayBinOps) op (l: IRExpr) (r: IRExpr) (loc: SrcLoc) (la: IRArrayType) (lt: IRType) (ra: IRArrayType) (rt: IRType) : IRExpr =
    let elemTypeL = arrayBinOpKernelElem la.ElemType
    let elemTypeR = arrayBinOpKernelElem ra.ElemType
    let kernelRet =
        if isCmpOrLogicalIROp op then IRTScalar ETBool else IRTScalar elemTypeL
    // Co-iteration kernel: lambda(__zl, __zr) -> __zl op __zr.
    let aId = ab.Builder.FreshId()
    let bId = ab.Builder.FreshId()
    let kbody =
        IRBinOp (IRElementwise, op,
                 IRVar (aId, IRTScalar elemTypeL),
                 IRVar (bId, IRTScalar elemTypeR), loc)
    abRequireClassKept ab loc true [ (la, aId); (ra, bId) ] kbody
    let parms : IRParam list =
        [ { Name = "__zl"; Type = IRTScalar elemTypeL; Index = 0; VarId = aId; Stated = [] }
          { Name = "__zr"; Type = IRTScalar elemTypeR; Index = 1; VarId = bId; Stated = [] } ]
    let lam =
        mkLambdaCallable ab.Builder parms kbody kernelRet [] false [] [] false false 256 false
        |> abShownAs ab (operatorFunctionName op)
    ab.NewLambdas.Add lam
    ab.CallableOf[lam.Id] <- lam
    let kernelFuncType =
        IRTArrow ([SVal (IRTScalar elemTypeL); SVal (IRTScalar elemTypeR)], kernelRet, None)
    // Materialize non-variable operands into let-bindings so the loop
    // reads NAMED arrays. A function-call operand (`head + packsum1(tail)`
    // in a recursive pack kernel) must be evaluated once and bound --
    // codegen's loop reads `arr[i]` by the operand's name, and an
    // unnamed call expression there is an undeclared identifier.
    let mutable prelude : (IRId * IRExpr) list = []
    let materialize (operand: IRExpr) (ty: IRType) : IRExpr =
        match operand with
        | IRVar _ -> operand
        | _ ->
            let id = ab.Builder.FreshId()
            prelude <- prelude @ [(id, operand)]
            IRVar (id, ty)
    let lArr = materialize l lt
    let rArr = materialize r rt
    let identities = [coIterIdentityOf ab.Builder lArr; coIterIdentityOf ab.Builder rArr]
    let arrayTypes = [la; ra]
    // Shared co-iteration record: the left array's index axes (both
    // operands share the same iteration space -- the elementwise
    // conformance the type-checker guaranteed).
    let sharedIdx = la.IndexTypes
    let sdimsPerArray = [la.IndexTypes.Length; ra.IndexTypes.Length]
    let totalSDims = List.sum sdimsPerArray
    let mfInfo : MethodForInfo =
        { Arrays = [lArr; rArr]
          Identities = identities
          ArrayTypes = arrayTypes
          SDimsPerArray = sdimsPerArray
          TotalSDims = totalSDims
          SharedIndexTypes = sharedIdx }
    // Output array type: left operand's index axes, element type from
    // the kernel (Bool for comparison/logical, else arithmetic elem).
    let outputType =
        match lt with
        | IRTArrow (slots, _, ident) -> IRTArrow (slots, kernelRet, ident)
        | _ -> lt
    let applyInfo : ApplyInfo =
        { Loop = IRMethodFor mfInfo
          Kernel = IRVar (lam.Id, kernelFuncType)
          Arrays = [lArr; rArr]
          Identities = identities
          ArrayTypes = arrayTypes
          SharedIndexTypes = sharedIdx
          SymcomStates = [SCNeither; SCNeither]
          TriangularLevels = [false; false]
          SDimsPerArray = sdimsPerArray
          KernelInputRanks = [0; 0]
          KernelOutputRank = 0
          KernelTDims = []
          SpeedupFactor = 1L
          ReynoldsSpeedup = 1L
          HasReynolds = false
          OutputType = outputType
          IsCoIteration = true }
    let combined = IRCompute (IRApplyCombinator applyInfo)
    // Wrap in the hoisted operand bindings (outermost = first operand).
    List.foldBack (fun (id, v) acc -> IRLet (id, v, acc)) prelude combined
// THE MIXING RULE AT THE INSTANCE of an outer product (see abRewrite).
let private abOuterMixClash (ab: ArrayBinOps) (loc: SrcLoc) (le: ElemType) (re: ElemType) =
    let cls (e: ElemType) =
        match e with
        | ETInt32 | ETInt64 | ETNat32 | ETNat64 -> Some 0
        | ETFloat32 | ETFloat64 -> Some 1
        | ETComplex64 | ETComplex128 -> Some 2
        | _ -> None
    match cls le, cls re with
    | Some a, Some b when a <> b && (a = 0 || b = 0) ->
        let span = if isNull loc then Blade.Ast.noSpan else loc.Span
        let name (e: ElemType) = castNameOf e
        let inFn = match ab.Scope.Value with Some s -> $" in `{s}`" | None -> ""
        raise (Blade.Diagnostics.BladeDiagnosticException (
                Blade.Diagnostics.mkError "BL3020" Blade.Diagnostics.PhTypes span
                    ($"an outer product{inFn} combines {name le} and {name re} elements at one of its "
                     + "instances -- Blade converts nothing implicitly (formalism 2.4). In a pack "
                     + "function, write the identity arm in the elements' type (`| 0 -> 1.0` over "
                     + "Float64 slices, `| 0 -> 1` over Int64 ones)")))
    | _ -> ()
// An outer product over two array operands: the all-pairs map.
let private abOuterProductMap (ab: ArrayBinOps) op (l: IRExpr) (r: IRExpr) (loc: SrcLoc) (la: IRArrayType) (lt: IRType) (ra: IRArrayType) (rt: IRType) : IRExpr =
    let elemTypeL = arrayBinOpKernelElem la.ElemType
    let elemTypeR = arrayBinOpKernelElem ra.ElemType
    abOuterMixClash ab loc elemTypeL elemTypeR
    let kernelRet =
        if isCmpOrLogicalIROp op then IRTScalar ETBool else IRTScalar elemTypeL
    let aId = ab.Builder.FreshId()
    let bId = ab.Builder.FreshId()
    let kbody =
        IRBinOp (IRElementwise, op,
                 IRVar (aId, IRTScalar elemTypeL),
                 IRVar (bId, IRTScalar elemTypeR), loc)
    abRequireClassKept ab loc false [ (la, aId); (ra, bId) ] kbody
    let parms : IRParam list =
        [ { Name = "__ol"; Type = IRTScalar elemTypeL; Index = 0; VarId = aId; Stated = [] }
          { Name = "__or"; Type = IRTScalar elemTypeR; Index = 1; VarId = bId; Stated = [] } ]
    let lam =
        mkLambdaCallable ab.Builder parms kbody kernelRet [] false [] [] false false 256 false
        |> abShownAs ab (operatorFunctionName op)
    ab.NewLambdas.Add lam
    ab.CallableOf[lam.Id] <- lam
    let kernelFuncType =
        IRTArrow ([SVal (IRTScalar elemTypeL); SVal (IRTScalar elemTypeR)], kernelRet, None)
    // Named operands, as the co-iteration arm above binds them.
    let mutable prelude : (IRId * IRExpr) list = []
    let materialize (operand: IRExpr) (ty: IRType) : IRExpr =
        match operand with
        | IRVar _ -> operand
        | _ ->
            let id = ab.Builder.FreshId()
            prelude <- prelude @ [(id, operand)]
            IRVar (id, ty)
    let lArr = materialize l lt
    let rArr = materialize r rt
    let identities = [coIterIdentityOf ab.Builder lArr; coIterIdentityOf ab.Builder rArr]
    let arrayTypes = [la; ra]
    let sdimsPerArray = [la.IndexTypes.Length; ra.IndexTypes.Length]
    let mfInfo : MethodForInfo =
        { Arrays = [lArr; rArr]
          Identities = identities
          ArrayTypes = arrayTypes
          SDimsPerArray = sdimsPerArray
          TotalSDims = List.sum sdimsPerArray
          SharedIndexTypes = [] }
    // The result's axes: the left operand's, then the right's
    // (fresh records, so `outer(x, x)` names two axes).
    let outAxes =
        la.IndexTypes @ (ra.IndexTypes |> List.map (fun ix -> { ix with Id = ab.Builder.FreshId() }))
    let outputType =
        mkArrayLike { la with IndexTypes = outAxes; ElemType = kernelRet
                              Identity = None; IsVirtual = false }
    let applyInfo : ApplyInfo =
        { Loop = IRMethodFor mfInfo
          Kernel = IRVar (lam.Id, kernelFuncType)
          Arrays = [lArr; rArr]
          Identities = identities
          ArrayTypes = arrayTypes
          SharedIndexTypes = []
          SymcomStates = [SCNeither; SCNeither]
          TriangularLevels = [false; false]
          SDimsPerArray = sdimsPerArray
          KernelInputRanks = [0; 0]
          KernelOutputRank = 0
          KernelTDims = []
          SpeedupFactor = 1L
          ReynoldsSpeedup = 1L
          HasReynolds = false
          OutputType = outputType
          IsCoIteration = false }
    let combined = IRCompute (IRApplyCombinator applyInfo)
    List.foldBack (fun (id, v) acc -> IRLet (id, v, acc)) prelude combined
/// Whether `e` yields an already forced array, seen through its lets.
// WALKER: spine -- follows let bodies to the yielded value; default false = "not forced", safe because the written force then stays
let rec private abIsForced (e: IRExpr) : bool =
    match e with
    | IRCompute _ -> true
    | IRLet (_, _, body) -> abIsForced body
    | _ -> false
// WALKER: rule -- one-node lift of an instance-array binop/outer/unary/objectfor cell op; default e = "not this rule's node", safe because lowerArrayBinOpsModule applies it bottom-up over every node via mapIRExpr
let rec private abRewrite (ab: ArrayBinOps) (e: IRExpr) : IRExpr =
    match e with
    // `(b * w) |> compute`: the operation above is forced where it is made, so
    // the written force around it, or around the lets it sits in, adds nothing.
    // Left in place it hid the map from the statement forms (BL7004).
    | IRCompute inner when abIsForced inner -> inner
    | IRApp (IRObjectFor o, [IRTuple [l; r]], _)
        when o.InputRanks = [0; 0] && o.OutputRank = 0 && o.CommGroups = [[0; 1]] ->
        // Recover only the exact cell operator synthesized by lowering.
        // Recursive Poly calls can lose axes at arity zero; choose
        // co-iteration or scalar broadcast from their specialized types.
        // The ordinary binop paths below also name computed array
        // operands before a loop reads them.
        match o.Kernel with
        | IRVar (kid, _) ->
            match ab.CallableOf.TryGetValue kid with
            | true, k when k.Captures.IsEmpty ->
                match k.Params, k.Body with
                | [a; b], IRBinOp (IRElementwise, op, IRVar (ai, _), IRVar (bi, _), loc)
                    when ai = a.VarId && bi = b.VarId ->
                    match abOperandType l, abOperandType r with
                    | Some (ArrayElem _), Some (ArrayElem _)
                    | Some (ArrayElem _), Some (AnyPrimElem _)
                    | Some (AnyPrimElem _), Some (ArrayElem _) ->
                        abRewrite ab (IRBinOp (IRElementwise, op, l, r, loc))
                    | _ -> e
                | _ -> e
            | _ -> e
        | _ -> e
    | IRLet (_, _, IRApp (IRObjectFor _, [ _ ], _)) -> abRebuildLoweredBroadcast ab (abRewrite ab) e
    | IRUnaryOp (uop, x) ->
        (match abOperandType x with
         | Some ((ArrayElem la) as xt) -> abLiftUnary ab uop x xt la
         | _ -> e)
    | IRBinOp (IRElementwise, op, l, r, loc) ->
        match abOperandType l, abOperandType r with
        | Some ((ArrayElem la) as lt), Some ((ArrayElem ra) as rt) ->
            abCoIterationMap ab op l r loc la lt ra rt
        // The scalar read through a unit annotation or index tag (both
        // erase at codegen): `v - lmean(v)` over `Float64<m>` cells has a
        // `Float64<m>` scalar, which a bare IRTScalar match left raw.
        | Some ((ArrayElem la) as lt), Some (AnyPrimElem sElem) ->
            abBroadcastScalar ab op l lt la r sElem false loc
        | Some (AnyPrimElem sElem), Some ((ArrayElem ra) as rt) ->
            abBroadcastScalar ab op r rt ra l sElem true loc
        | _ -> e
    // AN OUTER PRODUCT whose operands became arrays only at an instance
    // (D4: `head [*] outer(tail)` in a pack kernel -- TypeCheck typed it
    // over open operands, so its own method_for re-synthesis never
    // fired, and the raw op reached codegen as `a * b` on two Array
    // wrappers). The checker's shape for `A [op] B`: the all-pairs
    // `method_for(A, B) <@> lambda(__ol, __or) -> __ol op __or |>
    // compute`, rank A + rank B (formalism 7.2). An array beside a
    // scalar is the elementwise broadcast (the scalar has no axes).
    | IRBinOp (IROuter, op, l, r, loc) ->
        // THE MIXING RULE AT THE INSTANCE (formalism 2.4): TypeCheck typed
        // this op over open operands, so an integer beside a float or a
        // complex -- `| 0 -> 1` as the identity of a Float64 pack -- is
        // first visible here. Refused, never promoted.
        match abOperandType l, abOperandType r with
        | Some ((ArrayElem la) as lt), Some ((ArrayElem ra) as rt) ->
            abOuterProductMap ab op l r loc la lt ra rt
        | Some ((ArrayElem la) as lt), Some (AnyPrimElem sElem) ->
            abOuterMixClash ab loc (arrayBinOpKernelElem la.ElemType) sElem
            abBroadcastScalar ab op l lt la r sElem false loc
        | Some (AnyPrimElem sElem), Some ((ArrayElem ra) as rt) ->
            abOuterMixClash ab loc sElem (arrayBinOpKernelElem ra.ElemType)
            abBroadcastScalar ab op r rt ra l sElem true loc
        | _ -> e
    | _ -> e
// A ROUNDED CAST over an operand the clone made an array --
// `Int64(floor(x))` over `x: T` at an array instance -- is lifted as ONE
// kernel, `lambda(v) -> Int64(floor(v))`, exactly as the checker fuses
// `Int64(floor(A))` over a concrete array. Lifted op by op (the rewrite
// below is bottom-up), the cast's kernel would read a plain cell with no
// floor in sight, which the post-monomorphization cast sweep refuses as
// a truncation (IRValidate, BL3019). Runs before that rewrite, so the
// floor is still the cast's direct operand.
let private abFuseRoundedCasts (ab: ArrayBinOps) (e: IRExpr) : IRExpr =
    match e with
    | IRUnaryOp ((IRCast _ as c), (IRUnaryOp ((IRMath name as r), x))) when Blade.GradCommon.isRoundingIntrinsic name ->
        // (arithmetic over arrays, `Int64(floor(x * 1.5))`, is still raw here)
        (match abOperandType x |> Option.orElseWith (fun () -> rawBinOpOperandType x) with
         | Some ((ArrayElem la) as xt) ->
             abLiftUnaryKernel ab c (fun v -> IRUnaryOp (c, IRUnaryOp (r, v))) x xt la
         | _ -> e)
    | _ -> e

let lowerArrayBinOpsModule (modul: IRModule) (builder: IRBuilder) (programFuncs: IRCallable list) : IRModule =
    let newLambdas = System.Collections.Generic.List<IRCallable>()
    // the trigger pre-scan (abIsArrayBinOpTrigger): a module with no array-typed
    // elementwise binop anywhere cannot be changed by this pass
    let hasArrayBinOp =
        let mutable hit = false
        let scan (b: IRExpr) =
            if not hit then
                iterIRExpr (fun e -> if not hit && abIsArrayBinOpTrigger e then hit <- true) b
        modul.Functions |> List.iter (fun f -> scan f.Body)
        modul.Bindings |> List.iter (fun b -> scan b.Value)
        hit
    if not hasArrayBinOp then modul
    else
    let callableOf = System.Collections.Generic.Dictionary<IRId, IRCallable>()
    for f in programFuncs do callableOf[f.Id] <- f
    for f in modul.Functions do callableOf[f.Id] <- f
    let sourceNames = System.Collections.Generic.Dictionary<IRId, string>()
    let localLets = System.Collections.Generic.HashSet<IRId>()
    let noteLets (b: IRExpr) =
        iterIRExpr (fun n ->
            match n with
            | IRLet (id, _, _) -> localLets.Add id |> ignore
            | _ -> ()) b
    for f in modul.Functions do
        for p in f.Params do sourceNames[p.VarId] <- p.Name
        for c in f.Captures do sourceNames[c.Id] <- c.Name
        noteLets f.Body
    for b in modul.Bindings do
        sourceNames[b.Id] <- b.Name
        noteLets b.Value
    let ab : ArrayBinOps =
        { Builder = builder; NewLambdas = newLambdas; Scope = ref None
          CallableOf = callableOf; SourceNames = sourceNames; LocalLets = localLets }
    let rewrite e = abRewrite ab e
    let fuseRoundedCasts e = abFuseRoundedCasts ab e
    let rewriteExpr expr = mapIRExpr rewrite (mapIRExpr fuseRoundedCasts expr)
    let newFunctions =
        modul.Functions |> List.map (fun f ->
            ab.Scope.Value <- Some f.SourceName
            { f with Body = rewriteExpr f.Body })
    let newBindings =
        modul.Bindings |> List.map (fun b ->
            ab.Scope.Value <- Some b.Name
            { b with Value = rewriteExpr b.Value })
    { modul with
        Functions = newFunctions @ (ab.NewLambdas |> List.ofSeq)
        Bindings = newBindings }

// Elementwise-chain fusion (docs/plans/plan-fortran-killer.md, arc 1).
//
// TypeCheck desugars every elementwise array binop into its own
// `method_for(zip(l, r)) <@> lambda |> compute` pipeline -- one deferred
// combinator per operator -- so `a + b * c - d` reaches codegen as three
// nested computations and materializes two intermediate pools. The identical
// hand-written `method_for(zip(a, b, c, d)) <@> lambda(w, x, y, z) ->
// w + x*y - z` emits one flat loop and zero temporaries. Same computation,
// two spellings, ~3x the memory traffic apart: a SAME-EMIT violation.
//
// This pass flattens the nest. An IRApplyCombinator whose operand slot holds
// a directly nested `IRCompute (IRApplyCombinator ..)` splices the inner
// combinator's operand arrays into its own list and substitutes the inner
// kernel body for the corresponding outer kernel parameter -- producing
// exactly the flat co-iteration shape the emitters already handle best.
// Cell-independent maps compose without reordering any cell's arithmetic, so
// the rewrite is bitwise and carries no licence; `BLADE_FUSION=0|off` is the
// A/B escape hatch (read per call, like every other environment gate).
//
// A whole-array negation or conjugation is spliced the same way, as a map of
// one operand: `-x * y`, `z * conj(z)`, `-(a * b)`.
//
// It fires only on the plainest shapes, at any rank, and declines everything
// else unchanged: dense IxKPlain/SymNone records only, kernels with no
// comm/anticomm groups and no omp/cuda/mpi strategy, no Reynolds, rank-0
// scalar kernels, pure bodies, co-iterations only (an outer product would
// change meaning if its operand list grew -- refused by construction via
// IsCoIteration). Nested computes reached through a LET binding (the
// materialized-operand shape `lowerArrayBinOpsModule` produces for pack
// elements) are deliberately out of scope for v1: fusing those needs a
// use-count census; the direct nest is where the user-facing chains live.
let private fusionEnabled () = Blade.Toolchain.envFlag Blade.Knobs.fusion true

// The fusion pass's admission predicates, LIFTED so a second consumer can
// ask the same questions without a copy: the tile planner (CodeGenTiles,
// docs/plans/structural/04 section 2.2) admits a binding iff the pass would
// treat it as a plain pure elementwise map. `fuseElementwiseChainsModule`'s
// locals below delegate here.

/// Purity with module-local resolution. Anything unresolvable declines; a
/// callee whose typed effect summary is REPEATABLE is admitted without a walk.
let rec internal tilePureBody (callables: System.Collections.Generic.Dictionary<IRId, IRCallable>) (visited: Set<IRId>) (e: IRExpr) : bool =
    let mutable ok = true
    iterIRExpr (fun n ->
        if ok then
            match n with
            | IRDisplayEmit _ -> ok <- false
            | IRAssign _ -> ok <- false
            | CallOfNamed (fid, _, _, _) ->
                if not (Set.contains fid visited) then
                    match callables.TryGetValue fid with
                    | true, callee ->
                        if callee.IsStatic then ok <- false
                        elif Blade.Effects.isRepeatable callee.Effects then ()
                        elif not (tilePureBody callables (Set.add fid visited) callee.Body) then
                            ok <- false
                    | _ -> ok <- false
            | IRApp _ -> ok <- false
            | _ -> ()) e
    ok

/// May evaluating `e` abort? Every node's own answer is IR.irNodeMayAbort
/// (exhaustive); a callable reached from the body -- called, or named as a
/// per-cell kernel -- contributes its typed summary's MayFail, or, when it
/// carries none (lambdas, fused kernels: `Unknown`), its body walked the same
/// way. A call head nothing resolves may do anything and answers yes.
/// Recursion through `visited` reads as no-abort (assume-guarantee; the
/// callee's own nodes are still walked once).
let rec internal tileMayAbort (callables: System.Collections.Generic.Dictionary<IRId, IRCallable>) (visited: Set<IRId>) (e: IRExpr) : bool =
    let mutable fails = false
    iterIRExpr (fun n ->
        if not fails then
            if irNodeMayAbort n then fails <- true
            else
                match n with
                | IRVar (fid, _) when not (Set.contains fid visited) ->
                    (match callables.TryGetValue fid with
                     | true, callee ->
                         if not callee.Effects.Unknown then
                             (if callee.Effects.MayFail then fails <- true)
                         elif tileMayAbort callables (Set.add fid visited) callee.Body then
                             fails <- true
                     | _ -> ())
                | CallOfNamed (fid, _, _, _) when callables.ContainsKey fid || Set.contains fid visited -> ()
                | IRApp _ -> fails <- true
                | _ -> ()) e
    fails

/// Is EVERY occurrence of `vid` in `body` evaluated on every evaluation of
/// `body` -- and is there at least one? Fusion substitutes an inner kernel's
/// body for the host's parameter, moving the inner evaluation from "every
/// cell, before the host runs" to "wherever the host reads the parameter". An
/// inner kernel that may abort keeps its abort only when that read is
/// unconditional: under a branch, a short-circuit operand, a match arm, or a
/// loop body the abort would be skipped, and a host that never reads the
/// parameter would drop the inner evaluation outright (Optimize charter rule
/// 1: never add or remove an abort). Strict positions are listed; every other
/// node's children count as conditional -- the conservative answer.
/// RESIDUAL (accepted): an unconditional read keeps THAT the program aborts,
/// not always WHICH abort fires first -- unfused, the inner map fails before
/// any host cell runs; fused, a host that may itself abort on an earlier cell
/// reports its own code instead. Both runs exit non-zero.
let internal occursOnlyUnconditionally (vid: IRId) (body: IRExpr) : bool =
    let mutable total = 0
    let mutable strict = 0
    let rec walk (isStrict: bool) (e: IRExpr) =
        match e with
        | IRVar (id, _) when id = vid ->
            total <- total + 1
            if isStrict then strict <- strict + 1
        | IRBinOp (_, (IRAnd | IROr), l, r, _) -> walk isStrict l; walk false r
        | IRIf (c, t, f) -> walk isStrict c; walk false t; walk false f
        | IRMatch (scrut, cases) ->
            walk isStrict scrut
            for c in cases do
                c.Guard |> Option.iter (walk false)
                walk false c.Body
        | IRBinOp _ | IRUnaryOp _ | IRFma _ | IRComplex _ | IRTuple _ | IRTupleProj _
        | IRLet _ | IRApp _ | IRIndex _ | IRFieldAccess _ | IRStructLit _ ->
            childrenOf e |> List.iter (walk isStrict)
        | _ -> childrenOf e |> List.iter (walk false)
    walk true body
    total >= 1 && strict = total

let private tilePlainIx (ix: IRIndexType) =
    ix.IxKind = IxKPlain && ix.Symmetry = SymNone
let private tilePlainArrayTypes (ats: IRArrayType list) =
    ats |> List.forall (fun at -> at.IndexTypes |> List.forall tilePlainIx)

/// A plain dense elementwise map/co-iteration with a scalar kernel and none
/// of the structure-exploiting metadata populated.
let internal tilePlainInfoShape (info: ApplyInfo) =
    not info.HasReynolds
    && info.SpeedupFactor = 1L && info.ReynoldsSpeedup = 1L
    && info.KernelTDims.IsEmpty && info.KernelOutputRank = 0
    && info.KernelInputRanks |> List.forall ((=) 0)
    && info.SymcomStates |> List.forall (fun s -> s = SCNeither)
    && info.TriangularLevels |> List.forall not
    && tilePlainArrayTypes info.ArrayTypes
    && (match info.Loop with IRMethodFor _ | IRObjectFor _ -> true | _ -> false)
    && (info.Arrays.Length = 1
        || (info.IsCoIteration && not info.SharedIndexTypes.IsEmpty))
    && info.Identities.Length = info.Arrays.Length
    && info.ArrayTypes.Length = info.Arrays.Length
    && info.SDimsPerArray.Length = info.Arrays.Length

/// `tilePlainInfoShape` with one entry per array in every list, which a pass that splices or drops operands of a
/// longer list relies on. (A map over one matrix keeps one symmetry entry per axis.)
let internal tilePlainInfo (info: ApplyInfo) =
    tilePlainInfoShape info
    && info.SymcomStates.Length = info.Arrays.Length
    && info.TriangularLevels.Length = info.Arrays.Length
    && info.KernelInputRanks.Length = info.Arrays.Length

/// The same question for the FUSION pass and the map-to-map arm of compute
/// elision, which fusion realizes, at any rank. `SymcomStates` and
/// `TriangularLevels` hold one entry per iteration LEVEL, not per array, so
/// `tilePlainInfo`'s length tests admit rank 1 alone (where the two counts are
/// one): `a * b + c` over matrices made a stored temporary per operator (the
/// census of maps, G1241). Every operand walks the same axes here, and every
/// entry is the trivial one, so the pass can rebuild both lists by count.
let internal tilePlainInfoAnyRank (info: ApplyInfo) =
    let levels = List.sum info.SDimsPerArray
    let perArrayOrLevel n = n = info.Arrays.Length || n = levels
    perArrayOrLevel info.SymcomStates.Length
    && perArrayOrLevel info.TriangularLevels.Length
    && (info.SDimsPerArray |> List.distinct |> List.length) = 1
    && tilePlainInfo
        { info with
            SymcomStates = (if info.SymcomStates |> List.forall ((=) SCNeither) then List.replicate info.Arrays.Length SCNeither else info.SymcomStates)
            TriangularLevels = (if info.TriangularLevels |> List.forall not then List.replicate info.Arrays.Length false else info.TriangularLevels) }

let internal tilePlainKernel (k: IRCallable) (arity: int) =
    not k.IsCommutative && k.CommGroups.IsEmpty && k.AntisymGroups.IsEmpty
    && k.Parallelism.IsEmpty && not k.IsOmpParallel && not k.IsCudaKernel
    && not k.IsMpiParallel && not k.IsArityPoly && not k.IsStatic
    && k.Params.Length = arity

let internal tileKernelOf (callables: System.Collections.Generic.Dictionary<IRId, IRCallable>) (info: ApplyInfo) : IRCallable option =
    match info.Kernel with
    | IRVar (kid, _) ->
        match callables.TryGetValue kid with
        | true, k -> Some k
        | _ -> None
    | _ -> None

let fuseElementwiseChainsModule (modul: IRModule) (builder: IRBuilder) (programFuncs: IRCallable list) : IRModule =
    if not (fusionEnabled ()) then modul else
    let callables = System.Collections.Generic.Dictionary<IRId, IRCallable>()
    for f in modul.Functions do callables[f.Id] <- f
    // What a kernel CALLS is judged against the whole program: a generic
    // defined in another module (`from stats import mean`) is not in this
    // module's table, and reading it as unresolvable declined every chain
    // that named one. Kernels themselves still resolve module-locally
    // (`kernelOf`): only this module's lambdas are spliced.
    let resolver = System.Collections.Generic.Dictionary<IRId, IRCallable>()
    for f in programFuncs do resolver[f.Id] <- f
    for f in modul.Functions do resolver[f.Id] <- f
    let newLambdas = System.Collections.Generic.List<IRCallable>()

    // Fan-in cap: register pressure grows with fused operand count; beyond
    // this the remaining operands simply stay unfused (still correct).
    let maxFusedOperands = 8
    // Each substitution copies the inner body once per occurrence of the
    // replaced parameter. Binop-minted kernels reference each parameter
    // exactly once; 2 bounds body growth while covering everything this
    // pass targets.
    let maxParamOccurrences = 2

    let substVar (vid: IRId) (replacement: IRExpr) (body: IRExpr) : IRExpr =
        mapIRExpr (fun e ->
            match e with
            | IRVar (id, _) when id = vid -> replacement
            | _ -> e) body

    let occurrences (vid: IRId) (body: IRExpr) : int =
        let mutable n = 0
        iterIRExpr (fun e ->
            match e with
            | IRVar (id, _) when id = vid -> n <- n + 1
            | _ -> ()) body
        n

    // Purity through `resolver`. The AsyncLocal CallablesTable is not
    // installed yet at this point in the pipeline (it is built at
    // liftInlineFormsModule entry), so IRPrint.exprAttrs' cross-procedural
    // IRApp arm cannot be used here. Anything unresolvable declines.
    let pureBody (visited: Set<IRId>) (e: IRExpr) : bool = tilePureBody resolver visited e

    // A combinator this pass may touch (as host or inner): a plain dense
    // elementwise map/co-iteration with a scalar kernel and none of the
    // structure-exploiting metadata populated.
    let plainInfo (info: ApplyInfo) = tilePlainInfoAnyRank info

    let plainKernel (k: IRCallable) (arity: int) = tilePlainKernel k arity

    let kernelOf (info: ApplyInfo) : IRCallable option =
        match info.Kernel with
        | IRVar (kid, _) ->
            match callables.TryGetValue kid with
            | true, k -> Some k
            | _ -> None
        | _ -> None

    // Clone an inner kernel's parameters with fresh ids (the same callable
    // can be spliced at more than one site; ids must stay unique), renaming
    // for hygiene, and rewrite its body onto the fresh ids (see freshenCallable).
    // Gap G93: the renaming runs through the closure graph; the clones it
    // mints (a nested callable that captured a renamed binder) are this
    // pass's own mints, registered like the fused kernels (and swept with
    // them when nothing references them).
    let resolveId (id: IRId) : IRCallable option =
        match resolver.TryGetValue id with
        | true, c -> Some c
        | _ -> None
    let registerClones (clones: IRCallable list) =
        for k in clones do
            newLambdas.Add k
            callables[k.Id] <- k
            resolver[k.Id] <- k
    let freshen (ik: IRCallable) : IRParam list * IRExpr =
        let (ps, body, clones) = freshenCallableWith builder resolveId ik
        registerClones clones
        ps, body
    // Does a callable reachable from `e` capture `vid`? (Its id would dangle
    // once `vid` is substituted away.)
    let capturedThrough (vid: IRId) (e: IRExpr) : bool =
        let seen = System.Collections.Generic.HashSet<IRId>()
        let rec reach (x: IRExpr) =
            collectVarRefsIR x |> Set.exists (fun id ->
                match resolveId id with
                | Some c when seen.Add c.Id ->
                    c.Captures |> List.exists (fun cap -> cap.Id = vid) || reach c.Body
                | _ -> false)
        reach e

    // `Error why` is the DECLINE reason, recorded by `rewrite` when the host
    // had a fusable-looking operand (a `compute`d inner map) -- the shape a
    // user would expect to fuse. A host with no such operand is not a
    // decision, just a plain map, and stays silent.
    let tryFuse (host: ApplyInfo) : Result<ApplyInfo, string> =
        // A host over ONE array takes its operand's lists whole, whatever their length.
        let alone = host.Arrays.Length = 1
        if not (plainInfo host || (alone && tilePlainInfoShape host)) then Error "the host is not a plain dense map or co-iteration (structured storage, symmetry, or a non-scalar kernel)" else
        match kernelOf host with
        | None -> Error "the host kernel is not a resolvable callable"
        | Some hk when not (plainKernel hk host.Arrays.Length) ->
            Error "the host kernel is not a plain scalar kernel (declared symmetry, parallel strategy, arity polymorphism, or a parameter-count mismatch)"
        | Some hk when not (pureBody Set.empty hk.Body) ->
            Error "the host kernel body is not repeatable (it assigns, emits output, or calls something whose effects are unknown)"
        | Some hk ->
        // A whole-array negation or conjugation of an operand (`-x * 2.0`, `z * conj(z)`) goes into the kernel: the
        // operand is then the array itself, or the map under it, which the splice below takes. As written it is an
        // array of its own, stored before the map runs. The same cells, each negated or conjugated where it is read.
        let peelOf (a: IRExpr) =
            match a with
            | IRArrayNegate x -> Some (IRNeg, x)
            | IRArrayConjugate x -> Some (IRConj, x)
            | _ -> None
        let mutable peeled = 0
        let (hostArrays, peeledBody) =
            List.zip host.Arrays hk.Params
            |> List.mapFold (fun (body: IRExpr) (a, p: IRParam) ->
                // the negations and conjugations around one operand, outermost first
                let rec strip ops a =
                    match peelOf a with
                    | Some (op, x) -> strip (op :: ops) x
                    | None -> (ops, a)
                match strip [] a with
                | [], _ -> (a, body)
                | _ when capturedThrough p.VarId body || occurrences p.VarId body = 0 -> (a, body)
                | ops, x ->
                    peeled <- peeled + ops.Length
                    let cell = ops |> List.fold (fun e op -> IRUnaryOp (op, e)) (IRVar (p.VarId, p.Type))
                    let body' =
                        if occurrences p.VarId body > 1 then
                            let nid = builder.FreshId()
                            IRLet (nid, cell, substVar p.VarId (IRVar (nid, p.Type)) body)
                        else substVar p.VarId cell body
                    (x, body')) hk.Body
        let host = { host with Arrays = hostArrays }
        let hk = { hk with Body = peeledBody }
        let mutable declineWhy = "no operand is a `compute`d inner map"
        let innerEligible (inner: ApplyInfo) : IRCallable option =
            if not (plainInfo inner || (alone && tilePlainInfoShape inner)) then
                declineWhy <- "an inner map is not a plain dense map or co-iteration"
                None
            elif inner.SDimsPerArray.Head <> host.SDimsPerArray.Head then
                declineWhy <- "an inner map walks another number of axes than the host"
                None
            else
            match kernelOf inner with
            | Some ik when plainKernel ik inner.Arrays.Length
                           && pureBody Set.empty ik.Body -> Some ik
            | Some _ ->
                declineWhy <- "an inner kernel is not a plain repeatable scalar kernel"
                None
            | None ->
                declineWhy <- "an inner kernel is not a resolvable callable"
                None
        let mutable total = host.Arrays.Length
        let mutable fusedAny = peeled > 0
        let mutable body = hk.Body
        let mutable sharedFromInner : IRIndexType list = []
        let capts = System.Collections.Generic.List<CaptureInfo>()
        // Per-slot splice, left to right. Each per-array metadata list is
        // rebuilt in lockstep with Arrays.
        let spliced =
            List.mapi (fun i (a: IRExpr) ->
                let keep () =
                    ([a], [host.Identities[i]], [host.ArrayTypes[i]],
                     [host.SDimsPerArray[i]], [host.KernelInputRanks[i]],
                     [hk.Params[i]])
                match a with
                | IRCompute (IRApplyCombinator inner) when
                        not (total + inner.Arrays.Length - 1 <= maxFusedOperands
                             && occurrences (hk.Params[i].VarId) hk.Body <= maxParamOccurrences) ->
                    declineWhy <- $"the fan-in cap ({maxFusedOperands} operands) or the parameter-occurrence cap ({maxParamOccurrences}) would be exceeded"
                    keep ()
                | IRCompute (IRApplyCombinator inner) ->
                    (match innerEligible inner with
                     | Some ik when tileMayAbort resolver Set.empty ik.Body
                                    && not (occursOnlyUnconditionally (hk.Params[i].VarId) body) ->
                         // Repeatable is not enough to MOVE an evaluation:
                         // an inner kernel that may abort (a checked read,
                         // lgamma, a fold) must stay evaluated for every
                         // cell unless the host reads it unconditionally.
                         declineWhy <- "an inner kernel may abort and the host does not read its value unconditionally (fusing would skip or drop that evaluation)"
                         keep ()
                     | Some ik ->
                         let ps', innerBody = freshen ik
                         let pid = hk.Params[i].VarId
                         // A host reading the parameter more than once would
                         // evaluate the spliced body once PER OCCURRENCE
                         // (P3-16: `method_for(exp(x) * 3.0) <@> lambda(e) ->
                         // e * e` emitted two exp calls per cell). Bind it once
                         // per cell instead; a bare variable or literal is
                         // free to repeat.
                         body <-
                             // A callable nested in the host body that
                             // CAPTURES the parameter (gap G93) cannot read a
                             // substituted expression: bind the spliced value
                             // once per cell and rebind the parameter to that
                             // let through the closure graph (the capturing
                             // callables are cloned onto it).
                             if capturedThrough pid body then
                                 let nid = builder.FreshId()
                                 let (body', clones) =
                                     rebindThroughClosures builder resolveId (Map.ofList [ (pid, (nid, $"__v{nid}")) ]) body
                                 registerClones clones
                                 IRLet (nid, innerBody, body')
                             else
                             match innerBody with
                             | IRVar _ | IRLit _ -> substVar pid innerBody body
                             | _ when occurrences pid body > 1 ->
                                 let nid = builder.FreshId()
                                 IRLet (nid, innerBody, substVar pid (IRVar (nid, hk.Params[i].Type)) body)
                             | _ -> substVar pid innerBody body
                         total <- total + inner.Arrays.Length - 1
                         fusedAny <- true
                         if sharedFromInner.IsEmpty then
                             sharedFromInner <- inner.SharedIndexTypes
                         capts.AddRange ik.Captures
                         (inner.Arrays, inner.Identities, inner.ArrayTypes,
                          inner.SDimsPerArray, inner.KernelInputRanks, ps')
                     | None -> keep ())
                | _ -> keep ()) host.Arrays
        if not fusedAny then Error declineWhy else
        let newArrays     = spliced |> List.collect (fun (x, _, _, _, _, _) -> x)
        let newIdentities = spliced |> List.collect (fun (_, x, _, _, _, _) -> x)
        let newArrayTypes = spliced |> List.collect (fun (_, _, x, _, _, _) -> x)
        let newSDims      = spliced |> List.collect (fun (_, _, _, x, _, _) -> x)
        // One trivial entry per level (per array, at rank 1, the same count).
        let entries (hostCount: int) = if hostCount = host.Arrays.Length then newArrays.Length else List.sum newSDims
        let newSymcom     = List.replicate (entries host.SymcomStates.Length) SCNeither
        let newTri        = List.replicate (entries host.TriangularLevels.Length) false
        let newKIR        = spliced |> List.collect (fun (_, _, _, _, x, _) -> x)
        let newParams =
            spliced |> List.collect (fun (_, _, _, _, _, x) -> x)
            |> List.mapi (fun idx p -> { p with Index = idx })
        // Shared iteration records for the fused node: the host's when it was
        // already a co-iteration; otherwise inherited from the first fused
        // inner (a single-array map fusing a zip becomes that zip's
        // co-iteration). An arity > 1 result with no shared records would
        // read as an outer product downstream -- decline rather than emit it.
        let sharedIdx =
            if not host.SharedIndexTypes.IsEmpty then host.SharedIndexTypes
            elif newArrays.Length > 1 then sharedFromInner
            else []
        if newArrays.Length > 1 && sharedIdx.IsEmpty then
            Error "the fused node would read as an outer product (no shared index records to inherit)" else
        let captures =
            (hk.Captures @ List.ofSeq capts)
            |> List.fold (fun (seen, acc) (c: CaptureInfo) ->
                if Set.contains c.Id seen then (seen, acc)
                else (Set.add c.Id seen, c :: acc)) (Set.empty, [])
            |> snd |> List.rev
        // The fused kernel is the host's, with its operands' bodies spliced
        // in: it prints as the host does.
        let lam =
            { mkLambdaCallable builder newParams body hk.RetType captures
                               false [] [] false false 256 false
                with SourceName = hk.SourceName }
        newLambdas.Add lam
        callables[lam.Id] <- lam
        resolver[lam.Id] <- lam
        let funcTy =
            IRTArrow (newParams |> List.map (fun p -> SVal p.Type), hk.RetType, None)
        let kernelVar = IRVar (lam.Id, funcTy)
        let totalS = List.sum newSDims
        let newLoop =
            match host.Loop with
            | IRMethodFor mf ->
                IRMethodFor
                    { mf with
                        Arrays = newArrays; Identities = newIdentities
                        ArrayTypes = newArrayTypes; SDimsPerArray = newSDims
                        TotalSDims = totalS; SharedIndexTypes = sharedIdx }
            | IRObjectFor _ ->
                IRObjectFor
                    { Kernel = kernelVar; CommGroups = []
                      InputRanks = newKIR; OutputRank = 0 }
            | other -> other  // unreachable: plainInfo admits only the two above
        Ok { host with
               Loop = newLoop; Kernel = kernelVar
               Arrays = newArrays; Identities = newIdentities
               ArrayTypes = newArrayTypes; SharedIndexTypes = sharedIdx
               SymcomStates = newSymcom; TriangularLevels = newTri
               SDimsPerArray = newSDims; KernelInputRanks = newKIR
               IsCoIteration = newArrays.Length > 1 }

    // Decision record (Blade.Effects.Decisions; a no-op unless `blade plan`
    // or a test installed a collector). One record per host KERNEL: the
    // operand tree is duplicated between info.Arrays and the Loop
    // provenance, so the bottom-up rewrite meets some hosts twice.
    let decided = System.Collections.Generic.HashSet<IRId>()
    let kernelName (info: ApplyInfo) =
        match info.Kernel with
        | IRVar (kid, _) ->
            (match callables.TryGetValue kid with
             | true, k -> k.SourceName
             | _ -> $"kernel#{kid}")
        | _ -> "<inline kernel>"
    let kernelId (info: ApplyInfo) =
        match info.Kernel with IRVar (kid, _) -> Some kid | _ -> None
    let hasInnerCompute (info: ApplyInfo) =
        info.Arrays |> List.exists (function IRCompute (IRApplyCombinator _) -> true | _ -> false)
    let record (info: ApplyInfo) (outcome: Blade.Effects.DecisionOutcome) (evidence: string list) =
        let fresh =
            match kernelId info with
            | Some kid -> decided.Add kid
            | None -> true
        if fresh then
            Blade.Effects.Decisions.record
                { Blade.Effects.Rule = "elementwise-fusion"; Version = 1
                  Span = Blade.Ast.noSpan; Subject = kernelName info
                  Outcome = outcome; Evidence = evidence }

    let rewrite (e: IRExpr) : IRExpr =
        match e with
        | IRApplyCombinator info ->
            (match tryFuse info with
             | Ok fused ->
                 let inner =
                     info.Arrays |> List.filter (function IRCompute (IRApplyCombinator _) -> true | _ -> false)
                                 |> List.length
                 let signs = info.Arrays |> List.filter (function IRArrayNegate _ | IRArrayConjugate _ -> true | _ -> false) |> List.length
                 record info Blade.Effects.Applied
                     ([ $"{inner} inner map(s) spliced into the host kernel; {info.Arrays.Length} -> {fused.Arrays.Length} operand(s), one nest"
                        "host and inner kernels are plain repeatable scalar kernels"
                        (if fused.IsCoIteration then "shared index records inherited" else "single-operand map") ]
                      @ (if signs = 0 then [] else [ $"{signs} operand(s) negated or conjugated in the kernel, not stored first" ]))
                 IRApplyCombinator fused
             | Error why ->
                 if hasInnerCompute info then record info (Blade.Effects.Declined why) []
                 e)
        // `-(a * b)`: the map's own kernel negates (or conjugates) its result.
        | IRArrayNegate (IRCompute (IRApplyCombinator info)) | IRArrayConjugate (IRCompute (IRApplyCombinator info)) when plainInfo info ->
            (match kernelOf info with
             | Some k when plainKernel k info.Arrays.Length && pureBody Set.empty k.Body ->
                 let op = match e with IRArrayNegate _ -> IRNeg | _ -> IRConj
                 let ps, body = freshen k
                 let lam =
                     { mkLambdaCallable builder ps (IRUnaryOp (op, body)) k.RetType k.Captures
                                        false [] [] false false 256 false
                         with SourceName = k.SourceName }
                 newLambdas.Add lam
                 callables[lam.Id] <- lam
                 resolver[lam.Id] <- lam
                 let kernel = IRVar (lam.Id, IRTArrow (ps |> List.map (fun p -> SVal p.Type), k.RetType, None))
                 let loop = match info.Loop with IRObjectFor o -> IRObjectFor { o with Kernel = kernel } | other -> other
                 IRCompute (IRApplyCombinator { info with Kernel = kernel; Loop = loop })
             | _ -> e)
        | _ -> e
    let rewriteExpr expr = mapIRExpr rewrite expr
    let newFunctions =
        modul.Functions |> List.map (fun f -> { f with Body = rewriteExpr f.Body })
    let newBindings =
        modul.Bindings |> List.map (fun b -> { b with Value = rewriteExpr b.Value })
    // Sweep this pass's OWN dead mints. The operand tree is duplicated
    // between info.Arrays and the Loop-provenance MethodForInfo.Arrays, so
    // the bottom-up traversal fuses both copies; the Loop copy's composed
    // lambda is then overwritten by the host rewrite and never referenced.
    // Intermediate compositions of a longer chain go dead the same way.
    // Only lambdas minted HERE are candidates -- pre-existing kernels that
    // fusion orphaned stay (exports and DerivedFuncOrigins may name them).
    let survivingLambdas =
        if newLambdas.Count = 0 then []
        else
            let referenced = System.Collections.Generic.HashSet<IRId>()
            let scan (b: IRExpr) =
                iterIRExpr (fun e ->
                    match e with
                    | IRVar (id, _) -> referenced.Add id |> ignore
                    | _ -> ()) b
            newFunctions |> List.iter (fun f -> scan f.Body)
            newBindings |> List.iter (fun b -> scan b.Value)
            // a surviving mint's body may name another mint (a closure clone,
            // gap G93): transitively
            let kept = System.Collections.Generic.HashSet<IRId>()
            let mutable grew = true
            while grew do
                grew <- false
                for l in newLambdas do
                    if referenced.Contains l.Id && kept.Add l.Id then
                        scan l.Body
                        grew <- true
            newLambdas |> Seq.filter (fun l -> kept.Contains l.Id) |> List.ofSeq
    { modul with
        Functions = newFunctions @ survivingLambdas
        Bindings = newBindings }

// Constant-scrutinee match folding (docs/plans/plan-match-statements.md).
//
// `match <int literal> with ...` selects its arm at compile time. Two
// producers reach this shape: `arity(A)` inside a specializing Poly kernel
// (rewritten to a literal by specializeFunction, which folds DURING
// specialization so the recursion cascade terminates at the base arm), and
// `rank(x)` in a concrete context (lowered to IRLit straight from the typed
// expression's type). Before this pass the fold existed only inside the
// arity specializer, so `match rank(x) with | 0 -> .. | _ -> ..` on a
// concrete array survived to codegen as `(0L == 0L ? .. : ..)` -- a runtime
// ternary over a decided question, and (worse) a ternary whose dead arm
// could carry a type the live arm doesn't, handing g++ an ill-typed
// expression the fold would have removed.
//
// Arm selection is ORDER-SOUND, which the specializer's original local copy
// was not: walk arms in source order; a literal arm that cannot match the
// scrutinee is skipped; the first arm whose pattern matches is chosen ONLY
// if it is guard-free -- a GUARDED arm whose pattern matches bails the
// whole fold (the guard is a runtime question, and folding past it would
// answer it statically as `false`). Non-int patterns against an int
// scrutinee also bail rather than guess.
let foldConstIntMatch (e: IRExpr) : IRExpr =
    match e with
    // A SYMBOLIC rank surviving from a generic body (Lowering defers
    // `rank(x)` when the operand's type is still an inference var there)
    // resolves here, after the monomorphizers have made the clone's types
    // concrete. Bottom-up traversal then hands the enclosing
    // `IRMatch(IRLit ..)` its folded scrutinee in the same pass -- this arm
    // is what makes `match rank(x)` dispatch per HM specialization instead
    // of sharing one baked answer. Rank stays symbolic (the emitters'
    // existing IRRank arms) only when the type is genuinely unknown.
    | IRRank operand ->
        let rec rankOfType (t: IRType) : int option =
            match t with
            | ArrayElem at -> Some (at.IndexTypes |> List.sumBy _.Rank)
            | IRTInfer _ -> None
            | IRTUnitAnnotated (inner, _) -> rankOfType inner
            | _ -> Some 0
        (match exprTypeIfKnown operand |> Option.bind rankOfType with
         | Some r -> IRLit (IRLitInt (int64 r))
         | None -> e)
    | IRMatch (IRLit (IRLitInt n), cases) ->
        let rec pick (cs: IRMatchCase list) =
            match cs with
            | [] -> None
            | c :: rest ->
                let patMatches =
                    match c.Pattern with
                    | IRPatLit (IRLitInt m) -> Some (m = n)
                    | IRPatWild | IRPatVar _ -> Some true
                    | _ -> None
                match patMatches with
                | None -> None                    // foreign pattern shape: bail
                | Some false -> pick rest
                | Some true -> if c.Guard.IsSome then None else Some c
        match pick cases with
        | Some c ->
            (match c.Pattern with
             | IRPatVar vid -> IRLet (vid, IRLit (IRLitInt n), c.Body)
             | _ -> c.Body)
        | None -> e
    | _ -> e

/// Bottom-up over one expression: inner constant matches fold first, so a
/// chosen arm that itself contains one arrives here already reduced.
let foldConstMatchesExpr (expr: IRExpr) : IRExpr =
    mapIRExpr foldConstIntMatch expr

/// The pipeline pass: every function body and binding value. Runs after the
/// monomorphizers (so specialized bodies' literals are in place) and before
/// codegen/interp split -- one fold serves both back ends.
let foldConstMatchesModule (modul: IRModule) : IRModule =
    { modul with
        Functions = modul.Functions |> List.map (fun f -> { f with Body = foldConstMatchesExpr f.Body })
        Bindings = modul.Bindings |> List.map (fun b -> { b with Value = foldConstMatchesExpr b.Value }) }

// Arity Monomorphization

/// Locate every Poly param's index in a function, in declaration order.
/// Each Poly pack is independent -- different slots may have different
/// concrete arities at any given call site. Returns [] for non-Poly
/// functions.
let findPolyParamIndices (func: IRFuncDef) : int list =
    func.Params
    |> List.mapi (fun i p ->
        match p.Type with
        | IRTPoly _ -> Some i
        | _ -> None)
    |> List.choose id

/// Compute the concrete pack arity for a call to an arity-polymorphic
/// function, returning one arity per Poly slot (in declaration order). Each
/// pack stands independently -- `pairSum((1.0, 2.0), (3.0, 4.0, 5.0))` is a
/// valid call with arities [2; 3]. Three call shapes are recognized:
/// (a) Variadic -- single Poly param, no free params: every positional arg
///     is a pack element, returns [args.Length].
/// (b) Single-Poly beside free params: the pack is a tuple at the Poly slot
///     (returns [tuple.Length]), a lone element there (a one-element pack,
///     [1]), or its elements written flat in its place (the surplus over the
///     free params, [args.Length - free]).
/// (c) Multi-Poly tuple-as-pack -- every Poly slot gets its own tuple (or a
///     lone element), returns [size_slot_0; size_slot_1; ...].
/// Returns None for unsupported shapes (mismatched arg count, the pack itself
/// passed on unspecialized); TypeCheck.polyCallShape refuses at the call
/// every user-written shape this cannot read.
/// A pack NAMED by a tuple-typed variable (`let p = (a, b); pk(p, 1)`): its
/// elements, as the projections `p[0], p[1], ..`. Naming a pack does not
/// change what it means (formalism 2.8), so the call is read exactly as
/// `pk((a, b), 1)`; a variable is re-readable, so projecting it per element
/// evaluates nothing twice.
let internal tupleVarPackElems (a: IRExpr) : IRExpr list option =
    match a with
    | IRVar (_, IRTTuple ts) -> Some [ for j in 0 .. ts.Length - 1 -> IRTupleProj (a, j, false) ]
    | _ -> None

let computePolyArity (func: IRFuncDef) (args: IRExpr list) : int list option =
    let polyIndices = findPolyParamIndices func
    // A call passing a symbolic pack tail (`f(tail)` inside an un-specialized
    // recursive body, `tail = IRPolyTail(A, k)`) is NOT a concrete call site:
    // its true arity is only known once the ENCLOSING function is
    // specialized, at which point specializeFunction spreads the tail into
    // `f(A_k, .., A_{n-1})`, the real call site the worklist then picks up.
    // Treating the symbolic call as concrete (arity = arg-count = 1) mints a
    // bogus specialization -- for a `| 2` base it cascades into an invalid
    // arity-0 spec. Reject it here.
    if args |> List.exists (function IRPolyTail _ -> true | _ -> false) then None
    else
    match polyIndices with
    | [] -> None
    | [_] when func.Params.Length = 1 ->
        // Variadic -- args are the pack elements directly
        Some [args.Length]
    | [pidx] ->
        // ONE pack beside fixed parameters. The fixed parameters pin how many
        // arguments are NOT the pack, so the split is determined by the count:
        //   * as many args as params: the pack slot holds a parenthesized
        //     group `pk((a, b), k)` -- or a lone element, a one-element pack
        //     `pk(a, k)` (there is no 1-tuple to write);
        //   * more: the pack's elements are written flat in its place,
        //     `pk(a, b, k)` -- the surplus is the pack.
        // TypeCheck (polyCallShape) refuses the shapes this cannot read.
        let fixedCount = func.Params.Length - 1
        if args.Length = func.Params.Length then
            match List.item pidx args with
            | IRTuple elems -> Some [elems.Length]
            | IRVar (_, IRTTuple ts) -> Some [ts.Length]
            | IRVar (_, IRTPoly _) -> None
            | _ -> Some [1]
        elif args.Length > func.Params.Length then Some [args.Length - fixedCount]
        else None
    | _ ->
        // Tuple-as-pack at every Poly slot. args.Length must equal the
        // formal arity (no variadic spreading when free params or multiple
        // packs are involved).
        if args.Length <> func.Params.Length then None
        else
            let perSlot =
                polyIndices |> List.map (fun pidx ->
                    match List.item pidx args with
                    | IRTuple elems -> Some elems.Length
                    | IRVar (_, IRTTuple ts) -> Some ts.Length
                    | IRVar (_, IRTPoly _) -> None
                    | _ -> Some 1)
            if perSlot |> List.forall Option.isSome then
                Some (perSlot |> List.map Option.get)
            else None

/// Rewrite a call's arg list to match the specialized function's expanded
/// param list. Variadic single-Poly leaves args flat; tuple-as-pack (single
/// or multi) expands each tuple at its Poly slot. Each pack expands
/// independently -- different slots can yield different numbers of elements.
let flattenAtPolyPosition (func: IRFuncDef) (args: IRExpr list) : IRExpr list =
    let polyIndices = findPolyParamIndices func
    match polyIndices with
    | [] -> args
    | [_] when func.Params.Length = 1 -> args  // variadic -- already flat
    // One pack written FLAT beside fixed params (computePolyArity): its
    // elements already sit in the pack's place, in the specialized order.
    | [_] when args.Length > func.Params.Length -> args
    | _ ->
        if args.Length <> func.Params.Length then args
        else
            let polySet = Set.ofList polyIndices
            args |> List.mapi (fun i a ->
                if Set.contains i polySet then
                    match a with
                    | IRTuple elems -> elems
                    | _ ->
                        match tupleVarPackElems a with
                        | Some elems -> elems
                        | None -> [a]  // a lone element: a one-element pack
                else
                    [a])
            |> List.concat

/// Collect all call sites to arity-polymorphic functions.
/// Returns list of (funcId, arities) pairs where arities is the per-slot
/// arity list. Unsupported call shapes are silently skipped -- they surface
/// as type errors downstream rather than producing wrong-arity specs.
let collectPolyCallSites (polyFuncMap: Map<IRId, IRFuncDef>) (expr: IRExpr) : (IRId * int list) list =
    let results = System.Collections.Generic.List<_>()
    let walk e =
        match e with
        | CallOfNamed (funcId, _, args, _) when Map.containsKey funcId polyFuncMap ->
            let func = polyFuncMap[funcId]
            match computePolyArity func args with
            | Some arities -> results.Add((funcId, arities))
            | None -> ()
        | _ -> ()
    Blade.IRLift.iterIRExprAndExtents walk expr
    results |> Seq.toList

/// Create a monomorphized copy of a poly function for a list of slot arities.
/// `arities` carries one arity per Poly slot, in declaration order -- packs
/// are independent, so different slots may have different sizes.
/// A PACK ELEMENT'S TYPE VARIABLES, READ OFF ITS INSTANCE (D4). TypeCheck
/// types a cons-destructured `head` at a fresh variable that keeps the base
/// caret's rank and generic mark (consDestructureLeaves) but NOT the base
/// variable itself -- `head + ..` would otherwise collapse the pack's own
/// type -- and a body op may shape it (`head - mean(head)` materializes the
/// caret as `Array<E, ..>`). In a specialization the element IS an expanded
/// parameter, so each use of a let bound to one names its variables in terms
/// of that parameter's type. Only CONCRETE answers are returned (a pack whose
/// base type was settled at type checking); an open base is the HM pass's to
/// learn per instance (learnFromInnerCalls reads the same let).
let packHeadLinks (spec: IRFuncDef) : Map<int, IRType> =
    let paramTy = spec.Params |> List.map (fun p -> (p.VarId, p.Type)) |> Map.ofList
    let headLets = System.Collections.Generic.Dictionary<IRId, IRType>()
    iterIRExpr (fun e ->
        match e with
        | IRLet (id, IRVar (pid, _), _) when paramTy.ContainsKey pid -> headLets[id] <- paramTy[pid]
        | _ -> ()) spec.Body
    let mutable link : Map<int, IRType> = Map.empty
    if headLets.Count > 0 then
        iterIRExpr (fun e ->
            match e with
            | IRVar (id, useTy) when headLets.ContainsKey id ->
                let bt = headLets[id]
                if useTy <> bt && Set.isEmpty (collectInferIds bt) then
                    (match useTy with
                     | IRTInfer h -> Map.ofList [ (h, bt) ]
                     | _ -> unifyParamWithArg useTy bt Map.empty)
                    |> Map.iter (fun k v ->
                        if not (link.ContainsKey k) && Set.isEmpty (collectInferIds v) then
                            link <- Map.add k v link)
            | _ -> ()) spec.Body
    link

// ---- specializeFunction's pieces --------------------------------------------
/// One arity specialization in progress: the function, its slots' expanded
/// parameters and the pack aliases (specializeFunction builds it once).
type private PackSpec =
    { Func: IRFuncDef
      FuncMap: Map<IRId, IRFuncDef>
      Builder: IRBuilder
      PolyIndices: int list
      Arities: int[]
      NewParamsBySlot: IRParam list[]
      BaseTypeBySlot: IRType[]
      AliasInfo: Map<IRId, int * int>
      AliasToSlot: Map<IRId, int>
      ParamNameToSlot: Map<string, int>
      ClonesOut: System.Collections.Generic.List<IRFuncDef>
      FreshOut: System.Collections.Generic.Dictionary<IRId, IRId> }

// Alias map: VarId -> (slotIdx, offset), for each pack-slot param plus
// every let-alias and cons-destructuring tail view built from it. The
// offset is leading elements dropped: 0 for the pack itself; `off +
// drop` for `let t = tail-of(view)` (from `let head :: tail = view`).
// A read `view[k]` resolves to expanded param `off + k`; a call
// passing `view` spreads params `off ..`. Top-down walk so a later
// alias sees an earlier one (lets are ordered).
let private psPackAliasInfo (slotInfo: (int * IRParam * IRType * IRParam list) list) (body: IRExpr) : Map<IRId, int * int> =
    let mutable info =
        slotInfo
        |> List.mapi (fun slotIdx (_, polyParam, _, _) -> (polyParam.VarId, (slotIdx, 0)))
        |> Map.ofList
    let walk expr =
        expr |> visitTopDown (fun e ->
            match e with
            | IRLet (id, value, _) ->
                (match value with
                 | IRVar (srcId, _) when Map.containsKey srcId info ->
                     info <- Map.add id (info[srcId]) info
                 | IRPolyTail (IRVar (srcId, _), drop) when Map.containsKey srcId info ->
                     let (slot, off) = info[srcId]
                     info <- Map.add id (slot, off + drop) info
                 | _ -> ())
                true
            | _ -> true)
    walk body
    info
// Draw expanded param `idx` of `slot` as an IRVar (used for reads and for
// spreading a pack argument at a call site).
let private psSlotParamVar (ps: PackSpec) slot idx =
    IRVar ((ps.NewParamsBySlot[slot][idx]).VarId, ps.BaseTypeBySlot[slot])
// Rewrite body: resolve IRPolyIndex reads to the expanded param,
// IRArity to a literal, and spread any pack-view argument at a call
// site into its trailing params (`f(tail)` becomes
// `f(A_off, .., A_{n-1})`, a normal call the driver re-collects --
// how recursion over a shrinking pack terminates at the base case).
// WALKER: whitelist -- folds a constant int index expr (lit, neg, + - * / %); default None = "not constant", safe because psRewrite then keeps the dynamic read, which psRefuseDynamicSubscripts refuses, and a length stays an expression evaluated at run time
let rec private psConstInt (x: IRExpr) : int64 option =
    match x with
    | IRLit (IRLitInt n) -> Some n
    | IRUnaryOp (IRNeg, a) -> psConstInt a |> Option.map (fun n -> -n)
    | IRBinOp (_, op, l, r, _) ->
        (match psConstInt l, psConstInt r with
         | Some a, Some b ->
             (match op with
              | IRAdd -> Some (a + b)
              | IRSub -> Some (a - b)
              | IRMul -> Some (a * b)
              | IRDiv when b <> 0L -> Some (a / b)
              | IRMod when b <> 0L -> Some (a % b)
              | _ -> None)
         | _ -> None)
    | _ -> None
let private psRewrite (ps: PackSpec) (e: IRExpr) =
    match e with
    | IRPolyIndex (IRVar (id, _), IRLit (IRLitInt k)) when Map.containsKey id ps.AliasInfo ->
        let (slotIdx, off) = ps.AliasInfo[id]
        let idx = off + int k
        let slotArity = ps.Arities[slotIdx]
        if idx >= 0 && idx < slotArity then psSlotParamVar ps slotIdx idx
        else e
    // A COMPUTED index that is a constant in this specialization --
    // `P[arity(P) - 1]`: the bottom-up walk has already turned
    // `arity(P)` into a literal, but nothing folded `2 - 1`, so the
    // read was left as a dynamic index on the pack variable, which the
    // specialization no longer has (BL6001 "dangling VarId"). Folded,
    // it resolves like a literal index (and a fold past the pack's end
    // reaches the past-end refusal below, as a literal one does).
    | IRPolyIndex (IRVar (id, t), idxE) when Map.containsKey id ps.AliasInfo ->
        match psConstInt idxE with
        | Some k ->
            let lit = IRPolyIndex (IRVar (id, t), IRLit (IRLitInt k))
            let (slotIdx, off) = ps.AliasInfo[id]
            let idx = off + int k
            if idx >= 0 && idx < ps.Arities[slotIdx] then psSlotParamVar ps slotIdx idx
            else lit
        | None -> e  // Dynamic index -- can't monomorphize, leave as-is
    | IRArity (_, name) when Map.containsKey name ps.ParamNameToSlot ->
        let slotIdx = ps.ParamNameToSlot[name]
        IRLit (IRLitInt (int64 (ps.Arities[slotIdx])))
    | IRApp (callee, args, rty)
        when args |> List.exists (fun a ->
                match a with IRVar (id, _) -> Map.containsKey id ps.AliasInfo | _ -> false) ->
        // How a pack view spreads depends on the CALLEE's call shape
        // (mirroring computePolyArity): a variadic callee (single Poly
        // param, no free params) takes the elements flat; a
        // tuple-as-pack callee (multi-Poly, or Poly plus free params)
        // takes ONE TUPLE per Poly slot, which computePolyArity
        // re-reads as a concrete per-slot arity. Spreading flat into a
        // tuple-as-pack callee makes the call unrecognizable -- no
        // specialization is minted and the call keeps referencing the
        // original poly function after it is removed (dangling VarId).
        let calleeIsVariadic =
            match callee with
            | IRVar (fid, _) ->
                (match Map.tryFind fid ps.FuncMap with
                 | Some f when f.IsArityPoly ->
                     (match findPolyParamIndices f with
                      | [_] when f.Params.Length = 1 -> true
                      | _ -> false)
                 | _ -> true)  // non-poly callee: keep the flat spread
            | _ -> true
        let expandedArgs =
            args |> List.collect (fun a ->
                match a with
                | IRVar (id, _) when Map.containsKey id ps.AliasInfo ->
                    let (slot, off) = ps.AliasInfo[id]
                    let elems =
                        [ for j in off .. ps.Arities[slot] - 1 -> psSlotParamVar ps slot j ]
                    if calleeIsVariadic then elems else [IRTuple elems]
                | _ -> [a])
        withAppParts e (callee, expandedArgs, rty)
    | _ -> e
// Drop the now-dead pack-alias let bindings (`let _ = A`, `let tail = A[1..]`).
// Every use of them was rewritten to expanded params above; the bindings
// themselves reference the pre-expansion pack (a dangling VarId) or an
// IRPolyTail marker (no codegen), so they must not survive.
let rec private psDropAliasLets (aliasInfo: Map<IRId, int * int>) expr =
    expr |> rewriteTopDown (fun e ->
        match e with
        | IRLet (id, _, rest) when Map.containsKey id aliasInfo -> ValueSome (psDropAliasLets aliasInfo rest)
        | _ -> ValueNone)
// A LIVE read of a pack element past the pack's end survives the
// fold only when no arm handled this arity: base-case-free recursion
// (`| _ -> let head :: tail = args` alone) specialized down to the
// empty pack. It used to reach IR validation as a dangling reference
// (BL6001); refuse it here, naming the missing arm.
let private psRefusePastEndRead (ps: PackSpec) (newBody: IRExpr) =
    let rec pastEndRead e =
        match e with
        | IRPolyIndex (IRVar (id, _), IRLit (IRLitInt k)) when Map.containsKey id ps.AliasInfo ->
            let (slotIdx, off) = ps.AliasInfo[id]
            let idx = off + int k
            if idx < 0 || idx >= ps.Arities[slotIdx] then Some (slotIdx, idx) else None
        | ExprShape (children, _) -> children |> List.tryPick pastEndRead
    match pastEndRead newBody with
    | Some (slotIdx, idx) ->
        let n = ps.Arities[slotIdx]
        let elems = if n = 0 then "the pack is empty" else $"elements 0 .. {n - 1}"
        raise (Blade.Diagnostics.BladeDiagnosticException (Blade.Diagnostics.Codes.backendRefusal Blade.Ast.noSpan (
            $"'{ps.Func.SourceName}' reads element {idx} of a {n}-element pack ({elems}). If the read is recursion over the pack, the recursion reaches arity {n} with no arm for it (recursion without a base case is planned, not built): add a base arm, e.g. `| {n} -> <the identity>` in the `match arity(...)`; otherwise the index itself is out of range at this call's arity.")))
    | None -> ()
// Second pass: unroll IRForRange with literal bounds. This handles
// `for k in 0..arity(args)` after arity is resolved. A body carrying
// IRBreakIf (a `while`-guarded rec array inside an arity-poly
// function) must NOT unroll: the unrolled copies have no loop to
// break out of, so the early exit would silently vanish and every
// iteration would run.
let private psContainsBreakIf e =
    e |> existsIRExpr (function IRBreakIf _ | IRReplayRow _ -> true | _ -> false)
// G95 (round 4 wave 4 lane A; G93's class): the unroll substitutes the
// loop variable by a literal in the BODY only. A callable reachable
// from the body (transitively) that CAPTURES the loop variable keeps
// naming it -- its call sites forward the capture by name, and no
// copy binds it any more (a `let rec` step in an arity-poly body with
// a lambda reading the step index `n` emitted `__lambda(k, n)` with
// `n` undeclared). Such a loop is not unrolled: it stays the ordinary
// loop the fixed-arity body runs. The same for a callable capturing one
// of the body's own `let` binders (copied unfreshened into every
// unrolled copy; Codex review round 1).
let private psLoopVarCaptured (funcMap: Map<IRId, IRFuncDef>) (vid: IRId) (body: IRExpr) =
    let own = System.Collections.Generic.HashSet<IRId>()
    own.Add vid |> ignore
    iterIRExpr (fun e -> match e with IRLet (id, _, _) -> own.Add id |> ignore | _ -> ()) body
    let seen = System.Collections.Generic.HashSet<IRId>()
    let rec reach (x: IRExpr) =
        collectVarRefsIR x |> Set.exists (fun id ->
            match Map.tryFind id funcMap with
            | Some d when seen.Add d.Id ->
                d.Captures |> List.exists (fun cap -> own.Contains cap.Id) || reach d.Body
            | _ -> false)
    reach body
// WALKER: spine -- follows the let chain to literal-bound IRForRange nodes; default expr = "not unrolled here", safe because the loop stays a valid loop and any pack read left dynamic is refused by psRefuseDynamicSubscripts
let rec private psUnrollForRanges (ps: PackSpec) (rewrite: IRExpr -> IRExpr) expr =
    match expr with
    | IRLet (_, IRForRange (vid, IRLit (IRLitInt lo), IRLit (IRLitInt hi), body), rest)
            when not (psContainsBreakIf body) && not (psLoopVarCaptured ps.FuncMap vid body) ->
        let restUnrolled = psUnrollForRanges ps rewrite rest
        let indices = [ int lo .. int hi - 1 ] |> List.rev
        indices |> List.fold (fun acc k ->
            let substBody =
                mapIRExpr (fun e ->
                    match e with
                    | IRVar (varId, _) when varId = vid -> IRLit (IRLitInt (int64 k))
                    | _ -> e) body
            let substBody2 = mapIRExpr rewrite substBody
            let dummyId = ps.Builder.FreshId()
            IRLet (dummyId, psUnrollForRanges ps rewrite substBody2, acc)
        ) restUnrolled
    | IRLet (id, v, b) -> IRLet (id, psUnrollForRanges ps rewrite v, psUnrollForRanges ps rewrite b)
    | _ -> expr
// ---- the pack-former unroller (psUnrollPackFormers) ------------------------
// G174 (round 4 wave 6): a DYNAMIC pack read hidden
// in a callable the kernel reaches (a nested lambda,
// a let-bound lambda it calls) did not unroll the
// former, so the read stayed `args[k]` over a
// specialization whose pack is scalar parameters
// (g++ rejected the emission, BL9002). Found through
// the closure graph and refused, as the direct
// form's capturing lambda is (arity/484).
// the pack's own ids: its parameter(s) and every
// function-level alias the specialization knows
let private psFormerPackIds (ps: PackSpec) =
    Set.union
        (ps.AliasToSlot |> Map.toSeq |> Seq.map fst |> Set.ofSeq)
        (ps.PolyIndices |> List.map (fun pi -> ps.Func.Params[pi].VarId) |> Set.ofList)
// a LET-BOUND lambda (`let h = lambda ..` in the
// function body, the kernel naming `h`) resolves
// through its binding to the lifted callable
let private psFormerLetCallables (ps: PackSpec) (expr: IRExpr) (lam: IRFuncDef) =
    let acc = System.Collections.Generic.Dictionary<IRId, IRId>()
    let note (b: IRExpr) =
        iterIRExpr (fun e ->
            match e with
            | IRLet (id, IRVar (lid, _), _) -> acc[id] <- lid
            | _ -> ()) b
    note expr
    // and the lets inside the kernel and the
    // lambdas it reaches (`let h = lambda ..` in the
    // kernel, then `h(args)`; gap G206)
    note lam.Body
    for KeyValue (_, d) in ps.FuncMap do
        if d.Name.StartsWith "__lambda" then note d.Body
    acc
// a let-bound callable resolves through its
// binding, transitively (`let h2 = h`)
let rec private psCallableOfSeen (ps: PackSpec) (letCallables: System.Collections.Generic.Dictionary<IRId, IRId>) (seenIds: Set<IRId>) (id: IRId) =
    match Map.tryFind id ps.FuncMap with
    | Some d -> Some d
    | None ->
        match letCallables.TryGetValue id with
        | true, lid when not (seenIds.Contains lid) -> psCallableOfSeen ps letCallables (seenIds.Add id) lid
        | _ -> None
// the ids that name the pack in a body: the known
// ones, every local alias chain of one (`let a =
// args; let b = a`) and every local TUPLE holding
// one (`let t = (args, x)`; gap G206)
// WALKER: spine -- admits a pack id or a tuple holding one; default false = "not a recognized holder", safe because psAliasesIn / psPassesIn refusals are backed by the collectVarRefsIR checks of psUnrollFormerCopies and psTryUnrollFormer and BL6001 dangling-VarId validation
let rec private psHoldsPack (known: Set<IRId>) (x: IRExpr) =
    match x with
    | IRVar (id, _) -> known.Contains id
    | IRTuple es -> es |> List.exists (psHoldsPack known)
    | _ -> false
let private psAliasesIn (known0: Set<IRId>) (body: IRExpr) =
    let mutable known = known0
    let mutable grew = true
    while grew do
        grew <- false
        iterIRExpr (fun e ->
            match e with
            | IRLet (id, v, _) when not (known.Contains id) && psHoldsPack known v ->
                known <- known.Add id
                grew <- true
            | _ -> ()) body
    known
// a body reads the pack DYNAMICALLY through one of
// those ids -- directly, or through a projection
// of a tuple holding it (`t[0][k]`, G206); a
// literal index is resolved by the specialization
// and is left alone
let private psReadsPack (known: Set<IRId>) (body: IRExpr) =
    let mutable reads = false
    iterIRExpr (fun e ->
        match e with
        | IRPolyIndex (_, IRLit _) -> ()
        | IRPolyIndex (b, _) when not (Set.isEmpty (Set.intersect (collectVarRefsIR b) known)) -> reads <- true
        | _ -> ()) body
    reads
// every LAMBDA the kernel reaches (directly, through
// a let binding or an alias of one, or through
// another lambda that calls it) is searched, the
// pack's ids carried across each closure boundary
// (an alias made in the kernel and captured inside);
// a NAMED function -- the enclosing one included,
// recursively -- reads its OWN parameters, which its
// own specialization resolves, and is not followed
let private psFormerHidden (callableOf: IRId -> IRFuncDef option) (lam: IRFuncDef) (packIds: Set<IRId>) (x: IRExpr) =
    let seen = System.Collections.Generic.HashSet<IRId>()
    let rec hiddenIn (known: Set<IRId>) (x: IRExpr) =
        collectVarRefsIR x |> Set.exists (fun id ->
            match callableOf id with
            | Some d when d.Id <> lam.Id && d.Name.StartsWith "__lambda" && seen.Add d.Id ->
                let inner = psAliasesIn known d.Body
                psReadsPack inner d.Body || hiddenIn inner d.Body
            | _ -> false)
    hiddenIn (psAliasesIn packIds x) x
// G206 (Codex review): a DYNAMIC pack subscript the
// specialization cannot rewrite -- any `IRPolyIndex`
// with a non-literal index, except (when the former is
// unrolled) the kernel's own `args[k]` of a pack
// parameter. The pack may reach it through a local
// alias, a tuple projection, a match binder, a
// conditional, a lambda returning it ...: no channel
// is traced, every such read is refused.
let private psDynamicRead (ps: PackSpec) (ordinalParam: IRParam) (allowDirect: bool) (body: IRExpr) =
    let mutable found = false
    iterIRExpr (fun e ->
        match e with
        | IRPolyIndex (_, IRLit _) -> ()
        | IRPolyIndex (IRVar (pid, _), IRVar (ix, _))
                when allowDirect && Map.containsKey pid ps.AliasToSlot && ix = ordinalParam.VarId -> ()
        | IRPolyIndex _ -> found <- true
        | _ -> ()) body
    found
// every lambda the kernel reaches by ANY reference (a
// call, a let alias, a tuple member, a match binder,
// a returned closure), transitively
let private psFormerLetValues (ps: PackSpec) (expr: IRExpr) (lam: IRFuncDef) =
    let acc = System.Collections.Generic.Dictionary<IRId, IRExpr>()
    let note (b: IRExpr) =
        iterIRExpr (fun e ->
            match e with
            | IRLet (id, v, _) -> acc[id] <- v
            // a MATCH binder stands for (a part of) its
            // scrutinee (`match h with | f -> f(k)`)
            | IRMatch (scr, cases) ->
                for c in cases do
                    for id in patternBoundIds c.Pattern do acc[id] <- scr
            | _ -> ()) b
    note expr
    note lam.Body
    for KeyValue (_, d) in ps.FuncMap do
        if d.Name.StartsWith "__lambda" then note d.Body
    acc
let private psFormerReachable (callableOf: IRId -> IRFuncDef option) (letValues: System.Collections.Generic.Dictionary<IRId, IRExpr>) (lam: IRFuncDef) =
    let acc = System.Collections.Generic.List<IRFuncDef>()
    let seenR = System.Collections.Generic.HashSet<IRId>()
    let seenV = System.Collections.Generic.HashSet<IRId>()
    let rec walk (x: IRExpr) =
        for id in collectVarRefsIR x do
            match callableOf id with
            | Some d when d.Id <> lam.Id && d.Name.StartsWith "__lambda" && seenR.Add d.Id ->
                acc.Add d
                walk d.Body
            | Some _ -> ()
            | None ->
                // a local VALUE (a tuple, an `if`, a match
                // holding a lambda): its initializer
                match letValues.TryGetValue id with
                | true, v when seenV.Add id -> walk v
                | _ -> ()
    walk lam.Body
    List.ofSeq acc
// G206: the pack (or a tuple holding it) PASSED as
// an argument to a lambda the kernel reaches
// (`h(args)`, `h((args, x))`): the lambda would be
// handed a pack the specialization no longer has,
// whatever it does with it -- refused in BOTH
// forms (rolled, or unrolled because the kernel
// also reads `args[k]` itself)
// -- whatever callee, unless it resolves to a NAMED
// function (which reads its own parameters)
let private psPassesIn (callableOf: IRId -> IRFuncDef option) (known: Set<IRId>) (x: IRExpr) =
    let mutable found = false
    iterIRExpr (fun e ->
        match e with
        | IRApp (callee, args, _) when not found && args |> List.exists (psHoldsPack known) ->
            let named =
                match callee with
                | IRVar (fid, _) ->
                    (match callableOf fid with
                     | Some d -> not (d.Name.StartsWith "__lambda")
                     | None -> false)
                | _ -> false
            if not named then found <- true
        | _ -> ()) x
    found
let private psRefuseKernelIndirect (func: IRFuncDef) () =
    raise (Blade.Diagnostics.BladeDiagnosticException (Blade.Diagnostics.Codes.backendRefusal Blade.Ast.noSpan (
        $"'{func.SourceName}': a pack former's kernel reads a pack dynamically through a local value (an alias, a tuple projection, a binder, a returned pack: `let p = args; p[k]`); the specialization rewrites only the kernel's own `args[k]`, so the read would keep a pack subscript it no longer has (gap G206). Index the pack directly.")))
let private psRefuseNested (func: IRFuncDef) () =
    raise (Blade.Diagnostics.BladeDiagnosticException (Blade.Diagnostics.Codes.backendRefusal Blade.Ast.noSpan (
        $"'{func.SourceName}': a pack former's kernel reads the pack only through a nested lambda (a dynamic `args[k]` inside it); the former is unrolled per pack element only when the kernel itself reads the pack, so the lambda would keep a pack subscript the specialization no longer has (gap G174). Compute the value inline instead of through the nested lambda.")))
// One rewritten copy of the kernel per pack element: the former as an array literal.
let private psUnrollFormerCopies (ps: PackSpec) (rewrite: IRExpr -> IRExpr) (info: ApplyInfo) (lam: IRFuncDef) (ordinalParam: IRParam)
                                 (packIds: Set<IRId>) (reachable: IRFuncDef list) (slotIdx: int) : IRExpr option =
    let n = ps.Arities[slotIdx]
    // G223 (Codex diff review round 2): the copies are
    // one per PACK element, so the former's range must
    // be the pack's own index -- zero-based, of the
    // pack's arity (the opaque placeholder an
    // `Idx<arity(args)>` range carries, or a literal
    // equal to it). A range of another extent or start
    // (`0..2` over three elements) would change the
    // former's shape: refused.
    (match info.Arrays with
     | [ IRRange ([ ix ], off) ] ->
         let offOk = match off with None | Some (IRLit (IRLitInt 0L)) -> true | _ -> false
         let extOk =
             match ix.Extent with
             | IRLit (IRLitInt m) -> m = int64 n
             | IRParam _ | IRArity _ -> true
             | _ -> false
         if not (offOk && extOk) then
             raise (Blade.Diagnostics.BladeDiagnosticException (Blade.Diagnostics.Codes.backendRefusal Blade.Ast.noSpan (
                 $"'{ps.Func.SourceName}': a pack former over a range that is not the pack index (another extent or a nonzero start) reads the pack; it is unrolled into one copy per pack element, which would change its shape (gap G223). Iterate `range<Idx<arity(args)>>`.")))
     | _ -> ())
    // Element type + index-type shape from the former's
    // deduced OutputType arrow; the extent is replaced
    // with the (now literal) pack size.
    let (idxRec, elemTy) =
        match info.OutputType with
        | IRTArrow ([SIdx ix], et, _) -> (ix, et)
        | IRTArrow ([SIdxVirt ix], et, _) -> (ix, et)
        | _ ->
            ({ Id = ps.Builder.FreshId(); Rank = 1
               Extent = IRLit (IRLitInt (int64 n))
               Symmetry = SymNone; Tag = None
               Kind = SDimension; IxKind = IxKPlain
               Dependencies = [] }, ps.BaseTypeBySlot[slotIdx])
    let arrTy : IRArrayTypeG<IRExpr> =
        { ElemType = elemTy
          IndexTypes = [ { idxRec with Extent = IRLit (IRLitInt (int64 n)) } ]
          IsVirtual = false
          Identity = None }
    // G95 (round 4 wave 4 lane A; G93's class): each
    // element is a COPY of the kernel body, so its
    // `let` binders are freshened per element (the
    // copies used to share one id: three `auto __v4`
    // in one C++ scope). A callable reachable from the
    // body that CAPTURES the ordinal or one of those
    // lets would keep naming a binder no copy declares
    // (the substitution stops at the body); cloning it
    // per element is not built, so it is refused here
    // with a diagnostic instead of an undeclared name.
    // EVERY binder kind (gap G115's second half): a
    // `match` arm's pattern variables and a for-range
    // variable are copied with the body as well, so
    // they are freshened like the lets (they used to
    // keep one id across the copies: a latent
    // duplicate declaration).
    let bodyLets =
        let acc = System.Collections.Generic.List<IRId>()
        iterIRExpr (fun e ->
            match e with
            | IRLet (id, _, _) -> acc.Add id
            | IRForRange (vid, _, _, _) -> acc.Add vid
            | IRMatch (_, cases) ->
                for c in cases do
                    for id in patternBoundIds c.Pattern do acc.Add id
            | _ -> ()) lam.Body
        acc |> Seq.distinct |> List.ofSeq
    let ownBinders = Set.ofList (ordinalParam.VarId :: bodyLets)
    let capturedOwn =
        let seen = System.Collections.Generic.HashSet<IRId>()
        let rec reach (x: IRExpr) =
            collectVarRefsIR x |> Set.exists (fun id ->
                match Map.tryFind id ps.FuncMap with
                | Some d when d.Id <> lam.Id && seen.Add d.Id ->
                    d.Captures |> List.exists (fun cap -> ownBinders.Contains cap.Id) || reach d.Body
                | _ -> false)
        reach lam.Body
    // G112 (round 4 wave 5 lane c): such a lambda is
    // now CLONED per element through the closure graph
    // (`rebindThroughClosures`, G93's machinery): the
    // element's binders are fresh, the ordinal is a
    // let of the literal k that the clones capture,
    // and the clones are registered beside the
    // specializations. Only a capturing callable that
    // ALSO captures the pack itself is still refused:
    // its clone would read the pack the specialization
    // no longer has.
    let capturesPack =
        let seen = System.Collections.Generic.HashSet<IRId>()
        let rec reach (x: IRExpr) =
            collectVarRefsIR x |> Set.exists (fun id ->
                match Map.tryFind id ps.FuncMap with
                | Some d when d.Id <> lam.Id && seen.Add d.Id ->
                    d.Captures |> List.exists (fun cap ->
                        Map.containsKey cap.Id ps.AliasToSlot || Map.containsKey cap.Id ps.AliasInfo
                        || ps.PolyIndices |> List.exists (fun pi -> ps.Func.Params[pi].VarId = cap.Id)
                        || (match cap.Type with IRTPoly _ -> true | _ -> false))
                    || reach d.Body
                | _ -> false)
        reach lam.Body
    if capturedOwn && capturesPack then
        raise (Blade.Diagnostics.BladeDiagnosticException (Blade.Diagnostics.Codes.backendRefusal Blade.Ast.noSpan (
            $"'{ps.Func.SourceName}': a pack former's kernel holds a lambda that captures both the kernel's own ordinal or one of its lets AND the pack itself; the former is unrolled into one copy of the kernel per pack element, and such a lambda cannot be copied with it (gaps G95, G112). Compute the value inline instead of through the nested lambda.")))
    // G206: the unrolled copies rewrite only the kernel's
    // own `args[k]`; any other dynamic pack subscript --
    // in the kernel through a local value, or in a lambda
    // it reaches -- would survive the specialization
    // G223: the kernel's own dynamic reads are judged on
    // the REWRITTEN per-element bodies below (after the
    // ordinal is a literal and a static index folded),
    // so a real tuple read by the ordinal (`t[k]`) and
    // `args[k + 0]` compile; only the reachable lambdas
    // are judged here
    if reachable |> List.exists (fun d -> psDynamicRead ps ordinalParam false d.Body) then psRefuseNested ps.Func ()
    let renameSites (fresh: Map<IRId, IRId>) (e: IRExpr) =
        match e with
        | IRForRange (vid, lo, hi, b) when fresh.ContainsKey vid -> IRForRange (fresh[vid], lo, hi, b)
        | IRMatch (s, cases) ->
            let rec renamePat (p: IRPattern) =
                match p with
                | IRPatVar id when fresh.ContainsKey id -> IRPatVar (fresh[id])
                | IRPatTuple ps -> IRPatTuple (ps |> List.map renamePat)
                | IRPatCons (h, t) -> IRPatCons (renamePat h, renamePat t)
                | IRPatVariant (a, b, Some q, c) -> IRPatVariant (a, b, Some (renamePat q), c)
                | IRPatStruct (sn, flds) -> IRPatStruct (sn, flds |> List.map (fun (f, q) -> (f, renamePat q)))
                | _ -> p
            IRMatch (s, cases |> List.map (fun c -> { c with Pattern = renamePat c.Pattern }))
        | _ -> e
    let elems =
        [ for k in 0 .. n - 1 ->
            let fresh = bodyLets |> List.map (fun id -> id, ps.Builder.FreshId()) |> Map.ofList
            for KeyValue (o, nn) in fresh do ps.FreshOut[nn] <- o
            if capturedOwn then
                let ordId = ps.Builder.FreshId()
                let renames =
                    Map.ofList (
                        (ordinalParam.VarId, (ordId, $"__v{ordId}"))
                        :: (fresh |> Map.toList |> List.map (fun (o, nn) -> (o, (nn, $"__v{nn}")))))
                let (body1, clones) =
                    // (the clones' freshened binders are
                    // recorded too: a `let mut` in a
                    // cloned lambda stays `let mut`, R12)
                    rebindThroughClosuresWith (fun nn o -> ps.FreshOut[nn] <- o) ps.Builder (fun id -> Map.tryFind id ps.FuncMap) renames lam.Body
                ps.ClonesOut.AddRange clones
                let body2 =
                    mapIRExpr (fun e ->
                        match e with
                        | IRVar (vid, _) when vid = ordId -> IRLit (IRLitInt (int64 k))
                        | _ -> renameSites fresh e) body1
                let ordCaptured =
                    clones |> List.exists (fun c -> c.Captures |> List.exists (fun cap -> cap.Id = ordId))
                let bound =
                    if ordCaptured then IRLet (ordId, IRLit (IRLitInt (int64 k)), body2) else body2
                mapIRExpr rewrite bound
            else
                let substituted =
                    mapIRExpr (fun e ->
                        match e with
                        | IRVar (vid, _) when vid = ordinalParam.VarId ->
                            IRLit (IRLitInt (int64 k))
                        | IRVar (vid, t) when fresh.ContainsKey vid -> IRVar (fresh[vid], t)
                        | IRLet (id, v, b) when fresh.ContainsKey id -> IRLet (fresh[id], v, b)
                        | IRForRange (vid, lo, hi, b) when fresh.ContainsKey vid -> IRForRange (fresh[vid], lo, hi, b)
                        | IRMatch (s, cases) ->
                            let rec renamePat (p: IRPattern) =
                                match p with
                                | IRPatVar id when fresh.ContainsKey id -> IRPatVar (fresh[id])
                                | IRPatTuple ps -> IRPatTuple (ps |> List.map renamePat)
                                | IRPatCons (h, t) -> IRPatCons (renamePat h, renamePat t)
                                | IRPatVariant (a, b, Some q, c) -> IRPatVariant (a, b, Some (renamePat q), c)
                                | IRPatStruct (n, flds) -> IRPatStruct (n, flds |> List.map (fun (f, q) -> (f, renamePat q)))
                                | _ -> p
                            IRMatch (s, cases |> List.map (fun c -> { c with Pattern = renamePat c.Pattern }))
                        | _ -> e) lam.Body
                mapIRExpr rewrite substituted ]
    // THE INVARIANT (G223, Codex design review): no
    // rewritten copy may still name the pack -- a
    // dynamic subscript the fold could not resolve, a
    // local alias or tuple holding it, a literal read
    // through such an alias; each would be a dangling
    // VarId at validation
    if elems |> List.exists (fun el ->
           let known = psAliasesIn packIds el
           not (Set.isEmpty (Set.intersect (collectVarRefsIR el) packIds))
           || psReadsPack known el) then
        psRefuseKernelIndirect ps.Func ()
    Some (IRArrayLit (elems, arrTy))
// Pack-former unrolling pass (poly-specialization only).
//
// Recognizes a let-bound former whose iteration source is a single
// virtual range and whose kernel (a lifted lambda) reads THIS
// function's pack via a dynamic `IRPolyIndex` (`args[k]`). Two
// things block ordinary codegen once arity is known: (1) the kernel
// keeps the dynamic subscript `args[k]`, invalid once the pack is
// split into scalar params; (2) the range extent is an opaque
// `IRParam` placeholder (not `IRArity`), so codegen emits an
// undeclared `__range0.extents[0]`. Since the pack size is exactly
// the slot arity, unroll the former into an n-element ARRAY LITERAL:
// element k = the kernel body with its ordinal param substituted to
// `Lit k`, re-run through `rewrite` so `IRPolyIndex(pack, Lit k)`
// becomes the k-th monomorphized param.
//
// Tightly scoped: fires ONLY when the kernel lambda body references a
// pack slot of this function (`aliasToSlot` membership test); every
// other former is left byte-for-byte untouched.
let private psTryUnrollFormer (ps: PackSpec) (rewrite: IRExpr -> IRExpr) (expr: IRExpr) (info: ApplyInfo) : IRExpr option =
    // The virtual source must be a single range with no real data
    // arrays threaded in (a pure ordinal iteration).
    let pureRange =
        match info.Arrays with
        | [IRRange _] -> true
        | _ -> false
    match info.Kernel with
    | IRVar (lamId, _) when pureRange && Map.containsKey lamId ps.FuncMap ->
        let lam = ps.FuncMap[lamId]
        match lam.Params with
        | [ordinalParam] ->
            // Which pack slot (if any) does the lambda body read?
            let mutable packSlot = None
            iterIRExpr (fun e ->
                match e with
                | IRPolyIndex (IRVar (pid, _), _) when Map.containsKey pid ps.AliasToSlot ->
                    packSlot <- Some (ps.AliasToSlot[pid])
                | _ -> ()) lam.Body
            let packIds = psFormerPackIds ps
            let letCallables = psFormerLetCallables ps expr lam
            let callableOf (id: IRId) = psCallableOfSeen ps letCallables Set.empty id
            let letValues = psFormerLetValues ps expr lam
            let reachable = psFormerReachable callableOf letValues lam
            if psPassesIn callableOf (psAliasesIn packIds lam.Body) lam.Body
               || (reachable |> List.exists (fun d -> psPassesIn callableOf (psAliasesIn packIds d.Body) d.Body)) then
                raise (Blade.Diagnostics.BladeDiagnosticException (Blade.Diagnostics.Codes.backendRefusal Blade.Ast.noSpan (
                    $"'{ps.Func.SourceName}': a pack former's kernel passes the pack (or a tuple holding it) to a nested lambda as an argument; the specialization splits the pack into scalar parameters, so the lambda would be handed a pack it no longer has (gap G206). Compute the value inline instead of through the nested lambda.")))
            if packSlot.IsNone then
                if psFormerHidden callableOf lam packIds lam.Body || (reachable |> List.exists (fun d -> psDynamicRead ps ordinalParam false d.Body)) then psRefuseNested ps.Func ()
                if psDynamicRead ps ordinalParam false lam.Body then psRefuseKernelIndirect ps.Func ()
                // G223: a ROLLED kernel naming the pack as a value
                // (an argument of a named function, `pick(args,
                // k)`) kept a pack the specialization no longer
                // has (BL6001, a dangling VarId); unrolling it
                // would need the range proved to be THIS pack's
                // index, which an opaque extent cannot show
                // (Codex diff review round 3) -- refused
                if not (Set.isEmpty (Set.intersect (collectVarRefsIR lam.Body) packIds)) then
                    raise (Blade.Diagnostics.BladeDiagnosticException (Blade.Diagnostics.Codes.backendRefusal Blade.Ast.noSpan (
                        $"'{ps.Func.SourceName}': a pack former's kernel names the pack as a value (an argument of a named function) without reading it by the ordinal; the former is unrolled per pack element only when the kernel reads `args[k]`, so the kernel would keep a pack the specialization no longer has (gap G223). Read the element in the kernel (`args[k]`) and pass it instead.")))
            match packSlot with
            | Some slotIdx -> psUnrollFormerCopies ps rewrite info lam ordinalParam packIds reachable slotIdx
            | None -> None
        | _ -> None
    | _ -> None
// G206 (Codex review round 2): a pure-range former that is NOT
// let-bound (`reduce(method_for(range<..>) <@> lambda(k) -> ..,
// (+))`) is never unrolled, so a kernel that touches the pack --
// reads it, or reaches a lambda with a dynamic pack subscript --
// kept a pack the specialization no longer has (g++ rejected it).
// Refused by name: bind the former with `let`.
let private psRefuseInlineFormers (ps: PackSpec) (expr: IRExpr) =
    (let letBound = System.Collections.Generic.HashSet<obj>(HashIdentity.Reference)
     iterIRExpr (fun e ->
        match e with
        | IRLet (_, IRCompute (IRApplyCombinator info), _)
        | IRLet (_, IRApplyCombinator info, _) -> letBound.Add (Blade.Nullness.boxed info) |> ignore
        | _ -> ()) expr
     let packIdsAll =
        Set.union
            (ps.AliasToSlot |> Map.toSeq |> Seq.map fst |> Set.ofSeq)
            (ps.PolyIndices |> List.map (fun pi -> ps.Func.Params[pi].VarId) |> Set.ofList)
     iterIRExpr (fun e ->
        match e with
        | IRApplyCombinator info when not (letBound.Contains (Blade.Nullness.boxed info)) ->
            (match info.Arrays, info.Kernel with
             | [ IRRange _ ], IRVar (lamId, _) when Map.containsKey lamId ps.FuncMap ->
                 let lam = ps.FuncMap[lamId]
                 // every value the kernel depends on: a lifted lambda
                 // body, a local let initializer, a match binder's
                 // scrutinee -- transitively (Codex review round 3)
                 let deps = System.Collections.Generic.Dictionary<IRId, IRExpr>()
                 let note (b: IRExpr) =
                     iterIRExpr (fun y ->
                         match y with
                         | IRLet (id, v, _) -> deps[id] <- v
                         | IRMatch (scr, cases) ->
                             for c in cases do
                                 for id in patternBoundIds c.Pattern do deps[id] <- scr
                         | _ -> ()) b
                 note expr
                 for KeyValue (_, d) in ps.FuncMap do
                     if d.Name.StartsWith "__lambda" then note d.Body
                 let seen = System.Collections.Generic.HashSet<IRId>()
                 // the pack as a VALUE (a pack id, or a tuple with
                 // such a member): what a local value may not hold
                 // WALKER: spine -- admits a pack id or a tuple holding one as a local value; default false, safe because psRefuseInlineFormers' touches still sees dynamic reads/arity in the value, and a missed holder ends at the BL6001 dangling-VarId refusal
                 let rec isPack (v: IRExpr) =
                     match v with
                     | IRVar (id, _) -> packIdsAll.Contains id
                     | IRTuple es -> es |> List.exists isPack
                     | _ -> false
                 // `body`: a kernel or lambda body, which may not name
                 // the pack at all (it would keep a capture of it); a
                 // local value initializer outside the kernel may read
                 // the pack at a literal index (`let first = args[0]`)
                 let rec touches (body: bool) (x: IRExpr) =
                     let mutable dyn = false
                     iterIRExpr (fun y ->
                         match y with
                         | IRPolyIndex (_, IRLit _) -> ()
                         | IRPolyIndex _ -> dyn <- true
                         // `arity(args)` names the pack too
                         | IRArity (None, _) -> dyn <- true
                         | _ -> ()) x
                     dyn
                     || (if body then not (Set.isEmpty (Set.intersect (collectVarRefsIR x) packIdsAll)) else isPack x)
                     || collectVarRefsIR x |> Set.exists (fun id ->
                         if not (seen.Add id) then false
                         else
                             match Map.tryFind id ps.FuncMap with
                             | Some d when d.Name.StartsWith "__lambda" -> touches true d.Body
                             | Some _ -> false
                             | None ->
                                 match deps.TryGetValue id with
                                 | true, v -> touches false v
                                 | _ -> false)
                 if touches true lam.Body then
                     raise (Blade.Diagnostics.BladeDiagnosticException (Blade.Diagnostics.Codes.backendRefusal Blade.Ast.noSpan (
                         $"'{ps.Func.SourceName}': a pack former used INLINE (not bound by `let`) whose kernel reads the pack is never unrolled per pack element, so its kernel would keep a pack the specialization no longer has (gap G206). Bind the former with `let` first.")))
             | _ -> ())
        | _ -> ()) expr)
let private psUnrollPackFormers (ps: PackSpec) (rewrite: IRExpr -> IRExpr) expr =
    psRefuseInlineFormers ps expr
    mapIRExpr (fun e ->
        match e with
        | IRLet (id, IRCompute (IRApplyCombinator info), rest) ->
            (match psTryUnrollFormer ps rewrite expr info with
             | Some arrLit -> IRLet (id, arrLit, rest)
             | None -> e)
        | IRLet (id, IRApplyCombinator info, rest) ->
            (match psTryUnrollFormer ps rewrite expr info with
             | Some arrLit -> IRLet (id, arrLit, rest)
             | None -> e)
        | _ -> e) expr
// G223 (round 4 wave 8 lane d): a DYNAMIC subscript of the pack whose
// index this specialization cannot resolve to a literal (`function
// pick(p: Poly<Float64>, j: Int64) = p[j]`) was left as-is over a pack
// parameter the specialization replaced by scalar parameters -- a
// dangling VarId at IR validation (BL6001), at top level and through
// a former alike. Refused at lowering (fail closed); a select chain
// over a homogeneous pack is the staged alternative (gap G223).
let private psRefuseDynamicSubscripts (ps: PackSpec) (newBody: IRExpr) =
    (let pids =
        Set.union
            (ps.AliasInfo |> Map.toSeq |> Seq.map fst |> Set.ofSeq)
            (ps.PolyIndices |> List.map (fun pi -> ps.Func.Params[pi].VarId) |> Set.ofList)
     iterIRExpr (fun e ->
        match e with
        | IRPolyIndex (b, idx) when (match idx with IRLit _ -> false | _ -> true)
                                   && not (Set.isEmpty (Set.intersect (collectVarRefsIR b) pids)) ->
            raise (Blade.Diagnostics.BladeDiagnosticException (Blade.Diagnostics.Codes.backendRefusal Blade.Ast.noSpan (
                $"'{ps.Func.SourceName}': a pack is subscripted by an index that is not known in this specialization (a pack read `p[j]` with a run-time `j`); a pack is specialized into scalar parameters, so only a literal or a former ordinal can select an element (gap G223). Index the pack with a literal, or iterate it with a pack former.")))
        | _ -> ()) newBody)
// Arity-dependent return rank: when arity reduction collapses this
// specialization's body to a SCALAR (an empty-pack base arm, e.g.
// `| 0 -> zero`), the specialization genuinely returns T^0, not the
// declared array shape, and the enclosing op broadcasts it. We only
// ever narrow a declared array to the body's scalar, never widen.
// WALKER: spine -- follows the let chain to a scalar tail (carried, or a scalar-proved cast); default None = "not a scalar base", safe because specializeFunction then keeps the declared return type (narrow only, never widen)
let rec private psFinalScalarType e =
    match e with
    | IRLet (_, _, body) -> psFinalScalarType body
    | CarriedType (IRTScalar _ as ty) -> Some ty
    // An explicit identity cast carries no type on its IR node.
    // Recognize it only when its operand proves the cast scalar;
    // an element cast of an array must keep the array's shape.
    | IRUnaryOp (IRCast _, _) ->
        match exprTypeIfKnown e with
        | Some (IRTScalar _ as ty) -> Some ty
        | _ -> None
    | _ -> None
// Commutativity group expansion: each original index maps to a
// (newStart, span) in the expanded list. For a Poly slot, span =
// that slot's arity; for a free param, span = 1.
let private psOrigToNew (func: IRFuncDef) (polyIndices: int list) (polySet: Set<int>) (aritiesArr: int[]) =
    let mutable acc = []
    let mutable cur = 0
    for i in 0 .. func.Params.Length - 1 do
        let span =
            if Set.contains i polySet then
                // Look up this slot's arity. polyIndices is in order,
                // so its position in the list is the slot index.
                let slotIdx = polyIndices |> List.findIndex (fun x -> x = i)
                aritiesArr[slotIdx]
            else 1
        acc <- (i, (cur, span)) :: acc
        cur <- cur + span
    acc |> List.rev |> Map.ofList
// Specializing arity groups means rewriting group indices to
// account for expanded parameters: a pack slot of span k becomes the
// k consecutive expanded positions, everything else maps 1:1.
let private psExpandGroups (origToNew: Map<int, int * int>) (groups: int list list) =
    groups |> List.map (fun group ->
        group |> List.collect (fun idx ->
            match Map.tryFind idx origToNew with
            | Some (start, span) ->
                if span = 1 then [start]
                else List.init span (fun i -> start + i)
            | None -> [idx]))

/// `clonesOut` collects the callables a pack former's unroll CLONED per
/// element (gap G112: a nested lambda capturing the kernel's ordinal or one of
/// its binders, `rebindThroughClosures`); the caller registers them beside
/// the specializations. `freshOut` records every binder the unroll FRESHENED
/// (fresh id -> original id), so the caller can carry the module's per-binder
/// declarations onto the copies (IRModule.LetMutBinders: a `let mut` copied
/// per element is still declared `let mut`; deep review D9).
let specializeFunction (func: IRFuncDef) (arities: int list) (funcMap: Map<IRId, IRFuncDef>) (builder: IRBuilder)
                       (clonesOut: System.Collections.Generic.List<IRFuncDef>)
                       (freshOut: System.Collections.Generic.Dictionary<IRId, IRId>) : IRFuncDef =
    let polyIndices = findPolyParamIndices func
    if List.isEmpty polyIndices then func  // Not actually poly -- shouldn't happen
    elif List.length arities <> List.length polyIndices then func  // arity-count mismatch
    else
        // Per-slot info: original param, base type, the N_slot new params
        // (where N_slot is that slot's arity).
        let slotInfo =
            List.zip polyIndices arities
            |> List.map (fun (pidx, slotArity) ->
                let polyParam = func.Params[pidx]
                let baseType =
                    match polyParam.Type with
                    | IRTPoly (bt, _) -> bt
                    | _ -> IRTScalar ETFloat64
                let newParams =
                    List.init slotArity (fun i ->
                        { Name = $"{polyParam.Name}_{i}"
                          Type = baseType
                          Index = 0  // recomputed below
                          VarId = builder.FreshId()
                          Stated = polyParam.Stated } : IRParam)
                (pidx, polyParam, baseType, newParams))

        // Expand param list: walk original, replace each Poly slot with its
        // (slot-specific number of) new params. Reindex flat.
        let polySet = polyIndices |> Set.ofList
        let slotByIdx = slotInfo |> List.map (fun (i, _, _, np) -> (i, np)) |> Map.ofList
        let expandedParams =
            func.Params
            |> List.mapi (fun i p ->
                if Set.contains i polySet then slotByIdx[i]
                else [p])
            |> List.concat
            |> List.mapi (fun newIdx p -> { p with Index = newIdx })

        // Per-slot data indexed by slot, used during body rewrite.
        let newParamsBySlot =
            slotInfo |> List.map (fun (_, _, _, np) -> np) |> List.toArray
        let baseTypeBySlot =
            slotInfo |> List.map (fun (_, _, bt, _) -> bt) |> List.toArray
        let aritiesArr = arities |> List.toArray

        // Alias map (psPackAliasInfo): VarId -> (slotIdx, offset), for each pack-slot param plus
        // every let-alias and cons-destructuring tail view built from it.
        let aliasInfo : Map<IRId, int * int> = psPackAliasInfo slotInfo func.Body
        // Slot-only view, for the pack-former unroller's membership test.
        let aliasToSlot = aliasInfo |> Map.map (fun _ (slot, _) -> slot)

        // Map param name -> slot index, for the IRArity intrinsic. `arity(xs)`
        // resolves to slot 0's arity; `arity(ys)` to slot 1's, etc.
        let paramNameToSlot =
            slotInfo
            |> List.mapi (fun slotIdx (_, p, _, _) -> (p.Name, slotIdx))
            |> Map.ofList

        let ps : PackSpec =
            { Func = func; FuncMap = funcMap; Builder = builder; PolyIndices = polyIndices; Arities = aritiesArr
              NewParamsBySlot = newParamsBySlot; BaseTypeBySlot = baseTypeBySlot; AliasInfo = aliasInfo
              AliasToSlot = aliasToSlot; ParamNameToSlot = paramNameToSlot; ClonesOut = clonesOut; FreshOut = freshOut }
        // Rewrite body (psRewrite): resolve IRPolyIndex reads to the expanded param,
        // IRArity to a literal, and spread any pack-view argument at a call site.
        let rewrite e = psRewrite ps e
        // (a length too: `0..arity(xs) - 1` is a literal length here, and the lengths
        // read off it, a map's over the range, have to be the same literal)
        let settleLength (x: IRExpr) =
            match x, psConstInt x with
            | IRLit _, _ -> x
            | _, Some n when n >= 0L -> IRLit (IRLitInt n)
            | _ -> x
        let newBody =
            Blade.IRLift.mapWithTypeChannel rewrite func.Body
            |> mapIRExpr (Blade.IRLift.mapNodeExtentExprs settleLength)

        // Static match reduction: after `rewrite` turns `arity(A)` into a
        // literal, `match arity(A) with | k -> .. | _ -> ..` picks its one
        // live arm at compile time. Essential for recursion termination: the
        // base arm must be selected (and the recursive arm, which
        // destructures the pack and calls f(tail), discarded) at the base
        // arity, or specialization would shrink past 0 and destructure an
        // empty pack. Shares `foldConstIntMatch` with the pipeline-level
        // pass, so the arm-selection semantics cannot drift between the two.
        let newBody = foldConstMatchesExpr newBody

        // Drop the now-dead pack-alias let bindings (psDropAliasLets).
        let newBody = psDropAliasLets aliasInfo newBody

        // A LIVE read of a pack element past the pack's end is refused (psRefusePastEndRead).
        psRefusePastEndRead ps newBody

        // Second pass: unroll IRForRange with literal bounds (psUnrollForRanges).
        let newBody = psUnrollForRanges ps rewrite newBody

        // Pack-former unrolling pass (psUnrollPackFormers).
        let newBody = psUnrollPackFormers ps rewrite newBody
        // A DYNAMIC subscript of the pack this specialization cannot resolve is refused
        // (psRefuseDynamicSubscripts).
        psRefuseDynamicSubscripts ps newBody

        let declaredRetType =
            match func.RetType with
            | IRTPoly (bt, _) -> bt
            | other -> other
        // Arity-dependent return rank (psFinalScalarType).
        let newRetType =
            match psFinalScalarType newBody with
            | Some sTy -> sTy               // arity-collapsed scalar base (see above)
            | None -> Blade.IRLift.mapTypeExtentExprs (Blade.IRLift.mapWithTypeChannel rewrite >> settleLength) declaredRetType
        // AN ARITY-DECIDED RESULT (D4): an undeclared return TypeCheck left
        // open because its rank is the instance's (`head [*] outer(tail)`:
        // rank 1 at arity 1, rank 2 at arity 2 -- inferMatch, the outer-op
        // rule). It is ONE variable in the generic body, shared by the
        // function's result and its own recursive call; each instance gets
        // its own copy, so the instance's result and the result of the
        // smaller instance it calls are learned apart (IRMono's HM learning,
        // learnFromInnerCalls). A variable a parameter mentions is the
        // instance's by substitution already, and keeps its name.
        let newBody, newRetType =
            let paramIds =
                expandedParams |> List.fold (fun s p -> Set.union s (collectInferIds p.Type)) Set.empty
            match IR.stripUnits newRetType with
            | IRTInfer x when not (paramIds.Contains x) ->
                let link = Map.ofList [ (x, builder.FreshInferType()) ]
                substTypeInIRExpr link newBody, substTypeInIRType link newRetType
            | _ -> newBody, newRetType

        // Commutativity group expansion (psOrigToNew, psExpandGroups).
        let origToNew = psOrigToNew func polyIndices polySet aritiesArr
        let expandGroups (groups: int list list) = psExpandGroups origToNew groups
        // Expand whatever groups the source carried, independent of
        // IsCommutative: the declared-anticomm spelling means the flag and a
        // non-empty group list are not always set together -- an antisym
        // kernel has groups but is NOT commutative -- so the expansion keys
        // off the lists themselves and the flag is carried through untouched.
        let newIsComm = func.IsCommutative
        let newCommGroups = expandGroups func.CommGroups
        let newAntisymGroups = expandGroups func.AntisymGroups

        // Mangled name encodes every slot's arity, so different shapes get
        // distinct specializations. `pairSum_arity_2_3` for arities [2; 3].
        let arityTag = arities |> List.map string |> String.concat "_"

        { Id = builder.FreshId()
          Name = $"{func.Name}_arity_{arityTag}"
          // The same declaration at a concrete arity: it prints as written.
          SourceName = func.SourceName
          Params = expandedParams
          RetType = newRetType
          Body = newBody
          IsStatic = func.IsStatic
          IsCommutative = newIsComm
          CommGroups = newCommGroups
          AntisymGroups = newAntisymGroups
          // Judged on the declared body, not this arity's: not carried.
          FoldAssoc = FoldAssocUnjudged
          Parallelism = func.Parallelism
          IsOmpParallel = func.IsOmpParallel
          IsCudaKernel = func.IsCudaKernel
          CudaBlockSize = func.CudaBlockSize
          IsMpiParallel = func.IsMpiParallel
          IsArityPoly = false
          ArityParam = None
          // The reproducibility demand survives specialization: the clone is
          // the same declared function at a concrete arity.
          IsRepro = func.IsRepro
          NativeBody = func.NativeBody
          // So does the effect summary: specialization changes arity, not
          // what the body does.
          Effects = func.Effects
          HoistFrame = func.HoistFrame
          // Specialized clones inherit the original's captures verbatim;
          // arity specialization doesn't introduce new free vars.
          Captures = func.Captures
          // Sign parities are per-PARAMETER: a pack slot expanding to k
          // positions replicates its origin's parity across them. Vacuous
          // today (only apply-seam kernel lambdas carry a summary, and
          // those are fixed-arity) but kept honest for a future producer.
          SignParities =
            (if List.isEmpty func.SignParities then []
             else
                func.SignParities
                |> List.mapi (fun idx p ->
                    match Map.tryFind idx origToNew with
                    | Some (_, span) -> List.replicate span p
                    | None -> [p])
                |> List.concat) }

// Inline-Form Lifting Pass
//
// Some IR forms (IRMask, IRSort, IRIntersect, IRUnion, IRGroupBy, IRGroupKeys)
// require a *named binding*: codegen for the form emits multi-statement
// setup (size computation, allocation, fill loop), so inline use as a
// sub-expression (`reduce(mask(g, pred), op)`) would need every consumer
// (IRExtent, IRIndex, IRApp, ...) to inline-emit that setup itself.
//
// Rather than bespoke inline-materialization per consumer, this pass
// normalizes the IR: any inline-form occurrence in a non-let-RHS position
// is rewritten to a fresh `IRLet(tmp, form, parent(IRVar(tmp, ty)))`, so
// codegen only ever sees the canonical `let tmp = mask(...)` pattern.
//
// Blessed positions (no rewrite): the value side of an IRLet, and the
// Arrays list of IRMethodFor/IRApplyCombinator (auto-materialized at
// codegen). Everywhere else the rewrite fires.


/// Monomorphize all arity-polymorphic functions in an IR module.
/// Collects call sites, generates specialized versions, rewrites calls.
/// Returns the module and, for each function it synthesized, the pack function it is an instance of.
let private specializePacks (modul: IRModule) (builder: IRBuilder) : IRModule * Map<IRId, IRId> =
    // 1. Identify poly functions
    let polyFuncs =
        modul.Functions |> List.filter _.IsArityPoly
    if polyFuncs.IsEmpty then modul, Map.empty  // Nothing to do
    else
    let polyFuncIds = polyFuncs |> List.map _.Id |> Set.ofList
    let polyFuncMap = polyFuncs |> List.map (fun f -> (f.Id, f)) |> Map.ofList

    // 2. Collect call sites from the original module. Seed ONLY from concrete
    //    entry points -- NON-poly functions and top-level bindings. A poly
    //    function's own body reaches other poly functions (and itself) with the
    //    still-symbolic pack/tail as the argument (`f(rest)`, `comoment_prod(a)`),
    //    which computePolyArity would mis-read as an arity-1 call and mint a
    //    bogus spec. Those calls become CONCRETE -- the tail/pack spread into
    //    real per-element args -- only once the enclosing function is specialized,
    //    at which point the spec-body scan below (step 3) picks up the real
    //    arity. (A `| 2`-base recursion seeded from a poly call site would
    //    otherwise cascade into an invalid arity-0 spec.)
    let callSitesFromFuncs =
        modul.Functions
        |> List.filter (fun f -> not f.IsArityPoly)
        |> List.collect (fun f -> collectPolyCallSites polyFuncMap f.Body)
    let callSitesFromBindings =
        modul.Bindings |> List.collect (fun b -> collectPolyCallSites polyFuncMap b.Value)

    // 3. Generate specialized functions to a fixpoint. Specializing a
    //    function can introduce NEW call sites: a recursion over a shrinking
    //    pack (`f(tail)`) is rewritten into an arity-(n-1) call, so
    //    specializing f_arity_n demands f_arity_(n-1), down to the base arm
    //    `match arity` statically selects. The worklist scans each fresh
    //    spec's body and enqueues what it finds until nothing new appears.
    let funcMap = modul.Functions |> List.map (fun f -> (f.Id, f)) |> Map.ofList
    let mutable specMap : Map<IRId * int list, IRFuncDef> = Map.empty
    let packClones = System.Collections.Generic.List<IRFuncDef>()
    let mutable originOf : Map<IRId, IRId> = Map.empty
    let freshOrigins = System.Collections.Generic.Dictionary<IRId, IRId>()
    let queue = System.Collections.Generic.Queue<IRId * int list>()
    for site in (callSitesFromFuncs @ callSitesFromBindings) |> List.distinct do
        queue.Enqueue site
    let mutable guard = 0
    let MAX_SPECS = 100000  // runaway backstop; real recursion depth = max pack arity
    while queue.Count > 0 && guard < MAX_SPECS do
        guard <- guard + 1
        let (funcId, arity) = queue.Dequeue()
        if not (Map.containsKey (funcId, arity) specMap) then
            let origFunc = polyFuncMap[funcId]
            let clones0 = packClones.Count
            let spec = specializeFunction origFunc arity funcMap builder packClones freshOrigins
            originOf <- originOf.Add (spec.Id, funcId)
            for c in clones0 .. packClones.Count - 1 do originOf <- originOf.Add (packClones[c].Id, funcId)
            specMap <- Map.add (funcId, arity) spec specMap
            for site in collectPolyCallSites polyFuncMap spec.Body do
                if not (Map.containsKey site specMap) then queue.Enqueue site
    let specializations = specMap |> Map.toList

    // 4. Build rewrite function for call sites. The arity comes from
    //    computePolyArity (shape-aware: variadic vs tuple-as-pack), and the
    //    args are flattened at the Poly slot so they line up with the
    //    specialization's expanded param list.
    //    A call OUTSIDE the specializations whose instance result is still
    //    open (an arity-decided return, see specializeFunction) keeps the
    //    caller's own result variable: HM monomorphization binds it per call
    //    (specSide) once the instance's result is learned. Inside a
    //    specialization the call names the CALLEE instance's variable, which
    //    is what that learning reads.
    // A generic pack's literal-only scalar base has no parameters left
    // at arity zero, so HM cannot specialize its width from arguments.
    // Keep that expression inside the recursive caller until its element
    // width is known. Fixed values, casts, calls and captures are barriers.
    // WALKER: whitelist -- admits literal-only scalar trees; default false = "not literal-only", safe because rewriteCallSiteWith then keeps the call to the spec instead of inlining its body
    let rec literalOnlyBase e =
        match e with
        | IRLit (IRLitInt _ | IRLitFloat _) -> true
        | IRUnaryOp ((IRNeg | IRMath _), x) -> literalOnlyBase x
        | IRBinOp (IRElementwise, (IRAdd | IRSub | IRMul | IRDiv | IRMod | IRCaret | IRMath2 _), l, r, _) ->
            literalOnlyBase l && literalOnlyBase r
        | _ -> false
    let rewriteCallSiteWith (keepOpenCallerType: bool) e =
        match e with
        | CallOfNamed (funcId, fty, args, origRetTy) when polyFuncIds.Contains funcId ->
            let func = polyFuncMap[funcId]
            match computePolyArity func args with
            | Some arity ->
                match Map.tryFind (funcId, arity) specMap with
                | Some spec ->
                    let flatArgs = flattenAtPolyPosition func args
                    let retTy =
                        if keepOpenCallerType && not (Set.isEmpty (collectInferIds spec.RetType)) then origRetTy
                        else spec.RetType
                    let genericElement =
                        match func.RetType with
                        | ArrayElem a -> not (Set.isEmpty (collectInferIds a.ElemType))
                        | _ -> false
                    if not keepOpenCallerType && genericElement && flatArgs.IsEmpty
                       && spec.Params.IsEmpty && spec.Captures.IsEmpty && literalOnlyBase spec.Body then
                        spec.Body
                    else withAppParts e (IRVar (spec.Id, fty), flatArgs, retTy)
                | None -> e
            | None -> e
        | _ -> e
    let rewriteCallSite e = rewriteCallSiteWith true e

    // 5. Rewrite all expressions in module
    let newFunctions =
        modul.Functions
        |> List.filter (fun f -> not f.IsArityPoly)  // Remove original poly funcs
        |> List.map (fun f -> { f with Body = Blade.IRLift.mapWithTypeChannel rewriteCallSite f.Body })
    let newBindings =
        modul.Bindings
        |> List.map (fun b -> { b with Value = Blade.IRLift.mapWithTypeChannel rewriteCallSite b.Value })
    // Spec bodies carry the recursive/other poly calls (as arity-(n-1) variadic
    // applications of the ORIGINAL poly id); rewrite those to the concrete specs
    // too, or the recursion would reference a poly function that no longer exists.
    let specFuncs =
        (specializations |> List.map snd)
        // G112: the per-element clones of a pack former's capturing lambdas.
        @ List.ofSeq packClones
        |> List.map (fun spec ->
            { spec with Body = Blade.IRLift.mapWithTypeChannel (rewriteCallSiteWith false) spec.Body })

    // Prune lifted kernel lambdas that captured a poly PACK and are now dead.
    // The pack-former unroller inlines such a lambda's body into the
    // specialized caller, leaving the original lambda unreferenced and
    // un-codegen-able (its body still subscripts a Poly-typed pack that no
    // longer exists as a scalar). Drop it once unreferenced. The gate is
    // narrow (synthesized "__lambda_" name, Poly-typed capture, unreferenced)
    // so no live function is ever removed.
    // The pack elements' variables a settled base type names (packHeadLinks),
    // over the whole module: a lifted kernel built over `head` (`head -
    // mean(head)`'s broadcast) carries them too. Every instance of one
    // function reads the same base type, so the answers agree; a variable
    // two answers disagree on is left alone.
    let headLink =
        specializations
        |> List.collect (fun (_, s) -> packHeadLinks s |> Map.toList)
        |> List.groupBy fst
        |> List.choose (fun (k, vs) ->
            match vs |> List.map snd |> List.distinct with
            | [ v ] -> Some (k, v)
            | _ -> None)
        |> Map.ofList
    let linkFunc (f: IRFuncDef) =
        if headLink.IsEmpty then f
        else
            { f with Body = substTypeInIRExpr headLink f.Body
                     RetType = substTypeInIRType headLink f.RetType
                     Params = f.Params |> List.map (fun p -> { p with Type = substTypeInIRType headLink p.Type })
                     Captures = f.Captures |> List.map (fun c -> { c with Type = substTypeInIRType headLink c.Type }) }
    let newFunctions = newFunctions |> List.map linkFunc
    let specFuncs = specFuncs |> List.map linkFunc
    let newBindings =
        if headLink.IsEmpty then newBindings
        else newBindings |> List.map (fun b -> { b with Type = substTypeInIRType headLink b.Type
                                                        Value = substTypeInIRExpr headLink b.Value })
    // ARITY-DECIDED RESULTS OF A SETTLED PACK (D4): an instance whose
    // parameters are already concrete is no HM function, so nothing else
    // learns its open result. Learn each from its body here, smallest arity
    // first (a larger instance reads the smaller one's result), then bind the
    // callers' own result variables per binding / function.
    let specFuncs, newFunctions, newBindings =
        let decided =
            specFuncs |> List.filter (fun s ->
                not (hasTypeVarsInParams s) && not (Set.isEmpty (collectInferIds s.RetType)))
        if decided.IsEmpty then specFuncs, newFunctions, newBindings
        else
            let mutable cm = (newFunctions @ specFuncs) |> List.map (fun f -> (f.Id, f)) |> Map.ofList
            let learnedById =
                decided
                |> List.sortBy (_.Params.Length)
                |> List.map (fun s ->
                    let s = cm[s.Id]
                    let b = learnFromInnerCalls Map.empty s cm Map.empty
                    let s' = { s with Body = substTypeInIRExpr b s.Body; RetType = substTypeInIRType b s.RetType }
                    cm <- Map.add s.Id s' cm
                    (s.Id, s'))
                |> Map.ofList
            let callerBindings (e: IRExpr) =
                let mutable acc : Map<int, IRType> = Map.empty
                iterIRExpr (fun n ->
                    match n with
                    | CallOfNamed (sid, fty, _, retTy) when learnedById.ContainsKey sid ->
                        let spec = learnedById[sid]
                        arityResultClash Blade.Ast.noSpan (decided |> List.find (fun d -> d.Id = sid)) spec retTy
                        // ...and the head's arrow, which still names the
                        // declaration's result.
                        let headRet = match fty with FuncElem (_, r) -> [ r ] | _ -> []
                        for t in retTy :: headRet do
                            unifyParamWithArg t spec.RetType Map.empty
                            |> Map.iter (fun k v -> if not (acc.ContainsKey k) then acc <- Map.add k v acc)
                    | _ -> ()) e
                acc
            let relink (f: IRFuncDef) =
                let f = match Map.tryFind f.Id learnedById with Some s -> s | None -> f
                let b = callerBindings f.Body
                if b.IsEmpty then f
                else { f with Body = substTypeInIRExpr b f.Body; RetType = substTypeInIRType b f.RetType }
            (specFuncs |> List.map relink),
            (newFunctions |> List.map relink),
            (newBindings |> List.map (fun bd ->
                let b = callerBindings bd.Value
                if b.IsEmpty then bd
                else { bd with Type = substTypeInIRType b bd.Type; Value = substTypeInIRExpr b bd.Value }))
    let allFuncs =
        let instanceById = specFuncs |> List.map (fun s -> (s.Id, s)) |> Map.ofList
        newFunctions @ specFuncs |> List.map (withInstanceCaptures instanceById (fun _ c -> polyFuncIds.Contains c.Id))
    let referencedIds =
        (allFuncs |> List.map _.Body)
        @ (newBindings |> List.map _.Value)
        |> List.map collectVarRefsIR
        |> Set.unionMany
    let capturesPolyPack (f: IRFuncDef) =
        f.Captures |> List.exists (fun c ->
            match c.Type with IRTPoly _ -> true | _ -> false)
    let prunedFuncs =
        allFuncs |> List.filter (fun f ->
            not (f.Name.StartsWith("__lambda_")
                 && capturesPolyPack f
                 && not (Set.contains f.Id referencedIds)))

    // a `let mut` binder freshened per unrolled element stays `let mut`
    // (followed through repeated freshening: an unrolled copy of a copy)
    let rec origin (id: IRId) (fuel: int) =
        match freshOrigins.TryGetValue id with
        | true, o when fuel > 0 -> origin o (fuel - 1)
        | _ -> id
    let letMut =
        freshOrigins.Keys |> Seq.fold (fun (acc: Set<IRId>) nn ->
            if modul.LetMutBinders.Contains (origin nn 64) then acc.Add nn else acc) modul.LetMutBinders
    { modul with
        Functions = prunedFuncs
        Bindings = newBindings
        LetMutBinders = letMut }, originOf

/// Expand every parameter pack to the arity each call gives it, over the whole
/// program: `import Lib` and `Lib.pk(1.0, 2.0)` ask for the instance in another
/// module than the declaration's.
let monomorphizePacksModules (modules: IRModule list) (builder: IRBuilder) : IRModule list =
    if not (modules |> List.exists (fun m -> m.Functions |> List.exists _.IsArityPoly)) then modules
    else
    match eliminateAliasesOf _.IsArityPoly true modules with
    | [ single ] -> [ fst (specializePacks single builder) ]
    | modules ->
        let out, originOf = specializePacks (mergedModules modules) builder
        splitModules modules originOf out
        |> List.map (fun m -> { m with LetMutBinders = out.LetMutBinders })

// Shape monomorphization (docs/plan-cpp-perf-exploitation.md)
//
// A function declared over a SYMBOLIC extent (`f(A: Array<Float64 like Idx<n>>)`)
// carries `IRParam ("n", 0, IRTNat None)` as its index records' `Extent` -- a
// cosmetic placeholder that nothing downstream turns into a number (unify
// never compares extents; HM substitution can't carry them). So
// `genLoopBoundExpr` falls to `<arr>.extents[d]` in every such function, and
// the flat elementwise mode (which needs a literal extent for its compile-
// time cell count) can never fire there.
//
// This pass closes that gap the way `specializePacks` closes the arity
// gap: collect call sites, key a spec map by (funcId, extent signature), and
// emit one specialized copy per unique signature with the placeholders
// rewritten to `IRLit`. The generic copy stays for calls that don't pin a
// literal.
//
// It does NOT change the runtime ABI: `Array<T,R>` still carries
// `const size_t* extents`, and every `.extents[d]` expression left alone
// still yields the right number (the literal came from the ARGUMENT's own
// type), so the rewrite is confined to `IRIndexTypeG.Extent` fields and
// never touches body expressions.
//
// Explosion control: dedupe by signature, cap at SHAPE_SPEC_CAP copies per
// function, and decline recursive/mutually recursive functions outright --
// bounded by real call-site diversity and capped in the compiler.

/// Most specialized copies any one function may earn, counted across the whole
/// PROGRAM (the pass spans modules). Past this, further call sites keep the
/// generic copy -- declines are counted and surfaced under
/// BLADE_DEBUG_SHAPE_SPEC, never as a user diagnostic (a missed optimization
/// is not a program defect).
///
/// `BLADE_SHAPE_SPEC_CAP` overrides it. Unset (or unparseable) is 4, the
/// measured-safe default the corpus never reaches. There is deliberately NO
/// "unlimited" setting: the cap is the standing termination backstop for the
/// worklist -- a self-recursive or mutually recursive candidate can otherwise
/// keep minting signatures -- so `0`, a negative value and anything above 64
/// all clamp to 64 rather than opening the door to unbounded code growth.
let internal shapeSpecCap () =
    match Blade.Knobs.raw Blade.Knobs.shapeSpecCap with
    | null | "" -> 4
    | s ->
        match System.Int32.TryParse s with
        | true, v when v > 0 -> min v 64
        | true, _ -> 64
        | _ -> 4

/// `BLADE_DEBUG_SHAPE_SPEC=1` prints the per-module specialize/cap/decline
/// census. Orchestration/diagnostic aid only; silent by default.
let internal shapeSpecDebug () =
    match Blade.Knobs.raw Blade.Knobs.debugShapeSpec with
    | null | "" | "0" -> false
    | _ -> true

/// The bakeable symbolic extent: the cosmetic placeholder `lowerExtentExpr`
/// emits for `Idx<n>`. `"?"` is that function's give-up marker (an extent
/// expression it could not lower) and names nothing, so it never bakes.
let internal (|ShapeSymbolicExtent|_|) (e: IRExpr) =
    match e with
    | IRParam (name, _, _) when name <> "?" && name <> "" -> Some name
    | _ -> None

let internal (|ShapeLiteralExtent|_|) (e: IRExpr) =
    match e with
    | IRLit (IRLitInt n) when n > 0L -> Some n
    | _ -> None

/// Rewrite an EXTENT expression under a name->literal substitution.
/// Deliberately narrow: the placeholder itself, arithmetic built over it
/// (dependent extents like `n - i` stay correct), and an orbit class's base
/// extent. Everything else -- compound masks, sparse key sources, ragged
/// lookups, `extents(A)` reads, opaque extents -- is a RUNTIME value that
/// happens to sit in an Extent slot and must be left alone.
// WALKER: whitelist -- bakes a symbolic placeholder through + - * / unary / orbit class; default e = "runtime extent, left alone", safe because codegen (CodeGenExprSupport.literalOrRuntimeExtent) then reads the runtime .extents[]
let rec internal shapeRewriteExtent (subst: Map<string, int64>) (e: IRExpr) : IRExpr =
    match e with
    | IRParam (name, _, _) when subst.ContainsKey name -> IRLit (IRLitInt (subst[name]))
    | IRBinOp (mode, op, l, r, loc) ->
        IRBinOp (mode, op, shapeRewriteExtent subst l, shapeRewriteExtent subst r, loc)
    | IRUnaryOp (op, x) -> IRUnaryOp (op, shapeRewriteExtent subst x)
    | IROrbitClass (levels, n, baseTag) -> IROrbitClass (levels, shapeRewriteExtent subst n, baseTag)
    | _ -> e

/// Every extent a type carries, rewritten (the arrow SLOTS too, which the HM
/// substituter skips).
let internal shapeRewriteType (subst: Map<string, int64>) (ty: IRType) : IRType =
    Blade.IRLift.mapTypeExtentExprs (shapeRewriteExtent subst) ty

/// Every extent the nodes of an expression carry, rewritten.
// NOTE: an IRParam in expression position is a parameter reference and keeps
// its place (only its TYPE is rewritten); the extent PLACEHOLDER of the same
// shape only ever lives inside an index record.
let internal shapeRewriteExpr (subst: Map<string, int64>) (expr: IRExpr) : IRExpr =
    if Map.isEmpty subst then expr
    else mapIRExpr (Blade.IRLift.mapNodeExtentExprs (shapeRewriteExtent subst)) expr

/// Every symbolic extent NAME a parameter list mentions, with its occurrence
/// count. A name bakes only when EVERY one of its occurrences was pinned to
/// the same literal by the call site -- see `shapeSignatureAt`.
let internal shapeSymbolicOccurrences (paramTys: IRType list) : Map<string, int> =
    let acc = System.Collections.Generic.Dictionary<string, int>()
    let bump name =
        acc[name] <- (match acc.TryGetValue name with | true, v -> v | _ -> 0) + 1
    let rec goIx (ix: IRIndexType) =
        match ix.Extent with
        | ShapeSymbolicExtent name -> bump name
        | _ -> ()
    and goTy (ty: IRType) =
        match ty with
        | IRTArrow (slots, result, _) ->
            slots |> List.iter (function
                | SIdx ix | SIdxVirt ix -> goIx ix
                | SVal t -> goTy t)
            goTy result
        | IRTTuple ts -> ts |> List.iter goTy
        | IRTComputation t | IRTPoly (t, _) | Tagged t -> goTy t
        | IRTDist (_, elem, axes) -> goTy elem; axes |> List.iter goIx
        | IRTGroupKeys (a, b, _) -> goIx a; goIx b
        | IRTLoop lt -> lt.ArrayTypes |> List.iter goTy; lt.KernelType |> Option.iter goTy
        | _ -> ()
    paramTys |> List.iter goTy
    acc |> Seq.map (fun kv -> (kv.Key, kv.Value)) |> Map.ofSeq

/// Just the NAME SET a type mentions. Occurrence counts are load-bearing only
/// for the parameter list (full-coverage rule); the name-provenance gate below
/// asks a membership question and nothing more.
let internal shapeSymbolicNames (ty: IRType) : Set<string> =
    shapeSymbolicOccurrences [ty] |> Map.toSeq |> Seq.map fst |> Set.ofSeq

/// Walk a (parameter type, argument type) pair in lockstep, recording for each
/// symbolic parameter extent the literal the argument pins it to. Positions
/// that fail to line up structurally simply record nothing, which -- because a
/// name bakes only at FULL occurrence coverage -- makes them a decline rather
/// than a guess.
let internal shapeObservations (paramTy: IRType) (argTy: IRType) : (string * int64) list =
    let acc = System.Collections.Generic.List<string * int64>()
    let obsIx (p: IRIndexType) (a: IRIndexType) =
        match p.Extent with
        | ShapeSymbolicExtent name ->
            // The two records must describe the same KIND of axis before the
            // argument's number can be believed as this axis' bound.
            if p.Rank = a.Rank && p.Symmetry = a.Symmetry && p.IxKind = a.IxKind then
                match a.Extent with
                | ShapeLiteralExtent n -> acc.Add((name, n))
                | _ -> ()
        | _ -> ()
    let rec go (p: IRType) (a: IRType) =
        match p, a with
        | IRTArrow (ps, pr, _), IRTArrow (as_, ar, _) when ps.Length = as_.Length ->
            List.iter2 (fun pslot aslot ->
                match pslot, aslot with
                | SIdx pi, SIdx ai | SIdxVirt pi, SIdxVirt ai
                | SIdx pi, SIdxVirt ai | SIdxVirt pi, SIdx ai -> obsIx pi ai
                | SVal pt, SVal at -> go pt at
                | _ -> ()) ps as_
            go pr ar
        | IRTTuple pts, IRTTuple ats when pts.Length = ats.Length -> List.iter2 go pts ats
        | IRTComputation pt, IRTComputation at
        | IRTPoly (pt, _), IRTPoly (at, _)
        | IRTUnitAnnotated (pt, _), IRTUnitAnnotated (at, _)
        | IRTIdxTagged (pt, _), IRTIdxTagged (at, _) -> go pt at
        // A unit/tag wrapper on one side only: unwrap and keep pairing.
        | IRTUnitAnnotated (pt, _), _ -> go pt a
        | _, IRTUnitAnnotated (at, _) -> go p at
        | IRTIdxTagged (pt, _), _ -> go pt a
        | _, IRTIdxTagged (at, _) -> go p at
        | _ -> ()
    go paramTy argTy
    acc |> List.ofSeq

/// The extent signature a call site pins on a callee: the sorted
/// (name, literal) list that keys the spec map. A name is admitted only when
/// the arguments pinned EVERY occurrence of it in the parameter list, all to
/// the SAME literal. Both halves matter: full coverage rules out
/// `f(a: Idx<n>, b: Idx<n>)` called with a literal `a` and runtime `b` (baking
/// `n` from `a` would install a wrong bound on `b`'s loop); agreement rules
/// out the same call with a 3-array and a 5-array (unify never compares
/// extents, so this typechecks today).
let internal shapeSignatureOf (func: IRFuncDef) (argTys: IRType option list) : (string * int64) list =
    if argTys.Length <> func.Params.Length then [] else
    let paramTys = func.Params |> List.map _.Type
    let occ = shapeSymbolicOccurrences paramTys
    if Map.isEmpty occ then [] else
    let obs =
        List.zip paramTys argTys
        |> List.collect (fun (pty, arg) ->
            match arg with
            | Some aty -> shapeObservations pty aty
            | None -> [])
    obs
    |> List.groupBy fst
    |> List.choose (fun (name, pairs) ->
        let lits = pairs |> List.map snd
        match Map.tryFind name occ with
        | Some k when lits.Length = k && (lits |> List.distinct |> List.length) = 1 ->
            Some (name, List.head lits)
        | _ -> None)
    |> List.sortBy fst

let internal shapeSignatureAt (func: IRFuncDef) (args: IRExpr list) : (string * int64) list =
    if args.Length <> func.Params.Length || Map.isEmpty (shapeSymbolicOccurrences (func.Params |> List.map _.Type)) then []
    else shapeSignatureOf func (args |> List.map exprTypeIfKnown)

/// Would a specialized copy actually pay? Only if the body iterates: the
/// baked literal reaches the emitted C++ exclusively through loop bounds and
/// through the flat mode's compile-time cell count. A function that merely
/// forwards or reads `extents(A)` gets nothing from a copy, so it does not
/// get one. An elementwise operator over an array (`row + row`, `-row`,
/// `exp(row)`) is a loop too: lowerArrayBinOpsModule makes it a map after this
/// pass (gap G809).
let internal shapeSpecWorthwhile (func: IRFuncDef) : bool =
    let mutable found = false
    let isArray (e: IRExpr) = match exprTypeIfKnown e |> Option.map stripUnits with Some (ArrayElem _) -> true | _ -> false
    iterIRExpr (fun e ->
        match e with
        | IRApplyCombinator _ | IRComposeApply _ | IRMethodFor _
        | IRReduce _ | IRReduceCompute _ | IRProdSum _ | IRForRange _
        | IRGram _ | IRGramApply _ | IRMatmul _ | IRSolve _ | IRLu _ | IRLuSolve _ | IRArrayProduct _ | IRArrayNegate _ | IRArrayConjugate _
        | IRReynolds _ | IRDecompact _ | IRTranspose _ | IRSubset _ -> found <- true
        | IRBinOp (_, _, l, r, _) when not found && (isArray l || isArray r) -> found <- true
        | IRUnaryOp (_, x) when not found && isArray x -> found <- true
        | _ -> ()) func.Body
    found

/// PROVENANCE GATE. A spec bakes its literals by NAME, over every index record
/// in the body -- but a symbolic extent name sitting in a body type is not
/// necessarily the function's OWN. Two functions that both write `Idx<n>` mint
/// byte-identical `IRParam ("n", …)` placeholders, and a call's result type
/// carries the CALLEE's names into the caller's body, where the local it is
/// bound to keeps them. Baking the enclosing signature's literal into one of
/// those installs a bound the array does not have.
///
/// That is not hypothetical: `f(B: Idx<n>)` holding `let z = scale(w)` with
/// `scale(A: Idx<n>) -> Idx<n>` and a 3-element `w`, specialized at `n = 5`,
/// emitted `for (__ri = 1; __ri < 5; …)` over a 3-cell `z` -- a silent
/// out-of-bounds read (right answer only because the slack pool cells were 0).
///
/// The fix cannot be per-node attribution: at this layer the two `n`s are
/// indistinguishable. So the spec is REFUSED whenever the body introduces a
/// name the signature is about to bake from anywhere other than the function's
/// own parameters. A body acquires foreign names through exactly two doors --
/// a call's result type, and a reference to a module-level binding -- and both
/// are checked here. A call is waved through when its OWN signature pins that
/// name to the very literal being baked, which is the ordinary case (`f` and
/// its callee sharing an extent because the caller forwarded its array), so the
/// gate costs the corpus nothing while closing the collision.
let internal shapeSpecNamesAreOwn
        (funcById: Map<IRId, IRFuncDef>)
        (bindingIds: Set<IRId>)
        (subst: Map<string, int64>)
        (body: IRExpr) : bool =
    let dom = subst |> Map.toSeq |> Seq.map fst |> Set.ofSeq
    let mutable ok = true
    mapIRExpr (fun e ->
        (match e with
         | CallOfNamed (fid, _, args, retTy) ->
             let intro = Set.intersect dom (shapeSymbolicNames retTy)
             if not (Set.isEmpty intro) then
                 // The call site is read with the ENCLOSING substitution
                 // applied to its arguments -- that is the form the spec body
                 // will hold, and the arguments are the caller's own values, so
                 // rewriting them is exactly right.
                 let pinned =
                     match Map.tryFind fid funcById with
                     | Some callee ->
                         shapeSignatureAt callee (args |> List.map (shapeRewriteExpr subst)) |> Map.ofList
                     | None -> Map.empty
                 for nm in intro do
                     match Map.tryFind nm pinned with
                     | Some v when v = subst[nm] -> ()
                     | _ -> ok <- false
         | IRVar (vid, ty) when Set.contains vid bindingIds ->
             if not (Set.isEmpty (Set.intersect dom (shapeSymbolicNames ty))) then ok <- false
         | _ -> ())
        e) body |> ignore
    ok

/// Transitive static call-graph reachability, `caller id -> every function id
/// it can reach`. Spans the whole program: a cycle may run through two modules
/// just as easily as one.
let internal shapeCallReach (funcs: IRFuncDef list) : Map<IRId, Set<IRId>> =
    let ids = funcs |> List.map _.Id |> Set.ofList
    let direct =
        funcs
        |> List.map (fun f -> (f.Id, Set.intersect ids (collectVarRefsIR f.Body)))
        |> Map.ofList
    let mutable reach = direct
    let mutable changed = true
    let mutable guard = 0
    while changed && guard < 64 do
        changed <- false
        guard <- guard + 1
        let next =
            reach |> Map.map (fun _ vs ->
                vs |> Set.fold (fun acc v ->
                    match Map.tryFind v reach with
                    | Some vs2 -> Set.union acc vs2
                    | None -> acc) vs)
        if next <> reach then
            changed <- true
            reach <- next
    reach

/// Function ids that can reach themselves (direct self-recursion or a mutual
/// cycle).
let internal shapeRecursiveIdsOf (reach: Map<IRId, Set<IRId>>) : Set<IRId> =
    reach |> Map.toList |> List.choose (fun (k, vs) -> if Set.contains k vs then Some k else None) |> Set.ofList

/// Every call site a body makes to a named function, as (callee id, args).
let internal shapeCallSitesIn (body: IRExpr) : (IRId * IRExpr list) list =
    let mutable acc = []
    iterIRExpr (fun e ->
        match e with
        | CallOfNamed (fid, _, args, _) -> acc <- (fid, args) :: acc
        | _ -> ()) body
    acc

/// Does this call hand the callee the CALLER's own extents, unchanged and in
/// place? True when every extent-carrying parameter position of the callee
/// receives an argument whose index record carries a bare symbolic extent name
/// drawn from the caller's OWN parameter list -- no literal, no arithmetic, no
/// name from anywhere else.
///
/// This is the identity extent substitution that makes a signature CLOSED under
/// a recursive call: specializing the caller rewrites those argument records to
/// the very literals the signature names, so the call re-pins the same
/// signature and rewrites to the spec itself. A call that CHANGES an extent
/// (the `n - 1` shape) is exactly the non-uniform case, and it is refused here:
/// the argument extent stops being a literal, so the recursive call would keep
/// the generic copy while the enclosing spec's own types claim the baked bound.
let internal shapeCallForwardsExtents (callerNames: Set<string>) (calleeParamTys: IRType list) (args: IRExpr list) : bool =
    if args.Length <> calleeParamTys.Length then false else
    let mutable ok = true
    let obsIx (p: IRIndexType) (a: IRIndexType) =
        match p.Extent with
        | ShapeSymbolicExtent _ ->
            let sameAxis = p.Rank = a.Rank && p.Symmetry = a.Symmetry && p.IxKind = a.IxKind
            match a.Extent with
            | ShapeSymbolicExtent k when sameAxis && Set.contains k callerNames -> ()
            | _ -> ok <- false
        | _ -> ()
    // Structural mirror of `shapeObservations`, but a position that fails to
    // line up is a REFUSAL here rather than a silent no-op: the question is
    // "can I prove this forwards", and an unreadable position proves nothing.
    let rec go (p: IRType) (a: IRType) =
        match p, a with
        | IRTArrow (ps, pr, _), IRTArrow (as_, ar, _) when ps.Length = as_.Length ->
            List.iter2 (fun pslot aslot ->
                match pslot, aslot with
                | SIdx pi, SIdx ai | SIdxVirt pi, SIdxVirt ai
                | SIdx pi, SIdxVirt ai | SIdxVirt pi, SIdx ai -> obsIx pi ai
                | SVal pt, SVal at -> go pt at
                | _ -> ok <- false) ps as_
            go pr ar
        | IRTTuple pts, IRTTuple ats when pts.Length = ats.Length -> List.iter2 go pts ats
        | IRTComputation pt, IRTComputation at
        | IRTPoly (pt, _), IRTPoly (at, _)
        | IRTUnitAnnotated (pt, _), IRTUnitAnnotated (at, _)
        | IRTIdxTagged (pt, _), IRTIdxTagged (at, _) -> go pt at
        | IRTUnitAnnotated (pt, _), _ -> go pt a
        | _, IRTUnitAnnotated (at, _) -> go p at
        | IRTIdxTagged (pt, _), _ -> go pt a
        | _, IRTIdxTagged (at, _) -> go p at
        | _ -> if not (Set.isEmpty (shapeSymbolicNames p)) then ok <- false
    List.iter2 (fun (pty: IRType) arg ->
        if not (Set.isEmpty (shapeSymbolicNames pty)) then
            match exprTypeIfKnown arg with
            | Some aty -> go pty aty
            | None -> ok <- false) calleeParamTys args
    ok

/// A MAP HANDS ITS KERNEL ROWS OF ONE SHAPE (gap G809). A lambda whose parameter
/// took its axis from a generic it calls (`method_for(m) <@> lambda(a) -> dbl(a)`)
/// carries that generic's symbolic extent, while the map knows the row's length.
/// A lambda written at its one map is typed at the map's rows here, in place, so
/// the calls of its body pin the shapes a direct call would. The names baked must
/// be its own, by the rule every specialization keeps (shapeSpecNamesAreOwn), and
/// no captured value may carry one.
let internal shapeKernelRows (modules: IRModule list) : IRModule list =
    let lambdas =
        modules |> List.collect _.Functions
        |> List.filter (fun f ->
            f.Name.StartsWith "__lambda_" && not f.IsArityPoly
            && not (Map.isEmpty (shapeSymbolicOccurrences (f.Params |> List.map _.Type))))
        |> List.map (fun f -> f.Id, f) |> Map.ofList
    if lambdas.IsEmpty then modules else
    let uses = System.Collections.Generic.Dictionary<IRId, int>()
    // the rows of each map a lambda is the kernel of, with the uses that map makes of it
    let rowsAt = System.Collections.Generic.Dictionary<IRId, (IRType option list * int) list>()
    let mentions (id: IRId) (e: IRExpr) =
        let mutable n = 0
        iterIRExpr (fun x -> match x with IRVar (v, _) when v = id -> n <- n + 1 | _ -> ()) e
        n
    let scan =
        iterIRExpr (fun e ->
            match e with
            | IRVar (id, _) when lambdas.ContainsKey id ->
                uses[id] <- (match uses.TryGetValue id with | true, n -> n + 1 | _ -> 1)
            | IRApplyCombinator ({ Kernel = IRVar (id, _) } as info)
                    when lambdas.ContainsKey id && info.ArrayTypes.Length = lambdas[id].Params.Length ->
                let rows =
                    List.zip lambdas[id].Params info.ArrayTypes |> List.map (fun (p, at) ->
                        match IR.stripUnits p.Type with
                        | ArrayElem pt when pt.IndexTypes.Length < at.IndexTypes.Length ->
                            Some (mkArrayLike { at with IndexTypes = at.IndexTypes |> List.skip (at.IndexTypes.Length - pt.IndexTypes.Length) })
                        | _ -> None)
                rowsAt[id] <- (rows, 1 + mentions id info.Loop) :: (match rowsAt.TryGetValue id with | true, seen -> seen | _ -> [])
            | _ -> ())
    for m in modules do
        m.Functions |> List.iter (fun f -> scan f.Body)
        m.Bindings |> List.iter (fun b -> scan b.Value)
    let funcById = modules |> List.collect _.Functions |> List.map (fun f -> (f.Id, f)) |> Map.ofList
    let bindingIds = modules |> List.collect (fun m -> m.Bindings |> List.map _.Id) |> Set.ofList
    // (the map names its kernel in the kernel slot, and may in its loop object)
    let substs =
        lambdas |> Map.toList |> List.choose (fun (id, lam) ->
            match rowsAt.TryGetValue id, uses.TryGetValue id with
            | (true, [ (rows, mapUses) ]), (true, n) when n = mapUses ->
                let subst = shapeSignatureOf lam rows |> Map.ofList
                let named (t: IRType) = shapeSymbolicNames t |> Set.exists subst.ContainsKey
                if subst.IsEmpty || lam.Captures |> List.exists (fun c -> named c.Type)
                   || not (shapeSpecNamesAreOwn funcById bindingIds subst lam.Body) then None
                else Some (id, subst)
            | _ -> None)
        |> Map.ofList
    if substs.IsEmpty then modules else
    let retype =
        mapIRExpr (fun e ->
            match e with
            | IRVar (id, ty) when substs.ContainsKey id -> IRVar (id, shapeRewriteType substs[id] ty)
            | _ -> e)
    modules |> List.map (fun m ->
        { m with
            Functions =
                m.Functions |> List.map (fun f ->
                    match Map.tryFind f.Id substs with
                    | None -> { f with Body = retype f.Body }
                    | Some subst ->
                        { f with
                            Params = f.Params |> List.map (fun p -> { p with Type = shapeRewriteType subst p.Type })
                            RetType = shapeRewriteType subst f.RetType
                            Body = retype (shapeRewriteExpr subst f.Body) })
            Bindings = m.Bindings |> List.map (fun b -> { b with Value = retype b.Value }) })

/// One planned specialization: the callee it copies, the name->literal map the
/// copy bakes, and the fresh id/name the copy will carry.
type internal ShapeSpec = {
    Orig: IRFuncDef
    Subst: Map<string, int64>
    SpecId: IRId
    SpecName: string
}

/// One planned CO-specialization: a lifted kernel lambda copied alongside the
/// spec whose body applies it, baking that spec's own substitution.
///
/// A spec's body reaches its kernels as VALUES -- `ApplyInfo.Kernel` /
/// `IRObjectFor.Kernel` hold a bare `IRVar (lambdaId, funcTy)`, and codegen
/// resolves and inlines the callable behind it. `shapeRewriteExpr` therefore
/// rewrites the reference's type and stops: the lambda's own parameter,
/// capture and body index records live in a separate `IRFuncDef` in
/// `module.Functions` and keep their symbolic extents, so the inlined kernel's
/// loop bound stays `<row>.extents[0]` inside a spec whose every other bound
/// is a literal. Cloning the lambda per (lambda, signature) and pointing only
/// the spec's own reference at the clone closes that.
type internal ShapeLambdaClone = {
    LOrig: IRCallable
    LSubst: Map<string, int64>
    LCloneId: IRId
    LCloneName: string
}

/// Give every symbolic-extent function a literal-extent copy per distinct
/// call-site shape. Runs after arity and HM monomorphization (both can
/// create the call sites this reads) and before codegen.
///
/// PROGRAM-level, not per-module. Blade's module system is thin: one source
/// file is one module, `import` binds the DEFINING module's function ids
/// straight into the importer's environment, ids come from a single builder so
/// they are program-global, and codegen concatenates every module into one
/// merged unit before emitting. A call from module A to module B is therefore
/// an ordinary `IRApp` over B's id, and the only thing that ever blocked
/// specializing it was that the pass ran once per module. It now sees them all:
/// candidates come from every module, call sites are harvested from every
/// module, and a spec is placed in the module that DEFINES its origin --
/// immediately after it, so the `DerivedFuncOrigins` emission-order rule keeps
/// holding across the merge (the merged map is the union, and B's ids precede
/// A's because a module can only import what was lowered before it).
let shapeMonomorphizeModules (modules: IRModule list) (builder: IRBuilder) : IRModule list =
    let modules = shapeKernelRows modules
    let debug = shapeSpecDebug ()
    let cap = shapeSpecCap ()
    let allFuncs = modules |> List.collect _.Functions
    let funcById = allFuncs |> List.map (fun f -> (f.Id, f)) |> Map.ofList
    let bindingIds =
        modules |> List.collect (fun m -> m.Bindings |> List.map _.Id) |> Set.ofList
    let ownNamesOf (f: IRFuncDef) =
        shapeSymbolicOccurrences (f.Params |> List.map _.Type)
        |> Map.toSeq |> Seq.map fst |> Set.ofSeq

    // RECURSION. The blanket decline is replaced by the narrow sound case: a
    // cycle may specialize when every call INSIDE the cycle forwards the
    // caller's own parameter extents through unchanged (see
    // `shapeCallForwardsExtents`). Then each member's signature is closed under
    // the cycle -- specializing one rewrites its intra-cycle calls to the specs
    // of the same shape -- and the fixpoint below reaches that closure on its
    // own, because the forwarded argument records carry the baked literals.
    //
    // The whole cycle must qualify, not just the entry: admitting f while some
    // g on the cycle calls back with a CHANGED extent would leave f's spec
    // reachable from a copy whose types no longer describe the arrays it holds.
    // A cycle through a lifted lambda never qualifies (the lambda's parameter
    // list does not carry the enclosing function's names), which is the
    // conservative answer.
    let reach = shapeCallReach allFuncs
    let recursiveIds = shapeRecursiveIdsOf reach
    let cycleOf (id: IRId) =
        match Map.tryFind id reach with
        | Some outs -> outs |> Set.filter (fun g -> g = id || (match Map.tryFind g reach with
                                                               | Some back -> Set.contains id back
                                                               | None -> false))
        | None -> Set.singleton id
    // Memoized: every member of one cycle asks the same question, and each
    // answer costs a walk of every member's body.
    let admittedCycles = System.Collections.Generic.Dictionary<IRId, bool>()
    let cycleAdmits (id: IRId) : bool =
        match admittedCycles.TryGetValue id with
        | true, v -> v
        | _ ->
            let cycle = cycleOf id
            let ok =
                cycle |> Set.forall (fun mid ->
                    match Map.tryFind mid funcById with
                    | None -> false
                    | Some caller ->
                        let callerNames = ownNamesOf caller
                        shapeCallSitesIn caller.Body
                        |> List.forall (fun (calleeId, args) ->
                            if not (Set.contains calleeId cycle) then true
                            else
                                match Map.tryFind calleeId funcById with
                                | Some callee ->
                                    shapeCallForwardsExtents callerNames
                                        (callee.Params |> List.map _.Type) args
                                | None -> false))
            admittedCycles[id] <- ok
            ok

    // A RESULT TYPE THAT NAMES A LENGTH THE BODY DOES NOT BUILD (gap G1109).
    // `function part(w: T^1) -> T^1 = subset(w, 0, 1..3)`: the declared `T^1`
    // is the parameter's variable, so the result's axis carries the
    // PARAMETER's extent name, while the array returned has two cells. Baking
    // the argument's length into that name typed the call as long as its
    // argument, and a fold written over the call read past the array. The
    // names such a result carries falsely: never baked into it (its length is
    // then read from the array, as where no copy is made).
    let falseResultNames (f: IRFuncDef) : Set<string> =
        match IR.stripUnits f.RetType with
        | ArrayElem rt ->
            // WALKER: spine -- the values a body can return, through blocks, arms and forces; default = the node's own type
            let rec returned (e: IRExpr) : IRType list =
                match e with
                | IRLet (_, _, b) | IRCompute b -> returned b
                | IRIf (_, a, b) -> returned a @ returned b
                | IRMatch (_, cases) -> cases |> List.collect (fun c -> returned c.Body)
                | _ -> [ typeOf e ]
            let named = rt.IndexTypes |> List.indexed |> List.choose (fun (k, ix) -> match ix.Extent with IRParam (n, _, _) -> Some (k, n, ix.Extent) | _ -> None)
            if named.IsEmpty then Set.empty
            else
                let own = ownNamesOf f
                returned f.Body
                |> List.collect (fun t ->
                    match IR.stripUnits t with
                    | ArrayElem at when at.IndexTypes.Length = rt.IndexTypes.Length ->
                        named |> List.choose (fun (k, n, extent) ->
                            if own.Contains n && at.IndexTypes[k].Extent <> extent then Some n else None)
                    | _ -> [])
                |> Set.ofList
        | _ -> Set.empty
    let falseNames =
        allFuncs |> List.choose (fun f -> match falseResultNames f with ns when ns.IsEmpty -> None | ns -> Some (f.Id, ns)) |> Map.ofList
    // The call of such a function carries the name in its CALLER's types too
    // (`gen(x) * 2.0` over the caller's own parameter), so a caller is not
    // specialized at all.
    let callsFalselyNamed (f: IRFuncDef) =
        not falseNames.IsEmpty
        && (match Map.tryFind f.Id reach with
            | Some outs -> outs |> Set.exists falseNames.ContainsKey
            | None -> false)
    let resultSubst (fid: IRId) (subst: Map<string, int64>) =
        match Map.tryFind fid falseNames with
        | Some ns -> subst |> Map.filter (fun n _ -> not (ns.Contains n))
        | None -> subst

    let candidates =
        allFuncs
        |> List.filter (fun f ->
            not f.IsArityPoly
            && not (callsFalselyNamed f)
            && (not (Set.contains f.Id recursiveIds) || cycleAdmits f.Id)
            && not (Map.isEmpty (shapeSymbolicOccurrences (f.Params |> List.map _.Type)))
            && shapeSpecWorthwhile f)
    let recursiveDeclines =
        recursiveIds |> Set.filter (fun id -> not (cycleAdmits id))
    if candidates.IsEmpty then modules else
    let candMap = candidates |> List.map (fun f -> (f.Id, f)) |> Map.ofList

    // CO-SPECIALIZING THE LIFTED KERNEL LAMBDAS
    //
    // A spec bakes literals into its own types, but the kernels its body
    // applies are separate `IRFuncDef`s in `module.Functions`, reached as bare
    // `IRVar (lambdaId, funcTy)` values in a combinator record's Kernel slot.
    // The reference's TYPE is rewritten; the definition behind it is not, so
    // the inlined kernel keeps a `.extents[d]` bound inside a spec whose
    // surrounding nest is fully baked. Cloning the lambda per (lambda,
    // signature) and repointing only the spec's own reference closes it.
    //
    // The linkage question is the whole difficulty. Nothing in the IR records
    // "this lambda was lifted out of that function" -- lowering appends every
    // lifted callable to a flat `module.Functions` -- so it is established from
    // the reference structure plus the one thing the name does tell us, and it
    // is exactly what makes inheriting the parent's PROVENANCE (ff3ad88's gate)
    // sound. See `liftedKernelIds` and `lambdaOwnsNames` below.
    let allFuncIds = allFuncs |> List.map _.Id |> Set.ofList
    /// Callable ids appearing as the HEAD of an application anywhere in the
    /// program. An applied callee is specialized through the per-signature spec
    /// path above -- its own call sites pin its own names, which is both more
    /// precise and already deduped -- so co-specialization deliberately covers
    /// only callables reached as VALUES. Excluding them program-wide is also
    /// what lets the reference rewrite be a plain bottom-up id swap: no `IRVar`
    /// it can reach is ever an application head.
    let programAppliedIds =
        let acc = System.Collections.Generic.HashSet<IRId>()
        let scan (b: IRExpr) =
            iterIRExpr (fun e ->
                match e with
                | CallOfNamed (id, _, _, _) -> acc.Add id |> ignore
                | _ -> ()) b
        allFuncs |> List.iter (fun f -> scan f.Body)
        modules |> List.iter (fun m -> m.Bindings |> List.iter (fun b -> scan b.Value))
        Set.ofSeq acc
    /// How many DEFINITIONS (function bodies, module-level binding values)
    /// mention each callable id at all -- one count per definition, however
    /// many times that definition names it.
    let refCensus =
        let fromDef (b: IRExpr) = Set.intersect allFuncIds (collectVarRefsIR b) |> Set.toList
        ((allFuncs |> List.collect (fun f -> fromDef f.Body))
         @ (modules |> List.collect (fun m -> m.Bindings |> List.collect (fun b -> fromDef b.Value))))
        |> List.countBy id |> Map.ofList
    /// The callables a spec may co-specialize AT ALL, before any per-signature
    /// question is asked. Every clause is load-bearing for provenance:
    ///
    /// - **synthesized `__lambda_N` name**: this is the linkage. Lowering mints
    ///   such a callable at the point the source lambda expression occurs, so
    ///   its index records were written INSIDE some function's lexical scope
    ///   and an `Idx<n>` in them denotes that function's `n`. A source-level
    ///   function used as a kernel (`method_for(A) <@> krn`) has a real name and
    ///   declares its OWN `n` -- identically spelled, unrelated axis -- and
    ///   baking a caller's literal into it is precisely the out-of-bounds bug
    ///   ff3ad88's gate exists to refuse. (The same prefix test already marks
    ///   synthesized lambdas for `liftInlineFormsModule`'s dead-copy pruning.)
    /// - **referenced by exactly ONE definition**: that definition is then the
    ///   only lexical site the lambda can have come from, which is what turns
    ///   "written inside SOME function's scope" into "written inside THIS
    ///   spec's origin's scope". It also rules out a kernel shared by two
    ///   parents, whose names could not be attributed to either, and (because a
    ///   self-reference counts as a second definition) any recursive lambda --
    ///   the conservative answer the recursion rule already gives.
    /// - **never applied**: see `programAppliedIds`.
    /// - **benefit gate**: same rule as a function spec. A copy pays only
    ///   through loop bounds, so a forwarding lambda (an eta wrapper around a
    ///   named kernel, say) gets none.
    let liftedKernelIds =
        allFuncs
        |> List.filter (fun f ->
            f.Name.StartsWith "__lambda_"
            && not f.IsArityPoly
            && not (Set.contains f.Id programAppliedIds)
            && (match Map.tryFind f.Id refCensus with Some 1 -> true | _ -> false)
            && shapeSpecWorthwhile f)
        |> List.map _.Id
        |> Set.ofList
    /// The per-signature half of the provenance question, and the inherited
    /// form of `shapeSpecNamesAreOwn`.
    ///
    /// `liftedKernelIds` establishes that the lambda's own parameter records
    /// were written in the parent's scope. Two further doors can still carry a
    /// FOREIGN name of the same spelling into the copy, and both are shut here:
    ///
    /// - a CAPTURE, whose type comes from whatever the enclosing scope bound.
    ///   Admitted only when the captured id is one of the owning chain's own
    ///   parameters (`ownedIds`) or its type names nothing being baked. This is
    ///   what refuses the eta wrapper a named kernel produces: it captures the
    ///   named function itself, and that arrow type carries the CALLEE's `n`.
    ///   A capture of an intermediate local declines rather than being chased,
    ///   which costs an optimization and never correctness.
    /// - the lambda's BODY, through exactly the two doors `shapeSpecNamesAreOwn`
    ///   already enumerates (a call's result type, a module-level binding
    ///   reference). The parent passed that gate over ITS body; the lambda's
    ///   body is not part of it, so it is gated in its own right.
    let lambdaOwnsNames (ownedIds: Set<IRId>) (subst: Map<string, int64>) (lam: IRCallable) : bool =
        let dom = subst |> Map.toSeq |> Seq.map fst |> Set.ofSeq
        (lam.Captures
         |> List.forall (fun c ->
                Set.isEmpty (Set.intersect dom (shapeSymbolicNames c.Type))
                || Set.contains c.Id ownedIds))
        && shapeSpecNamesAreOwn funcById bindingIds subst lam.Body

    // Planned specs, keyed exactly as specializePacks's specMap is:
    // (callee id, the signature that distinguishes this copy).
    let mutable specMap : Map<IRId * (string * int64) list, ShapeSpec> = Map.empty
    // Distinct signatures turned away by the cap (a set, not a tally: the
    // fixpoint re-visits the same declined site every round).
    let mutable capDeclines : Set<IRId * (string * int64) list> = Set.empty
    // Distinct signatures turned away by the name-provenance gate.
    let mutable nameDeclines : Set<IRId * (string * int64) list> = Set.empty
    // Planned lambda co-specializations, keyed the same way: (lifted lambda id,
    // the signature of the spec that asked for it). A reference type, not a
    // `let mutable`, because the recursive planner below closes over it.
    let lamMap = System.Collections.Generic.Dictionary<IRId * (string * int64) list, ShapeLambdaClone>()

    /// Rewrite one call site against the CURRENT spec map. Pure, so the
    /// scan below can apply it to a throwaway copy of every body and read
    /// the cascade (an inner call's baked return type is an outer call's
    /// literal argument extent) without committing to anything.
    let rewriteCallSites (expr: IRExpr) : IRExpr =
        mapIRExpr (fun e ->
            match e with
            | CallOfNamed (fid, fty, args, retTy) when candMap.ContainsKey fid ->
                let sign = shapeSignatureAt (candMap[fid]) args
                if List.isEmpty sign then e
                else
                    match Map.tryFind (fid, sign) specMap with
                    | Some spec ->
                        let subst = spec.Subst
                        withAppParts e (IRVar (spec.SpecId, shapeRewriteType subst fty),
                                        args,
                                        shapeRewriteType (resultSubst fid subst) retTy)
                    | None -> e
            | _ -> e) expr

    let specBody (s: ShapeSpec) : IRExpr = shapeRewriteExpr s.Subst s.Orig.Body

    /// Point a body's kernel-slot references at the co-specialized copies
    /// planned for ITS OWN signature. Only bodies belonging to that signature
    /// (the spec's, and its clones') are ever rewritten -- the originals keep
    /// referencing the original lambdas, which is what makes a clone private to
    /// the one copy that wanted it.
    ///
    /// A bottom-up id swap is safe precisely because `liftedKernelIds` excludes
    /// every id that is ever an application head: no `IRVar` this can reach is
    /// the callee position of a call.
    let rewriteLambdaRefs (sign: (string * int64) list) (expr: IRExpr) : IRExpr =
        if lamMap.Count = 0 then expr else
        mapIRExpr (fun e ->
            match e with
            | IRVar (id, ty) when Set.contains id liftedKernelIds ->
                match lamMap.TryGetValue ((id, sign)) with
                | true, c -> IRVar (c.LCloneId, ty)
                | _ -> e
            | _ -> e) expr

    /// The clone's own body: the same rewrite the parent spec's body gets.
    /// VarIds are deliberately NOT freshened, for exactly the reason the spec
    /// itself does not freshen them (see `materialize`): the copy is
    /// type-identical to the original at every VALUE position, so sharing ids
    /// keeps `Captures.Id` pointing at the parameters of the spec that will
    /// hold it -- which are the ORIGINAL function's parameter ids, unchanged.
    let lamBody (c: ShapeLambdaClone) : IRExpr = shapeRewriteExpr c.LSubst c.LOrig.Body

    /// Plan the lambda clones one body needs, transitively: a kernel may itself
    /// apply a further lifted kernel, and that one inherits the same signature
    /// and the same owned-id chain (extended by this lambda's own parameters,
    /// which the nested lambda captures).
    ///
    /// Termination: the recursion follows `liftedKernelIds`, whose members are
    /// referenced by exactly one definition each, so the reference graph over
    /// them is a forest -- no cycle to chase -- and `cap` bounds the breadth per
    /// origin regardless.
    let rec planLambdas (ownedIds: Set<IRId>) (subst: Map<string, int64>)
                        (sign: (string * int64) list) (body: IRExpr) : unit =
        for lid in Set.intersect liftedKernelIds (collectVarRefsIR body) do
            if not (lamMap.ContainsKey ((lid, sign))) then
                match Map.tryFind lid funcById with
                | None -> ()
                | Some lam ->
                    if lambdaOwnsNames ownedIds subst lam then
                        let newParams =
                            lam.Params |> List.map (fun p -> { p with Type = shapeRewriteType subst p.Type })
                        let newRet = shapeRewriteType subst lam.RetType
                        let newCaps =
                            lam.Captures |> List.map (fun c -> { c with Type = shapeRewriteType subst c.Type })
                        let newBody = shapeRewriteExpr subst lam.Body
                        // Vacuity: this signature names nothing the lambda
                        // mentions, so the copy would be the original.
                        let vacuous =
                            newParams = lam.Params && newRet = lam.RetType
                            && newCaps = lam.Captures && newBody = lam.Body
                        // Same cap as a function spec, counted per ORIGIN
                        // lambda: the standing termination backstop applies
                        // here too, and a lambda cannot outgrow the specs that
                        // ask for it by more than the nesting depth.
                        let existing =
                            lamMap.Keys |> Seq.filter (fun (k, _) -> k = lid) |> Seq.length
                        if not vacuous && existing < cap then
                            lamMap[(lid, sign)] <-
                                { LOrig = lam
                                  LSubst = subst
                                  LCloneId = builder.FreshId()
                                  LCloneName =
                                    sprintf "%s_shape%s" lam.Name
                                            (sign |> List.map (fun (n, v) -> $"_{n}{v}")
                                                  |> String.concat "") }
                            planLambdas
                                (Set.union ownedIds (lam.Params |> List.map _.VarId |> Set.ofList))
                                subst sign newBody

    // Fixpoint: each round rewrites every body (originals, bindings, and the
    // specs planned so far) with the current map, then harvests the call sites
    // exposed. A new spec can expose more (its body's own calls now carry
    // literal argument extents), so the round repeats until nothing changes.
    // `rounds < 8` is a runaway backstop; real convergence is 2. Anything past
    // the backstop simply keeps the generic copy.
    let mutable changed = true
    let mutable rounds = 0
    while changed && rounds < 8 do
        changed <- false
        rounds <- rounds + 1
        let bodies =
            (allFuncs |> List.map _.Body)
            @ (modules |> List.collect (fun m -> m.Bindings |> List.map _.Value))
            @ (specMap |> Map.toList |> List.map (snd >> specBody))
            // A clone's body is a call-site source in its own right: its calls
            // now carry literal argument extents, which can specialize a
            // function nothing else pinned.
            @ (lamMap.Values |> Seq.map lamBody |> List.ofSeq)
        let sites =
            bodies
            |> List.collect (fun b ->
                let mutable found = []
                iterIRExpr (fun e ->
                    match e with
                    | CallOfNamed (fid, _, args, _) when candMap.ContainsKey fid ->
                        let sign = shapeSignatureAt (candMap[fid]) args
                        if not (List.isEmpty sign) then found <- (fid, sign) :: found
                    | _ -> ()) (rewriteCallSites b)
                found)
            |> List.distinct
        for (fid, sign) in sites do
            if not (Map.containsKey (fid, sign) specMap) then
                let orig = candMap[fid]
                // Provenance gate: refuse a signature whose literals would be
                // baked into a name this body did not own (see
                // `shapeSpecNamesAreOwn`). Checked per (function, signature)
                // rather than per function -- the same body is safe at one
                // shape and unsafe at another.
                if not (shapeSpecNamesAreOwn funcById bindingIds (Map.ofList sign) orig.Body) then
                    nameDeclines <- Set.add (fid, sign) nameDeclines
                else
                let existing = specMap |> Map.filter (fun (k, _) _ -> k = fid) |> Map.count
                if existing >= cap then
                    capDeclines <- Set.add (fid, sign) capDeclines
                else
                    let specId = builder.FreshId()
                    let suffix = sign |> List.map (fun (n, v) -> $"_{n}{v}") |> String.concat ""
                    specMap <- Map.add (fid, sign)
                                       { Orig = orig
                                         Subst = Map.ofList sign
                                         SpecId = specId
                                         SpecName = $"{orig.Name}_shape{suffix}" }
                                       specMap
                    changed <- true
        // Co-specialize the kernels every planned spec applies. Done inside the
        // fixpoint rather than after it so a clone's own calls join the next
        // round's harvest, and so a clone minted by a spec planned this round
        // is seen before the loop settles.
        let lamBefore = lamMap.Count
        specMap
        |> Map.toList
        |> List.iter (fun ((_, sign), s) ->
            planLambdas (s.Orig.Params |> List.map _.VarId |> Set.ofList)
                        s.Subst sign (specBody s))
        if lamMap.Count > lamBefore then changed <- true

    // Census, per DEFINING module: candidates counted where they are defined,
    // specs where they are placed, declines charged to the module owning the
    // callee. One module in, one line out -- the format the orchestration
    // scripts diff -- and identical numbers to the per-module pass for a
    // single-module program.
    let ownerOfFunc =
        modules
        |> List.mapi (fun i m -> m.Functions |> List.map (fun f -> (f.Id, i)))
        |> List.concat |> Map.ofList
    let reportCensus () =
        if debug then
            modules |> List.iteri (fun i m ->
                let inThis (id: IRId) = (match Map.tryFind id ownerOfFunc with Some j -> j = i | None -> false)
                let cands = candidates |> List.filter (fun f -> inThis f.Id)
                if not cands.IsEmpty then
                    let mySpecs = specMap |> Map.toList |> List.filter (fun ((fid, _), _) -> inThis fid)
                    let countDecl (s: Set<IRId * (string * int64) list>) =
                        s |> Set.filter (fun (fid, _) -> inThis fid) |> Set.count
                    if mySpecs.IsEmpty then
                        eprintfn "[shape-spec] %s: %d candidate(s), 0 specialized" m.Name cands.Length
                    else
                        let perFunc =
                            mySpecs |> List.map (fun ((fid, _), s) -> (fid, s.Orig.Name))
                            |> List.groupBy id |> List.map (fun ((_, n), g) -> $"{n} x{g.Length}")
                        // Lambda clones are charged to the module owning the
                        // LAMBDA, which is where they are placed -- the same
                        // rule the spec counts follow.
                        let myLams =
                            lamMap.Keys |> Seq.filter (fun (lid, _) -> inThis lid) |> Seq.length
                        eprintfn "[shape-spec] %s: %d candidate(s), %d spec(s) [%s], %d lambda-clone(s), %d cap-decline(s), %d name-decline(s), %d recursive decline(s), %d round(s)"
                                 m.Name cands.Length mySpecs.Length (String.concat "; " perFunc) myLams
                                 (countDecl capDeclines) (countDecl nameDeclines)
                                 (recursiveDeclines |> Set.filter inThis |> Set.count) rounds)

    if Map.isEmpty specMap then
        reportCensus ()
        modules
    else

    // Materialize the copies. Param VarIds are deliberately NOT freshened
    // (unlike the HM specializer, which freshens and then must clone every
    // lifted lambda that captured a param to repair Captures.Id): the copy is
    // type-identical to the original at every VALUE position -- only Extent
    // fields differ -- so sharing VarIds keeps every lifted lambda the body
    // references, ORIGINAL or CO-SPECIALIZED, bound to exactly the parameters
    // it always was. That is what lets a clone carry its origin's
    // `Captures.Id` list over untouched.
    let materialize (s: ShapeSpec) : IRFuncDef =
        { s.Orig with
            Id = s.SpecId
            Name = s.SpecName
            Params = s.Orig.Params |> List.map (fun p -> { p with Type = shapeRewriteType s.Subst p.Type })
            RetType = shapeRewriteType (resultSubst s.Orig.Id s.Subst) s.Orig.RetType
            Captures = s.Orig.Captures |> List.map (fun c -> { c with Type = shapeRewriteType s.Subst c.Type })
            Body = rewriteLambdaRefs (Map.toList s.Subst) (rewriteCallSites (specBody s)) }

    /// A co-specialized kernel. Same shape as `materialize`, and same VarId
    /// rule for the same reason; the reference rewrite is keyed on the SAME
    /// signature, so a nested kernel resolves to the clone made for this copy.
    let materializeLambda (c: ShapeLambdaClone) : IRCallable =
        { c.LOrig with
            Id = c.LCloneId
            Name = c.LCloneName
            Params = c.LOrig.Params |> List.map (fun p -> { p with Type = shapeRewriteType c.LSubst p.Type })
            RetType = shapeRewriteType c.LSubst c.LOrig.RetType
            Captures = c.LOrig.Captures |> List.map (fun cp -> { cp with Type = shapeRewriteType c.LSubst cp.Type })
            Body = rewriteLambdaRefs (Map.toList c.LSubst) (rewriteCallSites (lamBody c)) }

    // PLACEMENT IS PART OF CORRECTNESS, not cosmetics. Codegen interleaves
    // bindings and functions in IRId order; every function
    // `computeMainLocalFuncIds` classifies as main-local is a `std::function`
    // LOCAL inside main() with no forward declaration, so a copy carrying a
    // fresh (largest) id sorts AFTER the call sites this pass just rewrote to
    // it -- a scope error. The copy is placed immediately after its origin
    // here, keyed by the ORIGIN's id (IRModule.DerivedFuncOrigins), so it
    // lands at exactly its origin's program point and is visible to precisely
    // the call sites the origin was.
    // The copy lands in the module that DEFINES the origin, which is what makes
    // the rule survive going cross-module: the merged emission stream keys a
    // derived id on its origin's, so B's copy sits at B's program point even
    // though A's call site is what asked for it.
    // A lambda clone obeys the identical rule against ITS origin, the lambda --
    // and that is enough for the spec that references it, without a second
    // argument. The spec is emitted at its own origin `f`'s program point; `f`
    // already referenced the lambda, so wherever `f` is in scope the lambda is
    // too, and the clone sits immediately after the lambda.
    let specsByOrigin =
        specMap |> Map.toList |> List.map snd |> List.groupBy _.Orig.Id |> Map.ofList
    let lamsByOrigin =
        lamMap.Values |> List.ofSeq |> List.groupBy _.LOrig.Id |> Map.ofList
    let rewritten =
        modules |> List.map (fun modul ->
            let newFunctions =
                modul.Functions
                |> List.collect (fun f ->
                    let f' = { f with Body = rewriteCallSites f.Body }
                    let specCopies =
                        match Map.tryFind f.Id specsByOrigin with
                        | Some specs -> specs |> List.map materialize
                        | None -> []
                    let lamCopies =
                        match Map.tryFind f.Id lamsByOrigin with
                        | Some clones -> clones |> List.map materializeLambda
                        | None -> []
                    f' :: (specCopies @ lamCopies))
            let newBindings = modul.Bindings |> List.map (fun b -> { b with Value = rewriteCallSites b.Value })
            let derivedOrigins =
                let withSpecs =
                    specMap
                    |> Map.toList
                    |> List.fold (fun acc (_, s) ->
                        if newFunctions |> List.exists (fun f -> f.Id = s.SpecId)
                        then Map.add s.SpecId s.Orig.Id acc else acc) modul.DerivedFuncOrigins
                lamMap.Values
                |> Seq.fold (fun acc c ->
                    if newFunctions |> List.exists (fun f -> f.Id = c.LCloneId)
                    then Map.add c.LCloneId c.LOrig.Id acc else acc) withSpecs
            { modul with
                Functions = newFunctions
                Bindings = newBindings
                DerivedFuncOrigins = derivedOrigins })

    // A COMPILER-MADE origin every call site has now left is dead. When the
    // origin is itself a copy some earlier pass minted (an HM specialization,
    // which a materialized caret's `__<op>_inferred_n` extents make the usual
    // case: `rowsums(x: T^2)` -> `rowsums_HM_..._double` -> its `_shape_...`
    // copy), nothing but this program's own call sites could ever name it,
    // and once all of them were rewritten to the shaped copy the unshaped one
    // was still emitted beside it -- a whole dead function in the C++, with
    // `.extents[d]` loop bounds nobody runs. Source-declared functions are
    // left alone, exactly as an uncalled declaration always is; so is any
    // copy still referenced (a call this pass declined, a kernel
    // value), since only references from OTHER definitions -- a copy that
    // only calls itself is dead too -- and from bindings count.
    let derivedIds =
        modules |> List.fold (fun acc m -> m.DerivedFuncOrigins |> Map.fold (fun a k _ -> Set.add k a) acc) Set.empty
    let deadCandidates =
        specsByOrigin |> Map.toSeq |> Seq.map fst |> Seq.filter (fun id -> Set.contains id derivedIds) |> Set.ofSeq
    if Set.isEmpty deadCandidates then
        reportCensus ()
        rewritten
    else
    // To a FIXPOINT (N20): a candidate referenced only from another dead copy
    // is dead too -- `outer(x: T^2) = rowsums(x * 2.0)` left the unshaped
    // `rowsums_HM_..._double` called only by the unshaped `outer_HM_...`, which
    // the first round pruned. References from a dead definition stop counting
    // once it is known dead; the set only grows, so this terminates.
    let refsOf =
        rewritten |> List.collect (fun m ->
            (m.Functions |> List.map (fun f -> (Some f.Id, Set.remove f.Id (collectVarRefsIR f.Body))))
            @ (m.Bindings |> List.map (fun b -> (None, collectVarRefsIR b.Value))))
    let rec grow (dead: Set<IRId>) =
        let referenced =
            refsOf
            |> List.choose (fun (owner, refs) ->
                match owner with
                | Some id when Set.contains id dead -> None
                | _ -> Some refs)
            |> Set.unionMany
        let dead' = Set.difference deadCandidates referenced
        if dead' = dead then dead else grow dead'
    let dead = grow Set.empty
    reportCensus ()
    if Set.isEmpty dead then rewritten
    else
        rewritten |> List.map (fun m ->
            { m with Functions = m.Functions |> List.filter (fun f -> not (Set.contains f.Id dead)) })

/// Single-module entry point, for callers that hold one `IRModule` rather than
/// a whole program. The lowering pipeline uses the plural form -- a program's
/// modules must be handed over TOGETHER or a cross-module call site cannot see
/// the definition it wants specialized.
let shapeMonomorphizeModule (modul: IRModule) (builder: IRBuilder) : IRModule =
    match shapeMonomorphizeModules [modul] builder with
    | [m] -> m
    | _ -> modul

/// A LOCAL NAME OF A LAMBDA NAMES ONE LAMBDA. The copies of a generic function (one per element type, one per shape)
/// share the ids of its lets, while a lambda bound in it (`let k = lambda(a, b) -> ..`) has a clone of its own per copy.
/// Such a let is resolved to its lambda through one table for the whole program, by the let's id, so a fold of one copy
/// ran the kernel of another: `(Float64, Int64)` pairs folded through an Int32 kernel (wrong values), or a C++ error
/// where the kernel captured the row. Every copy but the first gets a let of its own, renamed through the closures that
/// capture it.
let separateLocalCallables (modules: IRModule list) (builder: IRBuilder) : IRModule list =
    let funcs = modules |> List.collect _.Functions |> List.map (fun f -> (f.Id, f)) |> Map.ofList
    let localNames (f: IRFuncDef) : (IRId * IRId) list =
        let acc = System.Collections.Generic.List<IRId * IRId>()
        iterIRExpr (fun e ->
            match e with
            | IRLet (id, IRVar (target, _), _) when funcs.ContainsKey target -> acc.Add((id, target))
            | _ -> ()) f.Body
        List.ofSeq acc
    let named = funcs |> Map.map (fun _ f -> localNames f)
    let ambiguous =
        named |> Map.toList |> List.collect snd |> List.groupBy fst
        |> List.filter (fun (_, uses) -> (uses |> List.map snd |> List.distinct).Length > 1)
        |> List.map fst |> Set.ofList
    if ambiguous.IsEmpty then modules
    else
        let kept = System.Collections.Generic.HashSet<IRId>()
        let separated =
          modules |> List.map (fun m ->
            let clones = System.Collections.Generic.List<IRFuncDef>()
            let origins = System.Collections.Generic.List<IRId * IRId>()
            let freshMut = System.Collections.Generic.List<IRId>()
            let onFresh (fresh: IRId) (original: IRId) = if m.LetMutBinders.Contains original then freshMut.Add fresh
            let functions =
                m.Functions |> List.map (fun f ->
                    let own = named[f.Id] |> List.map fst |> List.distinct |> List.filter ambiguous.Contains
                    // (`Add` answers whether an earlier copy had it)
                    let again = own |> List.filter (fun id -> not (kept.Add id))
                    if again.IsEmpty then f
                    else
                        let renames =
                            again |> List.map (fun id ->
                                let fresh = builder.FreshId()
                                onFresh fresh id
                                (id, (fresh, $"__v{fresh}")))
                            |> Map.ofList
                        let (body, made) = rebindThroughClosuresWith onFresh builder (fun id -> Map.tryFind id funcs) renames f.Body
                        // (a clone is emitted where the copy that uses it is)
                        let origin = Map.tryFind f.Id m.DerivedFuncOrigins |> Option.defaultValue f.Id
                        for c in made do
                            clones.Add c
                            origins.Add ((c.Id, origin))
                        { f with Body = body })
            { m with
                Functions = functions @ List.ofSeq clones
                LetMutBinders = freshMut |> Seq.fold (fun acc id -> Set.add id acc) m.LetMutBinders
                DerivedFuncOrigins = origins |> Seq.fold (fun acc (c, o) -> Map.add c o acc) m.DerivedFuncOrigins })
        // A closure cloned for its copy has lost its only user, and still captures the name that now belongs to the first
        // copy: it goes, and with it what only it named. So does a closure over such a name that nothing used before (the
        // shape pass leaves the closure it copied).
        let refsWithout (gone: Set<IRId>) (ms: IRModule list) : Set<IRId> =
            ms |> List.collect (fun m ->
                (m.Functions |> List.filter (fun f -> not (gone.Contains f.Id)) |> List.map (fun f -> Set.remove f.Id (collectVarRefsIR f.Body)))
                @ (m.Bindings |> List.map (fun b -> collectVarRefsIR b.Value)))
            |> Set.unionMany
        let mayGo =
            let overName = funcs |> Map.filter (fun _ f -> f.Captures |> List.exists (fun c -> ambiguous.Contains c.Id)) |> Map.toList |> List.map fst
            Set.union (Set.ofList overName) (refsWithout Set.empty modules |> Set.filter funcs.ContainsKey)
        let rec unused (gone: Set<IRId>) : Set<IRId> =
            let next = Set.difference mayGo (refsWithout gone separated)
            if next = gone then gone else unused next
        let gone = unused Set.empty
        if gone.IsEmpty then separated
        else separated |> List.map (fun m -> { m with Functions = m.Functions |> List.filter (fun f -> not (gone.Contains f.Id)) })
