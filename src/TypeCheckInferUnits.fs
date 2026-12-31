// The type checker's unit and arithmetic RESULT rules, outside the inference chain (cleanup round 2, K5): the
// scalar and array result types of the arithmetic operators, the unit algebra of operators, intrinsics and kernel
// bodies, the enum-key casts, and resolveTypedExpr(Deep). Nothing here calls back into TypeCheckInfer's recursive core,
// so these functions take no entry points; the chain calls them directly.
module Blade.TypeCheckInferUnits

open Blade.Ast
open Blade.IR
open Blade.IRLoopStructure
open Blade.IRStorage
open Blade.IRLift
open Blade.IRMono
open Blade.IRPrint
open Blade.IRValidate
open Blade.Types
open Blade.TypedAst
open Blade.Unify
open Blade.TypeEnv
open Blade.Zonk
open Blade.TypeCheckIde
open Blade.TypeLower
open Blade.TypeCheckSupport
open Blade.TypedBuilder

/// The type of a value of the EnumIdx a type NAME names: an integer one's
/// ordinal carrier, a string one's text. None when `name` is no EnumIdx.
let enumValueTypeOf (env: TypeEnv) (name: string) : IRType option =
    // (its IDENTITY, D11: an imported `R` is `Lib.R` however the module spells it)
    let name = match lookupTypeDef name env with Some (TDIEnumIdx (ident, _, _, _)) -> ident | _ -> name
    if (intEnumKeysOfTag env name).IsSome then Some (IRTIdxTagged (IRTScalar ETInt64, IRefNamed name))
    elif (textEnumLabelsOfTag env name).IsSome then Some (IRTIdxTagged (IRTScalar ETString, IRefNamed name))
    else None

/// ...the same for an array's ELEMENT type, when its cells are such values.
let enumValueTypeOfElem (env: TypeEnv) (elem: IRType) : IRType option =
    match IR.stripUnits (env.Shared.Subst.Resolve elem) with
    // (the cell's own type: 32 bits wide under `Nat32<R>`, G825)
    | IntTaggedIndex name as held when (intEnumKeysOfTag env name).IsSome -> Some held
    | IRTIdxTagged (IRTScalar ETString, IRefNamed name) when (textEnumLabelsOfTag env name).IsSome -> enumValueTypeOf env name
    | _ -> None

/// R3 (deep review; the D2 ruling): a value of an INTEGER EnumIdx `R` is one
/// of R's keys, represented as its POSITION. True when `t` is such a value
/// (`R` itself, resolved through the substitution).
let rec intEnumValueType (env: TypeEnv) (t: IRType) : bool =
    match IR.stripUnits (env.Shared.Subst.Resolve t) with
    | IntTaggedIndex tag -> (intEnumKeysOfTag env tag).IsSome
    | _ -> false

/// Is `t` a value of an integer EnumIdx whose keys are not its positions (one
/// where the value held and the value meant differ), with the type's keys?
and keyedEnumType (env: TypeEnv) (t: IRType) : (string * int64 list) option =
    match IR.stripUnits (env.Shared.Subst.Resolve t) with
    | IntTaggedIndex tag ->
        intEnumKeysOfTag env tag |> Option.filter (keysArePositions >> not) |> Option.map (fun ks -> (tag, ks))
    | _ -> None

/// Would reading a value of type `have` as `want` read such a value as a
/// `Nat<_>` integer INSIDE an array, a tuple or a function type? unify lets the
/// wildcard meet any tag; only a scalar has a place to produce the written value.
and wildcardHidesKeys (env: TypeEnv) (want: IRType) (have: IRType) : bool =
    let rec hides (w: IRType) (h: IRType) =
        match IR.stripUnits (env.Shared.Subst.Resolve w), IR.stripUnits (env.Shared.Subst.Resolve h) with
        | ArrayElem wa, ArrayElem ha -> hides wa.ElemType ha.ElemType
        | IRTTuple ws, IRTTuple hs when ws.Length = hs.Length -> List.exists2 hides ws hs
        | FuncElem (ws, wr), FuncElem (hs, hr) when ws.Length = hs.Length ->
            List.exists2 (fun a b -> hides a b || hides b a) (wr :: ws) (hr :: hs)
        | IRTIdxTagged (_, IRefAny), _ -> (keyedEnumType env h).IsSome
        | _ -> false
    hides want have

/// Does an operand hand its kernel such values: its element, or a coordinate
/// of the range it is?
and feedsEnumKeys (env: TypeEnv) (at: IRArrayType) : bool =
    let cells =
        if at.IsVirtual then at.IndexTypes |> List.collect (iterationComponentTypes env)
        else [ at.ElemType ]
    cells |> List.exists (fun t -> (keyedEnumType env t).IsSome)

/// A typed value of an integer EnumIdx, OBSERVED: `Int64(t)`, the key (zonk
/// reads it off the position). Anything else -- and a literal, whose R type
/// comes from its context -- is returned as it is.
and observeEnumKeyTyped (env: TypeEnv) (t: TypedExpr) : TypedExpr =
    if intEnumValueType env t.Type && not t.Kind.IsTExprLit then
        mkTypedSpan (TExprUnaryOp (OpCast "Int64", t)) (IRTScalar ETInt64) t.Span
    else t

/// ...a DENSE array of them: every slot a plain (IxKPlain, unsymmetric) index
/// -- the storage the fused fold terminal and prodsum are built for. A
/// compound, sparse, ragged or grouped array of R values is not (lead review
/// of R3: the deferred key map over a compound reached BL7004 in the back
/// end, prodsum over one BL9002).
and intEnumDenseArrayType (env: TypeEnv) (t: IRType) : bool =
    match IR.stripUnits (env.Shared.Subst.Resolve t) with
    | ArrayElem at ->
        intEnumValueType env at.ElemType
        && at.IndexTypes |> List.forall (fun ix -> ix.IxKind = IxKPlain && ix.Symmetry = SymNone)
    | _ -> false

/// R13 (deep review): the STORAGE classes `prodsum` has no loop for. Its
/// emitters walk an operand as a dense rank-1 buffer (`.extents[0]` and
/// `[t]`); a compound selection (`compound(data, mask)`, any mask rank) and a
/// sparse array (`sparse(values, keys)`, a `range<SparseIdx<K>>` map) are
/// tabulated storage -- `Compound<T, R>` / `Sparse<T, R>` in the C++ lane,
/// neither of which has either -- so prodsum over one of them, as any operand
/// and at any element type, failed in g++ (BL9002). Keyed on the slot's
/// storage FAMILY (`IR.IxCompound`, which groups exactly those IxKinds), not on
/// how the operand is spelled: a let, a capture in a kernel, an operand beside
/// a dense one. Ragged and grouped rows are NOT in it: a row of either is a
/// dense run of cells, and prodsum over one is built (sql-group-by/071). The
/// answer names the storage, for the message.
and prodsumUnbuiltStorage (env: TypeEnv) (t: IRType) : string option =
    match IR.stripUnits (env.Shared.Subst.Resolve t) with
    | ArrayElem at ->
        at.IndexTypes |> List.tryPick (fun ix ->
            match ix with
            | IxCompound -> Some (if ix.IxKind = IxKSparse then "sparse" else "compound")
            | _ -> None)
    | _ -> None

/// ...and an ARRAY of them (any rank).
and intEnumArrayType (env: TypeEnv) (t: IRType) : bool =
    match IR.stripUnits (env.Shared.Subst.Resolve t) with
    | ArrayElem at -> intEnumValueType env at.ElemType
    | _ -> false

/// `Int64(e)`: the spelling that OBSERVES a value of an integer EnumIdx -- its
/// key (an array of them: each cell's key, the lifted cast). Built only where
/// the checker already knows `e` is one (the cast's own arm and zonk read the
/// key off the position, Zonk.intEnumEdges). A user binding named `Int64`
/// shadows the cast head, so the callers decline then.
and enumKeyCastAst (e: Expr) : Expr =
    let sp = e.Span
    mkExpr sp (ExprApp (mkExpr sp (ExprVar "Int64"), [ e ]))

/// The DEFERRED twin for a fold operand: `method_for(e) <@> lambda(c) ->
/// Int64(c)`, which the fold consumes as its fused terminal (no stored
/// temporary; the operand is read where the fold reads it, as before).
and enumKeyMapAst (env: TypeEnv) (e: Expr) : Expr =
    let sp = e.Span
    let pn = $"__ekv{env.Shared.Builder.FreshId()}"
    let p : LambdaParam = { Name = pn; Type = None; Default = None; NameSpan = noSpan }
    mkExpr sp (ExprBinOp (Elementwise, OpApply, mkExpr sp (ExprMethodFor [ e ]),
                          mkExpr sp (ExprLambda ([ p ], None, enumKeyCastAst (mkExpr sp (ExprVar pn))))))

/// Unit soundness of a fold, checked at the rank-1 reduce site. `reduce`
/// types its result as the array's ELEMENT type, right only if the kernel
/// PRESERVES the element's unit signature: folding n meters through `+`
/// gives meters (holds), through `*` gives meters^n (a grade that varies
/// with the EXTENT, no fixed signature). `+`/`-` are unit-endomorphic and
/// pass; `*`/`/` over a dimensioned element reject. (min/max are the other
/// textbook endomorphic members but exist only as bounded-type keywords,
/// not callable, so no kernel can name them; docs/features/sql.md's T x T
/// -> T fold kernel is exactly this restriction.)
///
/// The kernel's own ARROW can't answer this: sections are typed as strict
/// endomorphisms `(tau,tau)->tau` after the caller unifies params with the
/// element type, so every arrow says "unit-preserving" by construction.
/// Recompute the real signature instead (section: per-op unit table; lambda:
/// kernel-body walk with params already unified). A dimensionless element is
/// unconstrained (the `*`-fold escape hatch); a kernel whose form the walk
/// cannot read (named function, captured value) is left alone.
and reduceKernelUnitCheck (env: TypeEnv) (tKernel: TypedExpr) (elemTy: IRType) : TypeResult<unit> =
    notePinnedParamUnits env (resolveTypedExpr env tKernel) [ elemTy; elemTy ]
    foldKeepsUnit env Map.empty tKernel (IR.getUnits (env.Shared.Subst.Resolve elemTy))

/// Does the fold kernel `tKernel` give back the unit of the cells it folds? Asked
/// where the fold is typed, and again by the unit walk (kernelBodyUnits), where
/// the cells' unit is one an enclosing parameter decides. `bound` holds what the
/// walk knows of the names around it.
and foldKeepsUnit (env: TypeEnv) (bound: Map<IRId, UnitSig option>) (tKernel: TypedExpr) (cell: UnitSig option) : TypeResult<unit> =
    match cell with
    | Some eu when not (Map.isEmpty (unitNormalize eu).Dims) ->
        let kernelUnits =
            match (resolveTypedExpr env tKernel).Kind with
            | TExprSection op -> Some (unitRulesForOp op (Some eu) (Some eu))
            | TExprLambda info ->
                Some (plainParamsMeet env bound info.Params (info.Params |> List.map (fun _ -> UnitLeaf cell)) info.Body |> Result.bind (fun () ->
                      kernelBodyUnits env (info.Params |> List.fold (fun m p -> Map.add p.VarId (Some eu) m) bound) info.Body))
            // (a function by name, or the one a call passed: `fold((*), xs)`)
            | _ ->
                match calledUnits env bound tKernel [ None; None ] [ UnitLeaf cell; UnitLeaf cell ] with
                | Ok (Some (Some u)) -> Some (Ok (Some u))
                | Ok _ -> None
                | Error e -> Some (Error e)
        match kernelUnits with
        | None when env.ConvertsNothing -> notFollowed "a fold by a function whose units are not known" |> Result.map ignore
        | None -> Ok ()
        | Some computed ->
            computed |> Result.bind (fun ku ->
                let preserves =
                    match ku with
                    // Magnitude counts as part of "preserves": a fold is
                    // typed at its element's signature, so a kernel that
                    // returned a different magnitude would mislabel the
                    // accumulator with no factor anywhere to fix it.
                    | Some u -> (unitCompatible u eu && unitSameScale u eu) || recordUnitDemand u eu
                    | None -> false
                if preserves then Ok ()
                else
                    Error (UnitMismatch (
                                "reduce kernel (a fold is typed at its element's unit, so the kernel must preserve that unit -- `+` and `-` do; `*` and `/` do not, since folding n of them yields a grade that depends on the extent)",
                                ppUnitSig eu,
                                (match ku with Some u -> ppUnitSig u | None -> "dimensionless"))))
    | _ -> Ok ()

/// Rule 7 (round 6): a SAME-CLASS cast of a literal-only operand, or of an
/// array-literal nest whose every leaf is literal-only, is the operand
/// RETYPED to the cast's width (a scalar keeps a cast node that converts
/// nothing; an array literal is rebuilt at the width). None otherwise.
and castOfLiteralOnly (env: TypeEnv) (span: Span) (target: ElemType) (tArg: TypedExpr) : TypedExpr option =
    let subst = env.Shared.Subst
    let cls = litClassOf target
    let rec retypeElemDeep (t: IRType) =
        match subst.Resolve t with
        | ArrayElem a -> mkArrayLike { a with ElemType = retypeElemDeep a.ElemType }
        | IRTScalar et when litClassOf et = cls -> IRTScalar target
        | r -> r
    let rec nest (e: TypedExpr) : TypedExpr option =
        match e.Kind with
        | TExprArrayLit (elems, arrTy) when not elems.IsEmpty ->
            let elems' = elems |> List.map nest
            if elems' |> List.forall Option.isSome then
                let arrTy' =
                    match retypeElemDeep (mkArrayLike arrTy) with
                    | ArrayElem a -> a
                    | _ -> arrTy
                Some { e with Kind = TExprArrayLit (elems' |> List.map Option.get, arrTy'); Type = retypeElemDeep e.Type }
            else None
        | TExprArrayLit _ -> None
        | _ ->
            match literalOnlyElem subst e with
            | Some le when litClassOf le = cls -> retypeLiteralOnly subst target e
            | _ -> None
    if cls < 0 then None
    else
        ignore span
        nest tArg

and inferArithScalar (env: TypeEnv) (mode: BinOpMode) (op: BinOp) (tL: TypedExpr) (tR: TypedExpr) (lRes: IRType) (rRes: IRType) (isZipOp: bool) : TypeResult<TypedExpr> =
    // An exponent is a PURE NUMBER, and so is a base under an exponent that is no
    // literal integer (pureNumberOperand; G773).
    let resolved (t: TypedExpr) = env.Shared.Subst.Resolve t.Type
    match op, IR.getUnits lRes, IR.getUnits rRes with
    | OpCaret, lu, ru when (lu.IsSome || ru.IsSome) ->
        pureNumberOperand env "the exponent of ^" ru tR |> Result.bind (fun tR ->
        (if (staticPowExponent tR).IsSome then Ok tL else pureNumberOperand env "the base of ^" lu tL) |> Result.bind (fun tL ->
        inferArithScalarAt env mode op tL tR (resolved tL) (resolved tR) isZipOp))
    | _ -> inferArithScalarAt env mode op tL tR lRes rRes isZipOp

and private inferArithScalarAt (env: TypeEnv) (mode: BinOpMode) (op: BinOp) (tL: TypedExpr) (tR: TypedExpr) (lRes: IRType) (rRes: IRType) (isZipOp: bool) : TypeResult<TypedExpr> =
    // (Literal width adaptation -- `a32 * 1.0` stays Float32, `i32 + 1`
    // is Int32 -- happened above, adaptLiteralOperands, in both
    // directions; this site also serves the array/scalar broadcast arm
    // above, whose synthesized kernel body re-enters inferBinOp.)
    // A monomorphic lambda's ordinary arithmetic operands must share a
    // numeric width too. Retain that equality before call literals choose a
    // default: a fixed Int64 x in x + y fixes y, and two open parameters give
    // adaptLiteralArgs one root on which to learn a non-literal argument.
    // No relation for ^ (its exponent is independent), shaped parameters,
    // signature variables, or literal-only partners.
    let openLambdaValue (te: TypedExpr) =
        match env.Shared.Subst.Resolve te.Type |> IR.stripUnits with
        | IRTInfer v when not (env.Shared.Subst.IsPolymorphicId v)
                          && (env.Shared.Subst.GetLiteralDefault v).IsNone
                          && (env.Shared.Subst.GetElemCast v).IsNone
                          && not (env.Shared.Subst.IsIndexDefault v)
                          && (env.Shared.Subst.GetArityConstraint v).IsNone
                          && (env.Shared.Subst.GetRankLowerBound v).IsNone -> Some v
        | _ -> None
    let openValueParam (te: TypedExpr) =
        openLambdaValue te |> Option.filter (fun v ->
            env.Shared.LetLambdaParamVars |> Seq.exists (fun p ->
                (env.Shared.Subst.Resolve (IRTInfer p) |> IR.stripUnits) = IRTInfer v))
    let fixedNumber (te: TypedExpr) =
        // (a partner with a UNIT says nothing here: fixing the parameter would fix
        // it dimensionless, and `log(x / scale)` then read as a log of 1 / meters)
        if (literalOnlyElem env.Shared.Subst te).IsSome || (IR.getUnits (env.Shared.Subst.Resolve te.Type)).IsSome then None
        else
            match env.Shared.Subst.Resolve te.Type with
            | IRTScalar (ETInt32 | ETInt64 | ETNat32 | ETNat64 | ETFloat32 | ETFloat64 | ETComplex64 | ETComplex128) as t -> Some t
            | _ -> None
    if mode = Elementwise && (match op with OpAdd | OpSub | OpMul | OpDiv | OpMod | OpMinMax -> true | _ -> false) then
        // Two open PARAMETERS of one lambda have ONE RANK, as the two
        // variables of a declaration do (below): an inline kernel's
        // `reduce(a * b, (+))` made only `a` the row, and `b` was then bound to
        // a cell. The rank alone: their units and element types may differ
        // (`mass * speed`), so the link is settled when the body is typed
        // (TypeCheckSupport.settleLambdaRankLinks), not by unifying here. A
        // captured value (an outer kernel's cell) or a local scalar (a row's
        // mean, whose variable is the row's ELEMENT) broadcasts: no link.
        (if env.InLambdaBody then
            // (a cast of an open value links what it is a cast of)
            let linked (te: TypedExpr) =
                match openLambdaValue te, IR.stripUnits (env.Shared.Subst.Resolve te.Type) with
                | Some v, _ -> Some v
                | None, IRTInfer v when not (env.Shared.Subst.IsPolymorphicId v) && not (env.Shared.Subst.ShapeSources v).IsEmpty -> Some v
                | _ -> None
            match linked tL, linked tR with
            | Some l, Some r when l <> r ->
                let isOf (v: int) (p: int) = (env.Shared.Subst.Resolve (IRTInfer p) |> IR.stripUnits) = IRTInfer v
                // (a projection stands for the parameter it is of: `real(a) * imag(b)`, G1115)
                let rec ofParam (fuel: int) (ps: int list) (v: int) : int option =
                    if List.exists (isOf v) ps then Some v
                    elif fuel = 0 then None
                    else
                        env.Shared.Subst.ShapeSources v |> List.tryPick (fun s ->
                            match env.Shared.Subst.Resolve (IRTInfer s) |> IR.stripUnits with
                            | IRTInfer leaf when leaf <> v -> ofParam (fuel - 1) ps leaf
                            | _ -> None)
                env.LambdaParamVars
                |> List.tryPick (fun ps -> Option.map2 (fun a b -> struct (a, b)) (ofParam 8 ps l) (ofParam 8 ps r))
                |> Option.iter (fun (struct (a, b)) -> if a <> b then env.Shared.LambdaRankLinks.Add(struct (a, b)))
            | _ -> ())
        match openValueParam tL, openValueParam tR with
        | Some l, Some r when l <> r -> unify env.Shared.Subst (IRTInfer l) (IRTInfer r) |> ignore
        | Some l, _ -> fixedNumber tR |> Option.iter (fun t -> unify env.Shared.Subst (IRTInfer l) t |> ignore)
        | _, Some r -> fixedNumber tL |> Option.iter (fun t -> unify env.Shared.Subst (IRTInfer r) t |> ignore)
        | _ -> ()
    // TWO GENERIC VARIABLES MIXED BY ARITHMETIC are ONE variable
    // (formalism 2.4: there is no promotion type in signatures, so
    // the signature names one variable and the caller converts).
    // The promotion rules below answer the LEFT variable for `x + y`
    // over `x: T, y: U` (or two unannotated parameters), so an
    // instance `T = Int64, U = Float64` typed the Float64 sum Int64
    // (g++ refused the narrowing, BL9002, or the value truncated).
    // Unifying them makes each call give both operands one type, and
    // the arguments must agree EXACTLY (firstAbstractVarConflict):
    // `add(2.5, 1)` and `add(1, 2.5)` are both refused at the call,
    // literals included -- the caller converts. Only
    // bare generic variables that an instance makes scalars or
    // arrays alike (no caret, no rank bound -- those are shaped by
    // the paths above) and no literal's own variable; a comparison
    // mixes nothing into its Bool result.
    //
    // NOT `^`: its exponent is POLYMORPHIC (formalism 2.4) -- an
    // integer exponent keeps the base's type (repeated squaring), a
    // floating one is a floating pow -- so `pw(x, n) = x ^ n` keeps two
    // variables, is typed as the base's, and each call is judged by
    // GOPowExponent (an exponent that would promote the base away --
    // a Float64 exponent of an Int64 base -- is refused at the base).
    (if mode = Elementwise && op = OpCaret then
        let genVar (t: IRType) =
            match env.Shared.Subst.Resolve (IR.stripUnits t) |> IR.stripUnits with
            | IRTInfer vid when env.Shared.Subst.IsPolymorphicId vid
                                && (env.Shared.Subst.GetLiteralDefault vid).IsNone -> Some vid
            | _ -> None
        // A CONCRETE base beside a generic exponent (`2.0 ^ n`): typed
        // as the base, so the exponent must not promote it.
        let concreteElem (t: IRType) =
            match IR.stripUnits (env.Shared.Subst.Resolve t) with
            | IRTScalar (ETInt32 | ETInt64 | ETNat32 | ETNat64 | ETFloat32 | ETFloat64 | ETComplex64 | ETComplex128 as et) -> Some et
            | ArrayElem arr ->
                (match IR.stripUnits (env.Shared.Subst.Resolve arr.ElemType) with
                 | IRTScalar (ETInt32 | ETInt64 | ETNat32 | ETNat64 | ETFloat32 | ETFloat64 | ETComplex64 | ETComplex128 as et) -> Some et
                 | _ -> None)
            | _ -> None
        match env.CurrentGenericObligations with
        | Some acc when typesDeclarationBody env ->
            (match genVar tL.Type, genVar tR.Type, concreteElem tL.Type with
             | Some b, Some e, _ when b <> e -> acc.Add(GOPowExponent (b, e))
             | None, Some e, Some be -> acc.Add(GOPowBase (e, be))
             | _ -> ())
        | _ -> ()
     elif mode = Elementwise then
        let isArithOp =
            match op with
            | OpAdd | OpSub | OpMul | OpDiv | OpMod | OpMinMax -> true
            | _ -> false
        let genVar (t: IRType) =
            match env.Shared.Subst.Resolve (IR.stripUnits t) |> IR.stripUnits with
            | IRTInfer vid when env.Shared.Subst.IsPolymorphicId vid
                                && (env.Shared.Subst.GetLiteralDefault vid).IsNone
                                && (env.Shared.Subst.GetArityConstraint vid).IsNone
                                && (match env.Shared.Subst.GetRankLowerBound vid with
                                    | Some k -> k < 1
                                    | None -> true) -> Some vid
            | _ -> None
        // A COMPARISON between two generic parameter variables (`a > b`
        // over `a: T, b: U`) meets them exactly as the arithmetic twin
        // below does: one variable, so two arrays of different rank are
        // refused at the call (they share no elementwise shape), and a
        // scalar beside an array is the call's elementwise lift.
        (match op with
         | OpEq | OpNeq | OpLt | OpLe | OpGt | OpGe | OpAnd | OpOr
                when env.CurrentGenericObligations.IsSome && typesDeclarationBody env ->
             (match genVar tL.Type, genVar tR.Type with
              | Some a, Some b when a <> b
                                   && (env.Shared.Subst.GetElemCast a).IsNone && (env.Shared.Subst.GetElemCast b).IsNone
                                   && not (recordOwnBesideEnclosing env op a b) ->
                  unify env.Shared.Subst (IRTInfer a) (IRTInfer b) |> ignore
              | _ -> ())
         | _ -> ())
        if isArithOp then
            match genVar tL.Type, genVar tR.Type with
            | Some a, Some b when a <> b ->
                if not (recordOwnBesideEnclosing env op a b) then
                    unify env.Shared.Subst (IRTInfer a) (IRTInfer b) |> ignore
            | _ ->
            // Two generic variables the arm above cannot make one --
            // a caret `T^k` stands for its whole array, so `a + b`
            // over `a: T^1, b: U^1` keeps two variables (their extents
            // and index structure may differ) and is typed as the
            // LEFT one. Their ELEMENTS still meet, and must agree
            // exactly at every call (GOElemAgree): an Int64 and a
            // Float64 array typed the Float64 sum Int64 (BL9002), an
            // Int32 and an Int64 one wrapped. Recorded only while the
            // declaration's body is checked, for parameter variables
            // (polymorphic, no literal's own).
            // A variable a PARAMETER is declared as (CurrentSignature
            // ends with the return type, which is no argument).
            let paramTop (vid: int) =
                currentParamTypes env
                |> List.exists (fun t ->
                    match env.Shared.Subst.Resolve (IR.stripUnits t) |> IR.stripUnits with
                    | IRTInfer r -> r = vid
                    | _ -> false)
            let anyGenVar (t: IRType) =
                match env.Shared.Subst.Resolve (IR.stripUnits t) |> IR.stripUnits with
                | IRTInfer vid when env.Shared.Subst.IsPolymorphicId vid
                                    && (env.Shared.Subst.GetLiteralDefault vid).IsNone
                                    && paramTop vid -> Some vid
                | _ -> None
            match env.CurrentGenericObligations, anyGenVar tL.Type, anyGenVar tR.Type with
            | Some acc, Some a, Some b when a <> b ->
                let opName =
                    match op with
                    | OpAdd -> "+" | OpSub -> "-" | OpMul -> "*" | OpDiv -> "/"
                    | OpMod -> "%" | OpMath2 n -> n | _ -> "^"
                acc.Add(GOElemAgree (a, b, opName))
            | _ -> ())
    // env.Shared.Builder: inferArithType mints fresh index-type ids for a
    // synthesized outer-product result (same allocator deduceOutputType
    // uses for the method_for output type).
    //
    // An OUTER op is typed on the RESOLVED operands: a caret operand
    // the demand above just shaped still carries its bare variable on
    // the typed node, and the outer rule read that as a non-array and
    // answered the left variable -- rank 1 for `a [*] b` over two
    // `T^1` parameters. (Elementwise keeps the node types: its
    // array-producing arms already read `lRes`/`rRes` above.)
    let lArith, rArith =
        if mode = Outer then env.Shared.Subst.Resolve tL.Type, env.Shared.Subst.Resolve tR.Type
        else tL.Type, tR.Type
    // An operand whose unit is still open: so is the result's (opUnitsAt), and the
    // operand types go in without their units.
    let openUnits = opUnitsAt env op tL tR
    let lArith, rArith =
        if openUnits.IsSome then IR.dropElemUnits (env.Shared.Subst.Resolve lArith), IR.dropElemUnits (env.Shared.Subst.Resolve rArith)
        else lArith, rArith
    inferArithType env.Shared.Builder mode op lArith rArith (Some tR) |> Result.bind (fun resTy0 ->
        // (A mixed-elem-type op was refused above -- BL3020, the
        // mixing rule -- so no implicit conversion reaches here.)
        // S1 SEAM 2 (docs/plan-kernel-body-materialization.md, M-B, the
        // concrete-operand triple). One operand is a real array, the
        // other an UNRESOLVED inference var -- the shape an enclosing
        // kernel's own parameter has while its body is being inferred
        // (`ws <@> lambda(w) -> { let e = exp <@> (w * ts); ... }`).
        // inferArithType's Elementwise table has no arm for that pair,
        // so it fell through to `| _ -> lBare` and handed back THE VAR
        // ITSELF as the product's type. Two things followed, both
        // wrong: the nested `<@>` saw a non-array operand, degraded it
        // to a rank-0 record, and typed `e` a scalar, so `prodsum(e,e)`
        // refused a value that is an array; and any consumer that DID
        // issue an array demand (prodsum, reduce) satisfied it by
        // binding the ALIASED var -- i.e. by making the enclosing
        // kernel's scalar parameter an array, which lowering then
        // emitted as a bogus zip over the parameter.
        //
        // The result SHAPE is knowable without settling which arm
        // applies: whether `w` turns out to be a scalar (broadcast) or
        // an array (zip), an elementwise op against a rank-r array
        // yields that same rank-r shape -- a zip requires the shapes to
        // agree. So stamp the shape and nothing else. The node stays a
        // plain TExprBinOp, so lowering still reads the RESOLVED
        // operands and picks broadcast or zip exactly as before.
        //
        // Element type follows the array operand, which is
        // `promoteElem`'s own answer when the other side carries no
        // information. A var that later resolves complex against a real
        // array is the pre-existing mixed real/complex promotion gap
        // (issue #18), not something this seam can settle -- and the
        // spelling that pins it (`i * w * ts`, complex first) already
        // reaches the resolved-scalar broadcast arm above.
        //
        // Narrow on purpose: only the case where inferArithType handed
        // back a bare VAR is repaired. `ts * w` (array on the LEFT)
        // already answers with the array -- `| _ -> lBare` happens to be
        // right in that orientation -- and is left untouched, wrapper
        // and all.
        //
        // A caret-shorthand `T^k` var counts as unresolved here TOO, and
        // this is what carries M-B inside a NAMED function body, where
        // materializeArityVar deliberately abstains so HM keeps the
        // signature var (see its note). `examples/lswosa.blade`'s
        // `hanning` ends `(s_sub * w / sqrt(scale)) |> compute` with
        // `s_sub: U^1` and `w` a concrete array: repairing the SHAPE
        // makes the function's return array-typed -- which is all the
        // caller's `reduce(sw, (+))` ever needed -- while `U` stays free
        // for the monomorphizer. Nothing is bound; only this node's own
        // type is stamped.
        //
        // AN OUTER PRODUCT WITH AN OPEN GENERIC OPERAND (D4): a pack
        // `head` (rank k, its instance's array) beside the recursive
        // call's still-open result (`head [*] outer(tail)`). Its rank
        // is rank(head) + rank(partner), which only an instance knows
        // -- the left-operand convention answered `head`'s own
        // variable, so every instance was typed rank k. Answer a fresh
        // variable, kept open (polymorphic) for monomorphization to
        // decide per instance (IRMono learns it from the specialized
        // body, outer rank = sum of ranks), with a rank lower bound
        // when either side is known to be an array.
        let outerOpenResult =
            if mode <> Outer then None
            else
                let leaf (t: IRType) = IR.stripUnits (env.Shared.Subst.Resolve t)
                let openVar (t: IRType) =
                    match leaf t with IRTInfer v -> Some v | _ -> None
                let polyOpen (t: IRType) =
                    match openVar t with
                    | Some v -> env.Shared.Subst.IsPolymorphicId v
                    | None -> false
                let arrayish (t: IRType) =
                    match leaf t with
                    | ArrayElem _ -> true
                    | IRTInfer v ->
                        (match env.Shared.Subst.GetArityConstraint v, env.Shared.Subst.GetRankLowerBound v with
                         | Some k, _ when k >= 1 -> true
                         | _, Some k when k >= 1 -> true
                         | _ -> false)
                    | _ -> false
                // ...or any open operand inside a PACK function's
                // body (a settled base, `Poly<Float64^1>`, gives a
                // concrete head beside the call's open result).
                let inPackBody =
                    env.CurrentSignature :: env.EnclosingSignatures
                    |> List.exists (List.exists (fun t -> (env.Shared.Subst.Resolve t).IsIRTPoly))
                if (openVar lArith).IsSome || (openVar rArith).IsSome then
                    if polyOpen lArith || polyOpen rArith || inPackBody then
                        match env.Shared.Subst.Fresh() with
                        | IRTInfer r as fresh ->
                            env.Shared.Subst.MarkPolymorphic r
                            if arrayish lArith || arrayish rArith then env.Shared.Subst.AddRankLowerBound(r, 1)
                            Some fresh
                        | t -> Some t
                    else None
                else None
        let resTy =
            match outerOpenResult with
            | Some t -> t
            | None ->
            arithResultType env resTy0 op mode lRes rRes tL tR isZipOp
        let resTy =
            match openUnits, env.Shared.Subst.Resolve resTy with
            // A variable known to be an array stays one: the intrinsics give a bare
            // variable its shape, and it says "open" by itself (unitsStillOpen).
            | Some _, (IRTInfer _ as v) when isKnownArrayVar env v -> v
            | Some u, t -> IR.unitAnnotate t u
            | None, _ -> resTy
        // A generic ELEMENT variable (an array parameter's cell, the
        // `reduce(row, (+))` of a `row: T^1`) beside a concrete real
        // scalar keeps the promotion rules' SCALAR result (`/ 2.0`
        // types Float64). That is exact only at the instances whose
        // element promotes to that scalar -- a complex row's quotient
        // is complex, and would reach g++ as a Complex128 in a
        // Float64 slot (BL9002) -- so record what each call must keep
        // true (GOBroadcastElem, judged per instance); the mixing
        // rule's own GOPromotion refuses the integer instances.
        (if mode = Elementwise && typesDeclarationBody env then
            match env.CurrentGenericObligations, binOpMixName op, IR.stripUnits (env.Shared.Subst.Resolve resTy) with
            | Some acc, Some opName, IRTScalar result when op <> OpCaret && result <> ETBool ->
                let elemVar (t: IRType) =
                    match IR.stripUnits (env.Shared.Subst.Resolve t) with
                    | IRTInfer v when env.Shared.Subst.IsPolymorphicId v && (env.Shared.Subst.GetElemCast v).IsNone
                                      && (env.Shared.Subst.GetLiteralDefault v).IsNone -> Some v
                    | _ -> None
                let partner (t: IRType) =
                    match IR.stripUnits (env.Shared.Subst.Resolve t) with
                    | IRTScalar et when et <> ETBool && et <> ETString -> Some et
                    | _ -> None
                (match elemVar tL.Type, partner tR.Type, elemVar tR.Type, partner tL.Type with
                 | Some v, Some p, _, _ | _, _, Some v, Some p -> acc.Add(GOBroadcastElem (v, opName, p, result))
                 | _ -> ())
            | _ -> ())
        // THE conversion seam. `*` and `/` need nothing: unitMul and
        // unitDiv fold the magnitudes into the result TYPE, so the
        // emitted code is untouched. Only the ops that require two
        // operands to share a magnitude bridge one at run time.
        //
        // The target is the result's own signature, so the factor is
        // judged by what the expression is supposed to BE -- which is
        // the annotation when there is one, and otherwise the left
        // operand (unitJoin's existing preference). Comparisons read
        // the left operand directly: their result is Bool and carries
        // no signature to aim at.
        let natural =
            match op with
            | _ when openUnits.IsSome -> None
            | OpAdd | OpSub | OpMod | OpMinMax -> IR.getUnits (env.Shared.Subst.Resolve resTy)
            | OpEq | OpNeq | OpLt | OpLe | OpGt | OpGe ->
                IR.getUnits (env.Shared.Subst.Resolve tL.Type)
            | _ -> None
        // An enclosing annotation names the magnitude the result is
        // SUPPOSED to be, so aim the operands straight at it: one
        // factor each, computed in the magnitude the programmer
        // chose. Guarded by unitCompatible, so an annotation of a
        // different DIMENSION never becomes a conversion -- it falls
        // back to the natural signature and rejects as it always did.
        let target =
            match env.UnitTarget, natural with
            | Some t, Some n when unitCompatible t n -> Some t
            | _ -> natural
        match target with
        | None -> Ok (mkTyped (TExprBinOp (mode, op, tL, tR)) resTy)
        | Some dst ->
            let ctx =
                match op with
                | OpAdd -> "addition" | OpSub -> "subtraction" | OpMod -> "remainder" | OpMath2 n -> n + "()"
                | _ -> "comparison"
            // The result now carries the magnitude actually computed
            // in, which is `dst` whenever an annotation redirected
            // it; leaving resTy at the natural join would label an
            // hours value as days. Comparisons keep resTy (Bool).
            let resTy' =
                match op, env.Shared.Subst.Resolve resTy with
                | (OpAdd | OpSub | OpMod | OpMinMax), IRTUnitAnnotated (inner, _) -> IRTUnitAnnotated (inner, dst)
                | _ -> resTy
            convertScaleTo env ctx dst tL |> Result.bind (fun tL' ->
            convertScaleTo env ctx dst tR |> Result.map (fun tR' ->
                mkTyped (TExprBinOp (mode, op, tL', tR')) resTy')))

and isKnownArrayVar (env: TypeEnv) (t: IRType) : bool =
    match IR.stripUnits t with
    | IRTInfer vid ->
        (match env.Shared.Subst.GetRankLowerBound vid, env.Shared.Subst.GetArityConstraint vid with
         | Some k, _ when k >= 1 -> true
         | _, Some k when k >= 1 -> true
         | _ -> false)
    | _ -> false

and arithResultType (env: TypeEnv) (resTy0: IRType) (op: BinOp) (mode: BinOpMode) (lRes: IRType) (rRes: IRType) (tL: TypedExpr) (tR: TypedExpr) (isZipOp: bool) : IRType =
    let unboundVar t = (IR.stripUnits t).IsIRTInfer
    let reshape (arr: IRArrayType) =
        match IR.getUnits resTy0 with
        | Some u -> mkArrayLike { arr with ElemType = IRTUnitAnnotated (IR.stripUnits arr.ElemType, u) }
        | None -> mkArrayLike arr
    // A VAR KNOWN TO BE AN ARRAY beside a scalar: a pack
    // element `head` that some call already demanded rank >= 1
    // of (the call judgment's rank lower bound -- `mean(head)`),
    // or a caret var. The promotion rules would answer the
    // SCALAR's type (`head - mean(head)` typed Float64 once
    // stats.mean returned a concrete Float64), and the enclosing
    // `* comoment_prod(tail)` then broadcast the wrong operand
    // (arity/031: `Array<double,1> * double` in g++). The
    // result is shaped like the var; its element stays the
    // var's (monomorphization substitutes it).
    let knownArrayVar = isKnownArrayVar env
    let isScalarTy (t: IRType) = (IR.stripUnits t).IsIRTScalar
    // A COMPARISON / LOGICAL op over a still-unshaped caret
    // var (`a > b` over two `T^1` parameters: neither side
    // pins a shape, so the demand above rightly declined and
    // the op stays deferred to lowerArrayBinOpsModule, which
    // after monomorphization co-iterates it with a Bool
    // kernel). The promotion rules answered the SCALAR
    // `Bool` -- so the function returned `bool` while its body
    // built an Array<bool>: g++ took the array's implicit
    // pointer conversion and printed `true` for an elementwise
    // result; the interpreter refused to print an array as a
    // scalar. Whichever way the other (unpinned) side
    // resolves -- a scalar broadcast or a zip partner -- the
    // result is a Bool array of the caret's exact rank, so say
    // so. Its axes are the abstract ones a `^k` annotation
    // mints (extents unknown here, read at run time); the
    // arithmetic twin needs none of this because its result
    // is the operand variable itself.
    let caretRank (t: IRType) =
        match IR.stripUnits t with
        | IRTInfer vid ->
            (match env.Shared.Subst.GetArityConstraint vid with
             | Some k when k >= 1 -> Some k
             | _ -> None)
        | _ -> None
    let isCmpOrLogical =
        match op with
        | OpEq | OpNeq | OpLt | OpLe | OpGt | OpGe | OpAnd | OpOr -> true
        | _ -> false
    let deferredBoolRank =
        if mode = Elementwise && isCmpOrLogical && IR.stripUnits resTy0 = IRTScalar ETBool then
            match caretRank lRes, caretRank rRes with
            // Two carets of DIFFERENT ranks share no
            // elementwise shape: claim none, and leave the
            // pair to the path that judges it.
            | Some k, Some j when k <> j -> None
            | Some k, _ | None, Some k -> Some k
            | None, None -> None
        else None
    // A nested function's own variable beside one of a declaration around it.
    let ownOfNested =
        match op, IR.stripUnits lRes, IR.stripUnits rRes with
        | (OpAdd | OpSub | OpMul | OpDiv | OpMod | OpMinMax), IRTInfer a, IRTInfer b
                when mode = Elementwise && a <> b
                     && env.Shared.Subst.IsPolymorphicId a && env.Shared.Subst.IsPolymorphicId b
                     && (caretRank lRes).IsNone && (caretRank rRes).IsNone -> ownBesideEnclosing env a b
        | _ -> None
    let abstractBoolArray (k: int) =
        let axes =
            List.init k (fun _ ->
                { Id = env.Shared.Builder.FreshId(); Rank = 1
                  Extent = IRParam ("?", 0, IRTNat None)
                  Symmetry = SymNone; Tag = None; IxKind = IxKPlain
                  Kind = SDimension; Dependencies = [] })
        mkArrayArrow axes (IRTScalar ETBool) None
    match deferredBoolRank with
    | Some k -> abstractBoolArray k
    | None ->
    match ownOfNested with
    | Some v ->
        (match IR.getUnits resTy0 with
         | Some u -> IRTUnitAnnotated (IRTInfer v, u)
         | None -> IRTInfer v)
    | None ->
    // A COMPARISON / LOGICAL op over a bare PARAMETER variable
    // (`function gt0(a: T^0, b: T^0) = a > b`; `T^0` is `T`,
    // which an array instantiates whole). The promotion rules
    // answered the scalar Bool, so an all-array call returned
    // `bool` while the body built an Array<bool> -- the
    // compiled program printed `true`. Comparison is
    // elementwise at every rank (formalism 6.1, 15.6; the D1
    // ruling): the result is "the operand's shape with element
    // Bool", which each instance settles (Subst.ElemBoolVar --
    // a scalar instance's Bool, an array instance's Bool
    // array). Beside a scalar the variable decides the shape
    // (the scalar broadcasts); beside a second open variable
    // (`a: T, b: U`) whichever instance is the array does. A
    // body that USES the result as a scalar (a declared
    // `-> Bool`, an `if` condition) pins the variable to rank 0
    // (Subst.PinScalar), so an array call is refused rather
    // than truncated. Only a variable a PARAMETER is declared
    // as (or an element cast of one): an array's element var,
    // a caret `T^k` (deferredBoolRank above) and a lambda's
    // own parameter keep their answers. A NESTED generic function
    // is a declaration here (gap G800): typed one
    // Bool, `{ let gt = lambda(z) -> z > 1.0; gt([0.5, 2.0]) }` was
    // `true`, the test of an array's pointer.
    // In a lambda's body that asks for rows (CastsKeepShape) the same holds of its own open values.
    let rowBool =
        if not env.CastsKeepShape || mode <> Elementwise || not isCmpOrLogical || IR.stripUnits resTy0 <> IRTScalar ETBool then None
        else
            let subst = env.Shared.Subst
            let openValue (t: IRType) =
                match IR.stripUnits (subst.Resolve t) with
                | IRTInfer v when not (subst.IsPolymorphicId v) && not (subst.IsCellVariable v) && not (subst.IsIndexDefault v)
                                  && (subst.GetLiteralDefault v).IsNone && (subst.GetArityConstraint v).IsNone -> Some v
                | _ -> None
            match openValue lRes, openValue rRes with
            | Some a, Some b -> Some (subst.ElemBoolVar (a, b, ETBool))
            | Some a, None when isScalarTy (subst.Resolve rRes) -> Some (subst.ElemBoolVar (a, a, ETBool))
            | None, Some b when isScalarTy (subst.Resolve lRes) -> Some (subst.ElemBoolVar (b, b, ETBool))
            | _ -> None
    let genericBool =
        if rowBool.IsSome then rowBool
        elif mode <> Elementwise || not isCmpOrLogical || not (typesDeclarationBody env)
           || env.CurrentGenericObligations.IsNone
           || IR.stripUnits resTy0 <> IRTScalar ETBool then None
        else
            let resolved (ts: IRType list) =
                ts |> List.map (fun t -> env.Shared.Subst.Resolve (IR.stripUnits t) |> IR.stripUnits)
            let sigTys = resolved env.CurrentSignature
            let paramTys = resolved (currentParamTypes env)
            let isTop (vid: int) (t: IRType) = match t with IRTInfer r -> r = vid | _ -> false
            let paramTop (vid: int) =
                List.exists (isTop vid) paramTys
                && sigTys |> List.forall (fun t ->
                    isTop vid t || not ((freeInferVars env.Shared.Subst t).Contains vid))
            let openVar (t: IRType) =
                match env.Shared.Subst.Resolve (IR.stripUnits t) |> IR.stripUnits with
                | IRTInfer vid when env.Shared.Subst.IsPolymorphicId vid
                                    && (env.Shared.Subst.GetArityConstraint vid).IsNone
                                    && not (env.Shared.Subst.IsScalarPinned vid)
                                    && (match env.Shared.Subst.GetRankLowerBound vid with
                                        | Some k -> k < 1
                                        | None -> true)
                                    && (paramTop vid || (env.Shared.Subst.GetElemCast vid).IsSome) -> Some vid
                | _ -> None
            let scalarSide (t: IRType) =
                match IR.stripUnits (env.Shared.Subst.Resolve t) with
                | IRTScalar _ | IRTNat _ | IRTIdxTagged _ -> true
                | _ -> false
            // ...and beside any other open value a nested function reads: a kernel's parameter
            // it captures (`z > u`), whose operand decides it later, or one of the function
            // around it.
            let capturedOpen (t: IRType) =
                match env.Shared.Subst.Resolve (IR.stripUnits t) |> IR.stripUnits with
                | IRTInfer vid when env.InNestedDeclaration && (env.Shared.Subst.GetArityConstraint vid).IsNone
                                    && (env.Shared.Subst.GetLiteralDefault vid).IsNone -> Some vid
                | _ -> None
            match openVar lRes, openVar rRes with
            | Some a, Some b -> Some (env.Shared.Subst.ElemBoolVar(a, b, ETBool))
            | Some a, None when (capturedOpen rRes).IsSome -> Some (env.Shared.Subst.ElemBoolVar(a, (capturedOpen rRes).Value, ETBool))
            | None, Some b when (capturedOpen lRes).IsSome -> Some (env.Shared.Subst.ElemBoolVar((capturedOpen lRes).Value, b, ETBool))
            | Some a, None when scalarSide rRes -> Some (env.Shared.Subst.ElemBoolVar(a, a, ETBool))
            | None, Some b when scalarSide lRes -> Some (env.Shared.Subst.ElemBoolVar(b, b, ETBool))
            | _ -> None
    match genericBool with
    | Some r -> r
    | None ->
    // `zero + a` over an unshaped caret `a`: the promotion
    // rules answer the LEFT operand, which is the zero's own
    // open variable; the value is `a`'s shape and element (the
    // zero broadcasts), exactly as `a + zero` answers.
    let zeroBesideCaret =
        mode = Elementwise && not isCmpOrLogical
        && (match tL.Kind with TExprZero -> true | _ -> false)
        && (caretRank rRes).IsSome
    // A GENERIC operand beside a REAL scalar, in a named
    // generic body: `function addone(x: T) = x + 1.0`. The
    // promotion rules answered the scalar (`_, Float64 ->
    // Float64`) and left `T` open, so the deduced signature
    // read `(x: T) -> Float64` while the body, monomorphized
    // at an array instance, built an array: `addone([1.0,
    // 2.0])` checked clean and g++ refused `return` of an
    // Array<double,1> as a double (the same for a complex
    // instance), and the `-> T` spelling bound `T` to
    // Float64 and refused the array outright. `T` admits
    // arrays (a scalar broadcasts against one, formalism
    // 2.5's elementwise lifting), and for every element class
    // the partner promotes INTO -- Float64, complex, and
    // Float32 beside a literal -- the result is exactly `T`.
    // So answer `T`, carrying the op's unit, and record the
    // demand: an instance whose element the partner would
    // promote AWAY (an integer, or Float32 beside a typed
    // Float64) is refused at its call
    // (TypeCheckSupport.judgeGenericObligations), where the
    // T-typed result would otherwise truncate; the caller
    // converts the argument instead (`Float64(x)`, formalism
    // 2.4 -- there is no promotion type). Only a bare PARAMETER
    // variable (see sigTop; `x: T` and `x: T^0` are one
    // variable, the arity-liftable scalar): not a caret array
    // var (`T^1` is shaped against the partner above), not a
    // var a call already proved an array (the knownArrayVar
    // arm below), and not a lambda's own parameter (not a
    // signature variable; apply-site unification types it).
    let genericBesideReal =
        let isArithOp =
            match op with
            | OpAdd | OpSub | OpMul | OpDiv | OpMod | OpMinMax | OpCaret -> true
            | _ -> false
        if mode <> Elementwise || not isArithOp || not (typesDeclarationBody env)
           || env.CurrentGenericObligations.IsNone then None
        else
            // Only a variable a PARAMETER is declared as,
            // bare (`x: T` = `x: T^0`, `x: T<u>`): the one kind
            // of variable an array can instantiate (the arity
            // lift). An array's ELEMENT var (the
            // `reduce(row, (+))` of a `row: T^1`) and an arrow
            // application's result (functions/207: one value)
            // are scalars whatever the instance, and keep the
            // promotion rules' scalar answer -- an Int64
            // element plus 1.0 is a Float64 there.
            //
            // A PARAMETER's: CurrentSignature ends with the
            // return type, and a variable only the RETURN
            // names (`-> T^0` beside `a: Poly<T^1>`) is no
            // parameter's type. Reading it as one typed the
            // recursive `mean(head) * moment(tail)` as the
            // return variable itself, which the base arm's
            // `1.0` then never pinned in the pack instances
            // (BL6001 unresolved type variable in the caller).
            let sigTop (vid: int) =
                let sigTys =
                    env.CurrentSignature
                    |> List.map (fun t -> env.Shared.Subst.Resolve (IR.stripUnits t) |> IR.stripUnits)
                let paramTys =
                    if sigTys.IsEmpty then [] else List.take (sigTys.Length - 1) sigTys
                let isTop t = match t with IRTInfer r -> r = vid | _ -> false
                List.exists isTop paramTys
                && sigTys |> List.forall (fun t ->
                    isTop t || not ((freeInferVars env.Shared.Subst t).Contains vid))
            let sigVar (literalPartner: bool) (t: IRType) =
                match env.Shared.Subst.Resolve (IR.stripUnits t) |> IR.stripUnits with
                | IRTInfer vid when env.Shared.Subst.IsPolymorphicId vid
                                    && (env.Shared.Subst.GetArityConstraint vid).IsNone
                                    && (match env.Shared.Subst.GetRankLowerBound vid with
                                        | Some k -> k < 1
                                        | None -> true)
                                    // ...or an element cast of one
                                    // (`Float64(x) * 0.5`): the
                                    // same open shape, its element
                                    // the cast's target.
                                    && (sigTop vid || (env.Shared.Subst.GetElemCast vid).IsSome || literalPartner) -> Some vid
                | _ -> None
            let realScalar (te: TypedExpr) =
                match IR.stripUnits (env.Shared.Subst.Resolve te.Type) with
                // An integer partner too (`x + 1`): the result is
                // `T` whatever the partner, and the mixing rule
                // judges each instance (an integer literal beside
                // a Float64 instance is refused at the call).
                | IRTScalar (ETFloat64 | ETFloat32 as et) -> Some et
                // (not `^`: its integer exponent is legal with
                // any base -- powpoly's GOPowExponent judges it)
                | IRTScalar (ETInt64 | ETInt32 | ETNat32 | ETNat64 as et) when op <> OpCaret -> Some et
                | _ -> None
            let isFloatLit (te: TypedExpr) = isNumericLiteralOperand te
            // A literal also follows an open scalar element or arrow-result
            // variable: first(c) = c(0) + 1.0 keeps the cell width.
            // A typed non-literal partner retains the fixed-width judgment.
            match sigVar (isFloatLit tR) lRes, realScalar tR, sigVar (isFloatLit tL) rRes, realScalar tL with
            | Some vid, Some et, _, _ -> Some (vid, et, isFloatLit tR)
            // `2.0 ^ n`: the EXPONENT never types `^` (formalism
            // 2.4) -- the result is the real base's; GOPowBase
            // judges the exponent each call makes.
            | _, _, Some _, Some _ when op = OpCaret -> None
            | _, _, Some vid, Some et -> Some (vid, et, isFloatLit tL)
            | _ -> None
    match genericBesideReal with
    | Some (vid, partner, literal) ->
        let opName =
            match op with
            | OpAdd -> "+" | OpSub -> "-" | OpMul -> "*" | OpDiv -> "/"
            | OpMod -> "%" | OpMath2 n -> n | _ -> "^"
        env.CurrentGenericObligations
        |> Option.iter _.Add(GOPromotion (vid, opName, partner, literal))
        match IR.getUnits resTy0 with
        | Some u -> IRTUnitAnnotated (IRTInfer vid, u)
        | None -> IRTInfer vid
    | None ->
    // G275 (2): a LITERAL-ONLY operand beside a still-OPEN plain
    // variable (a lambda's own parameter, typed before its first
    // call or its operand decides it) takes that variable's width
    // (formalism 2.4: the literal says the class, its partner
    // the width). adaptLiteralOperands keeps the literal at the
    // class's WIDE width as the representation (IRMono's
    // adaptFloatLiteralsModule narrows it -- or refuses a value
    // that does not fit, R19 -- once the partner is concrete),
    // but the RESULT is the partner variable, not the literal's
    // representation: answering the wide width fixed the
    // lambda's result at Float64 while a later call made its
    // parameter Float32 -- an implicit conversion of the body's
    // value. A partner of another class is the mixing rule's
    // (the post-zonk sweep refuses it).
    // A kernel parameter whose operand's element is known (an element
    // hint) takes a TYPED real partner in the same way where the pair
    // keeps that element (gap G993): `v * one` over Complex128 cells is
    // Complex128, not the Float64 of `one`, and `r * one` over the rows
    // of a matrix is a row. The variable is its operand's UNIT too, which a
    // partner with a unit changes (`t * w`): the caller marks that result's
    // unit open (opUnitsAt), and the walk of the finished body decides it.
    let literalBesideOpen =
        let isArithOp =
            match op with
            | OpAdd | OpSub | OpMul | OpDiv | OpMod | OpMinMax | OpCaret -> true
            | _ -> false
        if (mode <> Elementwise && mode <> Outer) || not isArithOp then None
        else
            // An integer or float literal (a COMPLEX literal makes
            // a real partner's result complex: not this rule).
            let literalOnly (te: TypedExpr) =
                match literalOnlyElem env.Shared.Subst te with
                | Some le -> litClassOf le = 0 || litClassOf le = 1
                | None -> false
            let openPlain (literal: TypedExpr) (t: IRType) =
                match env.Shared.Subst.Resolve (IR.stripUnits t) |> IR.stripUnits with
                // (a cast of an open value that may be a row, CastsKeepShape: its element is the cast's target)
                | IRTInfer v when env.CastsKeepShape && (env.Shared.Subst.GetElemCast v).IsSome ->
                    if partnerKeepsElem env.Shared.Subst (snd (env.Shared.Subst.GetElemCast v).Value) literal then Some v else None
                | IRTInfer v when (env.Shared.Subst.GetLiteralDefault v).IsNone
                                  && (env.Shared.Subst.GetElemCast v).IsNone
                                  && not (env.Shared.Subst.IsIndexDefault v)
                                  && (env.Shared.Subst.GetArityConstraint v).IsNone
                                  && (env.Shared.Subst.GetRankLowerBound v).IsNone ->
                    match env.Shared.Subst.GetElemHint v with
                    | Some h -> if partnerKeepsElem env.Shared.Subst h literal then Some v else None
                    | _ when hasNarrowHint env.Shared.Subst v || not (literalOnly literal) -> None
                    | _ ->
                    // a LET-BOUND lambda value's own parameter
                    let ofLetLambda () =
                        env.Shared.LetLambdaParamVars |> Seq.exists (fun p ->
                            match env.Shared.Subst.Resolve (IRTInfer p) |> IR.stripUnits with
                            | IRTInfer r -> r = v
                            | _ -> false)
                    // ...a generic value read in a lambda's body (`a(i) *
                    // 0.5` over `a: T^1`): its width is the instance's (the
                    // demand is recordGenericMixObligation's)
                    if env.Shared.Subst.IsPolymorphicId v then (if env.InLambdaBody then Some v else None)
                    // ...and any other open value there, a KERNEL's own
                    // parameter (gap G807): its operand decides it at the
                    // apply site. A FLOAT literal only: beside an integer one
                    // the value may be an index, whose arithmetic is an Int64
                    // and no index.
                    elif ofLetLambda () || (env.InLambdaBody && literalOnlyElem env.Shared.Subst literal |> Option.exists (fun le -> litClassOf le = 1)) then Some v
                    else None
                | _ -> None
            match openPlain tR tL.Type, openPlain tL tR.Type with
            | Some v, _ -> Some v
            // (`^` is typed as its BASE: only an open base takes
            // the result; a literal base keeps its own width)
            | _, Some v when op <> OpCaret -> Some v
            | _ -> None
    match literalBesideOpen with
    | Some vid ->
        match IR.getUnits resTy0 with
        | Some u -> IRTUnitAnnotated (IRTInfer vid, u)
        | None -> IRTInfer vid
    | None ->
    if zeroBesideCaret then rRes
    elif mode = Elementwise && isZipOp && isScalarTy resTy0
       && ((knownArrayVar lRes && isScalarTy rRes) || (knownArrayVar rRes && isScalarTy lRes)) then
        let arrSide = if knownArrayVar lRes then lRes else rRes
        // A COMPARISON keeps the var's SHAPE but not its
        // element. Answering the var itself typed `head > 0.0`
        // as the pack element's own array (Array<double>), so
        // the Bool result was copied into -- and printed from
        // -- a double array (`[1, 0, 1]` for `[true, false,
        // true]`); and beside a base arm that answered the Bool
        // array correctly, the two arms unified and re-typed
        // `head` itself as a Bool array (a false BL3009 on its
        // own `mean(head)`). Answer the Bool array the caret arm
        // above mints, at the rank the call judgment recorded.
        // A caret var never reaches here (deferredBoolRank took
        // it), so this is a var with only a rank LOWER BOUND,
        // and the bound is PINNED as the result's rank -- the
        // only rank known here. An instance of higher rank then
        // disagrees with this declared rank in the generated
        // code, and a static `rank(...)` of the comparison
        // folds to the bound.
        if isCmpOrLogical then
            match IR.stripUnits arrSide with
            | IRTInfer vid ->
                (match env.Shared.Subst.GetRankLowerBound vid with
                 | Some k when k >= 1 -> abstractBoolArray k
                 | _ -> resTy0)
            | _ -> resTy0
        else arrSide
    // The comparison twin of the reshape repair below: a REAL
    // array beside an unresolved var (a pack `head` an
    // intrinsic already materialized, compared with its own
    // `reduce` -- whose type is still the open element var).
    // The promotion rules answered the scalar Bool, so the
    // function returned `bool` while its body built an
    // Array<bool>. Whether the var resolves to a scalar
    // (broadcast) or an array (zip, which needs equal shapes),
    // the result is the array's shape with Bool elements.
    elif mode = Elementwise && isCmpOrLogical && IR.stripUnits resTy0 = IRTScalar ETBool
         && (match lRes, rRes with
             | ArrayElem _, other | other, ArrayElem _ -> unboundVar other
             | _ -> false) then
        match lRes, rRes with
        | ArrayElem arr, _ | _, ArrayElem arr -> mkArrayLike { arr with ElemType = IRTScalar ETBool }
        | _ -> resTy0
    elif mode <> Elementwise || not isZipOp || not (unboundVar resTy0) then resTy0
    else
        match lRes, rRes with
        | ArrayElem arr, other when unboundVar other -> reshape arr
        | other, ArrayElem arr when unboundVar other -> reshape arr
        | _ -> resTy0

/// Unit rules for one binary op, shared by scalar arithmetic
/// (inferArithType) and the array kernel-synthesis paths in inferBinOp
/// (both-array zip, array<->scalar broadcast). The synthesized kernels
/// infer their bodies against unresolved parameter types -- the params
/// only unify with the element types later, in buildApplyInfo -- so the
/// unit judgment must happen at the synthesis site, where the operand
/// units are still visible. Returns the RESULT unit signature (None =
/// no annotation): +/-/comparison require agreement, * and / compose
/// signatures, `^` scales them by its exponent (unitRulesForCaret -- it
/// needs the exponent's VALUE, so this signature can only reject), and
/// everything else (&&, ||, ...) drops units.
and unitRulesForOp (op: BinOp) (lUnits: UnitSig option) (rUnits: UnitSig option) : TypeResult<UnitSig option> =
    match op with
    // (a remainder is what is left of its LEFT operand, in the same unit: 7 m % 3 m
    // is 1 m, and 7 m % 3 s is nothing; G840)
    | OpAdd | OpSub | OpMod | OpMinMax ->
        match lUnits, rUnits with
        | Some lu, Some ru ->
            // unitCompatible also demands NOMINAL agreement (same quantity,
            // or one side structural); unitJoin keeps whichever nominal is
            // present, so `speed + m/s-value` stays `speed`.
            if unitCompatible lu ru then Ok (Some (unitJoin lu ru))
            else Error (UnitMismatch ((match op with OpAdd -> "addition" | OpSub -> "subtraction" | OpMath2 n -> $"{n}(a, b) arguments" | _ -> "remainder"), ppUnitSig lu, ppUnitSig ru))
        | Some u, None | None, Some u -> Ok (Some u)
        | None, None -> Ok None
    | OpMul ->
        // Multiplicative composition DROPS the nominal layer (a quantity is
        // an identity, not a factor): the one-sided arms strip it explicitly
        // since the sig passes through unitMul only when both sides carry one.
        match lUnits, rUnits with
        | Some lu, Some ru -> Ok (Some (unitMul lu ru))
        | Some u, None | None, Some u -> Ok (Some { u with Nominal = None })
        | None, None -> Ok None
    | OpDiv ->
        match lUnits, rUnits with
        | Some lu, Some ru -> Ok (Some (unitDiv lu ru))
        | Some u, None -> Ok (Some { u with Nominal = None })
        | None, Some u -> Ok (Some (unitDiv unitDimensionless u))
        | None, None -> Ok None
    | OpEq | OpNeq | OpLt | OpLe | OpGt | OpGe ->
        match lUnits, rUnits with
        | Some lu, Some ru when not (unitCompatible lu ru) ->
            Error (UnitMismatch ("comparison", ppUnitSig lu, ppUnitSig ru))
        | _ -> Ok None
    // atan2(y, x) is the angle of the point (x, y): the operands enter only as
    // the RATIO y/x, so any shared signature cancels and the result is always
    // dimensionless -- `atan2(dy: m, dx: m)` is a perfectly good slope angle.
    // Two rejections, and both must live HERE rather than in the array-op
    // guard, because unlike `+` there is no rewrite site that could insert a
    // conversion factor into an intrinsic call:
    //   - incompatible DIMENSIONS (atan2(1 m, 1 s)): the ratio is not a number.
    //   - compatible dimensions at different SCALE (atan2(1 day, 86400 s)):
    //     the ratio is 1/86400 or 1 depending on a factor nobody applied.
    // A one-sided signature is accepted, mirroring `+`: an operand with no
    // annotation makes no claim.
    | OpMath2 "atan2" ->
        (match lUnits, rUnits with
         | Some lu, Some ru ->
             if not (unitCompatible lu ru) then
                 Error (UnitMismatch ("atan2(y, x) arguments (both must carry the same unit -- the intrinsic sees only the ratio y/x)",
                                      ppUnitSig lu, ppUnitSig ru))
             elif not (unitSameScale lu ru) then
                 requireSameScale "atan2(y, x) arguments" lu ru |> Result.map (fun () -> None)
             else Ok None
         | _ -> Ok None)
    // hypot(a, b) = sqrt(a^2 + b^2): two values of one unit, and the result has it. The
    // intrinsic converts nothing, so two scales of one unit are refused as atan2's are.
    | OpMath2 "hypot" ->
        (match lUnits, rUnits with
         | Some lu, Some ru ->
             if not (unitCompatible lu ru) then Error (UnitMismatch ("hypot(a, b) arguments", ppUnitSig lu, ppUnitSig ru))
             elif not (unitSameScale lu ru) then requireSameScale "hypot(a, b) arguments" lu ru |> Result.map (fun () -> None)
             else Ok (Some (unitJoin lu ru))
         | u, w -> Ok (Option.orElse w u))
    // log_base(x, b) = log x / log b: two transcendentals, so BOTH operands are
    // dimensionless-only for exactly the reason unitRulesForUnaryOp gives for
    // `log`. Result is dimensionless.
    | OpMath2 _ ->
        let dimensioned u =
            match u with
            | Some s when not (Map.isEmpty (unitNormalize s).Dims) -> Some s
            | _ -> None
        (match dimensioned lUnits, dimensioned rUnits with
         | Some s, _ | _, Some s ->
             Error (UnitMismatch ("log_base(x, b) argument (a logarithm sums powers of its argument, so it is defined only on dimensionless values; divide by a reference quantity first)",
                                  "dimensionless", ppUnitSig s))
         | None, None -> Ok None)
    // `^` needs the exponent VALUE, which this signature does not carry.
    // Reaching the exponent-free form with a dimensioned base is therefore a
    // rejection, not a silent drop: a call site that can see the right
    // operand routes through unitRulesForOpWith instead and gets the real
    // answer. Erring loudly here keeps a future call site from
    // reintroducing the bug where `^` fell into the catch-all below, so
    // `d ^ 2` over meters typed as a bare Float.
    | OpCaret -> unitRulesForCaret lUnits rUnits None
    | _ -> Ok None

/// The static integer exponent of a `^` right operand, when it has one.
/// Only an integer-valued literal gives the result a unit signature:
/// `d ^ 2` over meters is meters^2, whereas `d ^ n` for a runtime n has a
/// grade that is not known until the value is. `x ^ 2.0` counts (same power
/// as `x ^ 2`); `x ^ 0.5` does not, since meters^(1/2) has no representation
/// in the integer-exponent grammar UnitSig uses. The bound keeps unitPow's
/// exponent multiplication away from overflow -- past it the answer is "no
/// static exponent", which the caller treats as a rejection, so the cap
/// cannot silently drop a signature.
and staticPowExponent (e: TypedExpr) : int option =
    match (throughFixedLiteral e).Kind with
    | TExprLit (LitInt n) when n >= -1024L && n <= 1024L -> Some (int n)
    | TExprLit (LitFloat f) when System.Double.IsFinite f && f = floor f && abs f <= 1024.0 ->
        Some (int f)
    | TExprUnaryOp (OpNeg, inner) -> staticPowExponent inner |> Option.map (fun n -> -n)
    | _ -> None

/// Unit rule for `^`. Split out of unitRulesForOp because it is the one op
/// whose result signature depends on the right operand's VALUE rather than
/// its signature: meters ^ 2 is meters^2, which is exactly unitPow -- a
/// function that until now was reachable only from the `Unit area =
/// meters^2` DECLARATION grammar, never from an expression.
///
/// Two rejections. A dimensioned EXPONENT is meaningless at any base
/// (`x ^ (2.0 : Float<seconds>)`). A dimensioned BASE with no static integer
/// exponent is rejected rather than silently stripped, because the result's
/// grade genuinely depends on a runtime value and no signature describes it.
/// A dimensionless base is unconstrained either way, so `x ^ y` over plain
/// Floats -- including the fractional and variable exponents the AD corpus
/// leans on -- is untouched.
and unitRulesForCaret (lUnits: UnitSig option) (rUnits: UnitSig option) (powExp: int option) : TypeResult<UnitSig option> =
    let dimensioned u =
        match u with
        | Some s when not (Map.isEmpty (unitNormalize s).Dims) -> Some s
        | _ -> None
    match dimensioned rUnits with
    | Some ru ->
        Error (UnitMismatch ("exponent of ^ (an exponent must be dimensionless)", "dimensionless", ppUnitSig ru))
    | None ->
        match dimensioned lUnits, powExp with
        // A pure number with a magnitude (a percentage) has a magnitude after a
        // whole power too; under any other exponent its caller converted it
        // (pureNumberOperand).
        | None, Some n when (match lUnits with Some s -> not (unitSameScale s unitDimensionless) | None -> false) ->
            Ok (lUnits |> Option.map (fun lu -> unitPow lu n))
        | None, _ -> Ok None
        | Some lu, Some n -> Ok (Some (unitPow lu n))
        | Some lu, None ->
            // Phrased as expected-vs-found on the WHOLE power, since the
            // mismatch is not between two signatures but between a signature
            // and the absence of one.
            Error (UnitMismatch (
                        "^ (a dimensioned base needs a compile-time integer exponent -- the grade of the result depends on its value)",
                        $"{ppUnitSig lu} ^ <integer literal>",
                        $"{ppUnitSig lu} ^ <value known only at run time>"))

/// unitRulesForOp for call sites that hold the right operand's TYPED expr.
/// Only `^` reads it; every other op ignores the extra argument. Sites that
/// genuinely cannot see the operand (the comparison-only path) keep calling
/// unitRulesForOp, whose `^` arm rejects a dimensioned base rather than
/// answering from incomplete information.
and unitRulesForOpWith (op: BinOp) (lUnits: UnitSig option) (rUnits: UnitSig option) (rExpr: TypedExpr option) : TypeResult<UnitSig option> =
    match op with
    | OpCaret -> unitRulesForCaret lUnits rUnits (rExpr |> Option.bind staticPowExponent)
    | _ -> unitRulesForOp op lUnits rUnits

/// Unit rules for the ARRAY elementwise synthesis sites (zip and
/// array<->scalar). Identical to unitRulesForOpWith plus a magnitude guard:
/// those sites annotate the synthesized kernel's params with the element
/// type STRIPPED of units, so the body's binop sees no signatures and the
/// scalar conversion seam cannot fire inside the lambda. An element
/// magnitude difference therefore has to reject here rather than reach
/// codegen as arithmetic on raw numbers.
and unitRulesForArrayOp (context: string) (op: BinOp) (lu: UnitSig option) (ru: UnitSig option) (rExpr: TypedExpr option) : TypeResult<UnitSig option> =
    let scaleGuard =
        match op, lu, ru with
        | (OpAdd | OpSub | OpMod | OpMinMax | OpEq | OpNeq | OpLt | OpLe | OpGt | OpGe), Some a, Some b
                when unitCompatible a b -> requireSameScale context a b
        // An operand that must be a PURE number cannot be converted here either.
        | OpCaret, _, Some b when isScaledNumber b -> requireSameScale context unitDimensionless b
        | OpCaret, Some a, _ when isScaledNumber a && (rExpr |> Option.bind staticPowExponent).IsNone ->
            requireSameScale context unitDimensionless a
        | OpMath2 name, Some s, _ | OpMath2 name, _, Some s when not (Blade.GradCommon.readsOneMagnitude name) && isScaledNumber s ->
            requireSameScale context unitDimensionless s
        | _ -> Ok ()
    scaleGuard |> Result.bind (fun () -> unitRulesForOpWith op lu ru rExpr)

/// Materialize the MAGNITUDE conversion a seam needs: multiply `t` by the
/// exact factor carrying its own signature into `dst`. Returns `t` untouched
/// when the magnitudes already agree, which is every program written before
/// scaled units existed.
///
/// The factor is ONE ratio (src.Scale / dst.Scale) computed exactly and only
/// then rounded, so `day -> hour` is 24.0 rather than 86400.0/3600.0
/// evaluated in floating point. A value therefore crosses at most a single
/// multiply and never round-trips through a canonical base -- which is what
/// keeps a `Float64<nanosecond>` from being inflated to seconds and back,
/// losing at both ends.
///
/// INTEGER operands convert only by an exact INTEGER factor. `hour -> second`
/// (x2600) is exact; `second -> hour` would truncate, so it rejects and says
/// so rather than quietly returning zeros.
/// A source signature that is NOT convertible to `dst` is a plain unit
/// mismatch and must be reported as one. This matters because the ascription
/// caller reaches here having checked the value against the annotation with
/// its unit STRIPPED -- so this is the only remaining place a dimension
/// clash at that seam can be caught, and letting it fall through would
/// silently retype `Float<seconds>` as `Float<meters>`.
and convertScaleTo (env: TypeEnv) (context: string) (dst: UnitSig) (t: TypedExpr) : TypeResult<TypedExpr> =
    let resolved = env.Shared.Subst.Resolve t.Type
    match IR.getUnits resolved with
    // A BARE value carries no claim and adopts the target unit freely --
    // the literal ergonomics every existing program relies on.
    | None -> Ok t
    | Some src when not (unitCompatible src dst) ->
        Error (UnitMismatch (context, ppUnitSig dst, ppUnitSig src))
    // Inside a synthesized derivative (Constraints.adBodyConjunct) a factor
    // may not be inserted: the AD transform differentiated this site as
    // identity / linear, so a conversion by k would have derivative 1
    // instead of k. Refuse loudly; the user converts outside the
    // differentiated function.
    | Some src when unitCompatible src dst && not (unitSameScale src dst)
                    && Blade.Constraints.inAdBody () ->
        Error (UnitMagnitudeErr (sprintf
                "%s relates %s and %s inside a differentiated body (a function synthesized by ad.grad / ad.jvp): the magnitudes differ by the factor %s, and the derivative of that conversion is the factor itself, which the surface-level AD transform does not see. Convert outside the differentiated function, or declare its parameters and result in one magnitude"
                context (ppUnitSig src) (ppUnitSig dst) (ppUnitScale (unitConversionFactor src dst))))
    | Some src when unitCompatible src dst && not (unitSameScale src dst) ->
        let factor = unitConversionFactor src dst
        let scaledAs litEt et lit =
            Ok (mkTyped (TExprBinOp (Elementwise, OpMul, t, mkTyped (TExprLit lit) (IRTScalar litEt)))
                        (IRTUnitAnnotated (IRTScalar et, dst)))
        let scaled et lit = scaledAs et et lit
        match IR.stripUnits resolved with
        | IRTScalar ((ETInt32 | ETInt64 | ETNat32 | ETNat64) as et) ->
            let exact =
                factor.Den.IsOne && Map.isEmpty factor.Consts
                && abs factor.Num <= bigint System.Int64.MaxValue
            if exact then scaled et (LitInt (int64 factor.Num))
            else
                Error (UnitMagnitudeErr (sprintf
                        "converting %s to %s in %s would scale an integer by %s, which is not a whole number; use a float element type, or annotate the result as %s"
                        (ppUnitSig src) (ppUnitSig dst) context (ppUnitScale factor) (ppUnitSig src)))
        | IRTScalar ((ETFloat32 | ETFloat64) as et) -> scaled et (LitFloat (scaleToFloat factor))
        // A complex value is scaled by a real factor of its component width.
        | IRTScalar (ETComplex64 as et) -> scaledAs ETFloat32 et (LitFloat (scaleToFloat factor))
        | IRTScalar (ETComplex128 as et) -> scaledAs ETFloat64 et (LitFloat (scaleToFloat factor))
        | other ->
            Error (UnitMagnitudeErr (sprintf
                    "%s relates %s and %s, which differ by the factor %s, but a %s value cannot carry a unit conversion"
                    context (ppUnitSig src) (ppUnitSig dst) (ppUnitScale factor) (IRPrint.ppIRType other)))
    | _ -> Ok t

/// A dimensionless signature with a magnitude: km / meter, percent, degree.
and isScaledNumber (s: UnitSig) : bool =
    (unitNormalize s).Dims.IsEmpty && not (unitSameScale s unitDimensionless)

/// The operand of a function that is defined on PURE NUMBERS (`exp`, `sin`,
/// `floor`, an exponent, ...): a dimensionless value that carries a magnitude --
/// km / meter, a percentage, an angle in degrees -- is converted to magnitude 1
/// (formalism 2.4; G773). A dimensioned one is left for the caller's rule to
/// refuse. `u` is the value's signature, which its type may not carry yet.
and pureNumberOperand (env: TypeEnv) (context: string) (u: UnitSig option) (t: TypedExpr) : TypeResult<TypedExpr> =
    match u with
    | Some s when isScaledNumber s ->
        let bare = IR.stripUnits (env.Shared.Subst.Resolve t.Type)
        let at (et: IRType) = IRTUnitAnnotated (et, { s with Nominal = None })
        // An integer has no fractional factor to scale by, and these functions
        // read it as a Float64 anyway.
        let t =
            match bare with
            | IRTScalar (ETInt32 | ETInt64 | ETNat32 | ETNat64) -> mkTyped (TExprUnaryOp (OpCast "Float64", { t with Type = at bare })) (at (IRTScalar ETFloat64))
            | _ -> { t with Type = at bare }
        convertScaleTo env context unitDimensionless t
    | _ -> Ok t

/// Reject a magnitude difference at a seam that does NOT yet insert a
/// conversion (array elementwise, argument passing, ascription, folds).
/// unitCompatible is scale-blind on purpose -- it answers "convertible?" --
/// so without this guard those seams would accept `day` where `second` is
/// wanted and compute on the raw numbers. Loud beats silent.
and requireSameScale (context: string) (expected: UnitSig) (actual: UnitSig) : TypeResult<unit> =
    if unitSameScale expected actual then Ok ()
    else
        Error (UnitMagnitudeErr (sprintf
                "%s relates %s and %s: same dimensions, but magnitudes differing by the factor %s. Blade inserts a unit conversion only in scalar +, -, and comparisons; here the operands must already share a magnitude"
                context (ppUnitSig expected) (ppUnitSig actual)
                (ppUnitScale (unitConversionFactor actual expected))))

/// Overwrite the ELEMENT unit annotation of an array-typed result from a
/// synthesized kernel pipeline with the signature the unit rules computed.
/// Without this the kernel return type leaks the LEFT operand's unit
/// through * and / (meters * meters would stay meters). None strips --
/// comparisons produce Bool elements, and `^` over a dimensionless base
/// has no signature to stamp (a dimensioned base either composes through
/// unitPow or rejects; see unitRulesForCaret).
/// The map INSIDE is stamped too: a fold takes the `|> compute` off its operand
/// and reads the map's own output type, which held the kernel's unit without
/// its parameter's -- `reduce(d * t, (+))` over metres and seconds was in
/// seconds, and `reduce(km * 2.0, (+)) + metres` added bare numbers (gap G1093).
and stampElemUnits env (resUnits: UnitSig option) (t: TypedExpr) : TypedExpr =
    let stamped (ty: IRType) =
        match env.Shared.Subst.Resolve ty with
        | ArrayElem arr ->
            let bare = IR.stripUnits arr.ElemType
            let elem =
                match resUnits with
                | Some u -> IRTUnitAnnotated (bare, u)
                | None -> bare
            mkArrayLike { arr with ElemType = elem }
        | _ -> ty
    let kind =
        match t.Kind with
        | TExprCompute inner -> TExprCompute (stampElemUnits env resUnits inner)
        | TExprApply info -> TExprApply { info with OutputType = stamped info.OutputType }
        | kind -> kind
    { t with Kind = kind; Type = stamped t.Type }

/// Unit rules for the unary and math-intrinsic ops, shared by
/// scalar-position intrinsic inference and the kernel-body walk. Split by
/// HOMOGENEITY, which decides whether a function of a dimensioned quantity
/// has a signature at all:
///   - degree 1 (f(cx)=c*f(x)): negation, abs, complex projections PRESERVE.
///   - degree 1/2: sqrt halves the dimension exponents AND the magnitude
///     together (sqrt(m^2) = m, sqrt(km^2) = km), and REFUSES when either
///     halving is inexact. An odd exponent would need a half-integer
///     dimension, and a non-square magnitude (`4047 * meters^2`) a rounded
///     scale; neither is representable. Refusing is not pedantry: the arm
///     used to answer "no signature" in the odd case, and an unconstrained
///     result unifies with ANY unit downstream, so `sqrt(m) + Float<seconds>`
///     typechecked.
///   - degree 0: arg, logical not are dimensionless-out for any operand.
///   - NOT homogeneous: floor/ceil and transcendentals REJECT a dimensioned
///     operand instead of inventing a result signature. floor is NOT lumped
///     with abs: rounding doesn't commute with scale (floor(3.7m)=3m, but
///     370cm floors to 3.7m). exp/log/sin/... are worse: their series add
///     powers of the argument, so a dimensioned argument is meaningless.
/// A dimensionless (or absent) signature is never a rejection -- keeps
/// `floor(x)`/`exp(x)` usable on ordinary numbers.
and unitRulesForUnaryOp (op: UnaryOp) (u: UnitSig option) : TypeResult<UnitSig option> =
    let dimensioned =
        match u with
        | Some s when not (Map.isEmpty (unitNormalize s).Dims) -> Some s
        | _ -> None
    let requireDimensionless (context: string) =
        match dimensioned with
        | Some s -> Error (UnitMismatch (context, "dimensionless", ppUnitSig s))
        | None -> Ok None
    match op with
    | OpNeg | OpConj | OpReal | OpImag -> Ok u
    | OpNot | OpArg -> Ok None
    | OpMath "abs" -> Ok u
    | OpMath "sqrt" ->
        // sqrt DROPS the nominal layer like the other non-degree-1
        // compositions (sqrt of a quantity is not that quantity), and is
        // EXACT-OR-REFUSE. unitSqrt halves the MAGNITUDE alongside the dims,
        // which is what makes sqrt the inverse of unitPow at n = 2: halving
        // dims alone stamped `sqrt(x: Float<km2>)` as meters-magnitude and
        // every later conversion was off by 1000.
        match u with
        | None -> Ok None
        | Some s ->
            match unitSqrt s with
            | Some r -> Ok (Some r)
            | None ->
                // Two distinct refusals, both phrased as "what the argument
                // would have to be" like the floor/transcendental arms below.
                let n = unitNormalize s
                let context, expected =
                    if n.Dims |> Map.forall (fun _ ex -> ex % 2 = 0) then
                        ($"sqrt() argument ({(ppUnitSig s)} has magnitude {(ppUnitScale n.Scale)}, which has no exact square root in the unit scale grammar -- declare the unit as a square instead, e.g. `Unit hectare = (100 * meters) ^ 2`)"),
                        "a unit whose magnitude is an exact square"
                    else
                        ($"sqrt() argument (the square root of {(ppUnitSig s)} is ({(ppUnitSig s)})^(1/2), and unit dimension exponents are integers, so that signature cannot be expressed -- square the argument, or divide by a reference quantity to get a dimensionless value first)"),
                        "a unit whose dimension exponents are all even"
                Error (UnitMismatch (context, expected, ppUnitSig s))
    // the sign of a quantity is a number, whatever its unit
    | OpMath "sign" -> Ok None
    | OpMath (("floor" | "ceil" | "round" | "trunc") as name) ->
        requireDimensionless
            $"{name}() argument (rounding is not scale-invariant: floor(3.7 m) = 3 m, but the same length as 370 cm floors to 370 cm = 3.7 m; divide by a reference quantity to get a dimensionless count first)"
    | OpCast _ ->
        // A numeric cast changes representation width, not the quantity:
        // units ride through unchanged. (float->int casts only exist
        // through floor/ceil, which already required a dimensionless
        // operand, so the int side composes.)
        Ok u
    | OpMath name ->
        requireDimensionless
            $"{name}() argument (a transcendental sums powers of its argument, so it is defined only on dimensionless values; divide by a reference quantity first)"

/// A factor `convertScaleTo` put in: the value, and the unit it was converted
/// into. Its literal has no span, where a factor the user wrote has one.
and unitConversionOf (e: TypedExpr) : (TypedExpr * UnitSig) option =
    match e.Kind with
    | TExprBinOp (Elementwise, OpMul, inner, { Kind = TExprLit _; Span = s }) when s.StartLine = 0 ->
        (match IR.getUnits e.Type, IR.getUnits inner.Type with
         | Some dst, Some src when unitCompatible src dst && not (unitSameScale src dst) -> Some (inner, dst)
         | _ -> None)
    | _ -> None

/// An ascribed value as it was before its written type: a variable's own type is
/// no longer on its node, so the walk reads its unit off the binding.
and withoutAscription (env: TypeEnv) (e: TypedExpr) : TypedExpr =
    { e with IdentityBoundary = false; Type = IR.stripUnits (env.Shared.Subst.Resolve e.Type) }

/// The unit of a field read or a tuple projection, off the value it is read from:
/// the read may have been typed, or pinned, while that value was open.
and projectionUnits (env: TypeEnv) (e: TypedExpr) : UnitSig option =
    let resolve = env.Shared.Subst.Resolve
    let declared =
        match e.Kind with
        | TExprField (value, field, _) ->
            (match IR.stripUnits (resolve value.Type) with
             | IRTNamed typeName ->
                 (match lookupTypeDef typeName env with
                  | Some (TDIStruct (_, _, fields, _)) ->
                      fields |> List.tryPick (fun (n, t) -> if n = field then IR.getUnits (resolve t) else None)
                  | _ -> None)
             | _ -> None)
        | TExprTupleIndex (value, { Kind = TExprLit (LitInt k) }) ->
            (match IR.stripUnits (resolve value.Type) with
             | IRTTuple parts -> List.tryItem (int k) parts |> Option.bind (fun t -> IR.getUnits (resolve t))
             | _ -> None)
        | _ -> None
    declared |> Option.orElseWith (fun () -> IR.getUnits (resolve e.Type))

/// The unit a WRITTEN type gives a value whose own unit the walk computed as
/// `computed`: the written one. A bare written type drops the unit; another
/// dimension is refused.
and ascribedUnits (env: TypeEnv) (written: IRType) (computed: UnitSig option) : TypeResult<UnitSig option> =
    let declared =
        match env.Shared.Subst.Resolve written with
        | ArrayElem at -> IR.getUnits at.ElemType
        | t -> IR.getUnits t
    match declared, computed with
    | Some d, Some c when not (unitCompatible d c) ->
        if recordUnitDemand d c then Ok declared
        else Error (UnitMismatch ("assignment", ppUnitSig d, ppUnitSig c))
    // (a written unit converts what it is given, but not where nothing converts: it would only rename the number)
    | Some d, Some c when env.ConvertsNothing && not d.Open && (c.Open || not (unitSameScale d c)) && not (unitSigMentionsProbe c) ->
        unconverted' "a written unit" d c |> Result.map (fun () -> declared)
    | _ -> Ok declared

/// Two values that `what` makes one quantity: elsewhere the settled body converts the second, but not in a differentiated
/// body, nor in one that is handed a function.
and oneScale (env: TypeEnv) (what: string) (a: UnitSig) (b: UnitSig) : TypeResult<unit> =
    let differ = a.Open <> b.Open || (not a.Open && not (unitSameScale a b))
    if not differ || unitSigMentionsProbe a || unitSigMentionsProbe b then Ok ()
    elif Blade.Constraints.inAdBody () then requireSameScale $"{what} inside a differentiated body" a b
    elif env.ConvertsNothing then unconverted' what a b
    else Ok ()

/// Two scales of one unit, or a unit that is not known, in a body that converts nothing (TypeEnv.ConvertsNothing).
and unconverted' (what: string) (a: UnitSig) (b: UnitSig) : TypeResult<unit> =
    let shown (u: UnitSig) = if u.Open then "a value whose unit is not known here" else $"a value in {ppUnitSig u}"
    Error (UnitMagnitudeErr ($"{what} meets {shown a} and {shown b} in the body of a function that is handed another function. That body is one for every such call, and it converts "
                             + "nothing the handed function gives. Write what it takes and gives in the parameter's type (`g: Float64<u> -> Float64<v>`), and the body converts from there."))

/// `fma(a, b, c)` has the unit rule of `a * b + c`.
and fmaUnits (a: UnitSig option) (b: UnitSig option) (c: UnitSig option) : TypeResult<UnitSig option> =
    unitRulesForOp OpMul a b |> Result.bind (fun product ->
        match product, c with
        | Some p, Some u when not (unitCompatible p u) ->
            Error (UnitMismatch ("fma(a, b, c), which is a * b + c (the product and the addend)", ppUnitSig p, ppUnitSig u))
        | _ -> unitRulesForOp OpAdd product c)

/// The unit of `l op r` where the operator is typed, when only a later application
/// decides it: Some unitOpen, never the known operand's unit alone (G838, G839). The
/// walk of the finished body (kernelBodyUnits) asks the unit rules. None: the rules
/// answer here -- or no operand carries a unit, and the type, a parameter's variable
/// or a bare number, says all there is.
and opUnitsAt (env: TypeEnv) (op: BinOp) (tL: TypedExpr) (tR: TypedExpr) : UnitSig option =
    match op with
    | OpEq | OpNeq | OpLt | OpLe | OpGt | OpGe | OpAnd | OpOr | OpMath2 _ -> None
    | _ ->
        let carried = [ tL; tR ] |> List.choose (fun t -> carriedUnits env t.Type)
        if not carried.IsEmpty && (carried |> List.exists (_.Open) || unitsStillOpen env tL || unitsStillOpen env tR)
        then Some unitOpen
        else None

/// `complex(re, im)` at one width. The two parts are one value of one unit
/// (G774): the imaginary part is converted into the real part's scale, as the
/// right operand of `+` is.
and complexOfParts (env: TypeEnv) (unitsOpen: bool) (width: ElemType) (re: TypedExpr) (im: TypedExpr) : TypeResult<TypedExpr> =
    let unitsOf (t: TypedExpr) = IR.getUnits (env.Shared.Subst.Resolve t.Type)
    let node (units: UnitSig option) (im: TypedExpr) =
        let bare = IRTScalar width
        mkTyped (TExprComplexLit (re, im)) (match units with Some u -> IRTUnitAnnotated (bare, u) | None -> bare)
    if unitsOpen then Ok (node None im)
    else
        match unitsOf re, unitsOf im with
        | None, u | u, None -> Ok (node u im)
        | Some u, Some _ -> convertScaleTo env "the two parts of complex(re, im)" u im |> Result.map (node (Some u))

/// The unit of two values of which the program takes one (or fills one array).
and joinBranchUnits (context: string) (a: UnitSig option) (b: UnitSig option) : TypeResult<UnitSig option> =
    match a, b with
    | Some ua, Some ub when (not (unitCompatible ua ub) || not (unitSameScale ua ub))
                            && recordUnitDemand ua ub ->
        // Probe run: the branches must agree for the CALL's units.
        Ok (Some ua)
    | Some ua, Some ub ->
        if not (unitCompatible ua ub) then Error (UnitMismatch (context, ppUnitSig ua, ppUnitSig ub))
        // The walk RECOMPUTES signatures over an already-typed kernel
        // body; it rewrites nothing, so a magnitude difference between
        // branches has no place to put a factor.
        elif not (unitSameScale ua ub) then requireSameScale context ua ub |> Result.map (fun () -> None)
        else Ok (Some (unitJoin ua ub))
    | Some u, None | None, Some u -> Ok (Some u)
    | None, None -> Ok None

/// Unit-only second pass over a KERNEL BODY, run by buildApplyInfo after
/// parameter unification has bound the parameter types. The body was
/// type-inferred while its params were still unresolved inference
/// variables, so the cached node types carry no unit information (or a
/// leaked left-operand annotation) -- this walk recomputes the signature
/// bottom-up with the same per-op table the scalar path uses
/// (unitRulesForOp), so `t * t` over meters elements comes out meters^2
/// and a mismatched `a + b` over a hand-written zip REJECTS. `bound`
/// carries walk-computed signatures for kernel-local lets (their cached
/// var types are as stale as the intermediate nodes). Constructs the walk
/// doesn't model return None (no claim) -- only op rules error.
and kernelBodyUnits (env: TypeEnv) (bound: Map<IRId, UnitSig option>) (e: TypedExpr) : TypeResult<UnitSig option> =
    match unitDemandsInWalk.Value.Value with
    | Some acc when not acc.Lost ->
        // A scheme is being computed. A number made of a parameter's unit, of which the walk can claim nothing, is no
        // number without one: the record is not the whole of the body then (UnitScheme.Lost).
        let before = acc.Seen
        let claimed = claimedUnits env bound e
        (match claimed with
         | Ok (Some u) when unitSigMentionsProbe u -> acc.Seen <- acc.Seen + 1
         | Ok None when acc.Seen > before ->
             (match takesUnit env bound e with
              | Some true -> acc.Seen <- before
              | Some false -> acc.Lost <- true
              | None -> ())
         | _ -> ())
        claimed
    | _ -> if env.ConvertsNothing then followedUnits env bound e else claimedUnits env bound e

/// THE UNIT WALK OF A BODY THAT IS HANDED A FUNCTION (TypeEnv.ConvertsNothing; decision G849). Nothing converts there, and
/// the units of what the function gives are each call's, so a value that carries a unit may go only into a form the walk
/// UNDERSTANDS: one whose rule it has, and which it can show at this call to bring no second scale of the unit. These forms
/// are listed here, and in formalism 2.4 with the reasons. EVERY OTHER FORM REFUSES IT, one added to the language too.
/// What the walk cannot say it calls not known (unitOpen), never a number without a unit: that meets no quantity, and does
/// not leave the body.
and followedUnits (env: TypeEnv) (bound: Map<IRId, UnitSig option>) (e: TypedExpr) : TypeResult<UnitSig option> =
    let claims (x: TypedExpr) = kernelBodyUnits env bound x
    // Is this value a tuple with units its type does not say?
    let hidden (x: TypedExpr) =
        tupleUnits env bound x |> Result.map (function
            | Some (UnitNode _ as tree) -> hidesUnits tree (orWritten env x.Type None)
            | _ -> false)
    let carried (x: TypedExpr) =
        claims x |> Result.bind (function
            | Some u when isQuantity u -> Ok true
            | _ -> hidden x)
    let anyOf (test: TypedExpr -> TypeResult<bool>) (xs: TypedExpr list) =
        xs |> List.fold (fun acc x -> acc |> Result.bind (fun found -> if found then Ok true else test x)) (Ok false)
    let refuse () = notFollowed "a form whose units are not followed"
    // The operands of a form that reads numbers: no tuple with units.
    let numbers (xs: TypedExpr list) (claimed: UnitSig option) =
        anyOf hidden xs |> Result.bind (fun found -> if found then refuse () else Ok claimed)
    let walked () = claimedUnits env bound e
    // Cells put into one array: one scale.
    let together (xs: TypedExpr list) =
        numbers xs None |> Result.bind (fun _ ->
        xs |> List.map claims |> sequenceResults |> Result.bind (fun units ->
            match units |> List.choose id with
            | [] -> Ok None
            | first :: rest when units |> List.forall Option.isSome || not (List.exists isQuantity (first :: rest)) ->
                rest |> List.fold (fun acc u ->
                    acc |> Result.bind (fun () ->
                        if first.Open <> u.Open || (not u.Open && (not (unitCompatible first u) || not (unitSameScale first u))) then unconverted' "one array" first u
                        else Ok ())) (Ok ())
                |> Result.map (fun () -> Some first)
            // (a bare array beside one of a quantity)
            | _ -> refuse ()))
    // Cells picked or moved, each as it was; `others` are read beside them.
    let moved (cells: TypedExpr) (others: TypedExpr list) =
        anyOf carried others |> Result.bind (fun found ->
            if found then refuse () else claims cells |> Result.bind (numbers [ cells ]))
    match e.Kind with
    // A written tuple renames nothing: each member has the unit written for it.
    | _ when e.IdentityBoundary && not e.UnitLeft && (memberTypes env e.Type).IsSome ->
        tupleUnits env bound { e with IdentityBoundary = false } |> Result.bind (treeInto env e.Type) |> Result.map (fun () -> None)
    | _ when e.IdentityBoundary && not e.UnitLeft && (match env.Shared.Subst.Resolve e.Type with ArrayElem _ -> true | _ -> false) ->
        claims { e with IdentityBoundary = false } |> Result.bind (ascribedUnits env e.Type)
    // What holds no value of a quantity, or its own unit.
    | TExprLit _ | TExprVar _ | TExprQualified _ | TExprZero | TExprWildcard | TExprSection _ | TExprRange _ | TExprReverse _ | TExprArity _ -> walked ()
    // Names, blocks and arms: the value as it was. (The units of arms must agree.)
    | TExprLet _ | TExprBlock _ | TExprCompute _ | TExprIf _ | TExprMatch _ -> walked ()
    | TExprPure inner -> claims inner
    // A tuple goes on member by member (tupleUnits); an array of them, or of numbers in one unit.
    | TExprTuple parts -> parts |> List.fold (fun acc p -> acc |> Result.bind (fun () -> claims p |> Result.map ignore)) (Ok ()) |> Result.map (fun () -> None)
    | TExprArrayLit _ -> walked ()
    // A sum, a comparison: one scale. A product, a quotient: the units multiply. A power, a pure number: at magnitude 1.
    | TExprBinOp (_, (OpAdd | OpSub | OpMod | OpMinMax | OpMul | OpDiv | OpCaret | OpAnd | OpOr | OpEq | OpNeq | OpLt | OpLe | OpGt | OpGe | OpMath2 _), l, r) ->
        walked () |> Result.bind (numbers [ l; r ])
    | TExprUnaryOp ((OpNeg | OpNot | OpConj | OpReal | OpImag | OpArg | OpMath _ | OpCast _), inner) -> walked () |> Result.bind (numbers [ inner ])
    | TExprArrayNegate inner | TExprArrayConjugate inner -> claims inner |> Result.bind (numbers [ inner ])
    | TExprFma (a, b, c) -> walked () |> Result.bind (numbers [ a; b; c ])
    | TExprComplexLit (re, im) -> walked () |> Result.bind (numbers [ re; im ])
    | TExprProdSum operands -> walked () |> Result.bind (numbers operands)
    | TExprGram (l, r, _) -> walked () |> Result.bind (numbers [ l; r ])
    // A cell; a member, of a tuple whose units are known.
    | TExprIndex (arr, idxs, _) ->
        anyOf carried idxs |> Result.bind (fun found -> if found then refuse () else claims arr)
    | TExprTupleIndex (value, _) ->
        walked () |> Result.bind (function
            | Some u -> Ok (Some u)
            | None ->
                match tupleUnits env bound value |> Result.map (Option.map (fun tree -> (tree, e.Kind))) with
                | Error err -> Error err
                | Ok (Some (UnitNode _, _)) -> Ok None
                | Ok _ -> Ok (Some unitOpen))
    // A field has the unit its struct declares, and takes no other.
    | TExprField _ -> walked ()
    | TExprStruct (typeName, fields) ->
        let declared =
            match lookupTypeDef typeName env with
            | Some (TDIStruct (_, _, fieldTypes, _)) -> Map.ofList fieldTypes
            | _ -> Map.empty
        walked () |> Result.bind (fun claimed ->
            fields |> List.fold (fun acc (name, value) ->
                acc |> Result.bind (fun () ->
                    hidden value |> Result.bind (fun found ->
                        match Map.tryFind name declared with
                        | Some t when found -> tupleUnits env bound value |> Result.bind (treeInto env t)
                        | None when found -> refuse () |> Result.map ignore
                        | _ -> Ok ()))) (Ok ())
            |> Result.map (fun () -> claimed))
    | TExprAssign (_, value) -> walked () |> Result.bind (numbers [ value ])
    // A call: the callee's body read at these units (calledUnits), or the cells of an array the function gave.
    | TExprApp (f, args) ->
        let isArray = match env.Shared.Subst.Resolve f.Type with ArrayElem _ -> true | _ -> false
        (match f.Kind with
         | _ when isArray -> Ok None
         // (the handed function, or one that is known: no array)
         | TExprVar (_, vid, _) when env.ParamFunctions.ContainsKey vid -> Ok None
         | _ when holdsFunction env f.Type || (functionValues env bound f |> Option.exists (List.isEmpty >> not)) -> Ok None
         | TExprApp _ | TExprVar _ -> claims f
         | _ -> Ok None)
        |> Result.bind (function
            | Some u -> anyOf carried args |> Result.bind (fun found -> if found then refuse () else Ok (Some u))
            | None -> if isArray then anyOf carried args |> Result.bind (fun found -> if found then refuse () else claims f) else walked ())
    // A map: its kernel read at the cells. A fold: its kernel keeps the unit of the cells.
    | TExprApply info ->
        nestedKernelBody env bound info |> Result.bind (fun body ->
            match body with
            // (a kernel that is not read: what it does with a unit is not known, nor what it gives)
            | None ->
                let isNumber = match IR.stripUnits (match env.Shared.Subst.Resolve e.Type with ArrayElem at -> env.Shared.Subst.Resolve at.ElemType | t -> t) with IRTScalar (ETBool | ETString) -> false | _ -> true
                anyOf carried info.Arrays |> Result.bind (fun found ->
                    if found || info.Kernel.Kind.IsTExprLambda || info.Kernel.Kind.IsTExprReynolds then refuse ()
                    elif isNumber && (carriedUnits env e.Type).IsNone then Ok (Some unitOpen)
                    else walked ())
            | Some _ -> walked () |> Result.bind (numbers (info.Arrays |> List.collect (fun a -> match a.Kind with TExprZip members -> members | _ -> [ a ]))))
    | TExprFunctorMap (_, c) -> walked () |> Result.bind (numbers [ c ])
    // A loop reads no cell: a map over it does (TExprApply, whose arrays are the loop's).
    | TExprMethodFor _ -> walked ()
    // A join of maps gives a tuple of what each gives, and its fold folds each: member by member, as a tuple is.
    | TExprFusion _ | TExprParallel _ -> walked ()
    | TExprReduce (joined, _, _) when joined.Kind.IsTExprFusion || joined.Kind.IsTExprParallel ->
        walked () |> Result.bind (fun claimed ->
            tupleUnits env bound e |> Result.bind (function
                | Some _ -> Ok claimed
                | _ -> refuse ()))
    | TExprReduce (arr, _, _) | TExprMask (arr, _) | TExprSort (arr, _) -> walked () |> Result.bind (numbers [ arr ])
    // A function: read where it is called.
    | TExprLambda _ -> claimedUnits { env with ConvertsNothing = false } bound e
    // No cell is read.
    | TExprExtents inner | TExprRank inner -> claims inner |> Result.map (fun _ -> None)
    | TExprJoin (arrays, _) | TExprStack arrays -> together arrays
    | TExprUnion (l, r) | TExprIntersect (l, r) | TExprChoice (l, r) | TExprFallback (l, r) -> together [ l; r ]
    | TExprSubset (cells, _, lo, hi) -> moved cells [ lo; hi ]
    | TExprCompound (cells, mask) -> claims mask |> Result.bind (fun _ -> moved cells [])
    | TExprTranspose (cells, _, _) | TExprDecompact (cells, _) | TExprUnique cells -> moved cells []
    | TExprGuard (cond, cells) -> claims cond |> Result.bind (fun _ -> moved cells [])
    // EVERYTHING ELSE.
    | _ ->
        anyOf carried (typedExprChildren e) |> Result.bind (fun found -> if found then refuse () else walked ())

/// A quantity, or a value whose unit is not known.
and isQuantity (u: UnitSig) : bool = u.Open || not (unitCompatible u unitDimensionless) || isScaledNumber u

/// Has a tuple units (`tree`) that its type (`typed`) does not say?
and hidesUnits (tree: UnitTree) (typed: UnitTree) : bool =
    match tree, typed with
    | UnitLeaf (Some u), UnitLeaf (Some v) when isQuantity u -> u.Open || v.Open || not (unitCompatible u v) || not (unitSameScale u v)
    | UnitLeaf (Some u), _ -> isQuantity u
    | UnitNode ts, UnitNode vs when ts.Length = vs.Length -> List.exists2 hidesUnits ts vs
    | UnitNode ts, _ -> ts |> List.exists (fun t -> hidesUnits t (UnitLeaf None))
    | _ -> false

/// A tuple with these units under the written type `t`, in a body that converts nothing: each member in the unit written.
and treeInto (env: TypeEnv) (t: IRType) (tree: UnitTree option) : TypeResult<unit> =
    let rec into (written: UnitTree) (tree: UnitTree) : TypeResult<unit> =
        match written, tree with
        | UnitNode ws, UnitNode ts when ws.Length = ts.Length -> List.fold2 (fun acc w t -> acc |> Result.bind (fun () -> into w t)) (Ok ()) ws ts
        | UnitLeaf (Some w), UnitLeaf (Some u) when not w.Open && not u.Open && unitCompatible w u && unitSameScale w u -> Ok ()
        | _, UnitLeaf (Some u) when isQuantity u -> notFollowed "a written type" |> Result.map ignore
        | _, UnitNode ts when ts |> List.exists (fun t -> hidesUnits t (UnitLeaf None)) -> notFollowed "a written type" |> Result.map ignore
        | _ -> Ok ()
    match tree with
    | Some tree -> into (orWritten env t None) tree
    | None -> if hidesUnits (orWritten env t None) (UnitLeaf None) then notFollowed "a written type" |> Result.map ignore else Ok ()

and notFollowed (what: string) : TypeResult<UnitSig option> =
    Error (UnitMagnitudeErr ($"a value with a unit goes into {what} in the body of a function that is handed another function. That body is one for every such call, it converts nothing the handed "
                             + "function gives, and here it cannot be shown that no second scale meets it. Write what the function takes and gives in the parameter's type (`g: Float64<u> -> Float64<v>`)."))

/// A form the walk claims no unit for, though something in it has one: does it rightly take the unit away (true: a
/// comparison, an angle, a function of a pure number, a count, anything whose type holds no number), or is its unit NOT
/// KNOWN (false)? None: nothing is lost here, for its parts have been asked, or are where it is used. The default is "not
/// known": a form the walk does not follow, one added to the language too, makes the call read the body at its units.
and takesUnit (env: TypeEnv) (bound: Map<IRId, UnitSig option>) (e: TypedExpr) : bool option =
    match e.Kind with
    | TExprBlock _ | TExprLet _ | TExprIf _ | TExprMatch _ | TExprCompute _ | TExprPure _ | TExprTuple _ | TExprArrayLit _ | TExprVar _ -> None
    | TExprUnaryOp ((OpArg | OpNot | OpMath _), _) | TExprExtents _ | TExprRank _ | TExprArity _ | TExprBinOp (_, OpMath2 _, _, _) -> Some true
    // (a call: the callee's record says so, where it has one, and its loss is this body's already: unitSchemeTreeAt. The
    // type of the call may not be known yet, in the wrapper of a named kernel)
    | TExprApp (f, _) when (unitSchemeOf env f).IsSome -> Some true
    // (functions, loops and the arrays a map walks together: read where they are applied)
    | TExprZip _ -> None
    | _ when holdsFunction env e.Type || (env.Shared.Subst.Resolve e.Type).IsIRTLoop -> None
    // (a tuple whose members' units are known)
    | TExprTupleIndex _ | TExprApp _ | TExprIndex _ | TExprApply _ | TExprReduce _ when (memberTypes env e.Type).IsSome -> membersSaid env bound e
    | TExprFusion _ | TExprParallel _ -> membersSaid env bound e
    | _ -> Some (holdsNoNumber env e.Type)

/// takesUnit of a tuple: None, the units of its members are known.
and membersSaid (env: TypeEnv) (bound: Map<IRId, UnitSig option>) (e: TypedExpr) : bool option =
    match tupleUnits env bound e with
    | Ok (Some (UnitNode _)) | Error _ -> None
    | _ -> Some (holdsNoNumber env e.Type)

/// Has no value of this type a unit? (A struct's fields and a variant's payload have those their declaration writes.)
and holdsNoNumber (env: TypeEnv) (t: IRType) : bool =
    match IR.stripUnits (env.Shared.Subst.Resolve t) with
    | ArrayElem at -> holdsNoNumber env at.ElemType
    | IRTScalar (ETBool | ETString) | IRTUnit | IRTNat _ | IRTNamed _ | IRTIdxTagged _ | IRTGroupKeys _ -> true
    | IRTComputation t -> holdsNoNumber env t
    | IRTTuple parts -> List.forall (holdsNoNumber env) parts
    | _ -> false

and claimedUnits (env: TypeEnv) (bound: Map<IRId, UnitSig option>) (e: TypedExpr) : TypeResult<UnitSig option> =
    let combineBranches = joinBranchUnits
    // (a unit the first pass left open is what this walk is for)
    let elemOfType (t: IRType) = carriedUnits env t |> Option.filter (fun u -> not u.Open)
    // The unit of the cells of `arr`, whose walk gave `walked`. (The type of a kernel
    // parameter that shares its variable with another may carry the OTHER's unit:
    // PinnedParamUnits, G945.)
    let cellsOf (arr: TypedExpr) (walked: UnitSig option) =
        match arr.Kind with
        | TExprVar (_, id, _) when env.Shared.PinnedParamUnits.ContainsKey id -> walked
        | _ -> walked |> Option.orElse (elemOfType arr.Type)
    // Walk a subtree only for its ERRORS (mismatched ops inside call args,
    // assignment right-hand sides, conditions), discarding the signature.
    let errorsOnly sub = kernelBodyUnits env bound sub |> Result.map ignore
    let childrenOf (parts: TypedExpr list) =
        parts |> List.fold (fun acc part -> acc |> Result.bind (fun () -> errorsOnly part)) (Ok ())
    let productUnits (factors: TypedExpr list) =
        factors |> List.fold (fun acc factor ->
            acc |> Result.bind (fun (sofar: UnitSig option) ->
                kernelBodyUnits env bound factor |> Result.bind (unitRulesForOp OpMul sofar))) (Ok None)
    // Cells put into one array: one unit, in one scale.
    let cellsTogether (arrays: TypedExpr list) =
        arrays |> List.fold (fun acc a ->
            acc |> Result.bind (fun (sofar: UnitSig option) ->
                kernelBodyUnits env bound a |> Result.map (cellsOf a) |> Result.bind (combineBranches "the cells of one array" sofar))) (Ok None)
    // What a variable is given has its unit; another scale is converted by the
    // settled body (TypeCheckUnitSettle), which a differentiated body cannot.
    let assignmentUnits (target: TypedExpr) (value: TypedExpr) =
        kernelBodyUnits env bound target |> Result.bind (fun tu ->
        kernelBodyUnits env bound value |> Result.bind (fun vu ->
            match tu, vu with
            | Some t, Some v when not (unitCompatible t v) || not (unitSameScale t v) ->
                if recordUnitDemand t v then Ok ()
                elif not (unitCompatible t v) then Error (UnitMismatch ("assignment", ppUnitSig t, ppUnitSig v))
                elif Blade.Constraints.inAdBody () then requireSameScale "assignment" t v
                elif env.ConvertsNothing then unconverted' "an assignment" t v
                else Ok ()
            | _ -> Ok ()))
    match e.Kind with
    // An ascription `(e : Float64<meter>)` of a scalar has the written unit.
    | _ when e.IdentityBoundary && (IR.stripUnits (env.Shared.Subst.Resolve e.Type)).IsIRTScalar ->
        kernelBodyUnits env bound (withoutAscription env e) |> Result.bind (fun u ->
            // (a letter that nothing binds yet writes nothing over it)
            if e.UnitLeft && (carriedUnits env e.Type |> Option.forall _.Open) then Ok u else ascribedUnits env e.Type u)
    // (`let q = 2.0 : m` keeps the ascription in the literal's own type; a unit that
    // came to the literal through its variable, from the value beside it, is not its own.)
    | TExprLit _ when e.Type.IsIRTInfer -> Ok None
    | TExprLit _ -> Ok (IR.getUnits (env.Shared.Subst.Resolve e.Type))
    | TExprComplexLit (re, im) ->
        kernelBodyUnits env bound re |> Result.bind (fun ru ->
        kernelBodyUnits env bound im |> Result.bind (fun iu ->
        match ru, iu with
        | Some r, Some i when unitCompatible r i -> oneScale env "complex(re, im)" r i |> Result.map (fun () -> ru)
        | _ -> combineBranches "the two parts of complex(re, im)" ru iu))
    | _ when (unitConversionOf e).IsSome ->
        let inner, dst = (unitConversionOf e).Value
        errorsOnly inner |> Result.map (fun () -> Some dst)
    | TExprFma (a, b, c) ->
        kernelBodyUnits env bound a |> Result.bind (fun ua ->
        kernelBodyUnits env bound b |> Result.bind (fun ub ->
        kernelBodyUnits env bound c |> Result.bind (fun uc ->
        match fmaUnits ua ub uc, unitRulesForOp OpMul ua ub, uc with
        | Error _, Ok (Some p), Some u when recordUnitDemand p u -> Ok (Some p)
        | Ok r, Ok (Some p), Some u -> oneScale env "fma(a, b, c)" p u |> Result.map (fun () -> r)
        | r, _, _ -> r)))
    | TExprVar (_, varId, _) ->
        match Map.tryFind varId bound with
        | Some u -> Ok u
        | None when env.Shared.PinnedParamUnits.ContainsKey varId -> Ok env.Shared.PinnedParamUnits[varId]
        // ELEMENT-aware, like the TExprIndex / TExprReduce arms below: an
        // ARRAY-typed var carries no TOP-level annotation (`getUnits` only
        // reads IRTUnitAnnotated), so `ofType` reported None for one and a
        // kernel-body product involving it silently kept only the OTHER
        // operand's signature -- `let wt = w * ts` computed 1/day instead of
        // 1/day * day = dimensionless, and a nested `sin <@> wt` then
        // rejected on the param's own unit. A kernel body reads an array
        // elementwise, so the element signature is the right claim. (What
        // depends on a parameter of an enclosing lambda, open while that lambda is
        // typed, is unitOpen: no rule judges it before that lambda's own walk.)
        | None -> Ok (argumentUnit env e)
    // Two tuples compare member by member, and nothing there converts.
    | TExprBinOp (_, (OpEq | OpNeq | OpLt | OpLe | OpGt | OpGe), l, r) when (env.Shared.Subst.Resolve l.Type).IsIRTTuple ->
        let members (t: TypedExpr) =
            errorsOnly t |> Result.bind (fun () -> tupleUnits env bound t |> Result.map (orWritten env t.Type >> Some))
        members l |> Result.bind (fun lt ->
        members r |> Result.bind (fun rt -> joinTrees "a comparison of tuples" [ lt; rt ] |> Result.map (fun _ -> None)))
    | TExprBinOp (_, op, l, r) ->
        kernelBodyUnits env bound l |> Result.bind (fun lu ->
        kernelBodyUnits env bound r |> Result.bind (fun ru ->
        match unitRulesForOpWith op lu ru (Some r), op, lu, ru with
        // While a scheme is computed (recordUnitScheme): an equality op between two
        // probe-dependent signatures is an EQUATION the call must satisfy,
        // not a failure of the body -- record it and carry on.
        | Error _, (OpAdd | OpSub | OpMod | OpMinMax | OpMath2 "hypot"), Some a, Some b when recordUnitDemand a b -> Ok (Some a)
        | Error _, (OpEq | OpNeq | OpLt | OpLe | OpGt | OpGe | OpMath2 "atan2"), Some a, Some b
            when recordUnitDemand a b -> Ok None
        // A logarithm's two operands are each dimensionless at the call.
        | Error _, OpMath2 _, _, _
            when [ lu; ru ] |> List.choose id
                 |> List.forall (fun u -> (unitNormalize u).Dims.IsEmpty || recordUnitDemand u unitDimensionless) -> Ok None
        // Two scales of one unit: the settled body converts the right operand
        // (TypeCheckUnitSettle), which a differentiated body cannot.
        | Ok _, (OpAdd | OpSub | OpMod | OpMinMax | OpMath2 "hypot" | OpEq | OpNeq | OpLt | OpLe | OpGt | OpGe), Some a, Some b
            when unitCompatible a b && not (unitSameScale a b) && Blade.Constraints.inAdBody () ->
            requireSameScale "an operator inside a differentiated body" a b |> Result.map (fun () -> None)
        | Ok _, (OpAdd | OpSub | OpMod | OpMinMax | OpMath2 ("hypot" | "atan2") | OpEq | OpNeq | OpLt | OpLe | OpGt | OpGe), Some a, Some b
            when env.ConvertsNothing && (a.Open <> b.Open || (not a.Open && unitCompatible a b && not (unitSameScale a b))) ->
            unconverted' "an operator" a b |> Result.map (fun () -> None)
        | Ok _, (OpCaret | OpMath2 "log_base"), a, b
            when env.ConvertsNothing && ((op <> OpCaret && Option.exists isScaledNumber a) || Option.exists isScaledNumber b
                                         || (op = OpCaret && (staticPowExponent r).IsNone && Option.exists isScaledNumber a)) ->
            unconverted' "an operator on pure numbers" unitDimensionless (Option.orElse a b |> Option.defaultValue unitOpen) |> Result.map (fun () -> None)
        | res, _, _, _ -> res))
    | TExprUnaryOp (op, inner) ->
        kernelBodyUnits env bound inner |> Result.bind (fun u ->
            match unitRulesForUnaryOp op u, op, u with
            // (a pure number is read at magnitude 1, which nothing here converts it to)
            | Ok _, OpMath name, Some s when env.ConvertsNothing && not (List.contains name [ "sqrt"; "abs"; "sign" ]) && (s.Open || isScaledNumber s) ->
                unconverted' $"{name}()" unitDimensionless s |> Result.map (fun () -> None)
            // A transcendental of a probe-dependent value: the argument must
            // be dimensionless at the call.
            | Error e, OpMath "sqrt", Some s -> unitRootOrDemand s |> Option.map (Some >> Ok) |> Option.defaultValue (Error e)
            | Error _, OpMath _, Some s when recordUnitDemand s unitDimensionless -> Ok None
            | res, _, _ -> res)
    | TExprIf (cond, thenBr, elseBr) ->
        errorsOnly cond |> Result.bind (fun () ->
        kernelBodyUnits env bound thenBr |> Result.bind (fun tu ->
        kernelBodyUnits env bound elseBr |> Result.bind (fun eu ->
        combineBranches "conditional branches" tu eu
        |> convertedArms env bound tu eu [ thenBr; elseBr ])))
    | TExprMatch (scrut, cases) ->
        errorsOnly scrut |> Result.bind (fun () ->
            let bound = patternUnits env bound scrut cases
            cases |> List.fold (fun acc case ->
                acc |> Result.bind (fun (sofar: UnitSig option) ->
                    (match case.Guard with Some g -> kernelBodyUnits env bound g |> Result.map ignore | None -> Ok ()) |> Result.bind (fun () ->
                    kernelBodyUnits env bound case.Body) |> Result.bind (fun u ->
                        combineBranches "the arms of this `match`" sofar u
                        |> convertedArms env bound sofar u (cases |> List.map _.Body))))
                (Ok None))
    | TExprLet (name, varId, value, body) ->
        kernelBodyUnits env bound value |> Result.bind (fun vu ->
        kernelBodyUnits (passLet env bound name varId value) (Map.add varId vu bound) body)
    | TExprBlock (stmts, finalOpt) ->
        walkStatements env bound e stmts |> Result.bind (fun (env, b) ->
            match finalOpt with
            | Some f -> kernelBodyUnits env b f
            | None -> Ok None)
    // A read of an array's cells, written as an application.
    | TExprApp (f, args) when (match env.Shared.Subst.Resolve f.Type with ArrayElem _ -> true | _ -> false) ->
        childrenOf args |> Result.bind (fun () ->
        kernelBodyUnits env bound f |> Result.map (cellsOf f))
    | TExprApp (f, args) ->
        argumentUnits env bound args |> Result.bind (fun argUnits ->
            noteUnitCall env f argUnits
            callUnits env bound f args argUnits)
    // ELEMENT-aware like the TExprVar arm: an array PARAMETER carries its unit
    // in `bound`, not on its type, so reading only the type reported "no claim"
    // for `reduce(row, (+))` -- the whole body of `mean`. The operand is walked
    // for its own errors in any case (G672, G817), and what the walk says comes first:
    // the type of `r * r` over a row with no annotation is the row's own.
    | TExprIndex (arr, idxs, _) ->
        childrenOf idxs |> Result.bind (fun () ->
        kernelBodyUnits env bound arr |> Result.map (cellsOf arr))
    | TExprReduce (arr, kernel, init) ->
        kernelBodyUnits env bound arr |> Result.bind (fun au ->
        let cell = cellsOf arr au
        foldKeepsUnit env bound kernel cell |> Result.bind (fun () ->
        match init with
        | Some seed -> kernelBodyUnits env bound seed |> Result.bind (combineBranches "the seed of a fold and the cells it folds" cell) |> Result.map (fun _ -> cell)
        | None -> Ok cell))
    // The predicate of a mask and the key of a sort meet the operand's cells; what
    // comes back is those cells.
    | TExprMask (arr, slot) | TExprSort (arr, slot) ->
        kernelBodyUnits env bound arr |> Result.bind (fun au ->
        let cell = cellsOf arr au
        argumentsMeet env slot [ UnitLeaf cell ]
        |> Result.bind (fun () -> plainCalleeMeets env { Scope = env; Known = bound; Function = stageFunction env slot } [ UnitLeaf cell ])
        |> Result.bind (fun () ->
        kernelUnitsAt env bound slot [ UnitLeaf cell ] |> Result.map (fun _ -> cell)))
    // Contractions: sums of products.
    | TExprProdSum operands -> productUnits operands |> Result.map (fun u -> u |> Option.orElse (elemOfType e.Type))
    | TExprGram (l, r, _) -> productUnits [ l; r ] |> Result.map (fun u -> u |> Option.orElse (elemOfType e.Type))
    | TExprGramApply (l, r, v) -> productUnits [ l; r; v ] |> Result.map (fun u -> u |> Option.orElse (elemOfType e.Type))
    | TExprArrayLit (cells, _) ->
        cells |> List.fold (fun acc cell ->
            acc |> Result.bind (fun (sofar: UnitSig option) ->
                kernelBodyUnits env bound cell |> Result.bind (combineBranches "the elements of an array literal" sofar)))
            (Ok None)
    // A field takes its value as a parameter takes its argument.
    | TExprStruct (typeName, fields) ->
        let declared =
            match lookupTypeDef typeName env with
            | Some (TDIStruct (_, _, fieldTypes, _)) -> Map.ofList fieldTypes
            | _ -> Map.empty
        fields |> List.fold (fun acc (name, value) ->
            acc |> Result.bind (fun () ->
                kernelBodyUnits env bound value |> Result.bind (fun u ->
                    match Map.tryFind name declared with
                    | Some fieldTy -> slotMeets env $"field '{name}'" fieldTy value.Type u
                    | None -> Ok ())))
            (Ok ())
        |> Result.map (fun () -> None)
    // A member of a tuple in reach (`let (p, q) = (x * x, t)`) is what was put there.
    | TExprTupleIndex (value, { Kind = TExprLit (LitInt k) })
            when (match value.Kind with TExprVar (_, id, _) -> not (env.TupleUnits.ContainsKey id) | _ -> true) && (tupleMember env value k).IsSome ->
        errorsOnly value |> Result.bind (fun () -> kernelBodyUnits env bound (tupleMember env value k).Value)
    // ...and one of a tuple a call returns, or a choice gives, has the unit computed for it.
    | TExprTupleIndex (value, _) ->
        errorsOnly value |> Result.bind (fun () ->
        tupleUnits env bound e |> Result.map (function
            | Some (UnitLeaf (Some u)) -> Some u
            | _ -> projectionUnits env e |> Option.filter (fun u -> not u.Open)))
    | TExprField (value, _, _) ->
        errorsOnly value |> Result.map (fun () -> projectionUnits env e |> Option.filter (fun u -> not u.Open))
    | TExprAssign (target, value) -> assignmentUnits target value |> Result.map (fun () -> None)
    // A lambda that is a value here: its own open parameters are open in it.
    | TExprLambda info ->
        let inner = info.Params |> List.fold (fun m p -> if p.Type.IsIRTInfer then Map.add p.VarId (Some unitOpen) m else m) bound
        kernelBodyUnits env inner info.Body |> Result.map (fun _ -> None)
    // NESTED ELEMENTWISE MAP inside a kernel body (`lambda(w) -> { let e =
    // exp <@> (i * w * ts); ... }`). Without an arm here this fell to the
    // no-claim catch-all, which is why the nested apply's OWN unit check had
    // to reject eagerly -- and it ran during the OUTER lambda's body
    // inference, while `w` was still an unresolved infer var contributing no
    // units, so it judged a PROVISIONAL element signature (exactly the
    // dimensioned capture's own, `day`) and rejected a product that cancels.
    // That inner check now defers (buildApplyInfo); this arm is the recheck
    // that keeps the deferral from becoming a false acceptance. It is also
    // strictly more informative than the old catch-all: an array-typed
    // operand carries no TOP-level unit annotation, so the plain scalar walk
    // read every nested map as "no claim".
    | TExprApply info -> nestedApplyElemUnits env bound info
    // A `<$>` STAGE written in a kernel body is the same map (gap G672): a clash
    // of its body is deferred while the enclosing parameters are open
    // (functorMapOutputType), and this is where it is judged.
    | TExprFunctorMap (f, c) -> nestedStageElemUnits env bound f c e.Type
    // Cells picked or moved, and cells of two arrays: the unit they had.
    | TExprGuard (cond, cells) -> errorsOnly cond |> Result.bind (fun () -> kernelBodyUnits env bound cells)
    | TExprTranspose (cells, _, _) | TExprDecompact (cells, _) | TExprUnique cells -> kernelBodyUnits env bound cells |> Result.map (cellsOf cells)
    | TExprSubset (cells, _, lo, hi) -> childrenOf [ lo; hi ] |> Result.bind (fun () -> kernelBodyUnits env bound cells |> Result.map (cellsOf cells))
    | TExprCompound (cells, mask) -> errorsOnly mask |> Result.bind (fun () -> kernelBodyUnits env bound cells |> Result.map (cellsOf cells))
    | TExprChoice (l, r) | TExprFallback (l, r) | TExprUnion (l, r) | TExprIntersect (l, r) -> cellsTogether [ l; r ]
    | TExprJoin (arrays, _) | TExprStack arrays -> cellsTogether arrays
    // A join of maps is a tuple of what they give (tupleUnits).
    | TExprFusion (l, r) | TExprParallel (l, r) -> childrenOf [ l; r ] |> Result.map (fun () -> None)
    // `compute` is unit-transparent: it forces a computation to a value.
    | TExprCompute inner | TExprPure inner -> kernelBodyUnits env bound inner
    // A whole-array negation or conjugate changes no unit (c * conj(c) over meters cells is meters^2).
    | TExprArrayNegate inner | TExprArrayConjugate inner -> kernelBodyUnits env bound inner
    // Any other form is walked for its errors. What it makes of a value with a unit is NOT KNOWN, not a number without one:
    // the record of a body says so (UnitScheme.Lost), and where there is none it is refused.
    | _ ->
        typedExprChildren e |> List.map (kernelBodyUnits env bound) |> sequenceResults |> Result.bind (fun units ->
            if unitDemandsInWalk.Value.Value.IsNone && units |> List.exists (Option.exists (fun u -> not u.Open && isQuantity u))
               && (carriedUnits env e.Type).IsNone && takesUnit env bound e = Some false then
                Error (UnitMagnitudeErr "a value with a unit goes into a form whose unit is not known here, so nothing could say what it meets afterwards. Give the parameters of this function or kernel types that write their units (`x: Float64<u>`).")
            else Ok None)

/// A call in a kernel's body that two scales of one unit make the call of a unit instance: its arguments' units, for the
/// module-end pass (SharedTables.UnitCallUnits). Not while a body is read for another call, whose units are that call's.
and noteUnitCall (env: TypeEnv) (f: TypedExpr) (argUnits: UnitTree list) : unit =
    if not (Map.isEmpty env.Units) && not env.Shared.UnitCallsSettled && env.UnitWalks.IsEmpty && unitDemandsInWalk.Value.Value.IsNone && hasUnitInstance env f
       && unitSchemeOf env f |> Option.exists (fun scheme ->
            not (scaleClashes scheme argUnits).IsEmpty || (scheme.Lost && argUnits |> List.exists (fun u -> u.Any (fun _ -> true)))) then
        env.Shared.UnitCallUnits[f] <-
            match env.Shared.UnitCallUnits.TryGetValue f with
            | true, Some before when before <> argUnits -> None
            | true, None -> None
            | _ -> Some argUnits

/// `joined`, unless it refused two scales of one unit where one of the values chosen between has a parameter's
/// (scaleOfParam): the settled body converts the later one to the first (TypeCheckUnitSettle; decision G769).
and convertedArms (env: TypeEnv) (bound: Map<IRId, UnitSig option>) (a: UnitSig option) (b: UnitSig option) (arms: TypedExpr list)
                  (joined: TypeResult<UnitSig option>) : TypeResult<UnitSig option> =
    match joined, a, b with
    | Error _, Some ua, Some ub when unitCompatible ua ub && not (Blade.Constraints.inAdBody ()) && not env.ConvertsNothing
                                     && arms |> List.exists (scaleOfParam env bound) -> Ok a
    | _ -> joined

/// Is the scale of `e` WRITTEN (decision G769)? Only where that is shown: a name whose declaration spells a unit, a name of
/// the module, an ascription and a field that spell one, a constant, and what is made of such values alone. A parameter
/// that spells no unit has the scale of each call; a name nothing is known of may have come from one. A value without a
/// unit has no scale to ask for.
and scaleIsWritten (env: TypeEnv) (bound: Map<IRId, UnitSig option>) (e: TypedExpr) : bool =
    let seen = System.Collections.Generic.Dictionary<IRId, bool>()
    let unitless (e: TypedExpr) =
        if (memberTypes env e.Type).IsSome then
            not ((tupleUnits env bound e |> Result.defaultValue None |> orWritten env e.Type).Any (fun _ -> true))
        else match kernelBodyUnits env bound e with Ok (Some _) -> false | _ -> true
    let rec written (e: TypedExpr) : bool =
        // TAILCALLS-OFF: recurses over one expression; guarded by StackGuard.
        StackGuard.check "type checking" e.Span
        let part (e: TypedExpr) = written e || unitless e
        let withParams (parms: TypedParam list) (values: bool list) (body: TypedExpr) =
            (if parms.Length = values.Length then
                List.iter2 (fun (p: TypedParam) w -> seen[p.VarId] <- w || env.Shared.WrittenNames.Contains p.VarId) parms values)
            written body
        match e.Kind with
        | _ when (unitConversionOf e).IsSome -> written (fst (unitConversionOf e).Value)
        | _ when e.IdentityBoundary && not e.UnitLeft && writesUnit env e.Type -> true
        | TExprVar (name, vid, _) ->
            (match seen.TryGetValue vid with
             | true, known -> known
             | _ ->
                 // (a name its own value reads: a recursion adds nothing)
                 seen[vid] <- true
                 let r = named e name vid
                 seen[vid] <- r
                 r)
        | TExprBinOp (_, (OpEq | OpNeq | OpLt | OpLe | OpGt | OpGe | OpAnd | OpOr), _, _) -> true
        | TExprField (value, _, _) -> (projectionUnits env e).IsSome && (IR.stripUnits (env.Shared.Subst.Resolve value.Type)).IsIRTNamed || part value
        | TExprTupleIndex (value, { Kind = TExprLit (LitInt k) }) ->
            // (the tuple through the names it goes by: `let q = p`)
            let rec root (fuel: int) (value: TypedExpr) =
                match value.Kind with
                // (a name that is assigned again too: a store cannot change the scales its type has)
                | TExprVar (name, vid, _) when fuel > 0 && not (env.Shared.UnwrittenUnitParams.Contains vid) ->
                    (match env.Shared.BinderValues.TryGetValue vid, lookupVar name env with
                     | (true, v), _ -> root (fuel - 1) v
                     | _, Some { VarId = v; TypedValue = Some bound } when v = vid -> root (fuel - 1) bound
                     | _ -> value)
                | _ -> value
            (match (tupleMember env value k), value.Kind, (root 64 value).Kind with
             | _, TExprVar (_, vid, _), _ when env.Shared.WrittenNames.Contains vid -> true
             | Some member', _, _ -> written member'
             // (a member of a parameter that is a tuple: what its own type spells)
             | None, _, TExprVar (_, vid, _) when env.Shared.UnwrittenUnitParams.Contains vid ->
                 (match env.Shared.SpelledTypes.TryGetValue vid with
                  | true, IRTTuple parts when int k < parts.Length && spellsUnit parts[int k] -> true
                  | _ -> unitless e)
             | None, _, _ -> written value)
        | TExprIndex (arr, _, _) | TExprReduce (arr, _, _) | TExprMask (arr, _) | TExprSort (arr, _) -> part arr
        | TExprApp (f, args) ->
            (match env.Shared.Subst.Resolve f.Type, f.Kind with
             | ArrayElem _, _ -> part f
             | _, TExprLambda info -> withParams info.Params (args |> List.map part) info.Body
             | _ ->
                 match functionValues env bound f with
                 | Some (_ :: _ as callees) ->
                     callees |> List.forall (fun callee ->
                         let key, parms = calleeParams env callee
                         key |> Option.exists env.Shared.WrittenResultUnits.Contains
                         || args |> List.indexed |> List.forall (fun (i, a) ->
                             part a || (List.tryItem i parms |> Option.exists (fun (p: TypedParam) -> env.Shared.WrittenNames.Contains p.VarId))))
                 | _ -> List.forall part (f :: args))
        | TExprIf (_, a, b) -> part a && part b
        | TExprMatch (scrutinee, cases) ->
            for c in cases do noteTakenApart env scrutinee c.Pattern
            cases |> List.forall (fun c -> part c.Body)
        | TExprLet (_, vid, value, body) ->
            seen[vid] <- part value
            written body
        | TExprBlock (stmts, Some last) ->
            for stmt in stmts do
                match stmt with
                | TStmtLet b when not (env.Shared.WrittenNames.Contains b.VarId) && b.SubBindings.IsEmpty -> seen[b.VarId] <- part b.Value
                | _ -> ()
            written last
        | TExprApply info ->
            let operands = info.Arrays |> List.collect (fun a -> match a.Kind with TExprZip members -> members | _ -> [ a ])
            (match (stageFunction env info.Kernel).Kind with
             | TExprLambda li when li.Params |> List.tryHead |> Option.exists (fun p -> env.Shared.WrittenResultUnits.Contains p.VarId) -> true
             | TExprLambda li -> List.forall part operands && withParams li.Params (li.Params |> List.map (fun _ -> true)) li.Body
             | _ -> List.forall part (info.Kernel :: operands))
        | TExprLambda info -> written info.Body
        | _ -> typedExprChildren e |> List.forall part
    and named (e: TypedExpr) (name: string) (vid: IRId) : bool =
        if env.Shared.WrittenNames.Contains vid || env.Shared.ModuleNames.Contains vid || env.Shared.DeclaredFuncIds.Contains vid then true
        elif env.Shared.UnwrittenUnitParams.Contains vid then unitless e
        else
            match env.Shared.BinderValues.TryGetValue vid, env.Shared.TakenApart.TryGetValue vid with
            | (true, value), _ | _, (true, value) -> written value
            | _ ->
                match lookupVar name env with
                | Some { VarId = v; TypedValue = Some value } when v = vid -> written value
                // (the cell a lambda of the compiler's own is handed: the walk says so where its operand is unwritten)
                | _ -> isSynthesizedParam env name || unitless e
    written e

/// The key of a callee's records, and its parameters.
and calleeParams (env: TypeEnv) (callee: FunctionValue) : IRId option * TypedParam list =
    match callee.Function.Kind with
    | TExprLambda li -> (li.Params |> List.tryHead |> Option.map _.VarId), li.Params
    | TExprVar (_, vid, _) ->
        (match env.Shared.FuncUnitBodies.TryGetValue vid with
         | true, (_, parms, _) -> Some vid, parms
         | _ -> Some vid, [])
    | _ -> None, []

/// Does this value take the scale of a parameter that writes no unit?
and scaleOfParam (env: TypeEnv) (bound: Map<IRId, UnitSig option>) (e: TypedExpr) : bool = not (scaleIsWritten env bound e)

/// Do these two values, which an operator or a choice makes one, have two scales of one unit, one of them written by nobody?
/// Either side: the callable converts, and the scale of what it gives is nobody's (decision G769). A conversion inference
/// has put in already closes nothing: only a place does (scaleChoice).
and scalesMeet (env: TypeEnv) (bound: Map<IRId, UnitSig option>) (at: Span) (l: TypedExpr) (r: TypedExpr) : ScaleChoice option =
    let l, r = unconverted l, unconverted r
    match kernelBodyUnits env bound l, kernelBodyUnits env bound r with
    | Ok (Some a), Ok (Some b) when not a.Open && not b.Open && unitCompatible a b && not (unitSameScale a b)
                                    && not (unitSigMentionsProbe a) && not (unitSigMentionsProbe b) ->
        if scaleOfParam env bound l then Some { At = at; Param = a; Other = b }
        elif scaleOfParam env bound r then Some { At = at; Param = b; Other = a }
        else None
    | _ -> None

/// The value under the conversion factor inference put on it.
and unconverted (e: TypedExpr) : TypedExpr = match unitConversionOf e with Some (inner, _) -> unconverted inner | None -> e

/// Does the type `written` fix the scale of `value`? One quantity's: it writes a unit. A tuple's, and the cells' of an
/// array of tuples: every member of an open scale has a unit written for it -- `(Float64<km>, Float64)` says nothing of
/// what its second member holds.
and fixesScale (env: TypeEnv) (bound: Map<IRId, UnitSig option>) (taken: Map<IRId, ScaleChoice>) (inside: IRId list) (written: IRType) (value: TypedExpr) : bool =
    let resolve = env.Shared.Subst.Resolve
    // By the units the walk finds in the value; where it finds none, a number that may be a quantity needs one written.
    let rec leaf (p: IRType) (tree: UnitTree) =
        match resolve p, tree with
        | IRTTuple ps, UnitNode ts when ps.Length = ts.Length -> List.forall2 leaf ps ts
        | _, UnitLeaf None -> true
        | p, UnitLeaf (Some u) -> writesUnit env p || (unitCompatible u unitDimensionless && not (isScaledNumber u))
        | p, _ -> writesUnit env p
    let byUnits (parts: IRType list) (v: TypedExpr) =
        match tupleUnits env bound { v with IdentityBoundary = false } with
        | Ok (Some (UnitNode trees)) when trees.Length = parts.Length -> List.forall2 leaf parts trees
        | _ ->
            parts |> List.forall (fun p ->
                writesUnit env p
                || (match IR.stripUnits (resolve p) with
                    | IRTScalar (ETBool | ETString) -> true
                    | IRTScalar _ | IRTTuple _ | IRTInfer _ -> false
                    | _ -> true))
    // A plain number is written where the value has no dimension and magnitude 1: `let r: Float64 = f(d) / d`.
    let pureNumber (t: IRType) =
        let number =
            match IR.stripUnits (resolve t) with
            | ArrayElem at -> IR.stripUnits (resolve at.ElemType)
            | t -> t
        (match number with IRTScalar et -> et <> ETBool && et <> ETString | _ -> false)
        && (match kernelBodyUnits env bound { value with IdentityBoundary = false } with
            | Ok (Some u) -> not u.Open && unitCompatible u unitDimensionless && not (isScaledNumber u)
            | _ -> false)
    let members (parts: IRType list) (v: TypedExpr) =
        match v.Kind with
        | TExprTuple vs when vs.Length = parts.Length ->
            List.forall2 (fun p v -> fixesScale env bound taken inside p v || (scaleChoice env bound taken inside v).IsNone) parts vs
        | _ -> byUnits parts v
    match resolve written with
    | IRTTuple parts -> members parts value
    | ArrayElem at ->
        (match resolve at.ElemType, value.Kind with
         | IRTTuple parts, TExprArrayLit (cells, _) -> cells |> List.forall (members parts)
         | IRTTuple parts, _ -> byUnits parts value
         | _ -> writesUnit env written || pureNumber written)
    | t -> writesUnit env t || pureNumber t

/// THE SCALE NOBODY WROTE (decision G769, the owner's of 2026-12-27). Where two scales of one unit meet and one of them is
/// written by nobody, the callable converts, and the scale of what it gives is OPEN. This walk gives the open scale of
/// `e`, and refuses it (BL3041) wherever it does not know the form: AN OPEN VALUE IS REFUSED BY DEFAULT.
///
/// It is ACCEPTED, and closed, only in a place whose unit the program spells -- a return type, a binding's annotation, a
/// parameter, a field or a payload, an ascription; never a letter, never a type that was inferred -- or, dimensionless,
/// where a plain number is spelled (fixesScale); compared with another quantity (the right one is converted); read as a
/// pure number (`exp(q / w)`) or for its sign, or as the key of a sort; and as what the kernel of a fold gives back over
/// cells whose scale is written, being one of those cells.
///
/// It is HANDED ON, still open, only by a form that maps one physical quantity to one, so that to convert its result is to
/// convert its operand: negation, abs, conjugate and the parts of a complex, a cast between float widths, a product, a
/// quotient, a constant power and a root (the factor goes through), a sum with a quantity, a fold by `+ - min max`; and by
/// what only names or picks the value: compute, a block's last expression, an arm, a cell, a member, a literal, a name that
/// is never assigned, a call's result and a map's cells. A parameter that writes no unit is such a name: the body is read
/// with it open, by this same rule; where the body cannot be read, the argument is refused.
///
/// `taken`: the names in reach that hold an open value. `inside`: the functions being read. The refusals are kept while a
/// module is judged (SharedTables.BareMeetings); without that the walk only answers.
and scaleChoice (env: TypeEnv) (bound: Map<IRId, UnitSig option>) (taken: Map<IRId, ScaleChoice>) (inside: IRId list) (e: TypedExpr) : ScaleChoice option =
    // TAILCALLS-OFF: recurses over one expression; guarded by StackGuard.
    StackGuard.check "type checking" e.Span
    let look = scaleChoice env bound taken inside
    let judging = env.Shared.BareMeetings
    let fixes = fixesScale env bound taken inside
    let refuse = refuseOpen env
    let closed (place: string) (v: TypedExpr) =
        match look v with
        | Some c -> refuse v.Span c (Some place)
        | None -> ()
    let into (place: string) (written: IRType) (v: TypedExpr) =
        let own = look v
        match own with
        | Some c when not (fixes written v) -> refuse v.Span c (Some place)
        | _ -> ()
    let visit (v: TypedExpr) = look v |> ignore
    let meet = bareBesideOpen env bound
    let together = openTogether env bound taken inside e.Span
    // The call of `callee` with these arguments: its body, read with each parameter open that was handed an open value.
    let rec enter (callee: FunctionValue) (args: (TypedExpr * ScaleChoice option) list) (argUnits: UnitTree list) (functions: FunctionValue list option list) : ScaleChoice option =
        let unread () =
            for (a, c) in args do
                match c with
                | Some c -> refuse a.Span c (Some "the parameter this value is handed to")
                | None -> ()
            None
        match callee.Function.Kind, args with
        | TExprCompose (OpCompose, f, g), [ (a, _) ] ->
            let one (stage: TypedExpr) = functionValues { callee.Scope with UnitWalks = env.UnitWalks } callee.Known stage
            (match one f, one g with
             | Some [ first ], Some [ second ] ->
                 let between = enter first args argUnits functions
                 let units = calledOneUnits env first functions argUnits |> Result.toOption |> Option.flatten |> Option.flatten
                 enter second [ (a, between) ] [ UnitLeaf units ] [ None ]
             | _ -> unread ())
        | _ ->
        let key, parms = calleeParams env callee
        if parms.Length <> args.Length then unread ()
        else
        let writesNumber (p: TypedParam) = env.Shared.PlainNames.Contains p.VarId
        let open' =
            List.zip parms args |> List.choose (fun (p, (a, c)) ->
                match c with
                | Some _ when env.Shared.WrittenNames.Contains p.VarId && fixes p.Type a -> None
                | Some _ when env.Shared.SpelledTypes.ContainsKey p.VarId && fixes env.Shared.SpelledTypes[p.VarId] a -> None
                | Some _ when writesNumber p && fixes p.Type a -> None
                | Some c -> Some (p, a, c)
                | None -> None)
        let functionHanded = List.zip args functions |> List.exists (fun ((_, c), fs) -> c.IsSome && Option.isSome fs)
        let writtenResult (key: IRId) (found: ScaleChoice option) =
            match found, env.Shared.Subst.Resolve callee.Function.Type with
            | Some _, FuncElem (_, r) when env.Shared.WrittenResultUnits.Contains key || env.Shared.PlainResults.Contains key ->
                let spelled = match env.Shared.SpelledResults.TryGetValue key with | true, t -> t | _ -> r
                if (memberTypes env spelled).IsNone && env.Shared.WrittenResultUnits.Contains key then None
                elif fixes spelled e then None
                else found
            | _ -> found
        match key with
        | _ when functionHanded -> unread ()
        // (a call of itself with an open argument: each round could open it again)
        | Some key when List.contains key inside -> if open'.IsEmpty then None else unread ()
        | Some key ->
            // (a zero is no unit of the arguments, by which the answer is kept)
            let memo = judging.IsSome && callee.Function.Kind.IsTExprVar && open'.IsEmpty && List.forall Option.isNone functions
                       && not (args |> List.exists (fun (a, _) -> isZeroNumber env a || not (zeroPaths env a).IsEmpty))
            (match env.Shared.JudgedScales.TryGetValue (struct (key, argUnits)) with
             | true, known when memo -> known |> Option.map (fun (struct (at, p, o)) -> { At = at; Param = p; Other = o })
             | _ ->
                 let walk = { Callee = callee.Function; EnteredAt = argUnits; EnteredWith = functions; Assumed = None; Consulted = false }
                 match enterCallee env callee functions argUnits walk with
                 | Some (scope, known, body) ->
                     // (the cell a lambda of the compiler's own is handed has the scale of its operand)
                     for (p, (a, _)) in List.zip parms args do
                         if isSynthesizedParam env p.Name && not (scaleIsWritten env bound a) then env.Shared.UnwrittenUnitParams.Add p.VarId |> ignore
                     let taken = open' |> List.fold (fun m (p, _, c) -> Map.add p.VarId c m) taken
                     // (two parameters that share a type variable have one type, and each the unit of what it is handed: G945)
                     let known =
                         List.zip parms argUnits |> List.fold (fun m (p, u: UnitTree) ->
                             if u.IsUnitLeaf && env.Shared.UnwrittenUnitParams.Contains p.VarId then Map.add p.VarId u.Unit m else m) known
                     // (a kernel's parameter over cells whose scale is written: a fold over it gives one of those cells)
                     for (p, (a, c)) in List.zip parms args do
                         if callee.Function.Kind.IsTExprLambda && c.IsNone && scaleIsWritten env bound a then env.Shared.WrittenCells.Add p.VarId |> ignore
                         else env.Shared.WrittenCells.Remove p.VarId |> ignore
                         env.Shared.ZeroMembers[p.VarId] <- zeroPaths env a
                         for k in 0 .. (memberTypes env a.Type |> Option.map List.length |> Option.defaultValue 0) - 1 do
                             let isBare =
                                 match tupleMember env a (int64 k) with
                                 | Some m -> not (isZeroNumber env m) && (look m).IsNone && (match kernelBodyUnits env bound m with Ok None -> true | _ -> false)
                                 | None -> false
                             if isBare then env.Shared.BareMembers.Add (struct (p.VarId, k)) |> ignore
                             else env.Shared.BareMembers.Remove (struct (p.VarId, k)) |> ignore
                         if isZeroNumber env a then env.Shared.ZeroParams.Add p.VarId |> ignore
                         else env.Shared.ZeroParams.Remove p.VarId |> ignore
                     let found = scaleChoice scope known taken (key :: inside) body |> writtenResult key
                     (if memo then env.Shared.JudgedScales[struct (key, argUnits)] <- found |> Option.map (fun c -> struct (c.At, c.Param, c.Other)))
                     found
                 | None -> unread ())
        | None -> unread ()
    // A function `f` read at cells: the kernel of a map, the predicate of a mask, the key of a sort.
    let atCells (f: TypedExpr) (operands: TypedExpr list) (copies: int) : ScaleChoice option =
        let args = operands |> List.map (fun a -> (a, look a)) |> List.replicate copies |> List.concat
        let unitsAt (a: TypedExpr) =
            if (memberTypes env a.Type).IsNone then UnitLeaf (nestedOperandElemUnits env bound a |> Result.defaultValue None)
            else tupleUnits env bound a |> Result.defaultValue None |> orWritten env a.Type
        let units = operands |> List.map unitsAt |> List.replicate copies |> List.concat
        let rec bare (k: TypedExpr) = match k.Kind with TExprReynolds (inner, _) -> bare inner | _ -> k
        let f = bare f
        let callees =
            match f.Kind with
            | TExprLambda _ -> Some [ { Scope = env; Known = bound; Function = f } ]
            | _ -> functionValues env bound f
        match callees with
        | Some (_ :: _ as callees) -> callees |> List.map (fun c -> enter c args units (units |> List.map (fun _ -> None))) |> List.tryPick id
        | _ ->
            for (a, c) in args do c |> Option.iter (fun c -> refuse a.Span c (Some "the function these cells are handed to"))
            None
    match e.Kind with
    // An ascription, that spells a unit or, of a dimensionless value, a number. With a letter it says nothing.
    | _ when e.IdentityBoundary && not e.UnitLeft ->
        into "the type written here" e.Type { e with IdentityBoundary = false }
        None
    // (a conversion inference put in closes nothing: the place it was made for does)
    | _ when (unitConversionOf e).IsSome -> look (unconverted e)
    | TExprVar (_, vid, _) -> Map.tryFind vid taken
    // Two quantities compared: converted. The answer is a Bool.
    | TExprBinOp (_, (OpEq | OpNeq | OpLt | OpLe | OpGt | OpGe | OpMath2 "atan2"), l, r) ->
        let l, r = unconverted l, unconverted r
        meet e.Span (l, look l) (r, look r)
        None
    | TExprBinOp (_, (OpAnd | OpOr), l, r) -> visit l; visit r; None
    | TExprBinOp (_, (OpAdd | OpSub | OpMod | OpMinMax | OpMath2 "hypot"), l, r) -> together [ l; r ]
    | TExprBinOp (_, (OpMul | OpDiv), l, r) ->
        let cl, cr = look l, look r
        cl |> Option.orElse cr
    | TExprBinOp (_, OpCaret, b, n) ->
        closed "the exponent of ^" n
        if (staticPowExponent n).IsSome then look b else (closed "the base of a power that is not known" b; None)
    | TExprUnaryOp ((OpNeg | OpConj | OpReal | OpImag | OpMath ("abs" | "sqrt")), inner) -> look inner
    | TExprUnaryOp (OpCast ("Float32" | "Float64" | "Complex64" | "Complex128"), inner) -> look inner
    // (a sign and a direction are the same in every scale; the others read a pure number, converted to magnitude 1)
    | TExprUnaryOp ((OpNot | OpArg | OpMath "sign"), inner) -> visit inner; None
    | TExprUnaryOp (OpMath name, inner) when not (List.contains name [ "floor"; "ceil"; "round"; "trunc" ]) -> visit inner; None
    | TExprArrayNegate inner | TExprArrayConjugate inner | TExprCompute inner | TExprPure inner -> look inner
    | TExprFma (a, b, c) -> together [ { e with Kind = TExprBinOp (Elementwise, OpMul, a, b); IdentityBoundary = false }; c ]
    | TExprComplexLit (re, im) -> together [ re; im ]
    | TExprIf (cond, a, b) ->
        visit cond
        together [ a; b ]
    | TExprMatch (scrutinee, cases) ->
        let scrutinized = look scrutinee
        let bound = patternUnits env bound scrutinee cases
        let taken =
            match scrutinized with
            | Some c ->
                cases |> List.collect (fun k -> k.Pattern.Bindings) |> List.fold (fun m (_, id, _) ->
                    match env.Shared.TakenApart.TryGetValue id with
                    | true, value when (look value).IsNone -> m
                    | _ -> Map.add id c m) taken
            | None -> taken
        // (`match x + h with | 2.5 -> ..`: the pattern is a bare number)
        let rec literals (p: TypedPattern) =
            match p.Kind with
            | TPatLit (LitInt n) when n <> 0L -> true
            | TPatLit (LitFloat v) when v <> 0.0 -> true
            | TPatTuple parts -> parts |> List.exists literals
            | TPatGuarded (inner, _) -> literals inner
            | _ -> false
        (match scrutinized with
         | Some c when cases |> List.exists (fun k -> literals k.Pattern) -> refuse scrutinee.Span c None
         | _ -> ())
        let look = scaleChoice env bound taken inside
        for c in cases do c.Guard |> Option.iter (look >> ignore)
        openTogether env bound taken inside e.Span (cases |> List.map _.Body)
    | TExprLet (name, vid, value, body) ->
        let env', bound' = enterLet env bound name vid value
        let taken = match look value with Some c -> Map.add vid c taken | None -> taken
        scaleChoice env' bound' taken inside body
    | TExprBlock (stmts, final) ->
        let env, bound, taken = scaleStatements env bound taken inside e stmts final
        final |> Option.bind (scaleChoice env bound taken inside)
    // A cell, a member, and the literals they are taken from.
    | TExprIndex (arr, idxs, _) ->
        idxs |> List.iter (closed "an index")
        look arr
    | TExprTupleIndex (value, { Kind = TExprLit (LitInt k) }) ->
        (match tupleMember env value k with
         | Some member' -> look member'
         | None ->
             // (an open value has a unit: a member that is known to have none is a number beside it)
             let known = tupleUnits env bound value |> Result.defaultValue None |> orWritten env value.Type
             // (so is one that was a bare number where this call was made. A member that only has no unit is not enough: an open
             // value may have gone into a member written as a plain number.)
             let handed = match value.Kind with TExprVar (_, vid, _) -> env.Shared.BareMembers.Contains (struct (vid, int k)) | _ -> false
             match known.At [ int k ], look value with
             | UnitLeaf None, Some _ when (match known with UnitNode _ -> true | UnitLeaf _ -> false) && (handed || isCount env e.Type) -> None
             | _, own -> own)
    | TExprTuple parts -> parts |> List.map look |> List.tryPick id
    | TExprArrayLit (cells, _) -> together cells
    // (what a fold gives is one of its cells; a product of them has no unit that is known)
    | TExprReduce (arr, kernel, init) ->
        let own = look arr
        init |> Option.iter (fun seed ->
            meet e.Span (arr, own) (seed, look seed)
            closed "the seed of a fold" seed)
        (match (stageFunction env kernel).Kind with
         | TExprSection (OpAdd | OpSub | OpMinMax) -> own
         | TExprSection _ ->
             own |> Option.iter (fun c -> refuse arr.Span c (Some "a fold by this operator"))
             None
         | _ ->
             let given = atCells kernel [ arr ] 2
             let cellsWritten =
                 scaleIsWritten env bound arr || (match arr.Kind with TExprVar (_, vid, _) -> env.Shared.WrittenCells.Contains vid | _ -> false)
             if own.IsNone && cellsWritten then None else own |> Option.orElse given)
    // (a predicate answers a Bool, and only the order of the keys is read)
    | TExprMask (arr, slot) | TExprSort (arr, slot) ->
        atCells slot [ arr ] 1 |> ignore
        if e.Kind.IsTExprMask then None else look arr
    // (cells picked or moved, each as it was)
    | TExprCompound (dense, mask) ->
        visit mask
        look dense
    | TExprSubset (arr, _, lo, hi) ->
        closed "the bound of a subset" lo
        closed "the bound of a subset" hi
        look arr
    | TExprTranspose (arr, _, _) | TExprDecompact (arr, _) -> look arr
    | TExprStruct (typeName, fields) ->
        let declared =
            match lookupTypeDef typeName env with
            | Some (TDIStruct (_, _, fieldTypes, _)) -> Map.ofList fieldTypes
            | _ -> Map.empty
        for name, value in fields do
            let place = $"the field '{name}' of '{typeName}'"
            match Map.tryFind name declared with
            | Some t -> into place t value
            | None -> closed place value
        None
    // (no cell is read)
    | TExprExtents inner | TExprRank inner -> visit inner; None
    | TExprApp (f, args) when (match env.Shared.Subst.Resolve f.Type with ArrayElem _ -> true | _ -> false) ->
        args |> List.iter (closed "an index")
        look f
    | TExprApp (f, args) ->
        // (the payload of a variant is written with its type)
        (match f.Kind, env.Shared.Subst.Resolve f.Type, args with
         | TExprVar (name, _, _), FuncElem ([ payload ], _), [ a ] when Map.containsKey name env.VariantTags && (lookupVar name env).IsNone ->
             into $"the payload of '{name}'" payload a
             None
         | _ ->
             (match f.Kind with
              | TExprVar _ | TExprLambda _ -> ()
              | _ -> closed "the function called here" f)
             let given = args |> List.map (fun a -> (a, look a))
             // (a name the walk knows to have no unit has none in a tuple too, whatever its type took from its neighbour's)
             let rec asKnown (a: TypedExpr) (tree: UnitTree) : UnitTree =
                 match a.Kind, tree with
                 | TExprTuple parts, UnitNode trees when parts.Length = trees.Length -> UnitNode (List.map2 asKnown parts trees)
                 | TExprVar (_, vid, _), UnitLeaf _ when Map.tryFind vid bound = Some None -> UnitLeaf None
                 | _ -> tree
             let argUnits = args |> List.map (fun a -> match argumentUnits env bound [ a ] with Ok [ u ] -> asKnown a u | _ -> UnitLeaf None)
             let functions = args |> List.map (functionsHeldBy env bound)
             match functionValues env bound f with
             | Some (_ :: _ as callees) -> callees |> List.map (fun callee -> enter callee given argUnits functions) |> List.tryPick id
             | _ ->
                 for (a, c) in given do c |> Option.iter (fun c -> refuse a.Span c (Some "the parameter this value is handed to"))
                 None)
    | TExprApply info ->
        let rec lambdaOf (k: TypedExpr) = match k.Kind with TExprLambda li -> Some li | TExprReynolds (inner, _) -> lambdaOf inner | _ -> None
        let operands =
            lambdaOf info.Kernel |> Option.bind (fun li -> kernelOperands env li.Params.Length info.Arrays)
            |> Option.defaultWith (fun () -> info.Arrays |> List.collect (fun a -> match a.Kind with TExprZip members -> members | _ -> [ a ]))
        atCells info.Kernel operands 1
    | TExprFunctorMap (f, c) -> atCells f [ c ] 1
    // A function that is a value: it may be called anywhere, so an open value it captures, or makes of what it captures, is
    // refused where it is made (by what holds it).
    | TExprLambda info ->
        let captured = taken |> Map.tryPick (fun id c -> if readsName id info.Body then Some c else None)
        let unknown = info.Params |> List.fold (fun m p -> if env.Shared.WrittenNames.Contains p.VarId then m else Map.add p.VarId (Some unitOpen) m) bound
        // (what it makes of its own parameters alone is judged where it is called, at what it is handed)
        let made =
            if List.isEmpty (outerScales env bound (info.Params |> List.map _.VarId |> Set.ofList) info.Body) then None
            else scaleChoice env unknown taken inside info.Body
        if info.Params |> List.tryHead |> Option.exists (fun p -> env.Shared.WrittenResultUnits.Contains p.VarId) then None
        else captured |> Option.orElse made
    // EVERYTHING ELSE: an open value is refused.
    | _ ->
        typedExprChildren e |> List.iter (closed "this use of it")
        None

/// The names from around a function's body whose scale nobody wrote. `own`: the names the body itself binds.
and outerScales (env: TypeEnv) (bound: Map<IRId, UnitSig option>) (own: Set<IRId>) (e: TypedExpr) : IRId list =
    // TAILCALLS-OFF: recurses over one expression; guarded by StackGuard.
    StackGuard.check "type checking" e.Span
    match e.Kind with
    | TExprVar (_, vid, _) -> if own.Contains vid || holdsFunction env e.Type || scaleIsWritten env bound e then [] else [ vid ]
    | TExprLambda info -> outerScales env bound (info.Params |> List.fold (fun m p -> Set.add p.VarId m) own) info.Body
    | TExprLet (_, vid, value, body) -> outerScales env bound own value @ outerScales env bound (Set.add vid own) body
    | TExprBlock (stmts, _) ->
        let own =
            stmts |> List.fold (fun m stmt ->
                match stmt with
                | TStmtLet b -> b.SubBindings |> List.fold (fun m (_, id, _) -> Set.add id m) (Set.add b.VarId m)
                | TStmtForIn (_, id, _, _, _) -> Set.add id m
                | _ -> m) own
        typedExprChildren e |> List.collect (outerScales env bound own)
    | TExprMatch (_, cases) ->
        let own = cases |> List.collect (fun c -> c.Pattern.Bindings) |> List.fold (fun m (_, id, _) -> Set.add id m) own
        typedExprChildren e |> List.collect (outerScales env bound own)
    | _ -> typedExprChildren e |> List.collect (outerScales env bound own)

/// Is the function named `id` read in `e` other than to call it, or in a function that may outlive the block?
and escapes (id: IRId) (e: TypedExpr) : bool =
    // TAILCALLS-OFF: recurses over one expression; guarded by StackGuard.
    StackGuard.check "type checking" e.Span
    match e.Kind with
    | TExprVar (_, vid, _) -> vid = id
    | TExprApp ({ Kind = TExprVar (_, vid, _) }, args) when vid = id -> args |> List.exists (escapes id)
    | TExprApp ({ Kind = TExprLambda info }, args) -> escapes id info.Body || args |> List.exists (escapes id)
    | TExprApply ({ Kernel = { Kind = TExprLambda li } } as info) -> escapes id li.Body || info.Arrays |> List.exists (escapes id)
    | TExprLambda info -> readsName id info.Body
    | _ -> typedExprChildren e |> List.exists (escapes id)

/// An integer that carries no unit, by its type?
and isCount (env: TypeEnv) (t: IRType) : bool =
    match env.Shared.Subst.Resolve t with
    | IRTScalar (ETInt32 | ETInt64 | ETNat32 | ETNat64) -> true
    | _ -> false

/// Is the variable `id` read by a function in `e` that is not applied where it is written?
and heldByFunction (id: IRId) (e: TypedExpr) : bool =
    // TAILCALLS-OFF: recurses over one expression; guarded by StackGuard.
    StackGuard.check "type checking" e.Span
    match e.Kind with
    | TExprLambda info -> readsName id info.Body
    | TExprApp ({ Kind = TExprLambda info }, args) -> heldByFunction id info.Body || args |> List.exists (heldByFunction id)
    | TExprApply ({ Kernel = { Kind = TExprLambda li } } as info) -> heldByFunction id li.Body || info.Arrays |> List.exists (heldByFunction id)
    | _ -> typedExprChildren e |> List.exists (heldByFunction id)

/// Keeps the refusal of an open value (BL3041): at a place that writes no unit (named), or beside a bare number.
and refuseOpen (env: TypeEnv) (at: Span) (c: ScaleChoice) (place: string option) : unit =
    env.Shared.BareMeetings |> Option.iter (fun found -> found.Add (struct ((if at.StartLine > 0 then at else c.At), c.Param, c.Other, place)))

/// Is this number written as zero, or a parameter that was handed one?
and isZeroNumber (env: TypeEnv) (e: TypedExpr) : bool =
    match e.Kind with
    | TExprZero | TExprLit (LitInt 0L) | TExprLit (LitFloat 0.0) -> true
    | TExprUnaryOp (_, inner) | TExprCompute inner -> isZeroNumber env inner
    | TExprBlock (_, Some last) | TExprLet (_, _, _, last) -> isZeroNumber env last
    | TExprIf (_, a, b) -> isZeroNumber env a && isZeroNumber env b
    | TExprVar (_, vid, _) ->
        env.Shared.ZeroParams.Contains vid
        || (match env.Shared.TakenApart.TryGetValue vid with
            | true, ({ Kind = TExprTupleIndex _ } as member') -> isZeroNumber env member'
            | _ -> false)
    | TExprTupleIndex (value, { Kind = TExprLit (LitInt k) }) -> zeroPaths env value |> List.contains [ int k ]
    | _ -> false

/// Where in this tuple a zero stands, member of member.
and zeroPaths (env: TypeEnv) (e: TypedExpr) : int list list =
    // TAILCALLS-OFF: recurses over one expression; guarded by StackGuard.
    StackGuard.check "type checking" e.Span
    match (stageFunction env e).Kind with
    | TExprTuple parts ->
        parts |> List.mapi (fun k part -> (if isZeroNumber env part then [ [ k ] ] else []) @ (zeroPaths env part |> List.map (fun path -> k :: path))) |> List.concat
    | TExprVar (_, vid, _) -> (match env.Shared.ZeroMembers.TryGetValue vid with | true, paths -> paths | _ -> [])
    | TExprTupleIndex (value, { Kind = TExprLit (LitInt k) }) ->
        zeroPaths env value |> List.choose (function first :: rest when first = int k && not rest.IsEmpty -> Some rest | _ -> None)
    | TExprCompute inner | TExprBlock (_, Some inner) | TExprLet (_, _, _, inner) -> zeroPaths env inner
    | TExprIf (_, a, b) ->
        let inBoth = zeroPaths env b
        zeroPaths env a |> List.filter (fun path -> List.contains path inBoth)
    // (what a function returns, where its text says zero)
    | TExprApp ({ Kind = TExprVar (_, vid, _) }, _) ->
        (match env.Shared.FuncUnitBodies.TryGetValue vid with
         | true, (_, _, { Kind = TExprTuple parts }) -> parts |> List.indexed |> List.choose (fun (k, part) -> if isZeroNumber env part then Some [ k ] else None)
         | _ -> [])
    | _ -> []

/// A bare number beside an open value: nobody says in which scale it is. Zero is the same number in every scale.
and bareBesideOpen (env: TypeEnv) (bound: Map<IRId, UnitSig option>) (at: Span) (l: TypedExpr, cl: ScaleChoice option) (r: TypedExpr, cr: ScaleChoice option) : unit =
    let isBare (e: TypedExpr) =
        let isNumber (t: IRType) = match IR.stripUnits (env.Shared.Subst.Resolve t) with IRTScalar et -> et <> ETBool && et <> ETString | _ -> false
        // (a parameter of a callee read for this call has an open type still; what it is given says that it is a bare number)
        let givenBare (e: TypedExpr) =
            match e.Kind with
            | TExprVar (_, vid, _) -> Map.tryFind vid bound = Some None && not (env.TupleUnits.ContainsKey vid)
            | TExprTupleIndex _ -> (match tupleUnits env bound e with Ok (Some (UnitLeaf None)) -> true | _ -> false)
            | _ -> false
        let number =
            match IR.stripUnits (env.Shared.Subst.Resolve e.Type) with
            | ArrayElem at -> isNumber at.ElemType || (env.Shared.Subst.Resolve at.ElemType).IsIRTInfer && givenBare e
            | IRTInfer _ -> givenBare e
            | t -> isNumber t
        // (a literal may have been given the unit of the place it stands in: the program wrote a number)
        let isLiteral = not e.IdentityBoundary && isLiteralOnly env.Shared.Subst e
        number && not (isZeroNumber env e) && (isLiteral || (match kernelBodyUnits env bound e with Ok None -> true | _ -> false))
    match cl, cr with
    | Some c, None when isBare r -> refuseOpen env at c None
    | None, Some c when isBare l -> refuseOpen env at c None
    // A value that counts as open but has no unit: a bare number that came in a tuple with an open value, or an open value
    // that lost its unit in a place written as a plain number. Beside an open one, neither says in which scale it is.
    | Some c, Some _ when not (obj.ReferenceEquals (l, r)) && (isBare l || isBare r) -> refuseOpen env at c None
    | _ -> ()

/// The open scale of values that are made one quantity, by an operator, a choice, a literal or `complex`: that of one of
/// them, or what two scales that meet here leave. A written operand on the left closes nothing: `h + x` asks as `x + h`.
and openTogether (env: TypeEnv) (bound: Map<IRId, UnitSig option>) (taken: Map<IRId, ScaleChoice>) (inside: IRId list) (at: Span) (values: TypedExpr list) : ScaleChoice option =
    let values = values |> List.map unconverted
    let own = values |> List.map (scaleChoice env bound taken inside)
    (match List.zip values own |> List.tryFind (snd >> Option.isSome) with
     | Some scaled -> for v in List.zip values own do bareBesideOpen env bound at scaled v
     | None -> ())
    List.pairwise values |> List.tryPick (fun (a, b) -> scalesMeet env bound at a b) |> Option.orElseWith (fun () -> List.tryPick id own)

/// May the array `id` of the block `at` share its storage with another name: is it a view itself (`let row = G(0)`, a `mut`
/// parameter handed back), or does another name of the block hold something made of it that is not known to be a copy?
and mayShareStorage (env: TypeEnv) (id: IRId) (at: TypedExpr) : bool =
    // A value with storage of its own: a computed map, a literal, and a name (`let b = a` is a copy).
    let rec isOwn (e: TypedExpr) =
        match e.Kind with
        | TExprArrayLit _ | TExprVar _ -> true
        | TExprCompute inner ->
            (match inner.Kind with
             | TExprApply _ | TExprFunctorMap _ | TExprBinOp _ | TExprUnaryOp _ -> true
             | _ -> isOwn inner)
        | _ -> false
    let isScalar (t: IRType) = match IR.stripUnits (env.Shared.Subst.Resolve t) with IRTScalar _ -> true | _ -> false
    match at.Kind with
    | TExprBlock (stmts, _) ->
        stmts |> List.exists (function
            | TStmtLet b when b.VarId = id -> not (isOwn b.Value)
            | TStmtLet b -> not (isScalar b.Value.Type) && not (isOwn b.Value) && readsName id b.Value
            | _ -> false)
    | _ -> true

/// Does the program SPELL the unit of what is stored to: on the variable, on the array of a cell, in the struct of a field?
and spellsItsUnit (env: TypeEnv) (target: TypedExpr) : bool =
    match target.Kind with
    | TExprVar (_, vid, _) -> env.Shared.WrittenNames.Contains vid
    | TExprIndex (arr, _, _) | TExprApp (arr, _) -> spellsItsUnit env arr
    | TExprField (value, field, _) ->
        (match IR.stripUnits (env.Shared.Subst.Resolve value.Type) with
         | IRTNamed typeName ->
             (match lookupTypeDef typeName env with
              | Some (TDIStruct (_, _, fields, _)) -> fields |> List.exists (fun (n, t) -> n = field && writesUnit env t)
              | _ -> false)
         | _ -> false)
    | _ -> false

/// `scaleChoice` over the statements of the block `at`: the names, the units and the open names known after them.
and scaleStatements (env: TypeEnv) (bound: Map<IRId, UnitSig option>) (taken: Map<IRId, ScaleChoice>) (inside: IRId list) (at: TypedExpr) (stmts: TypedStmt list) (final: TypedExpr option)
                    : TypeEnv * Map<IRId, UnitSig option> * Map<IRId, ScaleChoice> =
    stmts |> List.fold (fun (env: TypeEnv, bound, taken) stmt ->
        let look = scaleChoice env bound taken inside
        let refuse (at: Span) (c: ScaleChoice) (place: string) = refuseOpen env at c (Some place)
        // A store: into a name, a cell or a field whose own unit is written, and what is stored is converted to it. Or into a
        // variable that writes none, where the value stands in the variable's own scale already, `s = s + h`: a sum is
        // computed in the scale of its left operand. The variable is open from there on. Gives the open names after it.
        let store (target: TypedExpr) (value: TypedExpr) : Map<IRId, ScaleChoice> =
            let shown =
                match target.Kind with
                | TExprVar (name, _, _) -> $"the variable '{name}'"
                | TExprField (_, name, _) -> $"the field '{name}'"
                | _ -> "the cell assigned to"
            let own = look value |> Option.orElseWith (fun () -> scalesMeet env bound value.Span target value)
            (match target.Kind with
             | TExprIndex (_, idxs, _) | TExprApp (_, idxs) -> idxs |> List.iter (fun i -> look i |> Option.iter (fun c -> refuse i.Span c "an index"))
             | _ -> ())
            let targetUnit = kernelBodyUnits env bound target |> Result.defaultValue None
            match own, target.Kind with
            | None, TExprVar (_, vid, _) ->
                // (a bare number put into a variable that is open)
                bareBesideOpen env bound value.Span (target, Map.tryFind vid taken) (value, None)
                taken
            | None, _ -> taken
            | Some _, _ when targetUnit.IsSome && spellsItsUnit env target -> taken
            // (what a variable or an array was given first spells nothing: `let mut s = h`, then `s = s + x`)
            | Some c, (TExprVar (_, vid, _) | TExprIndex ({ Kind = TExprVar (_, vid, _) }, _, _) | TExprApp ({ Kind = TExprVar (_, vid, _) }, _)) ->
                let inOwnScale =
                    match targetUnit, kernelBodyUnits env bound (unconverted value) with
                    | Some t, Ok (Some v) -> not t.Open && not v.Open && unitCompatible t v && unitSameScale t v
                    | _ -> false
                // (a function made in this block that holds the variable was judged before it was open)
                let held = heldByFunction vid at
                // (one of an outer block, stored to in a branch: what follows the branch would not know it is open)
                let ofThisBlock =
                    match at.Kind with
                    | TExprBlock (all, _) -> all |> List.exists (function TStmtLet b -> b.VarId = vid | _ -> false)
                    | _ -> false
                // (the store of a cell reaches every name that shares the array's storage)
                let shared = not target.Kind.IsTExprVar && mayShareStorage env vid at
                if inOwnScale && ofThisBlock && not held && not shared then Map.add vid c taken
                else
                    refuse target.Span c shown
                    taken
            | Some c, _ ->
                refuse target.Span c shown
                taken
        match stmt with
        | TStmtLet b ->
            let env', bound' =
                match walkStatements env bound at [ stmt ] with
                | Ok (env', bound') -> env', bound'
                | Error _ -> enterLet env bound b.Name b.VarId b.Value
            let written = spelledTypeOf env b.VarId b.Type
            let own = look b.Value
            let names = b.VarId :: (b.SubBindings |> List.map (fun (_, id, _) -> id))
            (match own with
             | None -> env', bound', taken
             // (a function that is only called in this block is judged at each call)
             | Some _ when b.Value.Kind.IsTExprLambda && not b.IsLetMut && not (env.Shared.AssignedNames.Contains b.Name)
                           && not (typedExprChildren { at with Kind = TExprBlock (stmts, final) } |> List.exists (escapes b.VarId)) -> env', bound', taken
             | Some c when holdsFunction env b.Value.Type ->
                 refuse b.Value.Span c $"the function '{b.Name}'"
                 env', bound', taken
             | Some _ when b.Ascribed && fixesScale env bound taken inside written b.Value -> env', bound', taken
             | Some c when b.Ascribed && not (env.Shared.SpelledTypes.ContainsKey b.VarId) ->
                 refuse b.Value.Span c $"the type of '{b.Name}'"
                 env', bound', taken
             | Some c ->
                 let isOpen (id: IRId) =
                     not (env.Shared.WrittenNames.Contains id)
                     && (match env.Shared.TakenApart.TryGetValue id with
                         | true, value when id <> b.VarId -> (look value).IsSome
                         | _ -> true)
                 env', bound', names |> List.filter isOpen |> List.fold (fun m id -> Map.add id c m) taken)
        | TStmtAssign (target, value) | TStmtExpr { Kind = TExprAssign (target, value) } ->
            env, bound, store target value
        | TStmtExpr { Kind = TExprBlock (TStmtExpr { Kind = TExprAssign (target, value) } :: rest, last) } ->
            let taken = store target value
            let env', bound', taken' = scaleStatements env bound taken inside at rest last
            last |> Option.iter (scaleChoice env' bound' taken' inside >> Option.iter (fun c -> refuse value.Span c "this statement"))
            env, bound, taken
        | TStmtExpr other ->
            look other |> Option.iter (fun c -> refuse other.Span c "this statement")
            env, bound, taken
        | TStmtForIn (_, _, lo, hi, body) ->
            for part in [ lo; hi ] do look part |> Option.iter (fun c -> refuse part.Span c "the bound of a loop")
            // (read twice: what a round leaves open is open at the start of the next)
            let _, _, after = scaleStatements env bound taken inside at body None
            let _, _, after = scaleStatements env bound after inside at body None
            env, bound, after) (env, bound, taken)

/// The statements of the block `at`, walked in order: the names and the units known
/// after them.
and walkStatements (env: TypeEnv) (bound: Map<IRId, UnitSig option>) (at: TypedExpr) (stmts: TypedStmt list) : TypeResult<TypeEnv * Map<IRId, UnitSig option>> =
    stmts |> List.fold (fun acc stmt ->
        acc |> Result.bind (fun (env: TypeEnv, b: Map<IRId, UnitSig option>) ->
            match stmt with
            | TStmtLet binding ->
                kernelBodyUnits env b binding.Value
                // (a binding's unit: its written type's, else its value's)
                |> Result.bind (fun vu ->
                    let left = env.Shared.SpelledTypes.ContainsKey binding.VarId && (carriedUnits env binding.Type |> Option.forall _.Open)
                    (if env.ConvertsNothing && binding.Ascribed && not left && (memberTypes env binding.Type).IsSome then
                        tupleUnits env b binding.Value |> Result.bind (treeInto env binding.Type)
                     else Ok ())
                    |> Result.bind (fun () -> if binding.Ascribed && not left then ascribedUnits env binding.Type vu else Ok vu))
                |> Result.bind (fun vu ->
                    destructuredUnits env b binding |> Result.map (fun parts ->
                        (nameStatement env b stmt, parts |> List.fold (fun m (id, u) -> Map.add id u m) (Map.add binding.VarId vu b))))
            | TStmtAssign (target, rhs) ->
                kernelBodyUnits env b { at with Kind = TExprAssign (target, rhs); IdentityBoundary = false } |> Result.map (fun _ -> (env, b))
            | TStmtExpr sub ->
                kernelBodyUnits env b sub |> Result.map (fun _ -> (env, b))
            // (read for what a body that converts nothing refuses)
            | TStmtForIn (_, _, _, _, body) when env.ConvertsNothing -> walkStatements env b at body |> Result.map (fun _ -> (env, b))
            | TStmtForIn _ -> Ok (env, b))) (Ok (env, bound))

/// What a statement of a block names for the walk. A tuple under a written type is
/// known by that type.
and nameStatement (env: TypeEnv) (bound: Map<IRId, UnitSig option>) (stmt: TypedStmt) : TypeEnv =
    (match stmt with
     | TStmtLet b ->
         (match b.Destructure with
          | DSTupleAt paths when paths.Length = b.SubBindings.Length ->
              let written = spelledTypeOf env b.VarId b.Type
              let rec memberType (t: IRType) (path: int list) =
                  match t, path with
                  | _, [] -> Some t
                  | _, k :: rest -> memberTypes env t |> Option.bind (List.tryItem k) |> Option.bind (fun t -> memberType t rest)
              List.iter2 (fun (_, id, _) path ->
                  if b.Ascribed && memberType written path |> Option.exists (writesUnit env) then env.Shared.WrittenNames.Add id |> ignore
                  else env.Shared.TakenApart[id] <- memberAt env b.Value path) b.SubBindings paths
          | _ when b.Ascribed && writesUnit env (spelledTypeOf env b.VarId b.Type) -> ()
          | _ -> for _, id, _ in b.SubBindings do env.Shared.TakenApart[id] <- b.Value)
     | _ -> ())
    match stmt with
    | TStmtLet b when env.Shared.SpelledTypes.ContainsKey b.VarId && (memberTypes env b.Value.Type).IsSome ->
        // (a letter writes no unit: the members have those of the value, and where it has none, of what the letter is bound to)
        let units = tupleUnits env bound b.Value |> Result.defaultValue None
        { env with TupleUnits = Map.add b.VarId (units |> Option.map (fun t -> orWritten env b.Type (Some t))) env.TupleUnits }
    | TStmtLet b when b.Ascribed && (b.Value.Kind.IsTExprTuple || (memberTypes env b.Value.Type).IsSome) ->
        { env with TupleUnits = Map.add b.VarId None env.TupleUnits }
    | TStmtLet b -> passLet env bound b.Name b.VarId b.Value
    | _ -> env

/// The environment under a `let` the walk passes: its function (nameStageLet), and
/// the units of its members. Found here once: a chain of lets that take the last
/// one apart would walk each value for every member read of it.
and passLet (env: TypeEnv) (bound: Map<IRId, UnitSig option>) (name: string) (varId: IRId) (value: TypedExpr) : TypeEnv =
    let named = nameStageLet env name varId value
    // (what a passed function returns may have no type yet: `let y = f(x)` in `ap(f, x)`)
    let mayHoldTuple = (memberTypes env value.Type).IsSome || (not env.ParamFunctions.IsEmpty && (env.Shared.Subst.Resolve value.Type).IsIRTInfer)
    if not mayHoldTuple then named
    else { named with TupleUnits = Map.add varId (tupleUnits env bound value |> Result.defaultValue None) named.TupleUnits }

/// The units of a call's arguments, a tuple's member by member.
and argumentUnits (env: TypeEnv) (bound: Map<IRId, UnitSig option>) (args: TypedExpr list) : TypeResult<UnitTree list> =
    let one (a: TypedExpr) =
        let members () = tupleUnits env bound a |> Result.map (orWritten env a.Type)
        match a.Kind with
        // (what a handed function gives may be a tuple before its type says so)
        | _ when (memberTypes env a.Type).IsNone ->
            kernelBodyUnits env bound a |> Result.bind (fun u ->
                if u.IsSome || not env.ConvertsNothing then Ok (UnitLeaf u)
                else tupleUnits env bound a |> Result.map (function Some (UnitNode _ as tree) -> tree | _ -> UnitLeaf u))
        // (walked once: a chain of calls would double with each)
        | TExprTuple _ | TExprApp _ when not a.IdentityBoundary -> members ()
        | _ -> kernelBodyUnits env bound a |> Result.bind (fun _ -> members ())
    args
    |> List.fold (fun acc a -> acc |> Result.bind (fun (us: UnitTree list) -> one a |> Result.map (fun u -> u :: us))) (Ok [])
    |> Result.map List.rev

/// The names of `parms` at these units, for the walk of their body: a number's by its name, a tuple's member by member.
and enterParams (env: TypeEnv) (bound: Map<IRId, UnitSig option>) (parms: TypedParam list) (units: UnitTree list) : TypeEnv * Map<IRId, UnitSig option> =
    List.fold2 (fun (env: TypeEnv, m) (p: TypedParam) (u: UnitTree) ->
        match u with
        | UnitLeaf u -> env, Map.add p.VarId u m
        | UnitNode _ -> { env with TupleUnits = Map.add p.VarId (Some u) env.TupleUnits }, Map.add p.VarId None m) (env, bound) parms units

/// The unit of a CALL in a walked body, its arguments' units being `argUnits`: what
/// the function VALUES it goes through give (calledUnits), where it goes through any;
/// else the body of a lambda in reach walked at them, else the callee's recorded
/// UnitScheme (whose demands are judged at them, or recorded again for this body's own
/// scheme), else the unit its declared result carries.
and callUnits (env: TypeEnv) (bound: Map<IRId, UnitSig option>) (f: TypedExpr) (args: TypedExpr list) (argUnits: UnitTree list) : TypeResult<UnitSig option> =
    argumentsMeet env f argUnits |> Result.bind (fun () ->
    let ofCallee () =
        match (stageFunction env f).Kind with
        | TExprLambda info when info.Params.Length = args.Length ->
            // (a NAMED one that is called converts nothing: its demands are judged as at
            // any call of it, before its body is walked)
            let judged =
                match f.Kind with
                | TExprVar (name, _, _) ->
                    plainCalleeMeets env { Scope = env; Known = bound; Function = stageFunction env f } argUnits |> Result.bind (fun () ->
                    unitSchemeOf env f |> Option.map (fun scheme -> schemeAtCall env f name scheme argUnits) |> Option.defaultValue (Ok None))
                | _ -> Ok None
            judged |> Result.bind (fun _ ->
            (if f.Kind.IsTExprVar then judgeCaptured env { Scope = env; Known = bound; Function = stageFunction env f } argUnits else Ok ())
            |> Result.bind (fun () -> kernelUnitsAt env bound f argUnits))
        | _ ->
        plainCalleeMeets env { Scope = env; Known = bound; Function = f } argUnits |> Result.bind (fun () ->
        let name = match f.Kind with TExprVar (n, _, _) -> n | _ -> "the function"
        match unitSchemeOf env f |> Option.map (fun scheme -> schemeAtCall env f name scheme argUnits) with
        | Some (Error e) -> Error e
        | Some (Ok (Some u)) -> Ok (Some u)
        | _ ->
            match env.Shared.Subst.Resolve f.Type with
            | FuncElem (_, ret) -> Ok (carriedUnits env ret |> Option.filter (fun u -> not u.Open))
            | _ -> Ok None)
    // (a kernel's rows, and a predicate's or a key's cells, are given by their units alone)
    let functions =
        if args.Length = argUnits.Length then args |> List.map (functionsHeldBy env bound) else argUnits |> List.map (fun _ -> None)
    // (where two scales meet it is the call of an instance, which converts: the walk of the body would refuse them)
    let adopting = env.ConvertsNothing || unitSchemeOf env f |> Option.exists (fun scheme -> adoptsUnits scheme argUnits || (scheme.Lost && (scaleClashes scheme argUnits).IsEmpty))
    if not adopting && not (calledThroughValue env f functions) then ofCallee ()
    else
        calledUnits env bound f functions argUnits |> Result.bind (function
            | Some u -> Ok u
            // (a name the program assigns: its record is the first function's only)
            | None when (reassignedCallee env f).IsSome -> Ok None
            | None -> ofCallee ()))

/// Is the unit of the call of `f` read off the function VALUES it goes through (gap
/// G1054), and not off one body or record: `f` is no plain name of a function, or
/// `functions`, what its arguments hold, are functions too?
and calledThroughValue (env: TypeEnv) (f: TypedExpr) (functions: FunctionValue list option list) : bool =
    // (A block's recursive function that reads a name nothing has settled has no
    // record: recordNestedUnits.)
    let unrecordedRecursion =
        calleeDeclId env f |> Option.exists (fun vid ->
            env.Shared.RecursiveNestedFunctions.Contains vid && not (env.Shared.FuncUnitSchemes.ContainsKey vid))
    functions |> List.exists Option.isSome
    || (reassignedCallee env f).IsSome
    || unrecordedRecursion
    || (match (stageFunction env f).Kind with
        | TExprLambda _ -> false
        | TExprVar (_, vid, _) -> env.ParamFunctions.ContainsKey vid
        | _ -> true)

/// Do values of the units `given` fit the parameters `f` declares (a call's
/// arguments, a kernel's rows, the cells a predicate or a key reads)? A parameter
/// written without a type takes any unit: its body says what follows.
and argumentsMeet (env: TypeEnv) (f: TypedExpr) (given: UnitTree list) : TypeResult<unit> =
    let written =
        match (stageFunction env f).Kind, env.Shared.Subst.Resolve f.Type with
        // (a parameter that shares its variable with another one's has the unit of its own cells: PinnedParamUnits)
        | TExprLambda info, _ ->
            info.Params |> List.map (fun p -> if env.Shared.PinnedParamUnits.ContainsKey p.VarId then IR.dropElemUnits (env.Shared.Subst.Resolve p.Type) else p.Type)
        | _, FuncElem (paramTys, _) -> paramTys
        | _ -> []
    List.zip (List.truncate given.Length written) (List.truncate written.Length given)
    |> List.indexed
    |> List.fold (fun acc (i, (paramTy, u)) ->
        acc |> Result.bind (fun () ->
            let rec meets (slot: IRType) (u: UnitTree) =
                match slot, u with
                | IRTInfer _, _ -> Ok ()
                | IRTTuple slots, UnitNode us when slots.Length = us.Length ->
                    List.fold2 (fun acc s u -> acc |> Result.bind (fun () -> meets s u)) (Ok ()) slots us
                | _ -> slotMeets env $"argument {i + 1}" slot slot u.Unit
            meets paramTy u)) (Ok ())

/// Does a value of unit `given`, computed by the walk, fit a slot of type `slotTy`?
/// The call judgment's rules (unitSlotClash, quantitySlotClash).
and slotMeets (env: TypeEnv) (where: string) (slotTy: IRType) (valueTy: IRType) (given: UnitSig option) : TypeResult<unit> =
    match carriedUnits env slotTy, given with
    | Some want, Some u when not want.Open && not u.Open ->
        let valueTy = IRTUnitAnnotated (IR.stripUnits (env.Shared.Subst.Resolve valueTy), u)
        (match unitSlotClash env where slotTy valueTy |> Option.orElseWith (fun () -> quantitySlotClash env where slotTy valueTy) with
         | Some e when not (recordUnitDemand want u) -> Error e
         | _ -> Ok ())
    | _ -> Ok ()

/// The unit a lambda, or a function in reach by name, gives back for arguments of
/// the units `given`: its body walked at them. No claim for any other function.
and kernelUnitsAt (env: TypeEnv) (bound: Map<IRId, UnitSig option>) (f: TypedExpr) (given: UnitTree list) : TypeResult<UnitSig option> =
    match (stageFunction env f).Kind with
    | TExprLambda info when info.Params.Length = given.Length ->
        // (a recursive one reads its own calls off its record, not its body again)
        let env =
            match f.Kind, info.SelfBinding with
            | TExprVar (name, vid, _), Some _ -> bindVarSimple name vid f.Type env
            | _ -> env
        let env, bound = enterParams env bound info.Params given
        kernelBodyUnits env bound info.Body
    | TExprLambda _ | TExprSection _ -> Ok None
    | _ -> if f.Kind.IsTExprVar then callUnits env bound f [] given else Ok None

/// The units of the members of the tuple `e`, by the walk; None: its text is out of
/// reach, and its type says what is known. A name has the units found where the walk
/// passed its let (passLet; the type of any other name is settled), a call those of the
/// record of its callee (UnitScheme.Members) or of its body.
and tupleUnits (env: TypeEnv) (bound: Map<IRId, UnitSig option>) (e: TypedExpr) : TypeResult<UnitTree option> =
    // TAILCALLS-OFF: recurses over one expression; guarded by StackGuard.
    StackGuard.check "type checking" e.Span
    let anyOf (context: string) (values: TypedExpr list) =
        values |> List.map (tupleUnits env bound) |> sequenceResults |> Result.bind (joinTrees context)
    match e.Kind with
    // (a written type says its members' units)
    | _ when e.IdentityBoundary && not e.UnitLeft -> Ok None
    | TExprTuple parts ->
        parts
        |> List.map (fun part ->
            if (memberTypes env part.Type).IsSome then tupleUnits env bound part |> Result.map (Option.defaultValue (UnitLeaf None))
            else kernelBodyUnits env bound part |> Result.map UnitLeaf)
        |> sequenceResults |> Result.map (UnitNode >> Some)
    | TExprVar (_, vid, _) -> Ok (Map.tryFind vid env.TupleUnits |> Option.flatten)
    | TExprTupleIndex (inner, { Kind = TExprLit (LitInt k) }) ->
        tupleUnits env bound inner |> Result.map (function
            | Some (UnitNode parts) -> List.tryItem (int k) parts
            | _ -> None)
    | TExprBlock (stmts, Some last) ->
        walkStatements env bound e stmts |> Result.bind (fun (env, bound) -> tupleUnits env bound last)
    | TExprLet (name, varId, value, body) ->
        let env', bound' = enterLet env bound name varId value
        tupleUnits env' bound' body
    | TExprIf (_, a, b) -> anyOf "conditional branches" [ a; b ]
    | TExprMatch (scrut, cases) ->
        let bound = patternUnits env bound scrut cases
        cases |> List.map (fun c -> tupleUnits env bound c.Body) |> sequenceResults |> Result.bind (joinTrees "the arms of this `match`")
    // (a call, of a parameter too, whose type stays open: `f(x)` in `ap(f, x)`)
    | TExprApp (f, args) when (match env.Shared.Subst.Resolve f.Type with ArrayElem _ -> false | _ -> true) ->
        argumentUnits env bound args |> Result.bind (fun argUnits ->
            noteUnitCall env f argUnits
            let functions = args |> List.map (functionsHeldBy env bound)
            match functionValues env bound f with
            | None -> Ok None
            | Some callees ->
                callees |> List.map (calleeTupleUnits env functions argUnits) |> sequenceResults
                |> Result.bind (joinTrees "the results of the functions this call may reach"))
    // An array of tuples has its cells' units: a map's are what its kernel gives.
    | TExprArrayLit (cells, _) -> anyOf "the elements of an array literal" cells
    | TExprCompute inner | TExprPure inner | TExprIndex (inner, _, _) | TExprApp (inner, _) -> tupleUnits env bound inner
    | TExprApply info ->
        nestedKernelBody env bound info |> Result.bind (function
            | Some (env, inKernel, body) -> tupleUnits env inKernel body
            | None -> Ok None)
    // A join of maps is a tuple of what they give, and its fold folds each.
    | TExprFusion _ | TExprParallel _ ->
        let rec legs (e: TypedExpr) = match e.Kind with TExprFusion (l, r) | TExprParallel (l, r) -> legs l @ legs r | _ -> [ e ]
        legs e |> List.map (fun leg ->
            tupleUnits env bound leg |> Result.bind (function
                | Some (UnitNode _ as tree) -> Ok tree
                | _ -> kernelBodyUnits env bound leg |> Result.map UnitLeaf))
        |> sequenceResults |> Result.map (UnitNode >> Some)
    | TExprReduce (joined, kernel, _) when joined.Kind.IsTExprFusion || joined.Kind.IsTExprParallel ->
        tupleUnits env bound joined |> Result.bind (function
            | Some (UnitNode legs) when legs |> List.forall _.IsUnitLeaf ->
                legs |> List.map (fun leg -> foldKeepsUnit env bound kernel leg.Unit) |> sequenceResults |> Result.map (fun _ -> Some (UnitNode legs))
            | _ -> Ok None)
    | _ -> Ok None

/// The members' units of a tuple that is one of several, which must agree.
and joinTrees (context: string) (trees: UnitTree option list) : TypeResult<UnitTree option> =
    let rec join (a: UnitTree) (b: UnitTree) : TypeResult<UnitTree> =
        match a, b with
        | UnitLeaf x, UnitLeaf y -> joinBranchUnits context x y |> Result.map UnitLeaf
        | UnitNode xs, UnitNode ys when xs.Length = ys.Length -> List.map2 join xs ys |> sequenceResults |> Result.map UnitNode
        | UnitNode _, _ -> Ok a
        | _ -> Ok b
    trees |> List.choose id |> function
        | [] -> Ok None
        | first :: rest -> rest |> List.fold (fun acc t -> acc |> Result.bind (fun a -> join a t)) (Ok first) |> Result.map Some

/// The members' units of the tuple `callee` returns for arguments of these units,
/// holding these functions: its record's, or its body's where the record does not
/// hold the answer (calledOneUnits); a member neither says has its written unit.
and calleeTupleUnits (env: TypeEnv) (functions: FunctionValue list option list) (argUnits: UnitTree list)
                     (callee: FunctionValue) : TypeResult<UnitTree option> =
    let throughBody () =
        let walk = { Callee = callee.Function; EnteredAt = argUnits; EnteredWith = functions; Assumed = None; Consulted = false }
        match enterCallee env callee functions argUnits walk with
        | Some (env', bound', body) ->
            tupleUnits env' bound' body |> Result.bind (fun tree ->
                let given = argUnits |> List.exists (fun u -> u.Any (fun u -> isQuantity u && not (unitSigMentionsProbe u)))
                if env'.ConvertsNothing && not env.ConvertsNothing && given
                   && (match tree with Some tree -> tree.Any _.Open | None -> (memberTypes env' body.Type).IsSome) then
                    notFollowed "a result whose units are not known" |> Result.map (fun _ -> tree)
                else Ok tree)
        | None -> Ok None
    match callee.Function.Kind with
    | TExprCompose (OpCompose, f, g) ->
        let one (stage: TypedExpr) = functionValues { callee.Scope with UnitWalks = env.UnitWalks } callee.Known stage
        (match one f, one g with
         | Some [ first ], Some [ second ] ->
             calledOneUnits env first functions argUnits
             |> Result.bind (fun u -> resultTree env first functions argUnits (Option.flatten u))
             |> Result.bind (fun tree -> calleeTupleUnits env [ None ] [ tree ] second)
         | _ -> Ok None)
    | kind ->
        let recorded =
            match kind with
            | TExprVar (name, vid, _) ->
                (match env.Shared.FuncUnitSchemes.TryGetValue vid with
                 | true, scheme when scheme.Members.IsSome && not (callsUnknown scheme) && not scheme.Lost && not (adoptsUnits scheme argUnits)
                                     && not (List.exists Option.isSome functions) -> Some (unitSchemeTreeAt name scheme argUnits |> Result.map snd)
                 | _ -> None)
            | _ -> None
        recorded |> Option.defaultWith throughBody |> Result.map (fun tree ->
            match env.Shared.Subst.Resolve callee.Function.Type with
            | FuncElem (_, ret) when not kind.IsTExprLambda && (memberTypes env ret).IsSome -> Some (orWritten env ret tree)
            | _ -> tree)

/// A parameter written as a plain number (`w: Float64`) drops the unit of what it is given. What the body then adds to it
/// has the number of one scale and the unit of another, unless the two scales are one: refused (BL3006), as the body is read
/// once more with the unit let through. In the record of a body (recordUnitScheme) the two are a demand of each call.
and plainParamsMeet (env: TypeEnv) (bound: Map<IRId, UnitSig option>) (parms: TypedParam list) (units: UnitTree list) (body: TypedExpr) : TypeResult<unit> =
    let shared = env.Shared
    let plain =
        if parms.Length <> units.Length then []
        else List.zip parms units |> List.filter (fun (p, u) -> (shared.PlainNames.Contains p.VarId || shared.PlainMembers.Contains p.VarId) && u.Any isQuantity)
    // (a unit that is not known yet is asked for where it is: by the walk of the body the call stands in)
    if plain.IsEmpty || units |> List.exists (fun u -> u.Any _.Open) then Ok ()
    else
        // (each parameter as the call has it; one that writes its unit has that)
        let given = List.map2 (fun (p: TypedParam) u -> if shared.UnwrittenUnitParams.Contains p.VarId then u else orWritten env p.Type None) parms units
        let through, bound = enterParams env bound parms given
        match unitDemandsInWalk.Value.Value with
        | Some acc ->
            let equal, roots, seen, lost = acc.Equal.Count, acc.Roots.Count, acc.Seen, acc.Lost
            kernelBodyUnits through bound body |> ignore
            // (a pure number is what the parameter says it takes: no demand)
            let met = acc.Equal |> Seq.skip equal |> Seq.filter (fun (a, b) -> isQuantity a && isQuantity b) |> List.ofSeq
            acc.Equal.RemoveRange (equal, acc.Equal.Count - equal)
            acc.Equal.AddRange met
            acc.Roots.RemoveRange (roots, acc.Roots.Count - roots)
            acc.Seen <- seen
            acc.Lost <- lost
            Ok ()
        | None ->
            match kernelBodyUnits { through with ConvertsNothing = true } bound body with
            | Error (UnitMagnitudeErr _) ->
                let p, u = List.head plain
                let given = u.Unit |> Option.map (fun u -> $" in {ppUnitSig u}") |> Option.defaultValue ""
                Error (UnitMagnitudeErr $"the parameter '{p.Name}' is written as a plain number and is given a value{given}, whose unit it drops, and the body puts it together with a value in another scale of that unit. Write the unit in its type (`{p.Name}: Float64<u>`), or leave the type out.")
            | _ -> Ok ()

/// plainParamsMeet for the predicate of a mask or the key of a sort over cells of the type `cell`.
and plainCellMeets (env: TypeEnv) (slot: TypedExpr) (cell: IRType) : TypeResult<unit> =
    let given = if (memberTypes env cell).IsSome then orWritten env cell None else UnitLeaf (carriedUnits env cell)
    plainCalleeMeets env { Scope = env; Known = Map.empty; Function = resolveTypedExpr env slot } [ given ]

/// What the function `callee` gives at these units, as the next one takes it: the number whose unit is `u`, or its tuple.
and resultTree (env: TypeEnv) (callee: FunctionValue) (functions: FunctionValue list option list) (argUnits: UnitTree list) (u: UnitSig option) : TypeResult<UnitTree> =
    if u.IsSome then Ok (UnitLeaf u)
    else calleeTupleUnits env functions argUnits callee |> Result.map (function Some (UnitNode _ as tree) -> tree | _ -> UnitLeaf None)

/// `tree`, and the units the type `t` carries where the tree claims none.
and orWritten (env: TypeEnv) (t: IRType) (tree: UnitTree option) : UnitTree =
    match memberTypes env t, tree with
    | Some parts, Some (UnitNode trees) when parts.Length = trees.Length -> UnitNode (List.map2 (fun p u -> orWritten env p (Some u)) parts trees)
    | Some parts, _ -> UnitNode (parts |> List.map (fun p -> orWritten env p None))
    | None, Some (UnitLeaf (Some u)) -> UnitLeaf (Some u)
    | None, _ -> UnitLeaf (carriedUnits env t |> Option.filter (fun u -> not u.Open))

/// Derive, ONCE per generic function or lambda, what its body does with the units of
/// its arguments (UnitScheme): the record every call instantiates (unitSchemeAt).
///
/// PROBE, don't guess. The body is walked with each GENERIC parameter seeded to
/// its own synthetic base dimension (`unitProbeBase`), so the exponent that
/// dimension carries out of the body is exactly the power the body applies to
/// that argument: `mean` returns `probe0^1`, `variance` returns `probe0^2`, and
/// `covariance(a, b)` returns `probe0 * probe1`. Concrete parameters are seeded
/// with the unit they actually declare instead, so they land beside the bases as
/// known dimensions. This is the whole reason the fix is not "propagate the
/// argument's unit": three of those four answers are not the argument's unit.
///
/// What only a call can judge (a sum, a comparison, `exp`, `sqrt`) is recorded as a
/// demand. An `Error` of the walk is one no call can satisfy; it records no result,
/// and the ordinary inference pass has already said it where it could.
///
/// `parms`, and a declaration's `retTy`, have the types of the signature, unresolved:
/// a variable there says that nothing was written. Only a DEDUCED return has a result
/// unit: a concrete return type either carries its own signature, which the body must
/// then have, or legitimately has none.
and recordUnitScheme (env: TypeEnv) (key: IRId) (unannotatedReturn: bool) (parms: TypedParam list)
                     (retTy: IRType) (body: TypedExpr) : unit =
    deriveUnitScheme env None key unannotatedReturn parms retTy body
    |> Option.iter (fun scheme -> env.Shared.FuncUnitSchemes[key] <- scheme)

/// `recordUnitScheme` without the record; at a call (judgeCaptured), `captured` holds
/// the units of the names around the body.
and deriveUnitScheme (env: TypeEnv) (captured: Map<IRId, UnitSig option> option) (key: IRId) (unannotatedReturn: bool) (parms: TypedParam list)
                     (retTy: IRType) (body: TypedExpr) : UnitScheme option =
    let isOpen (t: IRType) =
        match carriedUnits env t with
        // (one the body tied to a captured name's variable, `y + w`, has w's unit from
        // that name's cells: it is still the call's to give)
        | Some u -> u.Open || (captured.IsSome && t.IsIRTInfer)
        | None ->
            // (declared without a type: open in its unit, whatever number a use made it)
            t.IsIRTInfer
            || (match env.Shared.Subst.Resolve t with
                | ArrayElem at -> (env.Shared.Subst.Resolve at.ElemType).IsIRTInfer
                | r -> r.IsIRTInfer)
    // The members of a parameter that is a tuple: one whose unit is open is the call's to give, and has a base of its own.
    let taken = ResizeArray<int * int list> ()
    let membersOf (i: int) (t: IRType) : UnitTree option =
        let before = taken.Count
        let parts (t: IRType) = match t with IRTTuple parts -> Some parts | _ -> memberTypes env t
        let rec at (path: int list) (t: IRType) =
            match parts t with
            | Some ts -> UnitNode (ts |> List.mapi (fun k t -> at (path @ [ k ]) t))
            | None when isOpen t ->
                taken.Add((i, path))
                UnitLeaf (Some (unitOfDims (Map.ofList [ (unitProbeBase (parms.Length + taken.Count - 1), 1) ])))
            | None -> UnitLeaf (carriedUnits env t)
        match parts t with
        | Some _ ->
            let tree = at [] t
            if taken.Count > before then Some tree else None
        | None -> None
    let trees = parms |> List.mapi (fun i p -> membersOf i p.Type)
    if taken.Count = 0 && not (parms |> List.exists (fun p -> isOpen p.Type)) then None
    else
        // (A LAMBDA's key is its first parameter, which is no name of the lambda. What
        // its body asks of a function that is not known here is a call's to say, which
        // reads that body again: calledUnits.)
        let ofLambda = parms |> List.exists (fun p -> p.VarId = key)
        let env =
            { env with
                InLambdaBody = ofLambda
                TupleUnits = List.fold2 (fun m (p: TypedParam) tree -> if Option.isSome tree then Map.add p.VarId tree m else m) env.TupleUnits parms trees }
        let bound =
            parms
            |> List.mapi (fun i p ->
                (p.VarId, if isOpen p.Type then Some (unitOfDims (Map.ofList [ (unitProbeBase i, 1) ])) else carriedUnits env p.Type))
            |> List.fold (fun m (id, u) -> Map.add id u m) (Option.defaultValue Map.empty captured)
        // The members of a tuple result, each by the rules of a plain result below.
        let rec ofReturn (t: IRType) (tree: UnitTree) : UnitTree =
            match memberTypes env t, tree with
            | Some ts, UnitNode trees when ts.Length = trees.Length -> UnitNode (List.map2 ofReturn ts trees)
            | _, UnitLeaf (Some u) ->
                (match carriedUnits env t with
                 | Some written when not written.Open && not (unannotatedReturn && unitSigMentionsProbe u) ->
                     (if not (unitCompatible written u) || not (unitSameScale written u) then recordUnitDemand written u |> ignore)
                     UnitLeaf None
                 | _ -> UnitLeaf (if unannotatedReturn || isOpen t then Some u else None))
            | _ -> tree
        let returnsTuple = (memberTypes env body.Type).IsSome
        let probe () =
            let demands = { Arity = parms.Length + taken.Count; Equal = ResizeArray (); Roots = ResizeArray (); Seen = 0; Lost = false }
            let slot = unitDemandsInWalk.Value
            let saved = slot.Value
            slot.Value <- Some demands
            let mutable members = None
            let walked =
                try
                    (if returnsTuple then
                        members <- tupleUnits env bound body |> Result.defaultValue None |> Option.map (ofReturn retTy))
                    match kernelBodyUnits env bound body, carriedUnits env retTy with
                    | Error e, _ -> Error e
                    // (The unit an unannotated return's type carries was written by nobody, and
                    // is one operand's only where the result depends on an argument too:
                    // `prodsum(a, b)` over a day array and an open one is typed `<day>`; G945.)
                    | Ok (Some u), Some written when not written.Open && not (unannotatedReturn && unitSigMentionsProbe u) ->
                        (if not (unitCompatible written u) || not (unitSameScale written u) then recordUnitDemand written u |> ignore)
                        Ok None
                    // ...or an UNANNOTATED return the body made concrete through a generic
                    // cast (`Float64(reduce(row, (+))) / Float64(extents(row))`, stats.mean):
                    // the cast keeps its operand's unit, so the result still measures what
                    // the arguments measure, and nothing written on the signature says
                    // otherwise.
                    | Ok (Some u), _ when unannotatedReturn || isOpen retTy -> Ok (Some u)
                    | Ok _, _ -> Ok None
                finally slot.Value <- saved
            walked, members, demands
        let schemeOf (walked: TypeResult<UnitSig option>) (members: UnitTree option) (demands: UnitDemands) : UnitScheme =
            // (a body that lost a parameter's unit says nothing of a result that names none: `p[0] + h` is no `meter`)
            let result = Result.defaultValue None walked |> Option.filter (fun u -> not demands.Lost || unitSigMentionsProbe u)
            { Params = parms.Length; Taken = List.ofSeq taken; Result = result; Members = members
              Demands = List.ofSeq demands.Equal; Roots = List.ofSeq demands.Roots; Lost = demands.Lost }
        let callsItself = not ofLambda && readsName key body
        let scheme =
            match probe () with
            // The body calls itself, and the first walk knew nothing of that
            // call's unit: a second one takes the unit the first computed. Where
            // the two differ (`x * power(x, n - 1)`), the unit would depend on how
            // often the body runs, so a call must make them agree (G1057). (A unit
            // that is a root's base is numbered by its own walk only.)
            | Ok first, members, demands when callsItself && demands.Roots.Count = 0
                                              && (first |> Option.exists unitSigMentionsProbe || members.IsSome) ->
                env.Shared.FuncUnitSchemes[key] <- { Params = parms.Length; Taken = List.ofSeq taken; Result = first; Members = members; Demands = []; Roots = []; Lost = false }
                let again, membersAgain, demands = probe ()
                env.Shared.FuncUnitSchemes.Remove key |> ignore
                let agree (u: UnitSig) (v: UnitSig) = if not (unitCompatible u v) || not (unitSameScale u v) then demands.Equal.Add((u, v))
                let rec treesAgree (a: UnitTree) (b: UnitTree) =
                    match a, b with
                    | UnitLeaf (Some u), UnitLeaf (Some v) -> agree u v
                    | UnitNode xs, UnitNode ys when xs.Length = ys.Length -> List.iter2 treesAgree xs ys
                    | _ -> ()
                (match first, again with
                 | Some u, Ok (Some v) -> agree u v
                 | _ -> ())
                (match members, membersAgain with
                 | Some a, Some b -> treesAgree a b
                 | _ -> ())
                schemeOf (again |> Result.map (fun _ -> first)) members demands
            | walked, members, demands -> schemeOf walked members demands
        if scheme.Lost || scheme.Result.IsSome || scheme.Members.IsSome || not scheme.Demands.IsEmpty || not scheme.Roots.IsEmpty then Some scheme
        else None

/// Does `e` read a name that has a unit, by `known` or by its type?
and readsQuantity (env: TypeEnv) (known: Map<IRId, UnitSig option>) (e: TypedExpr) : bool =
    // TAILCALLS-OFF: recurses over one expression; guarded by StackGuard.
    StackGuard.check "type checking" e.Span
    match e.Kind with
    | TExprVar (_, vid, _) -> (Map.tryFind vid known |> Option.flatten |> Option.orElseWith (fun () -> argumentUnit env e)).IsSome
    | _ -> typedExprChildren e |> List.exists (readsQuantity env known)

/// The demands of a function that reads names whose units only this walk knows
/// (`w`, the kernel's own, in `{ let k = lambda(y) -> y + w; k(h) }`; `b` in the
/// lambda `mk(b)` returned), judged at arguments of these units: its record was made
/// without them, and it converts nothing.
and judgeCaptured (env: TypeEnv) (callee: FunctionValue) (argUnits: UnitTree list) : TypeResult<unit> =
    let found =
        match callee.Function.Kind with
        | TExprLambda li -> Some (callee.Scope, "the function", li.Params, li.Body)
        | TExprVar (name, vid, _) ->
            (match env.Shared.FuncUnitBodies.TryGetValue vid with
             | true, (scope, parms, body) -> Some (scope, name, parms, body)
             | _ -> None)
        | _ -> None
    let entered = env.UnitWalks |> List.exists (fun (w: UnitWalk) -> sameFunction w.Callee callee.Function)
    match found with
    // (a scheme under computation records what two units demand as it meets them)
    | Some (scope, name, first :: rest, body)
            when unitDemandsInWalk.Value.Value.IsNone && not entered && rest.Length + 1 = argUnits.Length
                 && readsQuantity scope callee.Known body ->
        let walk = { Callee = callee.Function; EnteredAt = argUnits; EnteredWith = argUnits |> List.map (fun _ -> None); Assumed = None; Consulted = false }
        (match deriveUnitScheme { scope with UnitWalks = walk :: env.UnitWalks } (Some callee.Known) first.VarId true (first :: rest) body.Type body with
         | Some scheme -> schemeOfPassed env callee.Function name scheme argUnits |> Result.map ignore
         | None -> Ok ())
    | _ -> Ok ()

/// Does the lambda with this record call a function its record does not know, one the
/// program may still assign to a name (calledUnits)? A pair of open units, which every
/// call meets, says so in its demands: the record is not the whole of the body then,
/// and a call reads the body itself.
and callsUnknown (scheme: UnitScheme) : bool = scheme.Demands |> List.exists (fun (a, _) -> a.Open)

/// Does `e` read the name bound as `id`?
and readsName (id: IRId) (e: TypedExpr) : bool =
    // TAILCALLS-OFF: recurses over one expression; guarded by StackGuard.
    StackGuard.check "type checking" e.Span
    match e.Kind with
    | TExprVar (_, vid, _) -> vid = id
    | _ -> typedExprChildren e |> List.exists (readsName id)

/// The units of a function declared in a block, by its binder id. Its lambda has its
/// UnitScheme already (recordUnitScheme, by the first parameter), which is made the
/// function's own; one that calls itself is walked again, now that the name in its
/// body is known to be itself. Its body may read a name of an enclosing lambda or
/// function whose unit nothing has settled yet (a kernel's `w`): it gets no record
/// then, and the walk of the enclosing body reads this one in place (callUnits).
/// Settled is a `let`, of settled names. The body is kept for the calls that need
/// it: one that is handed a function, and a recursion without a record.
and recordNestedUnits (env: TypeEnv) (funcId: IRId) (unannotatedReturn: bool) (info: TypedLambdaInfo) : unit =
    let seen = System.Collections.Generic.HashSet<IRId> [ funcId ]
    let own = info.Params |> List.map _.VarId |> Set.ofList
    let rec settled (inside: Set<IRId>) (e: TypedExpr) =
        match e.Kind with
        | TExprVar (_, vid, _) when inside.Contains vid || env.Shared.DeclaredFuncIds.Contains vid -> true
        | TExprVar (name, vid, _) ->
            not (seen.Add vid)
            || (match env.Shared.BinderValues.TryGetValue vid with
                | true, value -> settled inside value
                | _ ->
                    match lookupVar name env with
                    | Some { VarId = v; TypedValue = Some value } when v = vid -> settled inside value
                    | _ -> false)
        | TExprLambda li ->
            let inner = li.Params |> List.map _.VarId |> Set.ofList
            typedExprChildren e |> List.forall (settled (Set.union inside inner))
        | _ -> typedExprChildren e |> List.forall (settled inside)
    env.Shared.FuncUnitSchemes.Remove funcId |> ignore
    env.Shared.FuncUnitBodies.Remove funcId |> ignore
    let inBody = enterCallableBody env
    if settled own info.Body then
        if readsName funcId info.Body then
            recordUnitScheme inBody funcId unannotatedReturn info.Params info.ReturnType info.Body
        else
            info.Params |> List.tryHead |> Option.iter (fun p ->
                match env.Shared.FuncUnitSchemes.TryGetValue p.VarId with
                | true, scheme -> env.Shared.FuncUnitSchemes[funcId] <- scheme
                | _ -> ())
    env.Shared.FuncUnitBodies[funcId] <- (inBody, info.Params, info.Body)

/// Is a value of this type a function, or a tuple or an array that holds one?
and holdsFunction (env: TypeEnv) (t: IRType) : bool =
    match env.Shared.Subst.Resolve t with
    | FuncElem _ -> true
    | IRTTuple parts -> parts |> List.exists (holdsFunction env)
    | ArrayElem at -> holdsFunction env at.ElemType
    | _ -> false

/// The functions the value `e` may be (gap G1054), each a lambda, a composition or
/// a declaration's name -- or the tuples and array literals that hold them. A
/// name is followed through its lets and through the parameters the walk has
/// entered with; a member, an element and the result of a call are read off what
/// they are taken from; a choice may be either side. None: `e` is out of reach (a
/// parameter of the declaration being checked, a name the program assigns).
and functionValues (env: TypeEnv) (bound: Map<IRId, UnitSig option>) (e: TypedExpr) : FunctionValue list option =
    // TAILCALLS-OFF: recurses over one expression; guarded by StackGuard.
    StackGuard.check "type checking" e.Span
    let self = Some [ { Scope = env; Known = bound; Function = e } ]
    let each (read: FunctionValue -> FunctionValue list option) (values: FunctionValue list) =
        values |> List.fold (fun acc v ->
            match acc with
            | Some found -> read v |> Option.map (fun more -> found @ more)
            | None -> None) (Some [])
    let anyOf (v: FunctionValue) (es: TypedExpr list) =
        es |> List.map (fun x -> { v with Function = x }) |> each (fun x -> functionValues x.Scope x.Known x.Function)
    let here = { Scope = env; Known = bound; Function = e }
    let isDeclaration vid =
        env.Shared.DeclaredFuncIds.Contains vid || env.Shared.FuncUnitSchemes.ContainsKey vid
        || env.Shared.RecursiveNestedFunctions.Contains vid
    match e.Kind with
    | TExprLambda _ | TExprSection _ | TExprCompose (OpCompose, _, _) | TExprTuple _ | TExprArrayLit _ -> self
    | TExprVar (_, vid, _) when env.ParamFunctions.ContainsKey vid -> Some env.ParamFunctions[vid]
    | TExprVar (_, vid, _) when isDeclaration vid -> self
    // A name the program assigns: any of the functions it was given so far.
    | TExprVar (name, vid, _) when env.Shared.AssignedNames.Contains name ->
        (match lookupVar name env with
         // (A name whose functions are read off the name itself is out of reach.)
         | Some { VarId = v; TypedValue = Some value }
                when v = vid && not (assignedLater env name) && not (List.contains vid env.FollowedNames) ->
             let given =
                 match env.Shared.AssignedFunctions.TryGetValue vid with
                 | true, more -> List.ofSeq more
                 | _ -> []
             { here with Function = value } :: given
             |> each (fun g ->
                 let scope = { g.Scope with UnitWalks = env.UnitWalks; FollowedNames = vid :: env.FollowedNames; InLambdaBody = env.InLambdaBody }
                 functionValues scope g.Known g.Function)
         | _ -> None)
    | TExprVar (name, vid, _) ->
        (match lookupVar name env with
         | Some { VarId = v; TypedValue = Some value }
                when v = vid && not (env.Shared.AssignedNames.Contains name)
                     && (match value.Kind with TExprVar (_, w, _) -> w <> vid | _ -> true) ->
             functionValues env bound value
         | _ -> if env.Shared.FuncSigVarRange.ContainsKey vid then self else None)
    | TExprTupleIndex (tuple, { Kind = TExprLit (LitInt k) }) ->
        functionValues env bound tuple |> Option.bind (each (fun v ->
            match v.Function.Kind with
            | TExprTuple parts when int k < parts.Length -> anyOf v [ parts[int k] ]
            | _ -> None))
    | TExprIndex (arr, _, _) ->
        functionValues env bound arr |> Option.bind (each (fun v ->
            match v.Function.Kind with
            | TExprArrayLit (elems, _) -> anyOf v elems
            | _ -> None))
    | TExprIf (_, a, b) -> anyOf here [ a; b ]
    | TExprMatch (_, cases) -> anyOf here (cases |> List.map _.Body)
    | TExprLet (name, varId, value, body) ->
        let env', bound' = enterLet env bound name varId value
        functionValues env' bound' body
    | TExprBlock (stmts, Some final) ->
        let env', bound' =
            stmts |> List.fold (fun (env, bound) stmt ->
                match stmt with
                | TStmtLet b -> enterLet env bound b.Name b.VarId b.Value
                | _ -> (env, bound)) (env, bound)
        functionValues env' bound' final
    | TExprApp (f, args) ->
        (match argumentUnits env bound args with
         | Error _ -> None
         | Ok argUnits ->
             let functions = args |> List.map (functionsHeldBy env bound)
             functionValues env bound f |> Option.bind (each (fun callee ->
                 match env.UnitWalks |> List.tryFind (fun (w: UnitWalk) -> sameFunction w.Callee callee.Function) with
                 // A function that returns what its own call returns adds nothing
                 // of its own; one that hands that call other functions is not followed.
                 | Some walk -> if sameFunctions walk.EnteredWith functions then Some [] else None
                 | None ->
                     enterCallee env callee functions argUnits { Callee = callee.Function; EnteredAt = argUnits; EnteredWith = functions; Assumed = None; Consulted = false }
                     |> Option.bind (fun (env', bound', body) -> functionValues env' bound' body))))
    | _ -> None

/// Is `name` read in a function's body from outside it? Then an assignment written
/// after the body may run before it.
and assignedLater (env: TypeEnv) (name: string) : bool = env.InCallableBody && Map.containsKey name env.OuterScope

/// The name the program assigns whose value `f` is or is taken from.
and reassignedCallee (env: TypeEnv) (f: TypedExpr) : string option =
    match f.Kind with
    | TExprVar (name, _, _) when env.Shared.AssignedNames.Contains name -> Some name
    | TExprTupleIndex (inner, _) | TExprIndex (inner, _, _) -> reassignedCallee env inner
    | _ -> None

/// The same declaration, or the same lambda of the text?
and sameFunction (a: TypedExpr) (b: TypedExpr) : bool =
    match a.Kind, b.Kind with
    | TExprVar (_, v, _), TExprVar (_, w, _) -> v = w
    | _ -> obj.ReferenceEquals (a, b)

/// Are the functions two calls hand over the same ones, argument by argument?
and sameFunctions (a: FunctionValue list option list) (b: FunctionValue list option list) : bool =
    let same (p: FunctionValue) (q: FunctionValue) = obj.ReferenceEquals (p.Function, q.Function)
    a.Length = b.Length
    && List.forall2 (fun (x: FunctionValue list option) (y: FunctionValue list option) ->
        match x, y with
        | Some xs, Some ys -> xs.Length = ys.Length && List.forall2 same xs ys
        | None, None -> true
        | _ -> false) a b

/// The functions an argument hands over (none in the list: out of reach); None for
/// an argument that holds no function.
and functionsHeldBy (env: TypeEnv) (bound: Map<IRId, UnitSig option>) (arg: TypedExpr) : FunctionValue list option =
    if holdsFunction env arg.Type then Some (functionValues env bound arg |> Option.defaultValue [])
    // (A generic body hands on a parameter whose type is still open.)
    elif (env.Shared.Subst.Resolve arg.Type).IsIRTInfer then functionValues env bound arg |> Option.filter (List.isEmpty >> not)
    else None

/// A `let` the walk passes on its way to a function: its name, and its unit for a
/// closure that reads it.
and enterLet (env: TypeEnv) (bound: Map<IRId, UnitSig option>) (name: string) (varId: IRId) (value: TypedExpr) =
    let units = kernelBodyUnits env bound value |> Result.defaultValue None
    (passLet env bound name varId value, Map.add varId units bound)

/// The body of a function value and what is known in it when it is called with
/// arguments of these units and functions: the scope, the units by binder, the
/// body. A parameter written with a type has that type's unit, not its argument's.
/// None: no body is recorded, or the walk is deep in a recursion (`recursionDepth`).
and enterCallee (caller: TypeEnv) (callee: FunctionValue) (functions: FunctionValue list option list)
                (argUnits: UnitTree list) (walk: UnitWalk) : (TypeEnv * Map<IRId, UnitSig option> * TypedExpr) option =
    let found =
        match callee.Function.Kind with
        | TExprLambda li -> Some (callee.Scope, callee.Known, li.Params, li.Body, id)
        | TExprVar (_, vid, _) ->
            (match caller.Shared.FuncUnitBodies.TryGetValue vid with
             | true, (scope, parms, body) -> Some (scope, callee.Known, parms, body, id)
             | _ -> None)
        | _ -> None
    match found with
    // (A function entered a fourth time changes its units with each recursive call.)
    | Some (scope, units, parms, body, typeOf)
            when parms.Length = argUnits.Length && recursionDepth caller callee < 3
                 && (callee.Function.Kind.IsTExprLambda || caller.UnitWalks.Length < 32) ->
        // (a parameter that writes no type has its argument's unit, also once its open type was given a default: nobody wrote
        // that. A lambda's written as a plain number drops it at the top of a module: TypeEnv.DropsPlain.)
        // (a declared function's drops it everywhere)
        let dropsPlain = caller.DropsPlain || not callee.Function.Kind.IsTExprLambda
        let paramUnits (p: TypedParam) (arg: UnitSig option) =
            let own (t: IRType) =
                IR.getUnits (caller.Shared.Subst.Resolve t)
                |> Option.orElse (if caller.Shared.UnwrittenUnitParams.Contains p.VarId && not (dropsPlain && caller.Shared.PlainNames.Contains p.VarId) then arg else None)
            match typeOf p.Type with
            | IRTInfer _ -> arg
            | ArrayElem at when (typeOf at.ElemType).IsIRTInfer -> arg
            | ArrayElem at -> own at.ElemType
            | t -> own t
        // (a member written with a type has that type's)
        let rec paramTree (p: TypedParam) (t: IRType) (arg: UnitTree) =
            match typeOf t, arg with
            | IRTInfer _, _ -> arg
            | IRTTuple ts, UnitNode us when ts.Length = us.Length -> UnitNode (List.map2 (paramTree p) ts us)
            | t, _ -> UnitLeaf (paramUnits { p with Type = t } arg.Unit)
        let held =
            List.zip parms functions |> List.fold (fun m (p, fs) ->
                match fs with
                | Some fs -> Map.add p.VarId fs m
                | None -> Map.remove p.VarId m) scope.ParamFunctions
        let scope, bound = enterParams scope units parms (List.map2 (fun (p: TypedParam) u -> paramTree p p.Type u) parms argUnits)
        // (InLambdaBody says what the walk records for, so it is the caller's: recordUnitScheme.)
        Some ({ scope with ParamFunctions = held; DropsPlain = caller.DropsPlain; UnitWalks = walk :: caller.UnitWalks; FollowedNames = []; InLambdaBody = caller.InLambdaBody
                           ConvertsNothing = scope.ConvertsNothing || caller.ConvertsNothing
                                             || List.exists2 (fun (p: TypedParam) held -> handsFunction caller held && not (spelledArrow p.Type)) parms functions }, bound, body)
    | _ -> None

/// An arrow whose every number is spelled with a unit: the body is typed with them, and converts.
and spelledArrow (t: IRType) : bool =
    let spelled (t: IRType) =
        match t with
        | IRTScalar (ETBool | ETString) -> true
        | t -> spellsUnit t && not (hasUnitLetter t)
    match t with
    | FuncElem (slots, r) -> List.forall spelled slots && spelled r
    | _ -> false

/// Is this argument a function, or out of reach and one by its type (functionsHeldBy)? A name of an open type stands for
/// itself there, and may be a number.
and handsFunction (env: TypeEnv) (held: FunctionValue list option) : bool =
    match held with
    | None -> false
    | Some values ->
        values.IsEmpty
        || values |> List.exists (fun v ->
            match v.Function.Kind with
            | TExprVar (_, vid, _) -> env.Shared.DeclaredFuncIds.Contains vid || env.Shared.FuncUnitBodies.ContainsKey vid || holdsFunction env v.Function.Type
            | _ -> true)

/// How often the walk is inside of this function already.
and recursionDepth (env: TypeEnv) (callee: FunctionValue) : int =
    env.UnitWalks |> List.filter (fun (w: UnitWalk) -> sameFunction w.Callee callee.Function) |> List.length

/// The unit of the call of `f` at arguments of these units, holding these functions
/// (functionsHeldBy), computed from the functions `f` may be: Some u is what they give it (u = None, no claim, is a bare
/// number); None, nothing is known of `f`. A unit rule a body breaks is the call's
/// error, and so are two functions, one of which the program chooses, whose results
/// differ in unit. A declared function's record (UnitScheme) stands for its body,
/// except for one that takes a function: its unit is computed from the function
/// this call passes.
and calledUnits (env: TypeEnv) (bound: Map<IRId, UnitSig option>) (f: TypedExpr) (functions: FunctionValue list option list)
                (argUnits: UnitTree list) : TypeResult<UnitSig option option> =
    // Not all the functions the name may hold are known: a parameter without a
    // written unit takes no quantity, whose unit nothing could give the result.
    let unknown () : TypeResult<UnitSig option option> =
        match reassignedCallee env f, env.Shared.Subst.Resolve f.Type with
        | Some name, FuncElem (paramTys, _) ->
            let bare (t: IRType) =
                match env.Shared.Subst.Resolve t with
                | ArrayElem at -> (IR.getUnits (env.Shared.Subst.Resolve at.ElemType)).IsNone
                | r -> (IR.getUnits r).IsNone
            // (Recorded for a LAMBDA, whose body each call reads again when more is
            // known: no demand, but the mark of an unknown callee, callsUnknown.)
            let leftToCalls (u: UnitSig) =
                match unitDemandsInWalk.Value.Value with
                | Some demands when env.InLambdaBody && unitSigMentionsProbe u ->
                    demands.Equal.Add((unitOpen, unitOpen))
                    true
                | _ -> false
            List.truncate argUnits.Length paramTys
            |> List.zip (List.truncate paramTys.Length argUnits)
            |> List.fold (fun acc (u: UnitTree, p) ->
                acc |> Result.bind (fun () ->
                    match u.Unit with
                    | Some u when bare p && not (unitCompatible u unitDimensionless) && not (leftToCalls u) && not (recordUnitDemand u unitDimensionless) ->
                        Error (UnitMismatch ($"the argument of a call through '{name}', a function the program assigns again and that writes no unit for it", ppUnitSig unitDimensionless, ppUnitSig u))
                    | _ -> Ok ())) (Ok ())
            |> Result.map (fun () -> None)
        // (the function a body was handed, out of reach of this walk)
        | None, t when env.ConvertsNothing && (match t with FuncElem (_, r) -> (carriedUnits env r).IsNone && (match env.Shared.Subst.Resolve r with IRTScalar (ETBool | ETString) -> false | _ -> true) | _ -> true) ->
            Ok (Some (Some unitOpen))
        | _ -> Ok None
    // A lambda that is not applied where it is written converts nothing: what its body
    // demands of two scales is judged first, as at any call of it (callUnits; G1015).
    // (Not through a name the program assigns: the record was made before all the
    // functions of the names its body calls were known.)
    let judged (callee: FunctionValue) =
        if f.Kind.IsTExprLambda || (reassignedCallee env f).IsSome then Ok None
        else judgedLambda env callee (match f.Kind with TExprVar (n, _, _) -> n | _ -> "the function") argUnits
    match functionValues env bound f with
    | None -> unknown ()
    | Some callees ->
        callees
        |> List.map (fun callee ->
            judged callee
            |> Result.bind (fun _ -> if f.Kind.IsTExprLambda then Ok () else judgeCaptured env callee argUnits)
            |> Result.bind (fun () -> calledOneUnits env callee functions argUnits))
        |> sequenceResults
        |> Result.bind (fun results ->
            if results.IsEmpty || results |> List.exists Option.isNone then unknown ()
            else
                results |> List.choose id |> List.fold (fun acc u ->
                    acc |> Result.bind (fun (sofar: UnitSig option) ->
                        match sofar, u with
                        | Some a, Some b when not (unitCompatible a b) || not (unitSameScale a b) ->
                            if recordUnitDemand a b then Ok sofar
                            else Error (UnitMismatch ("the results of the functions this call may reach", ppUnitSig a, ppUnitSig b))
                        | _ -> Ok (sofar |> Option.orElse u))) (Ok None)
                |> Result.map Some)

/// What the body of the lambda `callee` demands of its arguments, judged at theirs: Ok where it is no lambda.
and judgedLambda (env: TypeEnv) (callee: FunctionValue) (name: string) (argUnits: UnitTree list) : TypeResult<UnitSig option> =
    if not callee.Function.Kind.IsTExprLambda then plainCalleeMeets env callee argUnits |> Result.map (fun () -> None)
    else
        plainCalleeMeets env callee argUnits |> Result.bind (fun () ->
        unitSchemeOf callee.Scope callee.Function
        |> Option.map (fun scheme -> schemeOfPassed env callee.Function name scheme argUnits) |> Option.defaultValue (Ok None))

/// plainParamsMeet for a call of `callee`, a lambda or a declared function.
and plainCalleeMeets (env: TypeEnv) (callee: FunctionValue) (argUnits: UnitTree list) : TypeResult<unit> =
    match callee.Function.Kind with
    | TExprLambda li -> plainParamsMeet { callee.Scope with UnitWalks = env.UnitWalks } callee.Known li.Params argUnits li.Body
    | TExprVar (_, vid, _) when recursionDepth env callee = 0 ->
        (match env.Shared.FuncUnitBodies.TryGetValue vid with
         | true, (scope, parms, body) ->
             let walk = { Callee = callee.Function; EnteredAt = argUnits; EnteredWith = argUnits |> List.map (fun _ -> None); Assumed = None; Consulted = false }
             plainParamsMeet { scope with UnitWalks = walk :: env.UnitWalks } Map.empty parms argUnits body
         | _ -> Ok ())
    | _ -> Ok ()

/// `calledUnits` for one function.
and calledOneUnits (env: TypeEnv) (callee: FunctionValue) (functions: FunctionValue list option list)
                   (argUnits: UnitTree list) : TypeResult<UnitSig option option> =
    argumentsMeet env callee.Function argUnits |> Result.bind (fun () ->
    let elemUnits (t: IRType) =
        match env.Shared.Subst.Resolve t with
        | ArrayElem at -> IR.getUnits (env.Shared.Subst.Resolve at.ElemType)
        | r -> IR.getUnits r
    let returnType (t: IRType) = match env.Shared.Subst.Resolve t with FuncElem (_, r) -> Some r | _ -> None
    // The unit of the function's body at these arguments. A lambda calls itself
    // through a name the program assigns.
    let throughBody (name: string) =
        match env.UnitWalks |> List.tryFind (fun (w: UnitWalk) -> sameFunction w.Callee callee.Function && w.EnteredAt = argUnits && sameFunctions w.EnteredWith functions) with
        | Some walk ->
            walk.Consulted <- true
            Ok (Some walk.Assumed)
        | None ->
            let atAssumed (assumed: UnitSig option) =
                let walk = { Callee = callee.Function; EnteredAt = argUnits; EnteredWith = functions; Assumed = assumed; Consulted = false }
                let given = argUnits |> List.exists (fun u -> u.Any (fun u -> isQuantity u && not (unitSigMentionsProbe u)))
                match enterCallee env callee functions argUnits walk with
                | None when env.ConvertsNothing && given -> Ok (Some (Some unitOpen, false))
                | None -> Ok None
                | Some (env', bound', body) ->
                    kernelBodyUnits env' bound' body
                    // (what is not known does not leave the body, nor a tuple under another written type)
                    |> Result.bind (fun u ->
                        if not env'.ConvertsNothing then Ok u
                        elif not env.ConvertsNothing && u |> Option.exists _.Open && given then notFollowed "a result whose unit is not known"
                        else
                            match returnType callee.Function.Type with
                            | Some r when env.Shared.WrittenResultUnits.Contains (match callee.Function.Kind with TExprVar (_, vid, _) -> vid | _ -> -1) && (memberTypes env r).IsSome ->
                                tupleUnits env' bound' body |> Result.bind (treeInto env' r) |> Result.map (fun () -> u)
                            | _ -> Ok u)
                    |> Result.bind (fun u ->
                        let isWritten = match callee.Function.Kind with TExprVar (_, vid, _) -> env.Shared.WrittenResultUnits.Contains vid | _ -> false
                        match returnType callee.Function.Type, u with
                        // (an inferred result type is no claim: at `on(sq, v)` that of `sq`, a -> a, is the type of `v`)
                        | Some r, Some c when env'.ConvertsNothing && not isWritten && (elemUnits r |> Option.exists (fun d -> not (unitCompatible d c))) -> Ok u
                        // A written unit is the result's, and the body must have it.
                        | Some r, _ when not callee.Function.Kind.IsTExprLambda && (elemUnits r).IsSome -> ascribedUnits env' r u
                        | _ -> Ok u)
                    |> Result.map (fun u -> Some (u, walk.Consulted))
            atAssumed None |> Result.bind (function
                // The body calls itself: what it gives must hold with
                // that call's result of the same unit.
                | Some (Some u, true) ->
                    atAssumed (Some u) |> Result.bind (function
                        | Some (Some again, _) when not (unitCompatible u again) || not (unitSameScale u again) ->
                            if recordUnitDemand u again then Ok (Some (Some u))
                            else Error (UnitMismatch ($"the result of {name}, which calls itself: its unit changes with each call", ppUnitSig u, ppUnitSig again))
                        | _ -> Ok (Some (Some u)))
                | first -> Ok (first |> Option.map fst))
    match callee.Function.Kind with
    | TExprLambda _ -> throughBody "the function"
    // An operator handed over, `sec((+), x)`: it runs where nothing converts.
    | TExprSection op ->
        (match argUnits with
         | [ UnitLeaf a; UnitLeaf b ] ->
             (match unitRulesForOp op a b, op, a, b with
              | r, (OpAdd | OpSub | OpMod | OpMinMax | OpMath2 "hypot" | OpEq | OpNeq | OpLt | OpLe | OpGt | OpGe), Some x, Some y
                    when Result.isError r || not (unitSameScale x y) ->
                  if recordUnitDemand x y then Ok (Some (match op with OpAdd | OpSub | OpMod | OpMinMax | OpMath2 "hypot" -> a | _ -> None))
                  else Error (UnitMismatch ("the operands of an operator passed as a function, which converts nothing", ppUnitSig x, ppUnitSig y))
              | r, _, _, _ -> r |> Result.map Some)
         | _ -> Ok None)
    | TExprCompose (OpCompose, f, g) ->
        let part (stage: TypedExpr) functions units =
            match functionValues { callee.Scope with UnitWalks = env.UnitWalks } callee.Known stage with
            // (a part converts nothing either: two scales in it are judged, as at any call of a lambda not applied where it is
            // written)
            | Some [ one ] ->
                judgedLambda env one "the function" units |> Result.bind (fun _ ->
                // (units that are not known yet are judged where they are, by the walk of the body the call stands in)
                let known = units |> List.forall (fun u -> not (u.Any _.Open))
                calledOneUnits (if one.Function.Kind.IsTExprLambda && known then { env with ConvertsNothing = true } else env) one functions units)
            | _ -> Ok None
        part f functions argUnits |> Result.bind (fun first ->
            match functionValues { callee.Scope with UnitWalks = env.UnitWalks } callee.Known f with
            | Some [ one ] ->
                resultTree env one functions argUnits (Option.flatten first) |> Result.bind (fun tree ->
                    if first.IsNone && tree.IsUnitLeaf then Ok None else part g [ None ] [ tree ])
            | _ -> Ok None)
    | TExprVar (name, vid, _) ->
        let scheme =
            match env.Shared.FuncUnitSchemes.TryGetValue vid with
            | true, scheme -> Some scheme
            | _ -> None
        scheme |> Option.map (fun scheme -> schemeOfPassed env callee.Function name scheme argUnits) |> Option.defaultValue (Ok None)
        |> Result.bind (fun recorded ->
            // (a function out of reach: the body is read for what it refuses, with that function's result unknown)
            if functions |> List.exists (function Some fs -> List.isEmpty fs | None -> false) then
                if env.Shared.FuncUnitBodies.ContainsKey vid && argUnits |> List.exists (fun u -> u.Any (fun u -> not u.Open && not (unitSigMentionsProbe u))) then
                    throughBody $"'{name}'" |> Result.map (fun _ -> None)
                else Ok None
            elif env.Shared.FuncUnitBodies.ContainsKey vid
                 && (functions |> List.exists Option.isSome
                     || env.ConvertsNothing
                     || (env.Shared.RecursiveNestedFunctions.Contains vid && scheme.IsNone)
                     || scheme |> Option.exists (fun s -> callsUnknown s || s.Lost || adoptsUnits s argUnits)) then
                throughBody $"'{name}'"
            else
                match scheme with
                | Some { Result = Some _ } -> Ok (recorded |> Option.map Some)
                | _ -> Ok (returnType callee.Function.Type |> Option.bind elemUnits |> Option.map Some))
    | _ -> Ok None)

/// A call whose unit the dispatch could not read off a declaration's record (gap
/// G1054): the callee is a VALUE -- a member of a tuple, an element of an array, a
/// choice, a composition -- or one that is passed a function. Its unit is computed
/// here from the functions it may be and put on the result, which without one is a
/// bare number any annotation takes. A function argument is judged against the
/// units its parameter's arrow writes. Left as it is while an argument's unit is
/// open: the walk of the enclosing body, or its call, reads this one again. So is a
/// call of a function or a lambda with a record of its own (UnitScheme), which the
/// dispatch has judged and stamped -- not one through a name the program assigns,
/// whose record is the first function's only, nor of a lambda whose record is not the
/// whole of its body (callsUnknown).
and stampValueCall (env: TypeEnv) (node: TypedExpr) : TypeResult<TypedExpr> =
    let calleeType = match node.Kind with TExprApp (f, _) -> env.Shared.Subst.Resolve f.Type | _ -> IRTUnit
    match node.Kind, calleeType with
    | TExprApp (f, args), FuncElem (paramTys, retTy) ->
        let elemOf (t: IRType) =
            match env.Shared.Subst.Resolve t with
            | ArrayElem at -> env.Shared.Subst.Resolve at.ElemType
            | r -> r
        let named =
            match f.Kind, calleeDeclId env f with
            | TExprVar _, Some vid -> env.Shared.DeclaredFuncIds.Contains vid || env.Shared.FuncSigVarRange.ContainsKey vid
            | _ -> false
        let handsFunction = args |> List.exists (fun a -> holdsFunction env a.Type)
        let isOpen (a: TypedExpr) = not (holdsFunction env a.Type) && ((elemOf a.Type).IsIRTInfer || unitsStillOpen env a)
        let answered =
            (reassignedCallee env f).IsNone
            && (match unitSchemeOf env f with
                | Some scheme -> not (callsUnknown scheme || scheme.Lost || adoptsUnits scheme (args |> List.map (argumentTree env)))
                | None -> named)
        let argUnits = args |> List.map (fun a -> if (memberTypes env a.Type).IsSome then orWritten env a.Type None else UnitLeaf (IR.getUnits (elemOf a.Type)))
        if args |> List.exists isOpen then Ok node
        else
        (if named || f.Kind.IsTExprLambda then plainCalleeMeets env { Scope = env; Known = Map.empty; Function = f } argUnits else Ok ()) |> Result.bind (fun () ->
        if answered && not handsFunction then Ok node
        else
        let clash =
            if not handsFunction || paramTys.Length <> args.Length then Ok ()
            else
                List.zip paramTys args |> List.fold (fun acc (p, a) ->
                    acc |> Result.bind (fun () -> arrowUnitsClash env p a)) (Ok ())
        clash |> Result.bind (fun () ->
        calledUnits { env with DropsPlain = not env.InCallableBody } Map.empty f (args |> List.map (functionsHeldBy env Map.empty)) argUnits
        |> Result.bind (fun claimed ->
            match claimed with
            | _ when (memberTypes env node.Type).IsSome || (env.Shared.Subst.Resolve node.Type).IsIRTInfer && (Option.flatten claimed).IsNone ->
                tupleUnits env Map.empty node |> Result.map (function
                    | Some (UnitNode _ as tree) ->
                        // (`ap(two, q)`: the call's own type learns that it is a tuple later)
                        let rec shape (tree: UnitTree) =
                            match tree with
                            | UnitLeaf _ -> env.Shared.Subst.Fresh ()
                            | UnitNode parts -> IRTTuple (List.map shape parts)
                        (if (env.Shared.Subst.Resolve node.Type).IsIRTInfer then
                            unify env.Shared.Subst node.Type (shape tree) |> ignore)
                        { node with Type = stampMembers env tree node.Type }
                    | _ -> node)
            | Some (Some u) ->
                let recorded = unitSchemeOf env f |> Option.exists (_.Result.IsSome)
                (match IR.getUnits (elemOf retTy) with
                 // (A lambda writes none: what its type carries came with its body.)
                 | Some written when not recorded && not f.Kind.IsTExprLambda ->
                     if unitCompatible written u then Ok node
                     else Error (UnitMismatch ("the result of this call, by the function it is given", ppUnitSig written, ppUnitSig u))
                 | _ ->
                     match env.Shared.Subst.Resolve node.Type with
                     | ArrayElem _ -> Ok (stampElemUnits env (Some u) node)
                     | t when (match IR.stripUnits t with IRTScalar _ | IRTInfer _ -> true | _ -> false) -> Ok { node with Type = IRTUnitAnnotated (IR.stripUnits t, u) }
                     | _ -> Ok node)
            | _ -> Ok node)))
    | _ -> Ok node

/// Does the function value `a` give the units the arrow `arrow` writes? BL3006 when
/// its body breaks a unit rule at the arrow's parameters, or computes another unit
/// than the arrow's result.
and arrowUnitsClash (env: TypeEnv) (arrow: IRType) (a: TypedExpr) : TypeResult<unit> =
    let elemUnits (t: IRType) =
        match env.Shared.Subst.Resolve t with
        | ArrayElem at -> IR.getUnits (env.Shared.Subst.Resolve at.ElemType)
        | r -> IR.getUnits r
    match env.Shared.Subst.Resolve arrow with
    | FuncElem (ps, r) when ps |> List.exists (fun p -> (elemUnits p).IsSome) && not (ps |> List.exists (holdsFunction env)) ->
        (match functionValues env Map.empty a with
         | None -> Ok ()
         | Some values ->
             values |> List.fold (fun acc v ->
                 acc |> Result.bind (fun () ->
                     calledOneUnits env v (ps |> List.map (fun _ -> None)) (ps |> List.map (fun p -> if (memberTypes env p).IsSome then orWritten env p None else UnitLeaf (elemUnits p)))
                     |> Result.bind (fun u ->
                         match elemUnits r, u with
                         | Some written, Some (Some computed) when not (unitCompatible written computed) || not (unitSameScale written computed) ->
                             if a.Span.StartLine > 0 then setCurrentExprSpan a.Span
                             Error (UnitMismatch ("the result of a function given where an arrow writes its units", ppUnitSig written, ppUnitSig computed))
                         | _ -> Ok ()))) (Ok ()))
    | _ -> Ok ()

/// ELEMENT-level sibling of `kernelBodyUnits`, for the array operands of a
/// nested map. The scalar walk answers about SCALAR positions and reads a
/// node's TOP-level annotation, which an array type never carries (`getUnits`
/// only sees `IRTUnitAnnotated`), so it reports None for every array operand.
/// This reads through to the ELEMENT signature instead, and the two are
/// mutually recursive because an operand can itself be a synthesized
/// elementwise map (`i * w * ts` re-synthesizes as a broadcast map whose
/// stamped element annotation is the provisional one we must not trust).
///
/// Note this cannot be selected by testing an operand's TYPE for `ArrayElem`:
/// inside a kernel body an array-valued expression is typed at its ELEMENT
/// type (`w * ts` is a scalar `Float64<1/day>` node, and a nested apply node
/// is typed `Float64`), so the array-ness is in the expression SHAPE, not the
/// type. The walk dispatches on shape for exactly that reason.
and nestedOperandElemUnits (env: TypeEnv) (bound: Map<IRId, UnitSig option>) (e: TypedExpr) : TypeResult<UnitSig option> =
    match e.Kind with
    | TExprCompute inner -> nestedOperandElemUnits env bound inner
    | TExprApply info -> nestedApplyElemUnits env bound info
    | TExprFunctorMap (f, c) -> nestedStageElemUnits env bound f c e.Type
    // The cells of a guard are its body's, a choice's are either side's: read
    // there, since the form's own stamp may be provisional too.
    | TExprGuard (_, body) -> nestedOperandElemUnits env bound body
    | TExprChoice (l, r) ->
        nestedOperandElemUnits env bound l |> Result.bind (fun lu ->
        nestedOperandElemUnits env bound r |> Result.map (fun ru -> lu |> Option.orElse ru))
    // RECOMPUTE rather than read the stamp: a synthesized elementwise binop
    // (`w * ts`) carries a first-pass element annotation computed while the
    // captured param was unresolved. Leaves stay elem-aware, so a scalar
    // operand contributes its own signature and an array its element's.
    | TExprBinOp (_, op, l, r) ->
        nestedOperandElemUnits env bound l |> Result.bind (fun lu ->
        nestedOperandElemUnits env bound r |> Result.bind (fun ru ->
        unitRulesForOpWith op lu ru (Some r)))
    | TExprUnaryOp (op, inner) ->
        nestedOperandElemUnits env bound inner |> Result.bind (unitRulesForUnaryOp op)
    // A whole-array negation or conjugate keeps its operand's cells' unit.
    | TExprArrayNegate inner | TExprArrayConjugate inner -> nestedOperandElemUnits env bound inner
    // (a parameter whose type may carry another's unit: PinnedParamUnits, G945)
    | TExprVar (_, id, _) when env.Shared.PinnedParamUnits.ContainsKey id -> kernelBodyUnits env bound e
    // What the type carries, else what the walk computes (its errors either way).
    | _ ->
        kernelBodyUnits env bound e |> Result.map (fun walked ->
            carriedUnits env e.Type |> Option.filter (fun u -> not u.Open) |> Option.orElse walked)

/// The element signature a nested `<@>` map PRODUCES: bind the kernel's params
/// to its operands' element signatures (recomputed, not read off the
/// provisional stamps) and walk the kernel body with the ordinary machinery.
/// For an eta-expanded unary intrinsic (`exp <@> A` becomes
/// `lambda(__k) -> exp(__k)`) this bottoms out in the same
/// `unitRulesForUnaryOp` application the scalar path uses, so the transcendental
/// rule is enforced once, at the point where the operand units are finally real.
/// Anything not modelled (non-lambda kernel, arity disagreement, co-iteration
/// index params) returns None -- no claim, exactly as before.
and nestedApplyElemUnits (env: TypeEnv) (bound: Map<IRId, UnitSig option>) (info: TypedApplyInfo) : TypeResult<UnitSig option> =
    nestedKernelBody env bound info |> Result.bind (function
        | Some (env, inKernel, body) -> kernelBodyUnits env inKernel body
        | None -> Ok None)

/// The body of a nested map's kernel, and the units its parameters have there.
and nestedKernelBody (env: TypeEnv) (bound: Map<IRId, UnitSig option>) (info: TypedApplyInfo) : TypeResult<(TypeEnv * Map<IRId, UnitSig option> * TypedExpr) option> =
    let rec kernelLambda (k: TypedExpr) =
        match k.Kind with
        | TExprLambda li -> Some li
        | TExprReynolds (inner, _) -> kernelLambda inner
        | _ -> None
    let rec collect acc rest =
        match rest with
        | [] -> Ok (List.rev acc)
        // (a cell that is a tuple has the units of its members)
        | a :: tl ->
            nestedOperandElemUnits env bound a |> Result.bind (fun u ->
                if u.IsSome then Ok (UnitLeaf u) else tupleUnits env bound a |> Result.map (function Some (UnitNode _ as tree) -> tree | _ -> UnitLeaf u))
            |> Result.bind (fun u -> collect (u :: acc) tl)
    let operands =
        kernelLambda info.Kernel |> Option.bind (fun li -> kernelOperands env li.Params.Length info.Arrays) |> Option.defaultValue info.Arrays
    collect [] operands
    |> Result.bind (fun inputUnits ->
        match kernelLambda info.Kernel with
        | Some li when li.Params.Length = inputUnits.Length ->
            let env', bound' = enterParams env bound li.Params inputUnits
            argumentsMeet env info.Kernel inputUnits
            |> Result.bind (fun () -> plainParamsMeet env bound li.Params inputUnits li.Body)
            |> Result.map (fun () -> Some (env', bound', li.Body))
        | _ -> Ok None)

/// Is `e` a `<$>` stage, bare or under `|> compute`?
and isStageForm (e: TypedExpr) : bool =
    match e.Kind with
    | TExprFunctorMap _ -> true
    | TExprCompute inner -> isStageForm inner
    | _ -> false

/// A block's `let f = <a function, a tuple, or a value that holds a function>` while the unit walk is under
/// that let: a stage names its function (`f <$> c`), and the walk runs at the
/// enclosing kernel's application, where the block's own names are not in scope.
and nameStageLet (env: TypeEnv) (name: string) (varId: IRId) (value: TypedExpr) : TypeEnv =
    match value.Kind with
    | TExprLambda _ | TExprCompose (OpCompose, _, _) | TExprTuple _ ->
        bindVarFull name varId value.Type None ReadOnly (Some value) env
    | _ when holdsFunction env value.Type || (match value.Kind with TExprVar (_, v, _) -> env.ParamFunctions.ContainsKey v | _ -> false) ->
        bindVarFull name varId value.Type None ReadOnly (Some value) env
    | _ -> env

/// The function a stage names, through its lets, each matched on the variable
/// and not on the name alone: the walk may run in another scope than the one the
/// stage was written in. A name out of reach is returned as it is.
and stageFunction (env: TypeEnv) (stage: TypedExpr) : TypedExpr =
    let rec chase (fuel: int) (e: TypedExpr) =
        match e.Kind with
        | TExprVar (name, vid, _) when fuel > 0 ->
            (match lookupVar name env with
             | Some { VarId = v; TypedValue = Some value } when v = vid -> chase (fuel - 1) value
             | _ -> e)
        | _ -> e
    chase 64 stage

/// The names a `let` takes a tuple apart into (`let (p, q) = (x * x, t)`), each with
/// the unit of the member it names; none where the tuple's text is out of reach, or a
/// type is written.
and destructuredUnits (env: TypeEnv) (bound: Map<IRId, UnitSig option>) (b: TypedBinding) : TypeResult<(IRId * UnitSig option) list> =
    match b.Destructure with
    | DSTupleAt paths when paths.Length = b.SubBindings.Length && (not b.Ascribed || env.Shared.SpelledTypes.ContainsKey b.VarId) ->
        let rec along (tree: UnitTree) (path: int list) =
            match tree, path with
            | UnitLeaf u, [] -> Some u
            | UnitNode parts, k :: rest -> List.tryItem k parts |> Option.bind (fun part -> along part rest)
            | _ -> None
        tupleUnits env bound b.Value |> Result.map (function
            | Some tree ->
                let tree = if b.Ascribed then orWritten env b.Type (Some tree) else tree
                List.zip b.SubBindings paths |> List.choose (fun ((_, id, _), path) ->
                    match along tree path with
                    | Some u -> Some (id, u)
                    | None -> if env.ConvertsNothing then Some (id, Some unitOpen) else None)
            | None -> if env.ConvertsNothing then unknownNames env b else [])
    | DSPositional when b.SubBindings.IsEmpty -> Ok []
    | _ -> Ok (if env.ConvertsNothing && not b.Ascribed then unknownNames env b else [])

/// The names a `let` takes a value apart into, where nothing says their units.
and unknownNames (env: TypeEnv) (b: TypedBinding) : (IRId * UnitSig option) list =
    b.SubBindings |> List.choose (fun (_, id, t) -> if (carriedUnits env t).IsSome then None else Some (id, Some unitOpen))

/// `bound`, and the units of the names the patterns of a `match` bind: the scrutinee's own, or those of the members a
/// tuple pattern takes apart. The arms bind different names, so all are known at once.
and patternUnits (env: TypeEnv) (bound: Map<IRId, UnitSig option>) (scrutinee: TypedExpr) (cases: TypedMatchCase list) : Map<IRId, UnitSig option> =
    let bindings = cases |> List.collect (fun c -> c.Pattern.Bindings)
    if Map.isEmpty env.Units || bindings.IsEmpty then bound
    else
        for c in cases do noteTakenApart env scrutinee c.Pattern
        let tree =
            if (memberTypes env scrutinee.Type).IsSome || scrutinee.Kind.IsTExprTuple then tupleUnits env bound scrutinee |> Result.defaultValue None
            else kernelBodyUnits env bound scrutinee |> Result.toOption |> Option.map UnitLeaf
        let rec reached (tree: UnitTree) (p: TypedPattern) : (IRId * UnitSig option) list =
            match p.Kind, tree with
            | TPatVar (_, id), UnitLeaf u -> [ (id, u) ]
            | TPatTuple parts, UnitNode trees when parts.Length = trees.Length -> List.map2 reached trees parts |> List.concat
            | TPatGuarded (inner, _), _ -> reached tree inner
            | _ -> []
        // (a member without a unit of a tuple this call was handed is a number without one: left out, its name would have the
        // unit its type is open to. In a tuple written here it may only be a cell nothing is known of yet, `match (a(0), c)`.)
        let handed =
            match scrutinee.Kind with
            | TExprVar (_, vid, _) -> env.TupleUnits.ContainsKey vid && not (env.Shared.BinderValues.ContainsKey vid)
            | _ -> false
        let rec named (tree: UnitTree) (p: TypedPattern) : (IRId * UnitSig option) list =
            match p.Kind, tree with
            | TPatVar (_, id), UnitLeaf (Some u) -> [ (id, Some u) ]
            | TPatTuple _, UnitNode _ -> reached tree p |> List.filter (fun (_, u) -> u.IsSome || handed)
            | TPatGuarded (inner, _), _ -> named tree inner
            | _ -> []
        if env.ConvertsNothing then
            // (a name the units of the scrutinee do not reach is not known)
            let tree =
                match tupleUnits env bound scrutinee with
                | Ok (Some tree) -> Some tree
                | _ -> tree
            let known = match tree with Some tree -> cases |> List.collect (fun c -> reached tree c.Pattern) | None -> []
            bindings |> List.fold (fun m (_, id, t) ->
                match List.tryFind (fst >> (=) id) known with
                | Some (_, u) -> Map.add id u m
                | None -> if (carriedUnits env t).IsSome then m else Map.add id (Some unitOpen) m) bound
        else
        match tree with
        | Some tree -> cases |> List.collect (fun c -> named tree c.Pattern) |> List.fold (fun m (id, u) -> Map.add id u m) bound
        | None -> bound

/// The member of `value` at `path`, as an expression.
and memberAt (env: TypeEnv) (value: TypedExpr) (path: int list) : TypedExpr =
    path |> List.fold (fun (v: TypedExpr) k ->
        let t = match memberTypes env v.Type with Some ts when k < ts.Length -> ts[k] | _ -> v.Type
        mkTypedSpan (TExprTupleIndex (v, mkTypedSpan (TExprLit (LitInt (int64 k))) (IRTScalar ETInt64) v.Span)) t v.Span) value

/// Which value, or which member of it, each name of a pattern is (SharedTables.TakenApart).
and noteTakenApart (env: TypeEnv) (value: TypedExpr) (pattern: TypedPattern) : unit =
    match pattern.Kind with
    | TPatTuple parts when (memberTypes env value.Type |> Option.exists (fun ts -> ts.Length = parts.Length)) ->
        parts |> List.iteri (fun k part -> noteTakenApart env (memberAt env value [ k ]) part)
    | TPatGuarded (inner, _) -> noteTakenApart env value inner
    | _ -> for _, id, _ in pattern.Bindings do env.Shared.TakenApart[id] <- value

/// The member `k` of a tuple value, through its lets.
and tupleMember (env: TypeEnv) (value: TypedExpr) (k: int64) : TypedExpr option =
    match (stageFunction env value).Kind with
    | TExprTuple parts when k >= 0L && k < int64 parts.Length -> Some parts[int k]
    | _ -> None

/// The unit of the cells the stage `tF` yields over cells of the unit `cell`
/// (None: the one its parameter's type carries), computed from its BODY as a
/// map kernel's is (kernelBodyUnits): Some u is what
/// the walk computed (u = None, no claim, is a bare number, as for the kernel);
/// None, the stage is a declared function of concrete types, whose signature
/// carries its unit. The parts of a composition `f >> g` are walked in order,
/// g's parameter at the unit f's cells have. An operation the units forbid is
/// the map's error. `bound` holds what the walk knows of the names around it.
and stageBodyUnits (env: TypeEnv) (bound: Map<IRId, UnitSig option>) (cell: UnitSig option option) (tF: TypedExpr) : TypeResult<UnitSig option option> =
    let resolved = stageFunction env tF
    match resolved.Kind with
    | TExprLambda { Params = [ p ]; Body = body } ->
        let bound = match cell with Some u -> Map.add p.VarId u bound | None -> bound
        kernelBodyUnits env bound body |> Result.map Some
    | TExprCompose (OpCompose, f, g) ->
        stageBodyUnits env bound cell f |> Result.bind (fun first ->
            let handed =
                match first, env.Shared.Subst.Resolve f.Type with
                | Some u, _ -> u
                | None, FuncElem (_, r) -> IR.getUnits (env.Shared.Subst.Resolve r)
                | None, _ -> None
            stageBodyUnits env bound (handed |> Option.map Some) g)
    | _ -> Ok None

/// The stage twin of nestedApplyElemUnits (gap G672): `tF <$> tC` inside a
/// kernel body, its cells' unit recomputed and its body walked at it. `ty` is
/// the stage's own type, read for a declared function.
and nestedStageElemUnits (env: TypeEnv) (bound: Map<IRId, UnitSig option>) (tF: TypedExpr) (tC: TypedExpr) (ty: IRType) : TypeResult<UnitSig option> =
    nestedOperandElemUnits env bound tC |> Result.bind (fun cell ->
        stageBodyUnits env bound (Some cell) tF |> Result.map (fun walked ->
            match walked with
            | Some u -> u
            | None ->
                match env.Shared.Subst.Resolve ty with
                | ArrayElem at -> IR.getUnits (env.Shared.Subst.Resolve at.ElemType)
                | r -> IR.getUnits r))

/// `rExpr` is the right operand's typed expr, carried only so the `^` unit
/// rule can read its exponent VALUE (see unitRulesForCaret); every other op
/// ignores it, and `None` is a safe caller default everywhere except a `^`
/// over a dimensioned base, which then rejects rather than guessing.
and inferArithType (builder: IRBuilder) mode op leftTy rightTy (rExpr: TypedExpr option) : TypeResult<IRType> =
    // Result type for an OUTER (bracketed) op over two arrays, shared by
    // `boolResultTy` and `bareResult`. Careful NOT to spell this as
    // `mkArrayLike { arrL with ... }`, which would smuggle three of the LEFT
    // OPERAND's properties onto a value that is not the left operand:
    //   - Identity: `None`, matching `deduceOutputType` -- an outer product
    //     is a fresh array with no source-level name, so wearing arrL's
    //     would make two different arrays indistinguishable.
    //   - IsVirtual: `false` -- an outer product is materialized
    //     (`genObjectForApplication` allocates and fills it), so inheriting
    //     `true` would describe real storage as virtual.
    //   - Index-type Ids: refreshed, not copied -- otherwise an axis of the
    //     product and an axis of an operand compare equal by id (consumers:
    //     IR's compound/mask prefix check, Lowering's dim-name lookup).
    // The refresh does NOT remap intra-record back-references (DepIdx inner
    // extent formulas, `Dependencies`); safe since this emitter only handles
    // rank-1 plain-dense operands, so ragged/dependent operands can't reach it.
    let mkOuterResult (arrL: IRArrayType) (arrR: IRArrayType) (elemTy: IRType) : IRType =
        mkArrayLike
            { arrL with
                ElemType = elemTy
                IndexTypes =
                    (arrL.IndexTypes @ arrR.IndexTypes)
                    |> List.map (fun ix -> { ix with Id = builder.FreshId() })
                IsVirtual = false
                Identity = None }
    // Boolean/comparison ops over ARRAYS lift to a Bool-ELEMENT array; only
    // the SHAPE rule differs per mode. Lowering already synthesizes the
    // object_for with a Bool kernel, so only the RESULT TYPE needs to become
    // the array here. Outer mode is the CROSS product of the operands'
    // index spaces (`A [<] B` with |A|=5, |B|=3 is a 5x3 Bool array, matching
    // codegen's deduceOutputType). Without this arm it falls through to the
    // scalar `IRTScalar ETBool` arm -- a silent miscompile: the loop nest and
    // Array<bool,2> allocation are emitted correctly, but the IR type says
    // "scalar Bool", so genPrintStatements takes the scalar `cout << x` path
    // and Array's implicit pointer-promotion operator prints an ADDRESS,
    // with nothing downstream seeing the real values. Array<->scalar
    // broadcast in Outer mode has no cross axis, so it still degrades to the
    // scalar Bool arm. A FUNCTION not a value: mints fresh index ids only
    // when reached, so an eagerly-bound `let` wouldn't burn ids on every
    // arithmetic binop that never calls it.
    let boolResultTy () =
        match mode, IR.stripUnits leftTy, IR.stripUnits rightTy with
        | Elementwise, ArrayElem arrL, ArrayElem _ ->
            mkArrayLike { arrL with ElemType = IRTScalar ETBool }
        | Elementwise, ArrayElem arrL, _ ->
            // array <op> scalar broadcast (`A > 2.0`): result shape follows the array
            mkArrayLike { arrL with ElemType = IRTScalar ETBool }
        | Elementwise, _, ArrayElem arrR ->
            // scalar <op> array broadcast (`2.0 < A`): result shape follows the array
            mkArrayLike { arrR with ElemType = IRTScalar ETBool }
        | Outer, ArrayElem arrL, ArrayElem arrR ->
            // Outer (bracketed) comparison / logical over two arrays: index
            // spaces concatenate (left axes then right axes), elements are Bool.
            // Mirrors the arithmetic Outer rule in `bareResult` below, which
            // keeps the left operand's ElemType instead.
            mkOuterResult arrL arrR (IRTScalar ETBool)
        | _ -> IRTScalar ETBool
    // Comparison over TUPLE operands. `std::tuple` supplies `==`/`!=`
    // (element-wise) and the ordered operators (lexicographic) for free, which
    // is what codegen emits and what the interpreter's tuple arm mirrors --
    // but only for components C++ compares the way Blade means them. Three
    // shapes are refused here, in the front end, rather than reaching g++ or
    // silently answering wrong:
    //
    //   - WIDTH disagreement. `(2, 3) == (2, 3, 4)` has no `operator==` at all
    //     and dies as a page of <tuple> template instantiation errors.
    //   - A tuple against a NON-tuple, for the same reason.
    //   - An ARRAY component. `Array` promotes to its data pointer, so
    //     `(x, 1) == (y, 1)` compares ADDRESSES: two structurally equal arrays
    //     answer `false` and the same array twice answers `true`. Comparing
    //     arrays at TOP level is elementwise and yields an ARRAY of Bool (see
    //     `boolResultTy`), and there is no scalar Bool for a tuple slot to
    //     hold -- so the component is refused rather than given a third meaning.
    //
    // Units are checked per COMPONENT, because `IR.getUnits` reads the top of
    // a type and a tuple carries none there: without this walk a `Float64<mps>`
    // slot compared against a `Float64<meters>` slot passed unremarked.
    // An unresolved operand makes no claim and is left to the ordinary
    // machinery, exactly as the scalar path leaves it.
    let rec peelAnnotations t =
        match t with
        | IRTUnitAnnotated (inner, _) -> peelAnnotations inner
        | _ -> t
    let isTupleTy t = (peelAnnotations t).IsIRTTuple
    let rec tupleCompareCheck (l: IRType) (r: IRType) : TypeResult<unit> =
        match peelAnnotations l, peelAnnotations r with
        | IRTInfer _, _ | _, IRTInfer _ -> Ok ()
        | IRTTuple ls, IRTTuple rs when ls.Length = rs.Length ->
            List.zip ls rs
            |> List.fold (fun acc (a, b) -> acc |> Result.bind (fun () -> tupleCompareCheck a b)) (Ok ())
        | IRTTuple _, _ | _, IRTTuple _ -> Error (TypeMismatch (l, r))
        | ArrayElem _, _ | _, ArrayElem _ ->
            Error (TypeMismatchErr "comparison of tuples whose components are arrays: an Array component \
compares as its data POINTER, not element-wise, so two structurally equal arrays would answer \
`false`. Compare the array components directly (`x == y` is elementwise and yields an array of \
Bool) and combine the results, or compare tuples of scalars.")
        | _ ->
            unitRulesForOp op (IR.getUnits l) (IR.getUnits r) |> Result.bind (fun _ ->
                match IR.getUnits l, IR.getUnits r with
                | Some a, Some b -> requireSameScale "a comparison of tuples" a b
                | _ -> Ok ())
    match op with
    | OpEq | OpNeq | OpLt | OpLe | OpGt | OpGe ->
        // Comparisons require compatible units (unitRulesForOp errors on
        // mismatch; the result carries no annotation). An OUTER comparison
        // compares ELEMENTS, whose units live on the element type (`getUnits`
        // of an array type is always None, so `a [<] b` over meters and
        // seconds was never judged).
        let lU, rU =
            match mode, IR.stripUnits leftTy, IR.stripUnits rightTy with
            | Outer, ArrayElem al, ArrayElem ar -> IR.getUnits al.ElemType, IR.getUnits ar.ElemType
            | _ -> IR.getUnits leftTy, IR.getUnits rightTy
        (if isTupleTy leftTy || isTupleTy rightTy then tupleCompareCheck leftTy rightTy else Ok ())
        |> Result.bind (fun () ->
            unitRulesForOp op lU rU
            |> Result.map (fun _ -> boolResultTy ()))
    | OpAnd | OpOr -> Ok (boolResultTy ())
    | _ ->
        // Extract unit annotations if present
        let lUnits = IR.getUnits leftTy
        let rUnits = IR.getUnits rightTy
        // A WILDCARD-tagged operand (`Base<_>`) declined to name its space, so
        // there is no label to keep: strip it here and the operand promotes,
        // unit-checks and shapes like its bare inner type everywhere
        // downstream (a plain integer, not a position of any index type).
        let stripAnyTag t =
            match t with
            | IRTIdxTagged (inner, IRefAny) -> inner
            | _ -> t
        let lTagged = IR.stripUnits leftTy |> stripAnyTag
        let rTagged = IR.stripUnits rightTy |> stripAnyTag
        // ARITHMETIC ON AN INDEX VALUE IS A POSITION (formalism 3.10, the
        // owner's decision on G289): an index value is an integer that
        // carries its index type as a unit, so the operator computes on the
        // integer and the result is a POSITION -- never a proven index value
        // (the subscript guard trusts no type, Zonk's closed proven list).
        // The result keeps the LEFT operand's type: `i + 1` is a position of
        // `i`'s index type and `1 - i` a plain integer -- exactly what the
        // unannotated kernel parameter has always given (the node takes the
        // left operand's variable), so an annotation never changes the
        // verdict. Two index values of different types combine the same way
        // (`i - j` keeps `i`'s type), as the unannotated form does. Beside a
        // non-integer (a float, a Bool) the value stays an integer and is
        // refused like any integer would be (the mixing rule, BL3020, fires
        // first in inferBinOp; IndexTypeArithForbidden is the backstop here).
        let unTag (t: IRType) =
            match t with
            | IRTIdxTagged (inner, (IRefNamed _ | IRefAnon _)) -> IR.stripUnits inner
            | _ -> t
        let lBare = unTag lTagged
        let rBare = unTag rTagged
        let isIndexType (t: IRType) = t.IsIRTIdxTagged
        let isIntegerScalar (t: IRType) =
            match t with
            | IRTScalar (ETInt32 | ETInt64 | ETNat32 | ETNat64) -> true
            | _ -> false
        let indexTypeName t =
            match t with
            | IRTIdxTagged (_, IRefNamed n) -> n
            | IRTIdxTagged (_, IRefAnon _) -> "<anonymous Idx>"
            | _ -> "?"
        // The non-integer partner the backstop refuses: a resolved scalar
        // that is not an integer (an open variable is judged once decided).
        let nonIntegerPartner (t: IRType) =
            match t with
            | IRTScalar et -> not (isIntegerScalar (IRTScalar et))
            | ArrayElem arr ->
                (match IR.stripUnits arr.ElemType |> unTag with
                 | IRTScalar et -> not (isIntegerScalar (IRTScalar et))
                 | _ -> false)
            | _ -> false
        let indexArithErr =
            match lTagged, rTagged with
            | l, _ when isIndexType l && nonIntegerPartner rBare -> Some (IndexTypeArithForbidden (indexTypeName l))
            | _, r when isIndexType r && nonIntegerPartner lBare -> Some (IndexTypeArithForbidden (indexTypeName r))
            | _ -> None
        // The position's type: the left operand's index type when the
        // integer result is a scalar (an array result -- `i + xs` -- is the
        // array's, its elements typed by the array rule).
        let asPosition (result: IRType) =
            match lTagged with
            | IRTIdxTagged _ when isIntegerScalar result -> lTagged
            | _ -> result
        match indexArithErr with
        | Some err -> Error err
        | None ->
        // Dist operands: checker-level operator dispatch (per-order cumulant
        // combination -- + adds, - flips odd orders, scalar * is c^k
        // multilinearity, all independence-gated) is still incomplete.
        // Until it lands, module-level dist operators still go
        // through the elaboration rewrites (which never reach here); any
        // OTHER position -- notably operators on Dist-typed function
        // parameters -- must error with steering rather than fall through
        // to scalar promotion and silently type nonsense.
        match lBare, rBare with
        | IRTDist _, _ | _, IRTDist _ ->
            Error (NotYetSupportedErr "operators on Dist values are not yet typed in this position (checker-level dist operator dispatch is in progress): combine dists where they are constructed (module-level d1 + d2, d1 - d2, c * d), or project a component with cumulant(d, k)")
        | _ ->
        // (Both-array Elementwise ops never reach here anymore: inferBinOp
        // re-synthesizes them as the zip co-iteration pipeline, which
        // handles packed and multi-rank storage the plain lowering could
        // not.)
        // Element-type promotion for array<->scalar broadcast: same rule as
        // the scalar-scalar cases below.
        let promoteElem (elemTy: IRType) (scalarTy: IRType) =
            match IR.stripUnits elemTy, IR.stripUnits scalarTy with
            // Complex mixed with real (or mixed-width complex) widens to the
            // appropriate complex type -- otherwise the element type would fall
            // back to the real side and the array would be typed real.
            | IRTScalar le, IRTScalar re
                when (match IR.promoteElemType le re with Some (ETComplex64 | ETComplex128) -> true | _ -> false) ->
                IRTScalar (IR.promoteElemType le re |> Option.get)
            | _ ->
                match elemTy, scalarTy with
                | IRTScalar ETFloat64, _ | _, IRTScalar ETFloat64 -> IRTScalar ETFloat64
                | IRTScalar ETFloat32, _ | _, IRTScalar ETFloat32 -> IRTScalar ETFloat32
                | _ -> elemTy
        // An OUTER product over two arrays combines ELEMENTS, so its unit rule
        // runs on the element signatures (the same rule gram / the zip arm
        // use, magnitude guard included) and the result's ELEMENT carries the
        // outcome: `a [*] b` over meters and seconds is meter*seconds, and
        // `a [+] b` over them is refused. Reading `getUnits` off the ARRAY
        // types (always None) accepted the sum and typed the product meters.
        let outerElemUnits =
            match mode, lBare, rBare with
            | Outer, ArrayElem arrL, ArrayElem arrR ->
                Some (unitRulesForArrayOp "the elements of an outer product" op
                        (IR.getUnits arrL.ElemType) (IR.getUnits arrR.ElemType) rExpr)
            | _ -> None
        match outerElemUnits with
        | Some (Error e) -> Error e
        | _ ->
        let bareResult =
            match mode with
            | Outer ->
                match lBare, rBare with
                | ArrayElem arrL, ArrayElem arrR ->
                    // Element type stays the LEFT operand's PRIMITIVE (the
                    // arithmetic-Outer convention, matched by lowering's
                    // kernelRetType = IRTScalar elemTypeL), wearing the
                    // element unit the rule above derived; everything else
                    // about the result is synthesized fresh -- see mkOuterResult.
                    let elem =
                        match outerElemUnits with
                        | Some (Ok (Some u)) -> IRTUnitAnnotated (IR.stripUnits arrL.ElemType, u)
                        | _ -> IR.stripUnits arrL.ElemType
                    mkOuterResult arrL arrR elem
                | _ -> lBare
            | Elementwise ->
                match lBare, rBare with
                // Array <op> scalar / scalar <op> array broadcast (`A + a`,
                // `2.0 / A`): the result follows the array's shape; the
                // ELEMENT type follows scalar promotion against the other
                // operand. Without this arm these fall into the scalar
                // rules below and type the whole result as a scalar (or
                // the bare left type), which codegen then emits as pointer
                // arithmetic on the Array wrapper. Lowering's broadcast
                // kernel path (lowerTypedBinOp) is the value-side pair of
                // this rule.
                | ArrayElem arrL, (IRTScalar _ as s) ->
                    mkArrayLike { arrL with ElemType = promoteElem arrL.ElemType s }
                | (IRTScalar _ as s), ArrayElem arrR ->
                    mkArrayLike { arrR with ElemType = promoteElem arrR.ElemType s }
                // UNRESOLVED operand beside a concrete array. An unannotated
                // kernel parameter is an inference var while its body is typed
                // -- it only unifies with the iterated element type later, in
                // buildApplyInfo -- so `w * xs` inside `ws <@> lambda(w) -> ...`
                // arrives here with `w` unresolved. BOTH readings of the var
                // agree on the SHAPE: if it resolves to a scalar this is a
                // broadcast over `xs`, and if it resolves to a row it is a zip
                // against `xs`; either way the result is an array shaped like
                // the concrete operand. Only the ELEMENT type is unknowable
                // now, so it stays the array's (the complex re-stamp in
                // buildApplyInfo is what upgrades a kernel result whose param
                // later resolves complex).
                //
                // The array-on-the-LEFT spelling (`xs * w`) has always answered
                // this way, by falling through to `lBare`; without the mirror,
                // `w * xs` answered with the VAR, and the difference was pure
                // operand order. Downstream that read as a scalar: the enclosing
                // `exp <@> (w * xs)` saw a non-array operand, mapped it as a
                // scalar, and a later `prodsum(xs, e)` refused an `e` that
                // should have been an array -- reported against the `<@>` site,
                // far from the multiplication that decided it.
                //
                // A caret (`T^k`, k >= 1) operand never reaches here as a var:
                // `materializeCaretOperand` above shapes it against the concrete
                // partner first, so this arm sees only genuinely unconstrained
                // vars. Elementwise only -- Outer keeps its own left-operand
                // convention.
                | IRTInfer _, ArrayElem _ -> rBare
                // Scalar complex promotion (mixed real/complex or mixed-width
                // complex): must precede the float rules so complex wins.
                | IRTScalar le, IRTScalar re
                    when (match IR.promoteElemType le re with Some (ETComplex64 | ETComplex128) -> true | _ -> false) ->
                    IRTScalar (IR.promoteElemType le re |> Option.get)
                | IRTScalar ETFloat64, _ | _, IRTScalar ETFloat64 -> IRTScalar ETFloat64
                | IRTScalar ETFloat32, _ | _, IRTScalar ETFloat32 -> IRTScalar ETFloat32
                | _ -> lBare
        // Apply unit rules based on operation (shared with the array
        // kernel-synthesis paths in inferBinOp)
        let bareResult = asPosition bareResult
        unitRulesForOpWith op lUnits rUnits rExpr |> Result.map (function
            | Some u -> IRTUnitAnnotated (bareResult, u)
            | None -> bareResult)

/// Resolve a TypedExpr through variable bindings to find the underlying
/// method_for / object_for / lambda.
and resolveTypedExpr (env: TypeEnv) (texpr: TypedExpr) : TypedExpr =
    match texpr.Kind with
    | TExprVar (name, id, _) ->
        // (the binding itself: an inner one of the same name is another value, gap G1447)
        match lookupVar name env with
        | Some info when info.VarId = id -> info.TypedValue |> Option.defaultValue texpr
        | _ -> texpr
    | _ -> texpr

/// `resolveTypedExpr` to a FIXPOINT. The one-hop version is why `let P = (A,B)`
/// and `let Q = P` are different programs today (docs/plan-tuples-vs-arg-packs.md
/// 3.1, M1: `K <@> P` splats, `K <@> Q` does not, and the second miscompiles).
/// Substitution has to hold, so alias depth may not be observable. Fuelled
/// rather than cycle-tracked: a binding chain is acyclic by construction (a
/// `let` cannot mention itself), and the fuel is the cheap backstop if some
/// future binder form breaks that.
and resolveTypedExprDeep (env: TypeEnv) (texpr: TypedExpr) : TypedExpr =
    let rec chase (fuel: int) (e: TypedExpr) =
        if fuel <= 0 then e
        else
            match e.Kind with
            | TExprVar _ ->
                let r = resolveTypedExpr env e
                if System.Object.ReferenceEquals(r, e) then e else chase (fuel - 1) r
            | _ -> e
    chase 64 texpr


/// The members of a `zip`, by its typed form: the node itself, or the map of
/// tuples a zip of arrays is as a value (TypeCheckInfer.inferZip), known by the
/// parameters of its kernel, which the compiler names.
[<return: Struct>]
let (|ZipMembers|_|) (env: TypeEnv) (e: TypedExpr) : TypedExpr list voption =
    match e.Kind with
    | TExprZip members -> ValueSome members
    | TExprApply { Kernel = { Kind = TExprLambda { Params = first :: _ } }; Loop = { Kind = TExprMethodFor loop } }
        when first.Name.StartsWith zipMemberPrefix && env.Shared.Builder.IsCompilerName first.Name -> ValueSome loop.Arrays
    | _ -> ValueNone

/// ...by an expression that is one or names one, through any aliases.
[<return: Struct>]
let (|ZipOf|_|) (env: TypeEnv) (e: TypedExpr) : TypedExpr list voption =
    match resolveTypedExprDeep env e with
    | ZipMembers env members -> ValueSome members
    | _ -> ValueNone

let namesZip (env: TypeEnv) (e: TypedExpr) : bool = (|ZipOf|_|) env e |> ValueOption.isSome

/// A RANGE WHERE A VALUE IS KEPT (G1150, formalism 7.3): an arm of an `if` or a
/// `match`, or a value whose declared type is an array. A range of one plain axis is
/// the array of its positions there, so it is computed where it stands and its type
/// is the stored one: `lo..hi` holds integers, `range<I>` positions of I. `declared`,
/// a type the value is about to be held to, may drop the axis's name from the
/// positions, as an annotation does for one position (G289). A range with no stored
/// form -- over several axes, reversed, a window, a packed or masked axis -- is
/// refused. Any other value is returned as it is.
let storeRange (env: TypeEnv) (where: unit -> string) (declared: IRType option) (value: TypedExpr) : TypeResult<TypedExpr> =
    match env.Shared.Subst.Resolve value.Type with
    | ArrayElem at when at.IsVirtual && not at.IndexTypes.IsEmpty ->
        let isWindow (ix: IRIndexType) = match ix.Tag with Some t -> t.StartsWith haloWinTagPrefix | None -> false
        let refuse what =
            if value.Span.StartLine > 0 then setCurrentExprSpan value.Span
            Error (RangeKeptVirtual (where (), what))
        match at.IndexTypes with
        | _ when (resolveTypedExprDeep env value).Kind.IsTExprReverse -> refuse "a reversed range"
        | [ ix ] when isWindow ix -> refuse "a range of windows"
        | [ ix ] when isPlainDenseIx ix ->
            let cell =
                match declared |> Option.map (env.Shared.Subst.Resolve >> IR.stripUnits) with
                | Some (ArrayElem d) when (match IR.stripUnits (env.Shared.Subst.Resolve d.ElemType) with IRTScalar _ -> true | _ -> false) -> IRTScalar ETInt64
                | _ -> iterationComponentTypes env ix |> List.tryExactlyOne |> Option.defaultValue (IRTScalar ETInt64)
            let ty = mkArrayLike { at with IsVirtual = false; ElemType = cell; Identity = None }
            // (a block hands out its last value: that one is computed)
            let rec stored (e: TypedExpr) =
                match e.Kind with
                | TExprCompute _ -> { e with Type = ty }
                | TExprBlock (stmts, Some final) -> { e with Kind = TExprBlock (stmts, Some (stored final)); Type = ty }
                | _ -> mkTypedSpan (TExprCompute e) ty e.Span
            Ok (stored value)
        | [ ix ] -> refuse $"a range over {ppIndexType ix}"
        | _ -> refuse "a range over more than one axis"
    | _ -> Ok value

/// `c1 @>> c2` COMPOSES TWO APPLICATIONS OF ONE METHOD LOOP, `(L <@> f) @>> (L <@> g)` (formalism 10.3, decision
/// G336): L is walked once, f then g per cell. The refusal, and where, when an operand is something else -- a guard, a
/// choice, a computed value -- or when the two walk different loops: every lane then used the right side's kernel and
/// ignored its loop.
/// An application is written in either orientation, may carry `<$>` stages (part of its kernel), be a `>>@` pipeline
/// or a composition of this kind, and may be named. Two loops are one when they walk the same operands in the same
/// way: the same names through aliases, the same ranges, or one loop object used twice.
let composedLoopError (env: TypeEnv) (left: TypedExpr, right: TypedExpr) : (Span * TypeError) option =
    let rec application (e: TypedExpr) : TypedApplyInfo option =
        match (resolveTypedExprDeep env e).Kind with
        | TExprApply info -> Some info
        | TExprFunctorMap (_, c) -> application c
        | TExprCompose (OpComposeMeth, l, _) -> application l
        | _ -> None
    let rec sameOperand (a: TypedExpr) (b: TypedExpr) =
        let a, b = resolveTypedExprDeep env a, resolveTypedExprDeep env b
        System.Object.ReferenceEquals (a, b)
        || (match a.Kind, b.Kind with
            | TExprVar (_, x, _), TExprVar (_, y, _) -> x = y
            | TExprLit x, TExprLit y -> x = y
            | TExprDotDot (lo, hi), TExprDotDot (lo', hi') -> sameOperand lo lo' && sameOperand hi hi'
            | TExprRange xs, TExprRange ys -> indexShapesAgree xs ys
            | TExprReverse x, TExprReverse y -> indexRecordsAgree x y
            | _ -> false)
    let what (e: TypedExpr) =
        match (resolveTypedExprDeep env e).Kind with
        | TExprGuard _ -> "a guard"
        | TExprChoice _ -> "a choice (`<|>`)"
        | TExprFallback _ -> "a fallback (`<|:>`)"
        | TExprCompute _ -> "a computed value"
        | TExprParallel _ | TExprFusion _ -> "a join of computations"
        | TExprMethodFor _ | TExprObjectFor _ -> "a loop that is applied to no kernel"
        | _ -> "a value that is no loop application"
    match application left, application right with
    | None, _ -> Some (left.Span, ComposeMethLoops $"the left side is {what left}")
    | _, None -> Some (right.Span, ComposeMethLoops $"the right side is {what right}")
    | Some l, Some r ->
        if l.Arrays.Length = r.Arrays.Length && List.forall2 sameOperand l.Arrays r.Arrays
           && l.SharedIndexTypes.IsEmpty = r.SharedIndexTypes.IsEmpty then None
        else Some (right.Span, ComposeMethLoops "the two sides walk different loops")

/// The `where` clause of a `static struct` with its unsigned fields, and the unsigned run-time
/// variables it names, read as signed Int64 (formalism 2.4, decision G827): `Int64(a)`. A field handed
/// as it is to a function parameter declared with the field's own type keeps it: the value is the
/// same. `onRead` hears of every 64-bit name read so.
let signedReads (env: TypeEnv) (fieldTypes: (string * IRType) list) (onRead: string -> unit) (clause: Expr) : Expr =
    let typeOf (t: IRType) = IR.stripUnits (env.Shared.Subst.Resolve t)
    let unsigned (t: IRType) = match typeOf t with IRTScalar (ETNat32 | ETNat64) as t -> Some t | _ -> None
    let fields = Map.ofList fieldTypes
    let unsignedName (n: string) =
        match Map.tryFind n fields with
        | Some t -> unsigned t
        | None -> lookupVar n env |> Option.bind (fun info -> unsigned info.Type)
    let parameterTypes (callee: string) =
        match lookupVar callee env with
        | Some info -> (match typeOf info.Type with FuncElem (ps, _) -> List.map typeOf ps | _ -> [])
        | None -> []
    let rec go (e: Expr) =
        match e.Kind with
        | ExprKind.ExprVar n ->
            (match unsignedName n with
             | Some t ->
                 if t = IRTScalar ETNat64 then onRead n
                 inheritSpan e (ExprKind.ExprApp (inheritSpan e (ExprKind.ExprVar (castNameOf ETInt64)), [ e ]))
             | None -> e)
        // (a static read so already, or a cast the program wrote)
        | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar cast }, [ { Kind = ExprKind.ExprVar _ } ]) when cast = castNameOf ETInt64 -> e
        | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar callee } as head, args) when not (fields.ContainsKey callee) ->
            let parameters = parameterTypes callee
            let argument i (a: Expr) =
                match a.Kind with
                | ExprKind.ExprVar n when (unsignedName n).IsSome && List.tryItem i parameters = unsignedName n -> a
                | _ -> go a
            inheritSpan e (ExprKind.ExprApp (head, List.mapi argument args))
        | ExprKind.ExprApp (f, args) -> inheritSpan e (ExprKind.ExprApp (go f, List.map go args))
        | ExprKind.ExprField (o, f) -> inheritSpan e (ExprKind.ExprField (go o, f))
        | ExprKind.ExprBinOp (m, op, l, r) -> inheritSpan e (ExprKind.ExprBinOp (m, op, go l, go r))
        | ExprKind.ExprUnaryOp (op, x) -> inheritSpan e (ExprKind.ExprUnaryOp (op, go x))
        | ExprKind.ExprIf (c, t, f) -> inheritSpan e (ExprKind.ExprIf (go c, go t, go f))
        | ExprKind.ExprTuple es -> inheritSpan e (ExprKind.ExprTuple (List.map go es))
        | ExprKind.ExprArrayLit es -> inheritSpan e (ExprKind.ExprArrayLit (List.map go es))
        | ExprKind.ExprTyped (x, t) -> inheritSpan e (ExprKind.ExprTyped (go x, t))
        | _ -> e
    go clause

/// `!(n > 9223372036854775807)`, on the unsigned value: the check of a name signedReads reads as
/// Int64 and no declared bound keeps in its range. Among the constraints of a struct it has a
/// message of its own (TypeCheckInfer.structConstraintChecks), and is told by this spelling, which
/// no program has a reason to write.
let int64RangeCheck (at: Expr) (name: string) : Expr =
    let past = ExprKind.ExprBinOp (Elementwise, OpGt, inheritSpan at (ExprKind.ExprVar name), inheritSpan at (ExprKind.ExprLit (LitInt System.Int64.MaxValue)))
    inheritSpan at (ExprKind.ExprUnaryOp (OpNot, inheritSpan at past))
[<return: Struct>]
let (|Int64RangeCheck|_|) (e: Expr) : string voption =
    match e.Kind with
    | ExprKind.ExprUnaryOp (OpNot, { Kind = ExprKind.ExprBinOp (_, OpGt, { Kind = ExprKind.ExprVar name }, { Kind = ExprKind.ExprLit (LitInt System.Int64.MaxValue) }) }) -> ValueSome name
    | _ -> ValueNone

/// The names guardStructValue gives the struct values it checks.
[<Literal>]
let madeStructPrefix = "__made"

/// The name of the cells a static mask keeps (TypeCheckInfer.inferKeptByStaticMask).
[<Literal>]
let keptCellsPrefix = "__kept_cells"

/// The value of a binding that is a struct written in place, without guardStructValue's check:
/// the binding checks it under its own name (true). Any other value was checked where it was made.
/// The cells a static mask keeps are such a value too, with nothing to check.
let unwrapMadeStruct (value: TypedExpr) : TypedExpr * bool =
    match value.Kind with
    | TExprBlock ([ TStmtLet made ], Some { Kind = TExprVar (_, id, _) }) when id = made.VarId && made.Name.StartsWith madeStructPrefix -> made.Value, true
    | TExprBlock ([ TStmtLet made ], Some { Kind = TExprVar (_, id, _) }) when id = made.VarId && made.Name.StartsWith keptCellsPrefix -> made.Value, false
    | _ -> value, false
