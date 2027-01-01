// The type checker's RECURSIVE CORE: the rec-chain from inferExpr through checkExpr -- the block / let / match /
// lambda rules and every infer* rule that recurses back into inferExpr. The chain is OPEN (cleanup round 2, K5):
// a group of its functions may live in another file. A group the chain calls that never calls back sits in a
// file BEFORE this one and is called directly (TypeCheckInferUnits.fs, TypeCheckInferApply.fs); a group that
// calls back takes the chain's entry points as its first argument, the InferEntries record
// (TypeCheckInferEntries.fs) this chain builds once as its value `inferEntries` (TypeCheckInferRecArray.fs,
// TypeCheckInferArrayOps.fs, TypeCheckInferIntrinsics.fs, TypeCheckInferArith.fs, TypeCheckInferReduce.fs); a
// group that only calls the chain sits in a file AFTER it (TypeCheckInferDecl.fs, the declaration checkers).
module Blade.TypeCheckInfer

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
open Blade.TypeCheckInferUnits
open Blade.TypeCheckInferApply
open Blade.TypeCheckInferEntries
open Blade.TypeCheckInferRecArray
open Blade.TypeCheckInferArrayOps
open Blade.TypeCheckInferIntrinsics
open Blade.TypeCheckInferArith
open Blade.TypeCheckInferReduce

/// A CURRIED TREE-READ SPINE: `T(p1)(p2)...(pk)` decomposed into the base
/// variable and its argument groups, defined only when every group has exactly
/// one argument and the base names an array whose SOLE index slot is a tree.
///
/// This is what lets the view-composition rewrite be depth-general instead of
/// two-deep. It matters: a spine the rewrite does not claim folds its inner
/// prefix to a SCALAR and then applies the next group to it, which typechecks
/// (over-applying a scalar is an old, general hole -- `A(0)(0)` on a plain
/// rank-1 array passes `check` too) and dies in g++ with "expression cannot be
/// used as a function". Claiming the whole spine means an over-long path meets
/// TreeRank's own "outside [0,0)" refusal instead.
///
/// Purely syntactic and pre-typing, which is the point: this phase ships no
/// subtree VALUE, so the only way applications can compose is textually.
let rec internal treeViewSpine (env: TypeEnv) (e: Expr) : (Expr * Expr list) option =
    match e.Kind with
    | ExprKind.ExprVar n ->
        (match lookupVar n env with
         | Some vi ->
             (match env.Shared.Subst.Resolve vi.Type with
              | ArrayElem at ->
                  (match at.IndexTypes with
                   | [ ix ] when ix.IxKind = IxKTree -> Some (e, [])
                   | _ -> None)
              | _ -> None)
         | None -> None)
    | ExprKind.ExprApp (h, [a]) ->
        treeViewSpine env h |> Option.map (fun (b, prior) -> (b, prior @ [a]))
    | _ -> None

/// One INTRINSIC SPECIAL FORM (inferExprInner's intrinsicForms table): given the
/// environment, the whole call, its head name and its arguments, the typed call --
/// or ValueNone when the call's shape or the form's guard does not hold (the form
/// declines and dispatch tries the next one).
type internal IntrinsicForm = TypeEnv -> Expr -> string -> Expr list -> TypeResult<TypedExpr> voption

/// Entry for every expression: stamps the ambient expression span, FREEZES it
/// against an error leaving here (TypeEnv.noteErrorSpan: what is checked after
/// the raise can no longer move the report, see TypeEnv.locateError) and
/// back-fills the source span onto the typed node so TypedExpr.Span is live
/// (full-span AST).
/// The width an expected type gives a rand draw: its array element, when that is Float32 or Float64 (a unit seen
/// through). None for any other position, which leaves the draw at its default.
let internal randContextElem (env: TypeEnv) (expected: IRType) : ElemType option =
    match env.Shared.Subst.Resolve expected with
    | ArrayElem a ->
        (match IR.stripUnits (env.Shared.Subst.Resolve a.ElemType) with
         | IRTScalar ((ETFloat32 | ETFloat64) as et) -> Some et
         | _ -> None)
    | _ -> None

/// An expression as a VALUE. The name of a generic declaration standing here is
/// one USE of it, typed at its own copy of the signature (formalism 4.3).
let rec inferExpr (env: TypeEnv) (expr: Expr) : TypeResult<TypedExpr> =
    match inferCallee env expr with
    | Ok ({ Kind = TExprVar _; Type = FuncElem _ } as named) -> Ok (instantiateGenericValueUse env named)
    | r -> r

/// The same, with a generic declaration's name left at the DECLARATION's own
/// type: the head of a call, which instantiates it at its arguments, and the
/// value of an alias (`let g = f`), which is the declaration under a second name.
and inferCallee (env: TypeEnv) (expr: Expr) : TypeResult<TypedExpr> =
    // TAILCALLS-OFF: grows with the depth of nested expressions; guarded by StackGuard.
    StackGuard.check "type checking" expr.Span
    if expr.Span.StartLine > 0 then setCurrentExprSpan expr.Span
    let r = inferExprInner env expr
    (match r with Error e -> noteErrorSpan e | Ok _ -> ())
    match r with
    | Ok te when te.Span.StartLine = 0 && expr.Span.StartLine > 0 ->
        Ok { te with Span = expr.Span }
    | r -> r

/// The chain's entry points for the groups moved out of it (TypeCheckInferEntries.InferEntries): built ONCE, here,
/// as the chain's value, and handed to those groups as their first argument.
and internal inferEntries : InferEntries =
    { CheckExpr = fun env expected expr -> checkExpr env expected expr
      InferExpr = fun env expr -> inferExpr env expr
      InferReduceGeneral = fun env array kernel init axisCountOpt -> inferReduceGeneral env array kernel init axisCountOpt }

and inferExprInner (env: TypeEnv) (expr: Expr) : TypeResult<TypedExpr> =
    match expr.Kind with
    // ---- Literals ----
    // Literals synthesize CONCRETE (their natural scalar). Flexibility (flexing
    // a literal into a generic `T`/`T^k` or a wider width) is introduced
    // BIDIRECTIONALLY in `checkExpr`, only where an expected type demands it --
    // making a literal a bare inference var at synthesis would spray unresolved
    // vars through array/arith/index positions that assume concrete scalars.
    | ExprKind.ExprLit lit ->
        Ok (mkTyped (TExprLit lit) (inferLiteralTypeAt lit expr.Span))
    // (no integer type holds the negation of a literal past Int64's range)
    | ExprKind.ExprUnaryOp (OpNeg, ({ Kind = ExprKind.ExprLit (LitInt n) } as inner)) when WideIntLiterals.isWide inner.Span ->
        Error (ImplicitNumericMix (LiteralDefaults.misfitMessage ETInt64 ("-" + LiteralDefaults.intTextAt n inner.Span)))
    // `-2147483648` is an Int32 (lead ruling R2): the fit test reads the
    // NEGATED value, though the lexer hands the literal over unsigned.
    | ExprKind.ExprUnaryOp (OpNeg, ({ Kind = ExprKind.ExprLit (LitInt 2147483648L) } as inner)) ->
        let tLit = mkTypedSpan (TExprLit (LitInt 2147483648L)) (IRTScalar ETInt32) inner.Span
        Ok (mkTyped (TExprUnaryOp (OpNeg, tLit)) (IRTScalar ETInt32))

    // ---- Wildcard hole ----
    // `_` in expression position. Not a value; carries a fresh hole type so it
    // passes through tuple inference (e.g. a free axis in a compound index
    // B((a, _, c))). The compound-index dispatch reads the wildcard positions;
    // any other context that reaches lowering with a TExprWildcard is an error.
    | ExprKind.ExprWildcard -> Ok (mkTyped TExprWildcard (env.Shared.Subst.Fresh()))

    // ---- Static former marker ----
    // Produced by the parser, eliminated by the Unfold pass before
    // typechecking; reaching here means the pipeline skipped unfolding.
    | ExprKind.ExprStatic _ ->
        Error (InternalErr "internal: static former survived unfolding (the Unfold pass did not run)")

    // ---- Recursive array definitions ----
    // Only legal as the immediate Value of a `let rec` binding; the binding
    // path routes to inferRecArray (which needs the declared type and the
    // bound name for self-reference). Reaching it here means it appeared in
    // ordinary expression position.
    | ExprKind.ExprRecArray def ->
        Error (RecArrayFormErr $"recursive array '{def.Name}': a recursive array definition is only legal as the body of `let rec {def.Name}: ... = match {def.Name} with ...`")

    // ---- Variables ----
    | ExprKind.ExprVar name ->
        inferVarExpr env name

    | ExprKind.ExprQualified names ->
        // Qualified name resolution -- limited for now
        Ok (mkTyped (TExprQualified names) IRTUnit)

    // ---- Binary operations (dispatch to helper) ----
    | ExprKind.ExprBinOp (mode, op, left, right) ->
        inferBinOp env mode op left right

    // ---- Unary operations ----
    | ExprKind.ExprUnaryOp (op, operand) ->
        inferUnaryOp inferEntries env op operand
    // ---- A named argument: `f(x = 1.0)`, which Blade does not have ----
    | NamedArgument env (struct (target, refusal)) ->
        if target.Span.StartLine > 0 then setCurrentExprSpan target.Span
        Error refusal
    | ExprKind.ExprApp ({ Kind = ExprKind.ExprField ({ Kind = ExprKind.ExprVar alias }, "load_compound") }, [varE; maskE])
        when (providerAliasName env alias).IsSome ->
        inferLoadCompound inferEntries env varE maskE alias

    // ---- Provider read: alias.read(view) / view |> alias.read ----
    // Both spellings arrive as this application (the pipe desugars to an
    // application). The result is the operand's type unchanged; the typed
    // node is TExprRead, which lowering's tryPlainRead/tryCompoundRead
    // intercept to record the deferred ProviderReadSpec.
    | ExprKind.ExprApp ({ Kind = ExprKind.ExprField ({ Kind = ExprKind.ExprVar alias }, "read") }, [operand])
        when (providerAliasName env alias).IsSome ->
        inferExpr env operand |> Result.bind (fun tE ->
            Ok (mkTyped (TExprRead tE) tE.Type))

    // ---- Streamed read: alias.stream(view) / view |> alias.stream ----
    // Types exactly like a read (the array type is unchanged) but keeps the
    // generic application shape so lowering records a STREAMED spec: no
    // materialization at the binding; consuming loop nests inline per-fiber
    // store reads at the S/T boundary instead.
    | ExprKind.ExprApp ({ Kind = ExprKind.ExprField ({ Kind = ExprKind.ExprVar alias }, "stream") }, [operand])
        when (providerAliasName env alias).IsSome ->
        inferExpr env operand |> Result.bind (fun tE ->
            match env.Shared.Subst.Resolve tE.Type with
            | ArrayElem _ ->
                let aliasVi = (lookupVar alias env).Value
                let tAlias = mkTyped (TExprVar (alias, aliasVi.VarId, aliasVi.Identity)) aliasVi.Type
                let tField = mkTyped (TExprField (tAlias, "stream", 0)) tE.Type
                Ok (mkTyped (TExprApp (tField, [tE])) tE.Type)
            | _ -> Error (ProviderStreamNeedsVar alias))

    // ---- The masked read's hidden raw read (ProviderDesugar.rawReadVerb) ----
    // Typed like `.stream` (the operand's array type, the application shape
    // kept) so lowering's tryRawRead records a dense spec exempt from the
    // provider boundary rule. Only ProviderDesugar produces this verb.
    | ExprKind.ExprApp ({ Kind = ExprKind.ExprField ({ Kind = ExprKind.ExprVar alias }, verb) }, [operand])
        when verb = Blade.ProviderDesugar.rawReadVerb && (providerAliasName env alias).IsSome ->
        inferExpr env operand |> Result.bind (fun tE ->
            match env.Shared.Subst.Resolve tE.Type with
            | ArrayElem at when at.IndexTypes |> List.forall (fun ix -> ix.Symmetry = SymNone && ix.Rank = 1) ->
                let aliasVi = (lookupVar alias env).Value
                let tAlias = mkTyped (TExprVar (alias, aliasVi.VarId, aliasVi.Identity)) aliasVi.Type
                let tField = mkTyped (TExprField (tAlias, verb, 0)) tE.Type
                Ok (mkTyped (TExprApp (tField, [tE])) tE.Type)
            | _ ->
                Error (BuiltinArgErr $"`{alias}.read_present` / `{alias}.present` read a DENSE stored variable (`store.vars.<name>`); packed, orbit and compound variables have no masked read"))

    // ---- A masked read ProviderDesugar did not rewrite ----
    // Unreachable from a checked program (the desugar refuses every position
    // it cannot serve, BL3007); a clear refusal rather than a missing-member
    // error if a funnel ever skips the pass.
    | ExprKind.ExprApp ({ Kind = ExprKind.ExprField ({ Kind = ExprKind.ExprVar alias }, ("read_present" | "present" as verb)) }, _)
        when (providerAliasName env alias).IsSome ->
        Error (BuiltinArgErr $"`{alias}.{verb}` must be the whole value of a module-level binding (`let t = store.vars.<name> |> {alias}.{verb}`)")

    // ---- Windowed packed read: alias.read_window(view, lo, hi) ----
    | ExprKind.ExprApp ({ Kind = ExprKind.ExprField ({ Kind = ExprKind.ExprVar alias }, "read_window") }, args)
        when (providerAliasName env alias).IsSome ->
        inferProviderReadWindow inferEntries env args alias

    // ---- Provider write: alias.write("path", A) ----
    | ExprKind.ExprApp ({ Kind = ExprKind.ExprField ({ Kind = ExprKind.ExprVar alias }, "write") }, args)
        when (providerAliasName env alias).IsSome ->
        inferProviderWrite inferEntries env args alias

    | ExprKind.ExprApp (({ Kind = ExprKind.ExprField ({ Kind = ExprKind.ExprVar n }, field) } as qualFuncE), args)
        when (lookupVar $"{n}.{field}" env).IsSome ->
        inferQualifiedCall env n field expr qualFuncE args

    // A MODULE-QUALIFIED PAYLOAD CONSTRUCTOR `U.Some(2.5)` (D11 leftover, deep
    // review R1): the method-call arm below would infer `U` as a value and say
    // "Unbound variable: U". The import registers the constructor under its
    // scope key `U.Some` (VariantTags), which the bare ExprVar arm resolves --
    // so it is the application of that key, as `Some(2.5)` is of `Some`.
    | ExprKind.ExprApp (({ Kind = ExprKind.ExprField ({ Kind = ExprKind.ExprVar n }, field) } as qualCtorE), args)
        when (lookupVar n env).IsNone && (Map.tryFind $"{n}.{field}" env.VariantTags).IsSome ->
        inferExpr env { expr with Kind = ExprKind.ExprApp ({ qualCtorE with Kind = ExprKind.ExprVar $"{n}.{field}" }, args) }

    // ---- Method call: obj.method(args) -> impl resolution ----
    | ExprKind.ExprApp ({ Kind = ExprKind.ExprField (obj, method) }, args) ->
        inferMethodCall env expr.Span obj method args
    // ---- INTRINSIC SPECIAL FORMS: `name(args)` read by its head name (the intrinsicForms table) ----
    | IntrinsicFormCall env expr r -> r

    // ---- TREE VIEW COMPOSITION: `T((p))((q))` is `T((p ++ q))` ----
    | ExprKind.ExprApp (func, [outerArg])
            when (match treeViewSpine env func with
                  | Some (_, prior) -> not (List.isEmpty prior)
                  | None -> false) ->
        inferTreeViewComposition env func outerArg expr

    // ---- An operator section applied where it is written: `(+)(a, b)` is `a + b` ----
    // (typed as a call of an open function, its operands met Float64: an Int64
    // sum lost its low bits, and `(<)(1, 2)` was 1.0)
    | ExprKind.ExprApp ({ Kind = ExprKind.ExprSection op }, [ l; r ]) when isValueOperator op ->
        inferExpr env { expr with Kind = ExprKind.ExprBinOp (Elementwise, op, l, r) }

    // (`reynolds(k)` called or passed is a function value, gap G1056.)
    | ExprKind.ExprApp (func, args) when func.Kind.IsExprReynolds || args |> List.exists _.Kind.IsExprReynolds ->
        func :: args |> List.map (reynoldsFunction env) |> sequenceResults |> Result.bind (fun parts ->
            inferGeneralApp env parts.Head parts.Tail { expr with Kind = ExprKind.ExprApp (parts.Head, parts.Tail) })

    | ExprKind.ExprApp (func, args) ->
        inferGeneralApp env func args expr

    // ---- Poly-tuple indexing OR array indexing (brackets) ----
    // `e[i]` is parsed as ExprTupleIndex regardless of e's type. Disambiguate
    // here: if e resolves to an IRTArray, this is conventional array
    // indexing and we route to TExprIndex (matching the function-call form
    // `e(i)` which goes through ExprApp's array branch at line 1518). If e
    // is a poly-pack (any other shape), keep TExprTupleIndex for IRPolyIndex
    // codegen.
    | ExprKind.ExprTupleIndex (tuple, index) ->
        // Round 6: a projection position is index-like (Int64).
        inferTupleIndex env tuple index
        |> Result.map (fun te ->
            match te.Kind with
            | TExprTupleIndex (t, idx) ->
                (match literalOnlyElem env.Shared.Subst idx with
                 | Some le when litClassOf le = 0 ->
                     (match retypeLiteralOnly env.Shared.Subst ETInt64 idx with
                      | Some idx' -> { te with Kind = TExprTupleIndex (t, idx') }
                      | None -> te)
                 | _ -> te)
            | _ -> te)
    | ExprKind.ExprField ({ Kind = ExprKind.ExprVar n }, field)
        when (lookupVar $"{n}.{field}" env).IsSome ->
        // Module-qualified value access (e.g. `let tau = Math.pi * 2.0`).
        // Same rationale as the qualified application case above.
        let qualName = $"{n}.{field}"
        let info = (lookupVar qualName env).Value
        let useTy =
            match info.Scheme with
            | Some scheme -> instantiate env.Shared.Subst scheme
            | None -> info.Type
        Ok (mkTyped (TExprVar (qualName, info.VarId, info.Identity)) useTy)

    // A MODULE-QUALIFIED CONSTRUCTOR (D11): `A.Red`, `U.Red` after
    // `import A as U` -- the spelling that names one of two imported
    // constructors of one name.
    | ExprKind.ExprField ({ Kind = ExprKind.ExprVar n }, field)
        when (lookupVar n env).IsNone && (Map.tryFind $"{n}.{field}" env.VariantTags).IsSome ->
        let key = $"{n}.{field}"
        let (parentName, payload) = env.VariantTags[key]
        let ident = ctorIdentityOfKey env parentName key
        let ty =
            match payload with
            | None -> IRTNamed parentName
            | Some payloadTy -> mkFuncArrow [payloadTy] (IRTNamed parentName)
        Ok (mkTyped (TExprVar (ident, env.Shared.Builder.FreshId(), None)) ty)

    | ExprKind.ExprField (obj, field) ->
        inferFieldAccess env obj expr field

    // ---- Lambda ----
    | ExprKind.ExprLambda (parms, whereClause, body) -> inferLambda env parms whereClause body

    // ---- Let ----
    | ExprKind.ExprLet (binding, body) -> inferLetBinding env binding body

    // ---- Match ----
    | ExprKind.ExprMatch (scrutinee, cases) -> inferMatch env scrutinee cases

    // ---- If-then-else ----
    | ExprKind.ExprIf (cond, thenBr, elseBr) ->
        inferIfExpr env cond thenBr elseBr

    // ---- Tuple ----
    | ExprKind.ExprTuple exprs ->
        exprs |> List.map (inferExpr env) |> sequenceResults |> Result.bind (fun tExprs ->
            // A grouping packed into a tuple is caught by the BL3017 sweep
            // (collectGroupKeysEscapes' TExprTuple arm), together with every
            // other escape position -- nothing to check here.
            Ok (mkTyped (TExprTuple tExprs) (IRTTuple (tExprs |> List.map (_.Type)))))

    // ---- Array literal ----
    | ExprKind.ExprArrayLit elems ->
        inferArrayLit env elems

    // ---- Block ----
    | ExprKind.ExprBlock (stmts, finalExpr) -> inferBlock env stmts finalExpr None

    // ---- Loop constructs ----
    | ExprKind.ExprMethodFor arrays -> inferMethodFor env arrays
    | ExprKind.ExprObjectFor kernel -> inferObjectFor env kernel

    // ---- Virtual arrays ----
    | ExprKind.ExprRange idxTys ->
        inferRangeExpr env idxTys expr
    | ExprKind.ExprDotDot (lo, hi) ->
        inferDotDotRange env lo hi
    | ExprKind.ExprReverse idxTy ->
        let idx = lowerIndexType env 0 idxTy
        let elemType = elemTypeForIterationIndex env idx
        Ok (mkTyped (TExprReverse idx) (mkVirtualArrayArrow [idx] elemType))

    | ExprKind.ExprHalo (innerTy, offsetsExpr) ->
        // halo<Inner, offsets> in expression position -- a range over the halo
        // slot(s): one slot for a flat offset array, k slots for the nested
        // per-axis form [[..],[..],..] (arity = sub-array count). All halo
        // semantics live in the slots (haloSlotsOf); per-slot center offsets
        // are re-derived from the tags at loop building.
        haloSlotsOf env innerTy offsetsExpr
        |> Result.map (fun slots ->
            mkTyped (TExprRange slots) (mkVirtualArrayArrow slots (elemTypeForIterationIndex env (List.last slots))))

    // ---- Zip / Stack ----
    | ExprKind.ExprZip exprs ->
        inferZip env expr.Span exprs
    | ExprKind.ExprStack exprs ->
        inferStack inferEntries env exprs
    | ExprKind.ExprJoin (arrays, dim) ->
        inferJoin inferEntries env arrays dim
    | ExprKind.ExprSubset (array, dim, range) ->
        inferSubset inferEntries env array dim range

    // ---- Computation combinators ----
    | ExprKind.ExprPure e ->
        inferExpr env e |> Result.bind (fun tE ->
            Ok (mkTyped (TExprPure tE) (IRTComputation tE.Type)))
    | ExprKind.ExprCompute e ->
        inferComputeExpr env e
    | ExprKind.ExprRead e ->
        // |> read forces a deferred provider read; the result is the operand's
        // (possibly view-modified) array, so the type passes through unchanged.
        inferExpr env e |> Result.bind (fun tE ->
            Ok (mkTyped (TExprRead tE) tE.Type))
    | ExprKind.ExprGuard (cond, body) ->
        inferExpr env cond |> Result.bind (fun tC ->
        // The condition is ONE Bool, as an `if`'s is (inferIfExpr). Left
        // unchecked, a number went through C++ truthiness, a FUNCTION was a
        // non-null pointer (always true) and an array reached g++. An open
        // condition (an unannotated parameter) becomes a Bool here, so its
        // callers are judged.
        if cond.Span.StartLine > 0 then setCurrentExprSpan cond.Span
        unify env.Shared.Subst (IRTScalar ETBool) tC.Type
        |> Result.mapError (fun _ ->
            TypeMismatchErr $"the condition of a `guard` must be one Bool, and this one has type {ppIRType (env.Shared.Subst.Resolve tC.Type)}: write a comparison or a Bool value, and call a function to get its answer")
        |> Result.bind (fun () ->
        inferExpr env body |> Result.bind (fun tB ->
            Ok (mkTyped (TExprGuard (tC, tB)) tB.Type))))
    
    // mask(array, pred) -- construct the Bool PRESENCE array over the source's
    // own index space: m(i) = pred(A(i)). mask is the predicate-driven mask
    // CONSTRUCTOR; compaction is compound(A, m) (formalism 4.5), iteration of
    // the filtered space is range<CompoundIdx<m>>, and positional composition
    // (WHERE p AND q) is elementwise Bool algebra on mask arrays. The result
    // type reuses the source's IRIndexType records VERBATIM (same Ids/Tags)
    // -- index-space identity is what compoundViewType checks, so a
    // freshly-derived mask must provably live over A's space even when A's
    // indices are anonymous.
    | ExprKind.ExprMask (array, pred) ->
        inferMask env array pred
    | ExprKind.ExprCompound (dense, mask) ->
        inferCompoundExpr env dense mask

    | ExprKind.ExprSparse (values, keys) ->
        inferSparseExpr env values keys

    | ExprKind.ExprIntersect (a, b) | ExprKind.ExprUnion (a, b) ->
        inferSetOpExpr env expr a b

    // unique(A) -- deduplicate, preserving first-occurrence order. Same
    // element type as input, dynamic extent (<= input extent).
    | ExprKind.ExprUnique a ->
        inferExpr env a |> Result.bind (fun tA ->
            requireArrayArg env tA "unique" |> Result.bind (fun arrTy ->
                let resultIdx = {
                    Id = env.Shared.Builder.FreshId(); Rank = 1
                    Extent = IRParam ("__unique", 0, IRTNat None)
                    Symmetry = SymNone; Tag = None; IxKind = IxKPlain
                    Kind = SDimension; Dependencies = []
                }
                let resultType = mkArrayArrow [resultIdx] arrTy.ElemType None
                Ok (mkTyped (TExprUnique tA) resultType)))

    | ExprKind.ExprContains (a, value) ->
        inferContainsExpr env a value

    // group_keys(keys1, keys2, ...) -- build CSR grouping structure.
    // Single key: existing single-keyed grouping (positional / EnumIdx /
    // dynamic-discovery cases).
    // Multi-key (>=2): compound grouping. Each (k1, k2, ...) tuple becomes
    // its own bucket. Discovery is dynamic regardless of any single key's
    // staticness -- even if all components were Idx<N>, the compound shape
    // is determined by which tuples actually appear in the data.
    // Precondition: all key arrays share the same outer index (same length;
    // i-th element of each represents the same record).
    | ExprKind.ExprGroupKeys keys ->
        inferGroupKeys inferEntries env keys
    | ExprKind.ExprGroupBy (values, grouping) ->
        inferGroupBy inferEntries env values grouping
    | ExprKind.ExprGroupBucket grouping ->
        inferGroupBucket inferEntries env grouping
    | ExprKind.ExprSort (array, key) ->
        inferSortExpr env array key

    | ExprKind.ExprTranspose (array, d1, d2) ->
        inferTranspose inferEntries env array d1 d2
    | ExprKind.ExprGram (leftE, rightE) ->
        inferGram inferEntries env leftE rightE
    | ExprKind.ExprGramApply (leftE, rightE, vecE) ->
        inferGramApply inferEntries env leftE rightE vecE
    | ExprKind.ExprDecompact (array, d) ->
        inferDecompact inferEntries env array d
    | ExprKind.ExprReduce (array, kernel, init, axes) ->
        // REDUCTION JOIN, Form 2: `reduce(<leg list>, (<&!>))`. The `(<&!>)`
        // section in the FOLD position is the declaration -- the fold is the
        // associative join chain leg1 <&!> leg2 <&!> ..., so the operand is a
        // list of legs, not an array of values.
        //
        // A binary intrinsic's bare name as the fold (`reduce(xs, max)`) is the
        // lambda that calls it, as in a map's kernel slot (etaExpandFunctionKernel).
        let kernel =
            match kernel.Kind with
            | ExprKind.ExprVar name when isBinaryIntrinsic name && (lookupVar name env).IsNone ->
                let uid = env.Shared.Builder.FreshId()
                let names = [ $"__k{uid}_0"; $"__k{uid}_1" ]
                let parms = names |> List.map (fun n -> { Name = n; Type = None; Default = None; NameSpan = noSpan } : LambdaParam)
                let call = inheritSpan kernel (ExprApp (kernel, names |> List.map (fun n -> inheritSpan kernel (ExprVar n))))
                inheritSpan kernel (ExprLambda (parms, None, call))
            | _ -> kernel
        (match kernel.Kind with
         | ExprKind.ExprSection OpFusion ->
            (match init, axes with
             | None, None ->
                (match joinLegListOf env array with
                 | Some legs -> inferReductionJoin env legs array
                 | None ->
                    Error (ReductionFormErr "reduce(..., (<&!>)) folds a LIST OF LEGS into one traversal, so its operand must be an array literal of reductions -- written inline, `reduce([prodsum(a, b), reduce(c, (+))], (<&!>))`, or bound to a name by a literal. Use `object_for(<&!>) <@> (r1, r2, ...)` for the pack spelling."))
             | _ ->
                Error (ReductionFormErr "reduce(..., (<&!>)) takes neither an init nor `axes = n`: the join carries each leg's OWN fold and seed, so there is nothing shared to seed, and every leg folds its whole traversal."))
         | _ -> inferReduce inferEntries env array kernel init axes)
    | ExprKind.ExprExtents array ->
        inferExtents env array
    | ExprKind.ExprSequence exprs ->
        inferSequence env exprs
    | ExprKind.ExprReplicate (count, body) ->
        inferReplicate inferEntries env count body
    | ExprKind.ExprReynolds _ ->
        // Here it is a VALUE; a kernel slot takes it through etaExpandFunctionKernel.
        reynoldsFunction env expr |> Result.bind (inferExpr env)

    // ---- Type annotation ----
    | ExprKind.ExprTyped (e, tyAnno) ->
        inferTypedAnnotation env tyAnno e

    // ---- Arity special forms ----
    | ExprKind.ExprArity paramName -> Ok (mkTyped (TExprArity paramName) (IRTScalar ETInt64))
    // `nth` (the recursion-depth variable) is PLANNED (formalism 8.2): it
    // used to type as the literal 0 at every depth, a silently wrong value.
    | ExprKind.ExprNth ->
        Error (NotYetSupportedErr "`nth` (the recursion-depth variable) is planned, not built: it used to evaluate to 0 at every depth. Count the depth with an explicit parameter, or read the pack size with `arity(args)`.")
    | ExprKind.ExprZero ->
        // zero gets a fresh type variable -- unifies with int, float, bool context
        let ty = env.Shared.Subst.Fresh()
        Ok (mkTyped TExprZero ty)
    | ExprKind.ExprRank e ->
        inferExpr env e |> Result.bind (fun tE ->
            match runtimeCallUnderRank env e with
            | Some (call, why) ->
                if call.Span.StartLine > 0 then setCurrentExprSpan call.Span
                Error (StaticValueErr why)
            | None -> Ok (mkTyped (TExprRank tE) (IRTScalar ETInt64)))

    // ---- Struct construction ----
    | ExprKind.ExprStruct (name, fields, spread) ->
        inferStructConstruction env name fields spread |> Result.bind (guardStructValue env expr)

    // ---- Sectioned operators ----
    | ExprKind.ExprSection op ->
        let paramTy = env.Shared.Subst.Fresh()
        Ok (mkTyped (TExprSection op) (mkFuncArrow [paramTy; paramTy] paramTy))
    | ExprKind.ExprPartialApp (op, arg, isLeft) ->
        inferExpr env arg |> Result.bind (fun tArg ->
            Ok (mkTyped (TExprPartialApp (op, tArg, isLeft))
                        (mkFuncArrow [tArg.Type] tArg.Type)))

    // ---- Assignment ----
    | ExprKind.ExprAssign (lhs, rhs) ->
        inferAssignExpr env lhs rhs

    // ---- For expression ----
    | ExprKind.ExprFor (source, _constraints, kernelOpt) ->
        inferForExpr env source kernelOpt

    // ---- Align ----
    | ExprKind.ExprAlign (exprs, spec) ->
        exprs |> List.map (inferExpr env) |> sequenceResults |> Result.bind (fun tExprs ->
            let ty = if tExprs.IsEmpty then IRTUnit else tExprs[0].Type
            Ok (mkTyped (TExprAlign (tExprs, spec)) ty))

// 10a. Binary Operation Inference


// ---- THE INTRINSIC SPECIAL FORMS: a call `name(args)` read by its HEAD NAME ----
// One ordered table, consulted by ONE arm of inferExprInner (the IntrinsicFormCall
// pattern below) at the position the forms' own arms held. Each entry names the
// heads it can match and a form that answers ValueNone when the argument shape or
// its guard does not hold: the next entry for the same head is tried, in table
// order, and when every entry declines the call falls through to the arms after it
// (the tree-view composition, then the general application). The guards are the
// arms' own, so a user binding that SHADOWS an intrinsic name (`lookupVar name env`
// is Some) still makes the form decline where it did. A new intrinsic is one entry.
and intrinsicForms : (string list * IntrinsicForm) list =
    [
      // Like a map, an algebra region remains deferred. Preserve its source
      // span for the existing named-map splice/borrow correspondence.
      [ "algebra" ], (fun env call name args ->
          if (lookupVar name env).IsSome then ValueNone else
          match args with
          | [arg] ->
              inferExpr env arg |> Result.bind (fun t ->
                  let source = resolveTypedExprDeep env t
                  let storedOrEffectful =
                      match t.Kind with
                      | TExprVar (_, id, _) ->
                          env.InCallableBody || (Blade.TypeCheckInferReduce.blockLocalVids()).Contains id
                          || not (Blade.Effects.isRepeatable (effectsOfBody env None source))
                      | _ -> false
                  match source.Kind with
                  | TExprApply _ when storedOrEffectful ->
                      Error (BuiltinArgErr "algebra cannot duplicate an effectful or body-local binding. Mark the map at its definition.")
                  | TExprApply a when not a.IsComposeApply && a.KernelOutputRank = 0 && List.sum a.SDimsPerArray > 0 ->
                      match a.AlgebraRequest with
                      | Some _ -> Ok source
                      | None ->
                          let request = Some (env.Shared.Builder.FreshId(), call.Span)
                          Ok { source with Kind = TExprApply { a with AlgebraRequest = request } }
                  | _ -> Error (BuiltinArgErr "algebra requires a deferred scalar map. Put |> algebra on the map before compute or reduce."))
              |> ValueSome
          | _ -> ValueSome (Error (ArgCountErr "algebra takes one deferred map")))
      [ "orbit_count"; "orbit_count_at" ], (fun env expr name args ->
          if (lookupVar name env).IsNone then ValueSome (inferOrbitCount inferEntries env expr.Span name args)
          else ValueNone)

      // ---- Scalar math intrinsics: exp(x), sqrt(x), ... ----
      Set.toList Blade.Grad.mathIntrinsics, (fun env _ name args ->
          match args with
          | [arg] when isMathIntrinsic name && (lookupVar name env).IsNone -> ValueSome (inferMathIntrinsicCall inferEntries env arg name)
          | _ -> ValueNone)

      // ---- abs(x): polymorphic numeric intrinsic ----
      [ "abs" ], (fun env _ _ args ->
          match args with
          | [arg] when (lookupVar "abs" env).IsNone -> ValueSome (inferAbsCall inferEntries env arg)
          | _ -> ValueNone)

      // ---- real(z) / imag(z) / arg(z): complex component/phase accessors ----
      [ "real"; "imag"; "arg" ], (fun env _ name args ->
          match args with
          | [arg] when (lookupVar name env).IsNone -> ValueSome (inferComplexPartCall inferEntries env arg name)
          | _ -> ValueNone)

      // ---- atan2(y, x) / log_base(x, b): BINARY math intrinsics ----
      // Same surface shape and shadowing rule as the unary intrinsics (a user
      // `function atan2(...)` wins), one arity up. The work is in
      // inferBinaryIntrinsic; the second entry turns a wrong-arity call into an
      // intrinsic-specific message instead of "unbound variable atan2".
      Set.toList Blade.Grad.binaryMathIntrinsics, (fun env _ name args ->
          match args with
          | [aExpr; bExpr]
                  when isBinaryIntrinsic name && (lookupVar name env).IsNone ->
              ValueSome (
                  match OpMath2 name with
                  // typed as arithmetic is (Ast.OpMinMax)
                  | OpMinMax as op -> inferExpr env (mkExpr (mergeSpan aExpr.Span bExpr.Span) (ExprKind.ExprBinOp (Elementwise, op, aExpr, bExpr)))
                  | _ -> inferBinaryIntrinsic inferEntries env name aExpr bExpr)
          | _ -> ValueNone)
      Set.toList Blade.Grad.binaryMathIntrinsics, (fun env _ name args ->
          if isBinaryIntrinsic name && (lookupVar name env).IsNone then
              ValueSome (Error (ArgCountErr (sprintf "%s takes exactly 2 arguments (got %d): %s"
                              name args.Length
                              (match name with
                               | "atan2" -> "atan2(y, x) is the quadrant-correct angle of the point (x, y)"
                               | "hypot" -> "hypot(a, b) is the length sqrt(a^2 + b^2)"
                               | "min" | "max" -> $"{name}(a, b) is one of two values; over the cells of an array it is a fold, `reduce(xs, {name})`"
                               | _ -> "log_base(x, b) is log x / log b"))))
          else ValueNone)

      // ---- leaves(T): the tree pool, retyped onto its derived dense leaf axis ----
      [ "leaves" ], (fun env _ _ args ->
          match args with
          | [arg] when (lookupVar "leaves" env).IsNone -> ValueSome (inferLeavesCall inferEntries env arg)
          | _ -> ValueNone)
      [ "leaves" ], (fun env _ _ args ->
          if (lookupVar "leaves" env).IsNone then
              ValueSome (Error (ArgCountErr $"leaves takes exactly 1 argument (got {args.Length}): leaves(T) retypes one tree-slotted array onto its leaf axis."))
          else ValueNone)
      // ---- fma(a, b, c): fused multiply-add ----
      // a*b + c rounded ONCE. Plain-call intrinsic, shadowable like abs/complex.
      // Floating scalars only (an integer operand is refused rather than
      // promoted), with the unit rule of a*b + c (fmaNode): this is the
      // building block of the error-free transformations (TwoProd:
      // `e = fma(a, b, -(a*b))` is the exact rounding error of a*b) that
      // double-double arithmetic is made of, and those are written on plain
      // doubles. Its own node (TExprFma -> IRFma) so no pass can split the
      // fusion; the interpreter's Math.FusedMultiplyAdd and the emitted
      // std::fma are both correctly rounded, so the lanes agree bit for bit
      // whatever -ffp-contract the build chose.
      // segments(A) / ungroup(G[, A]) -- the structural grouping of a Chunked
      // axis and its inverse (docs/plans/structural/07 §2.2, §3.3). By-name
      // intrinsics: a user binding of the same name shadows them.
      // segments(a) over a VALUE: the tiling its annotation declared.
      [ "segments" ], (fun env _ _ args ->
          match args with
          | [ { Kind = ExprKind.ExprVar x } ] when (lookupVar "segments" env).IsNone && (lookupVar x env).IsSome && (segmentationOf env x).IsNone ->
              ValueSome (
                  match env.Shared.SlotAliases.TryGetValue x with
                  | true, aliases when aliases |> List.forall Option.isSome ->
                      (match aliases |> List.map Option.get with
                       | [ a ] -> inferSegments env a
                       | [ a0; a1 ] -> inferSegmentsGrid env [ a0; a1 ]
                       | _ -> Error (SegmentedDomainErr $"segments({x}): tile groupings of rank {aliases.Length} are not supported (rank 1 and 2)"))
                  | true, aliases ->
                      let missing = aliases |> List.mapi (fun i a -> if a.IsNone then Some (string i) else None) |> List.choose id
                      Error (SegmentedDomainErr $"""segments({x}): slot(s) {String.concat ", " missing} of '{x}' are not declared `Chunked`; annotate every slot with a `Chunked<..>` alias, or name the aliases: segments(C0[, C1])""")
                  | _ -> Error (SegmentedDomainErr $"segments({x}): '{x}' has no annotation naming `Chunked<..>` slots; annotate it (`let {x}: Array<T like C0, C1> = ..`) or name the aliases: segments(C0[, C1])"))
          | _ -> ValueNone)
      [ "segments" ], (fun env _ _ args ->
          match args with
          | [ IndexAliasArg alias ] when (lookupVar "segments" env).IsNone -> ValueSome (inferSegments env alias)
          | _ -> ValueNone)
      [ "segments" ], (fun env _ _ args ->
          match args with
          | [ IndexAliasArg a0; IndexAliasArg a1 ] when (lookupVar "segments" env).IsNone ->
              ValueSome (inferSegmentsGrid env [ a0; a1 ])
          | _ -> ValueNone)
      [ "segments" ], (fun env _ _ _ ->
          if (lookupVar "segments" env).IsNone then
              ValueSome (Error (SegmentedDomainErr "segments takes the name of a `Chunked<..>` index alias, or two of them for the tile grouping of a rank-2 array"))
          else ValueNone)
      [ "files" ], (fun env _ _ args ->
          match args with
          | [ IndexAliasArg alias ] when (lookupVar "files" env).IsNone -> ValueSome (inferFiles env alias)
          | _ -> ValueNone)
      [ "files" ], (fun env _ _ _ ->
          if (lookupVar "files" env).IsNone then
              ValueSome (Error (SegmentedDomainErr "files takes exactly one argument: the name of a file-segmented `Chunked<..>` index alias"))
          else ValueNone)
      [ "ungroup" ], (fun env _ _ args ->
          match args with
          | [ { Kind = ExprKind.ExprArrayLit rows }; IndexAliasArg alias ] when (lookupVar "ungroup" env).IsNone ->
              ValueSome (inferUngroupRows inferEntries env rows alias)
          | _ -> ValueNone)
      [ "ungroup" ], (fun env _ _ args ->
          match args with
          | [ g ] when (lookupVar "ungroup" env).IsNone -> ValueSome (inferUngroup inferEntries env g None)
          | _ -> ValueNone)
      [ "ungroup" ], (fun env _ _ args ->
          match args with
          | [ g; IndexAliasArg alias ] when (lookupVar "ungroup" env).IsNone -> ValueSome (inferUngroup inferEntries env g (Some alias))
          | _ -> ValueNone)
      [ "ungroup" ], (fun env _ _ _ ->
          if (lookupVar "ungroup" env).IsNone then
              ValueSome (Error (SegmentedDomainErr "ungroup takes a segment-grouped array, optionally followed by the name of its `Chunked<..>` axis: ungroup(G) or ungroup(G, A)"))
          else ValueNone)
      [ "fma" ], (fun env _ _ args ->
          match args with
          | [aExpr; bExpr; cExpr] when (lookupVar "fma" env).IsNone -> ValueSome (inferFmaCall inferEntries env aExpr bExpr cExpr)
          | _ -> ValueNone)
      [ "fma" ], (fun env _ _ args ->
          if (lookupVar "fma" env).IsNone then
              ValueSome (Error (ArgCountErr (sprintf "fma takes exactly 3 arguments (got %d): fma(a, b, c) is a*b + c rounded once"
                              args.Length)))
          else ValueNone)

      // ---- complex(re, im): complex literal constructor ----
      [ "complex" ], (fun env _ _ args ->
          match args with
          | [reExpr; imExpr] when (lookupVar "complex" env).IsNone -> ValueSome (inferComplexCtorCall inferEntries env reExpr imExpr)
          | _ -> ValueNone)
      [ "complex" ], (fun env _ _ args ->
          if (lookupVar "complex" env).IsNone then ValueSome (Error (ComplexArity args.Length))
          else ValueNone)

      // ---- Explicit numeric casts: Float32(x), Int64(floor(x)), ... ----
      // A scalar type name in call position is a conversion intrinsic --
      // plain-call, shadowable like abs/complex. The accepted heads are
      // Types.numericCastTargets; the work (legality, the float->int rounding
      // gate, units, array lifting) is in inferNumericCast.
      (numericCastTargets |> Map.toList |> List.map fst), (fun env expr name args ->
          match args with
          | [arg]
                  when (castTargetOf name).IsSome && (lookupVar name env).IsNone ->
              ValueSome (inferNumericCast env expr.Span name (castTargetOf name).Value arg)
          | _ -> ValueNone)
      (numericCastTargets |> Map.toList |> List.map fst), (fun env _ name args ->
          if (castTargetOf name).IsSome && (lookupVar name env).IsNone then
              ValueSome (Error (InvalidCast $"{name} takes exactly 1 argument (got {args.Length}): a numeric cast converts one value, {name}(x)."))
          else ValueNone)

      // ---- prodsum(x1, ..., xk): fused fiber product-sum ----
      // Sigma_t Pi_l xl(t) over rank-1 arrays of equal extent -- the k-fold
      // generalization of a dot product, and the comoment primitive the PPL
      // moment formers elaborate to. Surface form is a plain call,
      // shadowable like the math intrinsics. Empty extent folds to 0 (sum
      // identity), so no non-empty check.
      [ "prodsum" ], (fun env _ _ args ->
          if not args.IsEmpty && (lookupVar "prodsum" env).IsNone then ValueSome (inferProdSum inferEntries env args)
          else ValueNone)

      // ---- __dist_pack(kappa1, ..., kappar): typed-dist construction intrinsic ----
      // Compiler-internal (double-underscore reserved): emitted by the PPL
      // elaboration stage after it builds the fused cumulant tower, never
      // written by users. Packs the component arrays into a value of nominal
      // type Dist<r, tau like axes>; the typed node is a plain TExprTuple (the
      // representation a Dist erases to at zonk), only the TYPE is nominal.
      [ "__dist_pack" ], (fun env _ _ args ->
          if not args.IsEmpty then ValueSome (inferDistPack inferEntries env args)
          else ValueNone)

      // ---- __rand_<fam>(key, p1, .., pk, d1, ..., dn): rand module ----
      [ "__rand_uniform"; "__rand_normal"; "__rand_exponential"
        "__rand_gamma"; "__rand_poisson"; "__rand_bernoulli"
        "__rand_beta"; "__rand_categorical"
        "__rand_uniform_at"; "__rand_normal_at"; "__rand_exponential_at"
        "__rand_gamma_at"; "__rand_poisson_at"; "__rand_bernoulli_at"
        "__rand_beta_at"; "__rand_categorical_at" ], (fun env _ fn args ->
          match args with
          | keyE :: rest when not rest.IsEmpty -> ValueSome (inferRandFamilyCall inferEntries env fn rest keyE)
          | _ -> ValueNone)

      // ---- __rand_sample_at("<kind>_at", key, stream, index, [weights], pars..) ----
      [ "__rand_sample_at" ], (fun env _ _ args ->
          match args with
          | { Kind = ExprKind.ExprLit (LitString kind) } :: keyE :: sE :: iE :: rest
                  when (lookupVar "__rand_sample_at" env).IsNone && (fst (Blade.Rand.Elaborate.splitWidth kind)).EndsWith "_at" ->
              ValueSome (inferRandSampleAt inferEntries env kind rest keyE sE iE)
          | _ -> ValueNone)

      // ---- __rand_guard(cond, "message"): an addressed draw's run-time guard ----
      // Compiler-internal: the BL8001 domain check of an `_at` draw's inline
      // form (above), raised in every lane like the fill's own guards.
      [ "__rand_guard" ], (fun env _ _ args ->
          match args with
          | [ condE; { Kind = ExprKind.ExprLit (LitString msg) } ]
                  when (lookupVar "__rand_guard" env).IsNone ->
              ValueSome (
                  checkExpr env (IRTScalar ETBool) condE
                  |> Result.map (fun tCond -> mkTyped (TExprConstraintCheck (tCond, "BL8001", msg)) IRTUnit))
          | _ -> ValueNone)

      // ---- __math_converged(cond, "message"): the math module's solver check ----
      // Compiler-internal (double-underscore reserved): emitted by the synthesized
      // Jacobi / QR bodies (Math/MathDecls) after their fixed iteration budget.
      // A false `cond` is the iteration's NON-CONVERGENCE, reported as a BL8008
      // panic in every lane (the same code the LAPACK route raises on a non-zero
      // info) instead of a silently unconverged result. Unit-typed; the message
      // is a literal so both lanes print the same text. The three-argument form
      // `__math_converged(cond, "message", "BL8010")` is the iteration-BUDGET
      // verdict (eig's Francis QR on a finite operand: the language's "budget ran
      // out" code, as a `while`-guarded recursion's); "BL8001" is a run-time
      // sized operand of the wrong shape. No other code is admitted.
      [ "__math_converged" ], (fun env _ _ args ->
          match args with
          | [ condE; { Kind = ExprKind.ExprLit (LitString msg) } ] ->
              ValueSome (
                  checkExpr env (IRTScalar ETBool) condE
                  |> Result.map (fun tCond -> mkTyped (TExprConstraintCheck (tCond, "BL8008", msg)) IRTUnit))
          | [ condE; { Kind = ExprKind.ExprLit (LitString msg) }; { Kind = ExprKind.ExprLit (LitString ("BL8010" | "BL8001" as code)) } ] ->
              ValueSome (
                  checkExpr env (IRTScalar ETBool) condE
                  |> Result.map (fun tCond -> mkTyped (TExprConstraintCheck (tCond, code, msg)) IRTUnit))
          | _ -> ValueNone)

      // ---- __display_emit(head, quoted, data, metaTail): display module ----
      [ "__display_emit" ], (fun env _ _ args ->
          match args with
          | [headE; quotedE; dataE; metaE]
                  when (lookupVar "__display_emit" env).IsNone ->
              ValueSome (inferDisplayEmit inferEntries env headE quotedE metaE dataE)
          | _ -> ValueNone)

      // ---- __display_emit_id(head, quoted, id, data, metaTail): display module ----
      [ "__display_emit_id" ], (fun env _ _ args ->
          match args with
          | [headE; quotedE; idE; dataE; metaE]
                  when (lookupVar "__display_emit_id" env).IsNone ->
              ValueSome (inferDisplayEmitId inferEntries env headE quotedE metaE idE dataE)
          | _ -> ValueNone)

      // ---- __display_json_array(A): display module JSON serialization ----
      [ "__display_json_array" ], (fun env _ _ args ->
          match args with
          | arrE :: ([] | [ _ ] as maskE)
                  when (lookupVar "__display_json_array" env).IsNone ->
              ValueSome (inferDisplayJsonArray inferEntries env arrE (List.tryHead maskE))
          | _ -> ValueNone)

      // ---- __display_unit_label(x): elaboration-time unit/quantity label ----
      [ "__display_unit_label" ], (fun env _ _ args ->
          match args with
          | [e]
                  when (lookupVar "__display_unit_label" env).IsNone ->
              ValueSome (inferDisplayUnitLabel env e)
          | _ -> ValueNone)

      // ---- __display_json_num(x): display module scalar JSON rendering ----
      // A numeric scalar rendered as JSON text, same 15-significant-digit
      // byte-parity formatting as json_array's elements. Unit/quantity
      // annotations are transparent, so a factory can serialize its
      // `Int64<levels>` slot directly.
      [ "__display_json_num" ], (fun env _ _ args ->
          match args with
          | [numE]
                  when (lookupVar "__display_json_num" env).IsNone ->
              ValueSome (
                  inferExpr env numE |> Result.bind (fun tNum ->
                      match IR.stripUnits (env.Shared.Subst.Resolve tNum.Type) with
                      | IRTScalar (ETFloat64 | ETFloat32 | ETInt64 | ETInt32 | ETNat32 | ETNat64) ->
                          Ok (mkTyped (TExprDisplayNum tNum) (IRTScalar ETString))
                      | other ->
                          Error (BuiltinArgErr $"display.json_num: expected a numeric scalar, got {ppIRType other}")))
          | _ -> ValueNone)

      // ---- __display_json_string(s): display module String JSON rendering ----
      // A String rendered as a QUOTED, escaped JSON string -- quotes included,
      // so the caller writes `"\"text\":" + json_string(t)` and never has to
      // supply the delimiters (supplying them by hand is precisely the bug this
      // exists to retire). Quantity annotations are transparent, exactly as for
      // json_num, so plot.blade's `String<title>` slot serializes directly.
      [ "__display_json_string" ], (fun env _ _ args ->
          match args with
          | [strE]
                  when (lookupVar "__display_json_string" env).IsNone ->
              ValueSome (
                  inferExpr env strE |> Result.bind (fun tStr ->
                      match IR.stripUnits (env.Shared.Subst.Resolve tStr.Type) with
                      | IRTScalar ETString ->
                          Ok (mkTyped (TExprDisplayStr tStr) (IRTScalar ETString))
                      | other ->
                          Error (BuiltinArgErr $"display.json_string: expected a String, got {ppIRType other}")))
          | _ -> ValueNone)

      // ---- cumulant(d, k): dist component projection, order-guarded ----
      // The order guard as a TYPE error (ppl/NOTES.md typed-Dist arc): k must
      // be a static int in 1..r where r is the dist's carried order. Works in
      // any expression position on any Dist-typed value -- including function
      // parameters, which the elaboration-level registry could never see.
      // `cumulant` is part of the `ppl` module surface: the ppl elaborator
      // rewrites a qualified `p.cumulant(d, k)` to this internal marker, so a
      // bare `cumulant(...)` no longer resolves (import-gated, not language-wide).
      [ "__ppl_cumulant" ], (fun env _ _ args ->
          match args with
          | [dExpr; kExpr] when (lookupVar "__ppl_cumulant" env).IsNone -> ValueSome (inferCumulantProj inferEntries env dExpr kExpr)
          | _ -> ValueNone)

      // `math.matmul` as a FIRST-CLASS intrinsic (docs/plan-cpp-perf-exploitation.md).
      // The math elaborator rewrites a qualified `m.matmul(A, B)` to this
      // internal marker after validating the declared shapes, so a bare
      // `matmul(...)` still does not resolve (import-gated, like
      // `__ppl_cumulant` above). Instead of a synthesized Blade triple loop
      // specialized per (m, k, n), the call becomes an IR node that codegen
      // emits as one `blade_linalg::blade_matmul` call -- blocked/microkernel
      // GEMM is the one shape Blade-native loop code cannot approach, so it
      // earns a first-class node rather than a desugaring.
      [ "__math_matmul" ], (fun env _ _ args ->
          match args with
          | [aExpr; bExpr] when (lookupVar "__math_matmul" env).IsNone -> ValueSome (inferMatmul inferEntries env aExpr bExpr)
          | _ -> ValueNone)

      // `math.eigh` as a FIRST-CLASS intrinsic. Same import-gated
      // internal-marker trick as `__math_matmul` above, but emitted
      // CONDITIONALLY: `MathElaborate` consults
      // `LinAlgPatterns.lapackAvailable()` and only rewrites to this marker
      // when LAPACK will be there; without it the elaborator synthesizes the
      // cyclic-Jacobi Blade source, which stays the default path and the only
      // thing the interp / diff-oracle differentials ever see.
      [ "__math_eigh" ], (fun env _ _ args ->
          match args with
          | [aExpr] when (lookupVar "__math_eigh" env).IsNone -> ValueSome (inferEigh inferEntries env aExpr)
          | _ -> ValueNone)

      // `math.solve` as a FIRST-CLASS intrinsic. Import-gated internal marker
      // like `__math_matmul`, and emitted UNCONDITIONALLY like it too (NOT like
      // `__math_eigh`): the native arm is the emitted LU loop nest, so the node
      // is the only spelling of this operation and the LAPACK gate only decides
      // whether those loops are replaced by one `dgesv` call. That is the
      // difference eigh cannot have -- an eigensolver's output is not unique, so
      // its two arms could not be one verification truth, while an LU solve's is
      // (up to the last ULP) and its native arm is byte-pinned against the
      // interpreter.
      [ "__math_solve" ], (fun env _ _ args ->
          match args with
          | [aExpr; bExpr] when (lookupVar "__math_solve" env).IsNone -> ValueSome (inferSolve inferEntries env aExpr bExpr)
          | _ -> ValueNone)
      // ---- __math_lu(A) / __math_lu_solve[_t](LU, piv, b): the factorization value ----
      [ "__math_lu" ], (fun env _ _ args ->
          match args with
          | [aExpr] when (lookupVar "__math_lu" env).IsNone -> ValueSome (inferLu inferEntries env aExpr)
          | _ -> ValueNone)
      [ "__math_lu_solve" ], (fun env _ _ args ->
          match args with
          | [luExpr; pivExpr; bExpr] when (lookupVar "__math_lu_solve" env).IsNone -> ValueSome (inferLuSolve inferEntries env luExpr pivExpr bExpr false)
          | _ -> ValueNone)
      [ "__math_lu_solve_t" ], (fun env _ _ args ->
          match args with
          | [luExpr; pivExpr; bExpr] when (lookupVar "__math_lu_solve_t" env).IsNone -> ValueSome (inferLuSolve inferEntries env luExpr pivExpr bExpr true)
          | _ -> ValueNone)
    ]

/// intrinsicForms indexed by head name, each name's forms in TABLE order: built
/// once, so a call whose head is a name costs one dictionary probe.
and intrinsicFormsByName : System.Collections.Frozen.FrozenDictionary<string, IntrinsicForm[]> =
    intrinsicForms
    |> List.collect (fun (names, form) -> names |> List.map (fun n -> n, form))
    |> List.groupBy fst
    |> List.map (fun (n, forms) -> System.Collections.Generic.KeyValuePair(n, forms |> List.map snd |> Array.ofList))
    |> fun pairs -> System.Collections.Frozen.FrozenDictionary.ToFrozenDictionary(pairs)

/// The intrinsic special form a call is, tried entry by entry in table order:
/// the first entry that does not decline answers; ValueNone when every entry
/// for the head declines, or the expression is not a call by a name.
and [<return: Struct>] (|IntrinsicFormCall|_|) (env: TypeEnv) (expr: Expr) (kind: ExprKind) : TypeResult<TypedExpr> voption =
    match kind with
    | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar name }, args) ->
        let mutable forms = Unchecked.defaultof<IntrinsicForm[]>
        if intrinsicFormsByName.TryGetValue(name, &forms) then
            let mutable result = ValueNone
            let mutable i = 0
            while result.IsNone && i < forms.Length do
                result <- forms[i] env expr name args
                i <- i + 1
            result
        // A TYPE VARIABLE of the declaration in cast position (`T(n)`): the conversion to the instance's element.
        elif (lookupVar name env).IsNone && env.InCallableBody
             && not (env.Shared.Subst.TypeVarsNamed name).IsEmpty then
            ValueSome (inferTypeVarCast env expr.Span name args)
        else ValueNone
    | _ -> ValueNone

// ---- Variables ----
and inferVarExpr (env: TypeEnv) (name: string) : TypeResult<TypedExpr> =
    match lookupVar name env with
    | Some info ->
        // If this variable has a polymorphic scheme, instantiate it
        // so each use site gets fresh type variables.
        let useTy =
            match info.Scheme with
            | Some scheme -> instantiate env.Shared.Subst scheme
            | None -> info.Type
        Ok (mkTyped (TExprVar (name, info.VarId, info.Identity)) useTy)
    | None ->
        // A constructor: typed under its IDENTITY (D11 -- `A.Red` when
        // module A declares it), which is what lowering emits.
        match Map.tryFind name env.VariantTags with
        | Some (parentName, None) ->
            Ok (mkTyped (TExprVar (ctorIdentityOfKey env parentName name, env.Shared.Builder.FreshId(), None)) (IRTNamed parentName))
        | Some (parentName, Some payloadTy) ->
            Ok (mkTyped (TExprVar (ctorIdentityOfKey env parentName name, env.Shared.Builder.FreshId(), None))
                        (mkFuncArrow [payloadTy] (IRTNamed parentName)))
        | None when env.AmbiguousCtors.ContainsKey name ->
            Error (AmbiguousImport ("constructor", name, env.AmbiguousCtors[name]))
        | None -> Error (UnboundVariable name)

and inferQualifiedCall (env: TypeEnv) (n: string) (field: string) (expr: Expr) (qualFuncE: Expr) (args: Expr list) : TypeResult<TypedExpr> =
    // ONE CALL PATH. A module-qualified callee (`M.f(x)`, `plot.contourf`,
    // a qualified ARRAY read `Geo.w(i)`) is the unqualified application
    // of the name the import registered (`alias.name`, DeclImport), so it
    // is rewritten to exactly that and re-enters the general ExprApp arm:
    // default fill, factory flattening, partial application, the arity
    // lift, where-conjunct discharge, dispatchAppOrIndex and the call
    // judgment are then the SAME code for both spellings. (This arm used
    // to build the node itself and inherited none of that seam's checks:
    // units, `mut`, extents, co-iteration, arity and array indexing were
    // all skipped, and every fix was a second copy here.) The declaration
    // facts those checks read by name ride the import under the same
    // `alias.name` key (TypeModuleExport.Callees).
    let qualName = $"{n}.{field}"
    inferExpr env { expr with Kind = ExprKind.ExprApp ({ qualFuncE with Kind = ExprKind.ExprVar qualName }, args) }

// ---- __display_unit_label(x): elaboration-time unit/quantity label ----
// Collapses to a STRING LITERAL naming the operand's unit signature: the
// quantity's nominal name when it carries one, the structural dims
// rendering otherwise, "" when bare. Arrays answer for their ELEMENT
// units (the axis-label use case). No typed/IR node survives -- both
// lanes see an ordinary string literal, so parity is definitional.
and inferDisplayUnitLabel (env: TypeEnv) (e: Expr) : TypeResult<TypedExpr> =
    inferExpr env e |> Result.map (fun tE ->
        let sigOf =
            match env.Shared.Subst.Resolve tE.Type with
            | ArrayElem at -> IR.getUnits (env.Shared.Subst.Resolve at.ElemType)
            | resolved -> IR.getUnits resolved
        let label =
            match sigOf with
            | Some u ->
                (match u.Nominal with
                 | Some n -> n
                 | None ->
                     let norm = unitNormalize u
                     if Map.isEmpty norm.Dims then "" else ppUnitSig norm)
            | None -> ""
        mkTyped (TExprLit (LitString label)) (IRTScalar ETString))

// ---- TREE VIEW COMPOSITION: `T((p))((q))` is `T((p ++ q))` ----
// The nested-view identity, discharged as a pure SURFACE rewrite performed
// BEFORE either application is typed. The landed single-path fold then does
// all the work, so the identity holds by construction rather than by a
// second code path agreeing with the first, and the intermediate never
// needs a type at all.
//
// Deliberately syntactic. This phase ships no subtree VALUE -- an escaping
// view would need a real runtime object (pointer + length) and a new IR node
// in both lanes -- so the ONLY way two applications can compose is
// textually, which is exactly what this arm recognises. `let sub = T((1))`
// still refuses through the ordinary fold ("must end at a leaf"), because
// there is no second application to splice.
//
// Guarded on the INNER head resolving to a sole-tree-slotted array, so no
// other curried-application form is disturbed: dimensional currying on
// ordinary arrays, factory chains and partial application all fall through
// untouched.
// The whole condition rides in the guard, so this arm is total once entered.
// `treeViewSpine` is defined only for a spine of SINGLE-argument groups over
// a sole-tree-slotted base, and the non-empty `prior` requires at least two
// groups -- so `T((0, 1))` (one group) falls straight through to the
// ordinary dispatch and the landed fold, and `let sub = T((1))` still
// refuses there with "must end at a leaf". Nothing else curried is
// disturbed: dimensional currying on ordinary arrays, factory chains and
// partial application never satisfy the base predicate.
and inferTreeViewComposition (env: TypeEnv) (func: Expr) (outerArg: Expr) (expr: Expr) : TypeResult<TypedExpr> =
    // A path fragment is a tuple of coordinates, or a bare scalar -- the
    // parser has no 1-tuple form, so `T((0))` is a parenthesized scalar and
    // arrives here as the one-coordinate fragment.
    let fragment (e: Expr) : Expr list =
        match e.Kind with
        | ExprKind.ExprTuple comps -> comps
        | _ -> [ e ]
    (match treeViewSpine env func with
     | Some (baseExpr, prior) ->
         let groups = prior @ [ outerArg ]
         let sp = mergeSpan (List.head groups).Span (List.last groups).Span
         let spliced = mkExpr sp (ExprTuple (groups |> List.collect fragment))
         inferExpr env (mkExpr expr.Span (ExprApp (baseExpr, [ spliced ])))
     | None -> Error (InternalErr "unreachable: tree view spine guard"))

/// A call of a block's generic function with an ARRAY (or a value of an enclosing function's generic type, which
/// an instance may make one) in an open parameter's place: the function's array variant as the head, and the typed
/// arguments. The variant is typed at the first such call and kept; None leaves the call as it is.
and private nestedArrayCall (env: TypeEnv) (tFunc: TypedExpr) (args: Expr list) : (TypedExpr * TypedExpr list) option =
    match tFunc.Kind, env.Shared.Subst.Resolve tFunc.Type with
    | TExprVar (name, vid, _), FuncElem (paramTys, _)
            when env.Shared.NestedVariantMakers.ContainsKey vid
                 && args.Length = paramTys.Length
                 && not (args |> List.exists (fun a -> a.Kind.IsExprLambda || a.Kind.IsExprWildcard))
                 && not (paramTys |> List.exists (fun t ->
                            match env.Shared.Subst.Resolve t with FuncElem _ | IRTPoly _ -> true | _ -> false)) ->
        let resolved (t: IRType) = IR.stripUnits (env.Shared.Subst.Resolve t)
        let takesArray (p: IRType) (a: TypedExpr) =
            match resolved p, resolved a.Type with
            | IRTInfer pid, ArrayElem _ -> (env.Shared.Subst.GetArityConstraint pid).IsNone
            | IRTInfer pid, IRTInfer aid ->
                (env.Shared.Subst.GetArityConstraint pid).IsNone && env.Shared.Subst.IsPolymorphicId aid
            | _ -> false
        (match args |> List.map (inferExpr env) |> sequenceResults with
         | Ok tArgs when List.exists2 takesArray paramTys tArgs ->
             (match env.Shared.NestedArrayVariants.TryGetValue vid with
              | true, made -> Some made
              | _ ->
                  let made = env.Shared.NestedVariantMakers[vid] ()
                  made |> Option.iter (fun b -> env.Shared.NestedArrayVariants[vid] <- b)
                  made)
             |> Option.map (fun b -> ({ tFunc with Kind = TExprVar (name, b.VarId, None); Type = b.Type }, tArgs))
         | _ -> None)
    | _ -> None

and inferGeneralApp (env: TypeEnv) (func: Expr) (args: Expr list) (expr: Expr) : TypeResult<TypedExpr> =
    // CHAINED FACTORY SUGAR first: `f(x)(a : q1)(b : q2)` flattens to
    // the single call `f(x, a : q1, b : q2)` when the base is a
    // defaults-carrying function and every trailing-application arg is
    // quantity-tagged. Everything below then sees the flat call.
    let func, args =
        match tryFlattenFactoryChain env func args with
        | Some (baseFn, flatArgs) -> (baseFn, flatArgs)
        | None -> (func, args)
    // DEFAULT PARAMETER FILL + by-nominal routing: must run BEFORE the
    // partial-application eta-expansion below -- for a defaults-carrying
    // callee, omitting a trailing argument means "use the default", not
    // "curry". Calls with fewer than the REQUIRED count (and `_`
    // placeholders) fall through to the existing partial-application
    // machinery unchanged; invalid routing errors here.
    match tryFillDefaultArgs env expr.Span func args with
    | Some (Ok rewritten) -> inferExpr env rewritten
    | Some (Error e) -> Error e
    | None ->
    // A LAMBDA LITERAL APPLIED DIRECTLY -- `(lambda(f, x) -> f(x))(g, 2.0)`
    // -- is typed from its ARGUMENTS first: an unannotated parameter that
    // receives a function or an array takes the argument's type before
    // the body is inferred, exactly as `let f = g in ...` would.
    //
    // In the other order the parameter is an open variable while the body
    // is checked, and applying an open variable decides nothing (`f(x)` is
    // a call or an array read, and dispatchAppOrIndex rightly refuses to
    // guess), so the body's result stayed a fresh variable no use ever
    // closed: a generic `g` reached IR validation unspecialized (BL6001),
    // and an ARRAY argument -- `(lambda(a, i) -> a(i))(xs, 1)`, even the
    // identity `(lambda(a) -> a)(xs)` -- had its parameter defaulted to a
    // scalar and was refused as a rank mismatch (BL3001).
    //
    // Scalar arguments seed nothing: a scalar parameter is already settled
    // by its body (`x * 2.5`), and the call judgment then coerces a literal
    // argument against it as before. Only the shapes the body could not
    // otherwise learn (function, array) are seeded.
    match func.Kind with
    | ExprKind.ExprLambda (parms, whereClause, body)
            when parms.Length = args.Length
                 && parms |> List.exists (fun p -> p.Type.IsNone && p.Default.IsNone)
                 && not (args |> List.exists _.Kind.IsExprWildcard) ->
        args |> List.map (inferExpr env) |> sequenceResults |> Result.bind (fun tArgs ->
            // Do two parameters meet as the operands of one arithmetic or comparison
            // operator, or of a two-operand intrinsic? Then they share a width.
            let meet (p: string) (q: string) =
                let free (e: Expr) = collectFreeVars Set.empty e
                let mutable found = false
                Blade.Unfold.mapExprPre (fun x ->
                    (match x.Kind with
                     | ExprKind.ExprBinOp (_, (OpAdd | OpSub | OpMul | OpDiv | OpMod | OpEq | OpNeq | OpLt | OpLe | OpGt | OpGe | OpMath2 _), l, r) ->
                         let l, r = free l, free r
                         if (l.Contains p && r.Contains q) || (l.Contains q && r.Contains p) then found <- true
                     | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar name }, args) when isBinaryIntrinsic name ->
                         if args |> List.exists (fun a -> (free a).Contains p) && args |> List.exists (fun a -> (free a).Contains q) then found <- true
                     | _ -> ())
                    None) body |> ignore
                found
            // A literal argument decides its parameter's width unless the body joins
            // that parameter to a FIXED argument's of the same class and another
            // width: it then stays open and adapts (formalism 2.4, G288).
            let linkedElsewhere (p: LambdaParam) (a: TypedExpr) =
                match literalOnlyElem env.Shared.Subst a with
                | Some le ->
                    List.zip parms tArgs |> List.exists (fun (q, other) ->
                        q.Name <> p.Name
                        && (match literalOnlyElem env.Shared.Subst other, IR.stripUnits (env.Shared.Subst.Resolve other.Type) with
                            | None, IRTScalar et -> litClassOf et = litClassOf le && et <> le
                            | _ -> false)
                        && meet p.Name q.Name)
                | None -> false
            let seeds =
                List.zip parms tArgs |> List.map (fun (p, a) ->
                    if p.Type.IsSome || p.Default.IsSome then None
                    elif linkedElsewhere p a then None
                    else
                        match env.Shared.Subst.Resolve a.Type with
                        | FuncElem _ | ArrayElem _ -> Some a.Type
                        // G275: a FIXED numeric scalar argument (not a
                        // literal: that adapts, and binds the parameter at
                        // the call, dispatchAppOrIndex's lambdaHead) decides
                        // the parameter before the body is typed, as the one
                        // call of a lambda written where it is applied
                        // (formalism 4.3: its first use decides). Left open,
                        // the parameter fell to zonk's Float64 default and
                        // the call converted the argument: `(lambda(x) -> x /
                        // 2)(Int64(7))` computed 3.5.
                        | t when (match IR.stripUnits t with
                                  | IRTScalar (ETInt32 | ETInt64 | ETNat32 | ETNat64 | ETFloat32 | ETFloat64 | ETComplex64 | ETComplex128) -> true
                                  | _ -> false) -> Some a.Type
                        // A tuple that holds a quantity: its members' units are the body's to compute with. (The
                        // type of a literal in it is left open here, as that of every tuple is without units.)
                        | IRTTuple _ when not (Map.isEmpty env.Units) && (argumentTree env a).Any (fun u -> not u.Open) ->
                            let rec ofMember (m: TypedExpr) : IRType =
                                match m.Kind, env.Shared.Subst.Resolve m.Type with
                                | TExprTuple parts, IRTTuple _ when not m.IdentityBoundary -> IRTTuple (List.map ofMember parts)
                                | _, t when (literalOnlyElem env.Shared.Subst m).IsSome && (IR.getUnits t).IsNone -> env.Shared.Subst.Fresh ()
                                | _, t -> t
                            Some (ofMember a)
                        // An abstract array still open inside a generic
                        // body (`xs: T^1`): the variable itself, rank pin
                        // and all, so the body reads it as an array.
                        | IRTInfer id
                        | IRTUnitAnnotated (IRTInfer id, _) ->
                            (match env.Shared.Subst.GetArityConstraint id with
                             | Some k when k >= 1 -> Some a.Type
                             | _ -> None)
                        | _ -> None)
            // inferExpr's entry bookkeeping for the head node, which is
            // typed here rather than through inferExpr.
            if func.Span.StartLine > 0 then setCurrentExprSpan func.Span
            // (its parameters are a lambda value's, decided by this one
            // call: a literal beside one takes the width the call gives it,
            // SharedTables.LetLambdaParamVars)
            env.Shared.PendingLetLambda.Value <- true
            let tLamR = inferLambdaSeeded env parms whereClause body seeds
            env.Shared.PendingLetLambda.Value <- false
            tLamR
            |> Result.map (fun te ->
                if te.Span.StartLine = 0 && func.Span.StartLine > 0 then { te with Span = func.Span } else te)
            |> Result.bind (fun tLam ->
                intoParameterScales env tLam tArgs |> Result.bind (dispatchAppOrIndex env tLam) |> Result.bind (stampValueCall env)))
    | _ ->
    inferCallee env func |> Result.bind (fun tFunc ->
    // A block's generic function handed an array: a call of its array variant.
    let tFunc, variantArgs =
        match nestedArrayCall env tFunc args with
        | Some (head, tArgs) -> head, Some tArgs
        | None -> tFunc, None
    // Prefix partial application (formalism 6.2.3): applying an n-ary
    // FUNCTION to 0 < k < n args eta-expands to a lambda over the
    // residual params -- lambda(__pa..) -> f(a1..ak, __pa..) -- so the
    // residual value rides the entire existing lambda pipeline
    // (inferLambda captures, lowerTypedLambda lifting, std::function
    // value emission, resolveCallable kernel wrappers). The FuncElem
    // guard keeps arrays on their own dimensional-currying path below.
    // Bound args are inlined into the lambda body (each appears exactly
    // once), so they re-evaluate per call of the residual and their
    // free locals become ordinary lambda captures -- the same semantics
    // as a user-written lambda. `func` is inferred a second time inside
    // the body; inference of an application head is pure, so the
    // discarded detection pass above costs nothing.
    // A Poly<T^r> pack param makes the arrow variadic: its declared
    // param count says nothing about legal call-site arg counts, so
    // both the placeholder desugar and the under-application
    // eta-expansion must stand down (monomorphization owns those calls).
    let hasPolyParam (paramTys: IRType list) =
        paramTys |> List.exists (fun t -> (env.Shared.Subst.Resolve t).IsIRTPoly)
    match env.Shared.Subst.Resolve tFunc.Type with
    // Single `_` placeholder (formalism 6.2.3): one hole in an
    // otherwise-full application binds every other parameter and
    // leaves the hole's parameter free -- f(_, b) == lambda(x) -> f(x, b).
    // FuncElem-gated: array wildcard-indexing (the 4.5 currying table,
    // where MULTIPLE holes are legal) stays on the ArrayElem path.
    | FuncElem (paramTys, retTy) when not (hasPolyParam paramTys) && args |> List.exists _.Kind.IsExprWildcard ->
        let wildPositions =
            args |> List.mapi (fun i a -> (i, a))
                 |> List.choose (fun (i, a) -> match a.Kind with ExprKind.ExprWildcard -> Some i | _ -> None)
        if wildPositions.Length > 1 then
            Error (InvalidApplicationErr "function partial application takes a single `_` placeholder only (formalism 6.2.3) -- bind the rest with prefix partial application or a lambda")
        elif args.Length <> paramTys.Length then
            Error (PlaceholderNeedsAllBound (args.Length, paramTys.Length))
        else
            let wildPos = wildPositions.Head
            let uid = env.Shared.Builder.FreshId()
            let name = $"__pa{uid}_w"
            let newArgs = args |> List.mapi (fun i a -> if i = wildPos then inheritSpan a (ExprVar name) else a)
            inferLambda env [{ Name = name; Type = None; Default = None; NameSpan = noSpan }] None (inheritSpan func (ExprApp (func, newArgs)))
            |> Result.bind (fun tLam ->
                // Pinned against an INSTANTIATED copy of the callee's
                // signature, like every call: the lambda's body call now
                // returns the call's own instance, and unifying that with
                // the declaration's shared return would bind the
                // declaration itself to this one use.
                let quantified, _ = calleeQuantifier env tFunc
                let pinTys, _ = instantiateOpenVars env.Shared.Subst quantified [paramTys[wildPos]; retTy]
                unify env.Shared.Subst tLam.Type (mkFuncArrow [pinTys[0]] (pinTys[1]))
                |> Result.map (fun () -> tLam))
    | FuncElem (paramTys, retTy) when not (hasPolyParam paramTys) && not args.IsEmpty && args.Length < paramTys.Length ->
        inferPrefixPartial env func args tFunc paramTys retTy []
    | _ ->
        // A LAMBDA LITERAL MEETS A DECLARED ARROW SLOT -- `ap(lambda(v) ->
        // reduce(v * 2.0, (+)), xs)` against `ap(f: (Float64^1) -> Float64,
        // ..)`. The lambda is CHECKED against the slot, not inferred and
        // compared afterwards: its unannotated parameters take the slot's
        // parameter types before its body is typed (inferLambdaSeeded), as
        // a directly applied lambda's take its arguments'. In the other
        // order `v` was an open variable while the body was typed, so
        // whatever the body did to it decided its kind: arithmetic made it
        // a scalar (`reduce(v * 2.0, ..)` refused, `v * 2.0` emitted as a
        // `double` lambda g++ could not pass as the declared
        // `std::function<double(Array<double, 1>)>`), and an application
        // `v(0)` fell to the function reading. The slot types come from an
        // INSTANTIATED copy of the callee's signature (one per call, shared
        // by every lambda argument of it), as at every call, so a generic
        // `(T^1) -> T` is never bound to this one use. The call's OTHER
        // arguments are typed first and a fully known one teaches the copy
        // (`apg(lambda(v) -> reduce(v, (+)), [1, 2, 3])` makes `T` Int64
        // before the lambda's body is typed, not after it zonk-defaulted to
        // Float64). An annotated parameter keeps its annotation
        // (inferLambdaFull ignores its seed), and a lambda whose parameter
        // count differs from the slot's is seeded by position: its body
        // types as far as it can, and the call judgment refuses the
        // mismatch at the argument, naming the declared arrow.
        let slotCopies : IRType list option =
            let synthesized =
                match func.Kind with
                | ExprKind.ExprVar fname -> env.Shared.Builder.IsCompilerName fname
                | _ -> false
            let hasLambdaArg = args |> List.exists (fun a -> a.Kind.IsExprLambda || a.Kind.IsExprApp)
            match env.Shared.Subst.Resolve tFunc.Type with
            | FuncElem (paramTys, _)
                    when hasLambdaArg && not synthesized && not (hasPolyParam paramTys)
                         && args.Length <= paramTys.Length
                         && not (paramTys |> List.exists (fun t -> (env.Shared.Subst.Resolve t).IsIRTTuple)) ->
                let quantified, _ = calleeQuantifier env tFunc
                Some (fst (instantiateOpenVars env.Shared.Subst quantified paramTys))
            | _ -> None
        let lambdaSeeds (copies: IRType list) (i: int) : IRType option list =
            match List.tryItem i copies |> Option.map env.Shared.Subst.Resolve with
            | Some (FuncElem (slots, _)) ->
                slots |> List.map (fun s ->
                    match env.Shared.Subst.Resolve s with
                    // An open slot says nothing a fresh variable would
                    // not -- unless it is a `T^k` (an exact rank: the
                    // parameter is an array).
                    | IRTInfer id
                    | IRTUnitAnnotated (IRTInfer id, _) ->
                        (match env.Shared.Subst.GetArityConstraint id with
                         | Some k when k >= 1 -> Some s
                         | _ -> None)
                    | _ -> Some s)
            | _ -> []
        let seededLambda (copies: IRType list) (i: int) (a: Expr) =
            match a.Kind with
            | ExprKind.ExprLambda (parms, whereClause, body) ->
                let seeds = lambdaSeeds copies i
                if seeds |> List.exists Option.isSome then
                    if a.Span.StartLine > 0 then setCurrentExprSpan a.Span
                    inferLambdaSeeded env parms whereClause body seeds
                    |> Result.map (fun te ->
                        if te.Span.StartLine = 0 && a.Span.StartLine > 0 then { te with Span = a.Span } else te)
                else inferExpr env a
            | ExprKind.ExprApp _ ->
                match List.tryItem i copies with
                | Some (FuncElem _ as slot) -> checkExpr env slot a
                | _ -> inferExpr env a
            | _ -> inferExpr env a
        let inferredArgs : TypeResult<TypedExpr list> =
            match slotCopies with
            | _ when variantArgs.IsSome -> Ok variantArgs.Value
            | None -> args |> List.map (inferExpr env) |> sequenceResults
            | Some copies ->
                let others =
                    args |> List.mapi (fun i a ->
                        let contextualPartial =
                            a.Kind.IsExprApp
                            && (match List.tryItem i copies |> Option.map env.Shared.Subst.Resolve with
                                | Some (FuncElem _) -> true | _ -> false)
                        if a.Kind.IsExprLambda || contextualPartial then Ok None
                        else
                            // A rand draw passed to a parameter declared Float32 / Float64 takes that width (D4: the
                            // context decides a draw's width, as a literal's).
                            let argEnv =
                                match a.Kind, List.tryItem i copies with
                                | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar fn }, _), Some slot
                                        when fn.StartsWith "__rand_" && not (fn.StartsWith "__rand_categorical")
                                             && fn <> "__rand_sample_at" && fn <> "__rand_guard" && (lookupVar fn env).IsNone ->
                                    { env with RandContextWidth = randContextElem env slot }
                                | _ -> env
                            inferExpr argEnv a |> Result.map Some)
                    |> sequenceResults
                others |> Result.bind (fun others ->
                    // Only a CLOSED argument teaches its copy: unifying
                    // binds nothing but this call's fresh copy variables.
                    // (The judgment still judges every pair.)
                    List.zip others (List.truncate others.Length copies)
                    |> List.iter (fun (o, c) ->
                        match o with
                        | Some ta when Set.isEmpty (freeInferVars env.Shared.Subst (env.Shared.Subst.Resolve ta.Type)) ->
                            unify env.Shared.Subst c ta.Type |> ignore
                        | _ -> ())
                    List.zip args others
                    |> List.mapi (fun i (a, o) ->
                        match o with
                        | Some ta -> Ok ta
                        | None -> seededLambda copies i a)
                    |> sequenceResults)
        inferredArgs |> Result.bind (fun tArgs ->
            // Call-site constraint DISCHARGE: if the callee declared custom
            // where-clause conjuncts (e.g. PPL's `indep(a, b)`), the caller
            // must prove them for the actual arguments -- each registered
            // handler gets the callee's conjunct args plus a provenance
            // oracle mapping callee param names to the actuals' provenance.
            let dischargeErr =
                match func.Kind with
                | ExprKind.ExprVar fname ->
                    // The declaration this call RESOLVES to (binder id),
                    // not whatever last declared the name.
                    match defaultsKeyOfName env fname |> Option.map env.Shared.FuncConstraints.TryGetValue with
                    | Some (true, (paramNames, conjuncts)) ->
                        let provOf (pname: string) : Set<string> =
                            match List.tryFindIndex ((=) pname) paramNames with
                            | Some i when i < args.Length -> provenanceOfSurface env (args[i])
                            | _ -> Set.empty
                        conjuncts |> List.tryPick (fun (cname, cargs) ->
                            Blade.Constraints.lookupConstraint cname
                            |> Option.bind (fun h ->
                                match h.Discharge fname cargs provOf with
                                | Ok () -> None
                                | Error msg -> Some msg))
                    | _ -> None
                | _ -> None
            match dischargeErr with
            | Some msg -> Error (ConstraintErr msg)
            | None ->
                // (A declared GENERIC function passed as an argument is a USE of it,
                // typed at its own copy of the signature by inferExpr. The call
                // judgment decides the copy with the callee's, genericUseCopiesOf
                // (gap G804), or a later use of the result does, `keep(dbl)(4)`.)
                match liftedSubscript env expr.Span func args tFunc tArgs with
                | ValueSome read -> read
                | ValueNone ->
                    atPassedScales env tFunc args tArgs |> Result.bind (intoParameterScales env tFunc)
                    |> Result.bind (dispatchAppOrIndex env tFunc) |> Result.bind (stampValueCall env)))

/// A SUBSCRIPT BY AN ARRAY OF POSITIONS (decision L2, formalism 4.3): `v(1..3)`, `v(ix)`, `M(1..3, 0..2)`,
/// `M(ix, 0)`. An array is a function of its index, and a range is a rank-1 array, so this is the read lifted
/// over it: a copy, what `method_for(1..3) <@> lambda(i) -> v(i) |> compute` stores. Several arrays make one
/// axis each, in order, beside each other and not walked together.
/// A stretch of the last dense axis written, `v(lo..hi)` or `M(i, lo..hi)`, is `subset` of what the subscripts
/// before it leave: the same cells, copied as a run, and whole rows where axes follow. ValueNone: no subscript is
/// an array, or the head is none.
and private liftedSubscript (env: TypeEnv) (at: Span) (func: Expr) (args: Expr list) (tFunc: TypedExpr) (tArgs: TypedExpr list) : TypeResult<TypedExpr> voption =
    let subst = env.Shared.Subst
    let isArray (t: TypedExpr) =
        match IR.stripUnits (subst.Resolve t.Type) with
        | ArrayElem _ -> true
        | IRTInfer v -> (match subst.GetArityConstraint v with Some k -> k >= 1 | None -> false)
        | _ -> false
    let positions = tArgs |> List.map isArray
    if not (List.contains true positions) || not (isArray tFunc) then ValueNone
    else
    materializeArityVar env tFunc "a subscript"
    match IR.stripUnits (subst.Resolve tFunc.Type) with
    | ArrayElem arr ->
        let mk = mkExpr at
        // What stands outside the map runs once: anything but a name, a literal or a range is given a name.
        let held = ResizeArray<Stmt>()
        let hold (e: Expr) =
            match e.Kind with
            | ExprKind.ExprVar _ | ExprKind.ExprLit _ | ExprKind.ExprDotDot _ | ExprKind.ExprRange _ | ExprKind.ExprQualified _ -> e
            | _ ->
                let name = $"__sub{env.Shared.Builder.FreshId()}"
                held.Add (StmtLet { Mutability = BindLet; Pattern = mkPat e.Span (PatternKind.PatVar name); Type = None; Value = e })
                inheritSpan e (ExprKind.ExprVar name)
        let func = hold func
        let args = args |> List.map hold
        let plain (ix: IRIndexType) = ix.Rank = 1 && ix.Symmetry = SymNone && ix.IxKind = IxKPlain && not (slotIsEnumIdx env ix)
        let stretch =
            match List.last args with
            | { Kind = ExprKind.ExprDotDot _ } as range
                    when not arr.IsVirtual && not (List.contains true (List.take (args.Length - 1) positions))
                         && args.Length <= arr.IndexTypes.Length && List.forall plain arr.IndexTypes -> Some range
            | _ -> None
        let read =
            match stretch with
            | Some range ->
                let before = List.take (args.Length - 1) args
                let source = if before.IsEmpty then func else mk (ExprKind.ExprApp (func, before))
                mk (ExprKind.ExprSubset (source, 0, range))
            | None ->
                // The positions are the author's, though no name of theirs holds one: the read is checked as `v(i)` in a
                // written loop is (BL8006), and a plain integer into a named axis is told (BL4003). A stretch's own
                // positions are checked too and need no cast (isSynthesizedIndex).
                let name i =
                    match args[i].Kind with
                    | ExprKind.ExprDotDot _ -> $"{stretchPositionPrefix}{i}"
                    | _ -> $"__pos{i}"
                for i in 0 .. args.Length - 1 do
                    if positions[i] then env.Shared.Builder.WrittenReservedNames.Add (name i) |> ignore
                let cell = args |> List.mapi (fun i a -> if positions[i] then inheritSpan a (ExprKind.ExprVar (name i)) else a)
                let parms : LambdaParam list =
                    positions |> List.indexed |> List.filter snd
                    |> List.map (fun (i, _) -> { Name = name i; Type = None; Default = None; NameSpan = noSpan })
                let loop = mk (ExprKind.ExprMethodFor (List.zip args positions |> List.filter snd |> List.map fst))
                let kernel = mk (ExprKind.ExprLambda (parms, None, mk (ExprKind.ExprApp (func, cell))))
                mk (ExprKind.ExprCompute (mk (ExprKind.ExprBinOp (Elementwise, OpApply, loop, kernel))))
        // The positions the program fixes, against the lengths it fixes: refused here, as a subset's are.
        let outside =
            if stretch.IsSome || arr.IndexTypes.Length <> tArgs.Length then None
            else
                List.zip tArgs arr.IndexTypes |> List.indexed |> List.tryPick (fun (d, (a, ix)) ->
                    match a.Kind, subscriptStaticExtent env ix with
                    | TExprDotDot ({ Kind = TExprLit (LitInt lo) }, { Kind = TExprLit (LitInt hi) }), Some n when lo < 0L || hi > n ->
                        Some (args[d], SubsetOutOfRange (lo, hi, d, Some n))
                    | _ -> None)
        match outside with
        | Some (a, e) ->
            if a.Span.StartLine > 0 then setCurrentExprSpan a.Span
            ValueSome (Error e)
        | None when args |> List.exists _.Kind.IsExprWildcard ->
            ValueSome (Error (SubscriptIsArray "an array whose other axes are left free with `_`"))
        | None ->
            ValueSome (inferExpr env (if held.Count = 0 then read else mk (ExprKind.ExprBlock (List.ofSeq held, Some read))))
    | _ -> ValueNone

/// The object of `obj.name`, inferred. A bare name that is bound to nothing is
/// most often a module's (`st.std` after `import stats as st`), so its error says
/// what is wrong with the QUALIFIED name; a missing member is reported at the
/// whole access (`access`), an unknown qualifier where it was, at the qualifier.
and inferQualifierOrObject (env: TypeEnv) (access: Span) (obj: Expr) (name: string) : TypeResult<TypedExpr> =
    match inferExpr env obj with
    | Error (UnboundVariable n) when (match obj.Kind with ExprKind.ExprVar m -> m = n | _ -> false) ->
        let refusal = unboundQualifierError env n name
        relocateErrorSpan refusal (if refusal.IsUnknownMemberErr then access else obj.Span)
        Error refusal
    | r -> r

and inferFieldAccess (env: TypeEnv) (obj: Expr) (expr: Expr) (field: string) : TypeResult<TypedExpr> =
    inferQualifierOrObject env expr.Span obj field |> Result.bind (fun tObj ->
        // Re-stamp the WHOLE access's span: inferExpr on the object just
        // stamped the innermost leaf ('sample' in `sample.vars.xdim`),
        // which is not where the bad name is.
        if expr.Span.StartLine > 0 then setCurrentExprSpan expr.Span
        // A miss on a struct, or a read of a value that has no fields, is
        // BL3018; Ok None is an object whose type is still open.
        structFieldAccess env tObj.Type field |> Result.map (fun hit ->
            let (fieldTy, fieldIdx) =
                match hit with
                | Some (ty, idx) -> (ty, idx)
                | None -> (env.Shared.Subst.Fresh(), 0)
            mkTyped (TExprField (tObj, field, fieldIdx)) fieldTy))

// ---- If-then-else ----
and inferIfExpr (env: TypeEnv) (cond: Expr) (thenBr: Expr) (elseBr: Expr) : TypeResult<TypedExpr> =
    inferExpr env cond |> Result.bind (fun tCond ->
    // The condition IS a Bool -- the rule every other predicate position
    // (guards, `while`, the static evaluator) already enforces. Left
    // unchecked, `if 1 then ...` compiled through C++ truthiness and an
    // ARRAY condition reached the emitter as an IRArrayLit it has no
    // rule for. ONE exemption: the recursive-array desugar's stop-ordinal
    // update `if __grd_x then n else stop` conditions on the `while`
    // guard's value, and inferRecArray's own check of that value owns
    // the diagnostic (it names the array and says what a guard is);
    // checking here first would replace it with a bare type mismatch.
    let isRecArrayGuardVar =
        match cond.Kind with
        | ExprKind.ExprVar n -> n.StartsWith "__grd_" && env.Shared.Builder.IsCompilerName n
        | _ -> false
    (if isRecArrayGuardVar then Ok ()
     else unify env.Shared.Subst (IRTScalar ETBool) tCond.Type) |> Result.bind (fun () ->
    inferExpr env thenBr |> Result.bind (fun tThen ->
    inferExpr env elseBr |> Result.bind (fun tElse ->
        // ROUND 6: a literal-only branch takes the other branch's WIDTH
        // within its class (adaptLiteralPeers) -- never its class, so the
        // rule below still refuses `if c then 2.5 else 10`.
        // R29: one peer judgment for every join (adaptLiteralPeersChecked):
        // a literal-only branch that does not fit the other branch's
        // width is BL3020 at the literal.
        // (adaptArmPeers: array and tuple literals too, cell by cell and
        // component by component.)
        adaptArmPeers env [ tThen; tElse ]
        |> Result.bind (fun adapted ->
        let tThen, tElse =
            match adapted with
            | [ a; b ] -> a, b
            | _ -> tThen, tElse
        // (an `if` value is kept: a range in an arm is the array of its positions, G1150)
        storeRange env (fun () -> "the then-branch of this `if`") None tThen |> Result.bind (fun tThen ->
        storeRange env (fun () -> "the else-branch of this `if`") None tElse |> Result.bind (fun tElse ->
        // THE BRANCHES MUST ALREADY SHARE A TYPE. Blade has explicit
        // numeric casts (`Float64(n)`), and those are the one licensed
        // widening pathway: an implicit promotion here would convert a
        // value the source never asked to convert, at a site whose whole
        // job is to choose between two values. Refusing is also what
        // makes the two lanes agree -- an accepted mixed pair would be
        // widened by the C++ ternary, which the interpreter cannot see.
        //
        // This result used to be DISCARDED and the node typed from the
        // then-branch, so acceptance depended on branch order: one order
        // emitted a silently-widening ternary and the other died in g++
        // as a narrowing conversion, with no Blade diagnostic either way.
        //
        // A numeric literal adapts here only in WIDTH (above): its CLASS is
        // never changed by a branch, so the `10` in `if c then 2.5 else 10`
        // stays an integer and the pair is refused -- write `10.0`.
        // Width adaptation is symmetric (either branch order gives the
        // same answer), so the order-dependence above cannot return.
        //
        // And the branches must share their STATIC EXTENTS, which unify
        // does not compare: the node is typed from the then-branch, so an
        // else-branch of a different literal length would be read at the
        // then-branch's length -- `nan`s past a short buffer. Same shared
        // refinement as every ascription seam (`staticExtentClash`).
        convertedArm env [ tThen ] tElse |> Result.bind (fun tElse ->
        let unitLeftOpen = armUnitsOpen env tThen.Type tElse.Type
        (if unitLeftOpen then unify env.Shared.Subst (stripUnitsDeep env.Shared.Subst tThen.Type) (stripUnitsDeep env.Shared.Subst tElse.Type)
         else unify env.Shared.Subst tThen.Type tElse.Type)
        |> withUnifyContext "the branches of this `if` (then-branch vs else-branch)"
        |> Result.bind (fun () ->
            match staticExtentClash env.Shared.Subst tThen.Type tElse.Type with
            | Some (d, e, a) ->
                if elseBr.Span.StartLine > 0 then setCurrentExprSpan elseBr.Span
                Error (ExtentAscribeMismatch ("the else-branch of this `if` (against the then-branch)", d + 1, e, a))
            | None when (keptIndexClash env tThen.Type tElse.Type).IsSome ->
                if elseBr.Span.StartLine > 0 then setCurrentExprSpan elseBr.Span
                Error (TypeMismatchErr $"the branches of this `if` are over two index types: in the else-branch, {(keptIndexClash env tThen.Type tElse.Type).Value}. Choose the mask first and filter once, or fold each array in its own branch")
            | None ->
                let tElse = compareStatedLengths env "the then-branch of this `if` has" tThen.Type tElse
                let chosen = if unitLeftOpen then IR.unitAnnotate (stripUnitsDeep env.Shared.Subst tThen.Type) unitOpen else tThen.Type
                Ok (compareChosenLengths env "the then-branch of this `if` has" (mkTyped (TExprIf (tCond, tThen, tElse)) chosen)))))))))))

/// Is one of two values chosen between a parameter that writes no unit, still a type variable, and the other a quantity?
/// They are one number, and the parameter's unit stays the call's: bound to the quantity's type, `if x > h then x else h`
/// took no argument in another scale (decision G769). The walk of the finished body judges the units. The result of a
/// recursive call is a type variable too, and nobody's parameter: where every parameter in reach is written, the two are
/// one type, unit and all.
and armUnitsOpen (env: TypeEnv) (a: IRType) (b: IRType) : bool =
    let subst = env.Shared.Subst
    let isOpen (t: IRType) = (subst.Resolve t).IsIRTInfer
    let quantity (t: IRType) =
        match subst.Resolve t with
        | IRTUnitAnnotated (IRTScalar _, _) -> true
        | _ -> false
    let someParameterIsOpen () =
        env.Variables |> Map.exists (fun _ v -> env.Shared.UnwrittenUnitParams.Contains v.VarId && not (freeInferVars subst v.Type).IsEmpty)
    not (Map.isEmpty env.Units) && ((isOpen a && quantity b) || (quantity a && isOpen b)) && someParameterIsOpen ()

/// A value chosen after `earlier` ones, converted into their scale where one of them, or it, has that of an unannotated
/// parameter (decision G769); two written scales are left to be refused.
and convertedArm (env: TypeEnv) (earlier: TypedExpr list) (arm: TypedExpr) : TypeResult<TypedExpr> =
    let unitsOf (e: TypedExpr) = IR.getUnits (env.Shared.Subst.Resolve e.Type) |> Option.filter (fun u -> not u.Open)
    match earlier |> List.tryPick unitsOf, unitsOf arm with
    | Some want, Some have when unitCompatible want have && not (unitSameScale want have) && not (Blade.Constraints.inAdBody ())
                                && arm :: earlier |> List.exists (scaleOfParam env Map.empty) ->
        convertScaleTo env "the values this chooses between" want arm
    | _ -> Ok arm

// ---- Array literal ----
and inferArrayLit (env: TypeEnv) (elems: Expr list) : TypeResult<TypedExpr> =
    // (a row that is a range is the array of its positions, G1150)
    elems |> List.map (inferExpr env >> Result.bind (storeRange env (fun () -> "a row of this array literal") None))
    |> sequenceResults |> Result.bind (inferArrayOfCells env)

/// The literal of cells that are typed already.
and inferArrayOfCells (env: TypeEnv) (cells: TypedExpr list) : TypeResult<TypedExpr> =
    agreeNestedCells env cells
    |> Result.bind (agreeElements env)
    |> Result.bind (fun tElems ->
        let arrTy = inferArrayLitType env.Shared.Builder tElems
        // Rows of unequal lengths are stored at two levels only (RaggedIdx). A deeper nest
        // took the first row's lengths and filled the others with zeros (gap G1141).
        // (A nest that spells a symmetric store is one group, not rows.)
        let rec levels (e: TypedExpr) : int * bool =
            match tryLiteralArrayElements e with
            | Some cs ->
                let below = cs |> List.map (fun c -> (c, levels c))
                let depth = below |> List.map (snd >> fst) |> List.fold max 0
                let lengths = cs |> List.map (tryLiteralArrayElements >> Option.map List.length)
                (depth + 1, below |> List.forall (snd >> snd) && (lengths |> List.distinct |> List.length) <= 1)
            | None -> (0, true)
        let unevenDeeperNest =
            let below = tElems |> List.map levels
            let lengths = tElems |> List.map (tryLiteralArrayElements >> Option.map List.length)
            below |> List.exists (fun (depth, _) -> depth >= 2)
            && (below |> List.exists (snd >> not) || (lengths |> List.distinct |> List.length) > 1)
            && arrTy.IndexTypes |> List.forall (fun ix -> ix.Symmetry = SymNone)
        match tElems |> List.tryFind (fun c -> match IR.stripUnits (env.Shared.Subst.Resolve c.Type) with ArrayElem at -> isFilteredArray at | _ -> false) with
        | Some filtered ->
            if filtered.Span.StartLine > 0 then setCurrentExprSpan filtered.Span
            Error (NotYetSupportedErr "an array literal whose rows are filtered arrays: each holds only the cells its mask or its keys select, so the rows are no axis of one array. Keep them in a tuple.")
        | None ->
        match namedRowExtentClash env arrTy tElems with
        | Some (row, e) ->
            if row.Span.StartLine > 0 then setCurrentExprSpan row.Span
            Error e
        | None when unevenDeeperNest ->
            Error (NotYetSupportedErr "an array literal of three or more levels whose rows have unequal lengths: rows of their own lengths are stored in a literal of two levels (`[[1, 2], [3]]`) only. Make the rows equal, or keep each two-level table in a binding of its own.")
        | None -> Ok (mkTyped (TExprArrayLit (tElems, arrTy)) (mkArrayLike arrTy)))

// ---- Virtual arrays ----
// Iteration-tagging: when the source index type carries a user-named tag
// (e.g., `range<LatIdx>`), the element type is wrapped as Nat<LatIdx>
// rather than bare int64. Iterating the virtual array via method_for
// then yields tagged values to the kernel -- so `range<LatIdx> <@>
// lambda(i) -> A(i)` (where A is `Array<T like LatIdx>`) typechecks
// cleanly under step 5's tag rule without an annotation on i.
// Anonymous index types (`Idx<5>`, etc., Tag=None) and synthetic tags
// (prefixed "__") keep the bare int64 element type, matching gap 1's
// asymmetric treatment of named vs anonymous element-position tags.
and inferRangeExpr (env: TypeEnv) (idxTys: TypeExpr list) (expr: Expr) : TypeResult<TypedExpr> =
    // (`range<CompoundIdx<keep>>` with a static mask over an EnumIdx iterates the EnumIdx of the kept
    // values, the axis of `compound(w, keep)`, decision G1008)
    let idxTys = idxTys |> List.map (keptAxis env)
    // An enumerable constrained domain (`range<R>`, R a `static struct`;
    // docs/plans/structural/06) is routed HERE, ahead of lowering, so a
    // refusal has a code and a table-enumerated domain gets its advisory:
    // the closed-form route visits exactly the solutions; the table
    // route (class B) pays the box once at compile time and iterates the
    // baked keys; neither scans the box at run time.
    let domainSlots =
        idxTys |> List.choose (fun ty ->
            match ty with
            | TyNamed (n, []) ->
                (match Map.tryFind n (Blade.TypeLower.staticEnvOf env).Structs with
                 | Some si when si.IsStatic && (match lookupTypeDef n env with Some (TDIStruct _) -> true | _ -> false) -> Some n
                 | _ -> None)
            | _ -> None)
    domainSlots
    |> List.fold (fun acc n ->
        acc |> Result.bind (fun () ->
            match Blade.StructIdxSpec.domainRoute (Blade.TypeLower.staticEnvOf env) n with
            | Error why -> Error (ConstrainedDomainRefused (n, why))
            | Ok (Blade.StructIdxSpec.DomainTable (_, card, why)) ->
                emitWarning env "BL4010" expr.Span
                    $"range<{n}>: the domain's constraints are not closed-form ({why}), so its {card} solution(s) were enumerated over the whole box at compile time and baked as a key table; the loop visits the solutions only, but the box is capped at {Blade.StructIdxSpec.maxBoxCells} cells. Writing the constraints as linear inequalities on the fields (`i - j <= w`, `abs(i - j) <= w`, `l3 <= l1 + l2`, `m1 + m2 == m_out`) enumerates them in closed form, uncapped"
                Ok ()
            // An EMPTY domain never reaches here: its declaration is BL3040
            // (G537; TypeCheckInferDecl.emptyStaticDomainErr).
            | Ok _ -> Ok ())) (Ok ())
    |> Result.bind (fun () ->
    // A TyHalo slot builds through haloSlotsOf (static-offset validation +
    // interior shrink + "__halowin|" tag) and may SPLICE several slots
    // (nested per-axis offsets); every other slot lowers as before. n-D
    // separable stencils are ranges of halo slots -- one window per slot.
    (idxTys
     |> List.map (fun ty ->
         match ty with
         | TyHalo (innerTy, offsetsExpr) -> haloSlotsOf env innerTy offsetsExpr
         | TyProduct _ -> Ok (lowerIndexTypeList env 0 ty)
         | TyNamed (n, []) when (match lookupTypeDef n env with Some (TDIIndexType (_, _, TyProduct _)) -> true | _ -> false) ->
             Ok (lowerIndexTypeList env 0 ty)
         | _ -> Ok [lowerIndexType env 0 ty])
     |> sequenceResults)
    |> Result.map List.concat
    |> Result.bind (fun idxs -> typed {
    // A CompoundIdx slot (masked product space, formalism 4.5) IS the whole
    // iteration space, so it cannot share a range<> with other index types.
    // Reject range<CompoundIdx<m>, J> HERE at typecheck (EXPECT: typecheck
    // failure) rather than letting it fall through and leak a codegen #error
    // plus a cascade of undeclared-variable errors into the generated C++.
    // A SOLE compound slot (idxs.Length = 1) is fine and passes through.
    let hasCompound =
        idxs |> List.exists _.Extent.IsIRCompoundMask
    let hasSparse =
        idxs |> List.exists _.Extent.IsIRSparseKeys
    // A wreath range slot is the storage refusal's THIRD front-end door
    // (beside the let annotation and the function signature): `range<...>`
    // names an ITERATION space and needs no annotation, so without this the
    // program reaches buildRawLoopLevels' backstop and surfaces as a BL9001
    // internal error -- accurate about the failure, wrong about whose fault
    // it is.
    do! (match idxs |> List.tryFind (fun ix -> ix.Symmetry = SymWreath) with
         | Some ix ->
             Error (OrbitStorageUnsupported (ppOrbitLevels (orbitLevelsOf ix), "range<> iteration slot"))
         | None -> Ok ())
    // The tree twin of the wreath door above, and the same third front-end
    // door: `range<TreeIdx<s>>` names an iteration space with no annotation
    // to catch, so without this the program reaches buildRawLoopLevels'
    // backstop and dies as a BL9001 internal error.
    do! (match idxs |> List.tryPick (fun ix -> match ix with TreeIdxLike r -> Some r | _ -> None) with
         | Some rendered ->
             Error (TreeIdxUnsupported (rendered, "range<> iteration slot"))
         | None -> Ok ())
    // A bad SHAPE reaching a range slot: the marker record never sees an
    // annotation consumer, so surface it here too.
    do! (match idxs |> List.tryPick (fun ix ->
                           if ix.IxKind = IxKErrorTreeBadShape then
                               match ix.Extent with
                               | IRParam (d, _, _) -> Some d
                               | _ -> Some "invalid shape"
                           else None) with
         | Some detail -> Error (TreeIdxShape detail)
         | None -> Ok ())
    // A range slot whose extent never resolved. `range<>` is VIRTUAL: it
    // materializes no object, so codegen takes every bound and every
    // output extent from the slot's own Extent expression -- and a
    // symbolic `IRParam` placeholder has nothing to take. What reached
    // the C++ instead was `__range<i>.extents[0]`, a reference to the
    // operand variable a virtual range deliberately never declares, so
    // the program died in g++ naming a compiler-internal. Same reasoning
    // as the wreath door above: refuse at the seam that can still name
    // the user's own text.
    //
    // Narrowly: a bare NAME that resolved to neither a value nor a type
    // (`lowerExtentExpr`'s ExprVar arm, `lowerIndexType`'s unregistered-
    // `TyNamed` fallback). Three placeholder families are deliberately
    // NOT refused here, because each is resolved by machinery that runs
    // after this seam or reports better elsewhere:
    //   * `__`-prefixed internal sentinels (`__depidx_inner` and kin),
    //     supplied by their own iteration machinery;
    //   * the bad-spec error markers, which carry a spec-specific
    //     diagnostic on the annotation path;
    //   * `"?"`, `lowerExtentExpr`'s fallback for an extent that is an
    //     EXPRESSION it cannot lower structurally rather than an unknown
    //     name. `range<Idx<arity(args)>>` (arity/015) lands here and is
    //     legitimate: the deferred-former unroll rewrites it into an
    //     n-element array literal before codegen, precisely so no
    //     symbolic extent ever reaches a bound (IR.fs, pack former).
    //     Refusing it would reject a working program.
    let unresolvedSlot =
        idxs |> List.tryPick (fun ix ->
            match ix.IxKind, ix.Extent with
            | (IxKErrorIrrepsBadSpec | IxKErrorPgIrrepsBadSpec | IxKErrorRaggedNoPrior), _ -> None
            | _, IRParam (n, _, _) when n <> "?" && not (n.StartsWith "__") -> Some n
            | _ -> None)
    do! (match unresolvedSlot with
         | Some n ->
             Error (StaticValueErr $"range<...>: the extent '{n}' is not known at compile time, and a range has no runtime object to read one from -- it is a virtual iteration space, so its bounds must come from the type. '{n}' names neither a value in scope nor a declared index type. Declare it as an index type (`type {n} = Idx<N>`, then `range<{n}>`), bind it with `let static {n} = N`, or write the extent literally.")
         | None -> Ok ())
    // A dependent or ragged slot: its inner length depends on the row, and no
    // back end walks a VIRTUAL space of such rows (`__range0_a`, an operand
    // nothing declares, was BL9002).
    do! (match idxs |> List.tryFind (fun ix -> ix.IxKind = IxKDep) with
         | Some _ ->
             Error (IndexTypeErr "range<DepIdx<I, f>>: iterating a dependent index without an array over it is not built. Give the pairs as a constrained domain -- `static struct Pairs { i: Int64 in 0 .. n, j: Int64 in 0 .. n } where i + j < n`, then `range<Pairs>` -- or map over an array declared over the dependent index")
         | None -> Ok ())
    if hasCompound && idxs.Length > 1 then
        return! Error (IndexTypeErr "range<CompoundIdx<m>, ...>: a compound range slot cannot be combined with other index types in one range<> (formalism 4.5)")
    elif hasSparse && idxs.Length > 1 then
        // Same whole-iteration-space rule as the compound slot: the key
        // enumeration IS the space.
        return! Error (IndexTypeErr "range<SparseIdx<keys>, ...>: a sparse range slot cannot be combined with other index types in one range<> (formalism 3.5)")
    else
    // Each listed index type becomes one virtual slot; downstream the slots
    // uncurry into nested loop levels. The element type is taken from the
    // innermost (last) index -- the value yielded at the deepest level --
    // which preserves single-index behavior (one slot -> that slot's tagged
    // element type).
    let elemType =
        match List.tryLast idxs with
        | Some i -> elemTypeForIterationIndex env i
        | None -> IRTScalar ETInt64
    return mkTyped (TExprRange idxs) (mkVirtualArrayArrow idxs elemType) }))

and inferDotDotRange (env: TypeEnv) (lo: Expr) (hi: Expr) : TypeResult<TypedExpr> =
    inferExpr env lo |> Result.bind (fun tLo ->
    inferExpr env hi |> Result.bind (fun tHi ->
        // Round 6: a range bound is index-like -- a literal-only integer
        // bound is an Int64.
        let int64Bound (t: TypedExpr) =
            match literalOnlyElem env.Shared.Subst t with
            | Some le when litClassOf le = 0 -> retypeLiteralOnly env.Shared.Subst ETInt64 t |> Option.defaultValue t
            | _ -> t
        let tLo = int64Bound tLo
        let tHi = int64Bound tHi
        // A BOUND IS AN INTEGER (an Int64, or an index value). A float bound
        // used to type-check and reach the emitted extent and offset as a C++
        // cast, `(size_t)((3L - 1.5))` / `(int64_t)(1.5)` -- a silent
        // float-to-int conversion, which the mixing rule (formalism 2.4)
        // refuses everywhere else. A still-open bound defaults to Int64, as
        // a subscript does.
        let boundRefusal (e: Expr) (t: TypedExpr) =
            match IR.stripUnits (env.Shared.Subst.Resolve t.Type) with
            | IRTScalar (ETInt64 | ETInt32 | ETNat32 | ETNat64) | IRTNat _ -> None
            | IRTIdxTagged (inner, _) ->
                (match IR.stripUnits (env.Shared.Subst.Resolve inner) with
                 | IRTScalar (ETInt64 | ETInt32 | ETNat32 | ETNat64) | IRTNat _ | IRTInfer _ -> None
                 | other -> Some (e, other))
            | IRTInfer vid -> env.Shared.Subst.MarkIndexDefault vid; None
            | other -> Some (e, other)
        match boundRefusal lo tLo |> Option.orElse (boundRefusal hi tHi) with
        | Some (e, ty) ->
            if e.Span.StartLine > 0 then setCurrentExprSpan e.Span
            Error (ImplicitNumericMix
                     ($"a range bound is an integer (an Int64 or an index value), but this bound is {ppIRType ty}: "
                      + "`lo..hi` counts whole positions, and Blade converts nothing implicitly. "
                      + "Spell the rounding at the bound -- Int64(floor(x)), Int64(ceil(x)), Int64(round(x)) or Int64(trunc(x))."))
        | None ->
        // The extent under the full static contract (literals, `let static`
        // names, static calls): `0..N` with `let static N = 5` is an
        // Idx<5>. A bound that is not static leaves the extent UNKNOWN
        // (lowerExtentExpr's give-up), read at run time from the range
        // Lowering builds -- never a literal 0, which every consumer of the
        // TYPE believed: `Float64(0..N)` came out empty, `extents(0..N)`
        // was 0 and `reduce(0..n, (+))` was refused as statically empty.
        // StaticEval reads statics by NAME, so a bound is folded only when
        // every name in it still resolves to the `let static` itself (a
        // static binds ReadOnly with its value; a parameter or local of
        // the same spelling shadows it and is a runtime bound).
        let staticallyBound (e: Expr) =
            collectFreeVars Set.empty e
            |> Set.forall (fun n ->
                match lookupVar n env with
                | Some vi -> vi.Assign = ReadOnly && vi.TypedValue.IsSome && env.StaticValues.ContainsKey n
                | None -> true)
        // Integer bounds only (the evaluators truncate a float literal). A
        // bound keeps its full Int64 value and must fit its own width (G619:
        // `0..n` over an Int64 `n` past Int32 was cut to its low 32 bits).
        let foldBound (e: Expr) (t: TypedExpr) : StaticEval.ExtentFold =
            match env.Shared.Subst.Resolve t.Type with
            | IRTScalar ((ETInt64 | ETInt32 | ETNat32 | ETNat64) as width) when staticallyBound e ->
                (match StaticEval.foldExtent (staticEnvOf env) e with
                 | StaticEval.ExtentIs n when not (LiteralDefaults.intFits width n) -> StaticEval.ExtentPastWidth width
                 | fold -> fold)
            | _ -> StaticEval.ExtentUnread
        let foldLo, foldHi = foldBound lo tLo, foldBound hi tHi
        let pastWidth (e: Expr) (what: string) (width: ElemType) =
            if e.Span.StartLine > 0 then setCurrentExprSpan e.Span
            Error (IndexTypeErr (StaticEval.pastWidthMessage what width))
        // A folded range also hands Lowering its bounds as LITERALS, so the
        // range it builds carries the same literal extent and offset the
        // type does: `L..H` lowered to `H - L` over the static names, which
        // codegen cannot evaluate (`extents(L..H)` refused BL7004).
        let literalOf (t: TypedExpr) (v: int64) =
            { t with Kind = TExprLit (LitInt v); Type = IRTScalar ETInt64 }
        // A range whose static bounds hold no position (`0..0`, `3..1`) is a
        // dimension with no content written in the source: refused here, at
        // the range (design-finding note 4, ruled 2026-12-19). A bound known
        // only at run time may still give an empty range, which stays legal.
        match foldLo, foldHi with
        | StaticEval.ExtentPastWidth w, _ -> pastWidth lo "the lower bound of this range" w
        | _, StaticEval.ExtentPastWidth w -> pastWidth hi "the upper bound of this range" w
        | StaticEval.ExtentIs a, StaticEval.ExtentIs b when b <= a ->
            if lo.Span.StartLine > 0 then setCurrentExprSpan lo.Span
            Error (EmptyDimensionErr
                     ($"the range {a}..{b} holds no position: `lo..hi` counts lo, lo + 1, ..., hi - 1, so its bounds must satisfy lo < hi. "
                      + "A dimension with no content is never written in Blade; a range that turns out empty at run time is legal, "
                      + "and a fold over one needs a starting value (`reduce(xs, op, seed)`)."))
        | StaticEval.ExtentIs a, StaticEval.ExtentIs b when b - a < 0L -> pastWidth hi "the length of this range" ETInt64
        | _ ->
        let (extentExpr, tLo, tHi) =
            match foldLo, foldHi with
            | StaticEval.ExtentIs a, StaticEval.ExtentIs b -> (IRLit (IRLitInt (b - a)), literalOf tLo a, literalOf tHi b)
            | _ -> (IRParam ("?", 0, IRTNat None), tLo, tHi)
        let idx = {
            Id = env.Shared.Builder.FreshId()
            Rank = 1
            Extent = extentExpr
            Symmetry = SymNone
            Tag = Some "__anon"; IxKind = IxKPlain
            Kind = SDimension
            Dependencies = []
        }
        // ExprDotDot has no index-type annotation, so element type
        // stays bare int64 (no name to tag with).
        Ok (mkTyped (TExprDotDot (tLo, tHi)) (mkVirtualArrayArrow [idx] (IRTScalar ETInt64)))))

and inferComputeExpr (env: TypeEnv) (e: Expr) : TypeResult<TypedExpr> =
    inferExpr env e |> Result.bind (fun tE ->
        // IDEMPOTENCE. `compute` forces a computation to a value; forcing a
        // value again is the identity, and the second wrapper is not free:
        // it lowers to IRCompute(IRCompute(IRApplyCombinator)), a shape
        // genFuncBodyScoped's let dispatch (which matches ONE IRCompute)
        // falls through, landing on the inline expression form and its
        // "array-valued elementwise kernel body" rejection. This is not a
        // user writing `compute` twice: the ELEMENTWISE ARRAY OPS
        // re-synthesize themselves as `compute(method_for(..) <@> k)`
        // (inferBinOp's zip and array/scalar-broadcast arms), so any
        // `A - s |> compute` arrives here already computed. At module
        // level genComputeBinding peels IRCompute recursively and the
        // double wrap was invisible; inside a FUNCTION body it was a hard
        // codegen failure. Fold it at the source instead.
        match tE.Kind with
        | TExprCompute _ -> Ok tE
        | _ ->
            // THE PRIVATE MIRROR'S CERTIFICATE (rule `private-mirror v1`): a
            // pair-space application computed under a declared dense layout,
            // whose pair law is proved exact, says so on its second operand's
            // identity. The node stays the dense application.
            let tE =
                match tE.Kind with
                | TExprApply info when env.DenseAscription ->
                    { tE with Kind = TExprApply (Blade.TypeCheckInferApply.privateMirrorCertificate env info e.Span) }
                | _ -> tE
            let inner = match tE.Type with IRTComputation t -> t | t -> t
            Ok (mkTyped (TExprCompute tE) inner))

/// `compound(dense, keep)` with a `let static` mask over one EnumIdx axis (decision G1008, step 2):
/// an array over the EnumIdx of the kept values, made of their cells. None: another
/// mask, an array whose first axis is not the mask's, or one with a packed or keyed axis behind it.
and private inferKeptByStaticMask (env: TypeEnv) (dense: Expr) (tDense: TypedExpr) (mask: Expr) : TypeResult<TypedExpr> option =
    let first =
        match env.Shared.Subst.Resolve tDense.Type with
        | ArrayElem ({ IndexTypes = { IxKind = IxKPlain; Symmetry = SymNone; Tag = Some tag } :: trailing })
                when trailing |> List.forall plainAxis -> Some tag
        | _ -> None
    match (match mask.Kind with ExprKind.ExprVar m -> keptEnumOf env m | _ -> None) with
    | Some (KeepsAll parent) when first = Some parent -> Some (Ok tDense)
    | Some (KeepsNone parent) when first = Some parent ->
        Some (Error (EmptyDimensionErr $"compound(dense, mask): the static mask keeps no value of {displayTagName parent}, so the result has an axis with no content. Blade never writes one (design-finding note 4)"))
    | Some (Keeps (identity, parent, values)) when first = Some parent && env.TypeDefs.ContainsKey identity ->
        let at k = inheritSpan dense k
        let written v =
            match v with
            | EVString s -> at (ExprKind.ExprLit (LitString s))
            | EVInt n when n < 0L -> at (ExprKind.ExprUnaryOp (OpNeg, at (ExprKind.ExprLit (LitInt (-n)))))
            | EVInt n -> at (ExprKind.ExprLit (LitInt n))
        let cellsOf source = at (ExprKind.ExprArrayLit (values |> List.map (fun v -> at (ExprKind.ExprApp (source, [ written v ])))))
        // A packed group behind the axis (decision G1095): the map over the kept values and the group, whose
        // cells it reads, so that each kept value has the group's packed block.
        let trailing = match env.Shared.Subst.Resolve tDense.Type with ArrayElem ty -> ty.IndexTypes.Tail | _ -> []
        let symmetricBlocks = trailing |> List.exists (fun ix -> ix.Symmetry <> SymNone)
        let blocksOf (names: string list, scope: TypeEnv) (source: Expr) =
            // (no `__` name: a coordinate with one is taken for a position the compiler made, and a kept
            // value is looked up. The kernel names nothing else but the array.)
            let letter = match source.Kind with ExprKind.ExprVar name when name.StartsWith "kept_i" -> "j" | _ -> "i"
            let vars = [ for k in 0 .. List.sumBy (fun (ix: IRIndexType) -> ix.Rank) trailing -> $"kept_{letter}{k}" ]
            let axis (name: string) (ix: IRIndexType) =
                match ix.Symmetry with
                | SymNone -> TyNamed (name, [])
                | SymAntisymmetric -> TyAntisymIdx (ix.Rank, SymBaseIndex (TyNamed (name, [])))
                | _ -> TySymIdx (ix.Rank, SymBaseIndex (TyNamed (name, [])))
            let read = at (ExprKind.ExprApp (source, vars |> List.map (fun v -> at (ExprKind.ExprVar v))))
            let kernel = at (ExprKind.ExprLambda (vars |> List.map (fun v -> { Name = v; Type = None; Default = None; NameSpan = noSpan }), None, read))
            let ranges = TyNamed (identity, []) :: List.map2 axis names trailing |> List.map (fun t -> at (ExprKind.ExprRange [ t ]))
            inferExpr scope (at (ExprKind.ExprCompute (at (ExprKind.ExprBinOp (Elementwise, OpApply, at (ExprKind.ExprMethodFor ranges), kernel)))))
        if symmetricBlocks && (rangedAxes env trailing).IsNone then None else
        let overKept (t: TypedExpr) =
            let axis = { lowerIndexType env 0 (TyNamed (identity, [])) with Id = env.Shared.Builder.FreshId() }
            let over (at: IRArrayType) = { at with IndexTypes = axis :: List.tail at.IndexTypes }
            match t.Kind, env.Shared.Subst.Resolve t.Type with
            | TExprArrayLit (cells, at), ArrayElem ty ->
                let literal = { t with Kind = TExprArrayLit (cells, over at); Type = mkArrayLike (over ty); Span = dense.Span }
                // (named, as an array literal must be in the middle of an expression; a binding takes the
                // literal itself, unwrapMadeStruct)
                let id = env.Shared.Builder.FreshId()
                let name = $"{keptCellsPrefix}{id}"
                let binding : TypedBinding =
                    { Name = name; VarId = id; Type = literal.Type; Identity = None; IsMutable = false; IsLetMut = false; Ascribed = false
                      Value = literal; SubBindings = []; Destructure = DSPositional; PostChecks = []; ErasedType = None }
                Ok (mkTypedSpan (TExprBlock ([ TStmtLet binding ], Some (mkTypedSpan (TExprVar (name, id, None)) literal.Type dense.Span))) literal.Type dense.Span)
            | _ -> Error (InternalErr "internal: the cells a static mask keeps did not make an array literal")
        Some (
            match dense.Kind with
            | ExprKind.ExprVar _ when symmetricBlocks -> blocksOf (rangedAxes env trailing).Value dense
            | ExprKind.ExprVar _ -> inferExpr env (cellsOf dense) |> Result.bind overKept
            | _ ->
                let id = env.Shared.Builder.FreshId()
                // (the subscripts of a `__` array are taken for the compiler's own, and not looked up)
                let name = if symmetricBlocks then $"kept_source{id}" else $"__kept_source{id}"
                let value =
                    match tDense.Kind with
                    | TExprCompute _ | TExprVar _ | TExprArrayLit _ -> tDense
                    | _ -> mkTypedSpan (TExprCompute tDense) (match tDense.Type with IRTComputation t -> t | t -> t) tDense.Span
                let binding : TypedBinding =
                    { Name = name; VarId = id; Type = value.Type; Identity = None; IsMutable = false; IsLetMut = false; Ascribed = false
                      Value = value; SubBindings = []; Destructure = DSPositional; PostChecks = []; ErasedType = None }
                let scope = bindVarSimple name id value.Type env
                let named = at (ExprKind.ExprVar name)
                (if symmetricBlocks then blocksOf (rangedAxes scope trailing).Value named
                 else inferExpr scope (cellsOf named) |> Result.bind overKept)
                |> Result.map (fun cells -> mkTypedSpan (TExprBlock ([ TStmtLet binding ], Some cells)) cells.Type dense.Span))
    | _ -> None

and inferCompoundExpr (env: TypeEnv) (dense: Expr) (mask: Expr) : TypeResult<TypedExpr> =
    inferExpr env dense |> Result.bind (fun tDense ->
    match inferKeptByStaticMask env dense tDense mask with
    | Some kept -> kept
    | None ->
    inferExpr env mask |> Result.bind (fun tMask ->
        match env.Shared.Subst.Resolve(tDense.Type), env.Shared.Subst.Resolve(tMask.Type) with
        | ArrayElem denseArr, ArrayElem maskArr ->
            let cid = env.Shared.Builder.FreshId()
            (match compoundViewType cid denseArr maskArr (IRLit IRLitUnit) with
             | Ok compoundTy ->
                 // G265 (d): the compound record's mask provenance -- the
                 // mask binding when the mask is a named value (compoundMaskRoot),
                 // else a fresh
                 // token (every inline mask is its own index space). Wave-end
                 // review F3.
                 let token =
                     match tMask.Kind with
                     | TExprVar (name, vid, _) -> compoundMaskRoot env name vid
                     | _ -> env.Shared.Builder.FreshId()
                 env.Shared.CompoundMaskTokens[cid] <- token
                 Ok (mkTyped (TExprCompound (tDense, tMask)) compoundTy)
             | Error msg -> Error (BuiltinArgErr msg))
        | _ -> Error (BuiltinArgErr "compound(dense, mask) expects two array arguments: a dense array and a bool mask covering its leading dimensions")))

and inferSparseExpr (env: TypeEnv) (values: Expr) (keys: Expr) : TypeResult<TypedExpr> =
    // sparse(values, keys): bundle a values array whose LEADING dimension
    // is the key axis (one cell per key, IN KEY ORDER -- no scatter) with
    // an explicit key list into a SparseIdx-typed array (formalism 3.5).
    // Shape rule (mirrors compoundViewType's leading-prefix rule): the
    // FIRST values dimension collapses into the SparseIdx axis; remaining
    // dims stay as trailing index slots, giving
    // `Array<T like SparseIdx<keys>, Idx<...>>` (rank-1 values -> scalar
    // Sparse). Unlike the compound builder, no leading-PREFIX matching is
    // needed: the key axis is one dimension by construction. Keys resolve
    // as in the SparseIdx<keys> type form; |values| = |keys| is a runtime
    // guard.
    inferExpr env values |> Result.bind (fun tValues ->
    inferExpr env keys |> Result.bind (fun tKeys ->
        match env.Shared.Subst.Resolve tValues.Type with
        | ArrayElem valuesArr ->
            (match valuesArr.IndexTypes with
             | [] ->
                 Error (BuiltinArgErr "sparse(values, keys): values must be an array whose leading dimension is the key axis (one cell per key, in key order)")
             | _ :: trailing when (packedTrailingRefusal "sparse(values, keys)" (fun _ -> false) trailing).IsSome ->
                 Error (BuiltinArgErr (packedTrailingRefusal "sparse(values, keys)" (fun _ -> false) trailing).Value)
             | keyAxis :: trailing when (max 1 keyAxis.Rank) = 1 ->
                 (match resolveSparseKeysSource env keys with
                  | Ok (source, rank) ->
                      let sparseIdx =
                          { Id = env.Shared.Builder.FreshId(); Rank = rank
                            Extent = IRSparseKeys source
                            Symmetry = SymNone; Tag = Some "__sparseidx"; IxKind = IxKSparse
                            Kind = SDimension; Dependencies = [] }
                      // The key axis is REPLACED by the sparse slot; the
                      // remaining values dims carry over verbatim as
                      // trailing slots (same records, so index-space
                      // identity is preserved for downstream reads).
                      let sparseTy = mkArrayArrow (sparseIdx :: trailing) valuesArr.ElemType valuesArr.Identity
                      Ok (mkTyped (TExprSparse (tValues, tKeys)) sparseTy)
                  | Error msg -> Error (BuiltinArgErr msg))
             | keyAxis :: _ ->
                 Error (BuiltinArgErr $"sparse(values, keys): the LEADING values dimension is the key axis and must be a plain rank-1 index; got a rank-{keyAxis.Rank} (compact/tabulated) slot."))
        | _ -> Error (BuiltinArgErr "sparse(values, keys) expects a values array (leading dim = key axis, remaining dims trailing) and a key list (a `let static` tuple list or a rank-1 tuple-array variable)")))

// intersect(A, B) / union(A, B) -- set operations on arrays
and inferSetOpExpr (env: TypeEnv) (expr: Expr) (a: Expr) (b: Expr) : TypeResult<TypedExpr> =
    let isIntersect = expr.Kind.IsExprIntersect
    let opName = if isIntersect then "intersect" else "union"
    inferExpr env a |> Result.bind (fun tA ->
    inferExpr env b |> Result.bind (fun tB ->
        requireArrayArg env tA opName |> Result.bind (fun arrTy ->
            requireArrayArg env tB opName |> Result.bind (fun _ ->
            // Both arrays hold values of ONE element type and unit (G772): a
            // literal array takes the other's width, as an operand does; the
            // elements are then compared cell with cell, so nothing converts.
            adaptArrayLiteralPeers env [ tA; tB ] |> Result.bind (fun adapted ->
            let tA, tB = match adapted with [ x; y ] -> x, y | _ -> tA, tB
            let cellsOf (t: TypedExpr) =
                match env.Shared.Subst.Resolve t.Type with
                | ArrayElem at -> at.ElemType
                | _ -> arrTy.ElemType
            unify env.Shared.Subst (cellsOf tA) (cellsOf tB)
            |> withUnifyContext $"the elements of the two arrays of {opName}"
            |> Result.bind (fun () ->
                let elemA, elemB = cellsOf tA, cellsOf tB
                // (a bare array adopts the other's unit)
                let elemTy =
                    match IR.getUnits (env.Shared.Subst.Resolve elemA), IR.getUnits (env.Shared.Subst.Resolve elemB) with
                    | None, Some _ -> elemB
                    | _ -> elemA
                let resultIdx = {
                    Id = env.Shared.Builder.FreshId(); Rank = 1
                    Extent = IRParam ((if isIntersect then "__isect" else "__union"), 0, IRTNat None)
                    Symmetry = SymNone; Tag = None; IxKind = IxKPlain
                    Kind = SDimension; Dependencies = []
                }
                let resultType = mkArrayArrow [resultIdx] elemTy None
                let texpr = if isIntersect then TExprIntersect (tA, tB) else TExprUnion (tA, tB)
                Ok (mkTyped texpr resultType)))))))

// contains(A, x) -- membership test. Returns Bool. The value's type
// must unify with the array's element type; mismatch (e.g., looking
// for a Float64 in an Int64 array) is a hard error.
and inferContainsExpr (env: TypeEnv) (a: Expr) (value: Expr) : TypeResult<TypedExpr> =
    inferExpr env a |> Result.bind (fun tA ->
    inferExpr env value |> Result.bind (fun tValue ->
        requireArrayArg env tA "contains" |> Result.bind (fun arrTy ->
            // G114's class (round 4 wave 5 lane c): a literal-only target
            // takes the set's element width (`contains(a64, 0.0)` probes
            // a Float64), the partner rule of formalism 2.4; it was typed
            // at the literal default and refused BL3001 over a Float64 set.
            let tValue = adaptLiteralToFirst env [ arrTy.ElemType ] tValue
            unify env.Shared.Subst tValue.Type arrTy.ElemType
            |> Result.bind (fun () ->
                Ok (mkTyped (TExprContains (tA, tValue)) (IRTScalar ETBool))))))

and inferSortExpr (env: TypeEnv) (array: Expr) (key: Expr) : TypeResult<TypedExpr> =
    inferExpr env array |> Result.bind (fun tArr ->
    // (A NESTED generic function, a named block lambda among them, is eta-wrapped
    // like a kernel: its lifted body may read the block's locals.)
    let nestedKey =
        match key.Kind with
        | ExprKind.ExprVar n ->
            // (one that measures its cell against a quantity converts as the lambda that calls it: decision G769)
            lookupVar n env |> Option.exists (fun vi ->
                isNestedGenericFunction env vi
                || (let named = mkTyped (TExprVar (n, vi.VarId, None)) vi.Type
                    not (Map.isEmpty env.Units) && hasUnitInstance env named
                    && unitSchemeOf env named |> Option.exists (fun scheme -> not scheme.Demands.IsEmpty)))
        | _ -> false
    (if nestedKey then etaExpandFunctionKernel env key else None) |> Option.defaultWith (fun () -> inferExpr env key) |> Result.bind (fun tKey ->
        requireArrayArg env tArr "sort" |> Result.bind (fun arrTy ->
            if arrTy.IndexTypes.Length <> 1 then
                Error (NotYetSupportedErr "sort() requires a rank-1 array (multi-rank sort not yet supported)")
            // G126 (round 4 wave 5 lane c): a NON-PLAIN single record --
            // `range<SymIdx<2, n>>`, whose cells are index tuples -- passed
            // the record count and was BL7001 in C++ / unsupported in the
            // interpreter. Only a rank-1 record sorts its own cells.
            elif ((match array.Kind with ExprKind.ExprRange _ -> true | _ -> false) || arrTy.IsVirtual)
                 && (arrTy.IndexTypes[0].Rank <> 1 || arrTy.IndexTypes[0].Symmetry <> SymNone) then
                Error (NotYetSupportedErr $"sort() requires a rank-1 array or a plain single-slot range; this operand is over {ppIndexType (arrTy.IndexTypes[0])}, whose cells are index tuples (sorting them is not supported)")
            else
                let srcIdx = arrTy.IndexTypes[0]
                // Fresh anonymous index, same extent as source. Sort doesn't
                // change length, so the static extent (when known) propagates.
                let resultIdx = {
                    Id = env.Shared.Builder.FreshId(); Rank = 1
                    Extent = srcIdx.Extent
                    Symmetry = SymNone; Tag = None; IxKind = IxKPlain
                    Kind = SDimension; Dependencies = []
                }
                // The key extractor is `Element -> Orderable`. inferExpr
                // typed it without knowing the element type, so an
                // unannotated param starts as a fresh IRTInfer and, with
                // nothing to bind it, zonkType's Float64 default takes
                // over -- the lifted key function then emits as
                // `double __lambda_N(double)` and any body that USES the
                // element as an integer/index (`A(i)` on an index-typed
                // array) dies in g++ under -Werror=float-conversion.
                // Same unification, same reason, as inferMask's predicate
                // param; a named-function key already carries declared
                // params, so only the lambda arm needs it.
                let unifyKeyParam =
                    let met =
                        takesOneCell env (fun n -> $"sort(A, key) takes a key of ONE parameter: it is given a cell and returns the value the cells are ordered by. This one takes {n}. For another order, return that value: `sort(xs, lambda(x) -> -x)` sorts from the largest down.") tKey
                        |> Result.bind (fun () -> cellSlotMeets env tKey tArr [ arrTy.ElemType ])
                        |> Result.bind (fun () -> cellParamMeets env tKey arrTy.ElemType)
                        |> Result.bind (fun () -> plainCellMeets env tKey arrTy.ElemType)
                    // (a unit clash inside a tuple cell names the member, G636)
                    match tKey.Kind with
                    | TExprLambda info when info.Params.Length = 1 ->
                        met |> nameMemberClash env (fun () -> kernelSlotLabel env tKey 0) (info.Params[0].Type) arrTy.ElemType
                    | _ -> met
                // THE KEY'S RESULT TYPE (gap G126; docs/features/sql.md
                // section 9): a real, integer, Bool or String scalar --
                // the types sort's total preorder is written for, in
                // every lane. A COMPLEX key has no order (it was BL9002
                // in C++ and sorted by the real part in the
                // interpreter); a TUPLE key compiled in C++ (std::tuple
                // `<`, lexicographic) while the interpreter tied every
                // key; an array key has no scalar order. Refused here.
                let keyResultOk () =
                    let rec ok (t: IRType) =
                        match IR.stripUnits (env.Shared.Subst.Resolve t) with
                        | IRTScalar (ETComplex64 | ETComplex128) -> false
                        | IRTScalar _ | IRTNat _ | IRTInfer _ -> true
                        | IRTIdxTagged (inner, _) -> ok inner
                        | _ -> false
                    match env.Shared.Subst.Resolve tKey.Type with
                    | FuncElem (_, ret) ->
                        if ok ret then Ok ()
                        else Error (NotYetSupportedErr $"sort(A, key): the key must return a real, integer, Bool or String scalar -- the types sort's order is defined for (NaN first, signed zeros tied; strings by code point) -- but this key returns {ppIRType (env.Shared.Subst.Resolve ret)}. A complex value has no order, and a tuple or array key is not supported: sort by one scalar key, or compose the key into one (`k1 * scale + k2`).")
                    | _ -> Ok ()
                // (F2: the key's field reads / tuple projections of its
                // now-known parameter take their types before its result
                // is judged -- else an Int64 field key fell to a Float64
                // default)
                unifyKeyParam |> Result.map (fun () -> settleOpenProjections env tKey)
                |> Result.bind keyResultOk |> Result.bind (fun () ->
                    // R3: a key that is a value of a GENERIC variable
                    // orders that variable's values; at an integer EnumIdx
                    // instance they are keys (GOKeyObserve -- the call hands
                    // the callee the keys).
                    (match env.CurrentGenericObligations, env.Shared.Subst.Resolve tKey.Type with
                     | Some acc, FuncElem (_, ret) ->
                         (match IR.stripUnits (env.Shared.Subst.Resolve ret) with
                          | IRTInfer v when env.Shared.Subst.IsPolymorphicId v -> acc.Add(GOKeyObserve (v, "sort key"))
                          | _ -> ())
                     | _ -> ())
                    let resultType = mkArrayArrow [resultIdx] arrTy.ElemType None
                    Ok (mkTyped (TExprSort (tArr, tKey)) resultType)))))

// ---- Type annotation ----
and inferTypedAnnotation (env: TypeEnv) (tyAnno: TypeExpr) (e: Expr) : TypeResult<TypedExpr> =
    // Route through bidirectional checkExpr so the annotation pushes
    // down into literal/constructor positions. The motivating case
    // is `complex(re, im) : Complex64`: the constructor checked
    // against a Complex width adopts it (and the 2-tuple complex
    // form gets its steering error there rather than a generic
    // unify failure). For non-special-cased shapes, checkExpr
    // falls through to inferExpr + unify, preserving plain-cast
    // behavior.
    // A quantity name inside a COMPOUND unit annotation is terminal
    // (BL3011) -- checked on the surface type, since lowering degrades
    // rather than errors.
    match unitAnnoError env tyAnno with
    | Some err -> Error err
    | None ->
    let annoTy = lowerTypeExpr env tyAnno
    match indexCastTarget env annoTy with
    | Some (tag, ext) -> inferIndexCast env e annoTy tag ext
    | None ->
    checkExpr env annoTy e |> Result.bind (fun tE ->
      // G190 (a): an EXPRESSION ascription to an opaque RaggedIdx<_> of a
      // non-ragged value hides its dense provenance exactly as a let
      // ascription would (Codex diff review of C3)
      // (components of a TUPLE ascription too: Codex diff review round 2)
      let rec hides (a: IRType) (v: IRType) =
          match IR.stripUnits (env.Shared.Subst.Resolve a), IR.stripUnits (env.Shared.Subst.Resolve v) with
          | ArrayElem aa, ArrayElem va ->
              (match aa.IndexTypes, va.IndexTypes with
               | ax :: _, vx :: _ -> ax.IxKind = IxKRaggedOpaque && not (isRaggedRowKind vx.IxKind)
               | _ -> false)
          | IRTTuple ats, IRTTuple vts when ats.Length = vts.Length -> List.exists2 hides ats vts
          | _ -> false
      match hides annoTy tE.Type with
      | true when not e.Kind.IsExprArrayLit ->
          Error (EnumKeyObserved "a dense array ascribed an opaque `RaggedIdx<_>` type: that form is the type of a row PEELED from a ragged parent, and a dense array has no ragged parent to stand for (formalism 4.4). Pass a row of a ragged array (`R(0)` for `R: Array<T like Idx<n>, RaggedIdx<lens>>`), or keep the dense type.")
      | _ ->
        // THE ASCRIPTION FIXES A LITERAL'S WIDTH (G567): a literal-only value,
        // every literal cell of an array literal, and an integer static name
        // (which adapts as a literal does) take no other width from here on.
        let rec fixWidth (te: TypedExpr) : TypedExpr =
            match te.Kind with
            | TExprArrayLit (elems, arrTy) -> { te with Kind = TExprArrayLit (elems |> List.map fixWidth, arrTy) }
            | TExprVar (n, _, _) when Map.containsKey n env.StaticValues
                                      && (match IR.stripUnits (env.Shared.Subst.Resolve te.Type) with
                                          | IRTScalar (ETInt32 | ETInt64 | ETNat32 | ETNat64) -> true
                                          | _ -> false) -> fixedLiteral te
            | _ when isLiteralOnly env.Shared.Subst te -> fixedLiteral te
            | _ -> te
        // Only an annotation that NAMES a width fixes one: under a type variable (`origin: T^0 = 0.0`, a
        // generic parameter's default) the literal still takes the width its partners give `T`.
        let rec namesWidth (t: IRType) : bool =
            match IR.stripUnits (env.Shared.Subst.Resolve t) with
            | IRTScalar (ETInt32 | ETInt64 | ETNat32 | ETNat64 | ETFloat32 | ETFloat64 | ETComplex64 | ETComplex128) -> true
            | ArrayElem at -> namesWidth at.ElemType
            | _ -> false
        let tE = { tE with Type = annoTy; IdentityBoundary = true; UnitLeft = hasUnitLetter annoTy }
        let tE = if namesWidth annoTy then fixWidth tE else tE
        // A BOUNDED annotation (`-1.0 : Salinity`, Salinity =
        // Float64<psu, min=0.0>) asserts the bound exactly as a `let`
        // annotation does, so it gets the same guards: the value is bound
        // once and checked (BL8001), then yielded. Unbounded ascriptions
        // keep their node untouched.
        let span = if e.Span.StartLine > 0 then e.Span else tE.Span
        let ascName = $"__asc{env.Shared.Builder.FreshId()}"
        let ascId = env.Shared.Builder.FreshId()
        let ascEnv = bindVarSimple ascName ascId annoTy env
        let subject = match tyAnno with TyNamed (n, []) -> $": {n}" | _ -> "an ascription"
        synthesizeBoundChecks ascEnv (Some tyAnno) subject { Kind = ExprKind.ExprVar ascName; Span = span }
        |> Result.map (fun checks ->
            if checks.IsEmpty then tE
            else
                let tb : TypedBinding = {
                    Name = ascName; VarId = ascId; Type = annoTy
                    Identity = None; IsMutable = false; IsLetMut = false; Ascribed = true; Value = tE
                    SubBindings = []; Destructure = DSPositional; PostChecks = []; ErasedType = None }
                mkTypedSpan (TExprBlock (TStmtLet tb :: (checks |> List.map TStmtExpr),
                                         Some (mkTypedSpan (TExprVar (ascName, ascId, None)) annoTy span)))
                            annoTy span))

// ---- Assignment ----
and inferAssignExpr (env: TypeEnv) (lhs: Expr) (rhs: Expr) : TypeResult<TypedExpr> =
    inferPlainAssignExpr env lhs rhs |> Result.bind (fun plain ->
        match rhs.Kind with
        // `x op= v`: the parser writes the target a second time as the value's left operand. The two are
        // equal SPANS INCLUDED only then, so a written-out `a(i()) = a(i()) + v` still evaluates `i()` twice.
        | ExprKind.ExprBinOp (mode, op, read, v) when compoundTargetMayRepeat env plain && read = lhs ->
            inferAssignOnce env lhs rhs (Some (mode, op)) v plain
        | _ when checkedTargetWrites env plain -> inferAssignOnce env lhs rhs None rhs plain
        | _ -> Ok plain)

/// Does an assignment that checks its target afterwards (a constrained struct) name a target that writes? The
/// check names the target again, so it would look at another cell than the one stored (gap G798). An array
/// value is left as written: naming it first would copy it.
and private checkedTargetWrites (env: TypeEnv) (plain: TypedExpr) : bool =
    match plain.Kind with
    | TExprBlock (TStmtExpr { Kind = TExprAssign (target, value) } :: _ :: _, _) ->
        not (Blade.Effects.isRepeatable (effectsOfBody env None target))
        && (match IR.stripUnits (env.Shared.Subst.Resolve value.Type) with ArrayElem _ -> false | _ -> true)
    | _ -> false

/// Can evaluating a compound assignment's target twice be told from once? Only a target with subscripts (or
/// a computed base) has anything to evaluate, and only a write, an output or an unknown call somewhere in the
/// statement -- in a subscript, or in the value between the read and the store -- can tell the two apart.
and private compoundTargetMayRepeat (env: TypeEnv) (plain: TypedExpr) : bool =
    match plain.Kind with
    | TExprAssign (target, value)
    | TExprBlock (TStmtExpr { Kind = TExprAssign (target, value) } :: _, _) ->
        not target.Kind.IsTExprVar && not (Blade.Effects.isRepeatable (effectsOfBody env None value))
    | _ -> false

/// `target op= v` WITH ITS TARGET EVALUATED ONCE (gap G761). Each subscript -- each coordinate of a tuple
/// key, and a base that is itself a call -- whose second evaluation could write again or read another value
/// is bound to a let ahead of the assignment, in written order; the read and the store then name the lets.
/// A literal, a name nothing in the statement can rebind and any other subscript with one value stay as
/// written, and a target of only those keeps `plain`, today's `target = target op v`.
/// Without an operator (`checkedTargetWrites`) the value runs first, as in any assignment: it takes the first let.
and private inferAssignOnce (env: TypeEnv) (lhs: Expr) (rhs: Expr) (compound: (BinOpMode * BinOp) option) (v: Expr) (plain: TypedExpr) : TypeResult<TypedExpr> =
    let shared = env.Shared
    let lets = ResizeArray<TypedBinding>()
    let aliases = System.Collections.Generic.HashSet<IRId>()
    let isArray (t: IRType) = match IR.stripUnits (shared.Subst.Resolve t) with ArrayElem _ -> true | _ -> false
    let repeatable (te: TypedExpr) = Blade.Effects.isRepeatable (effectsOfBody env None te)
    // does the statement itself assign NAME (a block in it: `a(k) += { k = 1; 5 }`)?
    let assignedHere (name: string) : bool =
        let mutable found = false
        let rec root (x: Expr) =
            match x.Kind with
            | ExprKind.ExprVar n -> n = name
            | ExprKind.ExprApp (f, _) -> root f
            | ExprKind.ExprField (y, _) | ExprKind.ExprTupleIndex (y, _) | ExprKind.ExprTyped (y, _) -> root y
            | _ -> false
        for e in [ lhs; v ] do
            Blade.Unfold.mapExprPre (fun x ->
                (match x.Kind with
                 | ExprKind.ExprAssign (l, _) when root l -> found <- true
                 | _ -> ())
                None) e |> ignore
        found
    // may the statement rebind NAME? A callee can write only a `let mut` (formalism 2.7).
    let rebindable (name: string) : bool =
        match lookupVar name env with
        | Some info -> info.Assign = MutPassable || (info.Assign = Assignable && assignedHere name)
        | None -> false
    // does a value depend on something a write in the statement can change?
    let rec readsState (te: TypedExpr) : bool =
        match te.Kind with
        | TExprVar (name, _, _) -> isArray te.Type || rebindable name
        | _ -> typedExprChildren te |> List.exists readsState
    let bindOnce (x: Expr) (te: TypedExpr) : Expr =
        let name = $"__cas{shared.Builder.FreshId()}"
        let ty = shared.Subst.Resolve te.Type
        lets.Add {
            Name = name; VarId = shared.Builder.FreshId(); Type = ty
            Identity = None; IsMutable = isArray ty; IsLetMut = false; Ascribed = false; Value = te
            SubBindings = []; Destructure = DSPositional; PostChecks = []; ErasedType = None }
        { x with Kind = ExprKind.ExprVar name }
    let rec subscript (x: Expr) : Expr =
        match x.Kind with
        | ExprKind.ExprLit _ | ExprKind.ExprWildcard | ExprKind.ExprQualified _ -> x
        | ExprKind.ExprVar name when not (rebindable name) -> x
        | ExprKind.ExprTuple coords -> { x with Kind = ExprKind.ExprTuple (coords |> List.map subscript) }
        | _ ->
            match inferExpr env x with
            // a halo window's `w(k)` is a position, not a call
            | Ok { Kind = TExprApp ({ Type = IRTIdxTagged _ }, _) } -> x
            | Ok te when not (repeatable te) || readsState te -> bindOnce x te
            | _ -> x
    // is F a function, so that `F(..)` is a call and not a subscripted array?
    let isCallee (f: Expr) : bool =
        match inferCallee env f with
        | Ok tf -> (match IR.stripUnits (shared.Subst.Resolve tf.Type) with FuncElem _ -> true | _ -> false)
        | Error _ -> true
    // THE ARRAY IS THE ONE NAMED WHERE THE TARGET IS WRITTEN (formalism 2.4, gap G799): when a call in a
    // subscript or in the value may assign the name, `a(0) += swp()` reads and stores through a let that
    // keeps the array (no copy: the let is a second name of its storage).
    let mayBeRebound (name: string) : bool =
        match compound, lookupVar name env with
        | Some _, Some info when info.Assign = MutPassable && isArray info.Type ->
            let statement = match plain.Kind with TExprBlock (TStmtExpr assign :: _, _) -> assign | _ -> plain
            let value = match statement.Kind with TExprAssign (_, value) -> value | _ -> statement
            outerWritesOfBody env env value |> List.exists (fun (_, id) -> id = info.VarId)
            || (effectsOfBody env None value).Unknown
        | _ -> false
    let rec target (x: Expr) : Expr =
        match x.Kind with
        | ExprKind.ExprVar _ | ExprKind.ExprQualified _ -> x
        | ExprKind.ExprField (y, field) -> { x with Kind = ExprKind.ExprField (target y, field) }
        | ExprKind.ExprTupleIndex (y, k) -> { x with Kind = ExprKind.ExprTupleIndex (target y, k) }
        | ExprKind.ExprTyped (y, t) -> { x with Kind = ExprKind.ExprTyped (target y, t) }
        | ExprKind.ExprApp (f, args) when not (isCallee f) ->
            let f' =
                match f.Kind with
                | ExprKind.ExprVar name when mayBeRebound name ->
                    (match inferExpr env f with
                     | Ok tf ->
                         let kept = bindOnce f tf
                         let last = lets.Count - 1
                         lets[last] <- { lets[last] with IsMutable = false }
                         aliases.Add lets[last].VarId |> ignore
                         kept
                     | Error _ -> f)
                | _ -> target f
            { x with Kind = ExprKind.ExprApp (f', args |> List.map subscript) }
        | _ ->
            match inferExpr env x with
            | Ok te when not (repeatable te) -> bindOnce x te
            | _ -> x
    let value =
        match compound, plain.Kind with
        | None, TExprBlock (TStmtExpr { Kind = TExprAssign (_, tv) } :: _, _) -> bindOnce v tv
        | _ -> v
    let valueLets = lets.Count
    let lhs' = target lhs
    if lets.Count = valueLets then Ok plain
    else
        let env' =
            lets |> Seq.fold (fun e b ->
                if b.IsMutable || aliases.Contains b.VarId then bindVarFull b.Name b.VarId b.Type None Assignable (Some b.Value) e
                else bindVarSimple b.Name b.VarId b.Type e) env
        let rhs' =
            match compound with
            | Some (mode, op) -> { rhs with Kind = ExprKind.ExprBinOp (mode, op, lhs', value) }
            | None -> value
        inferPlainAssignExpr env' lhs' rhs'
        |> Result.map (fun once ->
            mkTyped (TExprBlock ([ for b in lets -> TStmtLet b ] @ [ TStmtExpr once ], None)) IRTUnit)

and private inferPlainAssignExpr (env: TypeEnv) (lhs: Expr) (rhs: Expr) : TypeResult<TypedExpr> =
    inferExpr env lhs |> Result.bind (fun tL ->
    match lhs.Kind, tL.Kind with
    // (`v(1..3) = w`: the subscript is a copy, so the store would be lost)
    | ExprKind.ExprApp (head, _), (TExprSubset _ | TExprCompute _ | TExprBlock _) ->
        if lhs.Span.StartLine > 0 then setCurrentExprSpan lhs.Span
        let name = match head.Kind with ExprKind.ExprVar n -> n | _ -> "a stretch of an array"
        Error (MutAssignRefused (name, "a subscript by a range or an array of positions is a copy, so nothing would be written. Write the cells one by one, `v(i) = ...`, or build the new array with `join` and bind it."))
    | _ ->
    // Bidirectional: check the RHS against the target's type so literals
    // adapt (Int64 literal into an Int32 field) as in every other
    // checked position.
    checkExpr env tL.Type rhs |> Result.bind (fun tR ->
        // Check assignability of LHS (whole-array rebinds and writes
        // through an index/field included -- see assignTargetError).
        let assignErr = assignTargetError env tL
        match assignErr with
        | Some e ->
            // The refusal is about the TARGET: name it, not the last leaf
            // of the value just checked (deep review #48).
            if tL.Span.StartLine > 0 then setCurrentExprSpan tL.Span
            Error e
        | None ->
            match unify env.Shared.Subst tL.Type tR.Type with
            | Ok () ->
                let tAssign = mkTyped (TExprAssign (tL, tR)) IRTUnit
                // Constrained-struct target: inline the guard after the
                // store (whole-struct stores and field mutations alike).
                structChecksForAssign env lhs tL |> Result.map (fun checks ->
                    let checks = checks |> List.map TStmtExpr
                    match assignStated env tL tR with
                    | [ _ ] when checks.IsEmpty -> tAssign
                    | [ _ ] -> mkTyped (TExprBlock (TStmtExpr tAssign :: checks, None)) IRTUnit
                    | held -> mkTyped (TExprBlock (held @ checks, None)) IRTUnit)
            | Error _ -> Error (TypeMismatch (tL.Type, tR.Type))))

// ---- REDUCTION JOINS (docs/plan-reduction-joins.md) ------------------------
//
// `<&!>` is the DECLARED join surface. It already joined `<@>` maps; these
// three functions make the REDUCTION primitives valid legs, in two spellings:
//
//   Form 1 (pack)   let a, b = object_for(<&!>) <@> (prodsum(s, c), reduce(x, (+)))
//   Form 2 (fold)   let ps = [prodsum(s, c), reduce(x, (+))]
//                   let a, b = reduce(ps, (<&!>))
//
// Both elaborate to ONE node -- the fused reduction terminal `<&!>` maps
// already use (`TExprReduce` over a fusion tree, lowered to `IRReduceCompute`)
// -- by NORMALIZING each leg into the (traversal, fold kernel, seed) triple
// that terminal is made of:
//
//   prodsum(x1..xk)      ->  method_for(zip(x1..xk)) <@> lambda(p1..pk) -> p1*..*pk,  (+),  0
//   reduce(<map>, op, i) ->  the map itself,                                          op,   i
//   reduce(<array>, op, i) -> method_for(A) <@> lambda(p) -> p,                       op,   i
//
// so a join is exactly the existing chain with a PER-LEG fold instead of one
// shared fold. That per-leg part is the only new capability: the kernel and
// seed slots carry an `IRTuple` of k kernels / k seeds (the JOIN ENCODING,
// documented at IRReduceCompute), which is what lets `prodsum` (which folds
// `(+)` from 0) join `reduce(x, max, -inf)` in one traversal.
//
// SEEDS ARE WHY THE ENCODING IS NEEDED AT ALL, not just heterogeneous ops:
// `prodsum(a, b)` seeds at 0 and `reduce(x, (+), 10.0)` seeds at 10.0, so even
// an all-(+) join has k distinct seeds.
//
// ONE LEG IS THE IDENTITY. `reduce([r], (<&!>))` is `r` -- a scalar, not a
// `Tuple<1>` (Blade has no 1-tuple), and the SINGLE-leaf terminal keeps every
// specialization the multi-leaf nest declines (BLAS dot dispatch, the chunked
// `omp` fold, the reassociated lane forms). ZERO legs is refused: an empty
// join names no index space and no element type.

/// One leg's normalization: surface leg -> (traversal leaf, fold kernel, init).
/// Purely syntactic apart from ONE probe -- a `reduce` leg's operand is
/// inferred to decide whether it is already a deferred map (use it as the
/// leaf) or a materialized array (wrap it in the identity map). The probe's
/// typed result is discarded; only the classification is kept.
and joinLegSurface (env: TypeEnv) (idx: int) (leg: Expr) : Result<Expr * Expr * Expr option, TypeError> =
    let sp = leg.Span
    let v n = mkExpr sp (ExprKind.ExprVar n)
    let par i = { Name = $"__jl{idx}_{i}"; Type = None; Default = None; NameSpan = noSpan }
    let mapOver (src: Expr) (parms: LambdaParam list) (body: Expr) =
        mkExpr sp (ExprKind.ExprBinOp (Elementwise, OpApply,
                                       mkExpr sp (ExprKind.ExprMethodFor [src]),
                                       mkExpr sp (ExprKind.ExprLambda (parms, None, body))))
    match leg.Kind with
    | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar "prodsum" }, args)
            when not args.IsEmpty && (lookupVar "prodsum" env).IsNone ->
        // sum_t prod_L x_L(t): the product is the map, `(+)` from 0 is the
        // fold. Co-iteration (zip), never the outer product -- prodsum walks
        // ONE index space, and `method_for(a, b)` would walk |a|*|b|.
        let parms = args |> List.mapi (fun i _ -> par i)
        let body =
            parms |> List.map (fun p -> v p.Name)
                  |> List.reduce (fun a b -> mkExpr sp (ExprKind.ExprBinOp (Elementwise, OpMul, a, b)))
        let src = match args with [one] -> one | many -> mkExpr sp (ExprKind.ExprZip many)
        Ok (mapOver src parms body, mkExpr sp (ExprKind.ExprSection OpAdd), None)
    | ExprKind.ExprReduce (_, _, _, Some _) ->
        Error (ReductionFormErr "a reduction-join leg cannot carry `axes = n`: a join folds every leg to a SCALAR over one shared traversal, and a partial fold answers an array. Force the partial fold with `|> compute` and join over its result, or drop the `axes` clause.")
    | ExprKind.ExprReduce (arr, kernel, init, None) ->
        inferExpr env arr |> Result.map (fun tA ->
            match (resolveTypedExpr env tA).Kind with
            // Already a deferred traversal: it IS the leaf.
            | TExprApply info when not info.IsComposeApply -> (arr, kernel, init)
            // A materialized array (or anything else the fold accepts): the
            // identity map over it reads the same cells in the same order.
            | _ -> (mapOver arr [par 0] (v (par 0).Name), kernel, init))
    | _ ->
        Error (ReductionFormErr "a reduction-join leg must be a REDUCTION: `prodsum(...)` or `reduce(...)`. `<&!>` joins the traversals of reductions into one loop; an expression that is not a reduction has no accumulator to join.")

/// Form 2's leg list: an array literal written inline, or a name bound to one
/// (recovered from `JoinLegLists`, the surface side channel). Anything else
/// answers None and the caller refuses.
/// Is this surface expression written as a REDUCTION? The dispatch predicate
/// for both join forms, and deliberately syntactic.
///
/// `<&!>` over a pack is OVERLOADED, and has been since before joins existed:
/// `object_for(<&!>) <@> (c1, c2, c3)` over deferred MAPS is n-ary map fusion
/// answering k ARRAYS (`tests/corpus/loops/029`), while the same shape over
/// REDUCTIONS is a join answering k scalars. Both readings are right; the LEGS
/// say which. So the leading leg decides, and a pack that does not start with a
/// reduction falls through to the map-fusion path untouched.
///
/// Leading-leg (not every-leg), so a genuine leg list with a bad element in the
/// middle still reaches `inferReductionJoin`, which names the offending leg,
/// instead of silently becoming a map fusion that fails somewhere else.
and isJoinLegShape (e: Expr) : bool =
    match e.Kind with
    | ExprKind.ExprReduce _ -> true
    | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar "prodsum" }, args) -> not args.IsEmpty
    | _ -> false

and joinLegListOf (env: TypeEnv) (arr: Expr) : Expr list option =
    // Data arrays are array literals too (`let a = [1.0, 2.0, 3.0]`), and
    // `reduce(a, (<&!>))` over one of those is a different mistake deserving a
    // different message.
    let legShaped = isJoinLegShape
    let elemsOf =
        match arr.Kind with
        | ExprKind.ExprArrayLit elems -> Some elems
        | ExprKind.ExprVar name ->
            (match env.Shared.JoinLegLists.TryGetValue name with
             | true, elems -> Some elems
             | _ -> None)
        | _ -> None
    match elemsOf with
    | Some (first :: _ as elems) when legShaped first -> Some elems
    | _ -> None

/// The join itself. `legs` are the SURFACE legs, in traversal order; the
/// result is a scalar at one leg and a left-nested tuple of k scalars beyond
/// (the fusion terminal's own convention, so destructuring projects flat).
and inferReductionJoin (env: TypeEnv) (legs: Expr list) (_site: Expr) : TypeResult<TypedExpr> =
    if legs.IsEmpty then
        Error (ReductionFormErr "a reduction join needs at least one leg: `object_for(<&!>) <@> (r1, r2, ...)` (or `reduce([r1, r2, ...], (<&!>))`) joins reductions over one traversal, and an empty join names neither an index space nor an element type.")
    else
    legs |> List.mapi (joinLegSurface env) |> sequenceResults |> Result.bind (fun parts ->
    parts |> List.map (fun (leaf, _, _) -> inferExpr env leaf) |> sequenceResults
    |> Result.bind (fun tLeaves0 ->
    // RESOLVED leaves for the SHAPE judgments below, like the `<&!>` chain.
    // The leaf SPLICED into the typed node is the resolved apply too -- with
    // one exception, the join's sharing declaration read from the leg's side:
    // a leg written `reduce(<name>, op)` over a NAMED deferred map keeps the
    // NAME as its leaf when the join has several legs. Splicing a copy of the
    // apply there erased the identity between this leg's traversal and the
    // operand slot another leg reads (`prodsum(<name>, v)`), so the emitter
    // declared the per-iteration share for the slot and this leg re-spelled
    // the producer beside it (docs/plans/structural/03, defect D2). Every
    // consumer of the node resolves a variable leaf through the deferred
    // table it already keeps (codegen's `DeferredComputations`, the
    // interpreter's `VDeferred`, the device and LLVM producers), and lowering
    // counts the leaf as a join reference so S2 leaves the binding deferred
    // (`joinDeferrableIdsMany`). A binding a lambda CAPTURES from an enclosing
    // body or a top-level block keeps the copy: codegen materializes such a
    // capture at the boundary that forwards it, so the name would no longer
    // resolve to an unforced apply in the body. A captured MODULE-level map
    // is no such capture (its entry is a marker, never forwarded: L18, L22):
    // it keeps the NAME, as in its named-function twin, so the legs share one
    // evaluation in both (TypeEnv.capturedMaterializedBinding).
    let tResolved = tLeaves0 |> List.map (resolveTypedExpr env)
    let tLeaves =
        if legs.Length < 2 then tResolved
        else
            List.map2 (fun (t0: TypedExpr) (r: TypedExpr) ->
                match t0.Kind, r.Kind with
                | TExprVar (name, _, _), TExprApply info
                        when not info.IsComposeApply && not (capturedMaterializedBinding name env) -> t0
                | _ -> r) tLeaves0 tResolved
    let leafShape (i: int) (t: TypedExpr) : Result<IRType * IRIndexType list, TypeError> =
        match t.Kind with
        | TExprApply info when not info.IsComposeApply ->
            (match env.Shared.Subst.Resolve info.OutputType with
             | ArrayElem arr ->
                let packed =
                    arr.IndexTypes |> List.exists (fun ix -> not ix.Symmetry.IsSymNone)
                if packed then
                    Error (CompactStorageErr $"reduction-join leg {i + 1} traverses compact symmetric/antisymmetric/Hermitian storage, and a join folds the logical (mirrored) cells of no such array. Force the leg with `|> compute` and `decompact(A, d)` first, or fold it on its own.")
                else Ok (arr.ElemType, arr.IndexTypes)
             | _ ->
                Error (ReductionFormErr $"reduction-join leg {i + 1} does not traverse an index space -- a join leg needs an array-producing kernel application to fold over."))
        | TExprApply _ ->
            Error (NotYetSupportedErr $"reduction-join leg {i + 1} reduces a COMPOSED (>>@/@>>) application, which is not supported yet -- force it with `|> compute` and join over the resulting array.")
        | _ ->
            Error (ReductionFormErr $"reduction-join leg {i + 1} could not be resolved to a traversal -- a join leg must be `prodsum(...)` or `reduce(<computation or array>, op)`.")
    tResolved |> List.mapi leafShape |> sequenceResults |> Result.bind (fun shapes ->
    // ---- JOINT INDEX SPACE -------------------------------------------------
    // A join emits ONE loop nest, so every leg must walk the SAME cell grid:
    // equal rank, and equal extents wherever both are statically known. Only
    // a provable disagreement is an error -- unknown extents are trusted and
    // the nest takes its bound from the first leg, exactly the rule `prodsum`
    // has always applied to its own operands.
    let (elem0, ix0) = List.head shapes
    let spaceErr =
        shapes |> List.mapi (fun i s -> (i, s)) |> List.tryPick (fun (i, (_, ixs)) ->
            if ixs.Length <> ix0.Length then
                Some (ReductionFormErr $"reduction-join legs do not share an index space: leg 1 traverses a rank-{ix0.Length} space and leg {i + 1} traverses a rank-{ixs.Length} one. Every leg of a join folds the SAME cell grid.")
            else
                List.zip ix0 ixs |> List.mapi (fun d (a, b) -> (d, a, b)) |> List.tryPick (fun (d, a, b) ->
                    match tryEvalIntIR a.Extent, tryEvalIntIR b.Extent with
                    | Some na, Some nb when na <> nb ->
                        Some (ReductionFormErr $"reduction-join legs do not share an index space: axis {d} has extent {na} in leg 1 and {nb} in leg {i + 1}. Every leg of a join folds the SAME cell grid.")
                    | _ -> None))
    match spaceErr with
    | Some e -> Error e
    | None ->
    parts |> List.map (fun (_, k, _) -> inferExpr env k) |> sequenceResults |> Result.bind (fun tKernels ->
    parts
    |> List.mapi (fun leg (_, _, i) ->
        match i with
        // Each seed has its own leg's context, just as in an ordinary fold.
        // This rebuilds literal-only arithmetic (including -0.0) at that
        // width while fixed values and explicit casts still have to match.
        | Some e -> checkExpr env (fst (shapes[leg])) e |> Result.map Some
        | None -> Ok None)
    |> sequenceResults |> Result.bind (fun tInits ->
    // Per leg: the fold kernel's params and the seed live in that leg's OWN
    // element type (the shared-fold terminal unifies them all with one; a join
    // must not, or a complex leg would drag a real one complex).
    let seedFor (i: int) : Result<TypedExpr, TypeError> =
        let (elem, _) = shapes[i]
        let tK = tKernels[i]
        (match env.Shared.Subst.Resolve tK.Type with
         | FuncElem (paramTys, _) ->
            List.indexed paramTys
            |> List.fold (fun acc (k, pTy) ->
                acc |> Result.bind (fun () ->
                    unify env.Shared.Subst pTy elem
                    |> nameMemberClash env (fun () -> kernelSlotLabel env tK k) pTy elem))
                (cellSlotMeets env tK (tLeaves[i]) [ elem ])
         | _ -> Ok ())
        |> Result.map (fun () -> settleOpenProjections env tK)
        |> Result.bind (fun () ->
        match tInits[i] with
        | Some tInit -> unify env.Shared.Subst tInit.Type elem |> Result.map (fun () -> tInit)
        | None ->
            let et = match env.Shared.Subst.Resolve elem with AnyPrimElem e -> e | _ -> ETFloat64
            let lit () = match et with
                         | ETInt32 | ETInt64 | ETNat32 | ETNat64 -> TExprLit (LitInt 0L)
                         | _ -> TExprLit (LitFloat 0.0)
            let one () = match et with
                         | ETInt32 | ETInt64 | ETNat32 | ETNat64 -> TExprLit (LitInt 1L)
                         | _ -> TExprLit (LitFloat 1.0)
            // An unseeded `reduce(x, (+))` or `reduce(x, (*))` leg is UNSEEDED
            // (marked, gap G74; over no cells it fails, design-finding note 4);
            // a `prodsum` leg is the sum FROM ZERO, so its synthesized zero is
            // a real seed and stays unmarked (the condition is joinLegSurface's
            // prodsum arm).
            let isProdsumLeg =
                match legs[i].Kind with
                | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar "prodsum" }, args) ->
                    not args.IsEmpty && (lookupVar "prodsum" env).IsNone
                | _ -> false
            let markLeg (s: TypedExpr) = if isProdsumLeg then s else markUnseeded s
            match (resolveTypedExpr env tK).Kind with
            | TExprSection OpAdd when isOpenElemType env elem -> Ok (markLeg (mkTyped TExprZero elem))
            | TExprSection OpAdd -> Ok (markLeg (mkTyped (lit ()) elem))
            | TExprSection OpMul -> Ok (markLeg (mkTyped (one ()) elem))
            | TExprSection _ ->
                Error (ReductionFormErr $"reduction-join leg {i + 1} needs an explicit init (`reduce(x, op, init)`): only (+) and (*) carry implicit identities, and a joined fold cannot seed from its first element.")
            | _ ->
                Error (ReductionFormErr $"reduction-join leg {i + 1} needs an explicit init (`reduce(x, op, init)`) for a lambda or named fold kernel -- a joined fold cannot seed from its first element."))
    List.init legs.Length seedFor |> sequenceResults
    // Each leg's fold kernel claim gets its verdict (G444), as a plain fold's.
    |> Result.bind (fun seeds ->
        match tKernels |> List.tryPick (foldKernelClaimCheck env) with
        | Some e -> Error e
        | None -> Ok seeds)
    |> Result.map (fun seeds ->
    match tLeaves with
    | [one] ->
        // 1 leg = the identity: the ordinary single-leaf fused terminal.
        mkTyped (TExprReduce (one, List.head tKernels, Some (List.head seeds))) elem0
    | first :: rest ->
        let tree =
            rest |> List.fold (fun acc leaf ->
                mkTyped (TExprFusion (acc, leaf)) (IRTTuple [acc.Type; leaf.Type])) first
        // FLAT `Tuple<k>`, mirroring the flat `make_tuple` of k accumulators
        // the join emits (see typeOf IRReduceCompute). The `<&!>` CHAIN nests
        // its type because the operator is binary; a join is k-ary.
        let resultType = IRTTuple (shapes |> List.map fst)
        // The JOIN ENCODING: k kernels and k seeds, in leaf order.
        let kCarrier = mkTyped (TExprTuple tKernels) (IRTTuple (tKernels |> List.map (_.Type)))
        let sCarrier = mkTyped (TExprTuple seeds) (IRTTuple (seeds |> List.map (_.Type)))
        mkTyped (TExprReduce (tree, kCarrier, Some sCarrier)) resultType
    | [] -> mkTyped (TExprReduce (List.head tLeaves, List.head tKernels, Some (List.head seeds))) elem0))))))

/// An already-TYPED array of integer EnumIdx values, observed: the typed
/// `Int64(a)` (each cell's key). A variable is re-spelled by name when the
/// name still binds it; any other expression is bound once to a fresh
/// block-local first, so it is evaluated exactly where it was. Used by the
/// call judgment (an array of keys handed to a generic parameter its callee
/// observes) through TypeCheckSupport.enumKeyArgHook.
and enumKeyArgTyped (env: TypeEnv) (a: TypedExpr) : TypeResult<TypedExpr> =
    match a.Kind with
    | TExprVar (name, vid, _) when (match lookupVar name env with Some vi -> vi.VarId = vid | None -> false) ->
        inferExpr env (enumKeyCastAst (mkExpr a.Span (ExprVar name)))
    | _ ->
        let vid = env.Shared.Builder.FreshId()
        let name = $"__ekarg{vid}"
        let env' = bindVarSimple name vid a.Type env
        inferExpr env' (enumKeyCastAst (mkExpr a.Span (ExprVar name)))
        |> Result.map (fun tMap ->
            let tb : TypedBinding = {
                Name = name; VarId = vid; Type = a.Type
                Identity = None; IsMutable = false; IsLetMut = false; Ascribed = false; Value = a
                SubBindings = []; Destructure = DSPositional; PostChecks = []; ErasedType = None }
            mkTypedSpan (TExprBlock ([ TStmtLet tb ], Some tMap)) tMap.Type a.Span)

and inferReduceGeneral (env: TypeEnv) (array: Expr) (kernel: Expr) (init: Expr option) (axisCountOpt: int option) : TypeResult<TypedExpr> =
    inferExpr env array |> Result.bind (fun tArr ->
    // G114: the fold's ELEMENT parameter (the second; the first is the
    // accumulator, whose width the seed may set) is hinted by the operand's
    // element, so its literal partners take that width
    // (`reduce(a32, lambda(x, y) -> x + y * 2.0)` folds Float32).
    let kernelTyped =
        let hinted (v: int) = env.Shared.Subst.GetElemHint v
        // G172 (a): the operand's element: a concrete one;
        // an open element carrying a hint; or an operand that is itself a
        // still-open hinted kernel parameter (a ROW of a narrow operand inside
        // a row kernel: its hint is that operand's element)
        let elemHint =
            match IR.stripUnits (env.Shared.Subst.Resolve tArr.Type) with
            | ArrayElem at ->
                (match IR.stripUnits (env.Shared.Subst.Resolve at.ElemType) with
                 | IRTScalar et when hintableElem et -> Some et
                 | IRTInfer v -> hinted v
                 | _ -> None)
            | IRTInfer v -> hinted v
            | _ -> None
        match kernel.Kind with
        | ExprKind.ExprLambda ([ p0; p1 ] as parms, wc, body) when p1.Type.IsNone ->
            // the ACCUMULATOR takes the element width too when nothing else
            // can set it: no seed, or a literal seed (which adapts); a typed
            // seed keeps its own width (and its refusals)
            let accHint =
                match init with
                | None -> elemHint
                // (a literal-only seed reaches here ascribed at the element by the
                // ROUND-6 seed rule: `ExprTyped (literal, <element>)`)
                | Some ie when p0.Type.IsNone
                               && ((surfaceLiteralClass ie).IsSome
                                   || (match ie.Kind with ExprKind.ExprTyped (l, _) -> (surfaceLiteralClass l).IsSome | _ -> false)) -> elemHint
                | _ -> None
            (match elemHint with
             | Some et ->
                 if kernel.Span.StartLine > 0 then setCurrentExprSpan kernel.Span
                 inferLambdaHinted env parms wc body [] [ accHint; Some et ]
                 |> Result.map (fun te ->
                     if te.Span.StartLine = 0 && kernel.Span.StartLine > 0 then { te with Span = kernel.Span } else te)
             | _ -> inferExpr env kernel)
        | _ -> inferExpr env kernel
    // (A declared GENERIC function as the fold kernel -- `reduce(xs, add)` -- is
    // a value use, typed at its own copy of the signature: inferExpr.)
    kernelTyped |> Result.bind (fun tKernel ->
    let judgeKernelUse (r: TypeResult<TypedExpr>) : TypeResult<TypedExpr> =
        let r =
            match r with
            | Ok _ ->
                (match genericValueObligationClash env tKernel (env.Shared.Subst.Resolve tKernel.Type) with
                 | Some e -> Error e
                 | None -> r)
            | _ -> r
        // The fold kernel's own `comm` / `anticomm` claim (G444).
        match r with
        | Ok _ ->
            (match foldKernelClaimCheck env tKernel with
             | Some e -> Error e
             | None -> r)
        | _ -> r
    (match init with
     | Some e -> inferExpr env e |> Result.map Some
     | None -> Ok None) |> Result.bind (fun tInitOpt ->
        // Round 6: a literal-only SEED takes the kernel accumulator's width,
        // else the operand element's (`reduce(xs64, f, 0.0)` seeds a Float64).
        let tInitOpt =
            tInitOpt |> Option.map (fun ti ->
                let acc =
                    match env.Shared.Subst.Resolve tKernel.Type with
                    | FuncElem (p0 :: _, _) -> [ p0 ]
                    | _ -> []
                adaptLiteralToFirst env (acc @ [ tArr.Type ]) ti)
        // Parallel-fold reorder licence, checked BEFORE the array/deferred
        // split so both fold shapes refuse an unlicensed `omp` identically.
        checkFoldOmpLicense env tKernel |> Result.bind (fun () ->
        // ---- Fused reduction terminal -------------------------------------
        // reduce over a DEFERRED computation (an unforced `L <@> k`, or an
        // <&!> fusion tree of them, possibly behind one let-hop) folds the
        // kernel over the computation's cells WITHOUT materializing arrays:
        // one loop nest, one scalar accumulator per fusion leaf (a tree
        // yields a tuple of scalars, mirroring `|> compute`'s tuple shape).
        // Semantically this is the fold stage of the loop-object composition
        // algebra -- a binary-kernel object (object_for((+))) composed after
        // the map stages -- typed here at the forcing site. (+)/(*) sections
        // seed with their identity; any other kernel REQUIRES the 3-arg
        // init: a fused nest cannot seed-with-first like the array fold.
        match tryInferReduceCompute env tArr tKernel tInitOpt with
        | Some result -> judgeKernelUse result
        | None ->
        // Drive type inference for unannotated kernel parameters: when the
        // array argument is an unconstrained inference variable (e.g.
        // `lambda(g) -> reduce(g, (+))`), bind it to a fresh rank-1 array.
        // Element type: use the kernel's first param type if concrete
        // (`FuncElem (paramTys,_)` with `paramTys.[0] : IRTScalar et`);
        // otherwise defer to a fresh inference var rather than Float64 --
        // sections like `(+)` always have fresh param vars, and pinning
        // Float64 here would make `reduce(int_array, (+))` fail. Fires only
        // when the array type is genuinely unconstrained.
        let deduceElemFromKernel () : IRType =
            // Unresolved first param: return that SAME var (not a fresh
            // one) so it gets pinned together with the per-row type at
            // buildApplyInfo's unification. Concrete: pin to it directly.
            match env.Shared.Subst.Resolve(tKernel.Type) with
            | FuncElem (paramTys, _) when not paramTys.IsEmpty ->
                let resolved = env.Shared.Subst.Resolve(paramTys[0])
                match resolved with
                | IRTScalar _ -> resolved          // annotated: pin to user's type
                | IRTInfer _ -> resolved           // unresolved: defer via the same var
                | _ -> env.Shared.Builder.FreshInferType()
            | _ -> env.Shared.Builder.FreshInferType()
        (match env.Shared.Subst.Resolve(tArr.Type) with
         // A projection of an open value (`reduce(real(r), (+))`, `reduce(abs(row), k)`): the value is the row, and
         // the cells folded are its cells' parts (G1115, G493).
         | OpenVar arrVid when not (env.Shared.Subst.ShapeSources arrVid).IsEmpty ->
            requireArrayArgMinRank env tArr "reduce" (max 1 (defaultArg axisCountOpt 1)) |> ignore
         | OpenVar arrVid ->
            let elemType = deduceElemFromKernel ()
            // ELEMENT POLYMORPHISM SURVIVES THE SHAPE, as in
            // requireArrayArgMinRank: when the folded operand is a SIGNATURE
            // variable (`reduce(row, (+))` over `row: T^1` in a declaration
            // body), its element is generic too. Without the mark the fold's
            // element was generic only if a declared `-> T^0` return happened
            // to be unified with it (the var-to-var bind copies the mark),
            // so an UNANNOTATED return -- or a cast of the fold -- saw a
            // plain var zonk would default to Float64.
            if env.Shared.Subst.IsPolymorphicId arrVid then
                (match env.Shared.Subst.Resolve elemType |> IR.stripUnits with
                 | IRTInfer eid -> env.Shared.Subst.MarkPolymorphic eid
                 | _ -> ())
            // One axis per FOLDED axis. The default is one (rank-1 -- the
            // shape every existing `lambda(g) -> reduce(g, (+))` receives, so
            // this arm is unchanged for it); an explicit `axes = n` over an
            // operand whose rank is not yet pinned says the operand carries at
            // least n axes, and minting only one would silently fold an
            // n-axis request as a rank-1 one.
            // ...or one per PINNED axis, when the operand is a caret-pinned
            // `T^k` var: minting fewer slots than the pin makes the unify
            // below fail, and its failure is discarded, so the operand stays
            // unresolved and the tail arm blames the caller for not passing an
            // array. (`operandRank` reads the same pin, so a partial fold has
            // already been rewritten away by here; this is the full fold and
            // the paths that decline one.)
            let pinnedRank =
                match env.Shared.Subst.Resolve(tArr.Type) with
                | OpenVar vid ->
                    (match env.Shared.Subst.GetArityConstraint vid with
                     | Some k when k > 0 -> k
                     | _ -> 0)
                | _ -> 0
            let nSlots = max (max 1 (defaultArg axisCountOpt 1)) pinnedRank
            let freshIdxs =
                // The name carries the record's own id, as requireArrayArg's
                // mints do: shape monomorphization bakes extents BY NAME, so
                // one fixed `__inferred_n` shared by every fold in a program
                // made unrelated axes one identity.
                [ for _ in 1 .. nSlots ->
                    let ixId = env.Shared.Builder.FreshId()
                    { Id = ixId
                      Rank = 1
                      Extent = IRParam ($"__reduce_inferred_n_{ixId}", 0, IRTNat None)
                      Symmetry = SymNone
                      Tag = None; IxKind = IxKPlain
                      Kind = SDimension
                      Dependencies = [] } ]
            let freshArr = mkArrayArrow freshIdxs elemType None
            unify env.Shared.Subst tArr.Type freshArr |> ignore
         | _ -> ())
        match env.Shared.Subst.Resolve(tArr.Type) with
        // A wreath axis reaches the CANONICAL-VS-LOGICAL refusal, in parity
        // with depth-1 compact storage one arm down: `decompact(W, 0)` does
        // produce the dense tensor this fold wants, so the message names it
        // instead of saying the class cannot be touched. Still absent: the
        // orbit MULTIPLICITIES that would let a pool walk stand in for dense.
        | ArrayElem arrTy when arrTy.IndexTypes |> List.exists (fun ix -> ix.Symmetry = SymWreath) ->
            let ix = arrTy.IndexTypes |> List.find (fun ix -> ix.Symmetry = SymWreath)
            Error (OrbitFoldUnsupported (ppOrbitLevels (orbitLevelsOf ix), "reduce"))
        | ArrayElem arrTy when arrTy.IndexTypes.Length = 1
                               && (match arrTy.IndexTypes[0].Symmetry with
                                   | SymSymmetric | SymAntisymmetric | SymHermitian -> true
                                   // Unreachable: the wreath arm above ran first.
                                   // Spelled out so FS0025 keeps auditing this
                                   // match rather than a wildcard swallowing it.
                                   | SymWreath -> true
                                   | SymNone -> false) ->
            // A single SYMMETRY-CLASS record passes the one-record check but
            // is NOT a rank-1 axis -- reduce would walk extents[0] handing
            // out row pointers (compiled garbage). Also ambiguous (canonical
            // vs logical cells). Reject until a semantics is chosen.
            Error (CompactStorageErr "reduce() over compact symmetric/antisymmetric/Hermitian storage folds its logical (mirrored) cells, and this form of it is not built: the axes need lengths known at compile time, and there may be no wreath group (OrbIdx). decompact(A, d) first and fold the dense array.")
        | ArrayElem arrTy when arrTy.IndexTypes.Length = 1 ->
            // Static guarantee: reject if we can prove the extent is 0 AND no
            // init was supplied. With an init, the empty fold is defined (it
            // is simply init), so statically-empty inputs are legal.
            match tryEvalIntIR (arrTy.IndexTypes[0].Extent) with
            | Some n when n <= 0L && tInitOpt.IsNone ->
                Error (ReduceEmptyArray n)
            | _ ->
                // Unify the kernel's param types with the array's element
                // type: the kernel's `(alpha, beta) -> gamma` arrow typically has
                // unresolved alpha, beta (sections lower polymorphic; unannotated
                // 2-arg lambdas don't get params pinned by the body alone).
                // Without this, zonking defaults IRTInfer to Float64, baking
                // a literal-Float64 signature into the lifted function and
                // breaking reduces over non-Float64 arrays. Result type
                // stays whatever the kernel declared (Bool for comparisons,
                // elemType for arithmetic).
                let kernelUnify =
                    match env.Shared.Subst.Resolve(tKernel.Type) with
                    | FuncElem (paramTys, _) ->
                        List.indexed paramTys |> List.fold (fun acc (k, pTy) ->
                            acc |> Result.bind (fun () ->
                                unify env.Shared.Subst pTy arrTy.ElemType
                                |> nameMemberClash env (fun () -> kernelSlotLabel env tKernel k) pTy arrTy.ElemType))
                            (cellSlotMeets env tKernel tArr [ arrTy.ElemType ])
                    | _ -> Ok ()
                // The init seeds the accumulator, so it must share the
                // element type (same unification the kernel params get).
                // (A literal seed over a generic body's open element takes that
                // element's variable: each instance folds in its own width.)
                let tInitOpt = tInitOpt |> Option.map (fun t -> joinLiteralToOpen env arrTy.ElemType t |> Option.defaultValue t)
                let initUnify =
                    match tInitOpt with
                    | Some tInit -> unify env.Shared.Subst tInit.Type arrTy.ElemType
                    | None -> Ok ()
                kernelUnify |> Result.bind (fun () ->
                // (F2: the kernel's field reads / tuple projections of its
                // now-known parameters take their types: `lambda(a, b) ->
                // (a[0] + b[0], b[1])` over an array of tuples)
                settleOpenProjections env tKernel
                initUnify |> Result.bind (fun () ->
                reduceKernelUnitCheck env tKernel arrTy.ElemType |> Result.bind (fun () ->
                    // arrTy.ElemType is IRType post-B2; return directly.
                    // Sound only because the check above established that the
                    // kernel preserves the element's unit signature.
                    let resultType = arrTy.ElemType
                    judgeKernelUse (Ok (mkTyped (TExprReduce (tArr, tKernel, tInitOpt)) resultType)))))
        | ArrayElem at ->
            // Reached only by a FULL fold (n = rank) that the rank-k nest
            // above declined -- non-dense axes, or a
            // non-scalar element. A partial fold (n < rank) never lands here:
            // it was rewritten into the row-mode apply before this point.
            Error (ReductionFormErr (sprintf "reduce: the full fold (`axes = %d`) over a rank-%d operand needs dense (plain, non-compact) axes and scalar elements; fold one axis at a time instead (`reduce(A, op)` folds the innermost axis into a rank-%d result)"
                                  at.IndexTypes.Length at.IndexTypes.Length (at.IndexTypes.Length - 1)))
        | _ ->
            Error (ReductionFormErr "reduce() requires an array as first argument")))))

// sort(array, key) -- stable sort by ascending key. Eager materialization:
// result is a new physical array with the same element type and extent as
// the input, indexed by a fresh anonymous index (mask-style). The order
// property is NOT tracked in the type system -- a future "key map chain"
// subsystem could make sort lazy (a chain handle recording (key_fn,
// permutation), materialized on first access) to preserve optimization
// headroom for sort-skip, merge-style joins, etc.


/// segments(A): the STRUCTURAL grouping of the `Chunked` axis A
/// (docs/plans/structural/07 §2.2). A GroupKeys over A's own record whose
/// partition is the segment table -- no key array, no CSR, identity
/// permutation. The outer slot is `Idx<G>` (or the file-label `EnumIdx` of a
/// file-segmented axis) and carries the `__segments|A` tag, which is how
/// `inferGroupBy` recognizes a structural grouping and records the alias for
/// `ungroup`. Name-keyed like every grouping (sql.md §7): bind it with `let`.
and inferSegments (env: TypeEnv) (alias: string) : TypeResult<TypedExpr> =
    match segmentationOf env alias with
    | None ->
        (match Map.tryFind alias env.TypeDefs with
         | Some (TDIIndexType _) ->
             Error (SegmentedDomainErr $"segments({alias}): '{alias}' is an index type but not a `Chunked<..>` one; declare `type {alias}2 = Chunked<{alias}, edge>` and take segments of that")
         | _ -> Error (SegmentedDomainErr $"segments({alias}): '{alias}' is not a `Chunked<..>` index alias in scope"))
    | Some (alias, seg) ->
        let offsets = segmentationOffsets seg
        let labels = segmentationLabels seg
        let g = int64 (offsets.Length - 1)
        let outer = {
            Id = env.Shared.Builder.FreshId(); Rank = 1
            Extent = IRLit (IRLitInt g)
            Symmetry = SymNone; Tag = Some ("__segments|" + alias); IxKind = IxKPlain
            Kind = SDimension; Dependencies = []
        }
        let enumValues = labels |> Option.map (List.map EVString)
        let gkType = IRTGroupKeys (outer, seg.Source, enumValues)
        Ok (mkTyped (TExprSegments (alias, offsets, labels)) gkType)

/// segments(C0, C1): the PRODUCT grouping of two segmented slots (docs/
/// plans/structural/07 §4.1b, the multi-dimensional case in the fixed slot
/// order of decisions D8/D10): one group per tile (g0, g1), row-major over
/// the tile grid, the member the tile's cells row-major. Both slots are
/// single-slot segmentations, so every step's table depends only on its
/// own slot and the cross-slot condition of §4.0 holds by construction;
/// a two-dimensional mosaic of stores (where it could fail) has no
/// declaration form yet and is refused where it would arise.
and inferSegmentsGrid (env: TypeEnv) (aliases: string list) : TypeResult<TypedExpr> =
    let segs = aliases |> List.map (segmentationOf env)
    match segs with
    | [ Some (a0, s0); Some (a1, s1) ] ->
        let aliases = [ a0; a1 ]
        if (segmentationLabels s0).IsSome || (segmentationLabels s1).IsSome then
            Error (SegmentedDomainErr "segments(C0, C1): a tile grouping over a FILE-tiled axis (a two-dimensional store mosaic) has no declaration form yet; both slots must be regular or store-inherited grids")
        else
        let b0 = segmentationOffsets s0
        let b1 = segmentationOffsets s1
        let g = int64 ((b0.Length - 1) * (b1.Length - 1))
        let outer = {
            Id = env.Shared.Builder.FreshId(); Rank = 1
            Extent = IRLit (IRLitInt g)
            Symmetry = SymNone; Tag = Some ("__segmentsgrid|" + String.concat "," aliases); IxKind = IxKPlain
            Kind = SDimension; Dependencies = []
        }
        let gkType = IRTGroupKeys (outer, s0.Source, None)
        Ok (mkTyped (TExprSegmentsGrid (aliases, [ b0; b1 ])) gkType)
    | _ ->
        let missing = List.zip aliases segs |> List.filter (fun (_, s) -> s.IsNone) |> List.map fst
        Error (SegmentedDomainErr $"""segments({String.concat ", " aliases}): {String.concat ", " missing} is not a `Chunked<..>` index alias in scope""")

/// files(A): the FILE-level grouping of a file-segmented axis (§2.7): one
/// run per store, in declaration order, the outer slot labelled by the
/// store names (the `EnumIdx` states of decision D3, carried as the
/// grouping's enum values). Same structural machinery as `segments(A)`,
/// which for such an axis is the innermost (per-file chunk) level.
and inferFiles (env: TypeEnv) (alias: string) : TypeResult<TypedExpr> =
    match segmentationOf env alias with
    | None -> Error (SegmentedDomainErr $"files({alias}): '{alias}' is not a `Chunked<..>` index alias in scope")
    | Some (alias, seg) ->
        match segmentationFileOffsets seg, segmentationLabels seg with
        | Some offsets, Some labels ->
            let f = int64 (offsets.Length - 1)
            let outer = {
                Id = env.Shared.Builder.FreshId(); Rank = 1
                Extent = IRLit (IRLitInt f)
                Symmetry = SymNone; Tag = Some ("__segments|" + alias); IxKind = IxKPlain
                Kind = SDimension; Dependencies = []
            }
            let gkType = IRTGroupKeys (outer, seg.Source, Some (labels |> List.map EVString))
            Ok (mkTyped (TExprSegments (alias, offsets, Some labels)) gkType)
        | _ -> Error (SegmentedDomainErr $"files({alias}): '{alias}' has no file level; it is a regular chunk grid -- use segments({alias})")

// group_by(values, grouping) -- apply GroupKeys to a values array
// Result: rank-2 array (groups x members), with GroupIdx
// Tags ("__group_outer", "__group_member") signal to codegen to use ragged peel.


// ---- Reynolds ----


and inferTupleIndex (env: TypeEnv) tuple index : TypeResult<TypedExpr> =
    inferExpr env tuple |> Result.bind (fun tT ->
    inferExpr env index |> Result.bind (fun tI ->
        match env.Shared.Subst.Resolve(tT.Type) with
        // THE WRONG BRACKET (design-finding note 7, owner ruling 2026-12-19):
        // `[]` projects a tuple or a pack, `()` subscripts an array. An array
        // read with `[]` used to be taken as the subscript it resembles; it
        // is refused, naming the spelling. A `T^k` (k >= 1) parameter is an
        // array in every instance, so it is refused at the declaration.
        | ArrayElem _ ->
            if tT.Span.StartLine > 0 then setCurrentExprSpan tT.Span
            Error (ArrayBracketErr "an array is subscripted with parentheses: write `a(i)`. Square brackets `t[k]` project a component of a tuple or an element of a `Poly` pack.")
        | IRTInfer vid | IRTUnitAnnotated (IRTInfer vid, _)
            when env.Shared.Subst.GetArityConstraint vid |> Option.exists (fun k -> k >= 1) ->
            if tT.Span.StartLine > 0 then setCurrentExprSpan tT.Span
            Error (ArrayBracketErr "this value is an array in every instance (a `T^k` parameter, k >= 1), and an array is subscripted with parentheses: write `a(i)`. Square brackets `t[k]` project a component of a tuple or an element of a `Poly` pack.")
        | IRTScalar _ | IRTNat _ | IRTIdxTagged _ | FuncElem _ as t ->
            if tT.Span.StartLine > 0 then setCurrentExprSpan tT.Span
            Error (TypeMismatchErr $"square brackets `t[k]` project a component of a tuple or an element of a `Poly` pack, and this is a value of type {ppIRType t}")
        | IRTTuple ts when (match tI.Kind with TExprLit (LitInt k) -> k >= 0L && int k < ts.Length | _ -> false) ->
            // A LITERAL projection of a tuple whose element types are known
            // names that element's type. Answering a fresh variable here
            // (the pack fallback below) left `s[2] / s[1]` in a row kernel
            // untyped at the apply's output unification, and the emitted row
            // map took the loop-index tag as its element type -- g++ then
            // refused the store under -Werror=float-conversion
            // (docs/plans/structural/03, defect D1). The pack case keeps the
            // fallback: its leaves are flat paths codegen resolves itself.
            let k = match tI.Kind with TExprLit (LitInt k) -> int k | _ -> 0
            Ok (mkTyped (TExprTupleIndex (tT, tI)) (ts[k]))
        | IRTPoly (baseTy, _) when (match env.Shared.Subst.Resolve baseTy with IRTTuple _ -> false | _ -> true) ->
            // An element of a homogeneous pack has the pack's element type, whichever
            // `k` it is: a literal, or the ordinal of a former over
            // `range<Idx<arity(args)>>`. Nothing else ties a fresh variable (the
            // fallback below, for a pack of tuples, whose literal index addresses a
            // FLAT LEAF) to the pack: a map over `args[k]` defaulted to the loop
            // index's type, and `function one(xs: Poly<T>) = xs[0]` answered Float64
            // at every call, `one(7, 2) / 2` the 3.5 no Int32 has (gap G1103).
            Ok (mkTyped (TExprTupleIndex (tT, tI)) baseTy)
        // A component of a width-only `Tuple<N>` parameter's component
        // (`r[0][1]`): known only per call, in the instance each call makes
        // (SharedTables.TupleWidthSlotVars). In the generic declaration it is
        // one more generic variable of the same kind, so one call's type
        // never decides the next call's.
        | IRTInfer v | IRTUnitAnnotated (IRTInfer v, _) when env.Shared.TupleWidthSlotVars.Contains v ->
            let r = env.Shared.Subst.Fresh()
            (match r with
             | IRTInfer rid ->
                 env.Shared.Subst.MarkPolymorphic rid
                 env.Shared.TupleWidthSlotVars.Add rid |> ignore
             | _ -> ())
            Ok (mkTyped (TExprTupleIndex (tT, tI)) r)
        | _ ->
            // Poly-pack / tuple indexing: result type is fresh -- codegen
            // resolves via std::get based on flat-leaf paths.
            Ok (mkTyped (TExprTupleIndex (tT, tI)) (env.Shared.Subst.Fresh()))))

// ---- Field access ----


// ---- Provider compound read: alias.load_compound(var, mask) ----
// Rides the generic field-call shape (no new syntax). The mask is any
// integer array; compoundViewType validates full-dimension coverage and
// yields the compact Compound<T, RANK> view type. The maskIR carried in the
// type is a unit placeholder: codegen recovers the actual mask variable by
// name from the argument shape (ProviderReadSpec), not from the type.


and inferMethodCall (env: TypeEnv) (callSpan: Span) obj method args : TypeResult<TypedExpr> =
    inferQualifierOrObject env callSpan obj method |> Result.bind (fun tObj ->
    args |> List.map (inferExpr env) |> sequenceResults |> Result.bind (fun tArgs ->
        let receiver = env.Shared.Subst.Resolve tObj.Type
        // Check if this is an impl method call
        match receiver with
        | IRTNamed typeName ->
            match Map.tryFind (typeName, method) env.ImplMethods with
            | Some (funcVarId, funcType) ->
                // Resolve to mangled function call: TypeName__method(self, args)
                let mangledName = $"{Blade.Types.TypeOrigins.sourceName typeName}__{method}"
                let retTy = match funcType with FuncElem (_, ret) -> ret | _ -> env.Shared.Subst.Fresh()
                let tFunc = mkTyped (TExprVar (mangledName, funcVarId, None)) funcType
                Ok (mkTyped (TExprApp (tFunc, tObj :: tArgs)) retTy)
            | None ->
                // Not an impl method -- treat as struct field access +
                // application. Same BL3018 refusal as the bare-access arm:
                // the impl lookup above already had its chance, so a name
                // that is neither a method nor a declared field is a typo.
                if callSpan.StartLine > 0 then setCurrentExprSpan callSpan
                structFieldAccess env receiver method |> Result.bind (fun hit ->
                    let (fieldTy, fieldIdx) =
                        match hit with
                        | Some (ty, idx) -> (ty, idx)
                        | None -> (env.Shared.Subst.Fresh(), 0)
                    let tField = mkTyped (TExprField (tObj, method, fieldIdx)) fieldTy
                    // Route through dispatchAppOrIndex so array-typed fields
                    // become TExprIndex (with tag-checking) rather than
                    // TExprApp. Without this, `data.region(s)` would lower to
                    // IRApp and emit a C++ function call against the
                    // Array<T,N> wrapper, which has no operator().
                    match liftedSubscript env callSpan (mkExpr callSpan (ExprKind.ExprField (obj, method))) args tField tArgs with
                    | ValueSome read -> read
                    | ValueNone -> dispatchAppOrIndex env tField tArgs)
        | _ ->
            // A known type without fields has no methods either (BL3018); an
            // object still open is a regular field access + application.
            match fieldlessReceiverError env receiver method with
            | Some err ->
                if callSpan.StartLine > 0 then setCurrentExprSpan callSpan
                Error err
            | None ->
            let tField = mkTyped (TExprField (tObj, method, 0)) (env.Shared.Subst.Fresh())
            let retTy = env.Shared.Subst.Fresh()
            Ok (mkTyped (TExprApp (tField, tArgs)) retTy)))

// ---- Application / Array indexing ----


and inferMask (env: TypeEnv) array pred : TypeResult<TypedExpr> =
    inferExpr env array |> Result.bind (fun tArr ->
    // A NAMED function predicate (`mask(xs, pos)`) is eta-wrapped like a
    // kernel (`lambda(__k) -> pos(__k)`): left a bare function reference, the
    // mask lowering found no unary lambda and every cell read `true`.
    (match etaExpandFunctionKernel env pred with
     | Some r -> r
     | None -> inferExpr env pred) |> Result.bind (fun tPred ->
        requireArrayArg env tArr "mask" |> Result.bind (fun arrTy ->
            // The predicate is `Element -> Bool`. inferExpr typed it
            // without knowing the element type, so its param starts as
            // a fresh IRTInfer. Without explicit unification here, the
            // var stays unbound and zonkType's default (Float64) kicks
            // in -- which then breaks bodies that use integer ops on
            // int arrays (`x % 2`) or struct field access on struct
            // arrays (`p.a`). Unify the predicate's param with the
            // array's element type so zonking propagates the right
            // type into the standalone-lifted function signature and
            // the body's operator/field-access positions resolve
            // against the real element type.
            let unifyPredParam =
                let met =
                    takesOneCell env (fun n -> $"mask(A, predicate) takes a predicate of ONE parameter: it is given a cell and returns whether to keep it. This one takes {n}.") tPred
                    |> Result.bind (fun () -> cellSlotMeets env tPred tArr [ arrTy.ElemType ])
                    |> Result.bind (fun () -> cellParamMeets env tPred arrTy.ElemType)
                    |> Result.bind (fun () -> plainCellMeets env tPred arrTy.ElemType)
                // (a unit clash inside a tuple cell names the member, G636)
                match tPred.Kind with
                | TExprLambda info when info.Params.Length = 1 ->
                    met |> nameMemberClash env (fun () -> kernelSlotLabel env tPred 0) (info.Params[0].Type) arrTy.ElemType
                | _ -> met
            // Its answer keeps or drops the cell, so it is one Bool: an array one (`a > ys`
            // over an array `ys`) was tested as a pointer, true at every cell (gap G1140).
            // (An answer still open is a generic body's: its instances are judged.)
            let answersBool () =
                match env.Shared.Subst.Resolve tPred.Type with
                | FuncElem (_, ret) ->
                    (match IR.stripUnits (env.Shared.Subst.Resolve ret) with
                     | IRTScalar ETBool | IRTInfer _ -> Ok ()
                     | t ->
                         if pred.Span.StartLine > 0 then setCurrentExprSpan pred.Span
                         Error (TypeMismatchErr $"mask(A, predicate): the predicate answers one Bool per cell, whether to keep it, and this one answers {ppIRType t}. Compare the cell with a scalar (`x > 0.0`), or fold an array of answers into one Bool."))
                | _ -> Ok ()
            unifyPredParam |> Result.bind answersBool |> Result.bind (fun () ->
                // (F2: and its field reads / tuple projections of that
                // parameter take their types: `lambda(q) -> q.ok`)
                settleOpenProjections env tPred
                let resultType = mkArrayArrow arrTy.IndexTypes (IRTScalar ETBool) None
                Ok (mkTyped (TExprMask (tArr, tPred)) resultType)))))

// compound(dense, mask) -- scatter a dense array into a CompoundIdx-typed
// compact array via a bool mask over the leading dims (formalism 4.5). The
// in-language analog of the provider's load_compound: same validation
// (compoundViewType checks the mask covers a leading prefix of dense's dims
// and yields the compact Compound<T, RANK> view type), but the dense source
// is a Blade array value rather than a NetCDF variable. The mask must be a
// bool array; compoundViewType already accepts ETBool masks. Lowering records
// (denseIR, maskIR) in CompoundInits; codegen materializes the index (P0,
// genCompoundIndexFromMask), scatters dense -> compact, and bundles a
// Compound<T, RANK> wrapper.


/// `zip(A, B, ..)` AS A VALUE (decision G1084): the waiting map of tuples,
/// `method_for(zip(A, B)) <@> lambda(x, y) -> (x, y)`, so that `z(i)` is
/// `(A(i), B(i))` and `z |> compute` stores the pairs. A loop over the zip, or
/// over a name of it, walks its members and builds no pair (ZipOf). Written
/// where nothing is an array yet -- cells in a kernel body, a parameter whose
/// type is still open -- it stays the node it is.
and inferZip (env: TypeEnv) (sp: Span) exprs : TypeResult<TypedExpr> =
    exprs |> List.map (inferExpr env) |> sequenceResults |> Result.bind (fun tExprs ->
        let isArray (te: TypedExpr) =
            match env.Shared.Subst.Resolve te.Type |> IR.stripUnits with
            | ArrayElem _ -> true
            | IRTInfer v -> (match env.Shared.Subst.GetArityConstraint v with Some k -> k >= 1 | None -> false)
            | _ -> false
        if tExprs.IsEmpty || not (tExprs |> List.forall isArray) then
            Ok (mkTyped (TExprZip tExprs) (IRTTuple (tExprs |> List.map (_.Type))))
        else
            // (a refusal of the expression around the zip points where it did: at the last member)
            let within = currentExprSpan ()
            methodForZip env unshapedOperand tExprs |> Result.bind (fun tLoop ->
                // The cell of a member: its element, or for a range over several
                // axes the tuple of its coordinates, one parameter each.
                let coordinates (te: TypedExpr) =
                    match env.Shared.Subst.Resolve te.Type with
                    | ArrayElem at when at.IsVirtual -> at.IndexTypes |> List.sumBy (iterationComponentTypes env >> List.length)
                    | _ -> 1
                let mk = mkExpr sp
                let cells =
                    tExprs |> List.mapi (fun i te ->
                        List.init (coordinates te) (fun c -> $"{zipMemberPrefix}{i}_{c}"))
                let tuple (es: Expr list) = match es with [ one ] -> one | many -> mk (ExprKind.ExprTuple many)
                let parms : LambdaParam list =
                    cells |> List.concat |> List.map (fun n -> { Name = n; Type = None; Default = None; NameSpan = noSpan })
                let body = cells |> List.map (List.map (ExprKind.ExprVar >> mk) >> tuple) |> tuple
                inferExpr env (mk (ExprKind.ExprLambda (parms, None, body)))
                |> Result.bind (inferApply env { tLoop with Span = sp })
                |> Result.map (fun map -> setCurrentExprSpan within; map)))


and inferExtents (env: TypeEnv) array : TypeResult<TypedExpr> =
    // extents(gk) -- the per-group SIZES, as an array over the group axis.
    //
    // This is the answer the rank-2 rejection below cannot give. A grouping is
    // the ragged rank-2 shape (ngroups x ragged), and its inner extent is not a
    // scalar but a vector, one entry per group -- exactly "the lengths array"
    // that rejection points at. Answering it from the GROUPING rather than from
    // a grouped array is what makes it free: sizes are offsets[g+1]-offsets[g],
    // so no values ever have to be gathered.
    //
    // Dispatched before requireArrayArg, which would reject IRTGroupKeys as a
    // non-array. Bare name required, same rule and same reason as group_bucket.
    inferExpr env array |> Result.bind (fun tArr ->
        match env.Shared.Subst.Resolve tArr.Type with
        | IRTGroupKeys (outerIdx, _, _) ->
            (match array.Kind with
             | ExprKind.ExprVar _ ->
                 // The group axis verbatim, as group_by's outer slot spells it,
                 // so `extents(gk)` lines up with anything a peel over the same
                 // grouping produced.
                 let outer = { outerIdx with Tag = Some "__group_outer"; IxKind = IxKGroupOuter }
                 Ok (mkTyped (TExprExtents tArr) (mkArrayArrow [outer] (IRTScalar ETInt64) None))
             | ExprKind.ExprGroupKeys _ ->
                 Error (GroupingNeedsName ("extents", "an inline `group_keys(...)` call"))
             | _ -> Error (GroupingNeedsName ("extents", "a non-name expression")))
        | _ ->
        requireArrayArg env tArr "extents" |> Result.bind (fun arrTy ->
            if arrTy.IndexTypes.Length = 1 then
                Ok (extentsOfEvaluated env tArr (IRTScalar ETInt64))
            else
                // extents() is static-first: it answers from the ARGUMENT
                // TYPE when possible (IRExtent emits a literal for
                // statically-evaluable extents). A ragged-family slot has
                // no scalar extent AT ALL -- its extent is a per-row
                // function of the outer position -- so the multi-rank
                // tuple form is statically ill-posed for such arrays
                // (the runtime fallback would read a meaningless 0
                // placeholder). Reject with guidance instead.
                // A GROUP-OUTER slot is deliberately NOT in this list: its
                // runtime extent is the group COUNT, a perfectly scalar
                // answer. What has no scalar answer is the ragged MEMBER
                // dimension -- and an array that still carries one wears
                // IxKGroupMember (or a ragged kind) on THAT slot and is
                // refused by it. A rectangular grid a grouped apply returned
                // (group axis x static kernel axes -- the lswosa family grid)
                // has consumed the member axis, so every slot it has left
                // answers, and `extents(G)[0]` is the group count the
                // leading-axis fold's runtime loop bound reads.
                let raggedFamilySlot =
                    arrTy.IndexTypes |> List.exists (fun ix ->
                        match ix.IxKind with
                        | IxKRagged | IxKRaggedInline | IxKRaggedOpaque
                        | IxKDepInner
                        | IxKGroupMember
                        | IxKCompound | IxKCompoundDynamic | IxKSparse -> true
                        | _ -> false)
                if raggedFamilySlot then
                    Error (BuiltinArgErr "extents() on a ragged, grouped, or multi-rank compound/sparse array has no scalar answer for the masked/keyed/ragged dimensions. Use extents(row) on a peeled or indexed row, the lengths array, or extents on a rank-1 compound/sparse (which is its cardinality).")
                else
                // Multi-rank: tuple of Int64s, one per dimension
                let n = arrTy.IndexTypes.Length
                let tupleTy = IRTTuple (List.replicate n (IRTScalar ETInt64))
                Ok (extentsOfEvaluated env tArr tupleTy)))

/// `rank(e)` IS A COMPILE-TIME QUESTION (gap G796, the owner's ruling of 2026-12-24): it reads its operand's
/// type and evaluates nothing at run time, so a call there would drop its writes and its failure. The first
/// call in `e` that is not evaluated at compile time, with the message that refuses it. A call of a `static
/// function` is evaluated here. An uncomputed map runs nothing (formalism 10.2), and a lambda's body only
/// when it is called, so neither is searched; the operands of a map that `|> compute` forces are.
and internal runtimeCallUnderRank (env: TypeEnv) (operand: Expr) : (Expr * string) option =
    let headName (h: Expr) =
        match h.Kind with
        | ExprKind.ExprVar n -> Some n
        | ExprKind.ExprField ({ Kind = ExprKind.ExprVar m }, f) when (lookupVar m env).IsNone -> Some $"{m}.{f}"
        | _ -> None
    let isFunctionTyped (t: IRType) =
        match IR.stripUnits (env.Shared.Subst.Resolve t) with
        | FuncElem _ -> true
        | _ -> false
    // (a name that is no variable is an intrinsic, a cast or a constructor)
    let isCallHead (h: Expr) =
        match h.Kind, headName h with
        | ExprKind.ExprLambda _, _ -> true
        | _, Some n ->
            (match lookupVar n env with
             | Some info -> isFunctionTyped info.Type
             | None -> false)
        | _ -> (match inferExpr env h with Ok tH -> isFunctionTyped tH.Type | Error _ -> false)
    let refusal (h: Expr) (call: Expr) : string option =
        let bindFirst = "bind the call first: `let t = ...`, then `rank(t)`"
        let shown = match headName h with Some n -> $"the call of `{n}`" | None -> "the call"
        match headName h |> Option.filter env.StaticFunctions.ContainsKey with
        | Some n ->
            (match evalStaticValueExpr env call with
             | Ok _ -> None
             | Error msg ->
                 Some $"rank: the operand is read at compile time, and the call of the static function `{n}` could not be evaluated there ({msg}) -- {bindFirst}.")
        | None ->
            Some $"rank: the operand is read at compile time and never run, so {shown} would not happen; only a `static function` can be called there -- {bindFirst}."
    let mutable found = None
    let rec visit (forced: bool) (e: Expr) : unit =
        Blade.Unfold.mapExprPre (fun x ->
            if found.IsSome then Some x else
            match x.Kind with
            | ExprKind.ExprLambda _ -> Some x
            | ExprKind.ExprCompute inner when not forced -> visit true inner; Some x
            | ExprKind.ExprMethodFor _ | ExprKind.ExprObjectFor _ | ExprKind.ExprBinOp (_, OpApply, _, _) when not forced -> Some x
            | ExprKind.ExprApp (h, _) when isCallHead h ->
                (match refusal h x with
                 | Some why -> found <- Some (x, why)
                 | None -> ())
                Some x
            | _ -> None) e
        |> ignore
    visit false operand
    found

/// `extents(a)`, ITS OPERAND EVALUATED ONCE (gap G763). The compiled lanes answer a static extent from the
/// type and never render the operand, and a rank-k answer names the operand k times, so a call there ran no
/// time, or k times. An operand that runs code not proved free of effects and failures is bound to a let
/// first, as `let t = f(x)` then `extents(t)` is written. Left in place: a name, a field or a row of one, a
/// range (its bounds ARE the answer), a store's read (its metadata answers), and an uncomputed map, whose
/// extent evaluates nothing (formalism 10.2).
and private extentsOfEvaluated (env: TypeEnv) (tArr: TypedExpr) (resultTy: IRType) : TypedExpr =
    let droppable (te: TypedExpr) = Blade.Effects.isMovable (effectsOfBody env None te)
    let rec runs (te: TypedExpr) : bool =
        match te.Kind with
        | TExprVar _ | TExprRange _ | TExprDotDot _ | TExprReverse _ | TExprZip _
        | TExprMethodFor _ | TExprObjectFor _ | TExprApply _ | TExprFunctorMap _ | TExprCompose _
        | TExprParallel _ | TExprFusion _ | TExprChoice _ | TExprFallback _ | TExprGuard _ | TExprBind _
        | TExprPure _ | TExprSequence _ | TExprReplicate _ | TExprRead _ -> false
        | TExprField (o, _, _) -> runs o
        | TExprTupleIndex (o, k) -> runs o || runs k
        | TExprIndex (a, idxs, _) -> runs a || idxs |> List.exists runs
        // `|> compute` forces a NAMED map here
        | TExprCompute { Kind = TExprVar (name, vid, _) } ->
            (match lookupVar name env with
             | Some { VarId = v; TypedValue = Some ({ Kind = TExprApply _ } as map) } when v = vid -> not (droppable map)
             | _ -> env.Shared.DeferredAliasRoots.ContainsKey vid)
        | _ -> not (droppable te)
    let extentsOf (a: TypedExpr) = mkTyped (TExprExtents a) resultTy
    if not (runs tArr) then extentsOf tArr
    else
        let name = $"__exs{env.Shared.Builder.FreshId()}"
        let id = env.Shared.Builder.FreshId()
        let tb : TypedBinding = {
            Name = name; VarId = id; Type = tArr.Type
            Identity = None; IsMutable = false; IsLetMut = false; Ascribed = false; Value = tArr
            SubBindings = []; Destructure = DSPositional; PostChecks = []; ErasedType = None }
        mkTyped (TExprBlock ([ TStmtLet tb ], Some (extentsOf (mkTyped (TExprVar (name, id, None)) tArr.Type)))) resultTy



and inferSequence (env: TypeEnv) exprs : TypeResult<TypedExpr> =
    exprs |> List.map (inferExpr env) |> sequenceResults |> Result.bind (fun tExprs ->
        match tExprs with
        | [] -> Ok (mkTyped (TExprSequence []) IRTUnit)
        | [single] -> Ok single  // sequence(c) == c
        | _ ->
            // Unify all element types -- sequence is homogeneous
            let elemType = (List.head tExprs).Type
            let unifyResults =
                tExprs |> List.tail |> List.fold (fun acc e ->
                    acc |> Result.bind (fun () -> unify env.Shared.Subst elemType e.Type)) (Ok ())
            unifyResults |> Result.bind (fun () ->
                materializeArityVar env (List.head tExprs) "sequence"
                let resolved = env.Shared.Subst.Resolve(elemType)
                let n = tExprs.Length
                // Create anonymous Idx<N> for the sequence dimension
                let seqIdx = {
                    Id = env.Shared.Builder.FreshId()
                    Rank = 1
                    Extent = IRLit (IRLitInt (int64 n))
                    Symmetry = SymNone
                    Tag = Some "__seq"; IxKind = IxKSeq
                    Kind = SDimension
                    Dependencies = []
                }
                // Result type: prepend Idx<N> to the element type
                let resultType =
                    match resolved with
                    | ArrayElem arrTy ->
                        // Array elements: Idx<N> x inner index types
                        mkArrayLike { arrTy with IndexTypes = seqIdx :: arrTy.IndexTypes }
                    | IRTScalar _ | IRTUnitAnnotated _ | IRTIdxTagged _ | IRTNat _ | IRTTuple _ | IRTNamed _ ->
                        // Scalar elements: simple array Idx<N> -> the cell, its unit or index name kept
                        mkArrayArrow [seqIdx] resolved None
                    // (a value of a type its caller names, `x: T`: a scalar, or a row whose axes join this one)
                    | IRTInfer _ -> mkArrayArrow [seqIdx] resolved None
                    | _ ->
                        // Fallback to Float64 array for non-array, non-scalar
                        // resolved types -- arguably should be a typecheck error.
                        mkArrayArrow [seqIdx] (IRTScalar ETFloat64) None
                Ok (mkTyped (TExprSequence tExprs) resultType)))

/// The numpy-shaped-mistake guard for IMPLICIT method_for (stage-1 formers):
/// `(A, B) <@> kernel` over operands that COULD co-iterate (same index
/// structure) is the outer product, not a zip. When the former is implicit
/// there is no `method_for` on the page to signal that, so surface a one-time
/// steering warning. Suppressed when the operands are all the same array
/// (self-outer is the domain's core idiom) or the kernel is comm-annotated
/// (the user is thinking in symmetric-outer terms) -- and never emitted for
/// the explicit spelling, which states the intent already.
and warnImplicitOuterProduct (env: TypeEnv) (tLoop: TypedExpr) (rightResult: TypeResult<TypedExpr>) : unit =
    match tLoop.Kind with
    | TExprMethodFor info when info.Arrays.Length >= 2 && List.isEmpty info.SharedIndexTypes ->
        let allSameIdentity =
            match info.Identities with
            | [] -> true
            | first :: rest -> rest |> List.forall (sameIdentity first)
        let kernelComm =
            match rightResult with
            | Ok tR ->
                (match (resolveTypedExpr env tR).Kind with
                 // A declared anticomm counts too: the user who wrote it is
                 // thinking in symmetric-outer terms just as much as a comm
                 // author, and the steering note would be noise.
                 | TExprLambda li ->
                     li.IsCommutative
                     || not (List.isEmpty li.CommGroups)
                     || not (List.isEmpty li.AntisymGroups)
                 | TExprSection (OpAdd | OpMul | OpEq | OpNeq | OpAnd | OpOr) -> true
                 | TExprReynolds _ -> true
                 | _ -> false)
            | Error _ -> false
        let coIterable =
            match zipSharedRecords info.ArrayTypes with
            | Ok _ -> true
            | Error _ -> false
        if coIterable && not allSameIdentity && not kernelComm then
            // BL4004 (symmetry violation band): the note's own suppression rule
            // keys on a declared comm/antisymm, so it belongs with the
            // array-structure/symmetry codes. Minting a dedicated code is a
            // one-line follow-up once the branch's allocations settle.
            emitWarning env "BL4004" tLoop.Span ($"implicit method_for: `(A, B) <@> kernel` iterates the OUTER product of its {info.Arrays.Length} operands (structure-first default), not elementwise pairs. For elementwise co-iteration write `for (A, B) in range<...> <@> kernel` or `zip(A, B) <@> kernel`; write `method_for(...)` explicitly to confirm the outer product and silence this note.")
    | _ -> ()

/// Refuse a multi-leaf combinator (`<&!>` hard fusion, `<&>` parallel) whose
/// leaves include a deduced OrbIdx (iterated-wreath) output.
///
/// Both combinators MERGE loop nests: they build one `LoopNestCodeGen` per leaf
/// and emit their bodies under a shared header. A wreath leaf has no
/// `LoopNestCodeGen` at all -- its nest is the segment-peeled `orb_visit` one,
/// which is a whole-application emitter rather than a level list, so there is
/// nothing to merge and nothing to share a header with. Left alone, the leaf
/// builder reaches `buildSymmVec`, whose `failwith` surfaces as BL9001
/// "internal compiler error, please report it" -- the wrong story for a
/// language limitation. Refuse on the user-facing channel instead; the
/// `buildSymmVec` backstop stays for internal producers.
and internal wreathLeafRefusal (opName: string) (leaves: TypedExpr list) : TypeError option =
    let wreathOf (t: IRType) =
        match (match t with IRTComputation inner -> inner | other -> other) with
        | ArrayElem at -> at.IndexTypes |> List.tryFind (fun ix -> ix.Symmetry = SymWreath)
        | _ -> None
    leaves
    |> List.tryPick (fun (l: TypedExpr) -> wreathOf l.Type)
    |> Option.map (fun ix ->
        OrbitStorageUnsupported (ppOrbitLevels (orbitLevelsOf ix),
                                 sprintf "%s over a wreath-producing leaf (nest merging needs a level \
list to share, and a wreath's nest is the segment-peeled orb_visit traversal)" opName))

/// ---- Explicit numeric casts: Float32(x), Int64(floor(x)), Complex64(z) ----
/// A scalar type name in CALL position converts one numeric value -- the
/// explicit spelling of the conversions the language performs nowhere
/// implicitly. Same plain-call surface and shadowing rule as abs/complex;
/// the accepted heads and their targets are Types.numericCastTargets (the
/// type-position aliases included, so `Int` casts to Int32 and
/// `Float`/`Double` to Float64, exactly what those names mean after `:`).
///
/// Legality: int<->int (both directions, explicit narrowing wraps like the
/// C++ it compiles to), int->float, int->complex, float<->float,
/// float->complex, complex<->complex, and the identity. A complex source
/// never casts to a real/int target (project with real/imag/abs/arg). A
/// float source casts to an int target ONLY through a floor/ceil visible at
/// the cast site -- `Int64(floor(x))` -- so truncation is always spelled.
/// The gate is judged on the TYPED operand (`OpMath "floor"`), so a user
/// function shadowing floor does not license, and a rounded value that took
/// a detour through a let-binding refuses on purpose.
///
/// Units ride through unchanged (a cast changes representation width, not
/// the quantity); the float->int gate composes, since floor/ceil already
/// require a dimensionless operand. Nat/index-tagged sources read out as
/// the underlying integer -- one-way on purpose: no cast target is ever a
/// Nat/index type, so provenance (bounds safety) cannot be laundered back in.
and inferNumericCast (env: TypeEnv) (span: Span) (name: string) (target: ElemType) (arg: Expr) : TypeResult<TypedExpr> =
    let isIntElem = function ETInt32 | ETInt64 | ETNat32 | ETNat64 -> true | _ -> false
    let isFloatElem = function ETFloat32 | ETFloat64 -> true | _ -> false
    let isComplexElem = function ETComplex64 | ETComplex128 -> true | _ -> false
    let isRoundedOperand (t: TypedExpr) =
        match t.Kind with
        | TExprUnaryOp (OpMath name, _) -> Blade.GradCommon.isRoundingIntrinsic name
        | _ -> false
    let complexSourceErr () =
        Error (InvalidCast ($"{name}() cannot cast a complex value: project a real component first -- "
                            + "real(z), imag(z), abs(z), or arg(z)."))
    let roundingGateErr () =
        Error (InvalidCast ($"{name}() would truncate a float: spell the rounding at the cast site -- "
                            + $"{name}(floor(x)), {name}(ceil(x)), {name}(round(x)) or {name}(trunc(x))."))
    // A cast CONVERTS (the owner's ruling on D4's review, G469): it is no width context for a rand draw, so
    // `Float32(r.uniform_at(...))` is the Float64 draw rounded to nearest, exactly as `let d = r.uniform_at(...);
    // Float32(d)` -- naming a sub-expression never changes a value. Any context the cast itself sits in does not
    // reach through it either.
    let argEnv = if env.RandContextWidth.IsSome then { env with RandContextWidth = None } else env
    inferExpr argEnv arg |> Result.bind (fun tArg ->
        // ROUND 6, THE CAST SEAM (rule 7): a literal-only operand -- or an
        // array-literal nest of them -- takes the CAST'S width: `Float64(0.1)`
        // is the double nearest 0.1, never the Float32 0.1 widened, and the
        // same-class cast is no conversion at all (no cast node). Across
        // classes the cast stays a conversion; a float literal-only operand of
        // a COMPLEX cast first takes the component width (`Complex128(0.1)`).
        // The literal must FIT that width, as under an annotation (decision D15, 2026-12-27): `Int32(5000000000)`,
        // `Float32(1e40)` and `Nat32(-1)` are BL3020. A wrap or an infinity on purpose is converted from a name. Only a
        // cast the user wrote is judged; one an elaborator builds converts its constant.
        let rec misfit (e: TypedExpr) =
            match e.Kind with
            | TExprArrayLit (cells, _) -> cells |> List.tryPick misfit
            | _ -> literalOnlyMisfit env.Shared.Subst target e |> Option.map (fun text -> (e, text))
        match (if UserCasts.isUserCast span then misfit tArg else None) with
        | Some (literal, text) ->
            if literal.Span.StartLine > 0 then setCurrentExprSpan literal.Span
            Error (ImplicitNumericMix (LiteralDefaults.misfitMessage target text))
        | None ->
        match castOfLiteralOnly env span target tArg with
        | Some ({ Kind = TExprArrayLit _ } as node) ->
            // The explicit cast fixes the entire array's width. Keep a value
            // boundary around the optimized literal nest, just as the scalar
            // arm keeps its identity cast: later call adaptation must neither
            // retype it nor mistake it for an uncommitted array-literal peer.
            // Computing an already materialized value is the identity.
            Ok (mkTypedSpan (TExprCompute node) node.Type span)
        // A scalar keeps its cast node (over the operand now AT the cast's
        // width, so it converts nothing): the cast FIXED the width, so the
        // result is no literal-only expression a later seam may retype.
        | Some node -> Ok (mkTypedSpan (TExprUnaryOp (OpCast name, node)) (IRTScalar target) span)
        | None ->
        let tArg =
            match literalOnlyElem env.Shared.Subst tArg with
            | Some le when litClassOf le = 1 && litClassOf target = 2 ->
                retypeLiteralOnly env.Shared.Subst (if target = ETComplex64 then ETFloat32 else ETFloat64) tArg
                |> Option.defaultValue tArg
            // Any other CROSS-class cast of a literal-only operand converts it
            // from its class's wide width (Int64 / Float64): the cast fixed the
            // result, and the operand computes as it always did.
            | Some le when litClassOf le <> litClassOf target ->
                (match wideOfClass (litClassOf le) with
                 | Some w -> retypeLiteralOnly env.Shared.Subst w tArg |> Option.defaultValue tArg
                 | None -> tArg)
            | _ -> tArg
        // A literal argument's width-flexible var binds to its default first,
        // so a CROSS-class cast is a conversion of a concretely-typed value.
        let rec literalDefault (k: TypedExprKind) =
            match k with
            | TExprLit (LitInt n) -> Some (LiteralDefaults.intDefault n)
            | TExprLit (LitFloat f) -> Some (LiteralDefaults.floatDefault f)
            | TExprUnaryOp (OpNeg, inner) -> literalDefault inner.Kind
            | _ -> None
        let bindLit =
            match env.Shared.Subst.Resolve tArg.Type, literalDefault tArg.Kind with
            | IRTInfer _, Some et -> unify env.Shared.Subst tArg.Type (IRTScalar et)
            | _ -> Ok ()
        bindLit |> Result.bind (fun () ->
        // A CARET operand (`row: T^1`) in a generic body is a rank-k array by
        // declaration: give it its array shape (the demand every array
        // intrinsic issues, materializeArityVar -- index and element
        // variables stay the declaration's own), so the cast lifts
        // elementwise like any array's and its result keeps the operand's
        // shape (formalism 2.4: a cast converts the value type only).
        (match IR.stripUnits (env.Shared.Subst.Resolve tArg.Type) with
         | IRTInfer vid when env.InCallableBody && typesDeclarationBody env && env.Shared.Subst.IsPolymorphicId vid ->
             (match env.Shared.Subst.GetArityConstraint vid with
              | Some k when k >= 1 -> materializeArityVar env tArg name
              | _ -> ())
         | _ -> ())
        let resolved = env.Shared.Subst.Resolve tArg.Type
        match textLabelCastRefusal env name resolved with
        | Some e -> Error e
        | None ->
        let mkCast (resTy: IRType) =
            Ok (mkTypedSpan (TExprUnaryOp (OpCast name, tArg)) resTy span)
        let scalarResult (units: UnitSig option) =
            match units with
            | Some u -> IRTUnitAnnotated (IRTScalar target, u)
            | None -> IRTScalar target
        let judgeScalar (src: ElemType) (units: UnitSig option) =
            match src with
            // A Bool converts to 1 / 0 (formalism 2.4: the explicit conversion).
            | ETString | ETUnit ->
                Error (InvalidCast $"{name}() expects a numeric operand; got {ppIRType resolved}.")
            | _ when isComplexElem src && not (isComplexElem target) -> complexSourceErr ()
            | _ when isFloatElem src && isIntElem target && not (isRoundedOperand tArg) -> roundingGateErr ()
            | _ -> mkCast (scalarResult units)
        match resolved with
        | ArrayElem arr ->
            // ARRAY operand: lift elementwise, the same eager synthesis as
            // `cos(A)` -- `(method_for(A) <@> kernel) |> compute`. The
            // kernel must be a LAMBDA (a cast head is not a value); its
            // param stays unannotated: the cast defers inside the body and
            // apply-site unification binds the param to the element type
            // (units ride through kernelBodyUnits' OpCast rule). Element
            // CLASS is judged here so the message names the cast.
            let elemBare = IR.stripUnits (env.Shared.Subst.Resolve arr.ElemType)
            let castOf (e: Expr) = mkExpr e.Span (ExprApp (mkExpr e.Span (ExprVar name), [e]))
            let liftOver (source: Expr) (mkBody: Expr -> Expr) =
                let sp = arg.Span
                let param : LambdaParam = { Name = "__castv"; Type = None; Default = None; NameSpan = noSpan }
                let body = mkBody (mkExpr sp (ExprVar "__castv"))
                inferExpr env (mkExpr sp (ExprCompute (mkExpr sp (ExprBinOp (Elementwise, OpApply,
                    mkExpr sp (ExprMethodFor [source]),
                    mkExpr sp (ExprLambda ([param], None, body)))))))
            // A GENERIC element (a caret parameter's cells, `row: T^1`): the
            // class is the instance's, so the legality is judged per call
            // (GOCast), as for a generic scalar below.
            (match elemBare with
             | IRTInfer eid when env.InCallableBody && typesDeclarationBody env && env.Shared.Subst.IsPolymorphicId eid ->
                 let rounded =
                     match arg.Kind with
                     | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar rname }, [_]) when Blade.GradCommon.isRoundingIntrinsic rname -> true
                     | _ -> isRoundedOperand tArg
                 (match env.CurrentGenericObligations with
                  | Some acc -> acc.Add(GOCast (eid, name, target, rounded))
                  | None -> ())
             | _ -> ())
            // The direct spelling `Int64(floor(A))` fuses rounding and cast
            // into ONE kernel over floor's own operand (one traversal, and
            // the gate stays visible in the synthesized body).
            let roundedCall =
                match arg.Kind with
                | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar rname }, [inner])
                       when Blade.GradCommon.isRoundingIntrinsic rname && (lookupVar rname env).IsNone -> Some (rname, inner)
                | _ -> None
            let fusedRounding () =
                roundedCall |> Option.map (fun (rname, inner) ->
                    liftOver inner (fun v -> castOf (mkExpr v.Span (ExprApp (mkExpr v.Span (ExprVar rname), [v])))))
            match elemBare with
            // A Bool array (a mask) converts cell by cell to 1 / 0.
            | IRTScalar (ETString | ETUnit) ->
                Error (InvalidCast $"{name}() expects numeric elements; got an array of {ppIRType elemBare} elements.")
            | IRTScalar src when isComplexElem src && not (isComplexElem target) -> complexSourceErr ()
            // A GENERIC element (`x: T^1`) rounded at the cast site: fused
            // the same way, so the kernel's cast sees its floor (lifting the
            // floor alone first typed its cells Float64 with no rounding in
            // sight of the cast -- refused at the declaration). The
            // instance's class is judged per call (GOCast, above).
            | IRTInfer _ when isIntElem target && roundedCall.IsSome -> (fusedRounding ()).Value
            | IRTScalar src when isFloatElem src && isIntElem target ->
                // Rounding gate, array flavor: the fused spelling above;
                // anything else refuses with the kernel spelling.
                (match fusedRounding () with
                 | Some r -> r
                 | None ->
                     Error (InvalidCast ($"{name}() would truncate float elements: spell the rounding at the "
                                         + $"cast site -- {name}(floor(A)) / {name}(ceil(A)) -- or put both in "
                                         + $"one kernel: method_for(A) <@> lambda(v) -> {name}(floor(v))")))
            | _ -> liftOver arg castOf
        | _ ->
            let bare = IR.stripUnits resolved
            let units = IR.getUnits resolved
            match bare with
            | IRTScalar src -> judgeScalar src units
            | IRTNat _ -> mkCast (scalarResult units)
            | IRTIdxTagged (inner, _) ->
                (match IR.stripUnits inner with
                 | IRTScalar src -> judgeScalar src units
                 | _ -> Error (InvalidCast $"{name}() expects a numeric operand; got {ppIRType resolved}."))
            | IRTInfer vid when env.InLambdaBody && not (env.InNestedDeclaration && env.Shared.Subst.IsPolymorphicId vid) ->
                // KERNEL-BODY DEFERRAL, same shape as the math intrinsics'
                // IRTInfer arm: the operand is a kernel parameter apply-site
                // unification has not bound yet. The legality judgment needs
                // the source, so buildApplyInfo's findBadDeferredCast re-judges
                // this node once the param is bound. The RESULT is one number of
                // the target type -- or, where the body turned out to ask for a
                // row (CastsKeepShape, gap G1151), "the operand with element
                // `target`" until the operand is known (Subst.ElemCastVar).
                let subst = env.Shared.Subst
                if not env.CastsKeepShape || subst.IsCellVariable vid || subst.IsIndexDefault vid || (subst.GetLiteralDefault vid).IsSome then
                    mkCast (IRTScalar target)
                else mkCast (subst.ElemCastVar (vid, target))
            | IRTInfer vid when env.InCallableBody && env.Shared.Subst.IsPolymorphicId vid ->
                // GENERIC CAST: the operand's element is a SIGNATURE variable
                // of the function being declared (`Float64(reduce(row, (+)))`
                // over `row: T^1`). Its source class is decided per call
                // site, by the same instantiation IR monomorphization
                // specializes on, so the legality judgment moves there with
                // it: every call is judged against the instance the call
                // judgment built (TypeCheckSupport.genericObligationClash), and the
                // specialized body is judged again after monomorphization
                // (IRValidate's cast sweep) for the seams no call judgment
                // sees (eta-wrapped kernels). The result is the target,
                // carrying the operand's unit like every cast.
                //
                // SHAPE: a cast converts the VALUE TYPE only (formalism 2.4).
                // A variable a PARAMETER is declared as (`x: T`, which an
                // array instantiates as readily as a scalar) or an earlier
                // cast's open result has no rank here, so the result is the
                // element-cast variable "T with element `target`" (Subst.
                // ElemCastVar), which each instance resolves to its own shape
                // -- `Float64(x)` over an Int64 matrix is a Float64 matrix. A
                // variable that is only ever a scalar (an array's element,
                // `reduce(row, (+))`) keeps the scalar target.
                let paramTopVar =
                    currentParamTypes env
                    |> List.exists (fun t ->
                        match env.Shared.Subst.Resolve (IR.stripUnits t) |> IR.stripUnits with
                        | IRTInfer r -> r = vid
                        | _ -> false)
                match env.Shared.Subst.GetElemCast vid with
                | Some (_, earlier) ->
                    // A cast of a cast: the source element is the earlier
                    // target, known here.
                    (match castLegality name target earlier (isRoundedOperand tArg) with
                     | Some msg -> Error (InvalidCast msg)
                     | None ->
                         let r = env.Shared.Subst.ElemCastVar(vid, target)
                         mkCast (match units with Some u -> IRTUnitAnnotated (r, u) | None -> r))
                | None ->
                (match env.CurrentGenericObligations with
                 | Some acc -> acc.Add(GOCast (vid, name, target, isRoundedOperand tArg))
                 | None -> ())
                if paramTopVar then
                    let r = env.Shared.Subst.ElemCastVar(vid, target)
                    mkCast (match units with Some u -> IRTUnitAnnotated (r, u) | None -> r)
                else
                    mkCast (scalarResult units)
            | IRTInfer _ ->
                Error (InvalidCast ($"{name}() needs a concretely-typed operand, and this one's type is not "
                                    + "determined here -- annotate the value (or the parameter it came from) "
                                    + "with a concrete numeric type."))
            | _ ->
                Error (InvalidCast $"{name}() expects a numeric operand; got {ppIRType resolved}.")))

/// `T(x)` in a generic body: a TYPE VARIABLE in cast position converts a scalar to the instance's ELEMENT type (the
/// owner's D4 ruling, 2026-12-15; formalism 2.4). `T` is the declaration's variable of that name: a scalar `T`, or
/// the element of a caret `T^k` (`row: T^1`). The conversion is defined for floating-point instances only -- Float32,
/// Float64, Complex64, Complex128 -- so the restriction is an obligation on the variable (GOFloatInstanceCast), judged
/// at each call -- except for an integer LITERAL, which is the instance's number at an integer instance too, so `T(0)`
/// and `T(1)` are its zero and one (decision G1087, GOLiteralInstanceCast). An integer or float of another width converts as the written cast of that type would, into a complex
/// as (value, 0). The result carries the operand's unit, as every cast does (a count converts to a plain number at a
/// `Float64<meters>` instance). Lowered to a carrier monomorphization resolves (IR.typeVarCastCarrier).
and inferTypeVarCast (env: TypeEnv) (span: Span) (name: string) (args: Expr list) : TypeResult<TypedExpr> =
    match args with
    | [ arg ] ->
        // The instance element the cast converts to.
        let elemVar () : Result<IRType, TypeError> =
            let vars = env.Shared.Subst.TypeVarsNamed name
            // (`T^0`, else the cell of a bare `T`, else a caret's element)
            let spelled (k: int) = vars |> List.tryFind (fun (_, k2) -> k2 = k)
            match spelled 0, spelled Subst.BareLetter, vars |> List.tryFind (fun (_, k) -> k >= 1) with
            | Some (tv, _), _, _ -> Ok tv
            // A bare `T` has any rank, and `T(1)` is one cell of it, the letter's `T^0`: beside `x: T` it meets `x` as a
            // scalar meets an array (formalism 5.1), so `x + T(1)` adds one to every cell of a row (gap G1450).
            | None, Some (tv, _), _ ->
                let rec cellOf (t: IRType) =
                    match IR.stripUnits (env.Shared.Subst.Resolve t) with
                    | ArrayElem at -> cellOf at.ElemType
                    | _ -> t
                (match IR.stripUnits (env.Shared.Subst.Resolve tv) with
                 | IRTInfer vid ->
                     if env.Shared.Subst.LettersInScope |> List.exists (fun (n, _, _) -> n = name)
                     then Ok (env.Shared.Subst.LookupOrCreateTypeVar (name, 0, env.Shared.Builder))
                     else Ok (env.Shared.Subst.CellVar vid)
                 | _ -> Ok (cellOf tv))
            | None, None, Some (tv, k) ->
                // A caret variable is the whole array: give it its array shape (the demand an array intrinsic over the
                // parameter makes, materializeArityVar), and convert to its element.
                let probe = mkTypedSpan (TExprLit LitUnit) tv span
                requireArrayArgMinRank env probe $"{name}(x)" k |> Result.bind (fun arr -> Ok arr.ElemType)
            | None, None, None -> Error (UnboundVariable name)
        // The operand first: extents(row) gives a caret parameter its array shape the way every array intrinsic does.
        inferExpr env arg |> Result.bind (fun tArg ->
        elemVar () |> Result.bind (fun elemTy ->
            // A literal operand converts from its class's wide width (as a cross-class cast of a literal does).
            let written = tArg
            let integerLiteral = literalOnlyElem env.Shared.Subst tArg |> Option.exists (fun et -> litClassOf et = 0)
            let tArg =
                match literalOnlyElem env.Shared.Subst tArg with
                | Some le ->
                    (match wideOfClass (litClassOf le) with
                     | Some w -> retypeLiteralOnly env.Shared.Subst w tArg |> Option.defaultValue tArg
                     | None -> tArg)
                | None -> tArg
            let resolved = env.Shared.Subst.Resolve tArg.Type
            let units = IR.getUnits resolved
            let source =
                match IR.stripUnits resolved with
                | IRTScalar et -> Some et
                | IRTNat _ -> Some ETInt64
                | IRTIdxTagged (inner, _) -> (match IR.stripUnits inner with IRTScalar et -> Some et | _ -> None)
                | _ -> None
            match source with
            | Some (ETInt32 | ETInt64 | ETNat32 | ETNat64 | ETFloat32 | ETFloat64) ->
                let target = IR.stripUnits (env.Shared.Subst.Resolve elemTy)
                let result = match units with Some u -> IRTUnitAnnotated (target, u) | None -> target
                match target with
                | IRTInfer vid ->
                    (match env.CurrentGenericObligations with
                     | Some acc -> acc.Add(if integerLiteral then GOLiteralInstanceCast (vid, name, written) else GOFloatInstanceCast (vid, name))
                     | None -> ())
                    Ok (mkTypedSpan (TExprUnaryOp (OpCast name, tArg)) result span)
                // The element is already concrete here: the cast to it, refused off the floating-point types.
                | IRTScalar ((ETFloat32 | ETFloat64 | ETComplex64 | ETComplex128) as et) ->
                    inferNumericCast env span (castNameOf et) et arg
                | IRTScalar ((ETInt32 | ETInt64 | ETNat32 | ETNat64) as et) when integerLiteral ->
                    (match literalOnlyMisfit env.Shared.Subst et written with
                     | Some text -> Error (ImplicitNumericMix (LiteralDefaults.misfitMessage et text))
                     | None -> inferNumericCast env span (castNameOf et) et arg)
                | t ->
                    Error (InvalidCast ($"{name}(x) converts to the element type of {name}, which is defined for floating-point "
                                        + $"types only (Float32, Float64, Complex64, Complex128); here it is {ppIRType t}."))
            | Some (ETComplex64 | ETComplex128) ->
                Error (InvalidCast ($"{name}(x) converts a real number; a complex value has no single conversion -- "
                                    + "project a component first, real(z) or abs(z)."))
            | None when (match IR.stripUnits resolved with IRTInfer _ -> true | _ -> false) ->
                Error (InvalidCast ($"{name}(x) needs an operand whose type is known where it stands, and this one's is still open -- "
                                    + "write the type of the parameter it comes from (`lambda(x, i: Int64) -> ..`)."))
            | _ ->
                Error (InvalidCast ($"{name}(x) converts a scalar number to the instance's element type; got "
                                    + $"{ppIRType resolved}. For an array, map the conversion over its cells."))))
    | _ -> Error (InvalidCast $"{name}(x) takes exactly 1 argument (got {args.Length}): a type-variable cast converts one value.")

/// ARITHMETIC ON A `let rec` STEP ORDINAL (SharedTables.RecStepVars) is a POSITION: typed
/// as the plain integer it is for the operator itself (this predates the
/// position rule of inferArithType, G289, and keeps its own tag choice), and the arithmetic result
/// keeps the axis tag for the nominal rule -- `prefix(n - 1)`, `u((n + 1) %
/// 5)` -- exactly as an unannotated `range<I>` kernel parameter's arithmetic
/// does (formalism 3.10, "Positions and casts"). A comparison is a Bool.
and inferBinOp env mode op left right : TypeResult<TypedExpr> =
    let steps = env.Shared.RecStepVars
    let stepNames =
        if steps.Count = 0 then Map.empty
        else
            let rec scan (acc: Map<string, IRId * string>) (e: Expr) =
                match e.Kind with
                | ExprKind.ExprVar v ->
                    (match lookupVar v env with
                     // Still bound at its tag: a nested operand of an outer
                     // position (`(n + 1) % 5`) is typed under the outer's
                     // plain rebinding and keeps a plain type until the top.
                     | Some vi when steps.ContainsKey vi.VarId && vi.Type.IsIRTIdxTagged ->
                         Map.add v (vi.VarId, steps[vi.VarId]) acc
                     | _ -> acc)
                | ExprKind.ExprBinOp (Elementwise, (OpAdd | OpSub | OpMul | OpDiv | OpMod), l, r) -> scan (scan acc l) r
                | ExprKind.ExprUnaryOp (OpNeg, x) -> scan acc x
                | _ -> acc
            match op with
            | OpAdd | OpSub | OpMul | OpDiv | OpMod
            | OpEq | OpNeq | OpLt | OpLe | OpGt | OpGe when mode = Elementwise -> scan (scan Map.empty left) right
            | _ -> Map.empty
    if stepNames.IsEmpty then
        // Round 6: a literal-only result widened by its exact value.
        inferBinOpCore env mode op left right |> Result.map (widenLiteralOnlyByValue env.Shared.Subst)
    else
        let plainEnv =
            stepNames |> Map.fold (fun e name (vid, _) -> bindVarSimple name vid (IRTScalar ETInt64) e) env
        // Two ordinals of DIFFERENT axes in one position (nested let recs) keep
        // the first one's tag; the nominal rule then judges where it is used.
        let tag = stepNames |> Map.toList |> List.head |> snd |> snd
        inferBinOpCore plainEnv mode op left right
        |> Result.map (fun te ->
            match op, IR.stripUnits (env.Shared.Subst.Resolve te.Type) with
            | (OpAdd | OpSub | OpMul | OpDiv | OpMod), IRTScalar (ETInt64 | ETInt32 | ETNat32 | ETNat64) ->
                { te with Type = IRTIdxTagged (IRTScalar ETInt64, IRefNamed tag) }
            | _ -> te)

and inferBinOpCore env mode op left right : TypeResult<TypedExpr> =
    // REDUCTION JOIN, Form 1: `object_for(<&!>) <@> (r1, r2, ...)`. The
    // fusion operator as the kernel of a loop former (operator sections are
    // already legal kernels) applied over a PACK of reductions joins them into
    // one traversal answering a Tuple<k>. Matched on the SURFACE, before the
    // former/kernel classification below, because the pack elements are legs
    // to be normalized -- not arrays to be iterated over.
    //
    // Only when the leading leg is written as a REDUCTION. The same shape over
    // deferred MAPS is n-ary map fusion answering k arrays and predates joins
    // (loops/029); `isJoinLegShape` is what keeps the two readings apart.
    let joinPackLegs =
        match op, left.Kind with
        | OpApply, ExprKind.ExprObjectFor { Kind = ExprKind.ExprSection OpFusion } ->
            let legs =
                match right.Kind with
                | ExprKind.ExprTuple legs -> legs
                | _ -> [right]
            (match legs with
             | first :: _ when isJoinLegShape first -> Some legs
             | _ -> None)
        | _ -> None
    // `object_for(<@>) <@> ((L1, f1), (L2, f2))` with the pairs written out IS
    // `(L1 <@> f1, L2 <@> f2)`: each kernel meets its own loop, so a generic
    // declaration there is the instance that loop takes.
    let writtenPairs =
        match op, left.Kind, right.Kind with
        | OpApply, ExprKind.ExprObjectFor { Kind = ExprKind.ExprSection OpApply }, ExprKind.ExprTuple pairs when pairs.Length >= 2 ->
            pairs
            |> List.map (fun p ->
                match p.Kind with
                | ExprKind.ExprTuple [ loop; kernel ] -> Some (inheritSpan p (ExprKind.ExprBinOp (mode, OpApply, loop, kernel)))
                | _ -> None)
            |> List.fold (fun acc a -> match acc, a with Some xs, Some x -> Some (xs @ [ x ]) | _ -> None) (Some [])
        | _ -> None
    match joinPackLegs, writtenPairs with
    | Some legs, _ -> inferReductionJoin env legs right
    | None, Some applied -> inferExpr env (inheritSpan right (ExprKind.ExprTuple applied))
    | None, None ->

    match op with
    | OpApply ->
        inferApplyOp env left right mode

    | OpBind ->
        // >>= : Computation alpha x (alpha -> Computation beta) -> Computation beta
        // Result type is the return type of the continuation
        inferExpr env left |> Result.bind (fun tL ->
        inferExpr env right |> Result.bind (fun tR ->
            // Path 1 follow-on: propagate type info from the computation
            // into the continuation. Without this, a continuation like
            // `lambda(arr) -> method_for(arr) <@> ...` has arr left as
            // IRTInfer (because the body's `method_for(arr)` doesn't
            // pin it), and codegen subsequently emits arr's type as
            // a default scalar -- which doesn't match the array-typed
            // computation flowing in. Unify the continuation's first
            // param with alpha (the computation's element type, unwrapping
            // an explicit IRTComputation if present).
            let alpha =
                match tL.Type with
                | IRTComputation t -> t
                | t -> t
            let unifyResult =
                match tR.Type with
                | FuncElem (paramTys, _) when paramTys.Length >= 1 ->
                    unify env.Shared.Subst (List.head paramTys) alpha
                | _ -> Ok ()
            unifyResult |> Result.bind (fun () ->
                let resultType =
                    match tR.Type with
                    | FuncElem (_, retType) -> retType  // k : alpha -> beta, result is beta
                    | _ -> tR.Type  // If not a function, use right's type directly
                Ok (mkTyped (TExprBind (tL, tR)) resultType))))

    | OpParallel ->
        inferExpr env left |> Result.bind (fun tL ->
        inferExpr env right |> Result.bind (fun tR ->
            match wreathLeafRefusal "<&>" [tL; tR] with
            | Some e -> Error e
            | None -> Ok (mkTyped (TExprParallel (tL, tR)) (joinTupleType (env.Shared.Subst.Resolve tL.Type) (env.Shared.Subst.Resolve tR.Type)))))

    | OpFusion ->
        inferExpr env left |> Result.bind (fun tL ->
        inferExpr env right |> Result.bind (fun tR ->
            match wreathLeafRefusal "<&!>" [tL; tR] with
            | Some e -> Error e
            | None -> Ok (mkTyped (TExprFusion (tL, tR)) (joinTupleType (env.Shared.Subst.Resolve tL.Type) (env.Shared.Subst.Resolve tR.Type)))))

    | OpFunctor ->
        // <$> : (alpha -> beta) x Computation alpha -> Computation beta
        // f <$> c  transforms the result of computation c by applying f
        // (a generic declaration as f: an instance of it, G637)
        match left.Kind with
        | ExprKind.ExprLambda ([ { Type = None } ], _, _) ->
            // (a refused operand: the lambda's own error comes first, as written)
            (match inferExpr env right with
             | Error e -> inferExpr env left |> Result.bind (fun _ -> Error e)
             | Ok tC -> stageLambda env left tC |> Result.bind (fun tF -> inferStageOver env tF tC))
        | _ ->
        inferExpr env left |> Result.bind (stageInstance env) |> Result.bind (fun tF ->
        inferExpr env right |> Result.bind (fun tC ->
            inferStageOver env tF tC))

    | OpArrayProd ->
        inferArrayProdOp env left right mode op

    | OpChoice ->
        inferExpr env left |> Result.bind (fun tL ->
        inferExpr env right |> Result.bind (fun tR ->
            // (A literal takes the width of the value beside it, as beside an operator, gap G1086.)
            let known (t: TypedExpr) = (operandMixElem env t.Type).IsSome
            let tL, tR = if known tL && known tR then adaptLiteralOperands env OpAdd tL tR else tL, tR
            // The two alternatives are one value's two sources, so they must
            // agree (the result was discarded, and the node typed from the
            // left alone).
            // (A range beside an array that is kept is the array of its positions, as in an arm of an `if`, G1150.)
            let virtualArray (t: TypedExpr) = match env.Shared.Subst.Resolve t.Type with ArrayElem at -> Some at.IsVirtual | _ -> None
            let beside (own: TypedExpr) (other: TypedExpr) =
                if virtualArray own = Some true && virtualArray other = Some false then storeRange env (fun () -> "this side of `<|>`") None own else Ok own
            beside tL tR |> Result.bind (fun tL ->
            beside tR tL |> Result.bind (fun tR ->
            unify env.Shared.Subst tL.Type tR.Type |> Result.bind (fun () ->
                match keptIndexClash env tL.Type tR.Type with
                | Some how -> Error (TypeMismatchErr $"the two sides of `<|>` are over two index types: on the right, {how}. Choose the mask first and filter once")
                | None ->
                    let choice = mkTyped (TExprChoice (tL, tR)) tL.Type
                    noteStagedReynolds env choice
                    Ok choice)))))

    | OpFallback ->
        inferFallbackOp env left right

    | OpComposeMeth ->
        // @>> : Computation alpha x Computation beta -> Computation beta,
        // two applications of ONE method loop (formalism 10.3, decision G336).
        // Result type is the right side's type
        inferExpr env left |> Result.bind (fun tL ->
        inferExpr env right |> Result.bind (fun tR ->
            match composedLoopError env (tL, tR) with
            | Some (at, e) ->
                if at.StartLine > 0 then setCurrentExprSpan at
                Error e
            | None -> Ok (mkTyped (TExprCompose (op, tL, tR)) tR.Type)))

    | OpComposeObj ->
        // >>@ : ObjectLoop x ObjectLoop -> ObjectLoop
        // Preserve as loop type so inferApply can handle application
        inferExpr env left |> Result.bind (fun tL ->
        inferExpr env right |> Result.bind (fun tR ->
            // Result type: preserve right side's loop type (since g determines output shape)
            let resultType = 
                match tR.Type with
                | IRTLoop _ -> tR.Type
                | _ -> tL.Type
            Ok (mkTyped (TExprCompose (OpComposeObj, tL, tR)) resultType)))

    | OpCompose ->
        inferComposeOp env left right op

    | OpCons ->
        inferExpr env left |> Result.bind (fun tL ->
        inferExpr env right |> Result.bind (fun tR ->
            let resTy = match tR.Type with
                         | IRTTuple ts -> IRTTuple (tL.Type :: ts)
                         | _ -> IRTTuple [tL.Type; tR.Type]
            Ok (mkTyped (TExprBinOp (mode, op, tL, tR)) resTy)))

    | _ ->
        // BOUND, not returned: a returned hand-off into a moved rule with more stack arguments goes through the
        // runtime's tail-call helper (TypeCheckInferEntries.fs).
        // TAILCALLS-OFF: tail calls are off since 2026-11-30 (Blade.fsproj); the binding is no longer needed for speed.
        match inferArithBinOp inferEntries env left right op mode with
        | Ok t -> Ok t
        | Error e -> Error e

/// A stage's unannotated LAMBDA, typed after the operand `tC` it is over, with the
/// seed and the width hint the kernel of `method_for(c) <@> f` takes from its cells
/// (inferApplySeededKernel; gap G818).
and stageLambda (env: TypeEnv) (stage: Expr) (tC: TypedExpr) : TypeResult<TypedExpr> =
    match stage.Kind, env.Shared.Subst.Resolve tC.Type with
    | ExprKind.ExprLambda (parms, wc, body), ArrayElem at ->
        let hint =
            match IR.stripUnits (env.Shared.Subst.Resolve at.ElemType) with
            | IRTScalar (ETFloat32 | ETInt32 | ETNat32 | ETNat64 | ETComplex64 as et) -> Some et
            | _ -> None
        inferLambdaHinted env parms wc body [ enumValueTypeOfElem env at.ElemType ] [ hint ]
        |> Result.map (fun tF -> { tF with Span = stage.Span })
    | _ -> inferExpr env stage

and inferApplyOp (env: TypeEnv) (left: Expr) (right: Expr) (mode: BinOpMode) : TypeResult<TypedExpr> =
    match left.Kind, right.Kind with
    // `object_for(<$>) <@> (f, g, c)` with a lambda among its stages is `f <$> (g <$> c)`.
    | ExprKind.ExprObjectFor { Kind = ExprKind.ExprSection OpFunctor }, ExprKind.ExprTuple (_ :: _ :: _ as parts)
            when parts |> List.exists _.Kind.IsExprLambda ->
        inferExpr env (List.reduceBack (fun f c -> mkExpr right.Span (ExprKind.ExprBinOp (Elementwise, OpFunctor, f, c))) parts)
    | _ ->
    // A bare named-function reference on the kernel side (the right
    // operand of <@>) is eta-expanded to lambda(__k..) -> f(__k..) so it
    // matches the existing TExprLambda kernel arm in inferApply.
    // A kernel LAMBDA over INTEGER EnumIdx values -- `method_for(range<R>)`
    // or an array of R -- is typed with its parameters SEEDED as R: a value
    // of R is a key (D2), and the body's arithmetic and comparisons observe
    // it (inferBinOpCore's observeKey) only if the parameter is known to be
    // one while the body is typed. Left open, `r + 1` took r's own type and
    // the kernel's result read as a value of R.
    //
    // R3: `object_for(k) <@> codes` with `k` a NAMED callable (a let-bound
    // lambda value or a function) over ONE rank-1 array of R keys is the
    // map `method_for(codes) <@> k` (formalism 6: the same arrays against
    // the same kernel), and is typed as that one: there the kernel meets
    // its operand while it is typed (a lambda value is instantiated at the
    // apply, a function is called from a wrapper seeded R), so its
    // arithmetic observes the keys. Typed through the object former, the
    // lambda value's body had been typed before it met R, and its `c + 1`
    // read as a value of R (refused, BL4003).
    let objectForOverKeys =
        match left.Kind, right.Kind with
        | ExprKind.ExprObjectFor ({ Kind = ExprKind.ExprVar kname } as k), ExprKind.ExprVar aname ->
            (match lookupVar kname env, lookupVar aname env with
             | Some ki, Some ai ->
                 // Any kernel value but a former, an array or a pack (an
                 // arity mismatch is the same error in either spelling).
                 let unaryCallable =
                     let kTy = match ki.Scheme with Some sc -> sc.Body | None -> ki.Type
                     match IR.stripUnits (env.Shared.Subst.Resolve kTy) with
                     | IRTLoop _ | ArrayElem _ | IRTTuple _ -> false
                     | FuncElem (ps, _) -> not (ps |> List.exists (fun p -> (env.Shared.Subst.Resolve p).IsIRTPoly))
                     | _ -> true
                 let rank1Keys =
                     match IR.stripUnits (env.Shared.Subst.Resolve ai.Type) with
                     | ArrayElem at -> at.IndexTypes.Length = 1 && intEnumValueType env at.ElemType
                     | _ -> false
                 if unaryCallable && rank1Keys then Some k else None
             | _ -> None)
        | _ -> None
    match objectForOverKeys with
    | Some k -> inferBinOpCore env mode OpApply (mkExpr left.Span (ExprMethodFor [ right ])) k
    | None ->
    inferApplyKernelSide env left right mode

and inferApplyKernelSide (env: TypeEnv) (left: Expr) (right: Expr) (mode: BinOpMode) : TypeResult<TypedExpr> =
    // (located as inferExpr locates it: a hinted lambda is typed by its own call)
    if right.Span.StartLine > 0 then setCurrentExprSpan right.Span
    let seededKernel = inferApplySeededKernel env left right |> Option.map (Result.map (stampSynthSpan right))
    let rightResult =
        match seededKernel with
        | Some r -> r
        | None ->
        match etaExpandFunctionKernel env right with
        | Some r -> r
        | None -> inferExpr env right
    // Implicit formers: when the left side is not already a former, the
    // RIGHT operand classifies the pair (right-operand-first). A lambda /
    // section / reynolds / zero (or a named function, eta-expanded above)
    // is decisively a kernel, so the left side must be the arrays, and the
    // method_for the keyword would have introduced is synthesized around
    // it; a kernel-shaped LEFT with a non-kernel right synthesizes
    // object_for instead. Both directions re-drive the same inferMethodFor
    // / inferObjectFor the explicit keywords use, so everything downstream
    // of this seam (Lowering, CodeGen, the interpreter, both differential
    // gates) sees the identical typed nodes. Undecidable pairs fall
    // through to inferApply's steering diagnostic (ChainOpUndecidable).
    let rightKernelShaped =
        match rightResult with
        | Ok tR ->
            (match (resolveTypedExpr env tR).Kind with
             | TExprLambda _ | TExprSection _ | TExprReynolds _ | TExprZero -> true
             | _ -> false)
        | Error _ -> false
    // The RIGHT operand is inferred FIRST, so a refusal inside it (a call
    // in a kernel lambda's body) was located where its inference stopped
    // -- and then the left operand's inference re-stamped the expression
    // span (TypeEnv.locateError takes the LAST stamp), which put the
    // refusal on `range<I>` / the arrays instead of the offending
    // argument. Keep the right's own location for its error.
    let rightErrSpan =
        match rightResult with
        | Error e -> Some (errorOwnSpan e |> Option.defaultWith currentExprSpan)
        | Ok _ -> None
    let applyWith (tL: TypedExpr) =
        match rightResult, rightErrSpan with
        | Error e, Some s ->
            if s.StartLine > 0 then setCurrentExprSpan s
            Error e
        | _ -> rightResult |> Result.bind (fun tR -> inferApply env tL tR)
    // A bare NAMED function on the LEFT is a kernel too -- `covariance <@>
    // (data, data)`. It can never resolve to a TExprLambda (a top-level
    // `function` binds with TypedValue = None), so without this arm the
    // pair falls through to ChainOpUndecidable. Routes through
    // inferObjectFor, same as inferObjectFor's own two shapes (fixed
    // arity: etaExpandFunctionKernel builds lambda(__k..) -> f(__k..);
    // Poly pack: etaExpandFunctionKernel refuses since the pack width is
    // unknown until the argument tuple reveals it, so inferObjectFor
    // builds a DEFERRED former instead) -- so `f <@> args` is exactly
    // `object_for(f) <@> args`. Tested by predicate rather than calling
    // etaExpandFunctionKernel directly, which would mint a second lambda.
    let namedFunctionKernelLeft =
        match left.Kind with
        | ExprKind.ExprVar name ->
            (match lookupVar name env with
             | Some info when Option.isNone info.TypedValue ->
                 (match env.Shared.Subst.Resolve info.Type with
                  | FuncElem (paramTys, _) -> not paramTys.IsEmpty
                  | _ -> false)
             | _ -> false)
        | _ -> false
    let syntacticFormer =
        match left.Kind with
        | ExprKind.ExprMethodFor _ | ExprKind.ExprObjectFor _
        | ExprKind.ExprFor _
        | ExprKind.ExprBinOp (_, OpComposeObj, _, _) -> true
        | _ -> false
    // `method_for(A, B) <@> polyFn` for a named function over a `Poly`
    // pack: etaExpandFunctionKernel cannot wrap it (the pack width is the
    // operand count, unknown to it), and the method_for arm took the
    // un-expanded variable as a non-kernel (BL3007 `got variable`) while
    // `object_for(polyFn) <@> (A, B)` and `polyFn <@> (A, B)` worked.
    // It IS that application -- the same arrays against the same kernel --
    // so it is typed as one (inferObjectFor builds the deferred former).
    let polyNamedKernelRight =
        match right.Kind with
        | ExprKind.ExprVar name ->
            (match lookupVar name env with
             | Some info when Option.isNone info.TypedValue ->
                 (match env.Shared.Subst.Resolve info.Type with
                  | FuncElem (paramTys, _) -> paramTys |> List.exists (fun t -> (env.Shared.Subst.Resolve t).IsIRTPoly)
                  | _ -> false)
             | _ -> false)
        | _ -> false
    // G114: an OBJECT former's lambda kernel -- `object_for(lambda ..) <@>
    // ops` or the implicit `(lambda ..) <@> ops` -- is hinted by its
    // operands' narrow elements exactly as a method former's is (the
    // seededKernel arm above): its literal partners take the operand
    // width, the parameters stay open.
    let objectKernelHints =
        let kernelLam =
            match left.Kind with
            | ExprKind.ExprObjectFor ({ Kind = ExprKind.ExprLambda _ } as k) -> Some k
            | ExprKind.ExprLambda _ -> Some left
            | _ -> None
        match kernelLam with
        | Some ({ Kind = ExprKind.ExprLambda (parms, _, _) } as k) when not rightKernelShaped ->
            let ops = match right.Kind with ExprKind.ExprTuple es -> es | _ -> [ right ]
            if ops.Length = parms.Length then
                let hints = ops |> List.map (operandElemHint env)
                // R3: an operand of EnumIdx values SEEDS its parameter
                // R (as a method former's lambda is seeded), so the
                // body observes the written value: an integer in
                // arithmetic, a label in a match. A let-bound
                // lambda VALUE used as `object_for(k)` arrives here too,
                // its source substituted into the kernel position.
                let seeds =
                    ops |> List.map (fun (o: Expr) ->
                        match o.Kind with
                        | ExprKind.ExprRange [ TyNamed (n, []) ] -> enumValueTypeOf env n
                        | ExprKind.ExprVar v ->
                            (match lookupVar v env with
                             | Some vi ->
                                 (match IR.stripUnits (env.Shared.Subst.Resolve vi.Type) with
                                  | ArrayElem at when at.IndexTypes.Length = 1 && (enumValueTypeOfElem env at.ElemType).IsSome ->
                                      Some (env.Shared.Subst.Resolve at.ElemType)
                                  | _ -> None)
                             | None -> None)
                        | _ -> None)
                if hints |> List.exists Option.isSome || seeds |> List.exists Option.isSome then
                    Some (k, (seeds, hints |> List.mapi (fun i h -> if (List.item i seeds).IsSome then None else h)))
                else None
            else None
        | _ -> None
    match objectKernelHints with
    | Some (k, (seeds, hints)) ->
        let kernelTyped () =
            match k.Kind with
            | ExprKind.ExprLambda (parms, wc, body) ->
                if k.Span.StartLine > 0 then setCurrentExprSpan k.Span
                inferLambdaHinted env parms wc body (if List.exists Option.isSome seeds then seeds else []) hints
                |> Result.map (fun te ->
                    if te.Span.StartLine = 0 && k.Span.StartLine > 0 then { te with Span = k.Span } else te)
            | _ -> inferExpr env k
        inferObjectForCore env k (Some kernelTyped)
        |> Result.map (stampSynthSpan left)
        |> Result.bind applyWith
    | None ->
    // G172 (c): a COMPOSE CHAIN of one-parameter object_for(lambda)
    // stages over ONE operand is hinted STAGE BY STAGE: stage 1
    // by the operand's element, stage k+1 by stage k's result when that
    // is known -- a resolved scalar, a cast's target
    // (`Float32(v)` restarts the hint), or an open result carrying the
    // hint (`v + 1.0`); anything unknown stops it. A
    // hint fixes only the width of literal partners, never a shape; the
    // chain is then applied exactly as the unhinted spelling is.
    let composeHints =
        let rec stages (e: Expr) =
            match e.Kind with
            | ExprKind.ExprBinOp (_, OpComposeObj, l, r) ->
                stages l |> Option.bind (fun ls -> stages r |> Option.map (fun rs -> ls @ rs))
            | ExprKind.ExprObjectFor ({ Kind = ExprKind.ExprLambda ([ p ], _, _) } as k) when p.Type.IsNone -> Some [ (e, k) ]
            | _ -> None
        match left.Kind with
        | ExprKind.ExprBinOp (_, OpComposeObj, _, _) when not rightKernelShaped ->
            (match right.Kind, stages left, operandElemHint env right with
             | ExprKind.ExprTuple _, _, _ -> None
             | _, Some ks, Some h0 when ks.Length >= 2 -> Some (ks, h0)
             | _ -> None)
        | _ -> None
    match composeHints with
    | Some (ks, h0) ->
        let rec hintOf (t: IRType) : ElemType option =
            match IR.stripUnits (env.Shared.Subst.Resolve t) with
            | IRTScalar et when hintableElem et -> Some et
            | IRTInfer v ->
                (match env.Shared.Subst.GetElemCast v with
                 | Some (_, et) -> if hintableElem et then Some et else None
                 | None -> env.Shared.Subst.GetElemHint v)
            // an array-valued stage (`lambda(v) -> [v, v]`): its element
            | ArrayElem at -> hintOf at.ElemType
            | _ -> None
        let typeStage (hint: ElemType option) ((stageExpr: Expr), (k: Expr)) : TypeResult<TypedExpr * ElemType option> =
            let next : ElemType option ref = ref None
            let kernelTyped () =
                match k.Kind with
                | ExprKind.ExprLambda (parms, wc, body) ->
                    if k.Span.StartLine > 0 then setCurrentExprSpan k.Span
                    inferLambdaHinted env parms wc body [] [ hint ]
                    |> Result.map (fun te ->
                        next.Value <-
                            (match env.Shared.Subst.Resolve te.Type with
                             | FuncElem (_, ret) -> hintOf ret
                             | _ -> None)
                        if te.Span.StartLine = 0 && k.Span.StartLine > 0 then { te with Span = k.Span } else te)
                | _ -> inferExpr env k
            inferObjectForCore env k (Some kernelTyped)
            |> Result.map (fun t -> (stampSynthSpan stageExpr t, next.Value))
        let typedStages =
            ks |> List.fold (fun acc stage ->
                acc |> Result.bind (fun (done_, hint) ->
                    typeStage hint stage |> Result.map (fun (t, next) -> (done_ @ [ t ], next))))
                (Ok ([], Some h0))
        typedStages
        |> Result.map (fun (ts, _) ->
            // the OpComposeObj judgment, left-associated
            ts.Tail |> List.fold (fun (tL: TypedExpr) (tR: TypedExpr) ->
                let resultType = match tR.Type with IRTLoop _ -> tR.Type | _ -> tL.Type
                mkTyped (TExprCompose (OpComposeObj, tL, tR)) resultType) ts.Head)
        |> Result.map (stampSynthSpan left)
        |> Result.bind applyWith
    | None ->
    match left.Kind with
    | ExprKind.ExprMethodFor arrays when polyNamedKernelRight && not arrays.IsEmpty ->
        let operand =
            match arrays with
            | [ single ] -> single
            | many -> ({ Kind = ExprKind.ExprTuple many; Span = left.Span } : Expr)
        let objFor : Expr = { Kind = ExprKind.ExprObjectFor right; Span = right.Span }
        inferBinOp env mode OpApply objFor operand
    | _ ->
    if syntacticFormer then
        // Explicit spelling: the unchanged path.
        inferExpr env left |> Result.bind applyWith
    else
        match left.Kind with
        | ExprKind.ExprTuple elems when rightKernelShaped ->
            // (A, B) <@> kernel  ==  method_for(A, B) <@> kernel
            inferMethodFor env elems |> Result.bind (fun tL0 ->
                let tL = stampSynthSpan left tL0
                warnImplicitOuterProduct env tL rightResult
                applyWith tL)
        | ExprKind.ExprVar name when isUnaryIntrinsic name && (lookupVar name env).IsNone ->
            // Bare unary intrinsic on the left: `abs <@> u` ==
            // `object_for(abs) <@> u`, the same shape namedFunctionKernelLeft
            // gives a named function. It needs its own arm because an
            // intrinsic has no binding AT ALL: the arms below open by
            // inferring the left operand, which reports it unbound long
            // before any classification runs. An intrinsic can never be the
            // arrays operand, so -- unlike a bare name -- a kernel-shaped
            // RIGHT does not take it back; that pairing falls through
            // applyWith to the kernel <@> kernel steering.
            inferObjectFor env left
            |> Result.map (stampSynthSpan left)
            |> Result.bind applyWith
        | _ ->
            inferExpr env left |> Result.bind (fun tL ->
                match (resolveTypedExpr env tL).Kind with
                | TExprMethodFor _ | TExprObjectFor _
                | TExprCompose (OpComposeObj, _, _) ->
                    // Resolves to a former (e.g. a let-bound loop object):
                    // the unchanged path, with the original typed left.
                    applyWith tL
                | TExprLambda _ | TExprSection _ | TExprReynolds _ | TExprZero ->
                    if rightKernelShaped then
                        // Kernel <@> kernel: nothing to iterate over --
                        // reaches the steering diagnostic below.
                        applyWith tL
                    else
                        // kernel <@> arrays  ==  object_for(kernel) <@> arrays.
                        // Re-driving inferObjectFor on the source expr keeps
                        // the resolve-at-apply behavior for let-bound
                        // lambdas (compose chains) in the one existing place.
                        inferObjectFor env left
                        |> Result.map (stampSynthSpan left)
                        |> Result.bind applyWith
                | _ when rightKernelShaped ->
                    // Arrays-shaped left (variable, call, zip, literal):
                    // A <@> kernel  ==  method_for(A) <@> kernel. Re-driving
                    // inferMethodFor on the source expr keeps zip expansion
                    // and identity extraction in the one existing place.
                    inferMethodFor env [left]
                    |> Result.map (stampSynthSpan left)
                    |> Result.bind applyWith
                | _ when namedFunctionKernelLeft ->
                    // Bare named function on the left, nothing decisive on
                    // the right: named-kernel <@> arrays ==
                    // object_for(named-kernel) <@> arrays. (Guarded by the
                    // arm above, so a decisive RIGHT still wins -- a bare
                    // name meeting a lambda stays the arrays operand.)
                    //
                    // The synthesized former is built by calling
                    // inferObjectFor directly, so it misses the span
                    // back-fill inferExpr does for the explicit spelling --
                    // hence stampSynthSpan (see its note: the BL4010
                    // suggestion needs a location to anchor on).
                    inferObjectFor env left
                    |> Result.map (stampSynthSpan left)
                    |> Result.bind applyWith
                | _ ->
                    // Undecidable: steering diagnostic via inferApply.
                    applyWith tL)

and inferApplySeededKernel (env: TypeEnv) (left: Expr) (right: Expr) : TypeResult<TypedExpr> option =
    // The operands each kernel parameter meets: `method_for(a, b)`, a
    // zip's members, or the implicit former's one array (`xs <@> ..`).
    let operandsOf (e: Expr) =
        match e.Kind with
        | ExprKind.ExprMethodFor [ { Kind = ExprKind.ExprZip zs } ] -> Some zs
        | ExprKind.ExprMethodFor ops -> Some ops
        | ExprKind.ExprVar _ -> Some [ e ]
        // G114: the implicit former over an operand EXPRESSION
        // (`(a + a) <@> lambda ..`) or a tuple (`(A, B) <@> ..`).
        | ExprKind.ExprBinOp (Elementwise, (OpAdd | OpSub | OpMul | OpDiv), _, _)
        | ExprKind.ExprUnaryOp (OpNeg, _) -> Some [ e ]
        | ExprKind.ExprTuple es -> Some es
        | _ -> None
    // A range over several coordinates, one of them a string EnumIdx, feeds one
    // parameter per coordinate: `range<P, I>` seeds as `range<P>, range<I>` do.
    let perCoordinate (o: Expr) =
        let o = match o.Kind with ExprKind.ExprRange tys -> { o with Kind = ExprKind.ExprRange (List.map (keptAxis env) tys) } | _ -> o
        match o.Kind with
        | ExprKind.ExprRange tys
                when tys.Length > 1
                     && tys |> List.exists (function TyNamed (n, []) -> (textEnumLabelsOfTag env n).IsSome | _ -> false) ->
            tys |> List.map (fun t -> { o with Kind = ExprKind.ExprRange [ t ] })
        | _ -> [ o ]
    // G114: a STORED method former (`let loop = method_for(a)`, then
    // `loop <@> lambda ..`) hints its arrays' elements.
    let storedLoopHints (nParams: int) =
        match left.Kind with
        | ExprKind.ExprVar v ->
            (match lookupVar v env with
             | Some vi ->
                 (match env.Shared.Subst.Resolve vi.Type with
                  | IRTLoop lt when lt.Kind = LKMethod && lt.ArrayTypes.Length = nParams ->
                      let hs = lt.ArrayTypes |> List.map (fun t ->
                          match IR.stripUnits (env.Shared.Subst.Resolve t) with
                          | ArrayElem at ->
                              (match IR.stripUnits (env.Shared.Subst.Resolve at.ElemType) with
                               | IRTScalar et when hintableElem et -> Some et
                               | _ -> None)
                          | _ -> None)
                      if hs |> List.exists Option.isSome then Some hs else None
                  | _ -> None)
             | None -> None)
        | _ -> None
    // The integer EnumIdx the one coordinate of `range<CompoundIdx<m>>` is a
    // value of (IR.coordinateTags), read off the mask's name (gap G753).
    // (A text one needs no seed: its values are the text its cells hold.)
    let maskedKeyOf (mask: Expr) =
        match mask.Kind with
        | ExprKind.ExprVar m ->
            lookupVar m env |> Option.bind (fun vi ->
                match env.Shared.Subst.Resolve vi.Type with
                | ArrayElem { IndexTypes = [ { Rank = 1; Tag = Some n } ] }
                    when intEnumKeysOfTag env n |> Option.exists (keysArePositions >> not) -> Some n
                | _ -> None)
        | _ -> None
    // R3: the R key seed of one operand (`range<R>`, or a named rank-1
    // array of R keys) -- the integer EnumIdx half of the lambda arm's
    // seedOf below, for the named-function wrapper.
    let keySeedOf (o: Expr) =
        let rTy (n: string) =
            if (intEnumKeysOfTag env n).IsSome then enumValueTypeOf env n else None
        match o.Kind with
        | ExprKind.ExprRange [ TyNamed (n, []) ] -> rTy n
        | ExprKind.ExprRange [ TyCompoundIdx mask ] -> maskedKeyOf mask |> Option.bind rTy
        | ExprKind.ExprVar v ->
            (match lookupVar v env with
             | Some vi ->
                 (match IR.stripUnits (env.Shared.Subst.Resolve vi.Type) with
                  | ArrayElem at when at.IndexTypes.Length = 1 ->
                      (match IR.stripUnits (env.Shared.Subst.Resolve at.ElemType) with
                       | IntTaggedIndex n as held -> rTy n |> Option.map (fun _ -> held)
                       | _ -> None)
                  | _ -> None)
             | None -> None)
        | _ -> None
    match operandsOf left |> Option.map (List.collect perCoordinate), right.Kind with
    // R3: a NAMED function kernel over R keys (`method_for(codes) <@>
    // inc`): its eta wrapper `lambda(__k) -> inc(__k)` is typed with
    // the wrapper's parameter SEEDED as R, so the call inside it hands
    // a key to the function -- observed at the call (a generic
    // parameter takes the key, index-types/503), never the position.
    // Unseeded, the wrapper parameter was open at the call and met R
    // only afterwards (refused at zonk, BL4003).
    | Some operands, ExprKind.ExprVar _
            when operands |> List.exists (fun o -> (keySeedOf o : IRType option).IsSome) ->
        etaExpandFunctionKernelSeeded env right (operands |> List.map keySeedOf)
    | _, ExprKind.ExprLambda (parms, wc, body) when (storedLoopHints parms.Length).IsSome ->
        Some (inferLambdaHinted env parms wc body [] (storedLoopHints parms.Length).Value)
    | Some operands, ExprKind.ExprLambda (parms, wc, body)
            when parms.Length = operands.Length ->
        let seedOf (o: Expr) =
            match o.Kind with
            | ExprKind.ExprRange [ TyNamed (n, []) ] -> enumValueTypeOf env n
            | ExprKind.ExprRange [ TyCompoundIdx mask ] -> maskedKeyOf mask |> Option.bind (enumValueTypeOf env)
            | ExprKind.ExprVar v ->
                (match lookupVar v env with
                 | Some vi ->
                     (match IR.stripUnits (env.Shared.Subst.Resolve vi.Type) with
                      | ArrayElem at when at.IndexTypes.Length = 1 ->
                          (match IR.stripUnits (env.Shared.Subst.Resolve at.ElemType) with
                           | IntTaggedIndex _ -> enumValueTypeOfElem env at.ElemType
                           // ...a column of labels too: its literal
                           // patterns and branches are labels.
                           | IRTIdxTagged (IRTScalar ETString, IRefNamed _) -> enumValueTypeOfElem env at.ElemType
                           // G110 (round 4 wave 4 lane A; formalism
                           // 2.4's partner rule): a NARROW numeric
                           // cell seeds its parameter too, so a
                           // literal partner in the body takes the
                           // operand's width (`lambda(v) -> v * v +
                           // 1.0` over Float32 is Float32). Left open,
                           // the literal typed at its class's wide
                           // width and fixed the kernel's result
                           // there. The wide widths are what an open
                           // partner already gives, so they are not
                           // seeded (no change for them).
                           | IRTScalar (ETFloat32 | ETInt32 | ETNat32 | ETNat64 | ETComplex64) -> Some (env.Shared.Subst.Resolve at.ElemType)
                           | _ -> None)
                      | _ -> None)
                 | None -> None)
            | _ -> None
        let seeds = List.map seedOf operands
        // G114: an operand the G110 seed does not reach (a rank >= 2
        // array, an operand expression) HINTS its narrow element: the
        // parameter stays open -- its body decides cell or row -- and
        // only its literal partners take the hinted width.
        let hints =
            List.zip operands seeds |> List.map (fun (o, s) ->
                match s with
                | Some _ -> None
                | None -> operandElemHint env o)
        if seeds |> List.exists Option.isSome || hints |> List.exists Option.isSome then
            Some (inferLambdaHinted env parms wc body seeds hints)
        else None
    | Some operands, ExprKind.ExprApp (func, args)
            when not args.IsEmpty && not (args |> List.exists _.Kind.IsExprWildcard) ->
        // A prefix partial used as a scalar kernel receives its
        // residual slots from the loop's cells, before its supplied
        // literal arguments settle the generic call in its body.
        match inferCallee env func with
        | Ok tFunc ->
            match env.Shared.Subst.Resolve tFunc.Type with
            | FuncElem (ps, ret) when args.Length < ps.Length
                                     && ps.Length - args.Length = operands.Length
                                     && not (ps |> List.exists (fun p -> (env.Shared.Subst.Resolve p).IsIRTPoly))
                                     && (tryFillDefaultArgs env right.Span func args).IsNone ->
                let residual = ps |> List.skip args.Length
                let scalarSlot p =
                    match IR.stripUnits (env.Shared.Subst.Resolve p) with
                    | IRTScalar _ -> true
                    | IRTInfer v -> (env.Shared.Subst.GetArityConstraint v).IsNone
                    | _ -> false
                if not (residual |> List.forall scalarSlot) then None
                else
                    match operands |> List.map (inferExpr env) |> sequenceResults with
                    | Error e -> Some (Error e)
                    | Ok os ->
                        let seeds = os |> List.map (fun o ->
                            match env.Shared.Subst.Resolve o.Type with
                            | ArrayElem a -> Some a.ElemType
                            | _ -> None)
                        if seeds |> List.forall Option.isSome then
                            Some (inferPrefixPartial env func args tFunc ps ret seeds)
                        else None
            | _ -> None
        | Error _ -> None
    | _ -> None

and inferArrayProdOp (env: TypeEnv) (left: Expr) (right: Expr) (mode: BinOpMode) (op: BinOp) : TypeResult<TypedExpr> =
    // <*> : MethodLoop x MethodLoop -> MethodLoop (concatenate array lists)
    inferExpr env left |> Result.bind (fun tL ->
    inferExpr env right |> Result.bind (fun tR ->
        // Resolve both sides to find TExprMethodFor
        let rL = resolveTypedExpr env tL
        let rR = resolveTypedExpr env tR
        match rL.Kind, rR.Kind with
        | TExprMethodFor m1, TExprMethodFor m2 ->
            // Merge into single TExprMethodFor with concatenated arrays
            let merged : TypedMethodForInfo = {
                Arrays = m1.Arrays @ m2.Arrays
                Identities = m1.Identities @ m2.Identities
                ArrayTypes = m1.ArrayTypes @ m2.ArrayTypes
                SDimsPerArray = m1.SDimsPerArray @ m2.SDimsPerArray
                TotalSDims = m1.TotalSDims + m2.TotalSDims
                SharedIndexTypes = []
            }
            let loopTy = IRTLoop {
                Kind = LKMethod
                Arity = Some (m1.Arrays.Length + m2.Arrays.Length)
                ArrayTypes = (m1.ArrayTypes @ m2.ArrayTypes) |> List.map mkArrayLike
                KernelType = None
            }
            Ok (mkTyped (TExprMethodFor merged) loopTy)
        | _ ->
            // Fallback: produce BinOp for non-method_for operands
            let arity =
                match tL.Type, tR.Type with
                | IRTLoop l1, IRTLoop l2 -> 
                    match l1.Arity, l2.Arity with
                    | Some a, Some b -> Some (a + b)
                    | _ -> None
                | _ -> None
            let loopTy = IRTLoop {
                Kind = LKMethod; Arity = arity
                ArrayTypes = []; KernelType = None
            }
            Ok (mkTyped (TExprBinOp (mode, op, tL, tR)) loopTy)))

// <|:> allocated-fallback (formalism 2.6): read A where its STORAGE holds
// the cell, else B. Storage-keyed, unlike <|>'s value-keyed zero test --
// an allocated zero survives fallback but not choice.
//   * compound-left: the CompoundIdx mask IS the allocation record (absent
//     cells have no storage). Result = the dense expansion: B's type, with
//     A overlaid on present cells. B must be dense over the compound's
//     underlying dims (+ trailing dims); extent agreement vs the runtime
//     mask is guarded in generated code.
//   * dense-left: allocation = the nested-pointer chain, checked per curry
//     level in codegen (nullptr-robust reads; compiler-built arrays are
//     fully allocated -- partially-allocated arrays arrive via the
//     C++-level partial-depth allocation API). Result = A's type.
// Scalars/computations/loop objects reject (steer to <|>); symmetric left
// rejects (symmetric allocation is not verifiable).
and inferFallbackOp (env: TypeEnv) (left: Expr) (right: Expr) : TypeResult<TypedExpr> =
    inferExpr env left |> Result.bind (fun tL ->
    inferExpr env right |> Result.bind (fun tR ->
        let describe (t: IRType) =
            match env.Shared.Subst.Resolve t with
            | ArrayElem _ -> "an array"
            | IRTScalar _ -> "a scalar"
            | IRTComputation _ -> "a computation"
            | IRTLoop _ -> "a loop object"
            | _ -> "a non-array value"
        let isPlainDense (a: IRArrayType) =
            a.IndexTypes |> List.forall (fun ix ->
                ix.IxKind = IxKPlain && ix.Symmetry = SymNone && ix.Rank <= 1)
        let hasSym (a: IRArrayType) =
            a.IndexTypes |> List.exists (fun ix -> ix.Symmetry <> SymNone)
        match env.Shared.Subst.Resolve tL.Type, env.Shared.Subst.Resolve tR.Type with
        | ArrayElem aL, ArrayElem aR ->
            if hasSym aL then Error (FallbackSymmetricLeft ())
            elif not (isPlainDense aR) then
                Error (FallbackRightNotDense
                        (if hasSym aR then "a symmetric array" else "a compound/non-dense array"))
            else
                (match aL.IndexTypes with
                 | head :: trailing when head.IxKind = IxKCompound ->
                     // Compound-left: B spans the mask's underlying dims
                     // plus A's trailing regular dims.
                     let leftSpan = head.Rank + trailing.Length
                     let rightRank = aR.IndexTypes.Length
                     if rightRank <> leftSpan then
                         Error (FallbackRankMismatch (leftSpan, rightRank))
                     else
                         unify env.Shared.Subst aL.ElemType aR.ElemType
                         |> Result.map (fun () ->
                             mkTyped (TExprFallback (tL, tR)) tR.Type)
                 | _ when isPlainDense aL ->
                     // Dense-left: same index space required outright.
                     unify env.Shared.Subst tL.Type tR.Type
                     |> Result.map (fun () ->
                         mkTyped (TExprFallback (tL, tR)) tL.Type)
                 | head :: _ when head.IxKind = IxKSparse ->
                     // Sparse-left is deferred: <|:>'s compound rule requires
                     // a dense right operand covering the WHOLE product
                     // space, which is well-defined for a mask over a grid
                     // but has no canonical shape for an arbitrary key set
                     // (the keys' bounding box is not part of the type).
                     Error (NotYetSupportedErr "<|:> with a SparseIdx left operand is not yet supported (a sparse key set has no product-space shape for the dense fallback to cover).")
                 | _ ->
                     Error (BuiltinArgErr "<|:> left operand must be a plain dense array or a compound(A, mask) array; ragged/dynamic-compound left operands are not supported."))
        | _ ->
            Error (FallbackNeedsArrays (describe tL.Type, describe tR.Type))))

and inferComposeOp (env: TypeEnv) (left: Expr) (right: Expr) (op: BinOp) : TypeResult<TypedExpr> =
    inferExpr env left |> Result.bind (fun tL ->
    inferExpr env right |> Result.bind (fun tR ->
        // f >> g : (A -> B) >> (B -> C) = (A -> C)
        // Each operand that names a DECLARED generic function is judged
        // at an INSTANTIATED copy of its signature, as at every call: the
        // composition is a use, and unifying the declaration's own
        // variables pinned `idg` to Float64 for every later caller after
        // `sq >> idg` (docs/plans/plan-call-judgment.md section 9, F7).
        // IR monomorphization treats a composition operand as a call site
        // (IRMono.hmValueRefRewrite), so the use still gets its spec.
        let instOperand (t: TypedExpr) =
            match t.Kind with
            | TExprVar _ ->
                let quantified, _ = calleeQuantifier env t
                let tys, _ = instantiateOpenVars env.Shared.Subst quantified [t.Type]
                List.head tys
            | _ -> t.Type
        let lInst, rInst = instOperand tL, instOperand tR
        match env.Shared.Subst.Resolve lInst, env.Shared.Subst.Resolve rInst with
        | FuncElem (fArgs, fRet), FuncElem (gArgs, gRet) ->
            // f's return is g's argument: they must agree (the unify
            // result used to be discarded, so `(Float -> Float) >>
            // (String -> String)` type-checked and died in g++).
            let gIn = match gArgs with [gArg] -> gArg | _ -> IRTTuple gArgs
            match unify env.Shared.Subst fRet gIn with
            | Ok () ->
                // (F2: g's projections of the value f hands it)
                settleOpenProjections env tL
                settleOpenProjections env tR
                // The use fixes each operand's instance: judge a generic
                // operand's casts there (genericValueObligationClash).
                let obligation =
                    [ tL, lInst; tR, rInst ] |> List.tryPick (fun (t, inst) ->
                        genericValueObligationClash env t (env.Shared.Subst.Resolve inst)
                        |> Option.map (fun e -> (t, e)))
                match obligation with
                | Some (t, e) ->
                    if t.Span.StartLine > 0 then setCurrentExprSpan t.Span
                    Error e
                | None -> Ok (mkTyped (TExprCompose (op, tL, tR)) (mkFuncArrow fArgs gRet))
            | Error _ -> Error (TypeMismatch (env.Shared.Subst.Resolve gIn, env.Shared.Subst.Resolve fRet))
        // `f >> g` APPLIES g to f's result, so a right operand that is no
        // function (`f >> 3.0`) is the refusal any application of a
        // non-function gets (BL3003). It used to print a raw warning and
        // succeed, and g++ then rejected the composition (BL9002).
        | FuncElem _, (IRTInfer _ | IRTUnitAnnotated (IRTInfer _, _)) ->
            Ok (mkTyped (TExprCompose (op, tL, tR)) tR.Type)
        | FuncElem _, rt ->
            if right.Span.StartLine > 0 then setCurrentExprSpan right.Span
            Error (InvalidApplication rt)
        | _, FuncElem (gArgs, gRet) ->
            // f might be a fresh/unresolved type -- permissive
            Ok (mkTyped (TExprCompose (op, tL, tR)) (mkFuncArrow gArgs gRet))
        | _ ->
            // Both unresolved -- permissive, return fresh
            Ok (mkTyped (TExprCompose (op, tL, tR)) (env.Shared.Subst.Fresh()))))

// 10b. <@> Application with Symmetry Analysis

/// `reynolds(k)` as a function VALUE (gap G1056): the lambda it is
/// (TypeCheckSupport.reynoldsLambda), its arity and its licence read off k's type
/// and declaration.
and reynoldsFunction (env: TypeEnv) (e: Expr) : TypeResult<Expr> =
    match e.Kind with
    | ExprKind.ExprReynolds (kernel, _) ->
        let shape : TypeResult<ReynoldsKernelShape option> =
            match kernel.Kind with
            | ExprKind.ExprLambda _ -> Ok None
            | ExprKind.ExprVar name when isUnaryIntrinsic name && (lookupVar name env).IsNone -> Ok (Some { Arity = 1; Comm = []; Anticomm = [] })
            | ExprKind.ExprVar name when isBinaryIntrinsic name && (lookupVar name env).IsNone -> Ok (Some { Arity = 2; Comm = []; Anticomm = [] })
            | _ ->
                inferExpr env kernel |> Result.map (fun tK ->
                    match env.Shared.Subst.Resolve tK.Type with
                    | FuncElem (paramTys, _) when not (paramTys |> List.exists (fun t -> (env.Shared.Subst.Resolve t).IsIRTPoly)) ->
                        let groups (table: System.Collections.Generic.Dictionary<IRId, int list list>) =
                            match calleeDeclId env tK |> Option.map table.TryGetValue with
                            | Some (true, gs) -> gs
                            | _ -> []
                        Some { Arity = paramTys.Length; Comm = groups env.Shared.FuncCommGroups; Anticomm = groups env.Shared.FuncAntisymGroups }
                    | _ -> None)
        shape |> Result.bind (fun shape -> reynoldsLambda shape e |> Result.mapError InvalidApplicationErr)
    | _ -> Ok e

and etaExpandFunctionKernel (env: TypeEnv) (kernelExpr: Expr) : TypeResult<TypedExpr> option =
    etaExpandFunctionKernelSeeded env kernelExpr []

/// `etaExpandFunctionKernel` with the wrapper's parameters SEEDED (R3: the R
/// keys of the operands a NAMED function kernel meets, so the call in the
/// wrapper's body hands it keys). Only the named-function arm reads the
/// seeds; an empty list is the unseeded wrapper exactly.
and etaExpandFunctionKernelSeeded (env: TypeEnv) (kernelExpr: Expr) (seeds: IRType option list) : TypeResult<TypedExpr> option =
    match kernelExpr.Kind with
    // `reynolds(k)` in a kernel slot: the loop sums k over the permutations of its cells.
    | ExprKind.ExprReynolds (kernel, isAntisym) ->
        etaExpandFunctionKernel env kernel |> Option.defaultWith (fun () -> inferExpr env kernel)
        |> Result.map (fun tK -> { mkTyped (TExprReynolds (tK, isAntisym)) tK.Type with Span = kernelExpr.Span })
        |> Some
    // A MODULE-QUALIFIED named function (`A.f`, `U.f` after `import A as U`)
    // is a named function wherever the bare name is one: the import binds it
    // as the variable `A.f`, so it takes the bare-name arm below under that
    // name (D11 follow-up).
    | ExprKind.ExprField ({ Kind = ExprKind.ExprVar n }, field)
            when (lookupVar n env).IsNone && (lookupVar $"{n}.{field}" env).IsSome ->
        etaExpandFunctionKernelSeeded env { kernelExpr with Kind = ExprKind.ExprVar $"{n}.{field}" } seeds
    // A unary intrinsic in kernel position: `abs <@> u`, `object_for(sqrt)`.
    // The intrinsics are call-shaped SYNTAX rather than values -- nothing binds
    // the name, so the lookupVar arm below cannot see one and the fall-through
    // reports it as an unbound variable. Wrapping it as lambda(__k) -> abs(__k)
    // puts the body back on the plain-call arms, so their typing, unit rules,
    // complex overloads and derivative rules all apply unchanged. Arity is 1 by
    // construction (isUnaryIntrinsic), so there is no signature to read it from.
    // The unbound guard is the same shadowing rule those arms use: a user
    // `function abs(...)` wins and takes the ordinary named-function path.
    | ExprKind.ExprVar name when isUnaryIntrinsic name && (lookupVar name env).IsNone ->
        let uid = env.Shared.Builder.FreshId()
        let pname = $"__k{uid}_0"
        let lamParams : LambdaParam list = [ { Name = pname; Type = None; Default = None; NameSpan = noSpan } ]
        let bodyApp =
            inheritSpan kernelExpr
                (ExprApp (kernelExpr, [ inheritSpan kernelExpr (ExprVar pname) ]))
        Some (if List.exists Option.isSome seeds then inferLambdaHinted env lamParams None bodyApp seeds [] else inferLambda env lamParams None bodyApp)
    // A BINARY intrinsic in kernel position: `method_for(zip(Y, X)) <@> atan2`,
    // `object_for(log_base)`. Same construction as the unary arm one arity up;
    // arity is 2 by construction (isBinaryIntrinsic), which is exactly why the
    // binary names are kept OUT of isUnaryIntrinsic -- that predicate is read
    // as "arity 1" and would build a one-parameter wrapper here.
    | ExprKind.ExprVar name when isBinaryIntrinsic name && (lookupVar name env).IsNone ->
        let uid = env.Shared.Builder.FreshId()
        let pnames = [ $"__k{uid}_0"; $"__k{uid}_1" ]
        let lamParams : LambdaParam list =
            pnames |> List.map (fun n -> { Name = n; Type = None; Default = None; NameSpan = noSpan })
        let bodyApp =
            inheritSpan kernelExpr
                (ExprApp (kernelExpr, pnames |> List.map (fun n -> inheritSpan kernelExpr (ExprVar n))))
        Some (if List.exists Option.isSome seeds then inferLambdaHinted env lamParams None bodyApp seeds [] else inferLambda env lamParams None bodyApp)
    | ExprKind.ExprVar name ->
        match lookupVar name env with
        // TypedValue = None is exactly the case resolveTypedExpr cannot turn
        // into a lambda: a top-level `function` (bindVarSimple) or a
        // function-typed parameter. A let-bound `lambda` carries
        // TypedValue = Some and MUST keep its existing resolve-at-apply path
        // (eta-wrapping it would turn the lambda into a std::function capture
        // and break compose chains like `object_for(f) >>@ object_for(g)`).
        // A NESTED function -- a block's `function`, or a block lambda bound to
        // a name, generic as a declaration is (design-finding note 3) -- takes
        // this path too: its signature is closed (FuncSigVarRange), and the
        // kernel slot takes an instance of it, as a top-level function's does,
        // instead of binding its own variables to this one use.
        // So does a name the program assigns again: the kernel calls what it holds.
        | Some info when Option.isNone info.TypedValue || isNestedGenericFunction env info || env.Shared.AssignedNames.Contains name ->
            match env.Shared.Subst.Resolve info.Type with
            | FuncElem (paramTys, retTy)
                    when not paramTys.IsEmpty
                         && not (paramTys |> List.exists (fun t -> (env.Shared.Subst.Resolve t).IsIRTPoly)) ->
                let uid = env.Shared.Builder.FreshId()
                let names = paramTys |> List.mapi (fun i _ -> $"__k{uid}_{i}")
                // WIDTH SCHEMA carry-over (docs/plan-tuples-vs-arg-packs.md
                // 6b): the wrapper's params are 1:1 with the callee's, so a
                // callee parameter declared `Tuple<k>` (or `(T1,..,Tk)`) must
                // reach the apply seam still declaring width k -- otherwise
                // `object_for(addPair) <@> (A, B)` reads as one unannotated
                // param over a 2-pack and lands on 5.2's annotation demand,
                // while the identical lambda spelling works. Re-spelling it
                // `Tuple<k>` (rather than copying the IRType) keeps the ONE
                // rule that a width is always WRITTEN.
                let lamParams =
                    List.map2 (fun n pTy ->
                        let annot =
                            match env.Shared.Subst.Resolve pTy with
                            | IRTTuple ts when ts.Length >= 2 -> Some (TyTupleWidth ts.Length)
                            | _ -> None
                        { Name = n; Type = annot; Default = None; NameSpan = noSpan } : LambdaParam)
                        names paramTys
                let bodyApp =
                    inheritSpan kernelExpr
                        (ExprApp (kernelExpr, names |> List.map (fun n -> inheritSpan kernelExpr (ExprVar n))))
                Some (
                    (if List.exists Option.isSome seeds then inferLambdaHinted env lamParams None bodyApp seeds []
                     else inferLambda env lamParams None bodyApp)
                    |> Result.bind (fun tLam ->
                        // Pin the wrapper's param types to the callee's
                        // signature -- an INSTANTIATED copy of it, as at every
                        // call and at the partial-application eta arms. Pinning
                        // the DECLARATION's own variables bound a generic
                        // callee to this one kernel use: `method_for(B) <@>
                        // mean` over Float64 rows made `mean(int_row)` anywhere
                        // after it a BL3001 against `Array<Float64 ..>` (and a
                        // call before it a g++ error against the one emitted
                        // `double mean(Array<double,1>)`).
                        let quantified, _ =
                            calleeQuantifier env (mkTyped (TExprVar (name, info.VarId, None)) info.Type)
                        let pinTys, _ = instantiateOpenVars env.Shared.Subst quantified (paramTys @ [retTy])
                        // R3: a SEEDED wrapper is not pinned -- its parameter
                        // is the R value the loop hands it, and the call in its
                        // body hands the callee the KEY (a generic callee is
                        // instantiated at Int64), so the wrapper is no instance
                        // of the callee's arrow. The call judgment has already
                        // typed that call against the callee's signature.
                        (if List.exists Option.isSome seeds then Ok ()
                         else
                            unify env.Shared.Subst tLam.Type
                                (mkFuncArrow (List.truncate paramTys.Length pinTys) (List.last pinTys)))
                        |> Result.map (fun () ->
                            // Surface the callee's `where` clause onto the wrapper
                            // lambda. Params are 1:1 with the callee's, so:
                            //   - comm-group INDICES carry over unchanged. This is
                            //     what makes `object_for(f)` / `method_for(..) <@> f`
                            //     for a commutative NAMED function compact to SymIdx.
                            //   - parallel strategies carry over, but an `omp(a: n)`
                            //     var is resolved by NAME downstream
                            //     (Lowering.extractParallelism), and `names` above
                            //     renamed every param to `__k<uid>_<i>` -- so remap
                            //     each var through the callee's param list by
                            //     position. Without this the whole clause is lost
                            //     and the loop nest is emitted serial, silently.
                            let withComm (li: TypedLambdaInfo) =
                                match env.Shared.FuncCommGroups.TryGetValue info.VarId with
                                | true, cg when not (List.isEmpty cg) ->
                                    { li with CommGroups = cg; IsCommutative = true }
                                | _ -> li
                            // Same for `where anticomm(...)`: param indices carry
                            // over 1:1, and without this the clause is dropped by
                            // the eta wrapper and `object_for(f) <@> (A, A)` for a
                            // declared-antisymmetric function silently falls back
                            // to dense storage.
                            let withAntisym (li: TypedLambdaInfo) =
                                match env.Shared.FuncAntisymGroups.TryGetValue info.VarId with
                                | true, ag when not (List.isEmpty ag) ->
                                    { li with AntisymGroups = ag }
                                | _ -> li
                            let withParallel (li: TypedLambdaInfo) =
                                match env.Shared.FuncParallel.TryGetValue info.VarId with
                                | true, (calleeNames, strategies) when not (List.isEmpty strategies) ->
                                    { li with Parallel = remapParallelVars calleeNames names strategies }
                                | _ -> li
                            match tLam.Kind with
                            | TExprLambda li ->
                                { tLam with Kind = TExprLambda (li |> withComm |> withAntisym |> withParallel) }
                            | _ -> tLam)))
            | _ -> None
        | Some _ -> None   // let-bound value (lambda etc.): use the existing path
        | None -> None
    | _ -> None

/// THE STAGE OF A `<$>` that names a GENERIC declaration (G637: a width-only
/// `twice(p: Tuple<2>)`, an unannotated or `T^0` parameter, a nested generic
/// function) is the wrapper a map kernel takes (etaExpandFunctionKernel, the
/// `<@>` seam's own): an INSTANCE of the declaration, whose open types the
/// cells decide. The bare reference carries the declaration's own variables,
/// and meeting the cells bound them for every other use. A composition
/// `f >> g`, inline or named, is rebuilt from its instances where a part is
/// generic; a `let` alias is followed. A stage with nothing generic in it -- a
/// lambda, a function of concrete types, a builtin -- is returned unchanged, so
/// its emitted code is what it was.
and stageInstance (env: TypeEnv) (tF: TypedExpr) : TypeResult<TypedExpr> =
    let subst = env.Shared.Subst
    let rec named (fuel: int) (e: TypedExpr) : TypedExpr =
        match e.Kind with
        | TExprVar (name, vid, _) when fuel > 0 && not (env.Shared.AssignedNames.Contains name) ->
            (match lookupVar name env with
             | Some { VarId = v; TypedValue = Some ({ Kind = (TExprVar _ | TExprCompose (OpCompose, _, _)) } as value) } when v = vid ->
                 named (fuel - 1) { value with Span = e.Span }
             | _ -> e)
        | _ -> e
    // The name of a closed declaration of one parameter with a variable of its own left open.
    let genericName (e: TypedExpr) : string option =
        match e.Kind with
        | TExprVar (name, vid, _) ->
            (match lookupVar name env with
             | Some info when info.VarId = vid ->
                 let quantified, closed = calleeQuantifier env e
                 (match subst.Resolve info.Type with
                  | FuncElem ([ _ ], _) when closed && freeInferVars subst info.Type |> Set.exists quantified -> Some name
                  | _ -> None)
             | _ -> None)
        | _ -> None
    // None: nothing generic in it.
    let rec instance (e: TypedExpr) : TypeResult<TypedExpr> option =
        let e = named 64 e
        match e.Kind with
        | TExprCompose (OpCompose, f, g) ->
            (match instance f, instance g with
             | None, None -> None
             | fi, gi ->
                 fi |> Option.defaultValue (Ok f) |> Result.bind (fun f ->
                 gi |> Option.defaultValue (Ok g) |> Result.bind (fun g ->
                     match subst.Resolve f.Type, subst.Resolve g.Type with
                     | FuncElem ([ fIn ], fRet), FuncElem ([ gIn ], gRet) ->
                         unify subst fRet gIn |> Result.map (fun () ->
                             { e with Kind = TExprCompose (OpCompose, f, g); Type = mkFuncArrow [ fIn ] gRet })
                     | _ -> Ok e))
                 |> Some)
        | _ -> genericName e |> Option.bind (fun name -> etaExpandFunctionKernel env (mkExpr e.Span (ExprKind.ExprVar name)))
    instance tF |> Option.defaultValue (Ok tF)

/// `f <$> c` of a typed stage and operand, for both spellings (the binary one
/// and `object_for(<$>)`).
and inferStageOver (env: TypeEnv) (tF: TypedExpr) (tC: TypedExpr) : TypeResult<TypedExpr> =
    // (a WRITTEN tuple parameter meets the cells first: its members are
    // then known where the output type reads them)
    match functorMapParamClash env tF tC with
    | Some e -> Error e
    | None ->
    noteStagedReynolds env tC
    match (if stageReturnsRow env tF tC then rowStage env tF tC else None) with
    | Some map -> map
    | None ->
    // Output type: same array shape, element type from f's return
    let outputType = functorMapOutputType env tF tC
    match functorMapInheritError env tF tC with
    | Some e -> Error e
    | None -> outputType |> Result.map (mkTyped (TExprFunctorMap (tF, tC)))

/// A STAGE THAT RETURNS AN ARRAY FOR A CELL is the row map `method_for(c) <@> f`
/// (formalism 10.1, gap G671), which the pipeline fusion writes where it knows c
/// for an array or a map (GradFusion); here for every other operand: a sort's or
/// a call's result, a stage, a map fusion left alone. It is typed as that map, so
/// every phase and lane reads the map. An operand that is an uncomputed guard or
/// choice is judged by StageZero (`IsRowStage`): the map computes it first, and a
/// stage over it does not. A composition `f >> g` is its stages in order,
/// `g <$> (f <$> c)`, as the fusion has it (G339). None: f is no callable a map
/// takes, left to functorMapOutputType's refusal.
and rowStage (env: TypeEnv) (tF: TypedExpr) (tC: TypedExpr) : TypeResult<TypedExpr> option =
    // the last name of an alias chain, whose value inferApply reads one hop
    // deep, or the composition a name stands for (stageInstance's `named`)
    let rec lastName (fuel: int) (e: TypedExpr) : TypedExpr =
        match e.Kind with
        | TExprVar (name, vid, _) when fuel > 0 && not (env.Shared.AssignedNames.Contains name) ->
            (match lookupVar name env with
             | Some { VarId = v; TypedValue = Some ({ Kind = (TExprVar _ | TExprCompose (OpCompose, _, _)) } as value) } when v = vid ->
                 lastName (fuel - 1) { value with Span = e.Span }
             | _ -> e)
        | _ -> e
    let stage = lastName 64 tF
    match stage.Kind with
    | TExprCompose (OpCompose, f, g) -> Some (inferStageOver env f tC |> Result.bind (inferStageOver env g))
    | _ ->
    let kernel =
        match stage.Kind with
        | TExprLambda _ -> Some (Ok stage)
        | TExprVar (name, vid, _) ->
            (match lookupVar name env with
             | Some { VarId = v; TypedValue = Some { Kind = TExprLambda _ } } when v = vid -> Some (Ok stage)
             | Some { VarId = v; TypedValue = None } when v = vid ->
                 etaExpandFunctionKernel env (mkExpr tF.Span (ExprKind.ExprVar name))
             | _ -> None)
        | _ -> None
    // (a zip of arrays is a map of tuples, whose cell the stage takes)
    let isZip = (resolveTypedExprDeep env tC).Kind.IsTExprZip
    kernel
    |> Option.filter (fun _ -> not isZip)
    |> Option.map (fun kernel ->
        kernel |> Result.bind (fun tK ->
        methodForTypedOperands env [ tC ] |> Result.bind treeLoopOperandGuard |> Result.bind (fun tL ->
        inferApply env { tL with Span = tC.Span } tK |> Result.map (fun map ->
            match map.Kind with
            | TExprApply info -> { map with Kind = TExprApply { info with IsRowStage = true } }
            | _ -> map))))

and inferApply (env: TypeEnv) (tLeft: TypedExpr) (tRight: TypedExpr) : TypeResult<TypedExpr> =
    let rL = resolveTypedExpr env tLeft
    let rR = resolveTypedExpr env tRight

    match rL.Kind, rR.Kind with
    | TExprMethodFor mfInfo, TExprLambda lambdaInfo ->
        buildApplyInfo env mfInfo.Arrays mfInfo.Identities mfInfo.ArrayTypes mfInfo.SDimsPerArray mfInfo.SharedIndexTypes lambdaInfo tLeft tRight false false

    | TExprMethodFor mfInfo, TExprSection op ->
        // Synthesize a TypedLambdaInfo from the operator section
        let aId = env.Shared.Builder.FreshId()
        let bId = env.Shared.Builder.FreshId()
        let isComm = match op with
                     | OpAdd | OpMul | OpEq | OpNeq | OpAnd | OpOr -> true
                     | _ -> false
        // The operands' cells are what the operator meets; a comparison answers a Bool.
        let paramTy =
            match mfInfo.ArrayTypes |> List.map (fun at -> IR.stripUnits (env.Shared.Subst.Resolve at.ElemType)) |> List.distinct with
            | [ IRTScalar _ as cell ] when isValueOperator op -> cell
            | _ -> IRTScalar ETFloat64
        let returnTy =
            match op with
            | OpEq | OpNeq | OpLt | OpLe | OpGt | OpGe -> IRTScalar ETBool
            | _ -> paramTy
        let lambdaInfo : TypedLambdaInfo = {
            Params = [{ Name = "a"; Type = paramTy; Index = 0; VarId = aId; Default = None; Stated = []; NameSpan = noSpan }
                      { Name = "b"; Type = paramTy; Index = 1; VarId = bId; Default = None; Stated = []; NameSpan = noSpan }]
            Body = mkTyped (TExprBinOp (Elementwise, op,
                      mkTyped (TExprVar ("a", aId, None)) paramTy,
                      mkTyped (TExprVar ("b", bId, None)) paramTy)) returnTy
            ReturnType = returnTy
            CommGroups = if isComm then [[0; 1]] else []
            AntisymGroups = []   // synthesized (operator section): no user clause
            SignParities = []    // populated at the apply seam, if it gets there
            Captures = []; IsCommutative = isComm
            Parallel = []  // synthesized (operator section): no user clause
            SelfBinding = None  // anonymous: cannot self-reference
        }
        buildApplyInfo env mfInfo.Arrays mfInfo.Identities mfInfo.ArrayTypes mfInfo.SDimsPerArray mfInfo.SharedIndexTypes lambdaInfo tLeft tRight false false

    | TExprMethodFor mfInfo, TExprReynolds (innerKernel, isReynoldsAntisym) ->
        let resolvedInner = resolveTypedExpr env innerKernel
        match resolvedInner.Kind with
        | TExprLambda li -> buildApplyInfo env mfInfo.Arrays mfInfo.Identities mfInfo.ArrayTypes mfInfo.SDimsPerArray mfInfo.SharedIndexTypes li tLeft tRight true isReynoldsAntisym
        | _ -> Error (BuiltinArgErr "reynolds() requires a lambda kernel, but the inner expression could not be resolved to a lambda")

    | TExprMethodFor mfInfo, TExprZero ->
        inferApplyMethodForZero env mfInfo tLeft

    | TExprObjectFor objInfo, _ when
        objInfo.Kernel.Kind.IsTExprSection ->
        inferApplyObjectForSection env objInfo rR tRight

    | TExprObjectFor objInfo, _ ->
        inferApplyObjectFor env tRight objInfo tLeft

    | TExprCompose (OpComposeObj, _, _), _ ->
        inferApplyComposeObj env tRight rL tLeft

    | _ ->
        // Name the real culprit. When the LEFT already is a valid
        // method_for/object_for, the unmatched operand is the RIGHT (the
        // kernel) -- reporting the left here would produce the misleading
        // "requires method_for ... but got TExprMethodFor" red herring. With
        // implicit formers (inferBinOp's OpApply normalization), reaching
        // this catch-all with a former-less left means NEITHER side was
        // decisive -- steer instead of demanding a former blind.
        let describeKind (k: TypedExprKind) =
            match k with
            | TExprVar (name, _, _) -> $"variable '{name}'"
            | _ -> k.GetType().Name.Replace("TExpr", "")
        match rL.Kind with
        | TExprMethodFor _ | TExprObjectFor _ ->
            Error (ChainOpBadKernel (describeKind rR.Kind))
        | _ ->
            Error (ChainOpUndecidable (describeKind rL.Kind, describeKind rR.Kind))

// object_for(<combinator>) <@> (c1, c2, ...) -> left-fold or map+combine
//
// DELIBERATELY EXEMPT from the pack spine expansion the two arms below use
// (docs/plan-tuples-vs-arg-packs.md 3.10). This is not a kernel pack at
// all: the elements are COMPUTATIONS being folded, and
// `object_for(<@>) <@> ((L1, f1), (L2, f2))` reads each element as a
// (loop, kernel) PAIR -- deep-flattening would destroy exactly the nesting
// this arm requires. It keeps the one-level shallow match on purpose.
and inferApplyObjectForSection (env: TypeEnv) (objInfo: TypedObjectForInfo) (rR: TypedExpr) (tRight: TypedExpr) : TypeResult<TypedExpr> =
    let op = match objInfo.Kernel.Kind with TExprSection op -> op | _ -> OpAdd
    // Extract elements from right side
    let elems = match rR.Kind with
                | TExprTuple es -> es
                | _ -> [tRight]
    if elems.Length < 2 then
        Error (ArgCountErr "object_for(<combinator>) requires at least 2 arguments")
    else
        match op with
        | OpApply ->
            // object_for(<@>) <@> ((L1, f1), (L2, f2), ...)
            // Apply <@> to each (loop, kernel) pair, return tuple of computations
            let pairs = elems |> List.map (fun e ->
                match e.Kind with
                | TExprTuple [loop; kernel] -> Ok (loop, kernel)
                | _ -> Error (BuiltinArgErr "object_for(<@>) expects (loop, kernel) pairs"))
            pairs |> sequenceResults |> Result.bind (fun pairList ->
                pairList |> List.map (fun (loop, kernel) -> inferApply env loop kernel)
                |> sequenceResults
                |> Result.map (fun computations ->
                    let types = computations |> List.map (_.Type)
                    mkTyped (TExprTuple computations) (IRTTuple types)))
        | OpFunctor ->
            // object_for(<$>) <@> (f, c)  or  (f1, f2, ..., c)
            // Right-fold: f1 <$> (f2 <$> (... <$> c))
            let funcs : TypedExpr list = elems |> List.take (elems.Length - 1)
            let comp : TypedExpr = elems |> List.last
            // Same record copy, and so the same compact-class inheritance
            // check, as the binary `<$>` arm -- each fold step is one
            // `f <$> acc`.
            let applyFmap (accR: TypeResult<TypedExpr>) (f: TypedExpr) : TypeResult<TypedExpr> =
                accR |> Result.bind (fun acc ->
                stageInstance env f |> Result.bind (fun f -> inferStageOver env f acc))
            funcs |> List.rev |> List.fold applyFmap (Ok comp)
        | OpChoice ->
            // object_for(<|>) <@> (c1, c2, ...) -> left-fold producing TExprChoice
            let folder (acc: TypedExpr) (elem: TypedExpr) : TypedExpr =
                mkTyped (TExprChoice (acc, elem)) acc.Type
            let choice = elems |> List.tail |> List.fold folder (List.head elems)
            noteStagedReynolds env choice
            Ok choice
        | OpFallback ->
            // object_for(<|:>) <@> (A1, A2, ...) -> left-fold of allocated-
            // fallback. Each intermediate is a fully-allocated dense array,
            // so only the FIRST operand's allocation (compound mask /
            // pointer chain) can defer to later ones -- later dense results
            // never fall through. That is the correct left-fold semantics.
            let folder (acc: TypedExpr) (elem: TypedExpr) : TypedExpr =
                mkTyped (TExprFallback (acc, elem)) elem.Type
            Ok (elems |> List.tail |> List.fold folder (List.head elems))
        | _ ->
            // Standard left-associative fold: (((c1 op c2) op c3) op ...)
            let folder (acc: TypedExpr) (elem: TypedExpr) =
                let resTy = 
                    match op with
                    | OpParallel | OpFusion -> joinTupleType (env.Shared.Subst.Resolve acc.Type) (env.Shared.Subst.Resolve elem.Type)
                    | _ -> acc.Type
                let kind =
                    match op with
                    | OpParallel -> TExprParallel (acc, elem)
                    | OpFusion -> TExprFusion (acc, elem)
                    | _ -> TExprBinOp (Elementwise, op, acc, elem)
                mkTyped kind resTy
            Ok (elems |> List.tail |> List.fold folder (List.head elems))

// object_for <@> arrays: kernel-first application
// Preserves TExprObjectFor as the loop provenance (no synthetic TExprMethodFor)
// Detects zip() arguments and expands them into co-iteration groups
and inferApplyObjectFor (env: TypeEnv) (tRight: TypedExpr) (objInfo: TypedObjectForInfo) (tLeft: TypedExpr) : TypeResult<TypedExpr> =
    // ---- SPINE EXPANSION (docs/plan-tuples-vs-arg-packs.md 6c) ----
    // The KERNEL-side half of the one pack site (inferMethodFor has the
    // former-side half). Replaces the `resolveTypedExpr`-then-match-
    // TExprTuple splat, which took exactly ONE alias hop and so made
    // `K <@> P` and `let Q = P; K <@> Q` different programs (3.1, M1).
    // Nested nodes SURVIVE here and are matched against the schema in
    // buildApplyInfo's spine matcher.
    let rawExprs = packSpine env [tRight]
    // Resolve variables to detect indirect zip (let Z = zip(A,B); ... <@> Z)
    let resolvedExprs = rawExprs |> List.map (resolveTypedExprDeep env)

    // Check if ANY argument is a zip -- flatten zip children into co-iteration groups
    let hasZip = resolvedExprs |> List.exists (namesZip env)

    // GUARD: a zip as ONE operand of a MULTI-operand pack. The flattening
    // below splices the zip's children into the array pack as ordinary
    // operands, so `object_for(k) <@> (A, zip(B, C))` builds a THREE-way
    // outer product (|A|*|B|*|C| cells) instead of co-iterating B and C
    // over one axis -- silently, with a kernel arity that happens to match.
    // The method_for orientation of the same shape carries the zip to
    // codegen unmaterialized (undeclared `arr1`). Co-iterating a zip
    // inside an outer loop is not implemented; reject both orientations
    // rather than return the wrong grid. An all-zip pack
    // (`(zip(A,B), zip(C,D))`) is a plain co-iteration and stays legal.
    if hasZip && (resolvedExprs |> List.exists (namesZip env >> not)) then
        Error (NotYetSupportedErr zipInMultiArrayPackMsg)
    else

    let mutable coIterRefusal : TypeError option = None
    let (flatArrays, sharedRecords) =
        if hasZip then
            let mutable arrays : TypedExpr list = []
            let mutable isCoIterGroup : bool list = []
            for expr in resolvedExprs do
                match expr with
                | ZipMembers env children ->
                    arrays <- arrays @ children
                    isCoIterGroup <- isCoIterGroup @ (children |> List.map (fun _ -> true))
                | _ ->
                    arrays <- arrays @ [expr]
                    isCoIterGroup <- isCoIterGroup @ [false]
            // S1 SEAM 3, CO-ITERATION TWIN (cd0f202 left this open for lack
            // of a repro; `object_for(k) <@> zip(a, b)` inside a function
            // whose params are the caret shorthand is one). These records
            // become the apply's SharedIndexTypes, and two independent
            // degradations both ended in a rank-0 record and so in `recs = []`:
            //
            //   * the arity demand ran only at the `materializeArityVar`
            //     line further down, so a `T^k` operand was still an open
            //     var at THIS point and could not match `ArrayElem`;
            //   * the match read `a.Type` RAW, so an operand whose var the
            //     substitution had already bound to an array missed the
            //     `ArrayElem` arm regardless of the arity demand.
            //
            // Losing the shared records is not a compile error here -- it is
            // a SILENT OUTER PRODUCT, since buildApplyInfo reads no shared
            // axis and falls back to the full product grid.
            // `function f(a: T^1, b: T^1) =
            //  object_for(lambda(x, y) -> x * y) <@> zip(a, b)` returned the
            // 3x3 grid [[10,20,30],[20,40,60],[30,60,90]] where the concrete
            // twin returns the co-iterated [10,40,90]; at `T^2` it
            // returned a 2x3x2x3 grid for a 2x3 elementwise product.
            //
            // Demand the arity FIRST, so these records are minted from the
            // same extents `arrayTypes` reads below -- shared records built
            // from a DIFFERENT extent name than the operands carry emit a
            // loop bound nothing declares. The demand is idempotent (the
            // iteration at the bottom re-runs it over these same flattened
            // operands and finds them resolved). Then resolve through the
            // substitution, and fall back exactly as the non-zip path does.
            arrays |> List.iter (fun a -> materializeArityVar env a "map")
            arrays |> List.iter (fun a -> materializeGenericLoopOperand env a "map")
            let arrTypes = arrays |> List.map (fun a ->
                match env.Shared.Subst.Resolve a.Type with
                | ArrayElem at -> reSDimOperand at
                | _ -> objectForOperandFallback env a)
            let allCoIter = isCoIterGroup |> List.forall id
            let recs =
                if allCoIter then
                    // The shared records, by the one rule every zip has
                    // (zipSharedRecords): `object_for(k) <@> zip(a, b)` is
                    // `method_for(zip(a, b)) <@> k`. An operand whose shape is not
                    // known here is judged by nothing yet.
                    match arrTypes with
                    | first :: _ when arrTypes |> List.forall (fun at -> not at.IndexTypes.IsEmpty) ->
                        (match zipSharedRecords arrTypes with
                         | Ok records -> records
                         | Error e ->
                             coIterRefusal <- Some e
                             [ first.IndexTypes.Head ])
                    | first :: _ when not first.IndexTypes.IsEmpty -> [ first.IndexTypes.Head ]
                    | _ -> []
                else []
            (arrays, recs)
        else (rawExprs, [])
    match coIterRefusal with
    | Some e -> Error e
    | None ->

    let identities = flatArrays |> List.map (operandIdentity env)
    // S1 SEAM 3 (docs/plan-kernel-body-materialization.md, M-B): the
    // operand-shape fallback just below degrades anything that is not
    // already an IRTArray to a RANK-0 record, which types the whole apply
    // scalar. A caret-shorthand `T^k` operand (`lambda(r: T^1) -> exp <@> r`)
    // is an arity-constrained var, not an IRTArray, so it landed there and
    // the nested map's result was typed a scalar. Supply the shape the
    // arity constraint already forces -- see materializeArityVar.
    //
    // NAMED FUNCTION BODIES TOO, since requireArrayArgMinRank now carries
    // the polymorphic mark onto the synthesized element type. Binding `T`
    // here used to SPEND the declaration's HM-polymorphic signature var
    // (`function dbl(xs: T^1) = xs <@> lambda(x) -> x + x |> compute`
    // collapsed to its first call site's element type and dropped the
    // `_HM_` specializations from loops/115 and loops/116); with the mark,
    // the shape is supplied and the ELEMENT stays open, so the IR
    // monomorphizer still specializes per call site.
    flatArrays |> List.iter (fun arr -> materializeArityVar env arr "map")
    // ...and a generic declaration's UNANNOTATED parameter, which has no
    // caret to read (see materializeGenericLoopOperand).
    flatArrays |> List.iter (fun arr -> materializeGenericLoopOperand env arr "map")
    // S1 SEAM 3, second half: `materializeArityVar` covers the operand that
    // still WEARS the caret-shorthand var, but an array-valued INTERMEDIATE
    // built from one (`let wt = w * t` over a `t: T^1` the binop seam
    // left deferred) is a plain unresolved var, so the demand is a no-op and
    // the old rank-0 fallback typed the apply scalar. Fall back exactly as
    // the method_for orientation of this same apply already does -- see
    // objectForOperandFallback.
    let arrayTypes = flatArrays |> List.map (fun arr ->
        match env.Shared.Subst.Resolve arr.Type with
        | ArrayElem at -> reSDimOperand at
        | _ -> objectForOperandFallback env arr)
    // Real per-array S-dim counts in BOTH modes: the co-iteration case needs
    // them so buildApplyInfo's IRTInfer fallback computes the kernel slice
    // rank against the true array rank (a scalar kernel over rank-2 zips
    // must yield kR = 0 -> full-product co-iteration, not a mis-trim).
    let sDimsPerArray = computeSDimsPerArray arrayTypes

    // Resolve kernel and build ApplyInfo with object_for as provenance
    let resolvedKernel = resolveTypedExpr env objInfo.Kernel
    match resolvedKernel.Kind with
    | TExprLambda lambdaInfo ->
        buildApplyInfo env flatArrays identities arrayTypes sDimsPerArray sharedRecords lambdaInfo tLeft objInfo.Kernel false false
    | TExprReynolds (innerK, isReynoldsAntisym) ->
        let resolvedInnerK = resolveTypedExpr env innerK
        match resolvedInnerK.Kind with
        | TExprLambda li ->
            buildApplyInfo env flatArrays identities arrayTypes sDimsPerArray sharedRecords li tLeft objInfo.Kernel true isReynoldsAntisym
        | _ -> Error (BuiltinArgErr "reynolds() requires a lambda kernel, but the inner expression could not be resolved to a lambda")
    | TExprZero ->
        // object_for(zero) <@> arrays: synthesize zero-returning lambda.
        // Extract primitive for literal choice.
        // Option C: preserve the wrapper (IRTIdxTagged/IRTUnitAnnotated)
        // in paramTy so the synthesized lambda's param type unifies with
        // the iteration's yielded type. Extract only the inner primitive
        // for zeroLitForElem.
        let elemTypeIR =
            arrayTypes |> List.tryHead
            |> Option.map (_.ElemType)
            |> Option.defaultValue (IRTScalar ETFloat64)
        let elemType =
            match elemTypeIR with
            | AnyPrimElem et -> et
            | _ -> ETFloat64
        let paramTy =
            match elemTypeIR with
            | AnyPrimElem _ -> elemTypeIR
            | _ -> IRTScalar ETFloat64
        let zeroLit = zeroLitForElem env elemType
        let nArrays = flatArrays.Length
        let params_ = List.init nArrays (fun i ->
            let pid = env.Shared.Builder.FreshId()
            { Name = $"__z{i}"; Type = paramTy; Index = i; VarId = pid; Default = None; Stated = []; NameSpan = noSpan })
        let lambdaInfo : TypedLambdaInfo = {
            Params = params_
            Body = mkTyped zeroLit paramTy
            ReturnType = paramTy
            CommGroups = []
            AntisymGroups = []
            SignParities = []
            Captures = []; IsCommutative = true
            Parallel = []  // synthesized (object_for zero kernel): no clause
            SelfBinding = None  // anonymous: cannot self-reference
        }
        buildApplyInfo env flatArrays identities arrayTypes sDimsPerArray sharedRecords lambdaInfo tLeft (mkTyped (TExprLambda lambdaInfo) (IRTScalar elemType)) false false
    | TExprVar (fnName, fnId, _) when
        (match env.Shared.Subst.Resolve resolvedKernel.Type with
         | FuncElem (ps, _) ->
             ps |> List.exists (fun t -> (env.Shared.Subst.Resolve t).IsIRTPoly)
         | _ -> false) ->
        // Deferred former: a bare arity-polymorphic named kernel (e.g.
        // `object_for(comoment_generator)`). The pack arity is revealed HERE
        // by the argument tuple, so eta-expand now to that width and rebuild
        // the ordinary inline form `object_for(lambda(__e..) -> fn(__e..))`,
        // routing it through inferObjectFor + buildApplyInfo so the whole
        // existing lambda pipeline (arity + HM specialization) applies. Each
        // <@> use mints a fresh lambda, so multiple uses at different arities
        // or element types stay independent. The synthesized loop (not the
        // bare `tLeft` var) becomes the apply's loop provenance, keeping the
        // node self-contained after the deferred-former binding is emitted
        // inert (see the DeclLet / block-let binding sites).
        let span = objInfo.Kernel.Span
        let n = flatArrays.Length
        let uid = env.Shared.Builder.FreshId()
        let names = List.init n (fun i -> $"__of{uid}_{i}")
        let lamParams = names |> List.map (fun nm -> ({ Name = nm; Type = None; Default = None; NameSpan = noSpan } : LambdaParam))
        let bodyApp =
            mkExpr span (ExprApp (mkExpr span (ExprVar fnName),
                                  names |> List.map (fun nm -> mkExpr span (ExprVar nm))))
        let etaLoopExpr = mkExpr span (ExprLambda (lamParams, None, bodyApp))
        inferObjectFor env etaLoopExpr |> Result.bind (fun tLoopSynth ->
            match tLoopSynth.Kind with
            | TExprObjectFor synInfo ->
                match (resolveTypedExpr env synInfo.Kernel).Kind with
                | TExprLambda li ->
                    // Surface a poly kernel's `where comm(pack)` onto the
                    // eta-lambda. A comm over the whole pack makes all n
                    // expanded arguments ONE joint comm group; expand the
                    // pack-level group to the concrete arity revealed here.
                    let li' =
                        match env.Shared.FuncCommGroups.TryGetValue fnId with
                        | true, cg when not (List.isEmpty cg) ->
                            { li with CommGroups = [ [ 0 .. n - 1 ] ]; IsCommutative = true }
                        | _ -> li
                    // Same for the `where omp(...)` clause, which is otherwise
                    // dropped by the eta expansion (the wrapper is built with
                    // no where-clause) and the nest comes out serial. A poly
                    // kernel's omp var names the PACK, which expanded into the
                    // n params `__of<uid>_0..n-1`; the pragma gate only reads
                    // level 0, so map it onto the first expanded param.
                    let li'' =
                        match env.Shared.FuncParallel.TryGetValue fnId with
                        | true, (calleeNames, strategies)
                                when not (List.isEmpty strategies) && not (List.isEmpty names) ->
                            let packNames = calleeNames |> List.map (fun _ -> List.head names)
                            { li' with Parallel = remapParallelVars calleeNames packNames strategies }
                        | _ -> li'
                    // Stage-3 LATE TIER confirm-and-pin for PACK kernels:
                    // no declared comm, the pack deduces invariant at
                    // every arity (AC-fold template / wrapper walk), and
                    // the SAME array fills every expanded position --
                    // H  intersect  Stab would license compaction. Dense until the
                    // user pins `where comm(pack)` on the kernel.
                    (match env.Shared.FuncCommGroups.TryGetValue fnId with
                     | true, cg when not (List.isEmpty cg) -> ()
                     | _ ->
                         match env.Shared.PackDeducedComm.TryGetValue fnId with
                         | true, (packName, Blade.Deduce.PInv) when n >= 2 ->
                             let allSame =
                                 match identities with
                                 | [] -> false
                                 | first :: rest -> rest |> List.forall (sameIdentity first)
                             // A fold leaf stores nothing (see the pair-site
                             // note in buildApplyInfo and FoldOperandApplies).
                             let isFoldLeaf =
                                 FoldOperandApplies.contains tLeft.Span || FoldOperandApplies.contains tRight.Span
                             if allSame && not isFoldLeaf then
                                 let msg =
                                     $"kernel `{fnName}` deduces commutative over its argument pack `{packName}` (at every arity) and all {n} positions receive the same array: output storage is DENSE today. Pin `where comm({packName})` on `{fnName}` to opt into compact symmetric (triangular) storage."
                                 // BL4010 -- the confirm-and-pin storage
                                 // suggestion, same code and now the same
                                 // span the IDE channel carries.
                                 emitWarning env "BL4010" span msg
                                 PinSuggestions.add msg span
                         | _ -> ())
                    buildApplyInfo env flatArrays identities arrayTypes sDimsPerArray sharedRecords
                                   li'' tLoopSynth synInfo.Kernel false false
                | _ -> Error (ObjectForKernel "deferred former eta-expansion did not yield a lambda")
            | _ -> Error (ObjectForKernel "deferred former eta-expansion did not yield an object_for"))
    | _ -> Error (ObjectForKernel (resolvedKernel.Kind.GetType().Name))

// Composed ObjectLoop: (o1 >>@ o2) <@> A
and inferApplyComposeObj (env: TypeEnv) (tRight: TypedExpr) (rL: TypedExpr) (tLeft: TypedExpr) : TypeResult<TypedExpr> =
    // Typed by CHAINING each stage through the same deduction a direct
    // `stage <@> X` runs (recursive inferApply): stage 1 sees the real
    // operands (real identities), each later stage sees the previous
    // stage's OUTPUT TYPE as an anonymous intermediate. This gives the
    // composed pipeline the right element/index type out the end, and
    // runs every per-stage gate -- comm surfacing, and BL4015's
    // compact-class inheritance check -- that a composed kernel could
    // otherwise slip past entirely.
    //
    // The RESULT keeps the compose shape (Loop = the chain,
    // IsComposeApply = true): codegen's genComposeApply chases the chain
    // and emits one fused nest, so only the type and the recorded
    // identities improve here, not the runtime plan.
    // Same spine expansion as the two pack sites above (6c): a compose
    // chain must not disagree with a direct apply about how a tuple operand
    // opens.
    let arrayExprs = packSpine env [tRight]
    // Left-assoc chain -> ordered stages: Compose(Compose(o1,o2),o3) = [o1;o2;o3].
    let rec stagesOf (e: TypedExpr) : TypedExpr list =
        match (resolveTypedExpr env e).Kind with
        | TExprCompose (OpComposeObj, l, r) -> stagesOf l @ stagesOf r
        | _ -> [e]
    let chained =
        stagesOf rL
        |> List.fold
            (fun acc stage -> acc |> Result.bind (fun operand -> inferApply env stage operand))
            (Ok tRight)
    // A stage held by name (`let s = object_for(k)`, `object_for(k)` of a named
    // lambda) whose kernel takes an integer that names no index type is carried
    // spelled out where the program has an integer EnumIdx: zonk binds such a
    // parameter to the written value at each apply (Zonk.observeStages), and it
    // rewrites what it can see. Any other chain is carried as written.
    let rec spelledOut (e: TypedExpr) : TypedExpr =
        let e = resolveTypedExpr env e
        match e.Kind with
        | TExprCompose (OpComposeObj, l, r) -> { e with Kind = TExprCompose (OpComposeObj, spelledOut l, spelledOut r) }
        | TExprObjectFor o -> { e with Kind = TExprObjectFor { o with Kernel = resolveTypedExprDeep env o.Kernel } }
        | _ -> e
    let takesPlainInteger (stage: TypedExpr) =
        match (resolveTypedExpr env stage).Kind with
        | TExprObjectFor o ->
            (match IR.stripUnits (env.Shared.Subst.Resolve o.Kernel.Type) with
             | FuncElem (ps, _) -> ps |> List.exists (fun p -> (untaggedInt (env.Shared.Subst.Resolve p)).IsSome)
             | _ -> false)
        | _ -> false
    let hasIntegerKeys =
        env.TypeDefs |> Map.exists (fun name _ ->
            intEnumKeysOfTag env name |> Option.exists (keysArePositions >> not))
    let chain = if hasIntegerKeys && stagesOf rL |> List.exists takesPlainInteger then spelledOut rL else tLeft
    chained
    |> Result.bind (fun finalApplied ->
        let outputType = finalApplied.Type
        let info : TypedApplyInfo = {
            Loop = chain; Kernel = tRight
            Arrays = arrayExprs
            Identities = arrayExprs |> List.map (operandIdentity env)
            ArrayTypes = arrayExprs |> List.map (fun a ->
                match a.Type with
                | ArrayElem at -> at
                | _ -> { ElemType = IRTScalar ETFloat64; IndexTypes = []; IsVirtual = false; Identity = None })
            SharedIndexTypes = []
            SymcomStates = []; TriangularLevels = []
            SDimsPerArray = []
            KernelInputRanks = []; KernelOutputRank = 0
            KernelTDims = []
            SpeedupFactor = 1L; ReynoldsSpeedup = 1L
            HasReynolds = false; OutputType = outputType
            AlgebraRequest = None; IsCoIteration = false
            IsComposeApply = true
            IsRowStage = false
        }
        Ok (mkTyped (TExprApply info) outputType))

// 10c. Lambda, Let, Match, Block, MethodFor, ObjectFor, Struct, For

/// Pre-scan type annotations to collect type variable NAMES before lowering
/// (pass 1; pass 2 lowers types, creating inference vars lazily via
/// lowerTypeExpr). Two sources: explicit `T^N` syntax (TyVar, always a type
/// variable) and implicit bare `T` (TyNamed without args, a type variable
/// IFF the name isn't a registered type or builtin scalar) -- F#/OCaml-style
/// implicit polymorphism, so `function f(x: T) -> T = x` needs no `T^0`
/// annotation and composes with explicit `T^N` (`Poly<T^0>, T` is one `T`).
/// Recurses through all TypeExpr variants so names nested in
/// `Array<T like Idx<n>>`, `(T, U)`, `T -> U`, etc. are collected too.
and prescanTypeVarNames (env: TypeEnv) (types: TypeExpr option list) : unit =
    types |> List.iter (Option.iter (typeVarNamesIn env >> List.iter env.Shared.Subst.RegisterTypeVarName))

/// One prefix-partial expansion for synthesis and contextual checking alike.
/// The latter seeds the residual parameter before literal bound arguments
/// are judged by the full call in its body.
and inferPrefixPartial (env: TypeEnv) (func: Expr) (args: Expr list) (tFunc: TypedExpr)
                       (paramTys: IRType list) (retTy: IRType) (seeds: IRType option list) : TypeResult<TypedExpr> =
    // A `mut` parameter left UNSUPPLIED by a partial application would
    // be filled through the residual closure, whose parameter is a
    // synthesized `__pa` name -- and a synthesized name is exactly what
    // the call-site write-permission check has to exempt, so the
    // permission would be lost at the seam rather than enforced. That
    // is not hypothetical: `f(w)(g)` mutated a plain `let g` through a
    // `mut` slot while the direct `f(w, g)` was refused. Currying a
    // write-back parameter is refused instead; supply it directly.
    let unsuppliedMut =
        match func.Kind with
        | ExprKind.ExprVar fname when not (env.Shared.Builder.IsCompilerName fname) ->
            (match declIdOfName env fname |> Option.map (fun fid -> env.Shared.MutParamPositions.TryGetValue fid) |> Option.defaultValue (false, []) with
             | true, positions -> positions |> List.tryFind (fun p -> p >= args.Length)
                                  |> Option.map (fun p -> (fname, p))
             | _ -> None)
        | _ -> None
    match unsuppliedMut with
    | Some (fname, p) ->
        Error (MutArgNotPassable (fname, p + 1,
                "it is left unsupplied by a partial application, which would fill it through a "
                + "closure and lose the caller's write permission at that seam"))
    | None ->
    let residual = paramTys |> List.skip args.Length
    let uid = env.Shared.Builder.FreshId()
    let names = residual |> List.mapi (fun i _ -> $"__pa{uid}_{i}")
    let lamParams = names |> List.map (fun n -> { Name = n; Type = None; Default = None; NameSpan = noSpan } : LambdaParam)
    let bodyApp = inheritSpan func (ExprApp (func, args @ (names |> List.map (fun n -> inheritSpan func (ExprVar n)))))
    inferLambdaSeeded env lamParams None bodyApp seeds
    |> Result.bind (fun tLam ->
        // Pin the residual param types to the callee's declared
        // ones -- an INSTANTIATED copy of them, as at every call (the
        // body's call returns its own instance; unifying that with
        // the declaration's shared return would bind the declaration
        // to this one use). The call judgment never binds an argument
        // that is still open (the residual `__pa` params are), so
        // nothing else would resolve the lambda's fresh param vars.
        let quantified, _ = calleeQuantifier env tFunc
        let pinTys, _ = instantiateOpenVars env.Shared.Subst quantified (residual @ [retTy])
        unify env.Shared.Subst tLam.Type (mkFuncArrow (List.truncate residual.Length pinTys) (List.last pinTys))
        |> Result.map (fun () -> tLam))

and inferLambda env parms whereClause body : TypeResult<TypedExpr> =
    inferLambdaSeeded env parms whereClause body []

/// `inferLambda` with optional SEED types for unannotated parameters (by
/// position; None or a missing entry = a fresh inference variable, the
/// ordinary case). Used for a lambda literal applied directly, whose argument
/// types are known before its body is checked (ExprApp's lambda-head arm).
and inferLambdaSeeded env parms whereClause body (seeds: IRType option list) : TypeResult<TypedExpr> =
    inferLambdaFull env parms whereClause body seeds None

/// The general lambda judgment: `inferLambdaSeeded` plus an optional declared
/// RETURN annotation, lowered in the lambda's OWN type-variable scope (so the
/// `T` of `-> T` is the `T` of the parameters). A nested `function f(x: T) ->
/// T = ...` reaches here with its return type (inferLetBindingValueCore); it
/// used to lower that annotation in the ENCLOSING scope, where a bare `T` is
/// no variable at all -- it became the nominal type `T` and the parameter with
/// it (BL3001 "declared T but the argument is Float64").
and inferLambdaFull env parms whereClause body (seeds: IRType option list) (retAnnot: TypeExpr option) : TypeResult<TypedExpr> =
    inferLambdaFullHinted env parms whereClause body seeds [] retAnnot

/// `inferLambdaSeeded` plus ELEMENT HINTS (gap G114): by position, the
/// element a still-unseeded parameter's map operand delivers. The parameter
/// stays an open variable (its body decides whether it receives cells or
/// rows); the hint only fixes the width of its literal partners
/// (TypeCheckSupport.adaptLiteralOperands).
and inferLambdaHinted env parms whereClause body (seeds: IRType option list) (hints: ElemType option list) : TypeResult<TypedExpr> =
    inferLambdaFullHinted env parms whereClause body seeds hints None

/// The body is typed once, unless it hands an unannotated parameter to a bare parameter beside an array AND asks for a
/// row of it elsewhere (`mul(ys, z) + reduce(z, (+))`): the call was typed at a cell, so the body is typed again with
/// the parameter's rank known, as `lambda(z: T^1)` is (G1147). The same holds of a cast of an open parameter, which is one
/// number until the body asks for a row (`reduce(Float64(r), (+))`, G1151).
and inferLambdaFullHinted (env: TypeEnv) parms whereClause body (seeds: IRType option list) (hints: ElemType option list) (retAnnot: TypeExpr option) : TypeResult<TypedExpr> =
    let unwritten =
        parms |> List.indexed |> List.choose (fun (i, p) ->
            if p.Type.IsNone && (List.tryItem i seeds |> Option.flatten).IsNone then Some p.Name else None)
    match handedToBareParams env unwritten body, mayCastARow unwritten body with
    | [], false -> inferLambdaBodyOnce env parms whereClause body seeds hints retAnnot
    | handed, castsARow ->
        let nested = env.Shared.NestedFunctionBodies.Contains body
        let letLambda = env.Shared.PendingLetLambda.Value
        let from = env.Shared.OpenRankArgs.Count
        let rollback = trialRestorePoint env
        let first = inferLambdaBodyOnce { env with CastsKeepShape = false } parms whereClause body seeds hints retAnnot
        let typed =
            match first with
            | Ok { Kind = TExprLambda info } -> Some (info.Params |> List.map (fun p -> (p.Name, p.Type)))
            | _ -> None
        let again (env: TypeEnv) (seeds: IRType option list) =
            rollback ()
            if nested then env.Shared.NestedFunctionBodies.Add body |> ignore
            env.Shared.PendingLetLambda.Value <- letLambda
            inferLambdaBodyOnce env parms whereClause body seeds hints retAnnot
        let isRow (t: IRType) =
            match IR.stripUnits (env.Shared.Subst.Resolve t) with
            | ArrayElem _ -> true
            | IRTInfer v -> env.Shared.Subst.GetArityConstraint v |> Option.exists (fun k -> k >= 1)
            | _ -> false
        match (match first, typed with
               | Ok _, None -> []
               | _ -> ranksAskedFor env from handed typed) with
        | [] when castsARow && (match typed with
                                | Some parms -> parms |> List.exists (fun (n, t) -> List.contains n unwritten && isRow t)
                                | None -> Result.isError first) ->
            (match again { env with CastsKeepShape = true } seeds, first with
             | Error _, Error e -> Error e
             | second, _ -> second)
        | [] -> first
        | ranks ->
            let ranked =
                parms |> List.mapi (fun i p ->
                    match List.tryFind (fst >> (=) p.Name) ranks with
                    | Some (_, k) -> Choice1Of2 (k, List.tryItem i hints |> Option.flatten)
                    | None -> Choice2Of2 (List.tryItem i seeds |> Option.flatten))
            rollback ()
            let seeds =
                ranked |> List.map (function
                    | Choice2Of2 seed -> seed
                    | Choice1Of2 (k, hint) ->
                        let row = env.Shared.Subst.Fresh()
                        (match row with
                         | IRTInfer v ->
                             env.Shared.Subst.ConstrainArity (v, k)
                             if nested then env.Shared.Subst.MarkPolymorphic v
                             hint |> Option.iter (fun h -> env.Shared.Subst.SetElemHint (v, h))
                         | _ -> ())
                        Some row)
            if nested then env.Shared.NestedFunctionBodies.Add body |> ignore
            env.Shared.PendingLetLambda.Value <- letLambda
            match inferLambdaBodyOnce { env with CastsKeepShape = true } parms whereClause body seeds hints retAnnot, first with
            | Error _, Error e -> Error e
            | second, _ -> second

and inferLambdaBodyOnce env parms whereClause body (seeds: IRType option list) (hints: ElemType option list) (retAnnot: TypeExpr option) : TypeResult<TypedExpr> =
    let scopeEnv = enterCallableBody env
    // `repro` rides the emitted function boundary (noinline + contraction-off
    // attribute; call form everywhere) -- a lambda kernel is textually inlined
    // into its call sites, where none of that can travel, so accepting the
    // clause here would promise reproducibility the emission cannot keep.
    match whereClause with
    | Some wc when wc.Repro ->
        Error (WhereClauseErr "`where repro` is carried by named function declarations only (`function f(...) where repro = ...`): a lambda kernel inlines into its call sites, where the reproducibility attribute cannot travel. Name the kernel and call it.")
    | _ ->
    match parms |> List.tryPick (fun p -> p.Type |> Option.bind (caretHeadError env)) with
    | Some e -> Error e
    | None ->
    let commGroups = extractCommGroups parms whereClause
    let antisymGroups = extractAntisymGroups parms whereClause

    // Fresh type variable scope for this lambda's type annotations.
    let savedScope = env.Shared.Subst.PushTypeVarScope()

    // Pre-scan: collect type variable names from all annotations.
    prescanTypeVarNames env ((parms |> List.map (_.Type)) @ [ retAnnot ])

    let mutable paramEnv = scopeEnv
    // A NESTED `function`'s unannotated parameter is generic, exactly as a
    // top-level one is (checkFunctionDeclWith): `{ function idl(x) = x;
    // idl(2.0); idl(2) }` was BL3020 at the second call, the first having
    // pinned `x` to Float64.
    let genericUnannotated = env.Shared.NestedFunctionBodies.Remove body
    let typedParams = parms |> List.mapi (fun i p ->
        let varId = env.Shared.Builder.FreshId()
        let ty = match p.Type with
                 | Some t -> lowerTypeExpr env t
                 | None ->
                     match List.tryItem i seeds with
                     | Some (Some seed) -> seed
                     | _ when genericUnannotated ->
                         let v = env.Shared.Subst.Fresh()
                         (match v with IRTInfer id -> env.Shared.Subst.MarkPolymorphic id | _ -> ())
                         v
                     | _ ->
                         let v = env.Shared.Subst.Fresh()  // Infer from usage
                         (match v, List.tryItem i hints with
                          | IRTInfer id, Some (Some h) -> env.Shared.Subst.SetElemHint(id, h)
                          | _ -> ())
                         v
        // WIDTH SCHEMA (docs/plan-tuples-vs-arg-packs.md 6c): record the
        // WRITTEN `Tuple<k>` width before the annotation is thrown away by
        // lowering. Keyed by binder id, so the matcher at buildApplyInfo reads
        // the declaration rather than the (by then already unified) type.
        declaredTupleWidth p.Type |> Option.iter (fun w ->
            env.Shared.DeclaredTupleWidths[varId] <- w)
        noteBoundedBinder env p.Name varId p.Type
        paramEnv <- bindVarSimple p.Name varId ty paramEnv
        // (a parameter the program wrote: the lambda of `complex(xs, ys)` is the compiler's)
        if not (isSynthesizedParam env p.Name) && not (parameterWritesUnit env p.Type) then
            env.Shared.UnwrittenUnitParams.Add varId |> ignore
        noteWrittenType env varId p.Type
        { Name = p.Name; Type = ty; Index = i; VarId = varId; Default = None; Stated = []; NameSpan = p.NameSpan } : TypedParam)
    (match typedParams, retAnnot with
     | tp0 :: _, t -> noteWrittenResult env tp0.VarId t
     | _ -> ())
    // G546, G725, G946: a lambda that is no declaration (a tuple member, a kernel, a
    // name the program assigns again) is ONE VALUE: the type variables its parameters
    // write (`v: T`, `x: T^1`, `p: (T, T)`) are open as an unannotated parameter's is,
    // for the first use to decide -- two written `T` still share one type.
    if not genericUnannotated then
        for i, tp in List.indexed typedParams do
            // (a seed's variables are the argument's, an enclosing declaration's own among them)
            let seeded = (List.item i parms).Type.IsNone && (List.tryItem i seeds |> Option.flatten).IsSome
            for id in (if seeded then Set.empty else freeInferVars env.Shared.Subst (env.Shared.Subst.Resolve tp.Type)) do
                env.Shared.Subst.ClearPolymorphic id
                if not env.CurrentSignature.IsEmpty then
                    env.Shared.OneValueParamScopes[id] <- env.CurrentSignature :: env.EnclosingSignatures
        let letters = env.Shared.Subst.LettersInScope
        for (name, arity, var) in letters do
            match var, letters |> List.tryFind (fun (n, k, _) -> n = name && k = 0) with
            | IRTInfer free, Some (_, _, IRTInfer cell) when arity = Subst.BareLetter -> env.Shared.OneValueLetters.Add (struct (free, cell))
            | _ -> ()
    // A lambda (a nested `function` among them) whose signature writes `T^0`
    // declares those positions scalar (note 5), keyed by its first parameter
    // (declaredScalarsOfCallee), as a `function` declaration's are.
    (match typedParams with
     | tp0 :: _ ->
         (match declaredScalarsOf env (parms |> List.map (_.Type)) retAnnot with
          | None -> ()
          | Some v -> env.Shared.FuncDeclaredScalars[tp0.VarId] <- v)
     | [] -> ())
    // G275 (2): this lambda is a let's whole value (SharedTables.PendingLetLambda,
    // consumed by the first lambda judged under that let): its open
    // parameters are the ones a later call decides.
    if env.Shared.PendingLetLambda.Value then
        env.Shared.PendingLetLambda.Value <- false
        for tp in typedParams do
            match tp.Type with
            | IRTInfer v -> env.Shared.LetLambdaParamVars.Add v |> ignore
            | _ -> ()

    // ---- Parameter defaults (BL3012 rules + typing) ----
    // Trailing rule, required-params-only scope rule, then each default
    // typed against its param's (possibly inferred) type with the params in
    // scope. The typed expr rides on TypedParam.Default for the kernel-apply
    // seam (buildApplyInfo binds an omitted trailing param as a body-entry
    // TExprLet over it); direct calls re-type the SURFACE default instead.
    let defaultsResult : TypeResult<TypedParam list> =
        match parms |> List.tryFindIndex (_.Default.IsSome) with
        | None -> Ok typedParams
        | Some fd ->
            let firstDefaultedName = (List.item fd parms).Name
            let orderErr =
                parms
                |> List.mapi (fun i p -> (i, p))
                |> List.tryPick (fun (i, p) ->
                    if i > fd && p.Default.IsNone
                    then Some (DefaultParamOrder ("lambda", p.Name, firstDefaultedName))
                    else None)
            match orderErr with
            | Some e -> Error e
            | None ->
                let defaultedNames =
                    parms |> List.filter (_.Default.IsSome) |> List.map (_.Name) |> Set.ofList
                let scopeErr =
                    parms |> List.tryPick (fun p ->
                        match p.Default with
                        | Some d ->
                            let bad = Set.intersect (collectFreeVars Set.empty d) defaultedNames
                            if Set.isEmpty bad then None
                            else Some (DefaultParamScope ("lambda", p.Name, Set.minElement bad))
                        | None -> None)
                match scopeErr with
                | Some e -> Error e
                | None ->
                // FACTORY rule (BL3013), lambda spelling: quantity-typed
                // defaulted slots must carry distinct quantities (see
                // checkFunctionDecl for the rationale).
                let dupQuantityErr =
                    List.zip typedParams parms
                    |> List.choose (fun (tp, p) ->
                        match p.Default with
                        | Some _ ->
                            (match IR.getUnits (env.Shared.Subst.Resolve tp.Type) with
                             | Some u -> u.Nominal |> Option.map (fun q -> (q, tp.Name))
                             | None -> None)
                        | None -> None)
                    |> List.groupBy fst
                    |> List.tryPick (fun (q, members) ->
                        match members with
                        | (_, p1) :: (_, p2) :: _ ->
                            Some (FactoryDupQuantityDecl ("lambda", q, p1, p2))
                        | _ -> None)
                match dupQuantityErr with
                | Some e -> Error e
                | None ->
                    List.zip typedParams parms
                    |> List.map (fun (tp, p) ->
                        match p.Default with
                        | Some d ->
                            checkExpr paramEnv tp.Type d
                            |> Result.map (fun td -> { tp with Default = Some td })
                        | None -> Ok tp)
                    |> sequenceResults

    let boundNames = parms |> List.map (_.Name) |> Set.ofList
    // A default's free variables are captures too: at the kernel-apply seam
    // the default is spliced into the BODY (a body-entry let), so a name it
    // reads from the enclosing scope must ride the capture list or the
    // lifted kernel would emit a dangling reference.
    let freeVars =
        let bodyFree = collectFreeVars boundNames body
        parms
        |> List.choose (_.Default)
        |> List.map (collectFreeVars boundNames)
        |> List.fold Set.union bodyFree
    let captures = buildCaptures scopeEnv freeVars
    // An `omp(v: n)` naming no parameter is silently dropped downstream; say so.
    checkOmpVarNames env (typedParams |> List.map (_.Name)) whereClause "this lambda"
    checkSymmetryVarNames env (typedParams |> List.map (_.Name)) whereClause "this lambda"

    let result =
        defaultsResult |> Result.bind (fun typedParams ->
        // Body typing runs with InLambdaBody set: params may still be
        // inference variables here, so unit checks at scalar position defer
        // provisional rejections to the kernel-apply second pass (see
        // typedExprHasUnresolvedType). Defaults above type WITHOUT the flag --
        // they are decl-time values and keep decl-time strictness.
        let parallelKernel =
            paramEnv.InParallelBody
            || (whereClause |> Option.map (fun w -> not w.Parallel.IsEmpty) |> Option.defaultValue false)
        let paramVars =
            typedParams |> List.choose (fun tp ->
                match IR.stripUnits tp.Type with
                | IRTInfer v -> Some v
                | _ -> None)
        // A nested function's own body: its signature is the current one, the return
        // the declared type or a variable of this declaration.
        let paramEnv =
            if not genericUnannotated then { paramEnv with InNestedDeclaration = false } else
            let ret =
                match retAnnot with
                | Some a -> lowerTypeExpr env a
                | None -> env.Shared.Subst.Fresh()
            { paramEnv with
                InNestedDeclaration = true
                CurrentSignature = (typedParams |> List.map (_.Type)) @ [ ret ]
                EnclosingSignatures =
                    (if env.CurrentSignature.IsEmpty then [] else [ env.CurrentSignature ]) @ env.EnclosingSignatures }
        let genericUses0 = env.Shared.GenericValueUses.Count
        inferExpr { paramEnv with InLambdaBody = true; InParallelBody = parallelKernel
                                  LambdaParamVars = paramVars :: paramEnv.LambdaParamVars } body
        |> Result.bind (fun tBody ->
            // (gap G927: at a nested function's end as at a declaration's)
            match (if genericUnannotated then outsideUsesMadeGeneric paramEnv genericUses0 else []) with
            | (span, e) :: _ ->
                relocateErrorSpan e span
                Error e
            | [] -> Ok tBody)
        |> Result.bind (wrapBoundedCallable paramEnv "this lambda" (parms |> List.map (fun p -> (p.Name, p.Type))) retAnnot)
        |> Result.bind (fun tBody ->
            settleLambdaRankLinks env
            settleBodyLetters env ((typedParams |> List.map (_.Type)) @ (retAnnot |> Option.map (lowerTypeExpr env) |> Option.toList))
            // A lambda body is a value-forming boundary: reject a wildcard `_`
            // that escaped into it (its only legitimate role is a compound-index
            // coordinate), rather than letting it reach lowering.
            if exprContainsWildcard tBody then
                Error (WildcardErr
                    "wildcard `_` is not a value: it cannot be a lambda's body. It is only meaningful as a compound-index coordinate (e.g. B((a, _, c))).")
            else
            // #17: a parallel body may not reach an outer write through a call
            // either (the direct, lexical write is assignTargetError's).
            match (if parallelKernel then parallelCalleeWriteError env (typedParams |> List.map (_.VarId)) tBody else None) with
            | Some e -> Error e
            | None ->
            let retCheck =
                match retAnnot with
                | Some a ->
                    let declared = lowerTypeExpr env a
                    unify env.Shared.Subst tBody.Type declared
                    |> Result.bind (fun () -> meetStatedLengths env "the declared result has" declared tBody)
                | None -> Ok tBody
            match retCheck with
            | Error e -> Error e
            | Ok tBody ->
            (match typedParams with
             | tp0 :: _ -> noteMergedScalars env tp0.VarId
             | [] -> ())
            // A written `-> T^0` (at any structural depth) declares a scalar
            // result, for a lambda or a nested `function` as for a declaration
            // (design-finding note 5): an array body there is refused.
            match declaredScalarReturnClash env (declaredScalarsOf env (parms |> List.map (_.Type)) retAnnot) tBody.Type with
            | Some name -> Error (DeclaredScalarArray (name, ppIRType (env.Shared.Subst.Resolve tBody.Type)))
            | None ->
            let info : TypedLambdaInfo = {
                Params = typedParams |> List.map (withStatedLengths env.Shared.Subst)
                Body = tBody; ReturnType = tBody.Type
                CommGroups = commGroups; AntisymGroups = antisymGroups; Captures = captures
                SignParities = []  // populated at the apply seam, if it gets there
                IsCommutative = not (List.isEmpty commGroups)
                // Propagate the lambda's parallelization strategy (omp/cuda) from
                // its where-clause so lambda-level omp drives parallelization.
                Parallel = (match whereClause with Some wc -> wc.Parallel | None -> [])
                // inferLambda always produces an anonymous lambda; a self-binding
                // (for a named recursive `let const`) is grafted on by inferBlock.
                SelfBinding = None
            }
            let funcTy = mkFuncArrow (typedParams |> List.map (_.Type)) tBody.Type
            (match typedParams with
             // (a declaration's is recorded in any module: a module with units may call it)
             | tp0 :: _ when not (Map.isEmpty env.Units) -> recordUnitScheme scopeEnv tp0.VarId retAnnot.IsNone typedParams tBody.Type tBody
             | _ -> ())
            Ok (mkTyped (TExprLambda info) funcTy)))

    env.Shared.Subst.PopTypeVarScope(savedScope)
    result

/// An array literal checked against a COMPACT index group -- `SymIdx<r, n>`,
/// `AntisymIdx<r, n>`, `HermitianIdx<n>`, r >= 2. Such a group is ONE index
/// slot spanning r dimensions; its STORED cells are the left-justified
/// simplex the allocator builds (`build_skeleton`): outer level n rows, a
/// row seeded at p carries n - p cells, seed threads p' = p + i + strict
/// (strict = 1 drops the diagonal, i.e. AntisymIdx). So `SymIdx<2, 3>` takes
/// `[[a00, a01, a02], [a11, a12], [a22]]`, `AntisymIdx<2, 3>` takes
/// `[[a01, a02], [a12], []]`; this walk checks the nesting level by level.
/// Leaves land in the pool in literal order (the allocator's DFS order), so
/// codegen fills straight through (genArrayLiteral's compact branch).
///
/// The FLAT canonical pool is NOT a second accepted spelling: a flat list
/// against a group whose extent is n (not its cardinality) is the wrong
/// length. Only an ANNOTATION reaches here -- an unannotated triangular
/// literal still infers the ragged type (the same brackets are legal
/// RaggedIdx data), so the annotation decides the class, never the shape.
/// An array literal checked against a CLOSED `RaggedIdx<lens>` annotation.
///
/// The lens is the one thing in a ragged annotation that construction does
/// NOT derive for itself. Codegen bakes `<name>_lens` and `<name>_offsets`
/// straight from the literal's own nesting (genArrayLiteral's ragged branch,
/// via computeRaggedRowLengths), and `IRRaggedLookup`'s payload -- the lens
/// reference -- has no consumer in CodeGen*/Interp at all. So a lens that
/// disagreed with the literal was accepted and then ignored: three separate
/// spellings of a wrong lens all compiled clean and all ran to the LITERAL's
/// shape. This is the seam that makes the two agree or say why not.
///
/// It is the ragged twin of a check codegen already runs for DepIdx, whose
/// inner extent FORMULA is evaluated per row and compared against the same
/// `computeRaggedRowLengths` (CodeGenLoopNest). Ragged does it in the front
/// end instead, because unlike a formula a lens is a value in SCOPE here.
///
/// A lens the compiler cannot hold is refused rather than dropped: honouring
/// one -- allocating to lengths only the running program knows -- is a
/// separate, planned change, and until it lands "ignored" is the only other
/// thing the annotation could mean.
and checkRaggedLensAgainstLit (env: TypeEnv) (arrTy: IRArrayType) (elems: Expr list) : TypeResult<unit> =
    // Only the two-slot form `Array<T like Idx<n>, RaggedIdx<lens>>` is
    // judged. That is the shape whose literal nests exactly twice and the one
    // the ragged literal emitter builds; with further prior axes the lens is
    // a FLATTENED companion over all of them, so its entries no longer stand
    // one-to-one against this literal's rows.
    match arrTy.IndexTypes with
    | [_outer; inner] when inner.IxKind = IxKRagged ->
        (match inner.Extent with
         | IRRaggedLookup lengths ->
             // The name the annotation wrote. `resolveRaggedLensSource` has
             // already declined anything synthesized, so a non-IRParam
             // payload here is a lens spelled some way this seam does not
             // read -- it resolves to RlRuntime and is reported as such.
             let lensName =
                 match lengths with
                 | IRParam (n, _, _) -> n
                 | _ -> "the declared lens"
             (match resolveRaggedLensSource env lengths with
              | RlRuntime -> Error (RaggedLensNotStatic lensName)
              | RlStatic declared ->
                  let rowLens =
                      elems |> List.map (fun e ->
                          match e.Kind with
                          | ExprKind.ExprArrayLit row -> Some (int64 row.Length)
                          | _ -> None)
                  // A row that is not itself a literal (a named array spliced
                  // in, say) has no length to read here; judge nothing rather
                  // than compare against a count that is not the one built.
                  if rowLens |> List.exists Option.isNone then Ok ()
                  else
                      let actual = rowLens |> List.map Option.get
                      if declared = actual then Ok ()
                      else
                          let fmt (xs: int64 list) =
                              "[" + (xs |> List.map string |> String.concat ", ") + "]"
                          Error (RaggedLensMismatch (lensName, fmt declared, fmt actual)))
         | _ -> Ok ())
    | _ -> Ok ()

and checkCompactArrayLit (env: TypeEnv) (arrTy: IRArrayType) (elems: Expr list) (litSpan: Span)
                         : TypeResult<TypedExpr> =
    let ix = arrTy.IndexTypes.Head
    let innerIdxs = arrTy.IndexTypes.Tail
    let idxName = ppIndexType ix
    let rank = ix.Rank
    let strict = if ix.Symmetry = SymAntisymmetric then 1 else 0
    // (no literal has more than Int32's cells: a longer extent matches none)
    let n = match ix.Extent with IRLit (IRLitInt v) -> int (min v (int64 System.Int32.MaxValue)) | _ -> -1
    let width (seed: int) = max 0 (n - seed)
    let topName = "the literal"
    let childName (parent: string) (i: int) =
        if parent = topName then sprintf "row %d" i else $"{parent}.{i}"
    // The expected skeleton: the bracket picture when it fits on a line, else
    // the row-length recurrence it is a picture of.
    let shapeStr =
        let rec pic (depth: int) (seed: int) =
            let w = width seed
            if depth = rank - 1 then
                "[" + String.concat ", " (List.replicate w "_") + "]"
            else
                "[" + String.concat ", " [ for i in 0 .. w - 1 -> pic (depth + 1) (seed + i + strict) ] + "]"
        let p = if n >= 0 && n <= 8 then pic 0 0 else ""
        if p <> "" && p.Length <= 160 then $"write it as {p}"
        else
            sprintf "the outer level has %d rows, and a row seeded at coordinate p holds %d - p cells%s"
                n n (if strict = 1 then " (strict: the diagonal is dropped, so the last row is empty)" else "")
    let denseAxis (w: int) : IRIndexType =
        { Id = env.Shared.Builder.FreshId(); Rank = 1; Extent = IRLit (IRLitInt (int64 w))
          Symmetry = SymNone; Tag = None; IxKind = IxKPlain; Kind = SDimension; Dependencies = [] }
    // A Hermitian DIAGONAL cell must be real: A(i,i) = conj(A(i,i)), and the
    // stored diagonal cell is read unconjugated. Only a written-out
    // `complex(re, im)` with a non-zero literal imaginary part is judged here --
    // a computed cell carries no static verdict and passes.
    let rec nonZeroImagLit (e: Expr) =
        match e.Kind with
        | ExprKind.ExprLit (LitFloat v) -> v <> 0.0
        | ExprKind.ExprLit (LitInt v) -> v <> 0L
        | ExprKind.ExprUnaryOp (OpNeg, inner) -> nonZeroImagLit inner
        | _ -> false
    let isComplexWithImag (e: Expr) =
        match e.Kind with
        | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar "complex" }, [_; im]) -> nonZeroImagLit im
        | _ -> false
    if not innerIdxs.IsEmpty then
        // A compact group followed by further axes: the leaves are themselves
        // arrays, so the literal no longer maps cell-for-cell onto the pool the
        // compact branch fills. Refuse here rather than accept a shape codegen
        // would have to bail on.
        Error (CompactLitShape (idxName, shapeStr, topName,
                                "is followed by further index axes, and only a literal whose leaves are \
ELEMENTS of the compact group is representable (build the wider array from a producer instead)"))
    elif n < 0 then
        Error (CompactLitShape (idxName, shapeStr, topName,
                                "needs a compile-time extent: the simplex row lengths, and so the literal's \
own shape, are not known without one"))
    else
    // Every Error below re-stamps the ambient span first: the walk's recursive
    // checkExpr calls move it to whatever leaf they last visited, so without
    // this a row-shape complaint would point at the previous row's last cell.
    let rec checkChildren (depth: int) (seed: int) (where_: string) (selfSpan: Span) (cs: Expr list)
                          : TypeResult<TypedExpr list> =
        let w = width seed
        if cs.Length <> w then
            setCurrentExprSpan selfSpan
            Error (CompactLitShape (idxName, shapeStr, where_,
                                    $"holds {cs.Length} cell(s), but the simplex row there is {w} wide"))
        else
            let isLeafLevel = (depth = rank - 1)
            let checkChild (i: int) (c: Expr) : TypeResult<TypedExpr> =
                let here = childName where_ i
                if isLeafLevel then
                    // i = 0 within a row is the diagonal cell (c_k = 0, so
                    // p' = p): the only cell a Hermitian class constrains.
                    if ix.Symmetry = SymHermitian && i = 0 && isComplexWithImag c then
                        setCurrentExprSpan c.Span
                        Error (HermitianLitDiagComplex $"the leading cell of {where_}")
                    else checkExpr env arrTy.ElemType c
                else
                    match c.Kind with
                    | ExprKind.ExprArrayLit gs ->
                        let childSeed = seed + i + strict
                        checkChildren (depth + 1) childSeed here c.Span gs
                        |> Result.map (fun tgs ->
                            let elemT = match tgs with t :: _ -> t.Type | [] -> arrTy.ElemType
                            let rowTy = { arrTy with ElemType = elemT
                                                     IndexTypes = [denseAxis (width childSeed)]
                                                     Identity = None }
                            mkTyped (TExprArrayLit (tgs, rowTy)) (mkArrayLike rowTy))
                    | _ ->
                        setCurrentExprSpan c.Span
                        Error (CompactLitShape (idxName, shapeStr, here,
                                                sprintf "is not a nested row: a rank-%d group takes %d levels \
of brackets, one per dimension of the group" rank rank))
            // Stop at the first bad cell rather than mapping the whole row and
            // taking the first Error out of the list: a later SUCCESSFUL child
            // would re-stamp the ambient span (checkExprInner does that on every
            // node), and the diagnostic would point one cell past the offender.
            let rec go (i: int) (acc: TypedExpr list) (rest: Expr list) =
                match rest with
                | [] -> Ok (List.rev acc)
                | c :: tl ->
                    match checkChild i c with
                    | Ok t -> go (i + 1) (t :: acc) tl
                    | Error e -> Error e
            go 0 [] cs
    checkChildren 0 0 topName litSpan elems
    |> Result.map (fun tElems -> mkTyped (TExprArrayLit (tElems, arrTy)) (mkArrayLike arrTy))

// Bidirectional checking: checkExpr drives an expression to a known target
// type, pushing the expectation into literal/constructor positions; falls
// through to inferExpr + unify otherwise. Used by inferLetBinding when an
// annotation is present. Strict policy: element-count mismatch on Idx<N>
// against a literal is an error; heterogeneous numeric literals against a
// typed array are checked individually (no cross-element promotion); no
// 0/false coercion, no float/int silent narrowing.
/// Back-fills the source span onto the checked node, exactly as inferExpr
/// does for the synthesis direction: the bidirectional fast paths below build
/// their nodes with `mkTyped` (noSpan), which would leave literals, tuples,
/// array literals, fill_random and `complex(re, im): Complex64` spanless -- and
/// so invisible to span-based editor tooling (Ide.fs calls[]).
/// An expected arrow supplies the residual slots of a partial application,
/// just as it supplies a written lambda's parameter slots. Do this before
/// inference of the body, when its supplied literal arguments are flexible.
and inferExprAtExpected (env: TypeEnv) (expected: IRType) (expr: Expr) : TypeResult<TypedExpr> =
    match expr.Kind, env.Shared.Subst.Resolve expected with
    | ExprLambda (ps, wc, body), FuncElem (slots, _) ->
        inferLambdaSeeded env ps wc body (slots |> List.map Some)
    | ExprApp (func, args), FuncElem (slots, _) ->
        let func, args = tryFlattenFactoryChain env func args |> Option.defaultValue (func, args)
        match tryFillDefaultArgs env expr.Span func args with
        | Some (Ok rewritten) -> checkExpr env expected rewritten
        | Some (Error e) -> Error e
        | None ->
            inferCallee env func |> Result.bind (fun tFunc ->
                match env.Shared.Subst.Resolve tFunc.Type with
                | FuncElem (ps, ret) when not args.IsEmpty && args.Length < ps.Length
                                         && ps.Length - args.Length = slots.Length
                                         && not (args |> List.exists _.Kind.IsExprWildcard)
                                         && not (ps |> List.exists (fun p -> (env.Shared.Subst.Resolve p).IsIRTPoly)) ->
                    inferPrefixPartial env func args tFunc ps ret (slots |> List.map Some)
                | _ -> inferExpr env expr)
    | _ -> inferExpr env expr
and checkExpr (env: TypeEnv) (expected: IRType) (expr: Expr) : TypeResult<TypedExpr> =
    // TAILCALLS-OFF: grows with the depth of nested expressions; guarded by StackGuard.
    StackGuard.check "type checking" expr.Span
    // As inferExpr: the span current when a mismatch is raised here is frozen
    // against it.
    let r = checkExprInner env expected expr
    (match r with Error e -> noteErrorSpan e | Ok _ -> ())
    match r with
    | Ok te when te.Span.StartLine = 0 && expr.Span.StartLine > 0 ->
        Ok { te with Span = expr.Span }
    | r -> r

and checkExprInner (env: TypeEnv) (expected: IRType) (expr: Expr) : TypeResult<TypedExpr> =
    // Stamp the ambient expression span (mirrors inferExpr) so errors raised
    // here -- and in recursive checkExpr calls on sub-expressions -- anchor to
    // the innermost offending node (e.g. the specific array-literal row whose
    // length is wrong) instead of the enclosing declaration's whole span.
    if expr.Span.StartLine > 0 then setCurrentExprSpan expr.Span
    let resolved = env.Shared.Subst.Resolve expected
    // R19: the NARROW width a literal position gives (Int32 / Float32, bare,
    // unit-carrying or index-tagged); a literal that does not fit it is
    // refused here, at the literal's own span (LiteralDefaults.misfitMessage).
    let narrowTarget (t: IRType) : ElemType option =
        match t with
        | IRTScalar (ETInt32 | ETNat32 | ETNat64 | ETFloat32 as et)
        | IRTUnitAnnotated (IRTScalar (ETInt32 | ETNat32 | ETNat64 | ETFloat32 as et), _)
        | IRTIdxTagged (IRTScalar (ETInt32 as et), _) -> Some et
        | _ -> None
    let misfit (et: ElemType) (text: string) : TypeResult<TypedExpr> =
        Error (ImplicitNumericMix (LiteralDefaults.misfitMessage et text))
    match expr.Kind, resolved with

    // R19: an integer / float literal (or a negated one, judged WHOLE:
    // `-2147483648` fits Int32) that does not fit the narrow width its
    // position gives it. The arms below then only meet literals that fit.
    // one past Int64's range is a Nat64 and nothing else
    | ExprKind.ExprLit (LitInt v), (IRTScalar (ETInt32 | ETInt64 as et) | IRTUnitAnnotated (IRTScalar (ETInt32 | ETInt64 as et), _) | IRTIdxTagged (IRTScalar (ETInt32 | ETInt64 as et), _))
        when WideIntLiterals.isWide expr.Span ->
        misfit et (LiteralDefaults.intTextAt v expr.Span)
    | ExprKind.ExprLit (LitInt v), t
        when (match narrowTarget t with
              | Some ETInt32 -> not (LiteralDefaults.intFits ETInt32 v)
              | Some ETNat32 -> WideIntLiterals.isWide expr.Span || not (LiteralDefaults.intFits ETNat32 v)
              | _ -> false)
             && (match namedIndexParam env t with Some (_, Some _) -> false | _ -> true) ->
        misfit (narrowTarget t).Value (LiteralDefaults.intTextAt v expr.Span)
    // (under a minus sign no literal past Int64's range is a number of any integer type: `negated`
    // has taken the smallest Int64 out)
    | ExprKind.ExprUnaryOp (OpNeg, ({ Kind = ExprKind.ExprLit (LitInt v) } as inner)), (IRTScalar ETInt64 | IRTUnitAnnotated (IRTScalar ETInt64, _))
        when WideIntLiterals.isWide inner.Span ->
        misfit ETInt64 ("-" + LiteralDefaults.intTextAt v inner.Span)
    | AstNegIntLit v, t when (match narrowTarget t with Some et -> isUnsigned et | None -> false) && v <> 0L ->
        misfit (narrowTarget t).Value (LiteralDefaults.negIntText v)
    | ExprKind.ExprLit (LitFloat f), t
        when (match narrowTarget t with Some ETFloat32 -> not (LiteralDefaults.floatLiteralFits ETFloat32 f expr.Span) | _ -> false) ->
        misfit ETFloat32 (LiteralDefaults.floatTextAt f expr.Span)
    | ExprKind.ExprUnaryOp (OpNeg, ({ Kind = ExprKind.ExprLit (LitInt v) } as litExpr)), t
        when narrowTarget t = Some ETInt32
             && (match namedIndexParam env t with Some (_, Some _) -> false | _ -> true) ->
        if not (LiteralDefaults.intFits ETInt32 (-v)) then misfit ETInt32 (LiteralDefaults.negIntText v)
        elif LiteralDefaults.intFits ETInt32 v then
            checkExpr env expected litExpr
            |> Result.map (fun tLit -> mkTyped (TExprUnaryOp (OpNeg, tLit)) tLit.Type)
        else
            // -2147483648: Int32's minimum, whose magnitude alone does not fit
            // (lead ruling R2; inferExprInner's arm for the same literal).
            let ty = match t with IRTScalar et -> IRTScalar et | _ -> t
            let tLit = mkTypedSpan (TExprLit (LitInt v)) ty litExpr.Span
            Ok (mkTyped (TExprUnaryOp (OpNeg, tLit)) ty)
    | ExprKind.ExprUnaryOp (OpNeg, ({ Kind = ExprKind.ExprLit (LitFloat f) } as fl)), t
        when (match narrowTarget t with Some ETFloat32 -> not (LiteralDefaults.floatLiteralFits ETFloat32 f fl.Span) | _ -> false) ->
        misfit ETFloat32 ("-" + LiteralDefaults.floatTextAt f fl.Span)

    // A RAND DRAW in a position whose element is Float32 or Float64 (a binding's annotation, a return type): the
    // context decides the draw's width, as it does a literal's (formalism 2.4, D4). Read by inferRandFamilyCall.
    | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar fn }, _), _
            when env.RandContextWidth.IsNone && fn.StartsWith "__rand_" && not (fn.StartsWith "__rand_categorical")
                 && fn <> "__rand_sample_at" && fn <> "__rand_guard" && (lookupVar fn env).IsNone
                 && (randContextElem env resolved).IsSome ->
        checkExprInner { env with RandContextWidth = randContextElem env resolved } expected expr

    // Numeric/scalar literals retype to the expected scalar (numbers stay numbers,
    // bools stay bools -- no implicit 0<->false). The literal carries its source-
    // level value but its IRType matches the annotation.
    | ExprKind.ExprLit (LitInt _ as lit), IRTScalar et ->
        match et with
        | ETInt32 | ETInt64 | ETNat32 | ETNat64 ->
            Ok (mkTyped (TExprLit lit) (IRTScalar et))
        | ETFloat32 | ETFloat64 | ETComplex64 | ETComplex128 ->
            // THE MIXING RULE (formalism 2.4), at a typed position: an
            // integer literal is an integer and never means a float -- the
            // decimal point is the type (`let x: Float64 = 1.0`), as in F#.
            let n = match lit with LitInt v -> LiteralDefaults.intTextAt v expr.Span | _ -> "1"
            Error (ImplicitNumericMix
                       ($"implicit numeric conversion: the integer literal `{n}` stands where a {ppIRType resolved} is expected, "
                        + $"and Blade converts nothing implicitly -- `{n}` is an integer literal and `{n}.0` the float one: write `{n}.0`."))
        | _ ->
            Error (TypeMismatch (resolved, IRTScalar ETInt64))
    | ExprKind.ExprLit (LitInt v as lit), IRTIdxTagged (IRTScalar (ETInt32 | ETInt64), _) ->
        // section 4.18.3: untyped int literal acquires the index tag from annotation
        // context. `let i: Idx<3> = 0` works; the 0 becomes Nat<Idx<3>>.
        // Strict in the OTHER direction: a bare `Nat` value cannot flow to
        // Nat<I> position without explicit cast -- but a LITERAL has no
        // pre-committed type, so context-driven typing applies here.
        // RANGE-CHECKED against a named plain index type's static extent:
        // an index-typed VALUE -- a `Nat<I>` let, a foreign-key column's
        // literal cells -- is a position of I, and a literal past the end
        // (`[0, 2, 0, 7]` over Idx<3>) can never be one. The ONE admitted
        // out-of-range key is `-1`, group_by's "excluded" key (sql-group-by/
        // 028, 041), which the negated-literal arm below lets through; a
        // value that is not proven -- that `-1`, any cell read out of a
        // foreign-key column -- is guarded at its subscript (Zonk).
        match namedIndexParam env resolved with
        | Some (tag, Some n) when v >= n -> Error (SubscriptOutOfRange (v, Some n, tag))
        | _ -> Ok (mkTyped (TExprLit lit) resolved)
    | ExprKind.ExprLit (LitInt _ as lit), (IRTNat _ | IRTUnitAnnotated (IRTNat _, _)) ->
        // Same context-driven rule for Nat targets, unit-annotated or bare:
        // `l1: Nat<angular_momentum> = 1` retypes the literal to the target.
        Ok (mkTyped (TExprLit lit) resolved)
    | ExprKind.ExprLit (LitString _ as lit), IRTScalar et ->
        match et with
        | ETString ->
            Ok (mkTyped (TExprLit lit) (IRTScalar et))
        | _ ->
            Error (TypeMismatch (resolved, IRTScalar ETString))
    | ExprKind.ExprLit (LitString s as lit), IRTIdxTagged (IRTScalar ETString, tagRef) ->
        // section 4.18.3 parallel for string-valued index tags (EnumIdx with
        // string values). Same context-driven coercion as the int case --
        // and the same range check: a label the EnumIdx does not declare
        // (["pacific", "bogus"] in a key column) is no key of it.
        match tagRef with
        | IRefNamed tag ->
            (match Map.tryFind tag env.TypeDefs with
             | Some (TDIEnumIdx (_, _, values, _)) when not (List.contains (EVString s) values) ->
                 let avail = values |> List.map (function EVString v -> v | EVInt n -> string n)
                 Error (EnumIdxUnknownLabel (tag, s, avail))
             | _ -> Ok (mkTyped (TExprLit lit) resolved))
        | _ -> Ok (mkTyped (TExprLit lit) resolved)
    | ExprKind.ExprLit (LitString _ as lit), IRTUnitAnnotated (IRTScalar ETString, _) ->
        // Quantity-tagged string position (`let s: String<title> = "K"`,
        // `"K" : title`): the literal adopts the annotation, same
        // context-driven rule as the numeric/Nat unit arms above.
        Ok (mkTyped (TExprLit lit) resolved)
    | ExprKind.ExprLit (LitFloat _ as lit), IRTScalar et ->
        match et with
        | ETFloat32 | ETFloat64 -> Ok (mkTyped (TExprLit lit) (IRTScalar et))
        | _ -> Error (TypeMismatch (resolved, IRTScalar ETFloat64))
    // A UNIT-CARRYING numeric position -- an array literal's cells against
    // `Array<Float32<meters> like ..>`: the literal adapts within its class
    // (`1.0` is a Float32 here, as above) and the unit attaches, as a bare
    // value adopts the target unit everywhere. Without it the cell fell to
    // inference, `1.0` met `Float32<meters>` as a Float64, and the literal
    // was refused (BL3001) -- the Float64 spelling only passed because its
    // width agreed. The mixing rule is the scalar arm's: an integer literal
    // never stands for a float.
    | ExprKind.ExprLit (LitFloat _ as lit), IRTUnitAnnotated (IRTScalar (ETFloat32 | ETFloat64), _) ->
        Ok (mkTyped (TExprLit lit) resolved)
    | ExprKind.ExprLit (LitInt _ as lit), IRTUnitAnnotated (IRTScalar (ETInt32 | ETInt64 | ETNat32 | ETNat64), _) ->
        Ok (mkTyped (TExprLit lit) resolved)
    | ExprKind.ExprLit (LitInt _), IRTUnitAnnotated ((IRTScalar (ETFloat32 | ETFloat64 | ETComplex64 | ETComplex128) as bare), _) ->
        checkExprInner env bare expr
    | ExprKind.ExprLit (LitBool _ as lit), IRTScalar ETBool ->
        Ok (mkTyped (TExprLit lit) (IRTScalar ETBool))
    | ExprKind.ExprLit (LitBool _ as lit), IRTUnitAnnotated (IRTScalar ETBool, _) ->
        // Quantity-tagged bool position (`let f: Bool<flag> = true`): same
        // literal-adoption rule as the string arm above.
        Ok (mkTyped (TExprLit lit) resolved)

    // A NEGATED numeric literal is a literal: `-1` retypes to the expected
    // scalar exactly as `1` does. Without this arm the negation falls through
    // to inference, which types the operand at the literal default (Int64) and
    // then reports a spurious mismatch against, say, an Int32 struct field --
    // so `P { a = -1 }` failed where `P { a = 1 }` succeeded. Deliberately
    // narrow: only a LITERAL operand, so this is literal retyping and not
    // general bidirectional propagation through arithmetic.
    // A negated literal whose value is a WRITTEN VALUE of an integer EnumIdx
    // (`EnumIdx<[-1, 0, 1]>`, `let k: Nat<R> = -1`, a `-1` cell of an array
    // of R) is that member: ONE literal typed R, which zonk represents as
    // its hidden ordinal like any other member (Zonk.intEnumEdges). As a
    // negation of the literal `1` typed R, the operand was translated to
    // ITS ordinal first and the negation then stood for no member, so the
    // value was stored raw and failed BL8006 at its first read. Where the
    // enum does not list the value, the negation is left as it was.
    | AstNegIntLit v, _
        when (match IR.stripUnits resolved with
              | IntTaggedIndex tag -> intEnumKeysOfTag env tag |> Option.exists (List.contains (-v))
              | _ -> false) ->
        Ok (mkTyped (TExprLit (LitInt (-v))) resolved)
    | AstNegIntLit v, _
        when -v < -1L && (match namedIndexParam env resolved with Some (_, Some _) -> true | _ -> false) ->
        // A negative index-typed value: only `-1`, group_by's "excluded"
        // key, is admitted (see the LitInt arm above).
        Error (SubscriptOutOfRange (-v, None, fst (namedIndexParam env resolved).Value))
    | ExprKind.ExprUnaryOp (OpNeg, ({ Kind = ExprKind.ExprLit (LitInt _ | LitFloat _) } as litExpr)), _ ->
        checkExpr env expected litExpr
        |> Result.map (fun tLit -> mkTyped (TExprUnaryOp (OpNeg, tLit)) tLit.Type)

    // A numeric/bool literal checked against an unpinned inference var -- a
    // generic `T` (arity 0) or an arity-polymorphic `T^k` (e.g. the return of
    // comoment_prod's `-> T^1`). Introduce flexibility HERE, bidirectionally:
    // mint a fresh kind-seeded literal var and defer it into the expected var,
    // exactly as `zero` does. The literal stays a scalar VALUE at lowering and a
    // consuming pseudo-native op broadcasts it; a concretely-shaped array target
    // is instead handled by the scalar->array fill coercion (not this arm).
    | ExprKind.ExprLit (LitInt _ | LitFloat _ | LitBool _ as lit), (IRTInfer _ | IRTUnitAnnotated (IRTInfer _, _)) ->
        let flexTy = freshLiteralTypeAt env.Shared.Subst lit expr.Span
        // A generic unit-bearing default must not pin the shared element
        // width at declaration time. Its units attach now; its width stays
        // flexible until the call's supplied arguments instantiate it.
        unify env.Shared.Subst flexTy (IR.stripUnits resolved)
        |> Result.mapError (fun _ -> TypeMismatch (resolved, inferLiteralTypeAt lit expr.Span))
        |> Result.map (fun () ->
            let ty =
                match IR.getUnits resolved with
                | Some u -> IRTUnitAnnotated (flexTy, u)
                | None -> flexTy
            mkTyped (TExprLit lit) ty)

    // Array literal: extract per-rank shape from the annotation and recurse.
    // Outer index supplies the literal's length; inner index types form the
    // element annotation. Elements are checked individually against this.
    // A COMPACT leading group (SymIdx / AntisymIdx / HermitianIdx, rank >= 2)
    // is one index slot over r dimensions whose stored cells are a shrinking
    // simplex, so neither the length check below (which reads the group's
    // extent n, not its cardinality) nor the one-index-type-per-bracket-level
    // peel describes it. checkCompactArrayLit owns that shape end to end.
    | ExprKind.ExprArrayLit elems, ArrayElem arrTy when
            (not arrTy.IndexTypes.IsEmpty
             && arrTy.IndexTypes.Head.Rank >= 2
             && (match arrTy.IndexTypes.Head.Symmetry with
                 | SymSymmetric | SymAntisymmetric | SymHermitian -> true
                 | SymNone | SymWreath -> false)) ->
        checkCompactArrayLit env arrTy elems expr.Span
    // An OrbIdx (iterated-wreath) class: its rows shrink per LEVEL, not per
    // coordinate, so it is neither the simplex above nor a rectangular nest.
    // The class has no writable annotation at all (BL4003) -- but a literal
    // checked against one reached here through an inferred type, so refuse at
    // the same seam every other wreath-storage site does.
    | ExprKind.ExprArrayLit _, ArrayElem arrTy when
            (not arrTy.IndexTypes.IsEmpty && arrTy.IndexTypes.Head.Symmetry = SymWreath) ->
        Error (OrbitStorageUnsupported (ppOrbitLevels (orbitLevelsOf arrTy.IndexTypes.Head),
                                        "an array literal"))
    | ExprKind.ExprArrayLit elems, ArrayElem arrTy when not arrTy.IndexTypes.IsEmpty ->
        checkArrayLitAgainst env arrTy elems

    // fill_random(mod): internal random-fill array constructor. The result
    // array type/shape comes from the annotation (this bidirectional arm), so
    // it is only usable in an annotated position -- without one, `fill_random`
    // synthesizes as an unbound name. The modulus is the argument to
    // rand() % mod and must be an integer. Lowering records it in RandomInits;
    // codegen emits allocate<> + the runtime fill_random.
    | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar "fill_random" }, [modE]), ArrayElem _ ->
        checkExpr env (IRTScalar ETInt64) modE |> Result.map (fun tMod ->
            mkTyped (TExprFillRandom tMod) resolved)

    // Tuple literal: zip components against expected component types.
    | ExprKind.ExprTuple exprs, IRTTuple ts when exprs.Length = ts.Length ->
        List.zip exprs ts |> List.map (fun (e, t) -> checkExpr env t e) |> sequenceResults
        |> Result.map (fun tExprs ->
            mkTyped (TExprTuple tExprs) (IRTTuple (tExprs |> List.map (_.Type))))

    // Complex literal construction checked against an expected Complex
    // width: `complex(re, im)` adopts the width (Complex64 components are
    // Float32, Complex128 components Float64), so
    // `let z: Complex64 = complex(a, b)` works without a distinct
    // narrow-width constructor. Produces TExprComplexLit (NOT TExprTuple)
    // -- the tuple form would lower to IRTuple and lose the scalar nature,
    // flattening an N-element Complex array into N x 2 doubles.
    // TExprComplexLit lowers to IRComplex, a scalar IR node rendered as
    // std::complex<double>(re, im). Both components must be float-typed
    // (no implicit int -> float promotion at literal construction time).
    | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar "complex" }, [reExpr; imExpr]), IRTScalar (ETComplex64 | ETComplex128 as cet) when (lookupVar "complex" env).IsNone ->
        let componentTy =
            match cet with
            | ETComplex64 -> IRTScalar ETFloat32
            | _ -> IRTScalar ETFloat64
        let unitsOpen =
            env.InLambdaBody
            && [ reExpr; imExpr ] |> List.exists (fun part ->
                match inferExpr env part with
                | Ok t -> unitsStillOpen env t
                | Error _ -> false)
        checkExpr env componentTy reExpr |> Result.bind (fun tRe ->
        checkExpr env componentTy imExpr |> Result.bind (fun tIm -> complexOfParts env unitsOpen cet tRe tIm))

    // A 2-tuple checked against a Complex type gets a steering error rather
    // than a generic mismatch: complex values are built with complex(re, im),
    // which composes cleanly inside larger expressions (a cast form has a
    // precedence trap: `a * (re, im) : T` binds the cast OUTSIDE the
    // multiply, and the bare tuple operand would miscompile).
    | ExprKind.ExprTuple [_; _], IRTScalar (ETComplex64 | ETComplex128) ->
        Error (TypeMismatchErr "complex values are constructed with complex(re, im); the tuple form `(re, im) : Complex128` is no longer supported")

    // Match in a checking position: push the expected type into each arm so a
    // literal/scalar arm can flex to it (bidirectional match -- see checkMatch).
    | ExprKind.ExprMatch (scrutinee, cases), _ ->
        checkMatch env expected scrutinee cases

    // Block in a checking position: push the expected type into the block's
    // final expression (which may itself be a match/literal that flexes).
    | ExprKind.ExprBlock (stmts, finalExpr), _ ->
        inferBlock env stmts finalExpr (Some expected)

    // Tuple return/argument context reaches each branch before its literal
    // components default. Independently inferring the branches loses the
    // expected widths even though checking a tuple already handles its slots.
    | ExprKind.ExprIf (cond, thenBr, elseBr), IRTTuple _ ->
        checkExpr env (IRTScalar ETBool) cond |> Result.bind (fun tCond ->
        checkExpr env expected thenBr |> Result.bind (fun tThen ->
        checkExpr env expected elseBr |> Result.map (fun tElse ->
            compareChosenLengths env "the declared type has" (mkTyped (TExprIf (tCond, tThen, tElse)) expected))))
    // ROUND 6: an `if` checked against a numeric scalar checks its branches
    // against it, so a literal-only branch takes the expected width
    // (`let x: Float64 = if c then 1.0 else 0.0`).
    | ExprKind.ExprIf (cond, thenBr, elseBr), (IRTScalar et | IRTUnitAnnotated (IRTScalar et, _))
            when litClassOf et >= 0 ->
        // Check recursively: an else-if or block final needs the same
        // context as an immediate literal. Fixed values still unify normally.
        checkExpr env (IRTScalar ETBool) cond |> Result.bind (fun tCond ->
        checkExpr env expected thenBr |> Result.bind (fun tThen ->
        checkExpr env expected elseBr |> Result.map (fun tElse ->
            mkTyped (TExprIf (tCond, tThen, tElse)) expected)))
    // The same for the two sources of `a <|> b` (gap G1086).
    | ExprKind.ExprBinOp (_, OpChoice, left, right), (IRTScalar et | IRTUnitAnnotated (IRTScalar et, _))
            when litClassOf et >= 0 ->
        checkExpr env expected left |> Result.bind (fun tL ->
        checkExpr env expected right |> Result.map (fun tR ->
            let choice = mkTyped (TExprChoice (tL, tR)) expected
            noteStagedReynolds env choice
            choice))
    // An array literal in an arm (gap G631) takes the declared element width,
    // as it does in a `match` arm: `let a: Array<Float64 like Idx<2>> = if c
    // then [1.0, 2.0] else xs`. Only an `if` that holds one: every other
    // array-valued `if` is inferred whole and then unified, as before.
    | ExprKind.ExprIf (cond, thenBr, elseBr), ArrayElem arr
            when not (env.Shared.Subst.Resolve arr.ElemType).IsIRTInfer && (endsInArrayLiteral expr || endsInRange expr) ->
        checkExpr env (IRTScalar ETBool) cond |> Result.bind (fun tCond ->
        checkExpr env expected thenBr |> Result.bind (fun tThen ->
        checkExpr env expected elseBr |> Result.map (fun tElse ->
            compareChosenLengths env "the declared type has" (mkTyped (TExprIf (tCond, tThen, tElse)) expected))))

    | _ ->
        checkExprDefault env expr expected

/// A value checked against a SCALAR of the unit `dst` (an annotated `let`): `bare`
/// is the scalar's type without the unit. A value that chooses -- an `if`, a
/// `match`, a block's last expression, the two parts of `complex(re, im)` -- hands
/// the target to each value it may be, so each is converted, or refused, by its own
/// unit (G771); everything else is checked bare and converted once.
and checkIntoUnit (env: TypeEnv) (bare: IRType) (dst: UnitSig) (value: Expr) : TypeResult<TypedExpr> =
    // TAILCALLS-OFF: grows with the depth of nested expressions; guarded by StackGuard.
    StackGuard.check "type checking" value.Span
    let into = checkIntoUnit env bare dst
    let annotated = IRTUnitAnnotated (bare, dst)
    match value.Kind with
    | ExprKind.ExprIf (cond, thenBr, elseBr) ->
        checkExpr env (IRTScalar ETBool) cond |> Result.bind (fun tCond ->
        into thenBr |> Result.bind (fun tThen ->
        into elseBr |> Result.map (fun tElse ->
            mkTypedSpan (TExprIf (tCond, tThen, tElse)) annotated value.Span)))
    | ExprKind.ExprMatch (scrutinee, cases) ->
        matchWith env scrutinee cases annotated (fun caseEnv body -> checkIntoUnit caseEnv bare dst body)
        |> Result.map (fun tMatch -> { tMatch with Span = value.Span })
    | ExprKind.ExprBlock (stmts, Some finalExpr) ->
        inferBlockWith env stmts (Some finalExpr) (fun blockEnv final -> checkIntoUnit blockEnv bare dst final)
        |> Result.map (fun tBlock -> { tBlock with Span = value.Span })
    | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar "complex" }, [ re; im ])
            when (match bare with IRTScalar (ETComplex64 | ETComplex128) -> true | _ -> false)
                 && (lookupVar "complex" env).IsNone ->
        let part = IRTScalar (if bare = IRTScalar ETComplex64 then ETFloat32 else ETFloat64)
        checkIntoUnit env part dst re |> Result.bind (fun tRe ->
        checkIntoUnit env part dst im |> Result.map (fun tIm ->
            mkTypedSpan (TExprComplexLit (tRe, tIm)) annotated value.Span))
    | _ ->
        checkExpr { env with UnitTarget = Some dst } bare value
        |> Result.bind (convertScaleTo env "assignment" dst)
        |> Result.map (fun t ->
            // (an open value inside a lambda has no unit yet: the written one
            // stands on the node, and the settled body converts to it)
            if env.InLambdaBody && (IR.getUnits (env.Shared.Subst.Resolve t.Type)).IsNone then
                { t with Type = annotated; IdentityBoundary = true; UnitLeft = false }
            else t)

and checkArrayLitAgainst (env: TypeEnv) (arrTy: IRArrayType) (elems: Expr list) : TypeResult<TypedExpr> =
    let outerIdx = arrTy.IndexTypes.Head
    let innerIdxs = arrTy.IndexTypes.Tail
    // Length check: if extent is a literal, the count must match.
    let lengthOk =
        match outerIdx.Extent with
        | IRLit (IRLitInt n) -> n = int64 elems.Length
        | _ -> true  // dynamic / parametric extent: no static check
    if not lengthOk then
        let expectedN =
            match outerIdx.Extent with IRLit (IRLitInt n) -> n | _ -> -1L
        // Name the offending axis by its index tag; suppress synthetic
        // (__anon / __-prefixed) tags, which carry no user-facing name.
        let axisTag =
            match outerIdx.Tag with
            | Some t when not (t.StartsWith("__")) -> Some t
            | _ -> None
        Error (ArrayLitLength (elems.Length, expectedN, axisTag))
    else
        // A closed `RaggedIdx<lens>` inner slot: the outer length check
        // above reads the OUTER extent, and the per-row recursion below
        // reaches the ragged record with no static extent to check
        // against (its Extent is an IRRaggedLookup), so the row lengths
        // are only judgeable from here, where the rows are still in hand.
        checkRaggedLensAgainstLit env arrTy elems |> Result.bind (fun () ->
        // Build the element annotation: just the elem type if no inner
        // index types, otherwise an array with the remaining index types.
        // arrTy.ElemType is IRType post-B2.
        let elemAnnot =
            if innerIdxs.IsEmpty then arrTy.ElemType
            else mkArrayLike { arrTy with IndexTypes = innerIdxs }
        // (a computed row is compared as it is copied into the literal, where the
        // message names the binding, the row and both lengths: BL8006)
        let row (t: TypedExpr) = if innerIdxs.IsEmpty then t else defaultArg (comparedValue t) t
        elems |> List.map (checkExpr env elemAnnot >> Result.map row) |> sequenceResults
        |> Result.map (fun tElems ->
            mkTyped (TExprArrayLit (tElems, arrTy)) (mkArrayLike arrTy)))

// Default: synthesize, then unify. This is the path that handles variables,
// function calls, complex expressions, and any case the special-cases miss.
and checkExprDefault (env: TypeEnv) (expr: Expr) (expected: IRType) : TypeResult<TypedExpr> =
    // ROUND 6: a map whose kernel RETURNS a literal-only expression, checked
    // against an array of a concrete numeric element, returns it at that
    // element (`let a: Array<Float64 like I> = method_for(range<I>) <@>
    // lambda(i) -> 0.0 |> compute` fills Float64 zeros).
    let expr =
        let elemOfExpected =
            match IR.stripUnits (env.Shared.Subst.Resolve expected) with
            | ArrayElem a ->
                (match IR.stripUnits (env.Shared.Subst.Resolve a.ElemType) with
                 | IRTScalar et when litClassOf et >= 0 -> Some et
                 | _ -> None)
            | _ -> None
        match elemOfExpected with
        | None -> expr
        | Some et ->
            let pushKernel (e: Expr) =
                match e.Kind with
                | ExprKind.ExprBinOp (Elementwise, OpApply, former, ({ Kind = ExprKind.ExprLambda (ps, wc, body) } as lam))
                        when (surfaceLiteralClass body).IsSome ->
                    { e with Kind = ExprKind.ExprBinOp (Elementwise, OpApply, former,
                                                        { lam with Kind = ExprKind.ExprLambda (ps, wc, ascribeLiteralOnly et body) }) }
                | _ -> e
            match expr.Kind with
            | ExprKind.ExprCompute inner -> { expr with Kind = ExprKind.ExprCompute (pushKernel inner) }
            | _ -> pushKernel expr
    // An unsigned type judges a literal-only expression's value too (`let n: Nat = 0 - 5`):
    // refused here, before the seam below retypes its literals.
    let judgedForUnsigned (tE: TypedExpr) : TypeResult<TypedExpr> =
        let elem =
            match IR.stripUnits (env.Shared.Subst.Resolve expected) with
            | ArrayElem arr -> IR.stripUnits (env.Shared.Subst.Resolve arr.ElemType)
            | t -> t
        match elem with
        | IRTScalar (ETNat32 | ETNat64 as et) ->
            (match literalOnlyMisfit env.Shared.Subst et tE with
             | Some text -> Error (ImplicitNumericMix (LiteralDefaults.misfitMessage et text))
             | None -> Ok tE)
        | _ -> Ok tE
    // A range against a declared array type is the array of its positions (formalism 7.3).
    let keptRange (tE: TypedExpr) =
        match IR.stripUnits (env.Shared.Subst.Resolve expected) with
        | ArrayElem d when not d.IsVirtual -> storeRange env (fun () -> "this value of a declared array type") (Some expected) tE
        | _ -> Ok tE
    inferExprAtExpected env expected expr |> Result.bind judgedForUnsigned |> Result.bind keptRange |> Result.bind (fun tE ->
        // ROUND 6, THE ANNOTATION SEAM: a literal-only expression takes
        // the checked width within its class (`let c: Float64 = 1.0 / 3.0`
        // computes in Float64), also as the element of an array position
        // it will fill (tryScalarFill below).
        let tE =
            match literalOnlyElem env.Shared.Subst tE with
            | Some le ->
                let sameClass (u: IRType) =
                    match IR.stripUnits (env.Shared.Subst.Resolve u) with
                    | IRTScalar et when litClassOf et = litClassOf le -> Some et
                    // An index-typed position is an Int64 (index-like).
                    | IRTNat _ | IRTIdxTagged _ when litClassOf le = 0 -> Some ETInt64
                    | _ -> None
                let target =
                    match IR.stripUnits (env.Shared.Subst.Resolve expected) with
                    | ArrayElem arr -> sameClass arr.ElemType
                    | u -> sameClass u
                (match target with
                 | Some et -> retypeLiteralOnly env.Shared.Subst et tE |> Option.defaultValue tE
                 | None -> tE)
            | None -> tE
        // A PROVIDER READ reaching a checking position is the one synthesis
        // whose shape unify is not allowed to judge but must (see
        // providerReadExtentClash). Ahead of unify so the specific
        // extent complaint wins over the generic mismatch it would
        // otherwise be flattened into -- and ahead of tryScalarFill, which
        // cannot apply to an array-typed read anyway.
        match providerReadExtentClash env expr tE.Type expected with
        | Some clash -> Error clash
        | None ->
        match unify env.Shared.Subst tE.Type expected with
        | Ok () ->
            // The ASCRIPTION half of the shared static-extent refinement
            // (`staticExtentClash`; the call judgment is the other half):
            // unify never compares extents, so `let x: Array<F like
            // Idx<5>> = a3` unified clean and emitted a copy of 5 out of a
            // 3-element buffer. This one site covers `let`, annotated
            // returns, block finals and match arms checked against an
            // expected type.
            (match staticExtentClash env.Shared.Subst expected tE.Type with
             | Some (d, e, a) ->
                 Error (ExtentAscribeMismatch ("this value, against its declared type", d + 1, e, a))
             | None when filteredIntoDense env.Shared.Subst false expected tE.Type ->
                 Error (TypeMismatchErr ("a filtered array holds only the cells its mask or its keys select, and this type declares a dense array, with a "
                                         + "cell for every index. Leave the type off, or name the filtered axis (`CompoundIdx<mask>`)"
                                         + (keptIndexClash env expected tE.Type |> Option.map (fun how -> $": {how}") |> Option.defaultValue "")))
             | None when (keptIndexClash env expected tE.Type).IsSome ->
                 Error (TypeMismatchErr $"this value is not over the index its type declares: {(keptIndexClash env expected tE.Type).Value}")
             | None ->
             // A `Nat<_>` value named an integer EnumIdx `R` (`let r: Nat<R> = n`)
             // is a plain integer, so a KEY: looked up, as at a call
             // (coerceIndexArgs). unify let the wildcard meet any tag.
             match keyedEnumType env expected, IR.stripUnits (env.Shared.Subst.Resolve tE.Type) with
             | Some (tag, keys), IRTIdxTagged (_, IRefAny) when (untaggedInt tE.Type).IsSome ->
                 Ok (enumKeyToPosition env tag keys expected tE)
             // ...and a value of R into `Nat<_>` (`(c : Nat<_>)`, the parameter
             // of a fused `>>@` stage) is the integer it stands for.
             | None, _ when (match IR.stripUnits (env.Shared.Subst.Resolve expected) with
                             | IRTIdxTagged (_, IRefAny) -> true
                             | _ -> false) -> Ok (observeEnumKeyTyped env tE)
             | _ when wildcardHidesKeys env expected tE.Type ->
                 Error (EnumKeyObserved
                         ("this annotation reads values of an EnumIdx as `Nat<_>` integers inside an array, a tuple or a "
                          + "function: each is a KEY, represented as its position. Annotate the EnumIdx type, or convert "
                          + "the values where they are read, `Int64(xs)`"))
             | _ -> Ok (compareStatedLengths env "the declared type has" expected tE))
        | Error _ when (intoWrittenScale env expected tE).IsSome ->
            (intoWrittenScale env expected tE).Value |> Result.bind (fun t ->
                unify env.Shared.Subst t.Type expected |> Result.map (fun () -> t))
        | Error e ->
            // AN INDEX VALUE INTO AN INTEGER ANNOTATION (G289): an index value
            // is an integer carrying its index type as a unit, and an
            // annotation may drop it as it drops a unit (`let x: Float64 = d`
            // over meters) -- `let p: Int64 = i + 1` / `-> Int64 = i` take the
            // integer, as the unannotated kernel parameter always did. The
            // result is a plain integer: a subscript of it is checked. An integer
            // EnumIdx value gives its written value, as at an integer parameter
            // (observeEnumKeyTyped). Never the other way (an integer into `Nat<I>` is the cast's
            // checked door).
            // Only the index type drops: the units must still agree exactly
            // (a meters position into `Int64<seconds>` stays refused).
            let sameUnits =
                IR.getUnits (env.Shared.Subst.Resolve expected) = IR.getUnits (env.Shared.Subst.Resolve tE.Type)
            let intoInteger =
                sameUnits &&
                match IR.stripUnits (env.Shared.Subst.Resolve expected), IR.stripUnits (env.Shared.Subst.Resolve tE.Type) with
                | IRTScalar ((ETInt32 | ETInt64 | ETNat32 | ETNat64) as want), IRTIdxTagged (inner, (IRefNamed _ | IRefAnon _)) ->
                    (match IR.stripUnits (env.Shared.Subst.Resolve inner) with
                     | IRTScalar have -> have = want
                     | _ -> false)
                | _ -> false
            if intoInteger then
                let value = observeEnumKeyTyped env tE
                Ok { value with Type = expected }
            else
            // Mechanism 2: a scalar in a concretely-shaped array position
            // broadcasts to a fill; otherwise the normal mismatch stands.
            match tryScalarFill env tE expected with
            | Some node -> Ok node
            // A component-rank clash is flattened to the generic mismatch
            // by the collapse below, which then renders as two type names
            // that differ only in a `SymIdx<k, ...>` the reader has no
            // reason to read as a rank. Keep unify's wording in that one
            // case; every other error keeps the plain TypeMismatch shape.
            | None ->
                match e with
                | IndexRankMismatch _ -> Error e
                // A written `T^0` met an array: its own sentence names the
                // declaration (note 5).
                | DeclaredScalarArray _ -> Error e
                // Re-resolve at REPORT time: the failed unify may still
                // have bound inner vars (e.g. the fresh scalar under a
                // bare-quantity ascription), and the entry-time `resolved`
                // predates them.
                | _ -> Error (TypeMismatch (env.Shared.Subst.Resolve expected, env.Shared.Subst.Resolve tE.Type)))

/// A value that took a scale nobody wrote (scaleChoice, decision G769) where `expected` writes another scale of its
/// unit: converted, an array cell by cell. None: no such value. (Where the scale was written, two scales of one unit meet
/// here as they always did.)
and intoWrittenScale (env: TypeEnv) (expected: IRType) (t: TypedExpr) : TypeResult<TypedExpr> option =
    match carriedUnits env expected, carriedUnits env t.Type with
    | Some dst, Some src when not dst.Open && not src.Open && dst.Nominal.IsNone && unitCompatible src dst && not (unitSameScale src dst)
                              && not (Blade.Constraints.inAdBody ()) && (scaleChoice env Map.empty Map.empty [] t).IsSome ->
        (match env.Shared.Subst.Resolve t.Type with
         | ArrayElem arr ->
             (match IR.stripUnits (env.Shared.Subst.Resolve arr.ElemType) with
              | IRTScalar (ETFloat32 | ETFloat64 | ETComplex64 | ETComplex128 as et) ->
                  // `cells * k`, `k` the number of `dst` in one `src`: the ordinary broadcast.
                  let factorElem = match et with ETComplex64 -> ETFloat32 | ETComplex128 -> ETFloat64 | _ -> et
                  let factor =
                      mkTyped (TExprLit (LitFloat (scaleToFloat (unitConversionFactor src dst))))
                              (IRTUnitAnnotated (IRTScalar factorElem, unitMul dst (unitPow src (-1))))
                  let sp = t.Span
                  let cells, k = env.Shared.Builder.FreshId (), env.Shared.Builder.FreshId ()
                  let inner =
                      env
                      |> bindVarFull "__cells" cells t.Type None ReadOnly (Some t)
                      |> bindVarFull "__scale" k factor.Type None ReadOnly (Some factor)
                  let times = mkExpr sp (ExprKind.ExprBinOp (Elementwise, OpMul, mkExpr sp (ExprKind.ExprVar "__cells"), mkExpr sp (ExprKind.ExprVar "__scale")))
                  Some (inferExpr inner times |> Result.map (fun product ->
                          let rec put (e: TypedExpr) =
                              match e.Kind with
                              | TExprVar (_, id, _) when id = cells -> t
                              | TExprVar (_, id, _) when id = k -> { factor with Span = sp }
                              | _ -> typedExprMapChildren put e
                          { put product with Span = sp }))
              | IRTScalar (ETInt32 | ETInt64 | ETNat32 | ETNat64) ->
                  Some (Error (UnitMagnitudeErr ($"these integer cells were computed in {ppUnitSig src}, and the type they are given writes {ppUnitSig dst}: an integer converts by a "
                                                 + $"whole number only, so the sum has to be made in the smaller unit. Write both units in the kernel: `lambda(x: Int64<a>) -> {{ let y: Int64<b> = ..; y }}`, a the unit of the cells and b that of the result")))
              | _ -> None)
         | _ -> Some (convertScaleTo env "a value under a written unit" dst t))
    | _ -> None

/// THE FUNCTIONS A CALL PASSES, each at the scales it is applied at (decision G769: one rule for a callable that is
/// called and one that is passed). A named function, or a lambda written in place, whose body makes one quantity of its
/// unannotated parameter and a value at another scale is passed as the lambda that calls it at the units the arrow of
/// its parameter writes, or that the callee applies it at: that body converts, and gives the result the unit the arrow
/// writes. One applied at two different scales is left, and refused (BL3006): it is one value.
and atPassedScales (env: TypeEnv) (tFunc: TypedExpr) (args: Expr list) (tArgs: TypedExpr list) : TypeResult<TypedExpr list> =
    let subst = env.Shared.Subst
    let passes = tArgs |> List.exists (fun a -> match subst.Resolve a.Type with FuncElem _ -> true | _ -> false)
    if Map.isEmpty env.Units || not passes || args.Length <> tArgs.Length || Blade.Constraints.inAdBody () || env.Shared.UnitCallsSettled then Ok tArgs
    else
    let unitsOfArrow (i: int) =
        match subst.Resolve tFunc.Type with
        | FuncElem (ps, _) ->
            (match List.tryItem i ps |> Option.map subst.Resolve with
             | Some (FuncElem (slots, r)) when slots |> List.exists (fun s -> (carriedUnits env s).IsSome) ->
                 Some (slots |> List.map (carriedUnits env), carriedUnits env r)
             | _ -> None)
        | _ -> None
    let held = tArgs |> List.map (functionsHeldBy env Map.empty)
    let one (i: int) = match held[i] with Some [ v ] -> Some v | _ -> None
    // What the callee's body applies its functions at, where no arrow says.
    let applied =
        lazy (
            let noted = ResizeArray<struct (TypedExpr * UnitTree list)>()
            let before = env.Shared.PassedScales
            env.Shared.PassedScales <- Some noted
            try calledUnits env Map.empty tFunc held (tArgs |> List.map (argumentTree env)) |> ignore
            finally env.Shared.PassedScales <- before
            List.ofSeq noted)
    let atScales (i: int) (a: Expr) (t: TypedExpr) : (UnitSig option list * UnitSig option) option =
        match one i, a.Kind, subst.Resolve t.Type with
        | Some v, (ExprKind.ExprVar _ | ExprKind.ExprLambda _), FuncElem (slots, _) ->
            let clashes (units: UnitSig option list) =
                units.Length = slots.Length
                && unitSchemeOf v.Scope v.Function |> Option.exists (fun scheme -> not (scaleClashes scheme (List.map UnitLeaf units)).IsEmpty)
            (match unitsOfArrow i with
             | Some (units, result) -> if clashes units then Some (units, result) else None
             | None ->
                 match applied.Value |> List.choose (fun (struct (f, units)) -> if sameFunction f v.Function then Some units else None) |> List.distinct
                       // (one that takes a tuple is left, and refused)
                       |> List.map (List.map (function UnitLeaf u -> Some u | UnitNode _ -> None)) |> List.filter (List.forall Option.isSome) |> List.map (List.map Option.get) with
                 | [ units ] when clashes units -> Some (units, None)
                 | _ -> None)
        | _ -> None
    // The types of the functions' parameters without their units: a named function is typed at a copy of its signature,
    // which the call decides, so they are read off a trial of it.
    let numbers =
        lazy (
            let rollback = trialRestorePoint env
            let given =
                match dispatchAppOrIndex env tFunc tArgs with
                | Ok { Kind = TExprApp (_, given) } when given.Length = tArgs.Length -> given
                | _ -> tArgs
            let found =
                given |> List.map (fun a ->
                    match subst.Resolve a.Type with
                    | FuncElem (slots, _) -> slots |> List.map (stripUnitsDeep subst)
                    | _ -> [])
            rollback ()
            found)
    let slotsOf (i: int) (t: TypedExpr) : IRType list =
        let arrow =
            match subst.Resolve tFunc.Type with
            | FuncElem (ps, _) -> (match List.tryItem i ps |> Option.map subst.Resolve with Some (FuncElem (slots, _)) -> slots | _ -> [])
            | _ -> []
        let known = List.forall (fun s -> Set.isEmpty (freeInferVars subst s))
        match subst.Resolve t.Type with
        | FuncElem (own, _) when known own -> own
        | _ when not arrow.IsEmpty && known arrow -> arrow
        | _ -> numbers.Value[i]
    // A lambda whose result is in another scale than the arrow writes for it, converted into that one.
    let resultInto (result: UnitSig option) (lambda: TypedExpr) : TypeResult<TypedExpr> =
        match lambda.Kind, result with
        | TExprLambda info, Some want ->
            (match kernelBodyUnits env Map.empty info.Body with
             | Ok (Some have) when not have.Open && unitCompatible want have && not (unitSameScale want have) ->
                 let bare = IR.stripUnits (subst.Resolve info.Body.Type)
                 convertScaleTo env "the result of a function given where an arrow writes its units" want { info.Body with Type = IRTUnitAnnotated (bare, have) }
                 |> Result.map (fun body ->
                     let ret = IRTUnitAnnotated (bare, want)
                     { lambda with
                         Kind = TExprLambda { info with Body = body; ReturnType = ret }
                         Type = mkFuncArrow (info.Params |> List.map _.Type) ret })
             | _ -> Ok lambda)
        | _ -> Ok lambda
    let passed (i: int) (a: Expr) (t: TypedExpr) (units: UnitSig option list) (result: UnitSig option) =
        match slotsOf i t with
        | slots when slots.Length = units.Length ->
            let seeds =
                List.map2 (fun (s: IRType) (u: UnitSig option) ->
                    match u, subst.Resolve s with
                    // (a number the call leaves open: that of the one argument in this unit; another is refused below)
                    | Some u, r when (IR.stripUnits r).IsIRTInfer ->
                        tArgs
                        |> List.filter (fun a -> match argumentUnit env a with Some v -> unitCompatible u v && unitSameScale u v | None -> false)
                        |> List.map (fun a -> subst.Resolve a.Type) |> List.distinct
                        |> function [ one ] -> Some one | _ -> None
                    | Some u, ArrayElem at -> Some (mkArrayLike { at with ElemType = IRTUnitAnnotated (IR.stripUnits (subst.Resolve at.ElemType), u) })
                    | Some u, r -> Some (IRTUnitAnnotated (IR.stripUnits r, u))
                    | None, _ -> None) slots units
            let typed =
                match a.Kind with
                | ExprKind.ExprLambda (parms, clause, body) -> inferLambdaSeeded env parms clause body seeds
                | _ ->
                    let uid = env.Shared.Builder.FreshId ()
                    let names = slots |> List.mapi (fun i _ -> $"__at{uid}_{i}")
                    let parms = names |> List.map (fun n -> { Name = n; Type = None; Default = None; NameSpan = noSpan } : LambdaParam)
                    let call = mkExpr a.Span (ExprKind.ExprApp (a, names |> List.map (fun n -> mkExpr a.Span (ExprKind.ExprVar n))))
                    inferLambdaSeeded env parms None call seeds
            typed |> Result.bind (resultInto result)
            |> Result.map (fun lambda -> { lambda with Span = t.Span })
        | _ -> Ok t
    List.zip args tArgs |> List.mapi (fun i (a, t) ->
        match atScales i a t with
        | Some (units, result) ->
            // (a body that refuses these units is judged as it was passed)
            let rollback = trialRestorePoint env
            (match passed i a t units result with
             | Ok lambda -> Ok lambda
             | Error _ -> rollback (); Ok t)
        // (a lambda written in place has the arrow's parameters already)
        | None ->
            match t.Kind, unitsOfArrow i with
            | TExprLambda info, Some (_, result) when (scaleChoice env Map.empty Map.empty [] info.Body).IsSome -> resultInto result t
            | _ -> Ok t)
    |> sequenceResults

/// The arguments of a call, each that took a scale nobody wrote converted into the unit its parameter writes.
and intoParameterScales (env: TypeEnv) (tFunc: TypedExpr) (tArgs: TypedExpr list) : TypeResult<TypedExpr list> =
    match env.Shared.Subst.Resolve tFunc.Type with
    | FuncElem (paramTys, _) when not (Map.isEmpty env.Units) && paramTys.Length >= tArgs.Length ->
        List.zip (List.truncate tArgs.Length paramTys) tArgs
        |> List.map (fun (p, a) -> intoWrittenScale env p a |> Option.defaultValue (Ok a)) |> sequenceResults
    | _ -> Ok tArgs

/// A cast TARGET that is a named integer index type `I` (formalism 3.10):
/// its tag and, when it has one, its static extent.
and internal indexCastTarget (env: TypeEnv) (annoTy: IRType) : (string * int64 option) option =
    match env.Shared.Subst.Resolve annoTy with
    | IRTIdxTagged (IRTScalar (ETInt32 | ETInt64), IRefNamed tag) ->
        let ext =
            match lookupTypeDef tag env with
            | Some (TDIIndexType (_, idx, _)) when idx.IxKind = IxKPlain && idx.Symmetry = SymNone ->
                Blade.IRPrint.tryEvalIntIR idx.Extent
            | _ -> None
        // An EnumIdx's int keys are raw keys, not positions -- not a cast target
        // this rule knows how to check.
        (match lookupTypeDef tag env with
         | Some (TDIEnumIdx _) -> None
         | _ -> Some (tag, ext))
    // G208 (3): an ANONYMOUS index ascription `(e : Idx<3>)` is the same cast
    // into an index space: a literal is range-checked at compile time, a
    // computed integer gets the checked conversion (an anonymous tag is never
    // proof, so it used to make `(5 : Idx<3>)` an unchecked position).
    // (A run-time extent keeps the old unification: G208 (2)'s class.)
    | IRTIdxTagged (IRTScalar (ETInt32 | ETInt64), IRefAnon (_, extE)) ->
        (match Blade.IRPrint.tryEvalIntIR extE with
         | Some n -> Some ($"Idx<{n}>", Some n)
         | None -> None)
    | _ -> None

/// `(e : I)` for a named integer index type I -- the cast into an index
/// space, and the ONE place a plain integer becomes an index value:
///   * a LITERAL is a known position: range-checked against I's static
///     extent at compile time (`(7 : Lat)` over Idx<3> is refused);
///   * an index value of I already unifies as before (no guard);
///   * a plain INTEGER value -- or a position, arithmetic on an index -- is
///     a CHECKED conversion: the value is bound once and guarded
///     `0 <= v < extent(I)` at run time (BL8006), in both lanes -- the guard
///     is an ordinary constraint check, so codegen and the interpreter need
///     nothing new. It needs I's extent at compile time; without one the
///     cast is refused rather than left unchecked;
///   * a still-OPEN operand (an unannotated kernel parameter) is NOT pinned
///     to I: it gets the checked conversion, and its final type is judged
///     after inference (Zonk elides the guard for a proven index of I; the
///     post-zonk sweep refuses a foreign index or a non-integer). Without a
///     static extent it still unifies (the old pin) -- no guard is possible.
/// An index value of a DIFFERENT named index type is refused
/// (IndexCastForeignTag, BL4003); a float is the mismatch it was.
and internal inferIndexCast (env: TypeEnv) (e: Expr) (annoTy: IRType) (tag: string) (ext: int64 option) : TypeResult<TypedExpr> =
    let litVal =
        match e.Kind with
        | ExprKind.ExprLit (LitInt v) -> Some v
        | AstNegIntLit v -> Some (-v)
        | _ -> None
    match litVal with
    | Some v when v < 0L -> Error (SubscriptOutOfRange (v, None, tag))
    | Some v when (match ext with Some n -> v >= n | None -> false) ->
        Error (SubscriptOutOfRange (v, ext, tag))
    | Some _ ->
        checkExpr env annoTy e |> Result.map (fun tE -> { tE with Type = annoTy })
    | None ->
    inferExpr env e |> Result.bind (fun tE ->
        let span = if e.Span.StartLine > 0 then e.Span else tE.Span
        match IR.stripUnits (env.Shared.Subst.Resolve tE.Type) with
        | IRTScalar (ETInt32 | ETInt64 | ETNat32 | ETNat64) ->
            match ext with
            | None ->
                Error (StaticValueErr $"a cast of a computed integer to the index type '{displayTagName tag}' is a checked conversion, and checking it needs '{displayTagName tag}'s extent at compile time, which is not known here. Iterate with range<{displayTagName tag}> to produce '{displayTagName tag}' values, or give '{displayTagName tag}' a static extent.")
            | Some n -> Ok (checkedIndexConversion env tE annoTy tag n span)
        // A position (arithmetic on an index value) typed by its operand is
        // an integer all the same.
        | IRTIdxTagged (IRTScalar (ETInt32 | ETInt64), IRefNamed src)
            when src <> tag && isIndexPositionExpr tE && ext.IsSome ->
            Ok (checkedIndexConversion env tE annoTy tag ext.Value span)
        | IRTIdxTagged (IRTScalar (ETInt32 | ETInt64), IRefNamed src)
            when src <> tag && not (src.StartsWith "__") ->
            Error (IndexCastForeignTag (tag, src))
        // An OPEN operand -- an unannotated kernel or function parameter, or
        // arithmetic on one -- is not yet known to be an integer, an index of
        // I, or something else. The cast must NOT decide it by unifying the
        // operand with Nat<I>: that pinned the parameter itself to I, so a
        // kernel `lambda(k) -> s((k : State))` fed by `range<Idx<91>>` (or
        // `0..91`) was refused at the RANGE ("expected Nat<State>, got
        // Int64") -- the very cast the BL4003 untagged-integer advice
        // recommends. A conversion constrains its result, never its operand:
        // emit the checked conversion now (the operand defaults to an
        // integer, as a subscript's does), and let the operand's FINAL type
        // decide after inference -- Zonk drops the guard when the operand
        // turns out to be a proven index of I already, and the post-zonk
        // subscript sweep (collectSubscriptErrors) refuses an index of a
        // different named type or a non-integer, exactly as this eager
        // judgment would have.
        | IRTInfer vid when ext.IsSome ->
            if (env.Shared.Subst.GetArityConstraint vid).IsNone then env.Shared.Subst.MarkIndexDefault vid
            Ok (checkedIndexConversion env tE annoTy tag ext.Value span)
        | _ ->
            match unify env.Shared.Subst tE.Type annoTy with
            | Ok () -> Ok { tE with Type = annoTy }
            | Error _ -> Error (TypeMismatch (env.Shared.Subst.Resolve annoTy, env.Shared.Subst.Resolve tE.Type)))

// ---- Shared helpers for both let paths (let-as-expression and top-level DeclLet) ----

/// Scan a lowered IRType for the `__error_ragged_no_prior` placeholder that
/// lowerTypeExpr plants when RaggedIdx appears as the FIRST index slot (no
/// prior index to drive the per-row lengths lookup, formalism 4.4). Lowering
/// can only produce a degenerate placeholder -- IT cannot Error -- so the
/// annotation consumers (let bindings, function signatures) call this and
/// surface the actual rejection. Without this check the placeholder would
/// sail through silently.
and irTypeHasRaggedNoPrior (t: IRType) : bool =
    match t with
    | ArrayElem at ->
        (at.IndexTypes |> List.exists (fun ix -> ix.IxKind = IxKErrorRaggedNoPrior))
        || irTypeHasRaggedNoPrior at.ElemType
    | IRTTuple ts -> ts |> List.exists irTypeHasRaggedNoPrior
    | FuncElem (ps, r) -> (ps |> List.exists irTypeHasRaggedNoPrior) || irTypeHasRaggedNoPrior r
    | _ -> false

/// Detect the Dist order sentinel (lowerTypeExpr's TyDist arm lowers a
/// non-static or < 1 order to IRTDist(-1, ...) because it has no error
/// channel). Same consumption-site pattern as irTypeHasRaggedNoPrior:
/// let bindings and function signatures call this and surface the rejection.
and irTypeHasBadDistOrder (t: IRType) : bool =
    match t with
    | IRTDist (n, elem, _) -> n < 1 || irTypeHasBadDistOrder elem
    | ArrayElem at -> irTypeHasBadDistOrder at.ElemType
    | IRTTuple ts -> ts |> List.exists irTypeHasBadDistOrder
    | FuncElem (ps, r) -> (ps |> List.exists irTypeHasBadDistOrder) || irTypeHasBadDistOrder r
    | _ -> false

/// Detect the `Base<_>` tag wildcard (IRefAny). Same consumption-site
/// pattern as irTypeHasRaggedNoPrior: lowerTypeExpr has no error channel, so
/// positions where a wildcard is ILLEGAL call this. A wildcard is only
/// meaningful where a value FLOWS IN and the callee declines to constrain
/// its tag (function/lambda parameters); everywhere else a type must
/// PRODUCE a tag, so a wildcard would silently erase the tag discipline
/// (rejected as BL4003). Deliberate asymmetry: a FuncElem's parameter slots
/// are NOT scanned (the legal position), only its result -- so
/// `f: (Nat<_>) -> Float64` stays legal.
and irTypeHasTagWildcard (t: IRType) : bool =
    match t with
    | IRTIdxTagged (_, IRefAny) -> true
    | IRTIdxTagged (inner, _) -> irTypeHasTagWildcard inner
    | IRTUnitAnnotated (inner, _) -> irTypeHasTagWildcard inner
    | ArrayElem at -> irTypeHasTagWildcard at.ElemType
    | IRTTuple ts -> ts |> List.exists irTypeHasTagWildcard
    | FuncElem (_, r) -> irTypeHasTagWildcard r
    | IRTComputation inner -> irTypeHasTagWildcard inner
    | _ -> false

/// Detect the IrrepsIdx bad-spec marker (lowerIndexType's TyIrrepsIdx arm
/// plants IxKErrorIrrepsBadSpec when the spec is non-static or malformed,
/// smuggling the failure detail in the marker's IRParam extent). Same
/// consumption-site pattern as the two checks above, but returns the detail
/// so the diagnostic can say WHAT was wrong with the spec.
and irTypeBadIrrepsDetail (t: IRType) : string option =
    let detailOf (ix: IRIndexType) =
        if ix.IxKind = IxKErrorIrrepsBadSpec then
            match ix.Extent with
            | IRParam (detail, _, _) -> Some detail
            | _ -> Some "invalid spec"
        else None
    match t with
    | ArrayElem at ->
        (at.IndexTypes |> List.tryPick detailOf)
        |> Option.orElseWith (fun () -> irTypeBadIrrepsDetail at.ElemType)
    | IRTTuple ts -> ts |> List.tryPick irTypeBadIrrepsDetail
    | FuncElem (ps, r) ->
        (ps |> List.tryPick irTypeBadIrrepsDetail)
        |> Option.orElseWith (fun () -> irTypeBadIrrepsDetail r)
    | _ -> None

/// The pg twin of `irTypeBadIrrepsDetail` (stage 5b-i): the PgIrrepsIdx
/// bad-spec marker, whose failure detail rides the same IRParam-extent
/// channel. A separate walker rather than a widened one so the two members'
/// consumption-site diagnostics stay separate -- an unknown point group and an
/// unknown (l, parity) triple want different follow-up sentences.
and irTypeBadPgIrrepsDetail (t: IRType) : string option =
    let detailOf (ix: IRIndexType) =
        if ix.IxKind = IxKErrorPgIrrepsBadSpec then
            match ix.Extent with
            | IRParam (detail, _, _) -> Some detail
            | _ -> Some "invalid spec"
        else None
    match t with
    | ArrayElem at ->
        (at.IndexTypes |> List.tryPick detailOf)
        |> Option.orElseWith (fun () -> irTypeBadPgIrrepsDetail at.ElemType)
    | IRTTuple ts -> ts |> List.tryPick irTypeBadPgIrrepsDetail
    | FuncElem (ps, r) ->
        (ps |> List.tryPick irTypeBadPgIrrepsDetail)
        |> Option.orElseWith (fun () -> irTypeBadPgIrrepsDetail r)
    | _ -> None

/// Detect a depth >= 2 OrbIdx (SymWreath) record anywhere in a type, returning
/// its rendered level list. Consumed at the let-binding annotation and the
/// function signature, the two places a user program can name an array type.
///
/// STILL REFUSED, deliberately, even though DEDUCTION produces storable
/// wreath classes -- the two are different powers. Deduction reaches a
/// wreath class only through the one shape that has a traversal nest (a comm
/// tie over every argument, `IRLoopStructure.deduceWreathTie`), and the value it produces
/// is written once and printed. An ANNOTATION names the class in the
/// abstract: it admits `let R: Array<F64 like OrbIdx<[(2,-),(2,+)],4>> = zero
/// |> compute`, a producer that does not exist, and makes the binding a
/// value a user will then subscript -- the mirrored read that is exactly
/// what is missing.
///
/// The seams further down (allocation, loop construction, the compact read
/// and print paths, providers) each refuse too, but as BACKSTOPS with no
/// diagnostic channel (`failwith`/AllocUnsupported). Both layers exist on
/// purpose: this one produces the message a user reads, and the backstops
/// make a future producer that synthesizes a SymWreath record internally a
/// loud failure instead of a wrong address.
///
/// Same walker shape as irTypeBadIrrepsDetail -- including scanning a
/// FuncElem's parameter slots: a higher-order parameter
/// `f: (Array<F64 like OrbIdx<[...], n>>) -> F64` still names storage that
/// would have to exist.
and irTypeWreathLevels (t: IRType) : string option =
    let levelsOf (ix: IRIndexType) =
        if ix.Symmetry = SymWreath then Some (ppOrbitLevels (orbitLevelsOf ix)) else None
    match t with
    | ArrayElem at ->
        (at.IndexTypes |> List.tryPick levelsOf)
        |> Option.orElseWith (fun () -> irTypeWreathLevels at.ElemType)
    | IRTTuple ts -> ts |> List.tryPick irTypeWreathLevels
    | FuncElem (ps, r) ->
        (ps |> List.tryPick irTypeWreathLevels)
        |> Option.orElseWith (fun () -> irTypeWreathLevels r)
    | IRTComputation inner -> irTypeWreathLevels inner
    | _ -> None

/// Detect a `TreeIdx<s>` slot anywhere in a type, returning its rendered class.
/// Consumed at the let-binding annotation, the function signature and the
/// `range<>` slot -- the three places a user program can name an array type
/// without going through an allocation the checker already refuses. P2
/// registers the TYPE and refuses every USE; P3-P5 replace these with the real
/// storage and read paths.
///
/// Same walker shape as irTypeWreathLevels, including scanning a FuncElem's
/// PARAMETER slots: a higher-order parameter `f: (Array<F64 like TreeIdx<s>>) -> F64`
/// still names storage that would have to exist.
and irTypeTreeShape (t: IRType) : string option =
    let shapeOf (ix: IRIndexType) =
        match ix with
        | TreeIdxLike rendered -> Some rendered
        | _ -> None
    match t with
    | ArrayElem at ->
        (at.IndexTypes |> List.tryPick shapeOf)
        |> Option.orElseWith (fun () -> irTypeTreeShape at.ElemType)
    | IRTTuple ts -> ts |> List.tryPick irTypeTreeShape
    | FuncElem (ps, r) ->
        (ps |> List.tryPick irTypeTreeShape)
        |> Option.orElseWith (fun () -> irTypeTreeShape r)
    | IRTComputation inner -> irTypeTreeShape inner
    | _ -> None

/// Detect the TreeIdx bad-shape marker (lowerIndexType's TyTreeIdx arm plants
/// IxKErrorTreeBadShape when the shape is non-static or malformed, smuggling the
/// failure detail in the marker's IRParam extent). The irTypeBadIrrepsDetail
/// pattern verbatim; returns the detail so the diagnostic can say WHAT was wrong.
and irTypeBadTreeDetail (t: IRType) : string option =
    let detailOf (ix: IRIndexType) =
        if ix.IxKind = IxKErrorTreeBadShape then
            match ix.Extent with
            | IRParam (detail, _, _) -> Some detail
            | _ -> Some "invalid shape"
        else None
    match t with
    | ArrayElem at ->
        (at.IndexTypes |> List.tryPick detailOf)
        |> Option.orElseWith (fun () -> irTypeBadTreeDetail at.ElemType)
    | IRTTuple ts -> ts |> List.tryPick irTypeBadTreeDetail
    | FuncElem (ps, r) ->
        (ps |> List.tryPick irTypeBadTreeDetail)
        |> Option.orElseWith (fun () -> irTypeBadTreeDetail r)
    | IRTComputation inner -> irTypeBadTreeDetail inner
    | _ -> None

/// Detect an unresolved QUALIFIED index-type path (`store.index.y`). Same
/// consumption-site pattern as the checks above, and self-marking: a path that
/// RESOLVES yields the registered record, so a dotted Tag can only be
/// lowerIndexType's fall-through for a name that was never registered. Without
/// this a typo'd or renamed dimension would silently become a free dependent
/// extent -- the annotation would look bound to the store while constraining
/// nothing.
///
/// PROVIDER TAGS ARE EXEMPT, and the exemption is load-bearing. A resolved
/// provider axis carries an IDENTITY tag,
/// `__icaxis|time@station_temps.icechunk:7d414d69...`, whose repo-label half
/// is a DIRECTORY NAME -- and `<name>.icechunk` is the conventional spelling,
/// so it contains a dot for entirely ordinary reasons. Without this clause the
/// heuristic read a perfectly resolved axis as an unresolved path and refused
/// `type T = ck.index.time` on every conventionally-named repo. (No fixture
/// repo is named with a dot, which is why the corpus never caught it.)
and irTypeUnknownAxisPath (t: IRType) : string option =
    let pathOf (ix: IRIndexType) =
        match ix.Tag with
        // The tree prefix is exempted for the same reason the irreps one is:
        // a parameterized tag's payload is not a provider axis path, and a tree
        // tag holding a dotted alias name would otherwise be misdiagnosed as an
        // unresolved store dimension.
        | Some tag when tag.Contains "."
                        // A module-qualified index type (D11, `Geo.Cell`)
                        // is a resolved identity, not a store path.
                        && not (Blade.Types.TypeOrigins.isQualified tag)
                        && not (tag.StartsWith irrepsTagPrefix)
                        && not (tag.StartsWith treeTagPrefix)
                        && not (isProviderAxisTag tag) -> Some tag
        | _ -> None
    match t with
    | ArrayElem at ->
        (at.IndexTypes |> List.tryPick pathOf)
        |> Option.orElseWith (fun () -> irTypeUnknownAxisPath at.ElemType)
    | IRTTuple ts -> ts |> List.tryPick irTypeUnknownAxisPath
    | FuncElem (ps, r) ->
        (ps |> List.tryPick irTypeUnknownAxisPath)
        |> Option.orElseWith (fun () -> irTypeUnknownAxisPath r)
    | _ -> None

/// Diagnostic for an unresolved `<store>.index.<dim>`, naming the dimensions
/// the store actually exposes (read back from the module the load site
/// recorded, so no file is re-opened).
and unknownAxisPathMessage (path: string) : string =
    let parts = path.Split('.')
    if parts.Length >= 3 && parts[1] = "index" then
        let storeName = parts[0]
        let dim = String.concat "." (parts |> Array.skip 2)
        let known =
            match Blade.ProviderRegistry.IdeStores.tryFind storeName with
            | Some pm -> pm.Types |> List.choose (function IRTDIndexType (n, _) -> Some n | _ -> None)
            | None -> []
        if known.IsEmpty then
            $"unknown index type '{path}': '{storeName}' is not a data-provider store binding in scope"
        else
            $"""the store '{storeName}' has no dimension '{dim}'. It exposes: {(known |> String.concat ", ")}"""
    else
        $"unknown qualified index type '{path}'"

/// Name the AGGREGATE a `min=`/`max=` bound was applied to, or None when the
/// base is a legitimate bound target. `Ast.TyBounded` is the bounded
/// PRIMITIVE node (formalism section 2.4); nothing lowers a bounded aggregate, and
/// the guards `Ast.boundedConjuncts` synthesizes compare the annotated value
/// ITSELF, which on an aggregate is nonsense (an undefined CodeGen sentinel
/// for arrays, a raw C++ type error for tuples). Classified on the LOWERED
/// form to resolve alias chains: `type Field = Array<Float64 like Y>` then
/// `x: Field<min=0.0, max=1.0>` builds `TyBounded (TyNamed ("Field", []), ..)`
/// -- the parser sees only a bare name, so array-ness is knowable only after
/// alias resolution (hence this lives here, not in `buildTypeApp`). Index
/// and unit tags are stripped first since they stay on the BASE node --
/// `Float64<velocity, min=0, max=1>` must keep working.
and internal boundedAggregateNoun (env: TypeEnv) (baseTy: TypeExpr) : string option =
    let rec strip (t: IRType) =
        match t with
        | Tagged inner | IRTComputation inner -> strip inner
        | _ -> t
    // ArrayElem / FuncElem are both views of IRTArrow, so the bare IRTArrow
    // arm below is only the mixed-slot residue (neither uniformly indexed nor
    // uniformly valued); it is still an aggregate.
    match strip (lowerTypeExpr env baseTy) with
    | ArrayElem _ -> Some "an array type"
    | FuncElem _ -> Some "a function type"
    | IRTArrow _ -> Some "an array type"
    | IRTTuple _ -> Some "a tuple type"
    | IRTDist _ -> Some "a Dist type"
    | IRTPoly _ -> Some "an arity-polymorphic array type"
    | IRTGroupKeys _ -> Some "a group-keys type"
    | IRTNamed n ->
        match lookupTypeDef n env with
        | Some (TDIStruct _) -> Some "a struct type"
        | Some (TDIVariant _) -> Some "a sum type"
        | _ -> None
    | _ -> None

/// The provider-access forms, for the shape gate below. All five spellings
/// (`alias.read` / `alias.stream` / `alias.read_window` / `alias.load_compound`
/// as applications, and the bare `|> read`) reach a checking position through
/// checkExprInner's default arm, and all five are typed from the STORE rather
/// than from their annotation. Returns the provider's registry name, for the
/// message; the bare form has no alias in hand and answers generically.
and internal providerReadFormName (env: TypeEnv) (expr: Expr) : string option =
    let isReadField (name: string) =
        name = "read" || name = "stream" || name = "read_window" || name = "load_compound"
    match expr.Kind with
    | ExprKind.ExprApp ({ Kind = ExprKind.ExprField ({ Kind = ExprKind.ExprVar alias }, fld) }, _)
            when isReadField fld ->
        providerAliasName env alias
    | ExprKind.ExprRead _ -> Some "provider"
    | _ -> None

/// THE PROVIDER-ASCRIPTION SHAPE GATE (BL3016).
///
/// `unify` deliberately does not compare extents (Unify.fs,
/// `indexPairIncompatible`: "Extents are NOT compared"). Extents are out of
/// type identity on purpose, and a blanket extent rule would refuse sound code
/// all over the language. That policy is not what this arm relaxes.
///
/// Extent agreement is instead enforced, seam by seam, wherever the two
/// extents can come from DIFFERENT places and disagreeing is an out-of-bounds
/// read rather than a naming quarrel: param vs argument (`ExtentArgMismatch`),
/// operand vs operand (`ZipExtentMismatch`), halo vs target
/// (`HaloExtentMismatch`), array literal vs annotation (`ArrayLitLength`).
/// This is the fourth member of that family, not an exception to unify's rule.
///
/// The seam it covers: at a provider read the STORE fixes the allocation
/// (codegen bakes the file's real shape into the buffer and the reader loop)
/// while the ANNOTATION fixes the type every later subscript compiles against,
/// and the read arm returns the operand's type unchanged, so nothing ever
/// reconciled them. Concretely, on a 3x2 CSV,
///     let bad: Array<Float64 like Idx<5>, Idx<9>> = t.vars.data |> c.read
///     let x = bad((4: Wrong), 8)
/// typechecked clean (in `check` and in the IDE), allocated 6 doubles, emitted
/// `bad[4][8]`, and segfaulted.
///
/// The array-literal precedent is the exact one: there too the value's shape
/// is fixed by something the annotation does not control, and there too the
/// answer is a dedicated check rather than a change to unify. A provider read
/// is the other such value; it just never got its check.
///
/// LITERAL-vs-literal only. A symbolic or parametric extent on either side is
/// left alone, the same convention the array-literal check uses ("dynamic /
/// parametric extent: no static check") -- which is also what keeps
/// `load_compound` (whose compacted extent is a runtime count) out of the way.
/// Equal SLOT COUNT only: a rank clash is unify's, and it reports it with both
/// full types in the message, which reads better than a per-slot complaint.
/// Index-type IDENTITY is likewise already unify's -- `indexPairIncompatible`
/// gates component rank, symmetry, wreath levels, and nominal tags (a named
/// `type R = Idx<3>` against the store's own axis tag is refused there today);
/// extent is the single axis of the shape it lets through.
and internal providerReadExtentClash (env: TypeEnv) (expr: Expr)
                                     (actual: IRType) (expected: IRType) : TypeError option =
    match providerReadFormName env expr with
    | None -> None
    | Some provider ->
        match env.Shared.Subst.Resolve actual, env.Shared.Subst.Resolve expected with
        | ArrayElem actualArr, ArrayElem expectedArr
                when actualArr.IndexTypes.Length = expectedArr.IndexTypes.Length ->
            let literalExtent (ix: IRIndexType) =
                match ix.Extent with
                | IRLit (IRLitInt n) -> Some n
                | _ -> None
            List.zip expectedArr.IndexTypes actualArr.IndexTypes
            |> List.indexed
            |> List.tryPick (fun (i, (annotIx, actualIx)) ->
                match literalExtent annotIx, literalExtent actualIx with
                | Some a, Some s when a <> s ->
                    Some (ProviderReadExtentMismatch (provider, i + 1, a, s))
                | _ -> None)
        | _ -> None

/// The consumption-site check: find a bound applied to an aggregate anywhere
/// in a surface annotation. Reads off the SURFACE TypeExpr, not the lowered
/// IRType -- bounds erase in `lowerTypeExpr` and never reach `IRType`.
/// Descends into aggregate COMPONENT positions (element types, tuple slots,
/// arrow slots) so `Array<Field<min=0.0> like Y>` is caught too; array INDEX
/// slots are left alone (a bound there is a BL4003 index-type question).
and internal boundedAggregateError (env: TypeEnv) (site: string) (ty: TypeExpr) : TypeError option =
    let rec go (t: TypeExpr) : string option =
        match t with
        | TyBounded (b, _, _) ->
            match boundedAggregateNoun env b with
            | Some noun -> Some noun
            | None -> go b
        | TyArray (elem, _) -> go elem
        | TyAbstractArray (elem, _, _) -> go elem
        | TyDist (_, elem, _) -> go elem
        | TyTuple ts -> ts |> List.tryPick go
        | TyFunc (args, ret) ->
            (args |> List.tryPick go) |> Option.orElseWith (fun () -> go ret)
        | TyConstrained (inner, _) -> go inner
        | _ -> None
    go ty |> Option.map (fun noun -> BoundsOnAggregate (site, noun, "the annotated value"))

// inferLetBinding (let-as-expression in function bodies and blocks) and
// checkDecl/DeclLet (top-level let declarations) share their annotation handling
// and PatVar binding logic. Extracting them here keeps the two paths in sync --
// letting them drift (one updated for bidirectional checking, the other not)
// would silently regress every top-level annotated let.
//
// The two paths still diverge afterward -- the expression-form recurses into a
// body, the top-level builds a TypedBinding record and surfaces destructured
// sub-vars to Lowering -- so we don't try to unify them entirely.

/// `let g = f` of a declared function f (or of another name for one), where the
/// program assigns `g` again: the lambda that calls f, and the types f's parameters have.
and assignedCallOf (env: TypeEnv) (binding: Binding) : (Expr * IRType list) option =
    match binding.Pattern.Kind, binding.Value.Kind with
    | PatternKind.PatVar name, (ExprKind.ExprVar _ | ExprKind.ExprField _) when env.Shared.AssignedNames.Contains name ->
        (match inferExpr env binding.Value with
         | Ok ({ Kind = TExprVar _ } as f)
                when calleeDeclId env f |> Option.exists (fun d -> env.Shared.DeclaredFuncIds.Contains d || env.Shared.FuncSigVarRange.ContainsKey d) ->
             (match env.Shared.Subst.Resolve f.Type with
              | FuncElem (paramTys, _) when not paramTys.IsEmpty && not (paramTys |> List.exists (fun t -> (env.Shared.Subst.Resolve t).IsIRTPoly)) ->
                  let at k = inheritSpan binding.Value k
                  let names = paramTys |> List.map (fun _ -> $"__a{env.Shared.Builder.FreshId()}")
                  let parms = names |> List.map (fun n -> { Name = n; Type = None; Default = None; NameSpan = noSpan } : LambdaParam)
                  Some (at (ExprKind.ExprLambda (parms, None, at (ExprKind.ExprApp (binding.Value, names |> List.map (fun n -> at (ExprKind.ExprVar n)))))), paramTys)
              | _ -> None)
         | _ -> None)
    | _ -> None

/// Resolve the value of a let binding: with annotation, drive the value via
/// bidirectional checking and store the annotation as the canonical type;
/// without, plain synthesis.
and inferLetBindingValue (env: TypeEnv) (binding: Binding) : TypeResult<TypedExpr> =
    // (`let g = reynolds(k)` binds the function, gap G1056.)
    match binding.Value.Kind with
    | ExprKind.ExprReynolds _ ->
        reynoldsFunction env binding.Value |> Result.bind (fun value -> inferLetBindingValue env { binding with Value = value })
    // A declared function bound to a name the program assigns again is a lambda
    // that calls it: a variable of its own, not the function by another name (G944).
    | _ ->
    match assignedCallOf env binding with
    | Some (call, paramTys) ->
        // The parameters of the lambda are f's: a type that f fixes is theirs from the start. Left
        // to the first call, `g(3)` over `f(j: Int64)` made j an Int32, the literal's default, and
        // the next function assigned to g was refused (gap G1451).
        inferLetBindingValue env { binding with Value = call } |> Result.bind (fun tCall ->
            match env.Shared.Subst.Resolve tCall.Type with
            | FuncElem (own, _) when own.Length = paramTys.Length ->
                List.zip own (paramTys |> List.map env.Shared.Subst.Resolve)
                |> List.filter (fun (_, given) -> (freeInferVars env.Shared.Subst given).IsEmpty)
                |> List.map (fun (own, given) -> unify env.Shared.Subst own given)
                |> sequenceResults
                |> Result.map (fun _ -> tCall)
            | _ -> Ok tCall)
    | None ->
    // A defaults-carrying LAMBDA bound to a simple name: record its surface
    // params so call sites can fill omitted trailing args (the same surface
    // desugar named functions use). All four let paths (expression-form,
    // block statement, top-level DeclLet, DeclStatic) funnel through here.
    // Keyed by the TYPED lambda's first parameter id (defaultsKeyOfVar): the
    // binding's own id is minted later, on each of those paths separately.
    // G275 (2): a lambda that IS the let's value is a lambda VALUE whose open
    // parameters a later call decides; the lambda judgment records them.
    (match binding.Value.Kind with
     | ExprKind.ExprLambda _ -> env.Shared.PendingLetLambda.Value <- true
     | _ -> ())
    let inferred =
        match inferLetBindingValueCore env binding with
        | Error _ as refused ->
            // `let b: Float64 = f(2.0)`: the literal takes the width its context
            // fixes (formalism 2.4), which for a generic `f` decides the instance.
            let sameClass (l: Literal) =
                match l, binding.Type with
                | LitFloat _, Some (TyFloat64 | TyFloat32 | TyNamed (("Float64" | "Float32"), []))
                | LitInt _, Some (TyInt64 | TyInt32 | TyNamed (("Int64" | "Int32"), [])) -> true
                | _ -> false
            (match binding.Type, binding.Value.Kind with
             | Some width, ExprKind.ExprApp (f, args)
                   when args |> List.exists (fun a -> match a.Kind with ExprKind.ExprLit l -> sameClass l | _ -> false) ->
                 let atWidth (a: Expr) =
                     match a.Kind with
                     | ExprKind.ExprLit l when sameClass l -> inheritSpan a (ExprKind.ExprTyped (a, width))
                     | _ -> a
                 (match inferLetBindingValueCore env { binding with Value = inheritSpan binding.Value (ExprKind.ExprApp (f, List.map atWidth args)) } with
                  | Ok _ as taken -> taken
                  | Error _ -> refused)
             | _ -> refused)
        | Ok value as taken ->
            // (G1054: a named function under a written arrow must have its units.)
            (match binding.Type, env.Shared.Subst.Resolve value.Type with
             | Some written, FuncElem _ -> arrowUnitsClash env (lowerTypeExpr env written) value |> Result.map (fun () -> value)
             | _ -> taken)
    env.Shared.PendingLetLambda.Value <- false
    inferred |> Result.map (fun tv ->
        // ROUND 6 (lead ruling): a COMPILER-SYNTHESIZED literal-only binding
        // -- an unannotated `__` binder, the internal-name marker every
        // elaborator (ppl, ml, math, spectra, sgs, rand, display, Grad*) uses
        // is WIDTH-FLEXIBLE: it is typed by a fresh literal variable that its
        // uses fix (within the class), and that defaults to the class's OLD
        // wide width when nothing does (Subst.MarkWideDefault, Zonk). A
        // user-written binding keeps the ordinary default.
        let tv =
            match binding.Pattern.Kind, binding.Type, literalOnlyElem env.Shared.Subst tv with
            | PatVar name, None, Some le when name.StartsWith "__" && litClassOf le <= 1 ->
                (match env.Shared.Subst.FreshLiteral le with
                 | IRTInfer v as var ->
                     env.Shared.Subst.MarkWideDefault v
                     typeLiteralOnlyAs var tv
                 | _ -> tv)
            | _ -> tv
        (match binding.Pattern.Kind, binding.Value.Kind, tv.Kind with
         | PatVar _, ExprKind.ExprLambda (parms, _, _), TExprLambda li
                when parms |> List.exists (_.Default.IsSome) && not li.Params.IsEmpty ->
             let key = li.Params.Head.VarId
             env.Shared.FuncDefaults[key] <- (parms |> List.map (fun p -> (p.Name, p.Type, p.Default)))
             // Same identity record checkFunctionDecl keeps for a named function
             // (SharedTables.FuncDefaultCaptures): the splice compares against it.
             env.Shared.FuncDefaultCaptures[key] <-
                 defaultCaptureIdentities env (parms |> List.map (fun p -> (p.Name, p.Default)))
         | _ -> ())
        tv)

and inferLetBindingValueCore (env: TypeEnv) (binding: Binding) : TypeResult<TypedExpr> =
    // REDUCTION JOIN, Form 2: an array literal bound to a name is a candidate
    // LEG LIST for `reduce(name, (<&!>))`. Recorded unconditionally and read
    // by nothing else, so a literal nobody joins keeps its ordinary eager
    // array meaning -- this only preserves the SURFACE elements, which the
    // typed literal (k independent scalar folds) has already dissolved.
    (match binding.Pattern.Kind, binding.Value.Kind with
     | PatVar name, ExprKind.ExprArrayLit elems when not elems.IsEmpty ->
         env.Shared.JoinLegLists[name] <- elems
     | _ -> ())
    // A let binding is a value-forming boundary. A wildcard `_` is a hole, not a
    // value: it is only meaningful as a compound-index coordinate (consumed by
    // dispatchAppOrIndex before it reaches here). If one survives into the bound
    // value, it has escaped and is an error -- reject cleanly at typecheck rather
    // than let it reach lowering.
    let rejectEscapedWildcard (tv: TypedExpr) : TypeResult<TypedExpr> =
        if exprContainsWildcard tv then
            Error (WildcardErr
                "wildcard `_` is not a value: it can only appear as a compound-index coordinate (e.g. B((a, _, c))), not bound in a let. A tuple carrying a hole like (a, _, c) has no meaning on its own.")
        else Ok tv
    // (An aliased grouping -- `let gk2 = gk` -- is the BL3017 sweep's job:
    // groupKeysLetRhs blesses a let RHS only when it IS the group_keys call.)
    match binding.Type with
    | Some annot ->
        let annotTy = lowerTypeExpr env annot
        // Remember which slots the annotation names as `Chunked` aliases, so
        // `segments(name)` can read the array's own tiling (structural/07).
        (match binding.Pattern.Kind, annot with
         | PatVar name, TyArray (_, its) ->
             let aliases =
                 its |> List.map (fun t ->
                     match t with
                     | TyNamed (n, []) -> segmentationOf env n |> Option.map fst
                     | _ -> None)
             if aliases |> List.exists Option.isSome then env.Shared.SlotAliases[name] <- aliases
         | _ -> ())
        // Recursive array definition (`let rec q: T = match q with ...`).
        // Route to the dedicated desugar BEFORE the generic annotated-value
        // machinery: the structured arms become the internal sequential
        // scheme (mut buffer + for-in over the leading axis) and ordinary
        // inference runs on the result -- the recursion is the semantics,
        // the loop is the compilation.
        match binding.Value.Kind with
        | ExprKind.ExprRecArray def ->
            inferRecArray env annot annotTy def binding.Value.Span
        | _ ->
        // A quantity name inside a COMPOUND unit annotation is terminal
        // (BL3011) -- surface-checked, since lowering degrades rather than
        // errors (annotTy above already lowered to the bare base).
        match unitAnnoError env annot with
        | Some err -> Error err
        | None ->
        // An array LITERAL annotated with an OPAQUE RaggedIdx (`RaggedIdx<_>`)
        // as its leading slot has no outer axis either (gap G190 (a), lead
        // decision 2026-11-09): the opaque form exists for a row PEELED from a
        // ragged parent (a kernel parameter, `let r: .. = rag(0)`), and a
        // literal is no peeled row. The interpreter read `[2.0]` as a plain
        // rank-1 array while the C++ lane refused it in codegen (BL7004) --
        // refused here, in every lane, like the named first-slot RaggedIdx.
        let opaqueRaggedLiteral =
            match env.Shared.Subst.Resolve annotTy, binding.Value.Kind with
            | ArrayElem at, ExprKind.ExprArrayLit _ ->
                (match at.IndexTypes with
                 | ix :: _ -> ix.IxKind = IxKRaggedOpaque
                 | [] -> false)
            | _ -> false
        if irTypeHasRaggedNoPrior annotTy || opaqueRaggedLiteral then
            Error (IndexTypeErr "RaggedIdx requires at least one prior index in the array's index list: the ragged extent is a per-row function of the OUTER iteration position (formalism 4.4), so there is nothing for a leading RaggedIdx to vary over. Add an outer index, e.g. Array<T like Idx<n>, RaggedIdx<lens>>.")
        elif irTypeHasBadDistOrder annotTy then
            Error (StaticValueErr "Dist order must be a compile-time integer >= 1 (a literal, `let static`, or static-function call): Dist<order, Elem like I1, ..., Ik>")
        elif irTypeHasTagWildcard annotTy then
            Error (TagWildcardNotParam
                       (match binding.Pattern.Kind with
                        | PatVar n -> $"let binding '{n}'"
                        | _ -> "let binding annotation"))
        else
        let badIrreps = irTypeBadIrrepsDetail annotTy
        if badIrreps.IsSome then
            Error (IrrepsIdxSpec badIrreps.Value)
        else
        let badPgIrreps = irTypeBadPgIrrepsDetail annotTy
        if badPgIrreps.IsSome then
            Error (PgIrrepsIdxSpec badPgIrreps.Value)
        else
        // A bad SHAPE reports BEFORE the use refusal below: a user who mistyped
        // the degree sequence should hear about the sequence, not about P3.
        let badTree = irTypeBadTreeDetail annotTy
        if badTree.IsSome then
            Error (TreeIdxShape badTree.Value)
        else
        let badAxis = irTypeUnknownAxisPath annotTy
        if badAxis.IsSome then
            Error (UnknownAxisPathErr (unknownAxisPathMessage badAxis.Value))
        else
        let wreath = irTypeWreathLevels annotTy
        if wreath.IsSome then
            Error (OrbitStorageUnsupported
                       (wreath.Value,
                        (match binding.Pattern.Kind with
                         | PatVar n -> $"let binding '{n}'"
                         | _ -> "let binding annotation")))
        else
        // NO tree door here, deliberately -- this WAS the P2 allocation door and
        // P3 is precisely its removal. A tree-annotated `let` is the
        // construction form: the value is a flat literal holding the leaves in
        // preorder, it checks through the generic annotated-literal arm below
        // (rank 1, SymNone, so neither the compact nor the wreath arm claims
        // it), and the result carries the ANNOTATION's array type, so the tree
        // slot survives while storage, allocation and teardown stay the
        // ordinary dense path. Only the TYPE carries treeness. The bad-SHAPE
        // door above still runs first, and the function-signature door still
        // refuses a tree across a call boundary.
        let badBound =
            boundedAggregateError env
                (match binding.Pattern.Kind with
                 | PatVar n -> $"let binding '{n}'"
                 | _ -> "this let binding")
                annot
        if badBound.IsSome then
            Error badBound.Value
        else
        // Nested-function desugar (parseNestedFunction): `function f(x) -> T
        // = body` becomes a let of a lambda whose binding annotation is the
        // declared RETURN type -- there is no surface TypeExpr spelling for
        // "function of unannotated params". Read it accordingly: infer the
        // lambda, then unify its return type with the annotation (a genuine
        // function-type annotation on a lambda still checks structurally
        // below).
        match binding.Value.Kind with
        | ExprKind.ExprLambda (parms, whereClause, body) when (match annotTy with FuncElem _ -> false | _ -> true) ->
            // The return annotation is lowered in the lambda's own type-var
            // scope (inferLambdaFull), exactly as checkFunctionDecl lowers a
            // top-level function's: `-> T` names the parameters' `T`.
            let lam = binding.Value
            if lam.Span.StartLine > 0 then setCurrentExprSpan lam.Span
            inferLambdaFull env parms whereClause body [] (Some annot)
            |> Result.map (fun te ->
                if te.Span.StartLine = 0 && lam.Span.StartLine > 0 then { te with Span = lam.Span } else te)
            |> Result.bind rejectEscapedWildcard
        // Monadic zero at an array annotation: `let A: Array<Float64 like Y,
        // X> = zero [|> compute]` -- zero is the additive-identity CONCEPT
        // and the annotation supplies its shape. TExprZero's lowering only
        // knows scalar shapes, so an array-typed zero is rewritten here (the
        // one place the annotation is in hand) to the explicit spelling
        //     for () in range<I1, ..., In> <@> lambda(...) -> <elem zero> |> compute
        // and re-driven through ordinary inference, riding the existing
        // former pipeline. Each range slot is the annotation slot's nominal
        // tag (IxKPlain only) or its literal static extent when untagged.
        | ExprKind.ExprZero | ExprKind.ExprCompute { Kind = ExprKind.ExprZero }
                when (match annotTy with ArrayElem _ -> true | _ -> false) ->
            let arrTy = match annotTy with ArrayElem a -> a | _ -> Blade.Failure.unreachable "type checker" "a zero annotation its guard excluded"
            let sp = binding.Value.Span
            // The zero is spelled at the element's WIDTH (a same-class cast of a
            // literal is that literal at the cast's width, round 6), so it
            // never takes the literal default.
            let atWidth (et: ElemType) (e: Expr) =
                match typeExprOfElem et with
                | Some te -> mkExpr sp (ExprKind.ExprTyped (e, te))
                | None -> e
            let elemZero =
                match arrTy.ElemType with
                | AnyPrimElem (ETInt32 | ETInt64 | ETNat32 | ETNat64 as et) -> Some (atWidth et (mkExpr sp (ExprKind.ExprLit (LitInt 0L))))
                | AnyPrimElem ETBool -> Some (mkExpr sp (ExprKind.ExprLit (LitBool false)))
                | AnyPrimElem (ETFloat32 | ETFloat64 as et) -> Some (atWidth et (mkExpr sp (ExprKind.ExprLit (LitFloat 0.0))))
                | AnyPrimElem (ETComplex64 | ETComplex128 as et) ->
                    let z () = mkExpr sp (ExprKind.ExprLit (LitFloat 0.0))
                    Some (atWidth et (mkExpr sp (ExprKind.ExprApp (mkExpr sp (ExprKind.ExprVar "complex"), [z (); z ()]))))
                | _ -> None
            let slotSurface (idx: IRIndexType) : TypeExpr option =
                if idx.Rank <> 1 || idx.IxKind <> IxKPlain then None else
                match idx.Tag with
                | Some tag when not (tag.StartsWith "__") -> Some (TyNamed (tag, []))
                // A `__` tag (a kind sentinel, a product frame's flat position
                // axis) is no name a range<> slot can resolve: use the extent.
                | _ ->
                    match idx.Extent with
                    | IRLit (IRLitInt n) -> Some (TyIdx (mkExpr sp (ExprKind.ExprLit (LitInt n))))
                    | _ -> None
            let slots = arrTy.IndexTypes |> List.map slotSurface
            // An array of a COMPOSITE element (a struct, String, tuple) has no
            // fill-former spelling -- the former's kernel would have to return
            // the composite -- so it is the explicit nested literal
            // `[[zero, ...], ...]` of the annotation's static shape, each cell
            // a `zero` the annotation types at the element; lowering and
            // IRMono.resolveTypedZerosModule give each its value
            // (IR.zeroValueOf), the way a struct array literal is written by
            // hand (structs/006).
            let staticExtents =
                arrTy.IndexTypes |> List.map (fun idx ->
                    match idx.Extent with
                    | IRLit (IRLitInt n) when idx.Rank = 1 && idx.IxKind = IxKPlain && n >= 0L -> Some n
                    | _ -> None)
            let compositeLiteral =
                if elemZero.IsSome || arrTy.IndexTypes.IsEmpty || not (staticExtents |> List.forall Option.isSome) then None
                else
                    let ns = staticExtents |> List.map Option.get
                    if ns |> List.fold (fun acc n -> if acc > IR.zeroArrayCellCap then acc else acc * n) 1L > IR.zeroArrayCellCap then None
                    else
                        let rec nest (ns: int64 list) =
                            match ns with
                            | [] -> mkExpr sp ExprKind.ExprZero
                            | n :: rest -> mkExpr sp (ExprKind.ExprArrayLit (List.init (int n) (fun _ -> nest rest)))
                        Some (nest ns)
            match compositeLiteral with
            | Some lit -> checkExpr env annotTy lit |> Result.bind (fun tv -> rejectEscapedWildcard { tv with Type = annotTy })
            | None ->
            (match elemZero, (if slots |> List.forall Option.isSome then Some (List.map Option.get slots) else None) with
             | Some zBody, Some idxTys ->
                 let params_ : LambdaParam list =
                     idxTys |> List.mapi (fun i _ -> { Name = $"__zero_i{i}"; Type = None; Default = None; NameSpan = noSpan })
                 let former = mkExpr sp (ExprKind.ExprFor (ForArrays ([], Some (mkExpr sp (ExprKind.ExprRange idxTys))), [], None))
                 let lam = mkExpr sp (ExprKind.ExprLambda (params_, None, zBody))
                 let synth = mkExpr sp (ExprKind.ExprCompute (mkExpr sp (ExprKind.ExprBinOp (Elementwise, OpApply, former, lam))))
                 checkExpr env annotTy synth |> Result.bind (fun tv ->
                     rejectEscapedWildcard { tv with Type = annotTy })
             | _ ->
                 Error (BuiltinArgErr "zero at this array annotation cannot be materialized: every axis must be a plain rank-1 index with a nominal name or a static extent, and the element type must be numeric, bool, or complex (a struct, String or tuple element needs a static shape of at most 65536 cells). Spell the fill explicitly (`for () in range<...> <@> lambda(...) -> <zero literal> |> compute`) for packed, ragged, or non-static shapes."))
        | _ ->
        // THE ascription conversion seam, and the one that makes an
        // annotation choose the magnitude: `let c: Float64<hour> = <days>`.
        //
        // Bidirectional checking bottoms out at `unify`, a pure relation over
        // types with no expression in hand, so it cannot bridge a magnitude
        // itself -- it can only accept or reject. So when the annotation
        // names a NON-UNITY magnitude, check the value against the annotation
        // with its unit stripped (bare `Float64`), which leaves every other
        // type-directed rule -- literal retyping, widening, array shape --
        // working exactly as before, then convert the synthesized magnitude
        // into the one that was asked for.
        //
        // Gated to a STRUCTURAL unit on a plain SCALAR, which is the only
        // shape a magnitude can attach to. That deliberately excludes the
        // two annotation kinds whose meaning comes from reaching
        // checkExprInner still wearing their unit: a QUANTITY (nominal names
        // are terminal and never scaled) and a `Nat<...>` (whose literal arm
        // is keyed on the annotated form). The relaxation cannot be gated on
        // the ANNOTATION's scale alone -- `let d: Float64<second> = <days>`
        // has a unity annotation and a scaled value.
        let scaledAnnot =
            match annotTy with
            | IRTUnitAnnotated (IRTScalar _, u) when u.Nominal.IsNone -> Some u
            | _ -> None
        let checkedValue =
            match scaledAnnot with
            | None -> checkUnderDeclaredLayout env annotTy binding.Value
            | Some dst ->
                // UnitTarget lets an additive RHS convert its operands
                // straight into `dst`; convertScaleTo then finds nothing left
                // to do. It stays a fallback, not a replacement: an RHS that
                // is not an additive binop (a bare variable, a call) still
                // gets its single conversion here.
                checkIntoUnit env (IR.stripUnits annotTy) dst binding.Value
        checkedValue |> Result.bind (fun tv ->
            // G190 (a), the ASCRIPTION boundary (Codex design review of C3):
            // `let r: Array<T like RaggedIdx<_>> = d` over a DENSE `d` would
            // hide the dense provenance from the call-boundary refusal (Zonk,
            // TExprApp) behind the annotation installed just below. The opaque
            // form is the type of a row PEELED from a ragged parent; a value
            // that is not a ragged row cannot take it. An array literal is
            // left to the literal refusal (Zonk, TExprArrayLit).
            // (tuple components too: Codex diff review round 2)
            let rec hides (a: IRType) (v: IRType) =
                match IR.stripUnits (env.Shared.Subst.Resolve a), IR.stripUnits (env.Shared.Subst.Resolve v) with
                | ArrayElem aa, ArrayElem va ->
                    (match aa.IndexTypes, va.IndexTypes with
                     | ax :: _, vx :: _ -> ax.IxKind = IxKRaggedOpaque && not (isRaggedRowKind vx.IxKind)
                     | _ -> false)
                | IRTTuple ats, IRTTuple vts when ats.Length = vts.Length -> List.exists2 hides ats vts
                | _ -> false
            // R7, the same boundary for a GROUPED value: the annotation below
            // would replace its grouped slots (IxKGroupOuter / IxKGroupMember)
            // with plain ones, and every later consumer then read the row-
            // pointer table as a dense array -- a wrong value (BL8003 on a
            // non-empty group) or BL9002. A grouped value keeps its type.
            let rec groupedIn (fuel: int) (t: IRType) =
                fuel > 0 &&
                match IR.stripUnits (env.Shared.Subst.Resolve t) with
                | ArrayElem at ->
                    at.IndexTypes |> List.exists (fun ix -> ix.IxKind = IxKGroupMember)
                    || groupedIn (fuel - 1) at.ElemType
                | IRTTuple ts -> ts |> List.exists (groupedIn (fuel - 1))
                | _ -> false
            if groupedIn 64 tv.Type && not (groupedIn 64 annotTy) then
                setCurrentExprSpan binding.Value.Span
                let shown = match binding.Pattern.Kind with PatternKind.PatVar n -> n | _ -> "_"
                Error (GroupedValueEscapes $"the binding '{shown}', annotated with a plain array type,")
            else
            match hides annotTy tv.Type, binding.Value.Kind with
            | true, kind when not kind.IsExprArrayLit ->
                Error (EnumKeyObserved "a dense array bound to an opaque `RaggedIdx<_>` annotation: that form is the type of a row PEELED from a ragged parent, and a dense array has no ragged parent to stand for (formalism 4.4). Bind a row of a ragged array (`R(0)` for `R: Array<T like Idx<n>, RaggedIdx<lens>>`), or annotate the binding dense (`Array<T like Idx<k>>`).")
            | _ ->
            // Prefer the annotation as the canonical type -- it can be more
            // specific than what the value synthesized to.
            rejectEscapedWildcard { tv with Type = annotTy })
    | None -> inferCallee env binding.Value |> Result.bind rejectEscapedWildcard

/// THE DECLARED-LAYOUT RULE (docs/plans/plan-identity-transpose-compute.md
/// 2.3, LANGUAGE CHANGE; formalism 8.3 "Declared signatures and
/// ascriptions"): an explicit DENSE array type -- a `let` ascription, or a
/// declared return type for its body -- fixes the layout AND the elaboration of
/// the value it annotates. When the ordinary elaboration does not meet it
/// (`method_for(A, A) <@> comm-kernel`, `gram(A, A)`, a sharing-specialized
/// call, each packed), the value is checked again with every operand identity
/// at its own level fresh (TypeEnv.DenseAscription; cleared inside nested
/// callable bodies): no identity group forms and no call is sharing-
/// specialized, so it is elaborated dense, as declared (it was BL3001). A value
/// the ordinary check accepts is untouched. The discarded attempt's side
/// channels -- warnings, the warning log, pin suggestions, deduced facts, the
/// editor's deductions, the spans -- are restored before the re-check, and a
/// re-check that fails restores the first attempt's and reports ITS refusal.
/// A restore point for the WARNING side channels (both warning logs, pin
/// suggestions, deduced facts, IDE deductions): call the returned function to
/// drop everything appended since. The module ring's replay sweep re-checks
/// its recursion's step; what that re-check reports, x's own check already did.
and warningChannelsRestorePoint (env: TypeEnv) : unit -> unit =
    let ws = List.ofSeq env.Shared.Warnings
    let log = Blade.TypeEnv.WarningLog.get ()
    let pins = Blade.TypeCheckIde.PinSuggestions.get ()
    let facts = Blade.TypeEnv.DeducedFacts.get ()
    let pairs, packs, kernels = IdeDeductions.pairs.Value, IdeDeductions.packs.Value, IdeDeductions.kernels.Value
    fun () ->
        env.Shared.Warnings.Clear()
        env.Shared.Warnings.AddRange(ws)
        Blade.TypeEnv.WarningLog.reset ()
        for d in log do Blade.TypeEnv.WarningLog.add d
        Blade.TypeCheckIde.PinSuggestions.reset ()
        for (m, sp) in pins do Blade.TypeCheckIde.PinSuggestions.add m sp
        Blade.TypeEnv.DeducedFacts.reset ()
        for (f, sp) in facts do Blade.TypeEnv.DeducedFacts.add f sp
        IdeDeductions.pairs.Value <- pairs
        IdeDeductions.packs.Value <- packs
        IdeDeductions.kernels.Value <- kernels

/// A TRIAL check whose every trace is rolled back (checkUnderDeclaredLayout's
/// discipline: side channels, plan records, the substitution, instances and
/// pending applications): does `expr` check in `env`?
and trialChecks (env: TypeEnv) (expr: Expr) : bool =
    let rollback = trialRestorePoint env
    // TAILCALLS-OFF: the stack guard's BL7006 is not a "does not check" answer; it passes through.
    let ok = try inferExpr env expr |> Result.isOk with ex when not (StackGuard.isTooDeep ex) -> false
    rollback ()
    ok

/// The restore point `trialChecks` rolls back to, on its own: call the returned
/// function to undo every trace of the checking done since (side channels, plan
/// records, the substitution, instances, pending applications, the span cells).
and trialRestorePoint (env: TypeEnv) : unit -> unit =
    let restoreWarnings = warningChannelsRestorePoint env
    let spans0 = saveSpanCells ()
    let pending0 = env.Shared.PendingArrowApps.Count
    let obligations0 = env.CurrentGenericObligations |> Option.map _.Count
    let decisions0 = Blade.Effects.Decisions.mark ()
    let undoIdentities = env.Shared.RestoreIdentities()
    let subst0 = env.Shared.Subst.Snapshot()
    let arrowKeys0 = System.Collections.Generic.HashSet<string>(env.Shared.ArrowVariants.Keys)
    let shareKeys0 = System.Collections.Generic.HashSet<string>(env.Shared.SharingVariants.Keys)
    let variantDecls0 = env.Shared.ArrowVariantDecls.Count
    let nestedKeys0 = System.Collections.Generic.HashSet<IRId>(env.Shared.NestedArrayVariants.Keys)
    // Every other table a check appends to: id- or node-keyed entries the
    // trial minted are removed; the string-keyed ones are restored whole.
    let keysOf (d: System.Collections.Generic.Dictionary<'k, 'v>) = System.Collections.Generic.HashSet<'k>(d.Keys)
    let trimDict (d: System.Collections.Generic.Dictionary<'k, 'v>) (k0: System.Collections.Generic.HashSet<'k>) =
        for k in List.ofSeq d.Keys do
            if not (k0.Contains k) then d.Remove k |> ignore
    let trimSet (s: System.Collections.Generic.HashSet<'k>) (k0: System.Collections.Generic.HashSet<'k>) =
        for k in List.ofSeq s do
            if not (k0.Contains k) then s.Remove k |> ignore
    let declared0 = System.Collections.Generic.HashSet<IRId>(env.Shared.DeclaredFuncIds)
    let effects0 = keysOf env.Shared.FuncEffects
    let witness0 = keysOf env.Shared.FuncWitnessBodies
    let rows0 = keysOf env.Shared.FuncRowBodies
    let packBodies0 = keysOf env.Shared.FuncPackBodies
    let retargets0 = keysOf env.Shared.ArrowRetargets
    let openArgs0 = System.Collections.Generic.HashSet<TypedExpr>(env.Shared.OpenCallArgs, HashIdentity.Reference)
    let openRanks0 = env.Shared.OpenRankArgs.Count
    let uses0 = env.Shared.GenericValueUses.Count
    let parallel0 = keysOf env.Shared.FuncParallel
    let paramNames0 = keysOf env.Shared.FuncParamNames
    let foldBuiltin0 = keysOf env.Shared.FuncFoldBuiltin
    let mutualRet0 = List.ofSeq env.Shared.MutualReturnFuncs
    let joinLegs0 = List.ofSeq env.Shared.JoinLegLists
    fun () ->
        trimSet env.Shared.DeclaredFuncIds declared0
        trimDict env.Shared.FuncEffects effects0
        trimDict env.Shared.FuncWitnessBodies witness0
        trimDict env.Shared.FuncRowBodies rows0
        trimDict env.Shared.FuncPackBodies packBodies0
        trimDict env.Shared.ArrowRetargets retargets0
        env.Shared.GenericValueUses.RemoveRange(uses0, env.Shared.GenericValueUses.Count - uses0)
        for a in List.ofSeq env.Shared.OpenCallArgs do
            if not (openArgs0.Contains a) then env.Shared.OpenCallArgs.Remove a |> ignore
        env.Shared.OpenRankArgs.RemoveRange (openRanks0, env.Shared.OpenRankArgs.Count - openRanks0)
        trimDict env.Shared.FuncParallel parallel0
        trimDict env.Shared.FuncParamNames paramNames0
        trimDict env.Shared.FuncFoldBuiltin foldBuiltin0
        env.Shared.MutualReturnFuncs.Clear()
        for kv in mutualRet0 do env.Shared.MutualReturnFuncs[kv.Key] <- kv.Value
        env.Shared.JoinLegLists.Clear()
        for kv in joinLegs0 do env.Shared.JoinLegLists[kv.Key] <- kv.Value
        restoreWarnings ()
        restoreSpanCells spans0
        undoIdentities ()
        Blade.Effects.Decisions.rollback decisions0
        env.Shared.Subst.Restore subst0
        for k in List.ofSeq env.Shared.ArrowVariants.Keys do
            if not (arrowKeys0.Contains k) then env.Shared.ArrowVariants.Remove k |> ignore
        for k in List.ofSeq env.Shared.SharingVariants.Keys do
            if not (shareKeys0.Contains k) then env.Shared.SharingVariants.Remove k |> ignore
        for k in List.ofSeq env.Shared.NestedArrayVariants.Keys do
            if not (nestedKeys0.Contains k) then env.Shared.NestedArrayVariants.Remove k |> ignore
        if env.Shared.ArrowVariantDecls.Count > variantDecls0 then
            env.Shared.ArrowVariantDecls.RemoveRange(variantDecls0, env.Shared.ArrowVariantDecls.Count - variantDecls0)
        if env.Shared.PendingArrowApps.Count > pending0 then
            env.Shared.PendingArrowApps.RemoveRange(pending0, env.Shared.PendingArrowApps.Count - pending0)
        (match env.CurrentGenericObligations, obligations0 with
         | Some o, Some n when o.Count > n -> o.RemoveRange(n, o.Count - n)
         | _ -> ())

and checkUnderDeclaredLayout (env: TypeEnv) (expected: IRType) (expr: Expr) : TypeResult<TypedExpr> =
    // A dense array, or a tuple holding one (the rule applies at each annotated
    // array boundary; the whole value is re-checked).
    let rec hasDenseArray (fuel: int) (t: IRType) =
        fuel > 0
        && (match IR.stripUnits (env.Shared.Subst.Resolve t) with
            | ArrayElem at ->
                not at.IndexTypes.IsEmpty
                && at.IndexTypes |> List.forall (fun ix -> ix.Rank <= 1 && ix.Symmetry = SymNone && ix.IxKind = IxKPlain)
            | IRTTuple ts -> ts |> List.exists (hasDenseArray (fuel - 1))
            | _ -> false)
    if not (hasDenseArray 8 expected) || env.DenseAscription then checkExpr env expected expr else
    let snapshot () =
        (List.ofSeq env.Shared.Warnings, Blade.TypeEnv.WarningLog.get (), Blade.TypeCheckIde.PinSuggestions.get (),
         Blade.TypeEnv.DeducedFacts.get (), IdeDeductions.pairs.Value, IdeDeductions.packs.Value,
         IdeDeductions.kernels.Value, saveSpanCells ())
    let restore (ws, log, pins, facts, pairs, packs, kernels, spans) =
        env.Shared.Warnings.Clear()
        env.Shared.Warnings.AddRange(ws: string list)
        Blade.TypeEnv.WarningLog.reset ()
        for d in log do Blade.TypeEnv.WarningLog.add d
        Blade.TypeCheckIde.PinSuggestions.reset ()
        for (m, sp) in pins do Blade.TypeCheckIde.PinSuggestions.add m sp
        Blade.TypeEnv.DeducedFacts.reset ()
        for (f, sp) in facts do Blade.TypeEnv.DeducedFacts.add f sp
        IdeDeductions.pairs.Value <- pairs
        IdeDeductions.packs.Value <- packs
        IdeDeductions.kernels.Value <- kernels
        restoreSpanCells spans
    // The declaration-level accumulators the discarded attempt appended to
    // (open arrow applications, generic casts) are cut back as well: their
    // entries name nodes of a tree nobody keeps.
    let pending0 = env.Shared.PendingArrowApps.Count
    let uses0 = env.Shared.GenericValueUses.Count
    let openRanks0 = env.Shared.OpenRankArgs.Count
    let obligations0 = env.CurrentGenericObligations |> Option.map _.Count
    let before = snapshot ()
    let decisions0 = Blade.Effects.Decisions.mark ()
    let undoIdentities = env.Shared.RestoreIdentities()
    // The substitution itself (Codex second look: a failed attempt's
    // unifications -- an unannotated parameter bound to the packed branch --
    // must not constrain the re-check), and with it every instance the attempt
    // made (its checked types lean on bindings now undone): array and sharing
    // instances are forgotten and their declarations withdrawn.
    let subst0 = env.Shared.Subst.Snapshot()
    let arrowKeys0 = System.Collections.Generic.HashSet<string>(env.Shared.ArrowVariants.Keys)
    let shareKeys0 = System.Collections.Generic.HashSet<string>(env.Shared.SharingVariants.Keys)
    let variantDecls0 = env.Shared.ArrowVariantDecls.Count
    let nestedKeys0 = System.Collections.Generic.HashSet<IRId>(env.Shared.NestedArrayVariants.Keys)
    match checkExpr env expected expr with
    | Error e ->
        let failed = snapshot ()
        restore before
        // ...and its `blade plan` records.
        undoIdentities ()
        Blade.Effects.Decisions.rollback decisions0
        env.Shared.Subst.Restore subst0
        for k in List.ofSeq env.Shared.ArrowVariants.Keys do
            if not (arrowKeys0.Contains k) then env.Shared.ArrowVariants.Remove k |> ignore
        for k in List.ofSeq env.Shared.SharingVariants.Keys do
            if not (shareKeys0.Contains k) then env.Shared.SharingVariants.Remove k |> ignore
        for k in List.ofSeq env.Shared.NestedArrayVariants.Keys do
            if not (nestedKeys0.Contains k) then env.Shared.NestedArrayVariants.Remove k |> ignore
        if env.Shared.ArrowVariantDecls.Count > variantDecls0 then
            env.Shared.ArrowVariantDecls.RemoveRange(variantDecls0, env.Shared.ArrowVariantDecls.Count - variantDecls0)
        if env.Shared.PendingArrowApps.Count > pending0 then
            env.Shared.PendingArrowApps.RemoveRange(pending0, env.Shared.PendingArrowApps.Count - pending0)
        env.Shared.GenericValueUses.RemoveRange(uses0, env.Shared.GenericValueUses.Count - uses0)
        env.Shared.OpenRankArgs.RemoveRange (openRanks0, env.Shared.OpenRankArgs.Count - openRanks0)
        (match env.CurrentGenericObligations, obligations0 with
         | Some o, Some n when o.Count > n -> o.RemoveRange(n, o.Count - n)
         | _ -> ())
        (match checkExpr { env with DenseAscription = true } expected expr with
         | Ok tv -> Ok tv
         | Error _ ->
             restore failed
             Error e)
    | r -> r

/// Recursive array definition, desugared here. The parser has already
/// enforced the structural form (base arm `zero -> zero`, optional seed arm
/// `zero :: s -> zero :: SEED`, inductive arm `prefix :: n -> prefix ::
/// SLICE`), which gives termination by construction: the recursion walks
/// the extent down to the empty array. Here the scheme is rewritten to the
/// INTERNAL sequential form (a mut buffer + for-in over the leading axis --
/// the same nodes the compiler's own generators emit) and checked by the
/// ordinary machinery, so prefix reads become plain buffer reads and no
/// self-referential typing is needed.
///
/// Current bounds (deliberate -- they box out the halting problem):
///   - the leading (recursion) axis extent must be STATIC; a slice axis may
///     have a length only the run knows (decision G1079);
///   - the slice expression reads the prefix at earlier ordinals only
///     (the structural form guarantees the sweep order; lag validity
///     inside a step is the user's assertion, as it was imperatively).
/// The storage decision for one block-level `let rec` given the statements
/// that follow it (plan-rec-array-windowing.md sections 3-5; PM33/PM34).
/// `Some (stmts, tail', final')`: window -- `stmts` replace the binding and
/// the rest of the block reads snapshots; `None`: full buffer, as before
/// (also when the windowed desugar itself fails, so the full path reports its
/// own diagnostics). Every outcome is a `rec-window v1` record (`blade
/// plan`). The syntactic checks run first, so a demotion on syntax alone
/// never lowers the annotation.
and recArrayWindowDecision (env: TypeEnv) (binding: Binding) (tail: Stmt list) (final: Expr option)
                           : (Stmt list * Stmt list * Expr option) option =
    match binding.Pattern.Kind, binding.Value.Kind, binding.Type with
    | PatternKind.PatVar name, ExprKind.ExprRecArray def, Some annot ->
        let def = recUnshadowed def
        let span = binding.Value.Span
        let record outcome evidence =
            Blade.Effects.Decisions.record
                { Blade.Effects.Rule = "rec-window"; Version = 1; Span = span
                  Subject = name; Outcome = outcome; Evidence = evidence }
        let decline (why: string) = record (Blade.Effects.Declined why) []; None
        if not def.StepRest.IsEmpty then
            match tail, final, lowerTypeExpr env annot with
            | [], Some request, (ArrayElem at as ty) when Blade.Optimize.recWindowEnabled () ->
                let snap = $"__point_{env.Shared.Builder.FreshId()}"
                match Blade.TypeCheckDomainInduction.lower (Some (request, snap)) inferEntries env annot ty at def span with
                | Ok (RecWindowStmts ss) ->
                    record Blade.Effects.Applied ["ring of fronts and a point or column snapshot"]
                    Some (ss, [], Some (mkExpr request.Span (ExprVar snap)))
                | _ -> decline "no smaller front ring with a final point or column consumer"
            | _ -> decline "the product result escapes or has other consumers"
        elif not (Blade.Optimize.recWindowEnabled ()) then decline "disabled by BLADE_REC_WINDOW"
        elif def.Guard.IsSome then decline "a `while` guard: its freeze epilogue repeats the last written row over the rest of the extent"
        elif (Blade.Optimize.recognizeFreezeIdiom (fun _ -> None) def).IsSome then
            decline "the freeze-idiom shape (`if G then STEP else prefix(n - 1)`) takes the guarded form"
        else
        match annot with
        | TyArray (_, _ :: _) ->
            match recArrayMaxLag def with
            | Error why -> decline why
            | Ok k ->
            // The rewritten tail is used only when the window is admitted.
            let tail, final =
                let shadowed =
                    Set.unionMany ((tail |> List.map recStmtBinders) @ (final |> Option.map recBindersOf |> Option.toList))
                let fo = recOrdinalFolder (evalStaticInt64Expr env) name shadowed
                (tail |> List.map (Blade.Unfold.mapStmtPre fo), final |> Option.map (Blade.Unfold.mapExprPre fo))
            match recArrayTailReads name tail final with
            | Error why -> decline why
            | Ok snaps ->
            let annotTy = lowerTypeExpr env annot
            match annotTy with
            | ArrayElem at when not at.IndexTypes.IsEmpty ->
                let lit (ix: IRIndexType) = match ix.Extent with IRLit (IRLitInt v) -> Some v | _ -> None
                match lit at.IndexTypes.Head, at.IndexTypes.Tail |> List.map lit with
                | Some n, trailingOpt when trailingOpt |> List.forall Option.isSome ->
                    match recArrayWindowVerdict k snaps n with
                    | Error why -> decline why
                    | Ok () ->
                    match recArrayLower inferEntries env annot annotTy def span (Some (k, snaps)) false with
                    | Ok (RecWindowStmts stmts) ->
                        let rw = recSnapRewriter name
                        let tail' = tail |> List.map (Blade.Unfold.mapStmtPre rw)
                        let final' = final |> Option.map (Blade.Unfold.mapExprPre rw)
                        let cells = trailingOpt |> List.fold (fun a o -> a * Option.get o) 1L
                        let resident = k + 1L + int64 snaps.Length
                        record Blade.Effects.Applied
                            [ $"ring of {k + 1L} rows (max lag K = {k}) in place of the {n}-row trajectory, {cells} cells a row"
                              (if snaps.IsEmpty then "no later row reads"
                               else "snapshots of rows " + (snaps |> List.map string |> String.concat ", ") + $" for the reads after it")
                              $"resident rows {n} -> {resident} ({n * cells} -> {resident * cells} cells)"
                              $"`{name}` dissolves: every later use is a fixed-row read, rewritten to its snapshot" ]
                        Some (stmts, tail', final')
                    | Ok (RecFullTyped _) -> decline "internal: the windowed desugar returned a full value"
                    | Error e -> decline $"the windowed desugar failed ({e}); the full buffer reports its own diagnostics"
                | Some _, _ -> decline "a slice axis whose length only the run knows: a ring's rows are sized when the program is compiled, so the whole array is kept"
                | None, _ -> decline "a recursion axis whose length is not static (the full desugar reports it)"
            | _ -> decline "the annotation is not an array type"
        | _ -> decline "the annotation is not a literal `Array<...>` (the ring's head slot is rebuilt from its slots)"
    | _ -> None

/// The MODULE-scope arm of the ring (plan-rec-array-windowing.md section 7,
/// P3; round 4 wave 4 B1). A module-level `let rec x` is auto-printed, so its
/// whole history is observable; P1 declines it. Here x STAYS a binding (its
/// full desugar, which the interpreter and the LLVM lane keep), and the
/// declarations after it gain:
///   * `let __replay_<x> = { ring sweep with a row marker after each row }`
///     -- the C++ lane's schedule for x (CodeGenBinding.planRecPrintReplays:
///     run once at its slot, again at x's print; x never stored);
///   * `let __snap_<p>_<x> = x(p)` for every fixed row the later
///     declarations read, those reads rewritten to the snapshot (the C++ lane
///     fills them from the sweep; the other lanes read x).
/// Admitted only when every later use of x is a fixed-row read (functions'
/// bodies included), no other module of the program imports this one, and
/// the ring is smaller than the trajectory (the P1 coverage gate). Returns
/// the declarations that follow x (the inserted ones first), or None.
and recArrayModuleDecision (env: TypeEnv) (importedElsewhere: string option) (binding: Binding) (later: Located<Decl> list)
                           : Located<Decl> list option =
    match binding.Pattern.Kind, binding.Value.Kind, binding.Type with
    | PatternKind.PatVar name, ExprKind.ExprRecArray def, Some annot ->
        let def = recUnshadowed def
        let span = binding.Value.Span
        let record outcome evidence =
            Blade.Effects.Decisions.record
                { Blade.Effects.Rule = "rec-window"; Version = 1; Span = span
                  Subject = name; Outcome = outcome; Evidence = evidence }
        let decline (why: string) = record (Blade.Effects.Declined ("module scope: " + why)) []; None
        let mentions (o: obj) = (Blade.StableKey.text o).Contains ("\"" + name + "\"")
        if not def.StepRest.IsEmpty then decline "a product key uses domain induction"
        elif not (Blade.Optimize.recWindowEnabled ()) then decline "disabled by BLADE_REC_WINDOW"
        elif not (Blade.Optimize.recReplayEnabled ()) then decline "disabled by BLADE_REC_REPLAY"
        elif importedElsewhere.IsSome then decline importedElsewhere.Value
        elif def.Guard.IsSome then decline "a `while` guard: its freeze epilogue repeats the last written row over the rest of the extent"
        elif (Blade.Optimize.recognizeFreezeIdiom (fun _ -> None) def).IsSome then
            decline "the freeze-idiom shape (`if G then STEP else prefix(n - 1)`) takes the guarded form"
        else
        match annot with
        | TyArray (_, _ :: _) ->
            match recArrayMaxLag def with
            | Error why -> decline why
            | Ok k ->
            // The later declarations as a block tail: a `let` is a statement,
            // a function body an expression (its parameters must not rebind
            // x, and nothing else in it may name x); any other declaration
            // naming x is a use this scan cannot classify.
            let later =
                let shadowed =
                    later |> List.map (fun d ->
                        match d.Value with
                        | DeclLet b -> recStmtBinders (StmtLet b)
                        | DeclFunction f -> Set.union (f.Params |> List.map _.Name |> Set.ofList) (recBindersOf f.Body)
                        | _ -> Set.empty)
                    |> Set.unionMany
                let fo = recOrdinalFolder (evalStaticInt64Expr env) name shadowed
                later |> List.map (fun d ->
                    match d.Value with
                    | DeclLet b -> { d with Value = DeclLet { b with Value = Blade.Unfold.mapExprPre fo b.Value } }
                    | DeclFunction f -> { d with Value = DeclFunction { f with Body = Blade.Unfold.mapExprPre fo f.Body } }
                    | _ -> d)
            let tailOrErr =
                later |> List.fold (fun acc d ->
                    match acc with
                    | Error _ -> acc
                    | Ok stmts ->
                        match d.Value with
                        | DeclLet b -> Ok (stmts @ [ StmtLet b ])
                        | DeclFunction f ->
                            if f.Name = name || f.Params |> List.exists (fun p -> p.Name = name) then
                                Error $"function `{f.Name}` rebinds `{name}`"
                            elif mentions (Blade.Nullness.boxed { f with Body = mkExpr f.Body.Span (ExprKind.ExprLit LitUnit) }) then
                                Error $"function `{f.Name}`'s signature mentions `{name}`"
                            else Ok (stmts @ [ StmtExpr f.Body ])
                        | other when mentions (Blade.Nullness.boxed other) -> Error $"a later declaration other than a `let` or a function mentions `{name}`"
                        | _ -> Ok stmts) (Ok [])
            match tailOrErr with
            | Error why -> decline why
            | Ok tail ->
            match recArrayTailReads name tail None with
            | Error why -> decline why
            | Ok snaps ->
            let annotTy = lowerTypeExpr env annot
            match annotTy with
            | ArrayElem at when not at.IndexTypes.IsEmpty ->
                let lit (ix: IRIndexType) = match ix.Extent with IRLit (IRLitInt v) -> Some v | _ -> None
                match lit at.IndexTypes.Head, at.IndexTypes.Tail |> List.map lit with
                | Some n, trailingOpt when trailingOpt |> List.forall Option.isSome ->
                    match recArrayWindowVerdict k snaps n with
                    | Error why -> decline why
                    | Ok () ->
                    match recArrayLower inferEntries env annot annotTy def span (Some (k, [])) true with
                    | Ok (RecWindowStmts stmts) when
                            // TRIAL CHECK of the sweep, every trace rolled back: a ring the
                            // checker refuses declines here instead of refusing a program
                            // the full buffer accepts.
                            not (trialChecks env (mkExpr span (ExprBlock (stmts, None)))) ->
                        decline "the ring sweep does not check (the full buffer reports its own diagnostics)"
                    | Ok (RecWindowStmts stmts) ->
                        let at' (v: Decl) : Located<Decl> = { Value = v; Span = span }
                        let mkLet (n: string) (value: Expr) : Decl =
                            DeclLet { Mutability = BindLet; Pattern = mkPat span (PatVar n); Type = None; Value = value }
                        let replayDecl =
                            at' (mkLet (Blade.IR.recReplayBindingPrefix + name) (mkExpr span (ExprBlock (stmts, None))))
                        let snapDecls =
                            snaps |> List.map (fun p ->
                                at' (mkLet (recSnapName name p)
                                        (mkExpr span (ExprApp (mkExpr span (ExprVar name), [ mkExpr span (ExprLit (LitInt p)) ])))))
                        let rw = recSnapRewriter name
                        let later' =
                            later |> List.map (fun d ->
                                match d.Value with
                                | DeclLet b -> { d with Value = DeclLet { b with Value = Blade.Unfold.mapExprPre rw b.Value } }
                                | DeclFunction f -> { d with Value = DeclFunction { f with Body = Blade.Unfold.mapExprPre rw f.Body } }
                                | _ -> d)
                        let cells = trailingOpt |> List.fold (fun a o -> a * Option.get o) 1L
                        let resident = k + 1L + int64 snaps.Length
                        record Blade.Effects.Applied
                            [ $"module scope: a ring of {k + 1L} rows (max lag K = {k}) replays the {n}-row trajectory, {cells} cells a row"
                              (if snaps.IsEmpty then "no later row reads"
                               else "snapshots of rows " + (snaps |> List.map string |> String.concat ", ") + " for the reads after it")
                              $"resident rows {n} -> {resident} ({n * cells} -> {resident * cells} cells) in the C++ lane, which runs the sweep at `{name}`'s slot and again at its print (rule rec-print-replay); the interpreter and the LLVM lane keep the full buffer"
                              $"every later use of `{name}` is a fixed-row read, rewritten to its snapshot" ]
                        Some ([ replayDecl ] @ snapDecls @ later')
                    | Ok (RecFullTyped _) -> decline "internal: the windowed desugar returned a full value"
                    | Error e -> decline $"the windowed desugar failed ({e}); the full buffer reports its own diagnostics"
                | Some _, _ -> decline "a slice axis whose length only the run knows: a ring's rows are sized when the program is compiled, so the whole array is kept"
                | None, _ -> decline "a recursion axis whose length is not static (the full desugar reports it)"
            | _ -> decline "the annotation is not an array type"
        | _ -> decline "the annotation is not a literal `Array<...>` (the ring's head slot is rebuilt from its slots)"
    | _ -> None

/// Full materialization: the recursion as a block expression bound to its
/// name, exactly as it has always been emitted.
and inferRecArray (env: TypeEnv) (annot: TypeExpr) (annotTy: IRType) (def: RecArrayDef) (span: Span) : TypeResult<TypedExpr> =
    recArrayLower inferEntries env annot annotTy def span None false
    |> Result.bind (function
        | RecFullTyped tv ->
            // Typecheck the source first. A failed fusion proof retains that
            // exact block, including its separate outer and inner histories.
            Ok (Blade.TypeCheckDomainInduction.tryNested inferEntries env annot annotTy def span
                |> Option.defaultValue tv)
        | RecWindowStmts _ -> Error (InternalErr $"recursive array '{def.Name}': internal error -- a full desugar returned windowed statements"))

/// Bind the primary name of a let binding (single name or placeholder) with
/// let-generalization. Only ReadOnly bindings are generalized -- assignable
/// bindings could be reassigned, making the original scheme unsound.
/// For destructuring patterns (tuple/cons/struct), the caller passes name="_"
/// and identity=None; the returned env then needs further extension with the
/// pattern's sub-names by the caller (which differs by path).
and bindLetPatVar (env: TypeEnv) (name: string) (identity: ArrayIdentity option)
                  (assign: Assignability) (tValue: TypedExpr) : IRId * TypeEnv =
    let varId = env.Shared.Builder.FreshId()
    // VALUE RESTRICTION for function values: a FUNCTION computed by an
    // application (`let gd = keep(dbl)`, `keep(lambda(x) -> x * 2)`) is ONE
    // runtime value with one emitted body, so its open variables are decided by
    // its uses, not quantified away from them. Generalized, every `gd(n)`
    // instantiated a private copy and the value's own variables fell to zonk's
    // Float64 default: `gd(4)` over `dbl(x) = x * 2` printed the Float64 8.0.
    // A lambda literal and a name keep their existing paths (a let-bound
    // lambda is decided by its first use; an alias of a declared function is
    // transparent to the call judgment).
    let expansiveFunction =
        match tValue.Kind with
        | TExprLambda _ | TExprVar _ | TExprSection _ -> false
        | _ ->
            match env.Shared.Subst.Resolve tValue.Type with
            | FuncElem _ -> true
            | _ -> false
    let scheme =
        if assign <> ReadOnly || expansiveFunction then None
        else
            let s = generalize env.Shared.Subst env.Variables tValue.Type
            if s.QuantifiedVars.IsEmpty then None else Some s
    let env' =
        match scheme with
        | Some s -> bindVarPoly name varId tValue.Type identity assign (Some tValue) s env
        | None -> bindVarFull name varId tValue.Type identity assign (Some tValue) env
    (varId, env')

/// Leaf (name, type) list for a `head :: tail` destructure of `scrutTy`.
///
/// SINGLE SOURCE OF TRUTH for cons-pattern typing: shared by top-level `let`
/// (checkDecl/DeclLet), block-scoped `let` (inferBlock's TStmtLet),
/// `let static` (checkDecl/DeclStatic) and let-as-expression
/// (inferLetBinding), so the rules below cannot drift between them --
/// letting one site diverge means fresh unconstrained type vars zonking to
/// Float64 and Lowering projecting positionally wrong (`tail` binding
/// element 1 instead of the remainder). Rules (mirrored by
/// Lowering.subBindingValue on the VALUE side):
///   * `::` is right-associative, so `a :: b :: rest` flattens to k leading
///     leaves plus exactly ONE rest leaf.
///   * Leading leaf i takes tuple element i; the rest leaf takes the whole
///     REMAINDER, re-tupled (a one-element remainder binds BARE -- Blade has
///     no 1-tuple).
///   * Anything else is a hard error, never a silent fresh type var: not a
///     tuple, too short, or a leaf that isn't a plain variable (which would
///     desync the name count from "one sub-binding per tuple slot").
and consDestructureLeaves (env: TypeEnv) (scrutTy: IRType) (h: Pattern) (t: Pattern)
                          : TypeResult<(string * IRType) list> =
    let rec flattenCons (hp: Pattern) (tp: Pattern) : Pattern list * Pattern =
        match tp.Kind with
        | PatternKind.PatCons (h2, t2) ->
            let (heads, rest) = flattenCons h2 t2
            (hp :: heads, rest)
        | _ -> ([hp], tp)
    let (headPats, restPat) = flattenCons h t
    let leafPats = headPats @ [restPat]
    let resolvedTy = env.Shared.Subst.Resolve scrutTy
    let leafNames =
        leafPats |> List.map (fun p ->
            match p.Kind with PatternKind.PatVar n -> Some n | _ -> None)
    match resolvedTy with
    | IRTTuple ts when ts.Length > headPats.Length
                       && leafNames |> List.forall Option.isSome ->
        let names = leafNames |> List.map Option.get
        let k = headPats.Length
        let tailTy =
            match ts |> List.skip k with
            | [single] -> single
            | many -> IRTTuple many
        let leafTys = (ts |> List.truncate k) @ [tailTy]
        Ok (List.zip names (leafTys |> List.map (fun ty -> env.Shared.Subst.Resolve ty)))
    | IRTPoly (baseTy, _) when leafNames |> List.forall Option.isSome ->
        // Cons-destructuring a parameter pack: `head :: tail = A`. Each head
        // leaf has the pack's element (base) type; the tail is a pack of the
        // same base with arity `k` less. Arity is symbolic until
        // monomorphization, so (unlike the tuple arm) no statically-known
        // length > k is required -- a pack too short for the heads fails
        // when its concrete arity is fixed (specializeFunction).
        let names = leafNames |> List.map Option.get
        let k = headPats.Length
        // Head leaves get FRESH vars, not the pack's base type directly (a
        // pack element read already decouples this way): if `head` WERE the
        // base var, `head + ..` arithmetic would unify the base to a scalar,
        // collapsing a `Poly<T^1>` pack's rank (params would monomorphize to
        // `double` instead of `Array<double,1>`). The fresh var only needs
        // internal consistency for body inference; the tail keeps the base
        // (so `f(tail)` sees the same element type) with a fresh arity var.
        // ...but each keeps the DECLARED RANK of the pack's element (D4):
        // `Poly<T^1>`'s head is a rank-1 value, so `head [*] f(tail)` is an
        // outer product at every arity. The fresh var carries the base caret's
        // rank as a LOWER BOUND (an array of at least that rank -- the caret's
        // exact pin would have the elementwise rules materialize `head` and
        // zip it against the recursive call, whose base instance is the
        // scalar identity arm) and its generic mark, so it stays open for
        // each instance to name (IRMono: packHeadLinks, the HM learning of
        // `let head = A_0`); not the variable itself.
        let headTys =
            List.init k (fun _ ->
                // A SETTLED base (`Poly<Float64^1>`) has nothing to collapse:
                // the head is that type.
                match IR.stripUnits (env.Shared.Subst.Resolve baseTy) with
                | ArrayElem _ -> baseTy
                | _ ->
                let v = env.Shared.Subst.Fresh()
                (match v, IR.stripUnits (env.Shared.Subst.Resolve baseTy) with
                 | IRTInfer hv, IRTInfer bv ->
                     (match env.Shared.Subst.GetArityConstraint bv with
                      | Some r when r >= 1 -> env.Shared.Subst.AddRankLowerBound(hv, r)
                      | _ -> ())
                     env.Shared.Subst.CopyPolymorphic(bv, hv)
                 | _ -> ())
                v)
        let tailArityName = $"r{env.Shared.Builder.FreshId()}"
        let tailTy = IRTPoly (baseTy, tailArityName)
        let leafTys = headTys @ [tailTy]
        Ok (List.zip names leafTys)
    | _ ->
        let patText =
            leafPats
            |> List.map (fun p ->
                match p.Kind with
                | PatternKind.PatVar n -> n
                | PatternKind.PatWildcard -> "_"
                | _ -> "<pattern>")
            |> String.concat " :: "
        Error (PatternTypeMismatch (patText, resolvedTy))

/// Declared field list of a struct-typed scrutinee, or [] when the type is not
/// a registered struct. Shared by the PatStruct destructuring arms so they all
/// read field types from the same place.
and structFieldTypesOf (env: TypeEnv) (scrutTy: IRType) : (string * IRType) list =
    match env.Shared.Subst.Resolve scrutTy with
    | IRTNamed sName ->
        match Map.tryFind sName env.TypeDefs with
        | Some (TDIStruct (_, _, fields, _)) -> fields
        | _ -> []
    | _ -> []

/// Desugar a destructuring `let` in EXPRESSION position into a CHAIN of
/// single-name `TExprLet`s: one temp bound to the scrutinee, then one let per
/// leaf bound to its projection out of that temp, innermost-out.
///
/// WHY a chain instead of the SubBindings mechanism the declaration and
/// statement forms use: `TExprLet` is `name * varId * value * body` -- one
/// name, no sub-binding slot -- and widening it would ripple through ~13 use
/// sites across TypeCheck, Lowering and Zonk. wrapMutualReturnBody already
/// binds its return-tuple leaves with exactly this nested-let shape, so the
/// desugar needs no DU change, no Zonk change and no Lowering change.
///
/// Without this chain, every leaf would get a fresh type variable and a
/// varId that the single emitted `TExprLet` does NOT bind, so any body
/// reference to a leaf would lower to an IRId that nothing introduces.
///
/// Each leaf supplies its own value-builder rather than a positional index, so
/// wildcard slots (which bind nothing) cannot shift the projections of the
/// leaves after them, and struct leaves can project by field instead.
and destructureLetChain (env: TypeEnv) (tValue: TypedExpr)
                        (leaves: (string * IRType * (TypedExpr -> TypedExpr)) list)
                        (body: Expr) : TypeResult<TypedExpr> =
    let scrutTy = env.Shared.Subst.Resolve tValue.Type
    let tmpId = env.Shared.Builder.FreshId()
    let tmpName = "__destructure_src"
    let tmpVar = mkTyped (TExprVar (tmpName, tmpId, None)) scrutTy
    let prepared =
        leaves |> List.map (fun (n, ty, mkValue) -> (n, ty, env.Shared.Builder.FreshId(), mkValue tmpVar))
    let mutable env' = env
    for (n, ty, leafId, _) in prepared do
        env' <- bindVarSimple n leafId ty env'
    inferExpr env' body |> Result.map (fun tBody ->
        let withLeaves =
            List.foldBack (fun (n, _ty, leafId, leafValue) acc ->
                mkTyped (TExprLet (n, leafId, leafValue, acc)) tBody.Type) prepared tBody
        mkTyped (TExprLet (tmpName, tmpId, tValue, withLeaves)) tBody.Type)

and inferLetBinding env binding body : TypeResult<TypedExpr> =
    // Bidirectional checking pushes annotations into literal/constructor
    // positions -- see inferLetBindingValue. Then dispatch on the binding
    // pattern to bind names into the body's environment.
    let valueResult = inferLetBindingValue env binding
    valueResult |> Result.bind (fun tValue ->
        let assign = assignOfBindingMut binding.Mutability
        match binding.Pattern.Kind with
        | PatternKind.PatVar name ->
            let (varId, env') = bindLetPatVar env name (Some (AIDVariable name)) assign tValue
            noteBoundedBinder env' name varId binding.Type
            bindingBoundChecks env' binding.Pattern binding.Type |> Result.bind (fun checks ->
            inferExpr env' body |> Result.map (fun tBody ->
                let tBody =
                    if checks.IsEmpty then tBody
                    else mkTypedSpan (TExprBlock (checks |> List.map TStmtExpr, Some tBody)) tBody.Type tBody.Span
                mkTyped (TExprLet (name, varId, tValue, tBody)) tBody.Type))

        | PatternKind.PatTuple pats ->
            // A tuple destructure in expression position desugars to a nested
            // let chain (destructureLetChain): one let per leaf, at any depth,
            // projected along the leaf's PATH (TypeCheckIde.tuplePatternLeaves,
            // the walk the declaration and statement forms read too), so the
            // same source text destructures identically in every position.
            let resolvedTy = env.Shared.Subst.Resolve(tValue.Type)
            let intLit i = mkTyped (TExprLit (LitInt (int64 i))) (IRTScalar ETInt64)
            // Fold one leaf's path into chained projections, innermost first.
            // Each intermediate node is given the type it actually has, read
            // back out of its parent's resolved tuple type: Lowering's
            // TExprTupleIndex arm only emits a static IRTupleProj when the
            // OPERAND's type is an IRTTuple, so an intermediate typed wrongly
            // would silently divert the rest of the chain onto the poly-pack
            // path (IRPolyIndex) -- a fresh miscompile rather than a fix.
            let projectPath (path: int list) (src: TypedExpr) : TypedExpr =
                path |> List.fold (fun (acc: TypedExpr) idx ->
                    let elemTy =
                        match env.Shared.Subst.Resolve acc.Type with
                        | IRTTuple ts when idx < ts.Length -> ts[idx]
                        // Unreachable: every path here was produced FROM this
                        // very type. Keeping the parent's type (rather than a
                        // fresh variable) at least leaves the node internally
                        // consistent if that ever stops holding.
                        | other -> other
                    mkTyped (TExprTupleIndex (acc, intLit idx)) elemTy) src
            match tupleDestructureArityError env pats tValue.Type with
            // Neither reading covers the names. Without this the leaves bind
            // NOTHING and every one of them resurfaces as UnboundVariable,
            // which names the symptom rather than the cause.
            | Some err -> Error err
            | None ->
            match resolvedTy with
            | IRTTuple _ ->
                // Every leaf, at any depth, with its component's type and the
                // path the chain projects it along (tuplePatternLeaves, the
                // same walk the declaration and statement forms read).
                tuplePatternLeaves env pats tValue.Type
                |> Result.bind (fun leaves ->
                    let chain = leaves |> List.map (fun (n, path, leafTy) -> (n, leafTy, projectPath path))
                    destructureLetChain env tValue chain body)
            | _ -> letValueOnlyChain env tValue body

        | PatternKind.PatCons (headPat, tailPat) ->
            // `let head :: tail = t` in expression position. Same leaf rules as
            // every other cons site (consDestructureLeaves), and the same hard
            // error when the scrutinee cannot be split -- binding fresh type
            // vars instead is exactly the miscompile the shared helper exists
            // to prevent.
            consDestructureLeaves env tValue.Type headPat tailPat
            |> Result.bind (fun leafTys ->
                let resolvedTy = env.Shared.Subst.Resolve(tValue.Type)
                let elemTys = match resolvedTy with IRTTuple ts -> ts | _ -> []
                let intLit i = mkTyped (TExprLit (LitInt (int64 i))) (IRTScalar ETInt64)
                let lastIdx = leafTys.Length - 1
                let leaves =
                    leafTys
                    |> List.mapi (fun i (n, ty) ->
                        let isPoly = resolvedTy.IsIRTPoly
                        let mkValue (src: TypedExpr) =
                            if i = lastIdx then
                                if isPoly then
                                    // REST leaf of a PACK: the symbolic pack tail
                                    // (dropping `i` heads), NOT a re-tuple -- the
                                    // arity is only known at monomorphization.
                                    // Matches Lowering.subBindingValue's IRTPoly arm.
                                    mkTyped (TExprPolyTail (src, i)) ty
                                else
                                // REST leaf: the remainder, re-tupled from its
                                // own index onward -- bare when one element
                                // (Blade has no 1-tuple). Identical rule to
                                // Lowering.subBindingValue, so the leaf's
                                // declared type and its value always agree.
                                let rest =
                                    [ for j in i .. elemTys.Length - 1 ->
                                        mkTyped (TExprTupleIndex (src, intLit j)) (elemTys[j]) ]
                                match rest with
                                | [single] -> single
                                | many -> mkTyped (TExprTuple many) ty
                            else mkTyped (TExprTupleIndex (src, intLit i)) ty
                        (n, ty, mkValue))
                destructureLetChain env tValue leaves body)

        | PatternKind.PatStruct (_, fieldPats) ->
            // `let Point { x, y } = p` in expression position. Field leaves
            // project by NAME (TExprField), so a missing/extra field cannot
            // shift the others the way a positional index would.
            let fieldTypes = structFieldTypesOf env tValue.Type
            if fieldTypes.IsEmpty then letValueOnlyChain env tValue body
            else
                let leaves =
                    fieldPats
                    |> List.choose (fun (fieldName, p) ->
                        match p.Kind, fieldTypes |> List.tryFindIndex (fun (fn, _) -> fn = fieldName) with
                        | PatternKind.PatVar n, Some idx ->
                            let fTy = env.Shared.Subst.Resolve (snd (fieldTypes[idx]))
                            Some (n, fTy, fun (src: TypedExpr) ->
                                     mkTyped (TExprField (src, fieldName, idx)) fTy)
                        | _ -> None)
                destructureLetChain env tValue leaves body

        | _ ->
            letValueOnlyChain env tValue body)

/// Fallback for a destructuring `let` in expression position whose pattern the
/// leaf desugar cannot describe (a tuple pattern whose arity matches NEITHER
/// the scrutinee's structural slot count NOR its flat leaf count, a scrutinee
/// that is not a tuple at all, an unregistered struct type, wildcard/literal/
/// variant patterns). The VALUE is still bound to a temp so
/// its effects and type survive; no leaf name is bound, because the only
/// alternative on offer is the fresh-type-var-plus-unbound-varId shape that
/// destructureLetChain exists to replace.
and letValueOnlyChain (env: TypeEnv) (tValue: TypedExpr) (body: Expr) : TypeResult<TypedExpr> =
    destructureLetChain env tValue [] body

/// BL3021: a `match` whose scrutinee is a SPECIALIZATION INDEX -- `arity(p)`
/// over a pack param, or `rank(p)` over an abstract/caret param (the operand's
/// type is still an inference var here, so the rank is answered per HM clone)
/// -- selects its arm when the specialization is cloned. The constant-match
/// fold (IRMono.foldConstIntMatch) is deliberately order-sound: a GUARDED
/// matching arm bails it, and for a recursive pack the arity specializer then
/// cannot pick the base arm, specialization shrinks past arity 0, and the
/// program dies as a raw g++ error naming the missing clone. Refuse here
/// instead: arms must be statically decidable -- unguarded integer literals
/// plus at most one unguarded catch-all (`_` or a name).
///
/// Scope: fires only when the scrutinee IS the intrinsic syntactically.
/// `match (arity(A) + 0)` and ordinary int matches keep today's behavior, and
/// `rank(x)` over a CONCRETE operand stays a plain static int match (its rank
/// folds at lowering; a guard there is an ordinary runtime branch). The
/// specializer's bail remains the backstop for anything that slips past.
and validateSpecIndexMatchArms (env: TypeEnv) (tScrutinee: TypedExpr) (cases: MatchCase list) : TypeResult<unit> =
    let scrutName =
        match tScrutinee.Kind with
        | TExprArity name -> Some $"arity({name})"
        | TExprRank inner ->
            let rec isAbstract (t: IRType) =
                match t with
                | IRTInfer _ -> true
                | IRTUnitAnnotated (i, _) -> isAbstract i
                | _ -> false
            if isAbstract (env.Shared.Subst.Resolve inner.Type) then
                match inner.Kind with
                | TExprVar (n, _, _) -> Some $"rank({n})"
                | _ -> Some "rank(...)"
            else None
        | _ -> None
    match scrutName with
    | None -> Ok ()
    | Some scrut ->
        let rec stripTyped (p: Pattern) =
            match p.Kind with
            | PatternKind.PatTyped (inner, _) -> stripTyped inner
            | _ -> p
        let mutable catchAlls = 0
        let mutable offender : string option = None
        for case in cases do
            if offender.IsNone then
                let p = stripTyped case.Pattern
                let guarded =
                    case.Guard.IsSome
                    || (match p.Kind with PatternKind.PatGuarded _ -> true | _ -> false)
                if guarded then
                    offender <- Some "a guarded arm (`if` after the pattern) reads runtime values"
                else
                    match p.Kind with
                    | PatternKind.PatLit (LitInt _) -> ()
                    | PatternKind.PatWildcard | PatternKind.PatVar _ ->
                        catchAlls <- catchAlls + 1
                        if catchAlls > 1 then
                            offender <- Some "a second catch-all arm can never be selected"
                    | _ ->
                        offender <- Some "a non-integer pattern cannot be decided against a static arity/rank"
        match offender with
        | Some off -> Error (SpecIndexMatchNotStatic (scrut, off))
        | None -> Ok ()

/// ONE match judgment, parameterized by how an arm BODY is judged -- the two
/// entry points below differ only in that, so everything else (the
/// spec-index gate, pattern checking, the Bool guard, the short-circuiting
/// fold) exists once. `judgeBody caseEnv body` returns the typed body; the
/// match node is typed `resultTy` resolved after every arm.
///
/// SHORT-CIRCUITING fold, not List.map + sequenceResults: a later SUCCESSFUL
/// arm re-stamps the ambient error span, so the first arm's error used to
/// point its caret at whichever arm inferred last (the compact-literal walker
/// fixed the identical bug class -- see its `go` fold).
and matchWith env scrutinee cases (resultTy: IRType)
              (judgeBody: TypeEnv -> Expr -> TypeResult<TypedExpr>) : TypeResult<TypedExpr> =
    inferExpr env scrutinee |> Result.bind (fun tScrutinee ->
        validateSpecIndexMatchArms env tScrutinee cases |> Result.bind (fun () ->
        let judgeCase (case: MatchCase) : TypeResult<TypedMatchCase> =
            checkPattern env tScrutinee.Type case.Pattern |> Result.bind (fun tPat ->
                // Extend env with pattern bindings
                let mutable caseEnv = env
                for (name, varId, ty) in tPat.Bindings do
                    caseEnv <- bindVarSimple name varId ty caseEnv |> hideStatic name
                // (whose scale a name of the pattern has: scaleIsWritten, for the arms chosen between)
                (if not (Map.isEmpty env.Units) then noteTakenApart env tScrutinee tPat)
                // A guard is a predicate: it must be Bool, not merely
                // truthy (C truthiness was what the emitted C++ applied to
                // whatever type arrived here, arrays included).
                let tGuard =
                    case.Guard |> Option.map (fun g ->
                        inferExpr caseEnv g |> Result.bind (fun tg ->
                            unify env.Shared.Subst tg.Type (IRTScalar ETBool)
                            |> Result.mapError (fun _ ->
                                TypeMismatchErr "a match-arm guard must be Bool: the `if` condition after a pattern is a predicate (comparisons and boolean operators), not a value")
                            |> Result.map (fun () -> Some tg)))
                    |> Option.defaultValue (Ok None)
                tGuard |> Result.bind (fun guardOpt ->
                judgeBody caseEnv case.Body |> Result.map (fun tBody ->
                    ({ Pattern = tPat; Guard = guardOpt; Body = tBody } : TypedMatchCase))))
        let rec go acc cs =
            match cs with
            | [] -> Ok (List.rev acc)
            | case :: rest -> judgeCase case |> Result.bind (fun tc -> go (tc :: acc) rest)
        go [] cases |> Result.map (fun tCases ->
            matchCoverageWarnings env tScrutinee.Type scrutinee.Span cases tCases
            mkTyped (TExprMatch (tScrutinee, tCases)) (env.Shared.Subst.Resolve resultTy))))

/// Inferred match: each arm is INFERRED and unified with one result type --
/// binding, so an array arm and a scalar arm cannot coexist (it was `let _ =
/// unify`, which shipped the mismatch to g++ as an ill-typed ternary) -- and
/// then held to the SAME static extents as the arms before it
/// (`staticExtentClash`): the node's type is the first arm's, so an arm of a
/// different literal length would be read at the wrong length.
and inferMatch env scrutinee cases : TypeResult<TypedExpr> =
    let resultTy = env.Shared.Subst.Fresh()
    // The arms so far whose scale a later one takes (convertedArm), and whether one of two arms is open in its unit.
    let measured = System.Collections.Generic.List<TypedExpr>()
    let unitLeftOpen = ref false
    let unifyArm (body: Expr) (tBody: TypedExpr) =
        // unify names its FIRST argument as the expectation, and the
        // expectation here is the arms BEFORE this one (`resultTy`); the
        // report is flipped rather than the call, whose binding order
        // the arms' shared type has always relied on.
        // R29: two concrete scalar widths of one class are the `if`'s
        // mismatch (concreteScalarClash), not a promotion of the result.
        (match concreteScalarClash env.Shared.Subst resultTy tBody.Type with
         | Some e ->
             if body.Span.StartLine > 0 then setCurrentExprSpan body.Span
             Error e
         // (the `if`'s rule, armUnitsOpen: not at the first arm, which only names the result)
         | None when measured.Count > 0 && armUnitsOpen env resultTy tBody.Type ->
             unitLeftOpen.Value <- true
             unify env.Shared.Subst (stripUnitsDeep env.Shared.Subst tBody.Type) (stripUnitsDeep env.Shared.Subst resultTy) |> flipMismatch
         | None -> unify env.Shared.Subst tBody.Type resultTy |> flipMismatch)
        |> withUnifyContext "the arms of this `match` (the earlier arms vs this arm)"
        |> Result.bind (fun () ->
            match staticExtentClash env.Shared.Subst resultTy tBody.Type with
            | Some (d, e, a) ->
                if body.Span.StartLine > 0 then setCurrentExprSpan body.Span
                Error (ExtentAscribeMismatch ("this match arm (against the arms before it)", d + 1, e, a))
            | None when (keptIndexClash env resultTy tBody.Type).IsSome ->
                if body.Span.StartLine > 0 then setCurrentExprSpan body.Span
                Error (TypeMismatchErr $"the arms of this `match` are over two index types: in this arm, {(keptIndexClash env resultTy tBody.Type).Value}. Choose the mask first and filter once, or fold each array in its own arm")
            | None -> Ok (compareStatedLengths env "the first arm of this `match` has" resultTy tBody))
    // `match arity(pack)` (D4, formalism 8.2): its arms are the SAME function
    // at different arities, so a concrete SCALAR arm (the empty-pack identity
    // `| 0 -> 1.0`) is not evidence about the rank of the others -- the
    // instance whose body selects it narrows to that scalar
    // (IRMono.specializeFunction's finalScalarType). Unifying it with an arm
    // built over the pack's rank-k `head` collapsed every instance to a
    // scalar. Such an arm is held back while the other arms are judged; if
    // they decide an array (or a variable known to be one), only the scalar's
    // ELEMENT is held to theirs (where the arms already know it -- the
    // mixing rule judges the rest per instance), and an open result stays
    // open for the instances to decide. With no array arm, the held arms
    // unify exactly as before.
    let isArityMatch = match scrutinee.Kind with ExprKind.ExprArity _ -> true | _ -> false
    let held = System.Collections.Generic.List<Expr * TypedExpr>()
    let mutable judgedOthers = false
    // ROUND 6: a LITERAL-ONLY arm is held back until the next non-literal arm
    // (or the end): a non-literal SCALAR arm of its class then fixes its width
    // (adaptLiteralPeers' rule for a `match`: `| 3 -> 0.1 | _ -> x64` is
    // Float64), the held arms are unified first, in source order, so a type
    // clash still reads earlier-arm-first; literal-only arms at the end take
    // the result the others fixed, or join to the widest default.
    let pending = System.Collections.Generic.List<Expr * TypedExpr>()
    // G647: an arm that ends in an array or tuple literal is held back in the
    // same way, for the widths of its cells and components.
    let structured = System.Collections.Generic.List<Expr * TypedExpr>()
    let swaps = System.Collections.Generic.List<TypedExpr * TypedExpr>()
    let flushStructured (beside: TypedExpr option) : TypeResult<unit> =
        if structured.Count = 0 then Ok ()
        else
            let arms = List.ofSeq structured
            structured.Clear()
            judgedOthers <- true
            let rec go (xs: ((Expr * TypedExpr) * TypedExpr) list) =
                match xs with
                | [] -> Ok ()
                | ((body, old), tNew) :: rest ->
                    swaps.Add((old, tNew))
                    if body.Span.StartLine > 0 then setCurrentExprSpan body.Span
                    unifyArm body tNew |> Result.bind (fun _ -> go rest)
            adaptArmPeers env ((arms |> List.map snd) @ Option.toList beside)
            |> Result.bind (fun adapted -> go (List.zip arms (List.take arms.Length adapted)))
    let flushPendingBeside (beside: IRType option) (target: ElemType option) : TypeResult<unit> =
        let arms = List.ofSeq pending
        pending.Clear()
        let retyped =
            match target with
            | Some et ->
                // R29: a literal-only arm that does not fit the width the
                // other arms fixed is BL3020 at the literal (the `if`'s rule).
                (match arms |> List.tryPick (fun (_, t) -> peerLiteralMisfit env et t) with
                 | Some e -> Error e
                 | None -> Ok (arms |> List.map (fun (b, t) -> (b, t, retypeLiteralOnly env.Shared.Subst et t |> Option.defaultValue t))))
            | None ->
                // (a generic body's open value fixes the literals too, per instance)
                let peers = arms |> List.map snd
                let joined = beside |> Option.map (fun ty -> peers |> List.map (joinLiteralToOpen env ty))
                let adapted =
                    match joined with
                    | Some js when js |> List.forall Option.isSome -> js |> List.map Option.get
                    | _ -> adaptLiteralPeers env peers
                Ok (List.zip arms adapted |> List.map (fun ((b, t), t') -> (b, t, t')))
        let rec go (xs: (Expr * TypedExpr * TypedExpr) list) =
            match xs with
            | [] -> Ok ()
            | (body, old, tNew) :: rest ->
                swaps.Add((old, tNew))
                if body.Span.StartLine > 0 then setCurrentExprSpan body.Span
                unifyArm body tNew |> Result.bind (fun _ -> go rest)
        retyped |> Result.bind go
    let flushPending = flushPendingBeside None
    let sameClassScalar (t: IRType) =
        match IR.stripUnits (env.Shared.Subst.Resolve t) with
        | IRTScalar et when litClassOf et >= 0 ->
            (match pending |> Seq.tryHead |> Option.bind (fun (_, p) -> literalOnlyElem env.Shared.Subst p) with
             | Some le when litClassOf le = litClassOf et -> Some et
             | _ -> None)
        | _ -> None
    matchWith env scrutinee cases resultTy (fun caseEnv body ->
        // (an arm's range is the array of its positions, as an `if`'s is: G1150)
        inferExpr caseEnv body |> Result.bind (storeRange caseEnv (fun () -> "this arm of the `match`") None) |> Result.bind (fun tBody ->
            let isScalarArm =
                isArityMatch
                && (match IR.stripUnits (env.Shared.Subst.Resolve tBody.Type) with IRTScalar _ -> true | _ -> false)
            if isScalarArm then
                held.Add((body, tBody))
                Ok tBody
            elif not isArityMatch && endsInStructuredLiteral tBody then
                (if pending.Count = 0 then Ok () else flushPending None)
                |> Result.bind (fun () ->
                    structured.Add((body, tBody))
                    // An earlier arm fixed the result: take its widths (the
                    // fixed value of that type stands for it).
                    if judgedOthers then
                        flushStructured (Some (fixedLiteral { tBody with Type = env.Shared.Subst.Resolve resultTy }))
                        |> Result.map (fun () -> tBody)
                    else Ok tBody)
            elif (literalOnlyElem env.Shared.Subst tBody).IsSome then
                flushStructured None |> Result.bind (fun () ->
                match judgedOthers, sameClassScalar resultTy with
                 | true, _ ->
                     // An earlier non-literal arm fixed the result: take it.
                     pending.Add((body, tBody))
                     let target =
                         match IR.stripUnits (env.Shared.Subst.Resolve resultTy) with
                         | IRTScalar et when litClassOf et = litClassOf (literalOnlyElem env.Shared.Subst tBody).Value -> Some et
                         | _ -> None
                     flushPendingBeside (Some resultTy) target |> Result.map (fun () -> tBody)
                 | false, _ ->
                     pending.Add((body, tBody))
                     Ok tBody)
            else
                let r =
                    if pending.Count = 0 then Ok ()
                    else flushPendingBeside (Some tBody.Type) (sameClassScalar tBody.Type)
                r |> Result.bind (fun () -> flushStructured (Some tBody)) |> Result.bind (fun () ->
                    judgedOthers <- true
                    convertedArm caseEnv (List.ofSeq measured) tBody |> Result.bind (fun tBody ->
                        unifyArm body tBody |> Result.map (fun arm ->
                            measured.Add tBody
                            arm)))))
    |> Result.bind (fun tMatch ->
        (if pending.Count = 0 then Ok () else flushPending None)
        |> Result.bind (fun () -> flushStructured None)
        |> Result.map (fun () ->
            if swaps.Count = 0 then tMatch
            else
                let swap (b: TypedExpr) =
                    match swaps |> Seq.tryFind (fun (old, _) -> obj.ReferenceEquals (old, b)) with
                    | Some (_, tNew) -> tNew
                    | None -> b
                match tMatch.Kind with
                | TExprMatch (sc, cs) ->
                    { tMatch with
                        Kind = TExprMatch (sc, cs |> List.map (fun c -> { c with Body = swap c.Body }))
                        Type = env.Shared.Subst.Resolve resultTy }
                | _ -> { tMatch with Type = env.Shared.Subst.Resolve resultTy })
        |> Result.map (fun tMatch ->
            if unitLeftOpen.Value then { tMatch with Type = IR.unitAnnotate (stripUnitsDeep env.Shared.Subst resultTy) unitOpen } else tMatch))
    |> Result.bind (fun tMatch ->
        if held.Count = 0 then Ok tMatch
        else
            let arrayish =
                judgedOthers
                && (match IR.stripUnits (env.Shared.Subst.Resolve resultTy) with
                    | ArrayElem _ -> true
                    | IRTInfer v ->
                        (match env.Shared.Subst.GetArityConstraint v, env.Shared.Subst.GetRankLowerBound v with
                         | Some k, _ when k >= 1 -> true
                         | _, Some k when k >= 1 -> true
                         | _ -> false)
                    | _ -> false)
            let rec go (arms: (Expr * TypedExpr) list) =
                match arms with
                | [] -> Ok ()
                | (body, tBody) :: rest ->
                    if body.Span.StartLine > 0 then setCurrentExprSpan body.Span
                    let r =
                        if not arrayish then unifyArm body tBody |> Result.map ignore
                        else
                            match IR.stripUnits (env.Shared.Subst.Resolve resultTy) with
                            | ArrayElem arr ->
                                unify env.Shared.Subst (IR.stripUnits tBody.Type) (IR.stripUnits arr.ElemType)
                                |> flipMismatch
                                |> withUnifyContext "the element of this scalar arm vs the arms of this `match arity(..)`"
                            | _ -> Ok ()
                    r |> Result.bind (fun () -> go rest)
            go (List.ofSeq held) |> Result.map (fun () ->
                (match IR.stripUnits (env.Shared.Subst.Resolve resultTy) with
                 | IRTInfer v when arrayish -> env.Shared.Subst.MarkPolymorphic v
                 | _ -> ())
                { tMatch with Type = env.Shared.Subst.Resolve resultTy }))
    |> Result.map (compareChosenLengths env "the first arm of this `match` has")

/// Bidirectional match: push the `expected` type into each arm body via
/// `checkExpr`, so a literal (or scalar) arm can flex to the expected
/// `T`/`T^k` instead of pinning the result to its concrete type -- this is what
/// lets `comoment_prod`'s `| 0 -> 1` defer into the `-> T^1` return.
///
/// checkExpr's verdict STANDS. This used to fall back to inference plus a
/// lenient unify when the body check failed, which swallowed the specific
/// error: a 2-element literal arm checked against `Idx<3>` passed here (and
/// died later as BL7001) while the same literal outside a match is BL3007.
and checkMatch env (expected: IRType) scrutinee cases : TypeResult<TypedExpr> =
    matchWith env scrutinee cases expected (fun caseEnv body -> checkExpr caseEnv expected body)
    |> Result.map (compareChosenLengths env "the declared type has")

/// Mechanism 2 -- scalar -> concretely-shaped-array broadcast fill. When a scalar
/// value is checked against a concrete array type whose extents are statically
/// known (`let a: Array<f64, Idx<3>> = s`), materialize a fill that broadcasts
/// the scalar across the shape: one `replicate` level per index, innermost
/// first, so the outermost node carries the full target type. Element types must
/// match exactly (no implicit int->float). Returns None when not applicable --
/// including a shapeless rank-k var, whose shape isn't known here -- so the
/// caller's normal mismatch error is preserved.
and tryScalarFill (env: TypeEnv) (tE: TypedExpr) (expected: IRType) : TypedExpr option =
    match env.Shared.Subst.Resolve tE.Type, env.Shared.Subst.Resolve expected with
    | IRTScalar se, ArrayElem arr
        when arr.ElemType = IRTScalar se
             && not arr.IndexTypes.IsEmpty
             && arr.IndexTypes |> List.forall (fun ix ->
                    match ix.Extent with IRLit (IRLitInt n) -> n <= int64 System.Int32.MaxValue | _ -> false) ->
        // Build nested array literals: the outer index gives N rows, each row is
        // the fill over the remaining indices; the innermost row is N copies of
        // the scalar. Mirrors the array-literal checking arm so it declares a
        // real array binding (unlike replicate/IRSequence, which defers).
        let rec build (idxs: IRIndexType list) : TypedExpr =
            match idxs with
            | [] -> tE
            | outer :: rest ->
                let n = match outer.Extent with IRLit (IRLitInt v) -> int v | _ -> 0
                let thisArrTy = { arr with IndexTypes = idxs }
                let rowExpr = if rest.IsEmpty then tE else build rest
                mkTyped (TExprArrayLit (List.replicate n rowExpr, thisArrTy)) (mkArrayLike thisArrTy)
        Some (build arr.IndexTypes)
    | _ -> None

/// A BLOCK LAMBDA BOUND TO A NAME IS A NESTED FUNCTION (design-finding note 3,
/// the owner's ruling of 2026-12-19: "Lambdas should behave like functions do,
/// aside from the anonymity"; formalism 4.3). A `let f = lambda(..)` bound in a
/// block is typed, generalized and instantiated exactly as `function f(..) =
/// ..` in the same place would be: it is bound as a nested `function` is
/// (BindConst: its unannotated parameters generic, each call, kernel slot or
/// alias taking its own instance, one lifted body per type by IR
/// monomorphization). This replaces D5's monomorphic-first check and its
/// retries: there is one reading.
///
/// Eligible -- what makes a binding a variable rather than a declaration: a
/// plain `let NAME = lambda(...)` (not `let mut`, no type ascription on the
/// binding), some parameter unannotated or annotated with a type VARIABLE (a
/// lambda whose parameters all have concrete types has one type either way),
/// not self-referencing (a `let` does not see its own name), and NAME never
/// assigned in the rest of the block (a reassigned binding holds several values
/// of one type). Scope-aware: an inner binding of the same name is another
/// variable.
///
/// A lambda whose parameters are all annotated (`lambda(v: T) -> v + v`, G546),
/// or that has a `where` clause (G539), and whose ONE use is a map's kernel
/// stays the value: that kernel binds its variables and reads its clause, and
/// there is no second use to give an instance to.
///
/// Returns the block's statements with the eligible bindings marked, or None.
and private generalizableBlockLambdas (env: TypeEnv) (stmts: Stmt list) (finalExpr: Expr option) : Stmt list option =
    let mapPre = Blade.Unfold.mapExprPre
    let arr = List.toArray stmts
    // Is NAME (this binding, not an inner one of the same name) ASSIGNED in
    // `e`? Every assignment whose target's root is NAME is rewritten to a bare
    // `NAME`, every other occurrence of NAME erased; the scope-aware free-name
    // walk (collectFreeVars) then finds NAME free only at an assignment of the
    // outer binding.
    let assignedIn (name: string) (e: Expr) =
        let rec root (x: Expr) =
            match x.Kind with
            | ExprKind.ExprVar n -> Some n
            | ExprKind.ExprApp (f, _) -> root f
            | ExprKind.ExprField (y, _) | ExprKind.ExprTupleIndex (y, _) | ExprKind.ExprTyped (y, _) -> root y
            | _ -> None
        let marker (x: Expr) = mkExpr x.Span (ExprKind.ExprVar name)
        let rec rw (x: Expr) : Expr = mapPre f x
        and f (x: Expr) : Expr option =
            match x.Kind with
            | ExprKind.ExprAssign (l, r) when root l = Some name ->
                Some (mkExpr x.Span (ExprKind.ExprTuple [ marker x; rw r ]))
            | ExprKind.ExprVar n when n = name -> Some (mkExpr x.Span (ExprKind.ExprLit (LitBool true)))
            | ExprKind.ExprBlock (ss, fin) ->
                let rec stmt (s: Stmt) : Stmt =
                    match s with
                    | StmtSpanned (inner, sp) -> StmtSpanned (stmt inner, sp)
                    | StmtAssign (l, _, r) when root l = Some name -> StmtExpr (mkExpr x.Span (ExprKind.ExprTuple [ marker x; rw r ]))
                    | StmtAssign (l, op, r) -> StmtAssign (rw l, op, rw r)
                    | StmtLet b -> StmtLet { b with Value = rw b.Value }
                    | StmtExpr y -> StmtExpr (rw y)
                    | StmtForIn (v, range, body) -> StmtForIn (v, rw range, body |> List.map stmt)
                Some (mkExpr x.Span (ExprKind.ExprBlock (ss |> List.map stmt, Option.map rw fin)))
            | _ -> None
        Set.contains name (collectFreeVars Set.empty (rw e))
    let mutable any = false
    let marked =
        arr |> Array.mapi (fun i raw ->
          let isOnlyMapKernel (rest: Expr) =
            match unwrapStmt raw with
            | StmtLet { Pattern = { Kind = PatternKind.PatVar name } } ->
                namedLambdaMapKernelUses name rest = 1
                && not (namedLambdaUsedOutsideMapKernels name Set.empty rest)
            | _ -> false
          match unwrapStmt raw with
            | StmtLet b when b.Mutability = BindLet && b.Type.IsNone ->
                (match b.Pattern.Kind, b.Value.Kind with
                 // (A `where` clause -- comm / omp -- is kernel metadata: a nested
                 // function's kernel instance takes it from the declaration's
                 // record, noteNestedFunctionClause, G539.)
                 | PatternKind.PatVar name, ExprKind.ExprLambda (parms, whereClause, body)
                       when not parms.IsEmpty
                            && parms |> List.exists (fun p ->
                                match p.Type with
                                | None | Some (TyPoly _) -> true
                                | Some _ -> openLambdaParam env p) ->
                     let rest = mkExpr noSpan (ExprKind.ExprBlock (List.ofArray (arr[i + 1 ..]), finalExpr))
                     // A parameter written with a bare variable (`c: T`) is judged as an
                     // unannotated one by the declaration-gap test below.
                     let gapParms =
                         parms |> List.map (fun p -> if isBareTypeVarParam env p then { p with Type = None } else p)
                     let annotated = parms |> List.forall _.Type.IsSome
                     let selfRef = Set.contains name (collectFreeVars (parms |> List.map (_.Name) |> Set.ofList) body)
                     // (A field or component read is the declaration's when the lambda is
                     // only called -- BL3024, as at top level (G542) --, and keeps the one-
                     // value reading under any other use, as at top level.)
                     let readsField =
                         namedLambdaDeclarationGap gapParms body && namedLambdaUsedAsValue name Set.empty rest
                     // (`reynolds(g)` symmetrizes `g` whatever its clause claims: a
                     // lambda with a clause and no other use stays the kernel it is.)
                     let onlySymmetrized =
                         whereClause.IsSome
                         && not (Set.contains name (collectFreeVars Set.empty (rest |> Blade.Unfold.mapExprPre (fun e ->
                                match e.Kind with
                                | ExprKind.ExprReynolds ({ Kind = ExprKind.ExprVar n }, _) when n = name -> Some (inheritSpan e (ExprKind.ExprTuple []))
                                | _ -> None))))
                     if not selfRef && not readsField && not (assignedIn name rest) && not onlySymmetrized
                        && clauseRidesNestedFunction whereClause
                        && not ((annotated || whereClause.IsSome) && isOnlyMapKernel rest) then
                         any <- true
                         let s = StmtLet { b with Mutability = BindConst }
                         (match raw with
                          | StmtSpanned (_, sp) -> StmtSpanned (s, sp)
                          | _ -> s)
                     else raw
                 | _ -> raw)
            | _ -> raw)
    if any then Some (List.ofArray marked) else None

and inferBlock env stmts finalExpr (expectedFinal: IRType option) : TypeResult<TypedExpr> =
    // Push a checking-position expected type into the final expression
    // so a block that ends in a literal/match arm flexes (bidirectional).
    inferBlockWith env stmts finalExpr (fun curEnv e ->
        match expectedFinal with
        | Some ty -> checkExpr curEnv ty e
        | None -> inferExpr curEnv e)

/// A block whose last expression `judgeFinal` types, in the block's own scope.
and inferBlockWith env stmts finalExpr (judgeFinal: TypeEnv -> Expr -> TypeResult<TypedExpr>) : TypeResult<TypedExpr> =
    // `let g = reynolds(k)` binds a lambda (gap G1056), generic as a written one is.
    // (Of a function this block declares, k is not in scope yet: inferLetBindingValue.)
    let rec asWritten (stmt: Stmt) =
        match stmt with
        | StmtSpanned (inner, sp) -> StmtSpanned (asWritten inner, sp)
        | StmtLet ({ Value = { Kind = ExprKind.ExprReynolds _ } } as b) ->
            (match reynoldsFunction env b.Value with
             | Ok value -> StmtLet { b with Value = value }
             | Error _ -> stmt)
        | _ -> stmt
    let stmts = stmts |> List.map asWritten
    match generalizableBlockLambdas env stmts finalExpr with
    | None -> inferBlockCore env stmts finalExpr judgeFinal
    | Some generalized -> inferBlockCore env generalized finalExpr judgeFinal

/// The obligations of a nested function that its calls are judged by: every kind whose
/// variable is still open (formalism 2.4 and 4.3, G933).
and private nestedCallObligations (env: TypeEnv) (obligations: seq<GenericObligation>) : GenericObligation list =
    obligations
    |> Seq.filter (fun ob ->
        match env.Shared.Subst.Resolve (IRTInfer (genericObligationVar ob)) |> IR.stripUnits with
        | IRTInfer _ -> true
        | _ -> false)
    |> List.ofSeq

/// What the calls and the value uses of a nested function (a block's `function`, a named block lambda, or
/// the array variant of either) are judged by, recorded once its body is typed as a declaration's is
/// (checkFunctionDeclBody): its arrow parameters, what its body observes, its units, its own obligations,
/// and the source its instances are checked from (G540; checkNestedVariant). `env` is the block's scope at
/// the definition, `sigVarLo` the first type variable the definition minted.
and private recordNestedFunction (env: TypeEnv) (binding: Binding) (funcId: IRId) (sigVarLo: int) (isRecursive: bool)
                                 (obligations: ResizeArray<GenericObligation>) (info: TypedLambdaInfo) : TypeResult<unit> =
    let shared = env.Shared
    let settled = settleDeclArrowApps env funcId (info.Params |> List.map _.Type)
    noteAxisSubscriptParams env funcId info.Params info.Body
    noteTupleInstanceParams env funcId (info.Params |> List.map (fun tp -> (tp.Index, tp.Type))) info.Body
    (match binding.Value.Kind with
     | ExprKind.ExprLambda (parms, _, _) when parms.Length = info.Params.Length ->
         noteMixedRankParams env funcId (parms |> List.map _.Type) (info.Params |> List.map (fun tp -> (tp.Index, tp.Type))) info.Body
     | _ -> ())
    noteKeyObservations env obligations info.Body
    recordNestedUnits env funcId binding.Type.IsNone info
    recordDerivedDemands env sigVarLo obligations
    shared.FuncSigVarRange[funcId] <- (sigVarLo, shared.Subst.NextId)
    // Its own obligations, while their variable is still open
    // (a variable the body settled decided the judgment there).
    let kept = nestedCallObligations env obligations
    if not kept.IsEmpty then
        let prior =
            match shared.FuncGenericObligations.TryGetValue funcId with
            | true, obs -> obs
            | _ -> []
        shared.FuncGenericObligations[funcId] <- prior @ kept
    let isPack = info.Params |> List.exists (fun tp -> (shared.Subst.Resolve tp.Type).IsIRTPoly)
    recordCoIterations env funcId (info.Params |> List.map (_.VarId)) info.Body
    // Which row a map with this kernel hands back is read from the body, as a declaration's is (rowInlineFn, G1121).
    (match binding.Pattern.Kind with
     | PatternKind.PatVar name when not isRecursive && not isPack && not (shared.AssignedNames.Contains name) ->
         shared.FuncRowBodies[funcId] <- (info.Params |> List.map (_.VarId), info.Body)
     | _ -> ())
    (match binding.Value.Kind, binding.Pattern.Kind with
     | _ when isRecursive -> shared.RecursiveNestedFunctions.Add funcId |> ignore
     | ExprKind.ExprLambda (parms, whereClause, body), PatternKind.PatVar name
             when not isPack && not (match binding.Type with Some (TyFunc _) -> true | _ -> false)
                  && (not kept.IsEmpty
                      || shared.FuncArrowObligations.ContainsKey funcId
                      || shared.FuncTupleInstanceParams.ContainsKey funcId
                      || shared.FuncAxisSubscriptParams.ContainsKey funcId
                      || shared.FuncAxisLabelParams.ContainsKey funcId
                      || info.Params |> List.exists (fun tp -> not (Set.isEmpty (freeInferVars shared.Subst (shared.Subst.Resolve tp.Type))))) ->
         shared.ArrowDeclSources[funcId] <- (lambdaSource binding name parms whereClause body, env, Map.empty, funcId)
         shared.NestedInstanceSources.Add funcId |> ignore
     | _ -> noteOpenLambda env binding funcId info)
    settled

/// The declaration a named lambda, or a nested function, is an instance source as.
and private lambdaSource (binding: Binding) (name: string) (parms: LambdaParam list) (whereClause: WhereClause option) (body: Expr) : FunctionDecl =
    { Name = name; TypeParams = []
      Params =
          parms |> List.map (fun p ->
              { Name = p.Name; Type = p.Type; Mutability = Immutable
                Default = p.Default; NameSpan = p.NameSpan } : ParamDecl)
      // (a nested `function`'s return type is its binding's annotation)
      WhereClause = whereClause; ReturnType = binding.Type; Body = body
      IsStatic = false; NameSpan = binding.Pattern.Span }

/// A named lambda or a nested function with a parameter of open length takes a filtered array as a declared
/// function does (decision G1053): the instance is the lambda checked again at the use
/// (TypeCheckInferDecl.checkNestedVariant). One that calls itself has none.
and internal noteOpenLambda (env: TypeEnv) (binding: Binding) (funcId: IRId) (info: TypedLambdaInfo) : unit =
    let shared = env.Shared
    match binding.Value.Kind, binding.Pattern.Kind with
    | ExprKind.ExprLambda (parms, whereClause, body), PatternKind.PatVar name
            when not (shared.RecursiveNestedFunctions.Contains funcId) && not (shared.ArrowDeclSources.ContainsKey funcId)
                 && not (match binding.Type with Some (TyFunc _) -> true | _ -> false)
                 && parms.Length = info.Params.Length
                 && List.exists2 (fun (p: LambdaParam) (tp: TypedParam) -> takesOpenLength env p.Type tp.Type) parms info.Params ->
        shared.OpenLengthSources[funcId] <- (lambdaSource binding name parms whereClause body, env, Map.empty, funcId)
        shared.NestedInstanceSources.Add funcId |> ignore
    | _ -> ()

/// The array variant of the nested function `binding`, typed in the environment of its definition: the same
/// surface body, checked as a declaration's (inferLambdaFullHinted reads `DeclarationBodies`).
and private nestedArrayVariant (defEnv: TypeEnv) (binding: Binding) : TypedBinding option =
    match binding.Pattern.Kind, binding.Value.Kind with
    | PatternKind.PatVar name, ExprKind.ExprLambda (_, _, body) ->
        let shared = defEnv.Shared
        let undo = trialRestorePoint defEnv
        shared.NestedFunctionBodies.Add body |> ignore
        shared.DeclarationBodies.Add body |> ignore
        let sigVarLo = shared.Subst.NextId
        let obligations = ResizeArray<GenericObligation>()
        let uses0 = shared.GenericValueUses.Count
        let inferEnv = { defEnv with CurrentGenericObligations = Some obligations }
        let typed = inferLetBindingValue inferEnv binding
        judgeGenericValueUses inferEnv uses0 |> ignore
        shared.NestedFunctionBodies.Remove body |> ignore
        shared.DeclarationBodies.Remove body |> ignore
        (match typed with
         | Ok ({ Kind = TExprLambda info } as tValue0) ->
             let id = shared.Builder.FreshId()
             let tValue = { tValue0 with Kind = TExprLambda { info with SelfBinding = Some (name, id) } }
             (match outerWritesOfBody defEnv defEnv info.Body with [] -> () | ws -> shared.FuncOuterWrites[id] <- ws)
             (match outerReadsOfBody defEnv defEnv info.Body with [] -> () | rs -> shared.FuncOuterReads[id] <- rs)
             (match recordNestedFunction defEnv binding id sigVarLo false obligations info with
              | Ok () ->
                  shared.BinderValues[id] <- tValue
                  Some { Name = name; VarId = id; Type = tValue.Type
                         Identity = None; IsMutable = false; IsLetMut = false; Ascribed = false; Value = tValue
                         SubBindings = []; Destructure = DSPositional; PostChecks = []; ErasedType = None }
              // (a refusal of an application this settled, which may be the enclosing body's)
              | Error e -> raise (TypeErrorRaised (e, None)))
         | _ ->
             undo ()
             None)
    | _ -> None

and inferBlockCore env stmts finalExpr (judgeFinal: TypeEnv -> Expr -> TypeResult<TypedExpr>) : TypeResult<TypedExpr> =
    let mutable curEnv = env
    let mutable err : TypeError option = None
    // ResizeArray, not `typedStmts <- typedStmts @ [s]`: the append copied the
    // whole prefix per statement, quadratic in block length. Read back as a
    // list at the (single) exit points, in the same order.
    let typedStmts = ResizeArray<TypedStmt>()
    // The statements, each function's array variant (if a call asked for it) bound right after it.
    let withVariants () =
        typedStmts |> List.ofSeq |> List.collect (fun s ->
            match s with
            | TStmtLet b ->
                (match env.Shared.NestedArrayVariants.TryGetValue b.VarId with
                 | true, variant -> [ s; TStmtLet variant ]
                 | _ -> [ s ])
            | _ -> [ s ])

    // A WORK LIST rather than a plain `for`: a windowed `let rec`
    // (recArrayWindowDecision, the PM33/PM34 ring) replaces itself with its
    // ring/snapshot statements AND rewrites the rest of the block -- its later
    // `NAME(p, ...)` reads become snapshot reads -- before any of it is checked.
    let pending = ResizeArray<Stmt>(stmts: Stmt list)
    let mutable finalExpr = finalExpr
    let mutable pos = 0
    while pos < pending.Count do
        let rawStmt = pending[pos]
        pos <- pos + 1
        if err.IsNone then
            // Unwrap the parser's span annotation and stamp the statement's
            // location for error reporting (see currentStmtSpanStorage).
            let stmt =
                match rawStmt with
                | StmtSpanned (inner, sp) -> setCurrentStmtSpan sp; inner
                | s -> s
            let windowed =
                match stmt with
                | StmtLet b ->
                    (match b.Value.Kind with
                     | ExprKind.ExprRecArray _ ->
                         recArrayWindowDecision curEnv b (pending |> Seq.skip pos |> List.ofSeq) finalExpr
                     | _ -> None)
                | _ -> None
            match windowed with
            | Some (spliced, tail', final') ->
                // The replacement statements carry the binding's own span, so a
                // diagnostic inside them points at the `let rec`.
                let spliced =
                    match rawStmt with
                    | StmtSpanned (_, sp) -> spliced |> List.map (fun s -> StmtSpanned (s, sp))
                    | _ -> spliced
                pending.RemoveRange (pos, pending.Count - pos)
                pending.AddRange spliced
                pending.AddRange tail'
                finalExpr <- final'
            | None ->
            match stmt with
            | StmtSpanned _ ->
                // Unreachable: the parser emits exactly one annotation layer,
                // stripped just above. Loud failure beats a skipped statement.
                Blade.Failure.unreachable "type checker" "inferBlock: a nested StmtSpanned (the parser emits one annotation layer)"
            | StmtLet binding ->
                // Shared annotation handler (inferLetBindingValue): without
                // it, block lets would call plain inferExpr and IGNORE the
                // annotation entirely -- `let mut vy: Float<velocity> = 19.62`
                // would bind vy at the bare synthesized type. Routing through
                // the shared handler gives blocks the same bidirectional
                // checking and annotation-as-canonical-type behavior as
                // top-level and expression-form lets.
                // Named-recursive-lambda unification (Stage 3a): a `let const
                // name = lambda(...)` whose body refers to itself is a
                // function. Bind `name` to a fresh id + type var BEFORE
                // inferring the lambda so a self-reference resolves, exactly
                // as checkFunctionDecl binds a function's name before its
                // body (the nested-`function` desugar lands here). Gated on
                // the body actually referencing `name` (free-var scan), so
                // the common NON-recursive case stays on the original path
                // (no id allocation) and its lowering stays byte-identical.
                //
                // A NESTED FUNCTION is generic exactly as a top-level one is:
                // every variable its declaration mints is recorded against its
                // binder (FuncSigVarRange), so the call judgment instantiates
                // the POLYMORPHIC ones per call (calleeQuantifier) and IR
                // monomorphization specializes the lifted callable per use.
                // Without the range, `{ function idl(x: T) -> T = x; idl(2.0) }`
                // bound the declaration's `T` at its first call and left a
                // `T^1` body open (BL6001). Only `function` / `let static`
                // lambdas (BindConst) -- and a plain `let f = lambda` bound to a
                // name, which inferBlock marks BindConst (design-finding note 3:
                // a named lambda is the declaration it abbreviates; at TOP level,
                // TypeCheck.generalizeArrowLetLambdas).
                let nestedFunction =
                    match binding.Mutability, binding.Pattern.Kind, binding.Value.Kind with
                    | BindConst, PatternKind.PatVar _, ExprKind.ExprLambda _ -> true
                    | _ -> false
                (match nestedFunction, binding.Value.Kind with
                 | true, ExprKind.ExprLambda (_, _, lamBody) -> env.Shared.NestedFunctionBodies.Add lamBody |> ignore
                 | _ -> ())
                let sigVarLo = curEnv.Shared.Subst.NextId
                let selfInfo =
                    match binding.Mutability, binding.Pattern.Kind, binding.Value.Kind with
                    | BindConst, PatternKind.PatVar n, ExprKind.ExprLambda (lamParms, _, lamBody)
                          when Set.contains n
                                   (collectFreeVars (lamParms |> List.map (_.Name) |> Set.ofList) lamBody) ->
                        let ty = curEnv.Shared.Subst.Fresh()
                        let id = curEnv.Shared.Builder.FreshId()
                        Some (n, ty, id)
                    | _ -> None
                let inferEnv =
                    match selfInfo with
                    | Some (n, ty, id) -> bindVarSimple n id ty curEnv
                    | None -> curEnv
                // Open-ended while the body is checked, as checkFunctionDecl's
                // (a recursive call is not instantiated against an unfinished
                // signature); closed once the binding id is known, below.
                (match selfInfo with
                 | Some (_, _, id) when nestedFunction ->
                     curEnv.Shared.FuncSigVarRange[id] <- (sigVarLo, System.Int32.MaxValue)
                 | _ -> ())
                // A NESTED FUNCTION's generic obligations are ITS OWN, judged at each call of it
                // as a top-level declaration's are (genericObligationClash reads
                // FuncGenericObligations by the binder id). Recorded into the
                // ENCLOSING declaration's list only, they were never judged against
                // the nested function's instances: `let dbl = lambda(x) -> x + x`
                // generalized and called with `true` reached the post-mono IRValidate
                // backstop, with no span (R10 remainder). The enclosing list still
                // receives every entry, as before.
                let nestedObligations = ResizeArray<GenericObligation>()
                let inferEnv =
                    if nestedFunction then { inferEnv with CurrentGenericObligations = Some nestedObligations }
                    else inferEnv
                let uses0 = curEnv.Shared.GenericValueUses.Count
                let valueResult = inferLetBindingValue inferEnv binding
                if nestedFunction then
                    // (a generic declaration its body holds as a value: this one's
                    // obligations too; what is refused is reported at the end)
                    judgeGenericValueUses inferEnv uses0 |> ignore
                    curEnv.CurrentGenericObligations |> Option.iter (fun acc -> acc.AddRange nestedObligations)
                match valueResult with
                | Ok tValue0 ->
                    // Confirm the pre-bound name really surfaced as a self-capture
                    // (it will, given the free-var gate above). Keep the
                    // pre-allocated id so the lifted callable's id matches the
                    // body's self-reference; drop the self-name from captures (it
                    // is the function, not a captured value); tie the recursive-call
                    // constraints to the lambda's own type; and record the
                    // self-binding for Lowering. Non-recursive lets fall through
                    // unchanged with a fresh binding id.
                    let tValue0, lengthChecksOf =
                        if binding.Pattern.Kind.IsPatVar then takeLengthChecks curEnv tValue0 else tValue0, (fun _ _ -> [])
                    let tValue0, madeInPlace = if binding.Pattern.Kind.IsPatVar then unwrapMadeStruct tValue0 else tValue0, false
                    let (tValue, varId) =
                        match selfInfo, tValue0.Kind with
                        | Some (n, ty, id), TExprLambda info
                              when info.Captures |> List.exists (fun c -> c.Name = n) ->
                            (match unify curEnv.Shared.Subst ty tValue0.Type with
                             | Error e -> err <- Some e
                             | Ok () -> ())
                            let info' =
                                { info with
                                    Captures = info.Captures |> List.filter (fun c -> c.Name <> n)
                                    SelfBinding = Some (n, id) }
                            ({ tValue0 with Kind = TExprLambda info' }, id)
                        // A GENERIC nested function (its type keeps a
                        // polymorphic signature variable open) takes the
                        // top-level road in lowering too: the self-binding
                        // makes its lifted callable a NAMED function whose id
                        // is the binder's, so every call is a direct call of an
                        // HM function and IR monomorphization specializes it
                        // per use, as it does a top-level declaration. Left
                        // as a let of an anonymous lifted lambda, the calls
                        // went through a local alias no specialization was
                        // requested for (BL6001). Non-generic nested functions
                        // keep their original lowering.
                        | _, TExprLambda info
                              when nestedFunction && info.SelfBinding.IsNone
                                   // ITS OWN variables only: one shared with an
                                   // enclosing generic body (a captured `T`) is
                                   // the enclosing declaration's to specialize.
                                   && (freeInferVars curEnv.Shared.Subst tValue0.Type
                                       |> Set.exists (fun v -> v >= sigVarLo && curEnv.Shared.Subst.IsPolymorphicId v)) ->
                            let id = curEnv.Shared.Builder.FreshId()
                            let n = match binding.Pattern.Kind with PatternKind.PatVar n -> n | _ -> ""
                            ({ tValue0 with Kind = TExprLambda { info with SelfBinding = Some (n, id) } }, id)
                        | _ -> (tValue0, curEnv.Shared.Builder.FreshId())
                    // #17: a nested `function` (or any let-bound lambda) is a callee a
                    // parallel body can name; record the bindings outside it that it
                    // writes, as checkFunctionDecl does for a top-level declaration.
                    (match tValue.Kind with
                     | TExprLambda info ->
                         (match outerWritesOfBody curEnv curEnv info.Body with
                          | [] -> curEnv.Shared.FuncOuterWrites.Remove varId |> ignore
                          | ws -> curEnv.Shared.FuncOuterWrites[varId] <- ws)
                         // N16: and the outside bindings it names, so a function
                         // calling it inherits them (the mut-argument alias check).
                         (match outerReadsOfBody curEnv curEnv info.Body with
                          | [] -> curEnv.Shared.FuncOuterReads.Remove varId |> ignore
                          | rs -> curEnv.Shared.FuncOuterReads[varId] <- rs)
                     | _ -> ())
                    // G539: its `where` clause, for the kernel slots that take an
                    // instance of it, and the verdict on what the clause claims.
                    (match nestedFunction, tValue.Kind, binding.Pattern.Kind with
                     | true, TExprLambda info, PatternKind.PatVar n when err.IsNone ->
                         (match noteNestedFunctionClause curEnv n binding.Pattern.Span varId info with
                          | Some e ->
                              relocateErrorSpan e binding.Pattern.Span
                              err <- Some e
                          | None -> ())
                     | _ -> ())
                    (match selfInfo with
                     | Some (_, _, id) when id <> varId -> curEnv.Shared.FuncSigVarRange.Remove id |> ignore
                     | _ -> ())
                    (match selfInfo, tValue.Kind with
                     | None, TExprLambda info when nestedFunction && info.SelfBinding.IsSome ->
                         let defEnv = curEnv
                         curEnv.Shared.NestedVariantMakers[varId] <- (fun () -> nestedArrayVariant defEnv binding)
                     | _ -> ())
                    (match nestedFunction, tValue.Kind with
                     | true, TExprLambda info ->
                         (match recordNestedFunction curEnv binding varId sigVarLo selfInfo.IsSome nestedObligations info with
                          | Error e -> (if err.IsNone then err <- Some e)
                          | Ok () -> ())
                     | true, _ -> curEnv.Shared.FuncSigVarRange[varId] <- (sigVarLo, curEnv.Shared.Subst.NextId)
                     | false, TExprLambda info when selfInfo.IsNone && binding.Mutability = BindLet -> noteOpenLambda curEnv binding varId info
                     | _ -> ())
                    // A destructuring binding's own name is synthesized from its leaves,
                    // `_(a,b)`: the interpreter's session memo is keyed by binding NAME,
                    // and the old placeholder `_` made every top-level destructure in a
                    // session share one key -- the second cell's `let (c, d) = ...`
                    // adopted the FIRST cell's cached tuple (measured: every later
                    // destructure echoed the first one's values). The leaf set is what
                    // identifies the binding to the session (a rebind of the same
                    // leaves supersedes by name exactly as a plain `let` does). `(`
                    // cannot occur in a user name, so `_(` is the recognizer codegen
                    // and the interpreter use to give the parent its `__tup_N` C++ name.
                    let name =
                        match binding.Pattern.Kind with
                        | PatternKind.PatVar n -> n
                        | _ -> "_(" + String.concat "," (patternNames binding.Pattern) + ")"
                    let identity = match binding.Pattern.Kind with PatternKind.PatVar n -> Some (AIDVariable n) | _ -> None
                    let assign = assignOfBindingMut binding.Mutability
                    (blockLocalVids ()).Add varId |> ignore   // a block let (the reduce alias chase, G60)
                    curEnv.Shared.BinderValues[varId] <- tValue   // R10: aliases are followed by binder id
                    noteIntDefaultLet curEnv binding varId tValue
                    (if not nestedFunction then noteWrittenType curEnv varId binding.Type)
                    curEnv <- bindVarFull name varId tValue.Type identity assign (Some tValue) curEnv
                    // Dist provenance: in-block dist lets (e.g. `let h =
                    // 2.0 * d` on a licensed parameter) derive from the RHS.
                    (match curEnv.Shared.Subst.Resolve tValue.Type with
                     | IRTDist _ ->
                         let prov = provenanceOfSurface curEnv binding.Value
                         if not (Set.isEmpty prov) then curEnv.Shared.Provenance[varId] <- prov
                     | _ -> ())
                    // Destructuring in a block: bind the leaves AND record them
                    // as SubBindings so Lowering emits their projection lets
                    // (mirrors checkDecl's DeclLet path) -- without this the
                    // leaf VarIds are never introduced in the IR, a dangling
                    // VarId for any in-body `let (x, y) = p` (or `let Point
                    // { x, y } = p`, bound not at all). All three shapes live
                    // in stmtDestructureBindings, shared with the for-in body
                    // path (inferForIn) since a loop body IS a block scope.
                    let mutable subBindings : (string * IRId * IRType) list = []
                    // Shape tag handed to Lowering (see TypedAst.DestructureShape).
                    let mutable destructure = DSPositional
                    (match stmtDestructureBindings curEnv binding.Pattern tValue with
                     | Error e -> err <- Some e
                     | Ok (leafEnv, leaves, shape) ->
                        curEnv <- leafEnv
                        subBindings <- leaves
                        destructure <- shape)
                    // Mutual-group check-point (block-level twin of the
                    // top-level DeclLet hook).
                    let mutualChecks =
                        match mutualBindingObligation curEnv binding with
                        | Ok None -> []
                        | Ok (Some (group, memberToLeaf)) ->
                            match synthesizeMutualChecks curEnv group memberToLeaf with
                            | Ok checks -> checks
                            | Error e -> err <- Some e; []
                        | Error e -> err <- Some e; []
                    // Constrained-struct binding: check at every assignment.
                    // A bounded-primitive ANNOTATION (section 2.4) guards the same
                    // way, from the surface type -- bounds are erased before
                    // IRType, so tValue.Type cannot carry them.
                    let structChecks =
                        match binding.Pattern.Kind with
                        | PatternKind.PatVar n ->
                            let subject = mkExpr binding.Pattern.Span (ExprVar n)
                            noteBoundedBinder curEnv n varId (if nestedFunction then None else binding.Type)
                            if madeInPlace then synthesizeStructChecks curEnv tValue.Type subject else Ok []
                        | _ -> Ok []
                        // (a nested function's written type is its RETURN's: its body checks it)
                        |> Result.bind (fun sc ->
                            bindingBoundChecks curEnv binding.Pattern (if nestedFunction then None else binding.Type)
                            |> Result.map (fun bc -> sc @ bc))
                        |> function
                            | Ok cs -> cs |> List.map (fun c -> (curEnv.Shared.Builder.FreshId(), c))
                            | Error e -> err <- Some e; []
                    let postChecks = lengthChecksOf name varId @ mutualChecks @ structChecks
                    // Deferred former (Arity = None): emit inert; every <@> use
                    // rebuilds it inline. Env keeps the real former for <@>.
                    let isDeferredFormer =
                        match curEnv.Shared.Subst.Resolve tValue.Type with
                        | IRTLoop { Kind = LKObject; Arity = None } -> true
                        | _ -> false
                    let tb : TypedBinding = {
                        Name = name; VarId = varId
                        Type = (if isDeferredFormer then IRTUnit else tValue.Type)
                        Identity = identity; IsMutable = (assign <> ReadOnly); IsLetMut = (assign = MutPassable); Ascribed = binding.Type.IsSome
                        Value = (if isDeferredFormer then mkTyped (TExprLit LitUnit) IRTUnit else tValue)
                        SubBindings = subBindings |> List.map (fun (n, id, ty) -> (n, id, curEnv.Shared.Subst.Resolve ty))
                        Destructure = destructure
                        PostChecks = postChecks
                        ErasedType = (if isDeferredFormer then Some (curEnv.Shared.Subst.Resolve tValue.Type) else None)
                    }
                    typedStmts.Add (TStmtLet tb)
                | Error e -> err <- Some e
            | StmtAssign (lhs, _, rhs) ->
                match inferExpr curEnv lhs, inferExpr curEnv rhs with
                | Ok tL, Ok tR ->
                    // Constrained-struct target: guard after the store.
                    let assignChecks () =
                        match structChecksForAssign curEnv lhs tL with
                        | Ok cs -> cs |> List.map TStmtExpr
                        | Error e -> err <- Some e; []
                    // Check assignability of LHS (shared with the expression
                    // -position site so the two cannot drift).
                    match assignTargetError curEnv tL with
                    | Some e ->
                        // (Located at the target, as in expression position.)
                        if tL.Span.StartLine > 0 then setCurrentExprSpan tL.Span
                        err <- Some e
                    | None ->
                        let _ = unify curEnv.Shared.Subst tL.Type tR.Type
                        // (a whole array rebound: its length is the name's)
                        (match staticExtentClash curEnv.Shared.Subst tL.Type tR.Type with
                         | Some (d, e, a) when tL.Kind.IsTExprVar ->
                             if tR.Span.StartLine > 0 then setCurrentExprSpan tR.Span
                             err <- Some (ExtentAscribeMismatch ("this value, against its declared type", d + 1, e, a))
                         | _ -> ())
                        typedStmts.AddRange (assignStated curEnv tL tR)
                        typedStmts.AddRange (assignChecks ())
                | Error e, _ | _, Error e -> err <- Some e
            | StmtExpr e ->
                match inferExpr curEnv e with
                | Ok tE -> typedStmts.Add (TStmtExpr tE)
                | Error e -> err <- Some e
            | StmtForIn (varName, rangeExpr, bodyStmts) ->
                match inferForIn curEnv varName rangeExpr bodyStmts with
                | Ok tStmt -> typedStmts.Add tStmt
                | Error e -> err <- Some e

    match err with
    | Some e -> Error e
    | None ->
        match finalExpr with
        | Some e ->
            judgeFinal curEnv e |> Result.map (fun tF ->
                mkTyped (TExprBlock (withVariants (), Some tF)) tF.Type)
        | None -> Ok (mkTyped (TExprBlock (withVariants (), None)) IRTUnit)

/// Leaf bindings for a destructuring `let` in STATEMENT position. Returns the
/// environment extended with every leaf, the (name, id, type) sub-binding
/// list Lowering projects from, and the shape tag (TypedAst.DestructureShape).
///
/// Shared because a for-in body is a block scope, so inferBlock's TStmtLet
/// and inferForIn's StmtLet must answer identically about what a pattern
/// binds and at what types -- diverging (e.g. inferForIn hardcoding
/// `SubBindings = []`) fails silently: the primary binding takes the
/// synthetic "_", and each leaf name resurfaces as UnboundVariable. Leaf
/// TYPES come from the same helpers checkDecl/DeclLet reads
/// (consDestructureLeaves, structFieldTypesOf), so the two positions cannot
/// drift on typing rules. A non-destructuring pattern records nothing.
and stmtDestructureBindings (env: TypeEnv) (pat: Pattern) (tValue: TypedExpr)
                            : TypeResult<TypeEnv * (string * IRId * IRType) list * DestructureShape> =
    let valueTy = tValue.Type
    let mutable e = env
    let mutable subs : (string * IRId * IRType) list = []
    let bindLeaf (n: string) (ty: IRType) =
        let subId = e.Shared.Builder.FreshId()
        subs <- subs @ [(n, subId, ty)]
        e <- bindVarSimple n subId ty e
    // A compound leaf (nested tuple/struct pattern) is not recursively
    // destructured here; its names bind at fresh type vars so a later reference
    // resolves to *something* instead of cascading UnboundVariable errors.
    // Same conservative rule as checkDecl/DeclLet.
    let bindCompound (p: Pattern) =
        for n in patternNames p do bindLeaf n (e.Shared.Subst.Fresh())
    match pat.Kind with
    | PatternKind.PatTuple pats ->
        match tupleDestructureArityError env pats valueTy with
        | Some err -> Error err
        | None ->
        // Each leaf, at any depth, takes the type of the component it names
        // and reads it along its own path (tuplePatternLeaves).
        tuplePatternLeaves env pats valueTy
        |> Result.map (fun leaves ->
            for (n, _, eTy) in leaves do bindLeaf n eTy
            (e, subs, DSTupleAt (leaves |> List.map (fun (_, path, _) -> path))))
    | PatternKind.PatCons (h, t) ->
        // `let head :: tail = tup`. Flatten/typing/reject rules live in
        // consDestructureLeaves, shared with the top-level, `let static` and
        // expression-position forms. A scrutinee that cannot be split is a
        // hard error, never fresh type vars (which would zonk to Float64
        // while Lowering projects positionally -- a silent miscompile).
        consDestructureLeaves env valueTy h t
        |> Result.map (fun leaves ->
            for (n, ty) in leaves do bindLeaf n ty
            (e, subs, DSConsRest))
    | PatternKind.PatStruct (_, fieldPats) ->
        // `let Point { x, y } = p`. Leaves matched BY NAME (Lowering projects
        // via IRFieldAccess on the leaf's own name), so a missing/extra field
        // can't shift another leaf's field. structFieldTypesOf returns []
        // for an unregistered struct, so a leaf falls back to a fresh var
        // rather than silently taking another field's type.
        let fieldTypeMap = Map.ofList (structFieldTypesOf env valueTy)
        for (fieldName, p) in fieldPats do
            (match p.Kind with
             | PatternKind.PatVar n ->
                let eTy =
                    match Map.tryFind fieldName fieldTypeMap with
                    | Some ty -> e.Shared.Subst.Resolve ty
                    | None -> e.Shared.Subst.Fresh()
                bindLeaf n eTy
             | _ -> bindCompound p)
        Ok (e, subs, DSPositional)
    | _ -> Ok (env, [], DSPositional)

/// Infer one for-in loop statement. Recursive so loops nest to any depth
/// (required by the ML-module layers and grad-generated adjoint loops).
/// The loop variable binds as Int64 in the body scope; body lets stay local
/// to the loop (they do NOT leak past it), matching block-scope rules.
and inferForIn (env: TypeEnv) (varName: string) (rangeExpr: Expr) (bodyStmts: Stmt list) : TypeResult<TypedStmt> =
    match rangeExpr.Kind with
    | ExprKind.ExprDotDot (lo, hi) ->
        match inferExpr env lo, inferExpr env hi with
        | Error e, _ | _, Error e -> Error e
        | Ok tLo, Ok tHi ->
            // Desugared loops bypass ExprDotDot inference, but their bounds
            // have the same Int64 index context as an ordinary range.
            let indexBound t =
                match literalOnlyElem env.Shared.Subst t with
                | Some le when litClassOf le = 0 ->
                    retypeLiteralOnly env.Shared.Subst ETInt64 t |> Option.defaultValue t
                | _ -> t
            let tLo, tHi = indexBound tLo, indexBound tHi
            let varId = env.Shared.Builder.FreshId()
            // A `let rec` step ordinal over a named axis: its lower bound is
            // ascribed with the axis (SharedTables.RecStepVars).
            let varTy =
                match lo.Kind, IR.stripUnits (env.Shared.Subst.Resolve tLo.Type) with
                | ExprKind.ExprTyped _, IRTIdxTagged (_, IRefNamed tag) when not (tag.StartsWith "__") ->
                    env.Shared.RecStepVars[varId] <- tag
                    IRTIdxTagged (IRTScalar ETInt64, IRefNamed tag)
                | _ -> IRTScalar ETInt64
            let loopEnv = bindVarSimple varName varId varTy env
            let mutable bodyEnv = loopEnv
            let mutable bodyErr = None
            // ResizeArray for the same reason as inferBlock's typedStmts (these
            // two statement walkers are deliberate twins).
            let typedBodyStmts = ResizeArray<TypedStmt>()
            for bodyStmt in bodyStmts do
                if bodyErr.IsNone then
                    let bodyStmt =
                        match bodyStmt with
                        | StmtSpanned (inner, sp) -> setCurrentStmtSpan sp; inner
                        | s -> s
                    match bodyStmt with
                    | StmtSpanned _ ->
                        Blade.Failure.unreachable "type checker" "inferForIn: a nested StmtSpanned (the parser emits one annotation layer)"
                    | StmtLet binding ->
                        // A synthesized loop body is still a binding scope:
                        // honor annotations and internal literal flexibility
                        // exactly as inferBlock does.
                        match inferLetBindingValue bodyEnv binding with
                        | Ok tValue ->
                            let bName = match binding.Pattern.Kind with PatternKind.PatVar n -> n | _ -> "_"
                            let bId = bodyEnv.Shared.Builder.FreshId()
                            let assign = assignOfBindingMut binding.Mutability
                            (blockLocalVids ()).Add bId |> ignore
                            bodyEnv <- bindVarFull bName bId tValue.Type None assign (Some tValue) bodyEnv
                            // Destructuring inside a loop body: routed through
                            // the same stmtDestructureBindings inferBlock uses
                            // (a loop body IS a block scope), so every shape
                            // -- tuple, cons, struct -- binds its leaves
                            // instead of leaving them to resurface later as
                            // UnboundVariable.
                            let mutable subBindings : (string * IRId * IRType) list = []
                            let mutable destructure = DSPositional
                            (match stmtDestructureBindings bodyEnv binding.Pattern tValue with
                             | Error e -> bodyErr <- Some e
                             | Ok (leafEnv, leaves, shape) ->
                                bodyEnv <- leafEnv
                                subBindings <- leaves
                                destructure <- shape)
                            noteBoundedBinder bodyEnv bName bId binding.Type
                            let boundChecks =
                                match bindingBoundChecks bodyEnv binding.Pattern binding.Type with
                                | Ok cs -> cs |> List.map (fun c -> (bodyEnv.Shared.Builder.FreshId(), c))
                                | Error e -> bodyErr <- Some e; []
                            let tb : TypedBinding = {
                                Name = bName; VarId = bId; Type = tValue.Type
                                Identity = None; IsMutable = (assign <> ReadOnly); IsLetMut = (assign = MutPassable); Ascribed = false; Value = tValue
                                SubBindings = subBindings |> List.map (fun (n, id, ty) -> (n, id, bodyEnv.Shared.Subst.Resolve ty))
                                Destructure = destructure; PostChecks = boundChecks; ErasedType = None
                            }
                            typedBodyStmts.Add (TStmtLet tb)
                        | Error e -> bodyErr <- Some e
                    | StmtAssign (lhs, _, rhs) ->
                        match inferExpr bodyEnv lhs, inferExpr bodyEnv rhs with
                        | Ok tL, Ok tR ->
                            let _ = unify bodyEnv.Shared.Subst tL.Type tR.Type
                            // Constrained-struct target: guard after the store.
                            let checks =
                                match structChecksForAssign bodyEnv lhs tL with
                                | Ok cs -> cs |> List.map TStmtExpr
                                | Error e -> bodyErr <- Some e; []
                            typedBodyStmts.AddRange (assignStated bodyEnv tL tR)
                            typedBodyStmts.AddRange checks
                        | Error e, _ | _, Error e -> bodyErr <- Some e
                    | StmtExpr e ->
                        match inferExpr bodyEnv e with
                        | Ok tE -> typedBodyStmts.Add (TStmtExpr tE)
                        | Error e -> bodyErr <- Some e
                    | StmtForIn (v2, range2, body2) ->
                        match inferForIn bodyEnv v2 range2 body2 with
                        | Ok tStmt -> typedBodyStmts.Add tStmt
                        | Error e -> bodyErr <- Some e
            match bodyErr with
            | Some e -> Error e
            | None -> Ok (TStmtForIn (varName, varId, tLo, tHi, List.ofSeq typedBodyStmts))
    | _ -> Error (BuiltinArgErr "for-in range must use a..b syntax")

/// A TREE-slotted operand in a loop former. A tree array's cells are its leaves
/// and the flat pool IS a rank-1 dense array, so iterating it is meaningful --
/// but `method_for` PRODUCES an array that inherits this operand's index record,
/// and an inherited tree slot reaches output-storage classification, the
/// identity/grouping machinery, fusion, and `exprTypeIfKnown`'s HM-argument
/// whitelist, none of which has a tree reading yet (and whose failure mode there
/// is a BL6001 spray, not a refusal). `reduce` is unaffected: it CONSUMES the
/// pool and produces a scalar, which is why it works today.
///
/// The clean spelling arrives with the derived dense leaf axis, which is a plain
/// `Idx<card>` -- every existing optimization applies to it unchanged and no
/// tree slot ever enters a loop former. Deferred there deliberately.
///
/// Applied to the RESULT rather than at an operand scan because inferMethodFor
/// has four exits that each build their own `arrayTypes`; the loop object's own
/// `TypedMethodForInfo` is the one place all four agree.
and treeLoopOperandGuard (tv: TypedExpr) : TypeResult<TypedExpr> =
    match tv.Kind with
    | TExprMethodFor info ->
        (match info.ArrayTypes
               |> List.tryPick (fun at ->
                      at.IndexTypes |> List.tryPick (fun ix -> match ix with TreeIdxLike r -> Some r | _ -> None)) with
         | Some rendered -> Error (TreeIdxUnsupported (rendered, "a method_for / object_for operand"))
         | None -> Ok tv)
    | _ -> Ok tv

and inferMethodFor env arrays : TypeResult<TypedExpr> =
    inferMethodForOperands env arrays |> Result.bind treeLoopOperandGuard

/// The loop over `zip(A, B, ..)`: one co-iteration of its members, whether the
/// zip is written in the loop, named first, or used as a value (inferZip).
and methodForZip (env: TypeEnv) (unshaped: int -> IRArrayType) (members: TypedExpr list) : TypeResult<TypedExpr> =
    // GROUPED operands are the one non-dense co-iteration
    // (zipSharedRecords' isGroupedRaggedShape arm): the rows line up
    // one-to-one and the kernel takes one row per operand. That is only
    // meaningful when every operand was grouped by the SAME keys -- one
    // offsets table drives every row -- and the types cannot say so, since
    // two independent `group_keys` calls produce structurally identical
    // records. Discharge it on the EXPRESSIONS: chase each operand to its
    // `group_by(vals, gk)` and require the `gk` operands to resolve (through
    // any number of alias hops) to the same binding.
    let groupedZipSameKeys (tOps: TypedExpr list) (arrayTypes: IRArrayType list) : TypeResult<unit> =
        // (The rows of a map over a grouped array are as long as its groups, `g * 2.0`,
        // `method_for(g) <@> lambda(r) -> r - mean(r)`: the map's outer slot has the
        // grouping of its operand, GroupOuters; gap G1447.)
        let groupKeysOperandOf (ta: TypedExpr, at: IRArrayType) : TypedExpr option =
            match (resolveTypedExprDeep env ta).Kind with
            | TExprGroupBy (_, gkExpr) -> Some (resolveTypedExprDeep env gkExpr)
            | _ ->
                match env.Shared.GroupOuters.TryGetValue at.IndexTypes.Head.Id with
                | true, gk -> Some (resolveTypedExprDeep env gk)
                | _ -> None
        let allGrouped = arrayTypes |> List.forall (fun at -> isGroupedRaggedShape at.IndexTypes)
        let sameGroupKeysBinding () =
            match List.zip tOps arrayTypes |> List.map groupKeysOperandOf with
            | (Some g0) :: rest when rest |> List.forall Option.isSome ->
                let nameOf (g: TypedExpr) =
                    match g.Kind with TExprVar (_, id, _) -> Some id | _ -> None
                rest |> List.map Option.get |> List.forall (fun g ->
                    System.Object.ReferenceEquals(g, g0)
                    || (match nameOf g, nameOf g0 with
                        | Some a, Some b -> a = b
                        | _ -> false))
            | _ -> false
        if allGrouped && arrayTypes.Length > 1 && not (sameGroupKeysBinding ()) then
            Error (IndexSpaceErr "co-iterating grouped arrays requires every operand to be grouped by the SAME group_keys binding: `group_by(values, gk)` with one named `gk`, or a map over such an array that keeps its rows (`g * 2.0`). For these operands that is not known, and two `group_keys` calls are two groupings, whatever their keys: their rows need not be as long as each other. Bind the keys once (`let gk = group_keys(...)`) and pass that same `gk` to each group_by.")
        else Ok ()
    let identities = members |> List.map (operandIdentity env)
    members |> loopOperandArrayTypes env "method_for" unshaped |> Result.bind (fun arrayTypes ->
    // Shared iteration records. Single-record operands (dense rank-1 or
    // packed symmetric) use the first-record rule unchecked.
    // MULTI-record operands (dense rank >= 2) co-iterate the FULL product
    // of records -- all operands must agree structurally and every record
    // must be plain dense. buildApplyInfo trims the co-iterated prefix
    // by the kernel's slice rank, so row-mode kernels (loops/085) keep
    // receiving their inner-record slice.
    groupedZipSameKeys members arrayTypes |> Result.bind (fun () ->
    zipSharedRecords arrayTypes |> Result.bind (fun sharedRecords ->
    match compoundMaskProvenanceClash env arrayTypes with
    | Some e -> Error e
    | None ->
        // Real per-array S-dim counts: buildApplyInfo's IRTInfer fallback
        // computes the kernel slice rank as (records - sDims); a scalar
        // kernel over rank-2 operands must see kR = 0 (full product), which
        // a flat per-array 1 would mis-trim to row mode.
        let sDimsPerArray = computeSDimsPerArray arrayTypes
        let info : TypedMethodForInfo = {
            Arrays = members; Identities = identities; ArrayTypes = arrayTypes
            SDimsPerArray = sDimsPerArray; TotalSDims = List.sum sDimsPerArray
            SharedIndexTypes = sharedRecords
        }
        let loopTy = IRTLoop {
            Kind = LKMethod; Arity = Some members.Length
            ArrayTypes = arrayTypes |> List.map mkArrayLike; KernelType = None
        }
        Ok (mkTyped (TExprMethodFor info) loopTy))))

and inferMethodForOperands env arrays : TypeResult<TypedExpr> =
    // Detect method_for(zip(A, B, ...)) -- expand zip into co-iteration
    match arrays with
    | [{ Kind = ExprKind.ExprZip zipExprs }] ->
        // Resolved shape, defaulted element -- see loopOperandArrayTypes. This
        // is the arm a compound zip operand reaches (`(A - m) * (B - m)`).
        zipExprs |> List.map (inferExpr env) |> sequenceResults
        |> Result.bind (methodForZip env (fun i -> getArrayType env (zipExprs[i])))
    | _ ->
    arrays |> List.map (inferExpr env) |> sequenceResults |> Result.bind (fun tArrays ->
        // Also detect method_for(Z) where Z names a zip, through any aliases.
        match tArrays with
        | [ ZipOf env members ] ->
            // Same stale-IRTInfer hazard as the zip arm above.
            methodForZip env unshapedOperand members
        // GUARD (the method_for twin of the object_for pack guard): a zip
        // BESIDE other operands. The two single-operand arms above are the
        // supported co-iteration form; here the zip would become one ordinary
        // pack slot whose array never materializes, and codegen emits an
        // undeclared `arr<i>`. Reject with the same message both orientations
        // share. `for (A, zip(B, C))` desugars through here too.
        | _ when arrays.Length > 1
                 && (tArrays |> List.exists (namesZip env)) ->
            Error (NotYetSupportedErr zipInMultiArrayPackMsg)
        | _ ->
        // ---- SPINE EXPANSION (docs/plan-tuples-vs-arg-packs.md 6c) ----
        // The loop-former side of the ONE pack site: rule 3's one-level splice,
        // so `method_for(A, B)`, `method_for((A, B))`, `let P = (A,B);
        // method_for(P)` and `let Q = P; method_for(Q)` are one program. This
        // also covers the IMPLICIT former on the left of `<@>` -- `P <@> k`
        // reaches here as `inferMethodFor env [P]` (inferBinOp's OpApply
        // normalization), which is why M4 does not need its own site.
        //
        // ONE level only. `method_for((A, (B, C)))` splices to the two nodes
        // `A` and `(B, C)`; the second stays a tuple and is matched against the
        // kernel's schema in buildApplyInfo (which is where the kernel is
        // known -- the former is built before it). Under 6b this deep-flattened
        // to three operands, silently equating it with `method_for(A, B, C)`.
        //
        // Taken only when the splice actually changes the operand list, so the
        // overwhelmingly common no-tuple case keeps the original code path
        // (the stale-IRTInfer `getArrayType` fallback reads the surface
        // expression by index and needs the two lists to be aligned).
        let leafArrays = packSpine env tArrays
        if leafArrays.Length <> tArrays.Length then
            // Same zip guard as above, re-asked over the SPINE: a tuple can
            // now carry a zip into a multi-operand pack.
            if leafArrays.Length > 1
               && (leafArrays |> List.exists (namesZip env)) then
                Error (NotYetSupportedErr zipInMultiArrayPackMsg)
            else methodForTypedOperands env leafArrays
        else
        let identities = List.map (operandIdentity env) tArrays
        // Same stale-IRTInfer hazard as the zip arms above.
        match tArrays |> loopOperandArrayTypes env "method_for" (fun i -> getArrayType env (arrays[i])) with
        | Error e -> Error e
        | Ok arrayTypes ->
        let sDimsPerArray = computeSDimsPerArray arrayTypes
        let totalSDims = List.sum sDimsPerArray

        let info : TypedMethodForInfo = {
            Arrays = tArrays; Identities = identities; ArrayTypes = arrayTypes
            SDimsPerArray = sDimsPerArray; TotalSDims = totalSDims
            SharedIndexTypes = []
        }
        let loopTy = IRTLoop {
            Kind = LKMethod; Arity = Some arrays.Length
            ArrayTypes = arrayTypes |> List.map mkArrayLike; KernelType = None
        }
        Ok (mkTyped (TExprMethodFor info) loopTy))

/// `method_for` over operands already typed: the spine of a pack, whose nodes may
/// have come out of a tuple VALUE, and a row stage's operand. There is no surface
/// expression to fall back on, so the defaulted-shape thunk stands in -- the same
/// one the let-bound-zip arm of inferMethodForOperands uses for this reason.
and methodForTypedOperands (env: TypeEnv) (leafArrays: TypedExpr list) : TypeResult<TypedExpr> =
    let identities = leafArrays |> List.map (operandIdentity env)
    match leafArrays |> loopOperandArrayTypes env "method_for" unshapedOperand with
    | Error e -> Error e
    | Ok arrayTypes ->
    let sDimsPerArray = computeSDimsPerArray arrayTypes
    let info : TypedMethodForInfo = {
        Arrays = leafArrays; Identities = identities; ArrayTypes = arrayTypes
        SDimsPerArray = sDimsPerArray; TotalSDims = List.sum sDimsPerArray
        SharedIndexTypes = []
    }
    let loopTy = IRTLoop {
        Kind = LKMethod; Arity = Some leafArrays.Length
        ArrayTypes = arrayTypes |> List.map mkArrayLike; KernelType = None
    }
    Ok (mkTyped (TExprMethodFor info) loopTy)

and inferObjectFor env kernel : TypeResult<TypedExpr> =
    inferObjectForCore env kernel None

/// `inferObjectFor` with an optional override that types the kernel (G114:
/// a lambda kernel hinted by the operands of its `<@>` site).
and inferObjectForCore env kernel (typeKernel: (unit -> TypeResult<TypedExpr>) option) : TypeResult<TypedExpr> =
    // A bare named-function reference used as an object_for kernel is
    // eta-expanded to lambda(__k..) -> f(__k..), so `object_for(lkm) <@> ...`
    // works symmetrically with `method_for(...) <@> lkm`.
    let kernelResult =
        match typeKernel with
        | Some f -> f ()
        | None ->
        match etaExpandFunctionKernel env kernel with
        | Some r -> r
        | None ->
            // G276 (2): an object former's lambda is a kernel VALUE (a stored
            // former, a compose stage -- a fused pipeline's kernel included):
            // its open parameters are decided where it is later applied, as a
            // let-bound lambda value's are (SharedTables.LetLambdaParamVars).
            (match kernel.Kind with
             | ExprKind.ExprLambda _ -> env.Shared.PendingLetLambda.Value <- true
             | _ -> ())
            let r = inferExpr env kernel
            env.Shared.PendingLetLambda.Value <- false
            r
    kernelResult |> Result.bind (fun tKernel ->
        // A DEFERRED former: a bare named reference to an arity-polymorphic
        // function. etaExpandFunctionKernel refused to eta-expand it (its Poly
        // pack param makes the arity unknown), so it is still a TExprVar. Mark
        // the loop arity-polymorphic (Arity = None) and eta-expand at the <@>
        // site, where the argument tuple reveals the pack width.
        let isDeferredPoly =
            match tKernel.Kind, env.Shared.Subst.Resolve tKernel.Type with
            | TExprVar _, FuncElem (paramTys, _) ->
                paramTys |> List.exists (fun t -> (env.Shared.Subst.Resolve t).IsIRTPoly)
            | _ -> false
        let (commGroups, inputRanks, outputRank) =
            match tKernel.Kind with
            | TExprLambda info ->
                let iRanks = info.Params |> List.map (fun p ->
                    match p.Type with ArrayElem arr -> arr.IndexTypes.Length | _ -> 0)
                (info.CommGroups, iRanks, 0)
            | _ -> ([], [], 0)
        let info : TypedObjectForInfo = {
            Kernel = tKernel; CommGroups = commGroups
            InputRanks = inputRanks; OutputRank = outputRank
        }
        let loopTy = IRTLoop {
            Kind = LKObject
            Arity = if isDeferredPoly then None else Some inputRanks.Length
            ArrayTypes = []; KernelType = Some tKernel.Type
        }
        Ok (mkTyped (TExprObjectFor info) loopTy))

and inferStructConstruction env srcName fields (spread: Expr option) : TypeResult<TypedExpr> =
    // The struct's IDENTITY (D11: an imported `P` is `A.P`); the scope key is
    // only how this module spells it.
    let name =
        match lookupTypeDef srcName env with
        | Some (TDIStruct (ident, _, _, _)) -> ident
        | _ -> srcName
    if (lookupTypeDef srcName env).IsNone && env.AmbiguousTypes.ContainsKey srcName then
        Error (AmbiguousImport ("type", srcName, env.AmbiguousTypes[srcName]))
    else
    match lookupTypeDef name env with
    | Some (TDIStruct (_, _, declFields, _)) ->
        let declNames = declFields |> List.map fst
        // Functional update: `S { f = v, ..base }` desugars the MISSING
        // fields to `base.f` reads and falls into the ordinary construction
        // path (dup/unknown/missing checks, per-field bidirectional check,
        // decl-order emission, assignment-site guards -- all unchanged).
        let desugared =
            match spread with
            | None -> Ok fields
            | Some baseExpr ->
                // Base restriction: a variable / field path / typed wrap --
                // pure, so re-evaluating it once per copied field is safe and
                // no temp binding (with its IRId-ordering interactions) is
                // needed. Anything else: bind it with let first.
                let rec pureBase (e: Expr) =
                    match e.Kind with
                    | ExprKind.ExprVar _ -> true
                    | ExprKind.ExprField (o, _) -> pureBase o
                    | ExprKind.ExprTyped (i, _) -> pureBase i
                    | _ -> false
                if not (pureBase baseExpr) then Error (StructSpreadBase name)
                else
                    inferExpr env baseExpr |> Result.bind (fun tBase ->
                        let resolved =
                            match env.Shared.Subst.Resolve tBase.Type with
                            | IRTNamed n ->
                                // Chase one transparent-alias level so a base
                                // typed by an alias of this struct passes.
                                (match lookupTypeDef n env with
                                 | Some (TDIAlias (IRTNamed t)) -> IRTNamed t
                                 | _ -> IRTNamed n)
                            | other -> other
                        let acceptBase () =
                            let providedNames = fields |> List.map fst
                            let missing = declNames |> List.filter (fun f -> not (List.contains f providedNames))
                            if missing.IsEmpty then Error (StructSpreadRedundant name)
                            else
                                Ok (fields @ (missing |> List.map (fun f ->
                                    (f, inheritSpan baseExpr (ExprField (baseExpr, f))))))
                        match resolved with
                        | IRTNamed n when n = name -> acceptBase ()
                        | IRTInfer _ ->
                            // Unresolved base (e.g. a kernel param whose type
                            // unifies with the iterated array's elem type only
                            // later, in buildApplyInfo): the spread base of an
                            // `S { .. }` construction must BE an S, so bind
                            // the variable now and let the constraint flow
                            // back to the param.
                            (match unify env.Shared.Subst resolved (IRTNamed name) with
                             | Ok () -> acceptBase ()
                             | Error _ -> Error (StructSpreadNotStruct (name, ppIRType resolved)))
                        | other -> Error (StructSpreadNotStruct (name, ppIRType other)))
        desugared |> Result.bind (fun fields ->
        let providedNames = fields |> List.map fst
        let duplicate =
            providedNames |> List.countBy id
            |> List.tryPick (fun (n, count) -> if count > 1 then Some n else None)
        let unknown = providedNames |> List.tryFind (fun n -> not (List.contains n declNames))
        let missing = declNames |> List.tryFind (fun n -> not (List.contains n providedNames))
        match duplicate, unknown, missing with
        | Some d, _, _ -> Error (StructFieldDuplicate (name, d))
        | _, Some u, _ -> Error (StructNoField (name, u))
        | _, _, Some m -> Error (StructMissingField (name, m))
        | None, None, None ->
            fields |> List.map (fun (fname, fexpr) ->
                // Bidirectional: check the field expr against the declared
                // type so literals adapt (Int64 literal into an Int32 field)
                // exactly as they do in every other checked position.
                let eTy = declFields |> List.find (fun (n, _) -> n = fname) |> snd
                match checkExpr env eTy fexpr with
                | Ok tFE -> Ok (fname, tFE)
                | Error (TypeMismatch (exp, act)) ->
                    Error (StructFieldType (name, fname, ppIRType exp, ppIRType act))
                | Error e -> Error e)
            // The fields stay in their WRITTEN order, the order they are evaluated in
            // (formalism 2.4); IRLift puts the literal into declaration order, which
            // the back ends need, once each value is bound in its written place.
            |> sequenceResults |> Result.map (fun tFields -> mkTyped (TExprStruct (name, tFields)) (IRTNamed name)))
    | Some (TDIAlias (IRTNamed target)) when target <> name ->
        // Transparent alias naming a struct: construct through it.
        inferStructConstruction env target fields spread
    | _ ->
        Error (UnknownStructType name)

/// A struct value with a `where` clause or bounded fields is checked where it is made, whatever
/// expression it stands in (G1340): the value is named, checked, and read. A value made of
/// literals that the static fold accepts needs no check, where its clause names nothing but
/// the fields: the fold would read another name in this scope. A binding whose value is written
/// in place checks it under its own name (unwrapMadeStruct).
and private guardStructValue (env: TypeEnv) (at: Expr) (made: TypedExpr) : TypeResult<TypedExpr> =
    let rec literal (e: Expr) =
        match e.Kind with
        | ExprKind.ExprLit _ -> true
        | ExprKind.ExprUnaryOp (OpNeg, x) -> literal x
        | ExprKind.ExprStruct (_, fields, None) -> fields |> List.forall (snd >> literal)
        | _ -> false
    let provedByFold () =
        let clauseIsClosed =
            match IR.stripUnits (env.Shared.Subst.Resolve made.Type) with
            | IRTNamed sname ->
                (match lookupTypeDef sname env with
                 | Some (TDIStruct (_, _, fields, clause)) ->
                     Set.difference (clause |> List.map StaticEval.collectFreeNames |> Set.unionMany) (fields |> List.map fst |> Set.ofList)
                     |> Set.forall (fun n -> (lookupVar n env).IsNone)
                     && not (env.Shared.StructClauseNames.ContainsKey sname && not env.Shared.StructClauseNames[sname].IsEmpty)
                 | _ -> false)
            | _ -> false
        let statics = Blade.TypeLower.staticEnvOf env
        literal at && clauseIsClosed
        && (match at.Kind with ExprKind.ExprStruct (written, _, _) -> statics.Structs.ContainsKey written | _ -> false)
        && Result.isOk (StaticEval.evalExpr statics StaticEval.maxSteps at)
    let id = env.Shared.Builder.FreshId()
    let name = $"{madeStructPrefix}{id}"
    let self = inheritSpan at (ExprKind.ExprVar name)
    synthesizeStructChecks (bindVarSimple name id made.Type env) made.Type self |> Result.map (function
        | [] -> made
        | _ when provedByFold () -> made
        | checks ->
            let binding : TypedBinding =
                { Name = name; VarId = id; Type = made.Type; Identity = None; IsMutable = false; IsLetMut = false; Ascribed = false
                  Value = made; SubBindings = []; Destructure = DSPositional
                  PostChecks = checks |> List.map (fun c -> (env.Shared.Builder.FreshId(), c)); ErasedType = None }
            mkTypedSpan (TExprBlock ([ TStmtLet binding ], Some (mkTypedSpan (TExprVar (name, id, None)) made.Type at.Span))) made.Type at.Span)

// ---- Mutual-group binding-site machinery -----------------------------------
// The joint check attaches exactly where a group's type-tuple is INTRODUCED:
// a function's declared `(P1, P2)` return (checked at the return site) or an
// annotated joint let (checked after the destructure). Detection runs on the
// SURFACE TypeExpr -- members are transparent aliases, erased by lowerTypeExpr.

/// Deep-collect mutual-group member names appearing anywhere in a type
/// annotation (one entry per occurrence).
and mutualMemberNamesIn (env: TypeEnv) (t: TypeExpr) : string list =
    let rec walk t =
        match t with
        | TyNamed (n, args) ->
            (if env.MutualMembers.ContainsKey n then [n] else [])
            @ (args |> List.collect walk)
        | TyTuple ts -> ts |> List.collect walk
        | TyArray (e, idxs) -> walk e @ (idxs |> List.collect walk)
        | TyAbstractArray (e, _, _) -> walk e
        | TyFunc (args, ret) -> (args |> List.collect walk) @ walk ret
        | TyDepIdx (outer, _, body) -> walk outer @ walk body
        | TyConstrained (inner, _) -> walk inner
        | TyBounded (inner, _, _) -> walk inner
        | TyPoly inner -> walk inner
        | TyEquivIdx (_, g, r) -> walk g @ walk r
        | _ -> []
    walk t

/// Annotation side of the check-point rule. Ok None -- no member names
/// anywhere. Ok (Some group) -- a top-level tuple listing exactly one group's
/// full member set, each as a DIRECT element, exactly once (non-member
/// elements alongside are fine). Anything else is a compile error.
and tryMutualAnnotation (env: TypeEnv) (annot: TypeExpr) : TypeResult<MutualGroupInfo option> =
    let allOccurrences = mutualMemberNamesIn env annot
    if allOccurrences.IsEmpty then Ok None
    else
        let groupId = env.MutualMembers[List.head allOccurrences]
        let group = env.MutualGroups[groupId]
        let groupNames = group.Members |> List.map fst
        let describe = groupNames |> String.concat ", "
        match annot with
        | TyNamed (n, []) ->
            Error (MutualBindJointly (n, describe, (groupNames |> List.map (_.ToLower()) |> String.concat ", ")))
        | TyTuple elems ->
            let directNames =
                elems |> List.choose (function
                    | TyNamed (n, []) when env.MutualMembers.ContainsKey n -> Some n
                    | _ -> None)
            if directNames.Length <> allOccurrences.Length then
                Error (MutualDirectElementsOnly describe)
            elif directNames |> List.exists (fun n -> env.MutualMembers[n] <> groupId) then
                Error (MutualMixedGroups ())
            elif (directNames |> List.distinct |> List.length) <> directNames.Length then
                Error (MutualDuplicateMember describe)
            elif Set.ofList directNames <> Set.ofList groupNames then
                Error (MutualIncompleteAnnotation describe)
            else Ok (Some group)
        | _ ->
            Error (MutualJointAnnotationOnly describe)

/// Rename member references in a decl-validated conjunct to a binding's leaf
/// variable names (bare scalar refs and field-path bases alike).
and renameMutualRefs (mapping: Map<string, string>) (e: Expr) : Expr =
    let r = renameMutualRefs mapping
    match e.Kind with
    | ExprKind.ExprVar n when mapping.ContainsKey n -> inheritSpan e (ExprVar (mapping[n]))
    | ExprKind.ExprVar _ | ExprKind.ExprLit _ -> e
    | ExprKind.ExprField (o, f) -> inheritSpan e (ExprField (r o, f))
    | ExprKind.ExprApp (f, args) -> inheritSpan e (ExprApp (r f, args |> List.map r))
    | ExprKind.ExprBinOp (mode, op, l, rr) -> inheritSpan e (ExprBinOp (mode, op, r l, r rr))
    | ExprKind.ExprUnaryOp (op, i) -> inheritSpan e (ExprUnaryOp (op, r i))
    | ExprKind.ExprIf (c, t, f) -> inheritSpan e (ExprIf (r c, r t, r f))
    | ExprKind.ExprTuple es -> inheritSpan e (ExprTuple (es |> List.map r))
    | ExprKind.ExprArrayLit es -> inheritSpan e (ExprArrayLit (es |> List.map r))
    | ExprKind.ExprTyped (i, ty) -> inheritSpan e (ExprTyped (r i, ty))
    | _ -> e  // decl-time validation restricts conjuncts to the forms above

/// Synthesize the joint runtime checks at a binding site. `env` must already
/// have the leaf variables bound; the check IRIds are allocated HERE, after
/// the leaves' ids -- module emission is id-ordered, so later ids run later.
and synthesizeMutualChecks (env: TypeEnv) (group: MutualGroupInfo) (memberToLeaf: Map<string, string>) : TypeResult<(IRId * TypedExpr) list> =
    group.Constraints |> List.map (fun conjunct ->
        let renamed = renameMutualRefs memberToLeaf conjunct
        inferExpr env renamed |> Result.map (fun tCond ->
            let checkId = env.Shared.Builder.FreshId()
            let msg = $"Mutual constraint violation ({group.GroupId})"
            (checkId, mkTypedSpan (TExprConstraintCheck (tCond, "BL8001", msg)) IRTUnit tCond.Span)))
    |> sequenceResults

/// Binding side of the check-point rule for an annotated let. Ok None -- no
/// obligation here (no group named, or the RHS is a call to a function whose
/// declared return already carries the check). Ok (Some (group, member->leaf))
/// -- synthesize checks after the destructure. Error -- annotation/pattern
/// misuse (lone member, non-tuple pattern, arity mismatch).
and mutualBindingObligation (env: TypeEnv) (binding: Binding) : TypeResult<(MutualGroupInfo * Map<string, string>) option> =
    match binding.Type with
    | None -> Ok None
    | Some annot ->
        tryMutualAnnotation env annot |> Result.bind (function
            | None -> Ok None
            | Some group ->
                match binding.Pattern.Kind, annot with
                | PatternKind.PatTuple pats, TyTuple elems when
                        pats.Length = elems.Length &&
                        pats |> List.forall _.Kind.IsPatVar ->
                    let memberToLeaf =
                        List.zip elems pats
                        |> List.choose (fun (t, p) ->
                            match t, p.Kind with
                            | TyNamed (n, []), PatternKind.PatVar leaf when group.Members |> List.exists (fun (m, _) -> m = n) ->
                                Some (n, leaf)
                            | _ -> None)
                        |> Map.ofList
                    // A call to a declared-return function was already checked
                    // at its return site -- the single verification point.
                    let rec stripT (e: Expr) = match e.Kind with ExprKind.ExprTyped (i, _) -> stripT i | _ -> e
                    let alreadyChecked =
                        match (stripT binding.Value).Kind with
                        | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar f }, _) ->
                            // By the callee's DECLARATION (its binder id), not its
                            // name: another module's same-named function, or a
                            // local value shadowing this one, checked nothing.
                            match lookupVar f env with
                            | Some v ->
                                match env.Shared.MutualReturnFuncs.TryGetValue v.VarId with
                                | true, gid -> gid = group.GroupId
                                | _ -> false
                            | None -> false
                        | _ -> false
                    if alreadyChecked then Ok None
                    else Ok (Some (group, memberToLeaf))
                | _ ->
                    let names = group.Members |> List.map fst |> String.concat ", "
                    Error (MutualBindTuple names))

/// Struct where-constraint checks for an assignment target: substitute each
/// field name with `<target>.<field>`, infer, and wrap as inlined guards.
/// Returns [] when the target's type is not a constrained struct. Fires at
/// every assignment of a constrained struct value -- construction bindings,
/// whole-struct reassignment, and field mutation alike (the math runs only
/// in the generated C++).
and synthesizeStructChecks (env: TypeEnv) (targetTy: IRType) (targetSurface: Expr) : TypeResult<TypedExpr list> =
    structConstraintChecks env None targetTy targetSurface |> Result.bind (fun conjuncts ->
    // A field that is an array or a tuple of a bounded type has no conjunct (those
    // are the scalar fields' bounds): its members are checked where they stand.
    match env.Shared.Subst.Resolve targetTy with
    | IRTNamed sname ->
        (match Map.tryFind (Blade.Types.TypeOrigins.sourceName sname) env.StructStatics with
         | Some info ->
             info.FieldDecls |> List.map (fun f ->
                 match resolveSurfaceAlias env 8 f.Type with
                 | TyArray _ | TyTuple _ ->
                     synthesizeBoundChecks env (Some f.Type) $"field {f.Name} of {Blade.Types.TypeOrigins.sourceName sname}"
                         (inheritSpan targetSurface (ExprField (targetSurface, f.Name)))
                 | _ -> Ok [])
             |> sequenceResults |> Result.map (fun bounds -> conjuncts @ List.concat bounds)
         | None -> Ok conjuncts)
    | _ -> Ok conjuncts)

/// The struct's own constraint conjuncts on a value of it; with `reading`, those that name that field.
and private structConstraintChecks (env: TypeEnv) (reading: string option) (targetTy: IRType) (targetSurface: Expr) : TypeResult<TypedExpr list> =
    match env.Shared.Subst.Resolve targetTy with
    | IRTNamed sname ->
        match lookupTypeDef sname env with
        | Some (TDIStruct (_, _, declFields, constraints)) when not constraints.IsEmpty ->
            let fieldNames = declFields |> List.map fst |> Set.ofList
            // A name of the clause means what it meant at the declaration, whatever this scope calls so
            // (a parameter `lim`, a later `let lim`): one hidden here is read under a name of its own.
            let scope = ref env
            let atDeclaration =
                match env.Shared.StructClauseNames.TryGetValue sname with
                | true, names -> names
                | _ -> Map.empty
            let declared (n: string) =
                match Map.tryFind n atDeclaration with
                | Some (info: VarInfo, value, quantity) when (match lookupVar n scope.Value with Some here -> here.VarId <> info.VarId | None -> true) ->
                    let own = $"__clause{info.VarId}"
                    let keep v m = match v with Some v -> Map.add own v m | None -> m
                    scope.Value <-
                        { scope.Value with
                            Variables = Map.add own info scope.Value.Variables
                            StaticValues = keep value scope.Value.StaticValues
                            StaticQuantities = keep quantity scope.Value.StaticQuantities }
                    own
                | _ -> n
            let rec subst (e: Expr) =
                match e.Kind with
                | ExprKind.ExprVar n when fieldNames.Contains n -> inheritSpan e (ExprField (targetSurface, n))
                | ExprKind.ExprVar n -> inheritSpan e (ExprKind.ExprVar (declared n))
                | ExprKind.ExprLit _ -> e
                | ExprKind.ExprField (o, f) -> inheritSpan e (ExprField (subst o, f))
                | ExprKind.ExprApp (f, args) -> inheritSpan e (ExprApp (subst f, args |> List.map subst))
                | ExprKind.ExprBinOp (m, op, l, r) -> inheritSpan e (ExprBinOp (m, op, subst l, subst r))
                | ExprKind.ExprUnaryOp (op, i) -> inheritSpan e (ExprUnaryOp (op, subst i))
                | ExprKind.ExprIf (c, t, f) -> inheritSpan e (ExprIf (subst c, subst t, subst f))
                | ExprKind.ExprTuple es -> inheritSpan e (ExprTuple (es |> List.map subst))
                | ExprKind.ExprArrayLit es -> inheritSpan e (ExprArrayLit (es |> List.map subst))
                | ExprKind.ExprTyped (i, ty) -> inheritSpan e (ExprTyped (subst i, ty))
                | _ -> e
            let conjuncts = List.map subst constraints
            let env = scope.Value
            let ranges, clause = List.zip constraints conjuncts |> List.partition (fun (written, _) -> match written with Int64RangeCheck _ -> true | _ -> false)
            let numbered =
                clause |> List.mapi (fun i (written, c) ->
                    (written, c, (if clause.Length = 1 then "" else $" (conjunct {i + 1})")))
            let ranges =
                ranges |> List.map (fun (written, c) ->
                    (written, c, (match written with Int64RangeCheck n -> $": '{n}' is past Int64's range, and the where clause reads it as a signed Int64" | _ -> "")))
            ranges @ numbered
            |> List.filter (fun (written, _, _) -> reading |> Option.forall (StaticEval.collectFreeNames written).Contains)
            |> List.map (fun (_, c, what) ->
                inferExpr env c |> Result.map (fun tCond ->
                    mkTypedSpan (TExprConstraintCheck (tCond, "BL8001", $"Constraint violation in {sname}{what}")) IRTUnit tCond.Span))
            |> sequenceResults
        | _ -> Ok []
    | _ -> Ok []

/// Runtime bound guards for a BOUNDED-PRIMITIVE annotation (formalism section 2.4).
/// Bounds are INCLUSIVE, so this emits `min <= subj` and/or `subj <= max`,
/// one guard per declared endpoint, via the same `TExprConstraintCheck` node
/// the struct guards use.
///
/// STRUCT FIELDS DO NOT COME THROUGH HERE: field bounds normalize into
/// `FieldDecl.Bound` at parse time and are guarded by `synthesizeStructChecks`
/// already -- routing them here too would double every field guard. This
/// serves annotation sites where the surface type is the only carrier
/// (bounds erase in `lowerTypeExpr`, never reaching `IRType`).
///
/// EVERY PLACE THE ANNOTATION STANDS (formalism 2.4; G775): a `let` in all its
/// forms and a `let static` (bindingBoundChecks), an ascription, the parameters
/// and the return of a function, a nested function and a lambda
/// (wrapBoundedCallable), and a later assignment to the name
/// (boundChecksForAssign). A tuple annotation is checked member by member. An
/// ELEMENT-position bound (`Array<Float64<min=0.0, max=1.0> like Y>`) is guarded
/// by `synthesizeElementBoundChecks` below (`boundedConjuncts` sees only a
/// TOP-LEVEL TyBounded, so the two paths never both fire).
and synthesizeBoundChecks (env: TypeEnv) (annot: TypeExpr option) (subjectName: string) (targetSurface: Expr) : TypeResult<TypedExpr list> =
    match annot with
    | None -> Ok []
    | Some ty ->
        // Through ALIASES: `type Sal = Float64<psu, min=0.0>` keeps its bound
        // only in the surface body (lowering erases min=/max=), so `let s: Sal`
        // must look the alias up to see it -- without this the inline spelling
        // aborted BL8001 and the aliased one printed -1.
        let ty = resolveSurfaceAlias env 8 ty
        // `Ast.boundedConjuncts` is the ONE definition of what a bounded
        // annotation asserts; the side labels are recovered in parallel from
        // the same node so a one-sided annotation still names its endpoint.
        match boundedConjuncts targetSurface ty with
        | [] ->
            (match ty with
             | TyTuple ts ->
                 ts |> List.mapi (fun i t ->
                     synthesizeBoundChecks env (Some t) $"{subjectName}[{i}]"
                         (inheritSpan targetSurface (ExprTupleIndex (targetSurface, inheritSpan targetSurface (ExprLit (LitInt (int64 i)))))))
                 |> sequenceResults |> Result.map List.concat
             | _ -> synthesizeElementBoundChecks env ty subjectName targetSurface)
        | conjs ->
            let sides =
                match ty with
                | TyBounded (_, lo, hi) ->
                    (lo |> Option.map (fun _ -> "min") |> Option.toList)
                    @ (hi |> Option.map (fun _ -> "max") |> Option.toList)
                | _ -> []
            let labelled =
                if List.length sides = List.length conjs then List.zip sides conjs
                else conjs |> List.map (fun c -> ("bound", c))
            labelled
            |> List.map (fun (side, c) ->
                inferExpr env c |> Result.map (fun tCond ->
                    let msg = $"Bound violation in '{subjectName}' ({side})"
                    mkTypedSpan (TExprConstraintCheck (tCond, "BL8001", msg)) IRTUnit tCond.Span))
            |> sequenceResults

/// The bound guards of a binding: its annotation's, on the names its pattern
/// binds (`let (a, b): (Prob, Prob) = ...` checks each). `env` has them bound.
and internal bindingBoundChecks (env: TypeEnv) (pat: Pattern) (annot: TypeExpr option) : TypeResult<TypedExpr list> =
    match pat.Kind, annot |> Option.map (resolveSurfaceAlias env 8) with
    | PatternKind.PatTyped (p, t), None -> bindingBoundChecks env p (Some t)
    | PatternKind.PatVar n, _ -> synthesizeBoundChecks env annot n (mkExpr pat.Span (ExprKind.ExprVar n))
    | PatternKind.PatTuple ps, Some (TyTuple ts) when ps.Length = ts.Length ->
        List.map2 (fun p t -> bindingBoundChecks env p (Some t)) ps ts |> sequenceResults |> Result.map List.concat
    | PatternKind.PatTuple ps, None -> ps |> List.map (fun p -> bindingBoundChecks env p None) |> sequenceResults |> Result.map List.concat
    | _ -> Ok []

/// Remember a binder whose written type states a bound, for the assignments to
/// come (SharedTables.BoundedBinders). Not a compiler's own binder: a recursive
/// array's buffer is written cell by cell and checked as the array it becomes.
and internal noteBoundedBinder (env: TypeEnv) (name: string) (varId: IRId) (annot: TypeExpr option) : unit =
    let rec bounded fuel (t: TypeExpr) =
        fuel > 0 &&
        match resolveSurfaceAlias env 8 t with
        | TyBounded (_, lo, hi) -> lo.IsSome || hi.IsSome
        | TyArray (elem, _) -> bounded (fuel - 1) elem
        | TyTuple ts -> ts |> List.exists (bounded (fuel - 1))
        | _ -> false
    match annot with
    | Some t when not (name.StartsWith "__") && bounded 32 t -> env.Shared.BoundedBinders[varId] <- t
    | _ -> ()

/// The bound guards of an assignment: the target's declared type, on the value
/// just stored. A cell of an array has the bound of its element.
and private boundChecksForAssign (env: TypeEnv) (lhsSurface: Expr) (tL: TypedExpr) : TypeResult<TypedExpr list> =
    let rec declared (e: Expr) : (string * TypeExpr) option =
        match e.Kind with
        | ExprKind.ExprVar n ->
            lookupVar n env |> Option.bind (fun vi ->
                // (`a(0) += swp()` stores through a let that keeps `a`'s array: inferAssignOnce)
                let n, varId =
                    match vi.TypedValue with
                    | Some { Kind = TExprVar (kept, id, _) } when n.StartsWith "__cas" -> kept, id
                    | _ -> n, vi.VarId
                match env.Shared.BoundedBinders.TryGetValue varId with
                | true, t -> Some (n, t)
                | _ -> None)
        | ExprKind.ExprTyped (x, _) | ExprKind.ExprApp (x, _) -> declared x
        | ExprKind.ExprTupleIndex (x, { Kind = ExprKind.ExprLit (LitInt k) }) ->
            declared x |> Option.bind (fun (n, t) ->
                match resolveSurfaceAlias env 8 t with
                | TyTuple ts -> List.tryItem (int k) ts |> Option.map (fun c -> ($"{n}[{k}]", c))
                | _ -> None)
        | _ -> None
    match declared lhsSurface with
    | None -> Ok []
    | Some (n, t) ->
        let isArray = match IR.stripUnits (env.Shared.Subst.Resolve tL.Type) with ArrayElem _ -> true | _ -> false
        let target =
            match resolveSurfaceAlias env 8 t with
            | TyArray (elem, _) when not isArray -> elem
            | _ -> t
        synthesizeBoundChecks env (Some target) n lhsSurface

/// Runtime bound guards on a callable's bounded parameters (checked on entry)
/// and bounded return (checked on the value the body produces), for a function,
/// a nested function and a lambda alike. The body is rewritten to
///
///     { <param guards>; let __ret_f = <body>; <return guards>; __ret_f }
///
/// only when some guard exists, so an unbounded signature keeps its body node
/// untouched. `bodyEnv` has the parameters bound; `owner` names the callable in
/// a guard's message.
and internal wrapBoundedCallable (bodyEnv: TypeEnv) (owner: string) (parms: (string * TypeExpr option) list) (ret: TypeExpr option) (tBody: TypedExpr) : TypeResult<TypedExpr> =
    let span = tBody.Span
    let synAt k : Expr = { Kind = k; Span = span }
    parms
    |> List.map (fun (p, ty) -> synthesizeBoundChecks bodyEnv ty $"parameter {p} of {owner}" (synAt (ExprKind.ExprVar p)))
    |> sequenceResults |> Result.map List.concat
    |> Result.bind (fun pChecks ->
    match ret with
    | None when pChecks.IsEmpty -> Ok tBody
    | _ ->
    let retName = $"__ret{bodyEnv.Shared.Builder.FreshId()}"
    let retId = bodyEnv.Shared.Builder.FreshId()
    let retEnv = bindVarSimple retName retId tBody.Type bodyEnv
    (match ret with
     | Some _ -> synthesizeBoundChecks retEnv ret $"the return value of {owner}" (synAt (ExprKind.ExprVar retName))
     | None -> Ok [])
    |> Result.map (fun rChecks ->
        let body =
            if rChecks.IsEmpty then tBody
            else
                let tb : TypedBinding = {
                    Name = retName; VarId = retId; Type = tBody.Type
                    Identity = None; IsMutable = false; IsLetMut = false; Ascribed = false; Value = tBody
                    SubBindings = []; Destructure = DSPositional; PostChecks = []; ErasedType = None }
                mkTypedSpan (TExprBlock (TStmtLet tb :: (rChecks |> List.map TStmtExpr),
                                         Some (mkTypedSpan (TExprVar (retName, retId, None)) tBody.Type span)))
                            tBody.Type span
        if pChecks.IsEmpty then body
        else mkTypedSpan (TExprBlock (pChecks |> List.map TStmtExpr, Some body)) tBody.Type span))

/// Resolve a surface type through ORDINARY alias chains. Distinct from
/// `lowerTypeExpr`'s resolution, which answers in IRType and has therefore
/// already thrown the bounds away -- this keeps the surface node, which is the
/// only place the bound EXPRESSIONS survive. Fuel-bounded like the
/// elaborators' `resolveTop`.
and internal resolveSurfaceAlias (env: TypeEnv) (fuel: int) (ty: TypeExpr) : TypeExpr =
    if fuel <= 0 then ty else
    match ty with
    | TyNamed (n, []) ->
        // (the table is keyed by identity: whatever else this module calls `n` is not the alias)
        let ident =
            Map.tryFind n env.LocalTypeNames
            |> Option.orElse (Map.tryFind n env.ImportedTypeNames)
            |> Option.defaultValue n
        match Map.tryFind ident env.SurfaceAliases with
        | Some body -> resolveSurfaceAlias env (fuel - 1) body
        | None -> ty
    | TyConstrained (inner, _) -> resolveSurfaceAlias env (fuel - 1) inner
    | _ -> ty

/// A bound's endpoint as the number it folds to; as written where it does not.
and internal foldedEndpoint (env: TypeEnv) (e: Expr) : Expr =
    if Set.isEmpty (StaticEval.collectFreeNames e) then e
    else
        match evalStaticValueExpr env e with
        | Ok (StaticEval.SVInt n) -> mkExpr e.Span (ExprKind.ExprLit (LitInt n))
        | Ok (StaticEval.SVFloat f) -> mkExpr e.Span (ExprKind.ExprLit (LitFloat f))
        | _ -> e

/// An alias's body for the modules that import it for a static fold: no name of this module's own
/// types is left in the way of a bound (resolveSurfaceAlias), and a bound's
/// endpoint is its value (`max=L` over a `let static L`).
and internal portableAlias (env: TypeEnv) (body: TypeExpr) : TypeExpr =
    let endpoint = foldedEndpoint env
    let rec go fuel (t: TypeExpr) =
        if fuel <= 0 then t else
        match resolveSurfaceAlias env 8 t with
        | TyBounded (inner, lo, hi) -> TyBounded (go (fuel - 1) inner, Option.map endpoint lo, Option.map endpoint hi)
        | TyArray (elem, its) -> TyArray (go (fuel - 1) elem, its)
        | TyTuple ts -> TyTuple (ts |> List.map (go (fuel - 1)))
        | t -> t
    go 16 body

/// The bound written on an array annotation's ELEMENT type. Returns the two
/// endpoints plus the DEPTH of array nesting the bound sits under, so the
/// caller can guard depth 1 and refuse deeper rather than ignore it.
and internal elementBoundOf (env: TypeEnv) (annot: TypeExpr) : (Expr option * Expr option * int) option =
    let rec go depth (t: TypeExpr) =
        match resolveSurfaceAlias env 8 t with
        | TyArray (elem, _) -> go (depth + 1) elem
        | TyBounded (_, lo, hi) when depth > 0 && (lo.IsSome || hi.IsSome) -> Some (lo, hi, depth)
        | _ -> None
    go 0 annot

/// Runtime guards for an ELEMENT-position bound: `Array<Float64<min=0.0,
/// max=1.0> like Y, Z>` asserts EVERY cell is in range. Emits an explicit
/// loop nest with one `TExprConstraintCheck` per endpoint in the innermost
/// body, so the first offending cell panics with the bound's own message.
///
/// NOT the obvious `reduce(lo <= x, (&&), true)`: (1) `inferReduce`'s rank-k
/// desugar requires LITERAL extents, so a `let static n` extent would fail
/// outright with "reduce() currently supports only rank-1 arrays"; (2) that
/// desugar reads cells with untagged ints, so every rank >= 2 bounded array
/// would earn two spurious BL4003 tag warnings on a loop the user never
/// wrote. Building the typed nodes directly avoids both (no inference runs
/// over synthesized code). Loop variables are plain int64 and the cell read
/// is a bare `TExprIndex`, the same shape `inferReduce`'s desugar produces.
///
/// REFUSED rather than silently skipped (a bound that evaporates is the bug
/// this fixes): compact/ragged/grouped/compound axes (not a dense nest) and
/// bounds nested more than one array deep.
and internal synthesizeElementBoundChecks (env: TypeEnv) (annot: TypeExpr) (subjectName: string) (targetSurface: Expr) : TypeResult<TypedExpr list> =
    match elementBoundOf env annot with
    | None -> Ok []
    | Some (_, _, depth) when depth > 1 ->
        Error (ConstraintErr ($"the bound on the element type of '{subjectName}' is not enforced: it sits {depth} array levels deep, and the guard synthesis walks one. Flatten to a single Array<T<min=.., max=..> like I, J, ...> annotation, whose elements ARE checked."))
    | Some (lo, hi, _) ->
        inferExpr env targetSurface |> Result.bind (fun tSubj ->
        match env.Shared.Subst.Resolve tSubj.Type with
        | ArrayElem arrTy ->
            let exotic =
                arrTy.IndexTypes |> List.tryFind (fun ix ->
                    ix.IxKind <> IxKPlain || ix.Symmetry <> SymNone)
            match exotic with
            | Some ix ->
                Error (ConstraintErr (sprintf "the bound on the element type of '%s' is not enforced: the array has a %s axis, whose stored cells are not a dense loop nest (folding canonical vs logical cells differs, and ragged/compound axes have no rectangular extent). Bound the element of a dense array, or check the values explicitly."
                                              subjectName
                                              (match ix.Symmetry with
                                               | SymNone -> "ragged, grouped, or compound"
                                               | _ -> "compact symmetric/antisymmetric/Hermitian")))
            | None ->
            let span = targetSurface.Span
            let mkT k ty = mkTypedSpan k ty span
            let int64Ty = IRTScalar ETInt64
            let n = arrTy.IndexTypes.Length
            // One loop variable per axis. Plain int64 (see docstring); the ids
            // come from the builder so they cannot collide with user bindings.
            let idxVars =
                arrTy.IndexTypes |> List.mapi (fun k _ ->
                    ($"__ebnd_{subjectName}_{k}", env.Shared.Builder.FreshId()))
            // Upper bound per axis: the index record's own extent when it has
            // folded to a literal, else `extents(subject)` -- scalar at rank 1,
            // a tuple to project at higher rank (inferExtents' two shapes).
            let extentsTy =
                if n = 1 then int64Ty else IRTTuple (List.replicate n int64Ty)
            let hiOf k (ix: IRIndexType) =
                match ix.Extent with
                | IRLit (IRLitInt v) -> mkT (TExprLit (LitInt v)) int64Ty
                | _ ->
                    let ext = mkT (TExprExtents tSubj) extentsTy
                    if n = 1 then ext
                    else mkT (TExprTupleIndex (ext, mkT (TExprLit (LitInt (int64 k))) int64Ty)) int64Ty
            let identity = match tSubj.Kind with TExprVar (_, _, id) -> id | _ -> None
            let elemRead =
                let refs = idxVars |> List.map (fun (nm, vid) -> mkT (TExprVar (nm, vid, None)) int64Ty)
                mkT (TExprIndex (tSubj, refs, identity)) arrTy.ElemType
            // Bounds are INCLUSIVE on both ends, exactly as in the top-level
            // path -- `Ast.boundedConjuncts`' orientation, one guard per endpoint.
            let endpoints =
                (lo |> Option.map (fun l -> ("min", l, true)) |> Option.toList)
                @ (hi |> Option.map (fun h -> ("max", h, false)) |> Option.toList)
            endpoints
            |> List.map (fun (side, bexpr, isLo) ->
                // The endpoint belongs to the cell's declared numeric type.
                // Inferring it alone rounds a Float64 bound through Float32
                // before the synthesized comparison ever sees the cell.
                checkExpr env arrTy.ElemType bexpr |> Result.map (fun tB ->
                    let cond =
                        if isLo then mkT (TExprBinOp (Elementwise, OpLe, tB, elemRead)) (IRTScalar ETBool)
                        else mkT (TExprBinOp (Elementwise, OpLe, elemRead, tB)) (IRTScalar ETBool)
                    let msg = $"Bound violation in an element of '{subjectName}' ({side})"
                    TStmtExpr (mkT (TExprConstraintCheck (cond, "BL8001", msg)) IRTUnit)))
            |> sequenceResults
            |> Result.map (fun checkStmts ->
                let zero = mkT (TExprLit (LitInt 0L)) int64Ty
                let his = arrTy.IndexTypes |> List.mapi hiOf
                let nest =
                    List.foldBack2 (fun (nm, vid) hiE inner -> [TStmtForIn (nm, vid, zero, hiE, inner)])
                        idxVars his checkStmts
                [ mkT (TExprBlock (nest, None)) IRTUnit ])
        // Not an array after all (e.g. the annotation lost to inference) --
        // nothing to walk. The aggregate REJECTION path owns the other
        // direction, so this cannot silently swallow a misplaced bound.
        | _ -> Ok [])

/// Struct and bound checks for an assignment statement/expression: a field mutation
/// re-checks the OBJECT's constraints, and those of the structs that hold it; an assigned
/// struct was checked where it was made.
and structChecksForAssign (env: TypeEnv) (lhsSurface: Expr) (tL: TypedExpr) : TypeResult<TypedExpr list> =
    let namedOf (t: TypedExpr) = match IR.stripUnits (env.Shared.Subst.Resolve t.Type) with IRTNamed n -> Some n | _ -> None
    // The clauses that read what the write went into: of each struct on the way to the root, those naming the
    // field the way goes through (`o.ps(0).a = 7` is read by a clause of `o` that names `ps`).
    let rec holders (at: Expr) (t: TypedExpr) : TypeResult<TypedExpr list> =
        match at.Kind, t.Kind with
        | ExprKind.ExprField (o, f), TExprField (tObj, _, _) ->
            structConstraintChecks env (Some f) tObj.Type o |> Result.bind (fun own -> holders o tObj |> Result.map (fun outer -> own @ outer))
        | ExprKind.ExprApp (x, _), TExprIndex (tx, _, _) -> holders x tx
        | _ -> Ok []
    match lhsSurface.Kind, tL.Kind with
    | ExprKind.ExprField (objSurface, _), TExprField (tObj, _, _) ->
        synthesizeStructChecks env tObj.Type objSurface |> Result.bind (fun checks ->
        holders objSurface tObj |> Result.map (fun outer -> checks @ outer))
    | _ ->
    // A cell of an array that is a field has the bound of the field's element.
    let rec fieldOf (at: Expr) (t: TypedExpr) =
        match at.Kind, t.Kind with
        | ExprKind.ExprField (_, f), TExprField (tObj, _, _) -> namedOf tObj |> Option.map (fun n -> (n, f))
        | ExprKind.ExprApp (x, _), TExprIndex (tx, _, _) -> fieldOf x tx
        | _ -> None
    match fieldOf lhsSurface tL with
    | None -> boundChecksForAssign env lhsSurface tL
    | Some (sname, f) ->
        let declared =
            Map.tryFind (Blade.Types.TypeOrigins.sourceName sname) env.StructStatics
            |> Option.bind (fun info -> info.FieldDecls |> List.tryFind (fun d -> d.Name = f))
        let cellBound =
            match declared |> Option.map (fun d -> resolveSurfaceAlias env 8 d.Type) with
            | Some (TyArray (elem, _) as whole) ->
                let isArray = match IR.stripUnits (env.Shared.Subst.Resolve tL.Type) with ArrayElem _ -> true | _ -> false
                synthesizeBoundChecks env (Some (if isArray then whole else elem)) $"field {f}" lhsSurface
            | _ -> Ok []
        holders lhsSurface tL |> Result.bind (fun clauses -> cellBound |> Result.map (fun bound -> clauses @ bound))

and inferForExpr env source kernelOpt : TypeResult<TypedExpr> =
    match source with
    | ForArrays (arrays, Some inClause) ->
        // Co-iteration: for (A, B) in range<Idx<N>> <@> lambda(a, b) -> ...
        // All arrays share the iteration space from the in-clause
        arrays |> List.map (inferExpr env) |> sequenceResults |> Result.bind (fun tArrays ->
        inferExpr env inClause |> Result.bind (fun tVirtual ->
            // The `in` clause supplies the shared iteration index, so it must
            // be a VIRTUAL array (range<...>, reverse<...>, blocked<...>) --
            // its type is an all-SIdxVirt arrow (ArrayElem's IsVirtual). A
            // stored array, zip, or loop object is rejected here: co-iterating
            // stored arrays is `for (A, B)` with no `in` clause (==
            // method_for(A, B)); zipping them is method_for(zip(A, B)).
            let sharedRecordsRes =
                match env.Shared.Subst.Resolve(tVirtual.Type) with
                | ArrayElem at when at.IsVirtual && not (List.isEmpty at.IndexTypes) ->
                    // ALL of the in-clause's slots become shared iteration
                    // records -- `for (A, B) in range<Lat, Lon>` co-iterates the
                    // full LatxLon product space. Multi-slot spaces require
                    // every slot plain dense (a sole packed/compound slot is
                    // fine -- its Rank levels walk the flat canonical cells).
                    if coIterableRecords at.IndexTypes then Ok at.IndexTypes
                    else Error (IndexSpaceErr "for (...) in range<...>: a multi-slot iteration space must consist of plain dense index types (a packed or compound slot cannot share the product with other slots)")
                | resolved ->
                    Error (BuiltinArgErr $"the `in` clause of `for (...) in <source>` must be a virtual array (range<...>, reverse<...>, or blocked<...>) -- it supplies the shared iteration index; got {ppIRType resolved}. Drop the `in` clause to co-iterate stored arrays (for (A, B) == method_for(A, B)), or use method_for(zip(A, B)) to zip them.")
            sharedRecordsRes |> Result.bind (fun sharedRecords ->

            let identities = List.map (operandIdentity env) tArrays
            // For co-iteration, all arrays use the shared index space.
            match tArrays |> loopOperandArrayTypes env "for" (fun i -> getArrayType env (arrays[i])) with
            | Error e -> Error e
            | Ok arrayTypes ->
            // Real per-array S-dim counts (see the zip arms: the IRTInfer
            // fallback in buildApplyInfo needs true ranks to compute the
            // kernel slice rank when this loop reaches it via inferApply).
            let sDimsPerArray = computeSDimsPerArray arrayTypes
            let totalSDims = sDimsPerArray |> List.sum

            let mfInfo : TypedMethodForInfo = {
                Arrays = tArrays; Identities = identities; ArrayTypes = arrayTypes
                SDimsPerArray = sDimsPerArray; TotalSDims = totalSDims
                SharedIndexTypes = sharedRecords
            }
            let loopTy = IRTLoop {
                Kind = LKMethod; Arity = Some arrays.Length
                ArrayTypes = arrayTypes |> List.map mkArrayLike; KernelType = None
            }
            let tLoop = mkTyped (TExprMethodFor mfInfo) loopTy
            
            match kernelOpt with
            | Some kernel ->
                // Infer the kernel and build co-iteration ApplyInfo directly
                inferExpr env kernel |> Result.bind (fun tK ->
                    let resolvedKernel = resolveTypedExpr env tK
                    match resolvedKernel.Kind with
                    | TExprLambda lambdaInfo ->
                        // Kernel arity: N (one value param per co-iterated array)
                        // or N + R (values plus the R shared iteration indices).
                        // In the N + R form the in-clause virtual source rides
                        // along as a TRAILING operand -- its per-slot params bind
                        // to the loop indices through the same VirtualRange
                        // element machinery the outer-product path uses for
                        // range<...> slots, so `for (uq, ph) in range<Y, X> <@>
                        // lambda(zu, zp, i, j) -> ...` gives the kernel both the
                        // co-iterated values and the (i, j) coordinates.
                        let nOperands = tArrays.Length
                        let idxSlotTypes =
                            sharedRecords |> List.collect (iterationComponentTypes env)
                        let idxParamCount = idxSlotTypes.Length
                        let wantsIndices = lambdaInfo.Params.Length = nOperands + idxParamCount
                        if not wantsIndices && lambdaInfo.Params.Length <> nOperands then
                            Error (ArgCountErr $"for (...) in co-iteration kernel takes {nOperands} parameter(s) (one per co-iterated array) or {nOperands + idxParamCount} (values plus the {idxParamCount} shared iteration indices), got {lambdaInfo.Params.Length}")
                        else
                        // Bind the kernel params to their iterated types: value
                        // params to the operands' ELEMENT types, index params to
                        // the tagged Nat<...> slot types. The body was inferred
                        // against unresolved vars, so deferred intrinsics (e.g.
                        // imag(zp) on a complex operand) only resolve correctly
                        // once the params are unified here -- the same post-body
                        // unification buildApplyInfo performs for <@> applies.
                        let paramUnifyResult =
                            let valueTypes = arrayTypes |> List.map (_.ElemType)
                            let rowTypes = if wantsIndices then valueTypes @ idxSlotTypes else valueTypes
                            if lambdaInfo.Params.Length = rowTypes.Length then
                                List.zip lambdaInfo.Params rowTypes
                                |> List.fold (fun acc (p, row) ->
                                    acc |> Result.bind (fun () -> unify env.Shared.Subst (env.Shared.Subst.Resolve p.Type) row))
                                    (Ok ())
                            else Ok ()
                        match paramUnifyResult with
                        | Error e -> Error e
                        | Ok () ->
                        // (F2: projections of the now-bound parameters)
                        settleOpenProjections env lambdaInfo.Body
                        // Extended operand lists: the virtual source appended
                        // LAST so the real arrays keep their param positions.
                        let (exArrays, exIdentities, exTypes) =
                            if wantsIndices then
                                let vAt =
                                    match env.Shared.Subst.Resolve tVirtual.Type with
                                    | ArrayElem at -> at
                                    | _ -> { ElemType = IRTScalar ETInt64; IndexTypes = sharedRecords; IsVirtual = true; Identity = None }
                                (tArrays @ [tVirtual],
                                 identities @ [AIDLiteral (env.Shared.Builder.FreshId())],
                                 arrayTypes @ [vAt])
                            else (tArrays, identities, arrayTypes)
                        let exSDims = computeSDimsPerArray exTypes
                        let exTotalSDims = List.sum exSDims
                        let exMfInfo : TypedMethodForInfo = {
                            mfInfo with
                                Arrays = exArrays; Identities = exIdentities; ArrayTypes = exTypes
                                SDimsPerArray = exSDims; TotalSDims = exTotalSDims
                        }
                        // Carry the resolved param types into the stored kernel
                        // (records are immutable -- the substitution refinements
                        // above don't rewrite lambdaInfo.Params in place).
                        let resolvedLambdaInfo =
                            { lambdaInfo with
                                Params = lambdaInfo.Params |> List.map (fun p -> { p with Type = env.Shared.Subst.Resolve p.Type }) }
                        let storedKernel = mkTyped (TExprLambda resolvedLambdaInfo) tK.Type
                        // Infer element type: prefer kernel return type, fall back to arrays.
                        // Phase B2: returns IRType.
                        let elemType =
                            let resolved = env.Shared.Subst.Resolve(lambdaInfo.ReturnType)
                            match resolved with
                            | IRTScalar _ as t -> t
                            | ArrayElem arr -> arr.ElemType
                            | IRTUnitAnnotated (IRTScalar _, _) as t -> t
                            | _ ->
                                match arrayTypes with
                                | at :: _ -> at.ElemType
                                | [] -> IRTScalar ETFloat64
                        // Output type: array with shared index structure + kernel T-dims
                        let (kernelTDims, kernelOutputRank) =
                            let resolved = env.Shared.Subst.Resolve(lambdaInfo.ReturnType)
                            match resolved with
                            | ArrayElem arr ->
                                let tDims = arr.IndexTypes |> List.map (fun idx -> { idx with Kind = TDimension })
                                (tDims, tDims.Length)
                            | _ -> ([], 0)
                        let outputIndexTypes = sharedRecords @ (kernelTDims |> List.map (fun idx -> { idx with Id = env.Shared.Builder.FreshId() }))
                        let outputType = mkArrayArrow outputIndexTypes elemType None
                        // G67: a compact kernel cell is refused on this path too
                        // (the same check as inferApply's).
                        match kernelTDims |> List.tryFind (fun ix -> ix.Symmetry <> SymNone) with
                        | Some _ -> Error (RowMapCompactCell "has a compact index group")
                        | None ->
                        // Note: SymcomStates/TriangularLevels/SpeedupFactor are unused
                        // by the co-iteration codegen path -- it derives loop structure
                        // directly from SharedIndexTypes
                        let info : TypedApplyInfo = {
                            Loop = mkTyped (TExprMethodFor exMfInfo) loopTy
                            Kernel = storedKernel
                            Arrays = exArrays; Identities = exIdentities
                            ArrayTypes = exTypes; SharedIndexTypes = sharedRecords
                            SymcomStates = List.replicate exTotalSDims SCNeither
                            TriangularLevels = List.replicate exTotalSDims false
                            SDimsPerArray = exSDims
                            KernelInputRanks = lambdaInfo.Params |> List.map (fun _ -> 0)
                            KernelOutputRank = kernelOutputRank
                            KernelTDims = kernelTDims
                            SpeedupFactor = 1L; ReynoldsSpeedup = 1L
                            HasReynolds = false; OutputType = outputType
                            AlgebraRequest = None; IsCoIteration = true
                            IsComposeApply = false
                            IsRowStage = false
                        }
                        Ok (mkTyped (TExprApply info) outputType)
                    | _ ->
                        // Fallback: treat as generic apply
                        inferApply env tLoop tK)
            | None -> Ok tLoop)))

    | ForArrays (arrays, None) ->
        // No in-clause: equivalent to method_for(arrays)
        inferMethodFor env arrays |> Result.bind (fun tLoop ->
            match kernelOpt with
            | Some kernel -> inferExpr env kernel |> Result.bind (fun tK -> inferApply env tLoop tK)
            | None -> Ok tLoop)
    | ForKernel kernel ->
        inferObjectFor env kernel |> Result.bind (fun tLoop ->
            match kernelOpt with
            | Some e -> inferExpr env e |> Result.bind (fun tA -> inferApply env tLoop tA)
            | None -> Ok tLoop)

/// The type of a folded value. An array is typed as the literal of its cells; one the checker has no type for (a nest
/// of unequal depth) has an open one.
let rec internal typeOfStaticValue (env: TypeEnv) (v: StaticEval.StaticValue) : IRType =
    let typeOfValue = typeOfStaticValue env
    match v with
    | StaticEval.SVInt _ -> IRTScalar ETInt64
    | StaticEval.SVInt32 _ -> IRTScalar ETInt32
    | StaticEval.SVNat32 _ -> IRTScalar ETNat32
    | StaticEval.SVNat64 _ -> IRTScalar ETNat64
    | StaticEval.SVFloat _ -> IRTScalar ETFloat64
    | StaticEval.SVFloat32 _ -> IRTScalar ETFloat32
    | StaticEval.SVBool _ -> IRTScalar ETBool
    | StaticEval.SVString _ -> IRTScalar ETString
    | StaticEval.SVUnit -> IRTUnit
    | StaticEval.SVTuple vs -> IRTTuple (vs |> List.map typeOfValue)
    | StaticEval.SVArray _ ->
        (match inferExpr env (StaticEval.staticValueToExpr noSpan v) with
         | Ok te -> env.Shared.Subst.Resolve te.Type
         | Error _ -> env.Shared.Subst.Fresh ())
    | StaticEval.SVStruct (name, _) -> IRTNamed name
    | StaticEval.SVQuantity (x, u) -> IRTUnitAnnotated (typeOfValue x, u)

/// THE TYPE-LEVEL READS OF A STATIC EXPRESSION (gap G864; formalism 5.4), answered from the types of `env`:
/// `rank(e)`, the lengths of `extents(e)` that the type states, and what a static function applied to a run-time
/// argument may know of it. The evaluator (StaticEval) works on syntax; it asks here for each such read, with the
/// names its fold has bound. Every read is a trial: nothing of the checking it does stays.
let internal staticTypeReader (env: TypeEnv) : StaticEval.StaticTypeReader =
    let typeOfValue = typeOfStaticValue env
    // The fold's names over the checker's: its parameters and locals, and in a static function's body the
    // module's statics, whatever the caller calls by the same name.
    let scope (fold: StaticEval.StaticEnv) (e: Expr) : TypeEnv =
        let bind (n: string) (t: IRType) (into: TypeEnv) = bindVarSimple n (into.Shared.Builder.FreshId()) t into |> hideStatic n
        collectFreeVars Set.empty e |> Set.fold (fun into n ->
            match Map.tryFind n fold.RuntimeLocals, Map.tryFind n fold.Values with
            | Some facts, _ -> bind n facts.Type into
            | None, _ when fold.LocalTypes.ContainsKey n -> bind n fold.LocalTypes[n] into
            | None, Some v when fold.Locals.Contains n || (fold.InCallee && fold.Globals.ContainsKey n) -> bind n (typeOfValue v) into
            | _ -> into) env
    let trial (env: TypeEnv) (e: Expr) (read: TypedExpr -> Result<'a, string>) : Result<'a, string> =
        let undo = trialRestorePoint env
        let answer =
            try
                match inferExpr env e with
                | Ok te -> read te
                | Error err -> Error (formatTypeError err)
            with TypeErrorRaised (err, _) -> Error (formatTypeError err)
        undo ()
        answer
    let resolved (te: TypedExpr) = env.Shared.Subst.Resolve te.Type
    // May the run leave `te` out? It calls nothing the compiler does not evaluate, writes nothing and cannot fail:
    // a name (of no map that may), its fields, members and rows at written positions inside them, and what the
    // effect analysis clears.
    let mayBeLeftOut (env: TypeEnv) (e: Expr) (te: TypedExpr) : Result<unit, string> =
        let movable (te: TypedExpr) = Blade.Effects.isMovable (effectsOfBody env None te)
        let deferredThatMay (te: TypedExpr) =
            match te.Kind with
            | TExprVar (name, vid, _) ->
                (match lookupVar name env with
                 | Some { VarId = v; TypedValue = Some ({ Kind = TExprApply _ } as map) } when v = vid -> not (movable map)
                 | _ -> env.Shared.DeferredAliasRoots.ContainsKey vid)
            | _ -> false
        let rec holdsDeferred (te: TypedExpr) = deferredThatMay te || typedExprChildren te |> List.exists holdsDeferred
        let rowInside (a: TypedExpr) (positions: TypedExpr list) =
            match IR.stripUnits (env.Shared.Subst.Resolve a.Type) with
            | ArrayElem at when positions.Length <= at.IndexTypes.Length ->
                List.forall2 (fun (i: TypedExpr) (ix: IRIndexType) ->
                    match i.Kind, Blade.IRPrint.tryEvalIntIR ix.Extent with
                    | TExprLit (LitInt n), Some len -> ix.Rank = 1 && n >= 0L && n < len
                    | _ -> false) positions (List.take positions.Length at.IndexTypes)
            | _ -> false
        let rec clear (te: TypedExpr) =
            match te.Kind with
            | TExprVar _ -> true
            | TExprField (o, _, _) -> clear o
            | TExprTupleIndex (o, { Kind = TExprLit _ }) -> clear o
            | TExprIndex (a, positions, _) | TExprApp (a, positions) when rowInside a positions -> clear a
            | _ -> movable te
        match runtimeCallUnderRank env e with
        | Some _ -> Error "Static evaluation: it holds a call that only the run makes"
        | None ->
            if not (holdsDeferred te) && clear te then Ok ()
            else Error "Static evaluation: evaluating it may write or fail, which only the run can do"
    { Rank = fun fold e ->
        let env = scope fold e
        trial env e (fun te ->
            match runtimeCallUnderRank env e with
            | Some (_, why) -> Error why
            | None ->
                match IR.stripUnits (resolved te) with
                | ArrayElem at -> Ok (at.IndexTypes |> List.sumBy (fun ix -> int64 ix.Rank))
                | IRTInfer v ->
                    (match env.Shared.Subst.GetArityConstraint v with
                     | Some k -> Ok (int64 k)
                     | None -> Error "Static evaluation: the type does not say this rank here (in a generic function, each instance decides it)")
                | _ -> Ok 0L)
      Extents = fun fold axis e ->
        let env = scope fold e
        trial env (mkExpr e.Span (ExprKind.ExprExtents e)) (fun _ -> Ok ()) |> Result.bind (fun () ->
        trial env e (fun te ->
            mayBeLeftOut env e te |> Result.bind (fun () ->
                match IR.stripUnits (resolved te) with
                | ArrayElem at ->
                    let length (k: int) (ix: IRIndexType) =
                        match ix.IxKind, Blade.IRPrint.tryEvalIntIR ix.Extent with
                        | (IxKCompound | IxKCompoundDynamic | IxKSparse | IxKGroupOuter | IxKGroupMember | IxKRagged | IxKRaggedInline | IxKRaggedOpaque), _
                        | _, None -> Error $"Static evaluation: the length of axis {k} is known only at run time"
                        | _, Some n -> Ok n
                    (match axis with
                     | Some k when k < 0 || k >= at.IndexTypes.Length || at.IndexTypes.Length = 1 ->
                         Error $"Static evaluation: `extents` has no member {k} here"
                     | Some k -> length k at.IndexTypes[k] |> Result.map List.singleton
                     | None -> at.IndexTypes |> List.mapi length |> List.fold (fun acc r -> acc |> Result.bind (fun ns -> r |> Result.map (fun n -> ns @ [ n ]))) (Ok []))
                | _ -> Error "Static evaluation: the length is known only at run time")))
      Argument = fun fold e ->
        let env = scope fold e
        trial env e (fun te -> mayBeLeftOut env e te |> Result.map (fun () -> { Type = resolved te; Arity = None } : StaticEval.RuntimeFacts))
      Call = fun fold e -> trial (scope fold e) e (fun _ -> Ok ()) }
