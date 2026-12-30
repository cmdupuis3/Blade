/// Symmetry deduction (the deduction triad), EARLY TIER: adjacent-pair swap
/// parity of fixed-arity typed kernel bodies, deduced bottom-up from
/// per-primitive tables (opSwapClass, combineBinOp) plus interprocedural
/// SIGN-PARITY call summaries (deduceSignParities). Pure analysis over
/// TypedAst; TypeCheck's buildApplyInfo hook and checkFunctionDecl summary
/// decide what a parity MEANS (placed before TypeCheck so it can invoke this internally).
///
/// Transposing one ADJACENT parameter pair (pi, pj) gives each subtree a
/// Parity: PInv (e[swap]=e), PNeg (e[swap]=-e), PConj (e[swap]=conj e), or
/// PBottom -- the closed-world default: "no claim," dense storage, never compact-and-corrupt.
module Blade.Deduce

open Blade.Ast
open Blade.Types
open Blade.IR
open Blade.TypedAst

/// Swap-parity of a kernel body under transposition of one adjacent parameter pair.
///
/// PConj is the Hermitian element: e[swap] = conj(e), the law of
/// `x * conj(y)`. Over complex elements it is NOT invariance -- identity
/// -mirror (comm) storage would answer mirrored reads un-conjugated and
/// sign-mirror (anticomm) storage would answer them negated, both silent
/// corruption -- so it exists to REFUTE those declarations, never to
/// license storage (no compact class is user-writable for it yet). Over
/// REAL elements conj is the identity and the same body IS invariant, so
/// PConj's consumers must type-gate before treating it as a contradiction.
type Parity =
    | PInv
    | PNeg
    | PConj
    | PBottom

/// SIGN-parity of a function body under NEGATING one parameter --
/// interprocedural half of table 2, lifted from primitives to callees.
///
///   SOdd     f(.., -x, ..) = -f(..)   (odd/sign-linear in that parameter)
///   SEven    f(.., -x, ..) =  f(..)   (that parameter's SIGN is irrelevant;
///                                      NOT "the parameter is irrelevant" --
///                                      `extents(row)` is even in `row`)
///   SUnknown no claim.
///
/// Deduced bottom-up like the pair parities, per function in decl order --
/// what lets `mymean(x - y)` come out PNeg, not PBottom, under swap.
type SignParity =
    | SOdd
    | SEven
    | SUnknown

/// Table 1: swap class of a primitive op under operand exchange. Mirrors
/// the boolean comm tables (TypeCheck.inferApply's section arm /
/// Lowering.lowerTypedSection), extended with `-` as antisymmetric (`/`, `%`, `^`, comparisons: neither).
let private opSwapClass (op: BinOp) : Parity =
    match op with
    | OpAdd | OpMul | OpEq | OpNeq | OpAnd | OpOr -> PInv
    | OpSub -> PNeg
    | _ -> PBottom

/// A float literal's value at its node's width: a Float32 literal is the
/// nearest Float32 (`16777217.0` is 16777216 there), as every lane reads it.
let private litAtWidth (t: IRType) (f: float) : float =
    match stripUnits t with
    | IRTScalar ETFloat32 | IRTIdxTagged (IRTScalar ETFloat32, _) -> float (float32 f)
    | _ -> f

/// `+` on Strings joins them in order: no swap class (a node typed String).
let private joinsText (e: TypedExpr) : bool =
    match stripUnits e.Type with
    | IRTScalar ETString -> true
    | _ -> false

/// Structural equality of `l` and `r` MODULO the pair swap (pi pj): does
/// transposing l yield r, node for node? Vars compare by VarId, not surface
/// name; the swapped pair cross-matches, others must match id (unknown kinds never mirror).
// TAILCALLS-OFF: every walker below recurses over a function body's TypedExpr, whose depth grows with the
// source's nesting AND with the length of a let chain (flattenBindings inlines each let into the next); each is
// guarded by StackGuard, and the deduce* entries ABSTAIN (no claim) rather than refuse when a guard trips.
let rec private mirrorEq (pi: IRId) (pj: IRId) (l: TypedExpr) (r: TypedExpr) : bool =
    StackGuard.check "type checking" l.Span
    match l.Kind, r.Kind with
    | TExprVar (_, idL, _), TExprVar (_, idR, _) ->
        (idL = pi && idR = pj) || (idL = pj && idR = pi)
        || (idL = idR && idL <> pi && idL <> pj)
    | TExprLit a, TExprLit b -> a = b
    | TExprSection a, TExprSection b -> a = b
    | TExprBinOp (mA, oA, lA, rA), TExprBinOp (mB, oB, lB, rB) ->
        mA = mB && oA = oB
        && ((mirrorEq pi pj lA lB && mirrorEq pi pj rA rB)
            // A COMMUTATIVE op (opSwapClass PInv is exactly that set) also
            // mirrors cross-matched: swap(l) = rB op lB equals lB op rB.
            // What certifies `x*conj(y) + conj(x)*y` invariant -- the swap
            // image of each addend is the OTHER one with its factors commuted.
            || (opSwapClass oA = PInv && not (joinsText l) && mirrorEq pi pj lA rB && mirrorEq pi pj rA lB))
    | TExprUnaryOp (oA, iA), TExprUnaryOp (oB, iB) ->
        oA = oB && mirrorEq pi pj iA iB
    | TExprApp (fA, aA), TExprApp (fB, aB) ->
        aA.Length = aB.Length
        && mirrorEq pi pj fA fB
        && List.forall2 (mirrorEq pi pj) aA aB
    | TExprReduce (aA, kA, iA), TExprReduce (aB, kB, iB) ->
        mirrorEq pi pj aA aB
        && kernelEq kA kB
        && (match iA, iB with
            | None, None -> true
            | Some x, Some y -> mirrorEq pi pj x y
            | _ -> false)
    | TExprExtents aA, TExprExtents aB -> mirrorEq pi pj aA aB
    | TExprIndex (aA, iA, _), TExprIndex (aB, iB, _) ->
        iA.Length = iB.Length
        && mirrorEq pi pj aA aB
        && List.forall2 (mirrorEq pi pj) iA iB
    | TExprTuple aA, TExprTuple aB ->
        aA.Length = aB.Length && List.forall2 (mirrorEq pi pj) aA aB
    | TExprIf (cA, tA, eA), TExprIf (cB, tB, eB) ->
        mirrorEq pi pj cA cB && mirrorEq pi pj tA tB && mirrorEq pi pj eA eB
    | TExprField (oA, fA, _), TExprField (oB, fB, _) ->
        fA = fB && mirrorEq pi pj oA oB
    // Deliberately NO TExprMatch arm: matches only mirror if PATTERN BINDERS
    // correspond, and this function has no binder-correspondence parameter
    // for that (deducePackFold supplies one by hand) -- `false` is already sound.
    | _ -> false

/// Reduce kernels inside mirror candidates: only a literal operator section
/// or the SAME named reference compares equal (lambda binder ids defeat structural comparison -- conservative false).
and private kernelEq (a: TypedExpr) (b: TypedExpr) : bool =
    match a.Kind, b.Kind with
    | TExprSection x, TExprSection y -> x = y
    | TExprVar (_, ia, _), TExprVar (_, ib, _) -> ia = ib
    | _ -> false

/// Conjugate-mirror: does transposing (pi pj) in `l` yield conj(r), node
/// for node? Sound as a ONE-SIDED certificate because the swap is an
/// involution: swap(l) = conj(r) semantically forces swap(r) = conj(l).
/// conj peels through its own nodes (scalar OpConj and the array-level
/// TExprArrayConjugate) and distributes over the field ops; everything
/// else answers FALSE -- a bare var is never the conjugate of another,
/// so failure lands on PBottom, never a wrong claim.
let rec private conjMirrorEq (pi: IRId) (pj: IRId) (l: TypedExpr) (r: TypedExpr) : bool =
    StackGuard.check "type checking" l.Span
    let peeled (e: TypedExpr) =
        match e.Kind with
        | TExprUnaryOp (OpConj, inner) | TExprArrayConjugate inner -> Some inner
        | _ -> None
    (match peeled r with
     | Some r' -> mirrorEq pi pj l r'   // swap(l) = conj(conj r') = r'
     | None -> false)
    || (match peeled l with
        | Some l' -> mirrorEq pi pj l' r   // swap(conj l') = conj(swap l') = conj(r) iff swap(l') = r
        | None -> false)
    || (match l.Kind, r.Kind with
        // conj is a field automorphism: it distributes over + - * / and
        // negation, so the certificate recurses per operand (cross-matched
        // too when the op commutes -- the same license mirrorEq uses).
        | TExprBinOp (mA, oA, lA, rA), TExprBinOp (mB, oB, lB, rB)
            when mA = mB && oA = oB
                 && (match oA with OpAdd | OpSub | OpMul | OpDiv -> true | _ -> false) ->
            (conjMirrorEq pi pj lA lB && conjMirrorEq pi pj rA rB)
            || (opSwapClass oA = PInv
                && conjMirrorEq pi pj lA rB && conjMirrorEq pi pj rA lB)
        | TExprUnaryOp (OpNeg, a), TExprUnaryOp (OpNeg, b)
        | TExprArrayNegate a, TExprArrayNegate b -> conjMirrorEq pi pj a b
        | _ -> false)

/// Table 2: combine child parities through a binary op (the non-mirror
/// case) -- the sign chain rule.
let private combineBinOp (op: BinOp) (a: Parity) (b: Parity) : Parity =
    match op with
    | OpMul | OpDiv ->
        // Sign-multiplicative in each operand: (-x)*y = -(x*y), x/(-y) =
        // -(x/y); PNeg*PNeg = PInv -- (a-b)*(a-b) is even. conj is a field
        // automorphism, so it is multiplicative too: conj(l)*conj(r) =
        // conj(l*r) -- but ONLY jointly (PConj paired with PInv would need
        // the invariant side provably real, which parities don't track).
        (match a, b with
         | PInv, PInv -> PInv
         | PInv, PNeg | PNeg, PInv -> PNeg
         | PNeg, PNeg -> PInv
         | PConj, PConj -> PConj
         | _ -> PBottom)
    | OpAdd | OpSub ->
        // Jointly sign-linear: both operands must transform the same way
        // ((-x)+(-y) = -(x+y); mixed parities certify nothing). conj
        // distributes over both: conj(l) +/- conj(r) = conj(l +/- r).
        (match a, b with
         | PInv, PInv -> PInv
         | PNeg, PNeg -> PNeg
         | PConj, PConj -> PConj
         | _ -> PBottom)
    | OpEq | OpNeq | OpAnd | OpOr | OpLt | OpLe | OpGt | OpGe ->
        // Boolean results absorb sign: only joint invariance survives.
        (match a, b with PInv, PInv -> PInv | _ -> PBottom)
    | _ ->
        // %, ^, and anything else: invariance only (^ lowers to pow()).
        (match a, b with PInv, PInv -> PInv | _ -> PBottom)

/// Every EXPRESSION carried inside a pattern. Only `TPatGuarded` holds one,
/// but it can sit at any depth of a composite pattern -- walking the whole
/// shape catches what `TypedMatchCase.Guard` alone would miss.
let rec private patGuardExprs (p: TypedPattern) : TypedExpr list =
    match p.Kind with
    | TPatGuarded (inner, g) -> g :: patGuardExprs inner
    | TPatTuple ps -> ps |> List.collect patGuardExprs
    | TPatCons (h, t) -> patGuardExprs h @ patGuardExprs t
    | TPatVariant (_, Some payload, _) -> patGuardExprs payload
    | TPatStruct (_, flds) -> flds |> List.collect (snd >> patGuardExprs)
    | TPatWild | TPatVar _ | TPatLit _ | TPatVariant (_, None, _) -> []

/// The immediate sub-expressions of the node kinds the claim checker reads
/// (statements' expressions included); None for any other kind.
let private claimChildren (e: TypedExpr) : TypedExpr list option =
    match e.Kind with
    | TExprLit _ | TExprVar _ | TExprSection _ | TExprArity _ | TExprWildcard
    | TExprZero | TExprRange _ | TExprReverse _ | TExprQualified _ -> Some []
    | TExprBinOp (_, _, l, r) | TExprTupleIndex (l, r) | TExprComplexLit (l, r) | TExprDotDot (l, r) -> Some [ l; r ]
    | TExprUnaryOp (_, x) | TExprExtents x | TExprArrayNegate x | TExprArrayConjugate x
    | TExprCompute x | TExprPure x | TExprField (x, _, _) -> Some [ x ]
    | TExprApp (f, args) -> Some (f :: args)
    | TExprIndex (a, idxs, _) -> Some (a :: idxs)
    | TExprTuple es | TExprSequence es | TExprStack es | TExprZip es | TExprProdSum es | TExprArrayLit (es, _) -> Some es
    | TExprFma (a, b, c) | TExprIf (a, b, c) -> Some [ a; b; c ]
    | TExprReduce (a, k, i) -> Some (a :: k :: Option.toList i)
    | TExprSort (a, k) -> Some [ a; k ]
    | TExprLet (_, _, v, b) -> Some [ v; b ]
    | TExprLambda li -> Some [ li.Body ]
    | TExprApply info -> Some (info.Kernel :: info.Arrays)
    | TExprMatch (s, cases) ->
        Some (s :: (cases |> List.collect (fun c -> c.Body :: Option.toList c.Guard @ patGuardExprs c.Pattern)))
    | TExprAssign (l, r) -> Some [ l; r ]
    | TExprBlock (stmts, fin) ->
        let ofStmt (s: TypedStmt) =
            match s with
            | TStmtLet b -> Some [ b.Value ]
            | TStmtExpr x -> Some [ x ]
            | TStmtAssign (l, r) -> Some [ l; r ]
            | TStmtForIn _ -> None
        let parts = stmts |> List.map ofStmt
        if parts |> List.forall Option.isSome then Some ((parts |> List.collect Option.get) @ Option.toList fin) else None
    | _ -> None

/// A range whose every extent is a literal: it reads nothing.
let private literalRange (ixs: IRIndexType list) : bool =
    ixs |> List.forall (fun ix -> match ix.Extent with IRLit (IRLitInt _) -> true | _ -> false)

/// Conservative "does this subtree reference VarId v": unknown node kinds
/// answer TRUE, so every consumer of this helper fails toward PBottom / SUnknown.
let rec private usesVar (v: IRId) (e: TypedExpr) : bool =
    StackGuard.check "type checking" e.Span
    match e.Kind with
    | TExprLit _ | TExprSection _ | TExprArity _ -> false
    | TExprVar (_, id, _) -> id = v
    | TExprBinOp (_, _, l, r) -> usesVar v l || usesVar v r
    | TExprUnaryOp (_, i) -> usesVar v i
    | TExprApp (f, args) -> usesVar v f || List.exists (usesVar v) args
    | TExprReduce (a, k, i) ->
        usesVar v a || usesVar v k || (match i with Some x -> usesVar v x | None -> false)
    | TExprExtents a -> usesVar v a
    | TExprProdSum args -> List.exists (usesVar v) args
    | TExprIndex (a, idxs, _) -> usesVar v a || List.exists (usesVar v) idxs
    | TExprTuple es | TExprSequence es | TExprZip es -> List.exists (usesVar v) es
    | TExprIf (c, t, f) -> usesVar v c || usesVar v t || usesVar v f
    | TExprField (o, _, _) -> usesVar v o
    | TExprMatch (scrut, cases) ->
        // Pattern BINDERS are fresh ids, never `v`; only the scrutinee,
        // guards, and arm bodies can mention it -- precise here (not the
        // blanket TRUE below) so an untouched match reads even/invariant.
        usesVar v scrut
        || cases |> List.exists (fun c ->
               usesVar v c.Body
               || (match c.Guard with Some g -> usesVar v g | None -> false)
               || (patGuardExprs c.Pattern |> List.exists (usesVar v)))
    | TExprLet (_, _, value, body) -> usesVar v value || usesVar v body
    // A lambda reads what its body reads; an apply what its operands and its
    // kernel read (the Loop field restates the operands).
    | TExprLambda li -> usesVar v li.Body
    | TExprApply info -> List.exists (usesVar v) info.Arrays || usesVar v info.Kernel
    | TExprCompute x | TExprPure x -> usesVar v x
    | TExprZero | TExprWildcard -> false
    // A range reads its extents, which are IR: literal ones read nothing.
    | TExprRange ixs -> not (literalRange ixs)
    | TExprDotDot (lo, hi) -> usesVar v lo || usesVar v hi
    | TExprSort (a, k) -> usesVar v a || usesVar v k
    | TExprTupleIndex (t, i) -> usesVar v t || usesVar v i
    | TExprArrayNegate x | TExprArrayConjugate x -> usesVar v x
    | TExprArrayLit (es, _) -> List.exists (usesVar v) es
    | TExprFma (a, b, c) -> usesVar v a || usesVar v b || usesVar v c
    | TExprComplexLit (re, im) -> usesVar v re || usesVar v im
    | _ -> true   // unknown: assume it uses v

// Binding-form normalization (ONE descent, shared by every walker below).
//
// Blade's bind-then-use idiom is the brace block `{ let d = x - y; d * d }`
// (TExprBlock([TStmtLet b], Some final)) or TExprLet (`wrapMutualReturnBody`'s
// declared-return chains); neither is understood below, so bindings are
// eliminated ONCE via substitution rather than taught to every walker
// (`mirrorEq` lacks a binder-correspondence param): `{ let d = x - y; d * d }`
// becomes (x-y)*(x-y), certified by `combineBinOp OpMul PNeg PNeg = PInv`.
//
// NO-REGRESSION INVARIANT: an un-eliminated binding leaves its node
// standing, so a bail-out is a loss of PRECISION only, never soundness.

/// Node count over the kinds the walkers understand. Anything else counts as
/// "large" so it can never pass the duplication cap.
let rec private exprSize (e: TypedExpr) : int =
    StackGuard.check "type checking" e.Span
    let sum = List.sumBy exprSize
    match e.Kind with
    | TExprLit _ | TExprSection _ | TExprArity _ | TExprVar _ | TExprWildcard
    | TExprZero | TExprRange _ | TExprReverse _ | TExprQualified _ -> 1
    | TExprBinOp (_, _, l, r) -> 1 + exprSize l + exprSize r
    | TExprUnaryOp (_, i) -> 1 + exprSize i
    | TExprExtents a | TExprArrayNegate a | TExprArrayConjugate a -> 1 + exprSize a
    | TExprField (o, _, _) -> 1 + exprSize o
    | TExprApp (f, args) -> 1 + exprSize f + sum args
    | TExprTupleIndex (t, i) -> 1 + exprSize t + exprSize i
    | TExprIndex (a, idxs, _) -> 1 + exprSize a + sum idxs
    | TExprTuple es | TExprSequence es | TExprStack es | TExprZip es | TExprProdSum es -> 1 + sum es
    | TExprComplexLit (re, im) -> 1 + exprSize re + exprSize im
    | TExprFma (a, b, c) -> 1 + exprSize a + exprSize b + exprSize c
    | TExprIf (c, t, f) -> 1 + exprSize c + exprSize t + exprSize f
    | TExprReduce (a, k, i) ->
        1 + exprSize a + exprSize k + (match i with Some x -> exprSize x | None -> 0)
    | _ -> 1000   // unmodelled: "large"

/// Occurrence count of `v`, conservative UPWARD: unmodeled kinds count as 2
/// ("many"); the `usesVar` fallback (conservative-TRUE) keeps it never an
/// UNDER-estimate, which the `= 0` / `= 1` decisions below rely on.
let rec private countVar (v: IRId) (e: TypedExpr) : int =
    StackGuard.check "type checking" e.Span
    let c = countVar v
    let sum = List.sumBy c
    match e.Kind with
    | TExprLit _ | TExprSection _ | TExprArity _ | TExprWildcard
    | TExprZero | TExprRange _ | TExprReverse _ | TExprQualified _ -> 0
    | TExprVar (_, id, _) -> if id = v then 1 else 0
    | TExprBinOp (_, _, l, r) -> c l + c r
    | TExprUnaryOp (_, i) -> c i
    | TExprExtents a | TExprArrayNegate a | TExprArrayConjugate a -> c a
    | TExprField (o, _, _) -> c o
    | TExprConstraintCheck (cond, _, _) -> c cond
    | TExprBreakIf cond -> c cond
    | TExprApp (f, args) -> c f + sum args
    | TExprTupleIndex (t, i) -> c t + c i
    | TExprIndex (a, idxs, _) -> c a + sum idxs
    | TExprTuple es | TExprSequence es | TExprStack es | TExprZip es | TExprProdSum es -> sum es
    | TExprArrayLit (es, _) -> sum es
    | TExprComplexLit (re, im) -> c re + c im
    | TExprFma (x, y, z) -> c x + c y + c z
    | TExprIf (cond, t, f) -> c cond + c t + c f
    | TExprReduce (a, k, i) -> c a + c k + (match i with Some x -> c x | None -> 0)
    | TExprLet (_, _, value, body) -> c value + c body
    | TExprMatch (scrut, cases) ->
        c scrut
        + (cases |> List.sumBy (fun case ->
               c case.Body
               + (match case.Guard with Some g -> c g | None -> 0)
               + (patGuardExprs case.Pattern |> List.sumBy c)))
    | _ -> if usesVar v e then 2 else 0

/// Capture-free substitution of `repl` for every TExprVar bearing VarId `v`.
///
/// Returns None on an unrewritable node kind, LEAVING THE BINDING IN PLACE
/// (precision loss, not unsoundness) -- the single `| _ ->` arm is what
/// makes TExprLambda's `Captures`, TypedApplyInfo's ten expression fields,
/// TExprAssign, and other mutation sites safe BY CONSTRUCTION. Binder IRIds
/// are globally unique, so no alpha-renaming is needed: `repl` can't be captured.
let rec private substVar (v: IRId) (repl: TypedExpr) (e: TypedExpr) : TypedExpr option =
    StackGuard.check "type checking" e.Span
    let sub = substVar v repl
    let subs (es: TypedExpr list) =
        let rs = es |> List.map sub
        if rs |> List.forall Option.isSome then Some (rs |> List.map Option.get) else None
    let ok k = Some { e with Kind = k }
    match e.Kind with
    | TExprVar (_, id, _) when id = v -> Some repl
    | TExprLit _ | TExprSection _ | TExprArity _ | TExprVar _ | TExprWildcard
    | TExprZero | TExprRange _ | TExprReverse _ | TExprQualified _ -> Some e
    | TExprBinOp (m, op, l, r) ->
        (match sub l, sub r with
         | Some a, Some b -> ok (TExprBinOp (m, op, a, b))
         | _ -> None)
    | TExprUnaryOp (op, i) -> sub i |> Option.bind (fun a -> ok (TExprUnaryOp (op, a)))
    | TExprExtents a -> sub a |> Option.bind (fun x -> ok (TExprExtents x))
    | TExprArrayNegate a -> sub a |> Option.bind (fun x -> ok (TExprArrayNegate x))
    | TExprArrayConjugate a -> sub a |> Option.bind (fun x -> ok (TExprArrayConjugate x))
    | TExprField (o, f, i) -> sub o |> Option.bind (fun x -> ok (TExprField (x, f, i)))
    | TExprConstraintCheck (cond, code, msg) ->
        sub cond |> Option.bind (fun x -> ok (TExprConstraintCheck (x, code, msg)))
    | TExprBreakIf cond ->
        sub cond |> Option.bind (fun x -> ok (TExprBreakIf x))
    | TExprApp (f, args) ->
        (match sub f, subs args with
         | Some g, Some a -> ok (TExprApp (g, a))
         | _ -> None)
    | TExprTupleIndex (t, i) ->
        (match sub t, sub i with
         | Some a, Some b -> ok (TExprTupleIndex (a, b))
         | _ -> None)
    | TExprIndex (a, idxs, ident) ->
        (match sub a, subs idxs with
         | Some x, Some ix -> ok (TExprIndex (x, ix, ident))
         | _ -> None)
    | TExprTuple es -> subs es |> Option.bind (fun x -> ok (TExprTuple x))
    | TExprSequence es -> subs es |> Option.bind (fun x -> ok (TExprSequence x))
    | TExprStack es -> subs es |> Option.bind (fun x -> ok (TExprStack x))
    | TExprZip es -> subs es |> Option.bind (fun x -> ok (TExprZip x))
    | TExprProdSum es -> subs es |> Option.bind (fun x -> ok (TExprProdSum x))
    | TExprArrayLit (es, aty) -> subs es |> Option.bind (fun x -> ok (TExprArrayLit (x, aty)))
    | TExprComplexLit (re, im) ->
        (match sub re, sub im with
         | Some a, Some b -> ok (TExprComplexLit (a, b))
         | _ -> None)
    | TExprFma (x, y, z) ->
        (match sub x, sub y, sub z with
         | Some a, Some b, Some c -> ok (TExprFma (a, b, c))
         | _ -> None)
    | TExprIf (cond, t, f) ->
        (match sub cond, sub t, sub f with
         | Some a, Some b, Some d -> ok (TExprIf (a, b, d))
         | _ -> None)
    | TExprReduce (a, k, i) ->
        let si = match i with None -> Some None | Some x -> sub x |> Option.map Some
        (match sub a, sub k, si with
         | Some x, Some y, Some z -> ok (TExprReduce (x, y, z))
         | _ -> None)
    | TExprSort (a, k) ->
        (match sub a, sub k with
         | Some x, Some y -> ok (TExprSort (x, y))
         | _ -> None)
    | TExprDotDot (lo, hi) ->
        (match sub lo, sub hi with
         | Some x, Some y -> ok (TExprDotDot (x, y))
         | _ -> None)
    | TExprLet (n, vid, value, body) ->
        (match sub value, sub body with
         | Some a, Some b -> ok (TExprLet (n, vid, a, b))
         | _ -> None)
    | TExprBlock (stmts, final) ->
        // Only the two statement forms that compute a value are rewritable;
        // an assignment or a for-in loop drops out through the None below,
        // which is precisely the guard against inlining across a mutation.
        let subStmt (s: TypedStmt) =
            match s with
            | TStmtLet b ->
                (match sub b.Value,
                       (let ps = b.PostChecks |> List.map (fun (i, x) -> sub x |> Option.map (fun y -> (i, y)))
                        if ps |> List.forall Option.isSome then Some (ps |> List.map Option.get) else None) with
                 | Some nv, Some nps -> Some (TStmtLet { b with Value = nv; PostChecks = nps })
                 | _ -> None)
            | TStmtExpr x -> sub x |> Option.map TStmtExpr
            | TStmtAssign _ | TStmtForIn _ -> None
        let ss = stmts |> List.map subStmt
        let sf = match final with None -> Some None | Some x -> sub x |> Option.map Some
        (match ss |> List.forall Option.isSome, sf with
         | true, Some f -> ok (TExprBlock (ss |> List.map Option.get, f))
         | _ -> None)
    | TExprMatch (scrut, cases) ->
        // Patterns are left alone (BINDERS are fresh, never `v`) except a
        // `TPatGuarded` expression; if one mentions `v`, substitution is
        // refused -- a stranded FREE var would make parityOf misread it as PInv, a false claim not a lost one.
        let subCase (c: TypedMatchCase) =
            if patGuardExprs c.Pattern |> List.exists (usesVar v) then None
            else
                let sg = match c.Guard with None -> Some None | Some g -> sub g |> Option.map Some
                (match sub c.Body, sg with
                 | Some b, Some g -> Some { c with Body = b; Guard = g }
                 | _ -> None)
        let cs = cases |> List.map subCase
        (match sub scrut, cs |> List.forall Option.isSome with
         | Some s, true -> ok (TExprMatch (s, cs |> List.map Option.get))
         | _ -> None)
    // A lambda and a loop-object apply, FOR THE ANALYSES ONLY: the body, the
    // operands and the kernel are rewritten; the side records a lowering
    // would read (a lambda's Captures, the apply's typing records) are left
    // as they were -- nothing below lowers a rewritten tree. Implicit lifting
    // puts these inside ordinary arithmetic (`a - mean(a)` over a row is an
    // apply whose kernel reads `a`).
    | TExprCompute x -> sub x |> Option.bind (fun y -> ok (TExprCompute y))
    | TExprPure x -> sub x |> Option.bind (fun y -> ok (TExprPure y))
    | TExprLambda li ->
        sub li.Body |> Option.bind (fun b -> ok (TExprLambda { li with Body = b }))
    | TExprApply info ->
        let loop =
            match info.Loop.Kind with
            | TExprMethodFor mf ->
                subs mf.Arrays |> Option.map (fun xs -> { info.Loop with Kind = TExprMethodFor { mf with Arrays = xs } })
            | _ -> Some info.Loop   // provenance only: no analysis reads it
        (match subs info.Arrays, sub info.Kernel, loop with
         | Some xs, Some k, Some l -> ok (TExprApply { info with Arrays = xs; Kernel = k; Loop = l })
         | _ -> None)
    | _ -> if usesVar v e then None else Some e

/// Is this whole tree inside the world `substVar` can rewrite? Queried with
/// an IRId no binder can hold, so it can only discover an unmodelled node kind.
let private isRewritable (e: TypedExpr) : bool =
    (substVar System.Int32.MinValue e e).IsSome

/// Does the expression write (an assignment anywhere in it, a lambda's body
/// included)? A node kind the claim checker does not read answers true.
let rec private exprMayWrite (e: TypedExpr) : bool =
    StackGuard.check "type checking" e.Span
    match e.Kind with
    | TExprAssign _ -> true
    | TExprBlock (stmts, _) when stmts |> List.exists (function TStmtAssign _ | TStmtForIn _ -> true | _ -> false) -> true
    | _ ->
        match claimChildren e with
        | Some cs -> cs |> List.exists exprMayWrite
        | None -> true

/// THE FULL FOLD OF A RANK-k ARRAY, read back (for the claim checker only).
/// `reduce(A, op, axes = k)` is typed as the loop nest it runs
/// (TypeCheckInferReduce.reduceRankKDesugar): `{ let src = A; let mut acc =
/// seed; for i in 0..n { for j in 0..m { acc = acc op src(i, j) } }; acc }`.
/// No checker reads a loop, so every such block becomes the fold it came
/// from, `reduce(A, op, seed)` with a SCALAR type over a rank-k operand: the
/// left fold of every cell in row-major order. A block of any other shape is
/// left as it is.
let foldNests (body: TypedExpr) : TypedExpr =
    let rec nest (acc: IRId) (ivars: IRId list) (stmts: TypedStmt list) : (TypedExpr * TypedExpr) option =
        match stmts with
        | [ TStmtForIn (_, iv, { Kind = TExprLit (LitInt 0L) }, { Kind = TExprLit (LitInt _) }, inner) ] -> nest acc (iv :: ivars) inner
        | [ TStmtExpr { Kind = TExprAssign ({ Kind = TExprVar (_, a, _) }, rhs) } ]
        | [ TStmtAssign ({ Kind = TExprVar (_, a, _) }, rhs) ] when a = acc && ivars.Length >= 2 ->
            let readsAll (x: TypedExpr) =
                match x.Kind with
                | TExprIndex (src, idxs, _) | TExprApp (src, idxs)
                    when idxs |> List.map (fun i -> match i.Kind with TExprVar (_, id, _) -> Some id | _ -> None)
                         = (List.rev ivars |> List.map Some) -> Some src
                | _ -> None
            (match rhs.Kind with
             | TExprBinOp (Elementwise, op, { Kind = TExprVar (_, v, _) }, cell) when v = acc ->
                 readsAll cell |> Option.map (fun src -> (src, { rhs with Kind = TExprSection op }))
             | TExprApp (k, [ { Kind = TExprVar (_, v, _) }; cell ]) when v = acc ->
                 readsAll cell |> Option.map (fun src -> (src, k))
             | _ -> None)
        | _ -> None
    // TAILCALLS-OFF: recurses over the body; StackGuard line.
    let rec go (e: TypedExpr) : TypedExpr =
        StackGuard.check "type checking" e.Span
        let k kind = { e with Kind = kind }
        let gs = List.map go
        match e.Kind with
        | TExprBlock (stmts, Some ({ Kind = TExprVar (_, res, _) } as fin)) when stmts |> List.exists (function TStmtForIn _ -> true | _ -> false) ->
            let plain (b: TypedBinding) = b.Destructure = DSPositional && List.isEmpty b.SubBindings && List.isEmpty b.PostChecks
            let found =
                match stmts with
                | [ TStmtLet s; TStmtLet a; (TStmtForIn _ as loop) ] when plain s && plain a && a.VarId = res ->
                    (match nest a.VarId [] [ loop ] with
                     | Some ({ Kind = TExprVar (_, id, _) }, kern) when id = s.VarId -> Some (s.Value, kern, a.Value)
                     | _ -> None)
                | [ TStmtLet a; (TStmtForIn _ as loop) ] when plain a && a.VarId = res ->
                    nest a.VarId [] [ loop ] |> Option.map (fun (src, kern) -> (src, kern, a.Value))
                | _ -> None
            (match found with
             | Some (src, kern, seed) -> { e with Kind = TExprReduce (go src, go kern, Some (go seed)); Type = fin.Type }
             | None -> e)
        | TExprBlock (stmts, fin) ->
            let st (s: TypedStmt) =
                match s with
                | TStmtLet b -> TStmtLet { b with Value = go b.Value }
                | TStmtExpr x -> TStmtExpr (go x)
                | TStmtAssign (l, r) -> TStmtAssign (l, go r)
                | TStmtForIn _ -> s
            k (TExprBlock (stmts |> List.map st, Option.map go fin))
        | TExprBinOp (m, op, l, r) -> k (TExprBinOp (m, op, go l, go r))
        | TExprUnaryOp (op, x) -> k (TExprUnaryOp (op, go x))
        | TExprApp (f, args) -> k (TExprApp (go f, gs args))
        | TExprIf (c, a, b) -> k (TExprIf (go c, go a, go b))
        | TExprLet (n, v, x, b) -> k (TExprLet (n, v, go x, go b))
        | TExprReduce (a, kern, i) -> k (TExprReduce (go a, go kern, Option.map go i))
        | TExprTuple es -> k (TExprTuple (gs es))
        | TExprTupleIndex (x, i) -> k (TExprTupleIndex (go x, i))
        | TExprCompute x -> k (TExprCompute (go x))
        | TExprPure x -> k (TExprPure (go x))
        | TExprAssign (l, r) -> k (TExprAssign (l, go r))
        | TExprMatch (s, cases) ->
            k (TExprMatch (go s, cases |> List.map (fun c -> { c with Body = go c.Body; Guard = Option.map go c.Guard })))
        | _ -> e
    StackGuard.abstainWhenTooDeep (fun () -> go body) (fun () -> body)

/// SCRATCH ARRAYS (read after write, deep review 2 decision 2): the rank-1
/// array literals a body binds with `let` and then writes cell by cell. One
/// is evaluated with its writes only when every other use of its name reads
/// it -- a one-subscript read, a write's target, a `reduce` / `extents`
/// operand or an operand of a loop-object apply (implicit lifting) -- so no
/// second name or view can alias it.
let private scratchArraysOf (body: TypedExpr) : Set<IRId> =
    let cands = System.Collections.Generic.HashSet<IRId>()
    let written = System.Collections.Generic.HashSet<IRId>()
    let rec peel (x: TypedExpr) =
        match x.Kind with
        | TExprCompute y | TExprPure y | TExprBlock ([], Some y) -> peel y
        | _ -> x
    let isLit (v: TypedExpr) =
        match (peel v).Kind with
        | TExprArrayLit (es, _) -> not es.IsEmpty && es |> List.forall (fun x -> match (peel x).Kind with TExprArrayLit _ -> false | _ -> true)
        | _ -> false
    let target (lhs: TypedExpr) =
        match lhs.Kind with
        | TExprIndex ({ Kind = TExprVar (_, id, _) }, [ _ ], _) | TExprApp ({ Kind = TExprVar (_, id, _) }, [ _ ]) -> written.Add id |> ignore
        | _ -> ()
    // TAILCALLS-OFF: recurses over the body; StackGuard line.
    let rec scan (e: TypedExpr) =
        StackGuard.check "type checking" e.Span
        match e.Kind with
        | TExprLet (_, vid, v, _) when isLit v -> cands.Add vid |> ignore
        | TExprAssign (l, _) -> target l
        | TExprBlock (stmts, _) ->
            for s in stmts do
                match s with
                | TStmtLet b when isLit b.Value -> cands.Add b.VarId |> ignore
                | TStmtAssign (l, _) -> target l
                | _ -> ()
        | _ -> ()
        match claimChildren e with
        | Some cs -> List.iter scan cs
        | None -> ()
    let ids = (StackGuard.abstainWhenTooDeep (fun () -> scan body; true) (fun () -> false), Set.ofSeq cands |> Set.intersect (Set.ofSeq written))
    match ids with
    | false, _ -> Set.empty
    | true, ids when ids.IsEmpty -> Set.empty
    | true, ids ->
        let mine (x: TypedExpr) = match x.Kind with TExprVar (_, id, _) -> ids.Contains id | _ -> false
        // TAILCALLS-OFF: recurses over the body; StackGuard line.
        let rec ok (e: TypedExpr) : bool =
            StackGuard.check "type checking" e.Span
            match e.Kind with
            | TExprVar (_, id, _) -> not (ids.Contains id)
            | TExprIndex (a, [ i ], _) | TExprApp (a, [ i ]) when mine a -> ok i
            | TExprAssign (l, r) -> okTarget l && ok r
            | TExprReduce (a, k, i) when mine a -> ok k && Option.forall ok i
            | TExprExtents a when mine a -> true
            | TExprApply info -> ok info.Kernel && info.Arrays |> List.forall (fun a -> mine a || ok a)
            | TExprBlock (stmts, fin) ->
                stmts |> List.forall (fun s ->
                    match s with
                    | TStmtLet b -> ok b.Value
                    | TStmtExpr x -> ok x
                    | TStmtAssign (l, r) -> okTarget l && ok r
                    | TStmtForIn _ -> false)
                && Option.forall ok fin
            | _ ->
                match claimChildren e with
                | Some cs -> List.forall ok cs
                | None -> ids |> Set.forall (fun id -> not (usesVar id e))
        and okTarget (l: TypedExpr) =
            match l.Kind with
            | TExprIndex (a, [ i ], _) | TExprApp (a, [ i ]) when mine a -> ok i
            | _ -> ok l
        if StackGuard.abstainWhenTooDeep (fun () -> ok body) (fun () -> false) then ids else Set.empty

/// The names a body assigns (whole or through a cell), in first-write order.
let assignedNames (body: TypedExpr) : string list =
    let names = System.Collections.Generic.List<string>()
    let rec root (l: TypedExpr) =
        match l.Kind with
        | TExprVar (n, _, _) -> Some n
        | TExprIndex (a, _, _) | TExprApp (a, _) | TExprField (a, _, _) | TExprTupleIndex (a, _) -> root a
        | _ -> None
    let note (l: TypedExpr) = root l |> Option.iter (fun n -> if not (names.Contains n) then names.Add n)
    // TAILCALLS-OFF: recurses over the body; StackGuard line.
    let rec scan (e: TypedExpr) =
        StackGuard.check "type checking" e.Span
        match e.Kind with
        | TExprAssign (l, _) -> note l
        | TExprBlock (stmts, _) -> for s in stmts do (match s with TStmtAssign (l, _) -> note l | _ -> ())
        | _ -> ()
        match claimChildren e with
        | Some cs -> List.iter scan cs
        | None -> ()
    StackGuard.abstainWhenTooDeep (fun () -> scan body; List.ofSeq names) (fun () -> List.ofSeq names)

/// A VALUE THAT DEPENDS ON EARLIER CALLS (ledger G447). A body that writes a
/// binding it does not bind itself -- a captured `let mut`, a captured
/// array's cell -- and reads it before writing it, unconditionally and on
/// every path, returns what EARLIER calls left there: `{ G = G + 1; G * 100
/// + x + y }`, `{ let old = G; G = x; old }`. One call's two argument orders
/// start from one state, but compact storage changes which calls happen and
/// in what order, so no claim about the value can be judged. Some name when
/// the body may read such a binding before a whole, top-level write of it;
/// a call of a function or a lambda while one is unwritten counts as a read
/// (a callee may read it). `bound` are the kernel's parameters.
let staleStateRead (bound: IRId list) (body: TypedExpr) : string option =
    let run () =
        let binders = System.Collections.Generic.HashSet<IRId>(bound)
        let written = System.Collections.Generic.Dictionary<IRId, string>()
        let rec root (l: TypedExpr) =
            match l.Kind with
            | TExprVar (n, id, _) -> Some (n, id)
            | TExprIndex (a, _, _) | TExprApp (a, _) | TExprField (a, _, _) | TExprTupleIndex (a, _) -> root a
            | _ -> None
        let rec pat (p: TypedPattern) =
            match p.Kind with
            | TPatVar (_, id) -> binders.Add id |> ignore
            | TPatTuple ps -> List.iter pat ps
            | TPatCons (h, tl) -> pat h; pat tl
            | TPatVariant (_, Some q, _) | TPatGuarded (q, _) -> pat q
            | TPatStruct (_, flds) -> flds |> List.iter (snd >> pat)
            | _ -> ()
        // TAILCALLS-OFF: recurses over the body; StackGuard line.
        let rec scan (e: TypedExpr) =
            StackGuard.check "type checking" e.Span
            match e.Kind with
            | TExprAssign (l, _) -> root l |> Option.iter (fun (n, id) -> written[id] <- n)
            | TExprLet (_, id, _, _) -> binders.Add id |> ignore
            | TExprLambda li -> for p in li.Params do binders.Add p.VarId |> ignore
            | TExprMatch (_, cases) -> for c in cases do pat c.Pattern
            | TExprBlock (stmts, _) ->
                for s in stmts do
                    match s with
                    | TStmtLet b -> binders.Add b.VarId |> ignore
                    | TStmtAssign (l, _) -> root l |> Option.iter (fun (n, id) -> written[id] <- n)
                    | _ -> ()
            | _ -> ()
            match claimChildren e with
            | Some cs -> List.iter scan cs
            | None -> ()
        scan body
        let captured = written |> Seq.filter (fun kv -> not (binders.Contains kv.Key)) |> Seq.map (fun kv -> (kv.Key, kv.Value)) |> List.ofSeq
        if captured.IsEmpty then None
        else
            let fresh = System.Collections.Generic.HashSet<IRId>()
            let unwritten () = captured |> List.filter (fun (id, _) -> not (fresh.Contains id))
            // The first unwritten captured binding `e` may read: a mention
            // (not as a write's target), or any call while one is unwritten.
            // TAILCALLS-OFF: recurses over one expression; StackGuard line.
            let rec reads (e: TypedExpr) : string option =
                StackGuard.check "type checking" e.Span
                let pending = unwritten ()
                if pending.IsEmpty then None
                else
                    match e.Kind with
                    | TExprVar (_, id, _) -> pending |> List.tryFind (fun (i, _) -> i = id) |> Option.map snd
                    | TExprApp ({ Kind = TExprVar (_, fid, _) }, _) when not (binders.Contains fid) && not (pending |> List.exists (fun (i, _) -> i = fid)) ->
                        Some (snd pending.Head)
                    | TExprAssign (l, r) -> readsTarget l |> Option.orElse (reads r)
                    | TExprBlock (stmts, fin) ->
                        stmts |> List.tryPick (fun s ->
                            match s with
                            | TStmtLet b -> reads b.Value
                            | TStmtExpr x -> reads x
                            | TStmtAssign (l, r) -> readsTarget l |> Option.orElse (reads r)
                            | TStmtForIn _ -> Some (snd pending.Head))
                        |> Option.orElse (fin |> Option.bind reads)
                    | _ ->
                        match claimChildren e with
                        | Some cs -> cs |> List.tryPick reads
                        | None -> Some (snd pending.Head)
            // A write's target is not a read of its root; its subscripts are.
            and readsTarget (l: TypedExpr) : string option =
                match l.Kind with
                | TExprVar _ -> None
                | TExprIndex (a, idxs, _) -> readsTarget a |> Option.orElse (idxs |> List.tryPick reads)
                | TExprApp (a, idxs) -> readsTarget a |> Option.orElse (idxs |> List.tryPick reads)
                | _ -> reads l
            let rec peel (x: TypedExpr) =
                match x.Kind with
                | TExprBlock ([], Some y) | TExprCompute y | TExprPure y -> peel y
                | _ -> x
            let wholeWrite (s: TypedStmt) =
                match s with
                | TStmtAssign ({ Kind = TExprVar (_, id, _) }, r) | TStmtExpr { Kind = TExprAssign ({ Kind = TExprVar (_, id, _) }, r) } -> Some (id, r)
                | _ -> None
            match (peel body).Kind with
            | TExprBlock (stmts, fin) ->
                let rec go (ss: TypedStmt list) =
                    match ss with
                    | [] -> fin |> Option.bind reads
                    | s :: rest ->
                        match wholeWrite s with
                        | Some (id, r) ->
                            (match reads r with
                             | Some n -> Some n
                             | None ->
                                 if captured |> List.exists (fun (i, _) -> i = id) then fresh.Add id |> ignore
                                 go rest)
                        | None ->
                            let r =
                                match s with
                                | TStmtLet b -> reads b.Value
                                | TStmtExpr x -> reads x
                                | TStmtAssign (l, rhs) -> readsTarget l |> Option.orElse (reads rhs)
                                | TStmtForIn _ -> (match unwritten () with [] -> None | (_, n) :: _ -> Some n)
                            match r with
                            | Some n -> Some n
                            | None -> go rest
                go stmts
            | _ -> reads body
    StackGuard.abstainWhenTooDeep run (fun () -> Some "a binding the body writes")
/// Duplication cap: a leaf, or one operator over leaves (`x - y` = 3 nodes).
/// SINGLE-use bindings inline unconditionally, so this governs only the duplicating case.
let private smallValueSize = 3

/// Per-binding DUPLICATION budget, in nodes added.
///
/// `smallValueSize` alone does NOT bound growth: a chain
///     let a = x - y   let b = a * a   let c = b * b   ...
/// has each VALUE at 3 nodes pre-substitution, yet each link doubles the
/// tree (N links -> 2^N nodes). What blows up is occurrence count `n` in
/// the EXPANDED body, so THAT's capped per binding (over-budget bindings kept as-is).
let private duplicationBudget = 256

/// Reduce one `let name = value; body`: the binding-free body when safe,
/// else the rebuilt binding (see the no-regression invariant above).
let private reduceLet (name: string) (vid: IRId) (value: TypedExpr) (body: TypedExpr) : TypedExpr =
    // A let's type is its body's type, so the body node carries the right
    // Type/Span for the rebuilt node.
    let keep () = { body with Kind = TExprLet (name, vid, value, body) }
    if not (isRewritable value) then keep ()
    else
        let n = countVar vid body
        // Substitution replaces `n` one-node var references with the value, so
        // it adds exactly n * (size - 1) nodes.
        let inlineOk =
            n = 1                                    // no duplication at all
            || (exprSize value <= smallValueSize
                && n * (exprSize value - 1) <= duplicationBudget)
        if n = 0 then body            // dead binding: the value is unreachable
        elif inlineOk then
            match substVar vid value body with
            | Some flat -> flat
            | None -> keep ()
        else keep ()

/// Reduce a brace block. Statement guard is POSITIVE -- every statement
/// must be a plain, non-destructuring `let`, excluding TStmtAssign/
/// TStmtForIn/TStmtExpr, DSConsRest (pack-fold), and mutual-group PostChecks.
///
/// NOT guarded on `IsMutable`: `assignOfBindingMut` maps ordinary `let` to
/// `Assignable` (only `static`/`let const` is ReadOnly), so gating on it
/// would no-op this pass. The real guard is structural: no assignment/loop
/// or VALUE-embedded assignment can pass (kept as unrewritable).
let private reduceBlock (orig: TypedExpr) (stmts: TypedStmt list) (final: TypedExpr option) : TypedExpr =
    match stmts, final with
    | [], Some inner -> inner
    | _, None -> orig     // a statement-only block computes nothing to judge
    | _, Some fin ->
        let simpleLet (s: TypedStmt) =
            match s with
            | TStmtLet b when List.isEmpty b.SubBindings
                              && List.isEmpty b.PostChecks
                              && b.Destructure = DSPositional -> Some b
            | _ -> None
        let bs = stmts |> List.map simpleLet
        if bs |> List.forall Option.isSome then
            List.foldBack
                (fun (b: TypedBinding) acc -> reduceLet b.Name b.VarId b.Value acc)
                (bs |> List.map Option.get)
                fin
        else orig

/// A `match` as the `if` chain of its arms (the claim provers only,
/// `claimForm`): each arm's TEST is the conjunction of its pattern's tests on
/// the scrutinee -- a literal is `scrut == lit` (`true` / `false` the
/// scrutinee or its negation), a tuple pattern over a tuple scrutinee tests
/// each component -- then its pattern guards and its arm guard, its binders
/// replaced by the scrutinee (or the component) they bind. The last arm must
/// test nothing, or be the Bool literal an earlier untested-guard arm
/// leaves (`| true -> .. | false -> ..`). A scrutinee that writes is not
/// duplicated. None for any other match (deep review 2: symmetry/034, and the
/// owner's decision 2 for literal patterns).
///
/// A SUM TYPE's constructor pattern tests the value's tag and binds its
/// payload. The typed tree has no node for either, so they are written as
/// reads of two fields no program can name (`__tag`, `__payload:Circle`),
/// which the provers compare by name. The last arm of a match that names
/// every constructor tests nothing (`tagsOf` gives a constructor's siblings).
let private matchAsIf (tagsOf: string -> string list) (e: TypedExpr) (scrut: TypedExpr) (cases: TypedMatchCase list) : TypedExpr option =
    let boolT : IRType = IRTScalar ETBool
    let eqLit (s: TypedExpr) (lit: Literal) : TypedExpr =
        match lit with
        | LitBool true -> s
        | LitBool false -> { s with Kind = TExprUnaryOp (OpNot, s); Type = boolT }
        | _ -> { s with Kind = TExprBinOp (Elementwise, OpEq, s, { s with Kind = TExprLit lit }); Type = boolT }
    // (binder substitutions, tests, guards) of one pattern against `s`.
    let rec armOf (p: TypedPattern) (s: TypedExpr) : ((IRId * TypedExpr) list * TypedExpr list * TypedExpr list) option =
        match p.Kind with
        | TPatWild -> Some ([], [], [])
        | TPatVar (_, id) -> Some ([ (id, s) ], [], [])
        | TPatLit ((LitInt _ | LitFloat _ | LitBool _) as lit) -> Some ([], [ eqLit s lit ], [])
        | TPatTuple ps ->
            (match s.Kind with
             | TExprTuple es when es.Length = ps.Length ->
                 let parts = List.map2 armOf ps es
                 if parts |> List.forall Option.isSome then
                     let parts = parts |> List.map Option.get
                     Some (parts |> List.collect (fun (b, _, _) -> b),
                           parts |> List.collect (fun (_, t, _) -> t),
                           parts |> List.collect (fun (_, _, g) -> g))
                 else None
             | _ -> None)
        | TPatGuarded (inner, g) -> armOf inner s |> Option.map (fun (b, ts, gs) -> (b, ts, gs @ [ g ]))
        | TPatVariant (tag, payload, _) ->
            let tagOf = { s with Kind = TExprField (s, "__tag", -1); Type = IRTScalar ETString }
            let test = { s with Kind = TExprBinOp (Elementwise, OpEq, tagOf, { tagOf with Kind = TExprLit (LitString tag) }); Type = boolT }
            (match payload with
             | None -> Some ([], [ test ], [])
             | Some q ->
                 armOf q { s with Kind = TExprField (s, "__payload:" + tag, -1); Type = q.Type }
                 |> Option.map (fun (b, ts, gs) -> (b, test :: ts, gs)))
        | _ -> None
    // The constructor an arm tests, when that is all it tests.
    let onlyTag (tests: TypedExpr list, test: TypedExpr option) =
        match tests, test with
        | [ t ], Some g when obj.ReferenceEquals (t, g) ->
            (match t.Kind with
             | TExprBinOp (_, OpEq, { Kind = TExprField (_, "__tag", _) }, { Kind = TExprLit (LitString tag) }) -> Some tag
             | _ -> None)
        | _ -> None
    let conj (cs: TypedExpr list) : TypedExpr option =
        match cs with
        | [] -> None
        | c :: rest -> Some (rest |> List.fold (fun acc x -> { acc with Kind = TExprBinOp (Elementwise, OpAnd, acc, x); Type = boolT }) c)
    let substAll (subs: (IRId * TypedExpr) list) (x: TypedExpr) =
        subs |> List.fold (fun acc (id, v) -> acc |> Option.bind (substVar id v)) (Some x)
    let arms =
        cases |> List.map (fun c ->
            armOf c.Pattern scrut |> Option.bind (fun (subs, tests, gs) ->
                let guards = gs @ Option.toList c.Guard
                let gsSub = guards |> List.map (substAll subs)
                match substAll subs c.Body with
                | Some body when gsSub |> List.forall Option.isSome ->
                    Some (tests, conj (tests @ (gsSub |> List.map Option.get)), body)
                | _ -> None))
    // The chain tests each scrutinee member where an arm reads it, and drops
    // a member no arm tests: a scrutinee that writes is neither duplicated
    // nor dropped (the match is left as it is).
    let tested = (match scrut.Kind with TExprTuple es -> es | _ -> [ scrut ])
    if List.isEmpty arms || arms |> List.exists Option.isNone then None
    elif tested |> List.exists (fun s -> exprMayWrite s || not (isRewritable s)) then None
    else
        match List.rev (arms |> List.map Option.get) with
        | (_, None, last) :: earlier when earlier |> List.forall (fun (_, g, _) -> g.IsSome) ->
            Some (earlier |> List.fold (fun acc (_, g, body) -> { e with Kind = TExprIf (g.Value, body, acc) }) last)
        // `| true -> a | false -> b` (either order): the last literal is what
        // an earlier unguarded arm on the other literal leaves.
        | ([ lastTest ], Some g, last) :: earlier
            when obj.ReferenceEquals (lastTest, g)
                 && earlier |> List.forall (fun (_, g, _) -> g.IsSome)
                 && earlier |> List.exists (fun (ts, g, _) ->
                        match ts, g with
                        | [ t ], Some g' when obj.ReferenceEquals (t, g') ->
                            (match t.Kind, lastTest.Kind with
                             | TExprUnaryOp (OpNot, a), _ -> obj.ReferenceEquals (a, scrut) && obj.ReferenceEquals (lastTest, scrut)
                             | _, TExprUnaryOp (OpNot, b) -> obj.ReferenceEquals (b, scrut) && obj.ReferenceEquals (t, scrut)
                             | _ -> false)
                        | _ -> false) ->
            Some (earlier |> List.fold (fun acc (_, g, body) -> { e with Kind = TExprIf (g.Value, body, acc) }) last)
        // Every constructor named, each by an unguarded arm: the last needs no test.
        | (lastTests, (Some _ as lastG), last) :: earlier
            when (match onlyTag (lastTests, lastG) with
                  | Some tag ->
                      let named = tag :: (earlier |> List.choose (fun (ts, g, _) -> onlyTag (ts, g)))
                      (match tagsOf tag with
                       | [] -> false
                       | all -> all |> List.forall (fun x -> List.contains x named))
                  | None -> false)
                 && earlier |> List.forall (fun (_, g, _) -> g.IsSome) ->
            Some (earlier |> List.fold (fun acc (_, g, body) -> { e with Kind = TExprIf (g.Value, body, acc) }) last)
        | _ -> None

/// Normalize binding forms so every walker below sees a binding-free tree
/// wherever possible (post-order: children first, then the node). Node
/// kinds outside the rewritable world are UNCHANGED/UNRECURSED -- flattening
/// inside a lambda body or apply-info record buys nothing and would need `Captures`/`ArrayTypes` support.
///
/// `matchIf` (the claim provers only, `claimForm`): an irrefutable guarded
/// `match` becomes its `if` chain (`matchAsIf`). The provers read `if`; the
/// deductions that fuel suggestions keep the match (they pass None).
let rec private flattenWith (matchIf: (string -> string list) option) (e: TypedExpr) : TypedExpr =
    StackGuard.check "type checking" e.Span
    let f = flattenWith matchIf
    let fs = List.map f
    let k kind = { e with Kind = kind }
    let rebuilt =
        match e.Kind with
        | TExprBinOp (m, op, l, r) -> k (TExprBinOp (m, op, f l, f r))
        | TExprUnaryOp (op, i) -> k (TExprUnaryOp (op, f i))
        | TExprExtents a -> k (TExprExtents (f a))
        | TExprArrayNegate a -> k (TExprArrayNegate (f a))
        | TExprArrayConjugate a -> k (TExprArrayConjugate (f a))
        | TExprField (o, fl, i) -> k (TExprField (f o, fl, i))
        | TExprConstraintCheck (c, code, msg) -> k (TExprConstraintCheck (f c, code, msg))
        | TExprBreakIf c -> k (TExprBreakIf (f c))
        | TExprApp (fn, args) -> k (TExprApp (f fn, fs args))
        | TExprTupleIndex (t, i) -> k (TExprTupleIndex (f t, f i))
        | TExprIndex (a, idxs, ident) -> k (TExprIndex (f a, fs idxs, ident))
        | TExprTuple es -> k (TExprTuple (fs es))
        | TExprSequence es -> k (TExprSequence (fs es))
        | TExprStack es -> k (TExprStack (fs es))
        | TExprZip es -> k (TExprZip (fs es))
        | TExprProdSum es -> k (TExprProdSum (fs es))
        | TExprArrayLit (es, aty) -> k (TExprArrayLit (fs es, aty))
        | TExprComplexLit (re, im) -> k (TExprComplexLit (f re, f im))
        | TExprFma (a, b, c) -> k (TExprFma (f a, f b, f c))
        | TExprIf (c, t, el) -> k (TExprIf (f c, f t, f el))
        | TExprReduce (a, kern, i) -> k (TExprReduce (f a, f kern, Option.map f i))
        | TExprLet (n, vid, value, body) -> k (TExprLet (n, vid, f value, f body))
        | TExprMatch (scrut, cases) ->
            k (TExprMatch (f scrut,
                           cases |> List.map (fun c ->
                               { c with Body = f c.Body; Guard = Option.map f c.Guard })))
        | TExprBlock (stmts, final) ->
            let fStmt (s: TypedStmt) =
                match s with
                | TStmtLet b -> TStmtLet { b with Value = f b.Value }
                | TStmtExpr x -> TStmtExpr (f x)
                | other -> other
            k (TExprBlock (stmts |> List.map fStmt, Option.map f final))
        | _ -> e
    match rebuilt.Kind with
    | TExprBlock (stmts, final) -> reduceBlock rebuilt stmts final
    | TExprLet (n, vid, value, body) -> reduceLet n vid value body
    | TExprMatch (scrut, cases) when matchIf.IsSome -> defaultArg (matchAsIf matchIf.Value rebuilt scrut cases) rebuilt
    | _ -> rebuilt

let private flattenBindings (e: TypedExpr) : TypedExpr = flattenWith None e

/// The binding forms are flattened only in a body that does not write: a
/// substituted `let` would move a read across a write (or duplicate one).
let private flattenPure (e: TypedExpr) : TypedExpr =
    if exprMayWrite e then e else flattenBindings e

/// `a(3)` as a write's target: the array's binder and the literal subscript.
[<return: Struct>]
let private (|CellOf|_|) (l: TypedExpr) : struct (IRId * int64) voption =
    match l.Kind with
    | TExprIndex ({ Kind = TExprVar (_, id, _) }, [ { Kind = TExprLit (LitInt k) } ], _)
    | TExprApp ({ Kind = TExprVar (_, id, _) }, [ { Kind = TExprLit (LitInt k) } ]) -> ValueSome (struct (id, k))
    | _ -> ValueNone

/// READ AFTER WRITE, for the provers (deep review 2, decision 2): a body
/// that is one block of plain `let`s and whole-variable assignments,
/// followed in order -- each name's current value is an expression over
/// the values the body started from, a captured `let mut` read before any
/// write being its initial value, the one state both orders of the claim
/// start from -- becomes its final value with every read replaced by the
/// value current at that point (`{ G = G + 1; a + b + G }` is `a + b + (G +
/// 1)`). Only call-free statements: a call, a lambda or a loop could read a
/// written name somewhere this substitution does not see. Anything else is
/// left as it is (the provers then abstain; the evaluator follows the writes).
///
/// A SCRATCH ARRAY (`scratchArraysOf`: made by the body, with no second name)
/// written at literal subscripts has a current value too: its literal with
/// those cells replaced.
let private writesAsValues (body: TypedExpr) : TypedExpr =
    let scratch = StackGuard.abstainWhenTooDeep (fun () -> scratchArraysOf body) (fun () -> Set.empty)
    let rec peel (x: TypedExpr) =
        match x.Kind with
        | TExprBlock ([], Some y) -> peel y
        | _ -> x
    // TAILCALLS-OFF: recurses over one statement's expression; StackGuard line.
    let rec callFree (e: TypedExpr) =
        StackGuard.check "type checking" e.Span
        match e.Kind with
        // A read of a scratch array is no call.
        | TExprApp ({ Kind = TExprVar (_, id, _) }, args) when scratch.Contains id -> List.forall callFree args
        | TExprApp _ | TExprLambda _ | TExprApply _ | TExprAssign _ | TExprMatch _ -> false
        | TExprBlock (ss, _) when ss |> List.exists (function TStmtLet _ -> false | _ -> true) -> false
        | _ ->
            match claimChildren e with
            | Some cs -> List.forall callFree cs
            | None -> false
    match (peel body).Kind with
    | TExprBlock (stmts, Some final) when stmts |> List.exists (function TStmtAssign _ | TStmtExpr { Kind = TExprAssign _ } -> true | _ -> false) ->
        // Simultaneous substitution: every bound or written name is first
        // replaced by a placeholder no binder holds, then each placeholder by
        // the name's current value (which reads only starting values).
        let placeholder (k: int) = System.Int32.MinValue + 4096 + k
        let subst (cur: (IRId * TypedExpr) list) (e: TypedExpr) : TypedExpr option =
            let step1 =
                cur |> List.indexed |> List.fold (fun acc (k, (id, v)) ->
                    acc |> Option.bind (substVar id { v with Kind = TExprVar ("__ssa", placeholder k, None) })) (Some e)
            cur |> List.indexed |> List.fold (fun acc (k, (_, v)) -> acc |> Option.bind (substVar (placeholder k) v)) step1
        let set (id: IRId) (v: TypedExpr) (cur: (IRId * TypedExpr) list) =
            if cur |> List.exists (fun (i, _) -> i = id) then cur |> List.map (fun (i, w) -> if i = id then (i, v) else (i, w))
            else cur @ [ (id, v) ]
        let rec go (cur: (IRId * TypedExpr) list) (ss: TypedStmt list) : TypedExpr option =
            match ss with
            | [] -> if callFree final then subst cur final else None
            | TStmtLet b :: rest when b.Destructure = DSPositional && List.isEmpty b.SubBindings && List.isEmpty b.PostChecks && callFree b.Value ->
                subst cur b.Value |> Option.bind (fun v -> go (set b.VarId v cur) rest)
            | (TStmtAssign ({ Kind = TExprVar (_, id, _) }, rhs) | TStmtExpr { Kind = TExprAssign ({ Kind = TExprVar (_, id, _) }, rhs) }) :: rest
                when callFree rhs ->
                subst cur rhs |> Option.bind (fun v -> go (set id v cur) rest)
            | (TStmtAssign (CellOf (struct (id, k)), rhs) | TStmtExpr { Kind = TExprAssign (CellOf (struct (id, k)), rhs) }) :: rest
                when scratch.Contains id && callFree rhs ->
                (match cur |> List.tryFind (fun (i, _) -> i = id) with
                 | Some (_, ({ Kind = TExprArrayLit (es, aty) } as now)) when k >= 0L && k < int64 es.Length ->
                     subst cur rhs |> Option.bind (fun v ->
                         go (set id { now with Kind = TExprArrayLit (es |> List.mapi (fun i x -> if int64 i = k then v else x), aty) } cur) rest)
                 | _ -> None)
            | _ -> None
        defaultArg (go [] stmts) body
    | _ -> body

/// THE FORM THE CLAIM PROVERS READ (`provePair`): straight-line writes
/// followed (`writesAsValues`), bindings flattened and a `match` as its `if`
/// chain (`matchAsIf`). A body too deep is itself.
let claimFormWith (tagsOf: string -> string list) (body: TypedExpr) : TypedExpr =
    StackGuard.abstainWhenTooDeep (fun () -> flattenWith (Some tagsOf) (writesAsValues (foldNests body))) (fun () -> body)
let claimForm (body: TypedExpr) : TypedExpr = claimFormWith (fun _ -> []) body

/// Is the body a POLYNOMIAL in what it reads: literals, variables, `+ - *`,
/// negation, conj / real / imag and a small literal power -- no division, no
/// intrinsic, no call, no read? Such a body is finite at every finite input,
/// which is what lets a proved sign law f(y, x) = -f(x, y) decide the
/// diagonal: at x = y the value equals its own negation, so it is zero.
/// (A division is where that fails: `1.0 / (x - y)` is not finite there.)
let isDivisionFreePolynomial (body: TypedExpr) : bool =
    let rec go (e: TypedExpr) : bool =
        StackGuard.check "type checking" e.Span
        match e.Kind with
        | TExprLit _ | TExprVar _ -> true
        | TExprComplexLit (re, im) -> go re && go im
        | TExprBinOp (_, (OpAdd | OpSub | OpMul), l, r) -> go l && go r
        | TExprBinOp (_, OpCaret, l, { Kind = TExprLit (LitInt n) }) -> n >= 0L && n <= 8L && go l
        // A division by a non-zero float constant is a multiplication.
        | TExprBinOp (_, OpDiv, l, { Kind = TExprLit (LitFloat c) }) -> c <> 0.0 && go l
        | TExprUnaryOp ((OpNeg | OpConj | OpReal | OpImag), x) -> go x
        | TExprArrayNegate x | TExprArrayConjugate x | TExprCompute x | TExprPure x | TExprBlock ([], Some x) -> go x
        | TExprLet (_, _, v, b) -> go v && go b
        | _ -> false
    StackGuard.abstainWhenTooDeep (fun () -> go (flattenBindings body)) (fun () -> false)

// Sign-linearity summaries (the interprocedural half of table 2)

/// Table 2', the SIGN chain rule through a binary op: how `l op r` behaves
/// when the tracked parameter is negated, given how each operand behaves.
let private combineSign (op: BinOp) (a: SignParity) (b: SignParity) : SignParity =
    match op with
    | OpMul | OpDiv ->
        // Multiplicative in EACH operand: (-l)*r=-(l*r), l/(-r)=-(l/r), and
        // (-l)/(-r)=l/r (two flips cancel, as PNeg*PNeg=PInv does for swap).
        (match a, b with
         | SEven, SEven -> SEven
         | SOdd, SEven | SEven, SOdd -> SOdd
         | SOdd, SOdd -> SEven
         | _ -> SUnknown)
    | OpAdd | OpSub ->
        // Jointly linear: (-l) +/- (-r) = -(l +/- r), unchanged when both are;
        // a MIXED pair (`-l + r`) is neither, so unknown.
        (match a, b with
         | SEven, SEven -> SEven
         | SOdd, SOdd -> SOdd
         | _ -> SUnknown)
    | _ ->
        // Comparisons, logicals, `%`, `^`: a flipped operand changes the
        // node's VALUE (`x > 0` vs `-x > 0`) -- a boolean isn't "the negation
        // of" another boolean, so only joint evenness composes.
        (match a, b with
         | SEven, SEven -> SEven
         | _ -> SUnknown)

/// Sign-parity of one subtree under negating parameter `p`. `resolver`
/// supplies a summarized callee's sign parities in decl order (None = not
/// summarized), keyed by BINDER ID, not surface name (shadowing-safe).
let rec private signParityOf (resolver: IRId -> SignParity list option)
                             (p: IRId) (e: TypedExpr) : SignParity =
    StackGuard.check "type checking" e.Span
    let sp = signParityOf resolver p
    match e.Kind with
    // Base case (literals, sections, other parameters, captures): a subtree
    // never mentioning p evaluates unchanged (even). `usesVar` is
    // conservative-TRUE and nothing here descends into a binding form, so a
    // var reached is p, a parameter, or a capture -- never a local.
    | _ when not (usesVar p e) -> SEven
    | TExprVar (_, id, _) ->
        // The guard above already claimed every var that is not p.
        if id = p then SOdd else SEven
    | TExprBinOp (_, op, l, r) -> combineSign op (sp l) (sp r)
    | TExprUnaryOp (op, inner) ->
        (match op, sp inner with
         | _, SEven -> SEven          // unchanged input, unchanged result, any op
         | (OpNeg | OpReal | OpImag | OpConj), SOdd -> SOdd
         // R-linear ops commute with sign: -(-x), Re(-z)=-Re(z), conj(-z)=
         // -conj(z) (`!` yields bool; `arg`/OpMath intrinsics aren't sign-linear).
         | _ -> SUnknown)
    | TExprArrayNegate a ->
        // Whole-array negation is the array-level OpNeg: sign passes through.
        (match sp a with SOdd -> SOdd | SEven -> SEven | SUnknown -> SUnknown)
    | TExprArrayConjugate a ->
        // Conjugation is R-linear elementwise: conj(-A) = -conj(A).
        (match sp a with SOdd -> SOdd | SEven -> SEven | SUnknown -> SUnknown)
    | TExprApp (f, args) ->
        // THE chain rule: negating p flips argument i iff it's SOdd in p
        // AND the callee is SOdd in position i (SEven absorbs it); result
        // flips by (-1)^k, k = count of such flips (legitimate since each
        // summary is universally quantified: f(-x1,-x2)=s1*f(x1,-x2)=
        // s1*s2*f(x1,x2)). SUnknown, an unsummarized callee, or a partial application: no claim.
        if sp f <> SEven then SUnknown   // p itself in callee position
        else
            let argPs = args |> List.map sp
            if argPs |> List.forall ((=) SEven) then SEven
            // Every argument unchanged, so the call is unchanged -- no
            // summary needed (parityOf's all-invariant App rule agrees).
            else
                match f.Kind with
                | TExprVar (_, fid, _) ->
                    (match resolver fid with
                     | Some summary when summary.Length = args.Length ->
                         let rec walk ps ss flips =
                             match ps, ss with
                             | [], _ -> if flips % 2 = 1 then SOdd else SEven
                             | SEven :: pr, _ :: sr -> walk pr sr flips
                             | SOdd :: pr, SOdd :: sr -> walk pr sr (flips + 1)
                             | SOdd :: pr, SEven :: sr -> walk pr sr flips
                             | _ -> SUnknown   // SUnknown on either side
                         walk argPs summary 0
                     | _ -> SUnknown)
                | _ -> SUnknown
    | TExprReduce (arr, kernel, init) ->
        let kernelEven = sp kernel = SEven
        let initEven = match init with Some i -> sp i = SEven | None -> true
        (match sp arr with
         | SEven when kernelEven && initEven -> SEven
         | SOdd when init.IsNone
                     && (match kernel.Kind with TExprSection OpAdd -> true | _ -> false) ->
             SOdd   // Sum(-x) = -Sum(x)
         // reduce(_, (*)) scales by (-1)^extent (unknowable); a SEEDED
         // fold's UNnegated accumulator, and min/max/user combinators, get no law.
         | _ -> SUnknown)
    | TExprExtents a ->
        // extents(-x) = extents(x): negation doesn't change shape, so an ODD
        // child yields EVEN extents -- what makes
        // `mymean(row) = reduce(row, (+)) / extents(row)` odd overall
        // (odd/even = odd). A value-DEPENDENT shape (mask/filter) stays unknown.
        (match sp a with SOdd | SEven -> SEven | SUnknown -> SUnknown)
    | TExprIndex (arr, idxs, _) ->
        // Indexing is linear in the array -- (-A)(i)=-(A(i)) -- but only at
        // the SAME cell, so every index must be even before parity passes through.
        if idxs |> List.forall (fun i -> sp i = SEven) then sp arr else SUnknown
    | TExprIf (c, t, f) ->
        // The condition must be unchanged (else it could select a
        // different branch); with it fixed, matching branches propagate, including SOdd/SOdd.
        if sp c <> SEven then SUnknown
        else
            (match sp t, sp f with
             | SEven, SEven -> SEven
             | SOdd, SOdd -> SOdd
             | _ -> SUnknown)
    | TExprMatch (scrut, cases) when not (List.isEmpty cases) ->
        // The sign twin of parityOf's match rule: an EVEN scrutinee selects
        // the same arm when p is negated, so binders are even and arms compose like `if` branches.
        let guards =
            cases |> List.collect (fun c ->
                (match c.Guard with Some g -> [g] | None -> [])
                @ patGuardExprs c.Pattern)
        if sp scrut <> SEven then SUnknown
        elif guards |> List.exists (fun g -> sp g <> SEven) then SUnknown
        else
            let bodies = cases |> List.map (fun c -> sp c.Body)
            if bodies |> List.forall ((=) SEven) then SEven
            elif bodies |> List.forall ((=) SOdd) then SOdd
            else SUnknown
    | TExprTuple es ->
        // Aggregates have no negation as a value operation, so only
        // invariance composes.
        if es |> List.forall (fun x -> sp x = SEven) then SEven else SUnknown
    | TExprField (o, _, _) ->
        (match sp o with SEven -> SEven | _ -> SUnknown)   // same reasoning as tuples
    | _ -> SUnknown   // closed world: unlisted node kinds certify nothing

/// Per-parameter sign-linearity summary, one entry per parameter in decl
/// order. Consumed by `parityOf`'s call rule and nested calls' own
/// summaries -- a self- or forward-call resolves to None (SUnknown), so no fixpoint is needed.
let deduceSignParities (resolver: IRId -> SignParity list option)
                       (parms: TypedParam list) (body: TypedExpr) : SignParity list =
    // Binding forms are eliminated ONCE here, not per parameter or at the two producer call sites in TypeCheck.
    StackGuard.abstainWhenTooDeep
        (fun () ->
            let body = flattenBindings body
            parms |> List.map (fun p -> signParityOf resolver p.VarId body))
        (fun () -> parms |> List.map (fun _ -> SUnknown))

/// JOINT sign parity: how the body behaves when EVERY parameter in `ids` is
/// negated at once -- f(-x, -y) against f(x, y). This is the question a
/// CO-ITERATION (zip) over one antisymmetric record asks: all operands read
/// the SAME cell, so the mirror involution flips them together, and the
/// per-parameter summaries answer the wrong question (`x * y` is odd in x
/// alone and in y alone, yet jointly EVEN -- the G16 silent wrong value;
/// `x + y` is neither alone, yet jointly ODD). Computed by renaming every
/// tracked parameter to the first one (capture-free `substVar`, binder ids
/// being globally unique) and asking the one-parameter rule, which is exact
/// because the walker only ever compares a variable's id against the tracked
/// id. A body substVar cannot rebuild answers SUnknown (no claim). Empty
/// `ids` answers SEven (nothing flips).
let private deduceJointSignParityUnguarded (resolver: IRId -> SignParity list option)
                                           (parms: TypedParam list) : TypedExpr -> SignParity =
    fun body ->
        let body = flattenBindings body
        match parms with
        | [] -> SEven
        | [ p ] -> signParityOf resolver p.VarId body
        | p0 :: rest ->
            let repl = { body with Kind = TExprVar (p0.Name, p0.VarId, None); Type = p0.Type }
            let renamed =
                rest |> List.fold (fun acc (p: TypedParam) ->
                    acc |> Option.bind (fun b ->
                        if not (usesVar p.VarId b) then Some b
                        else substVar p.VarId repl b)) (Some body)
            match renamed with
            | Some b -> signParityOf resolver p0.VarId b
            | None -> SUnknown

/// The joint sign parity (above); no claim (SUnknown) when the body is too deep to walk.
let deduceJointSignParity (resolver: IRId -> SignParity list option)
                          (parms: TypedParam list) : TypedExpr -> SignParity =
    let judge = deduceJointSignParityUnguarded resolver parms
    fun body -> StackGuard.abstainWhenTooDeep (fun () -> judge body) (fun () -> SUnknown)

// Conjugation-linearity (the Hermitian twin of the sign summaries)

/// Is this p-free subtree a REAL constant (one conjugation fixes)? Element
/// TYPE decides it, except buildApplyInfo's complex re-stamp upgrades real
/// literals to the body's complex type (so reading the stamp back would
/// reject `H <@> (v * 2.0)`); literals/field-exprs are judged syntactically, else fall back to the stamp.
let rec private isRealConstant (e: TypedExpr) : bool =
    match e.Kind with
    | TExprLit (LitInt _ | LitFloat _) -> true
    | TExprLit _ -> false
    | TExprUnaryOp (OpNeg, x) -> isRealConstant x
    | TExprBinOp (_, (OpAdd | OpSub | OpMul | OpDiv), l, r) ->
        isRealConstant l && isRealConstant r
    | _ ->
        match stripUnits e.Type with
        | IRTScalar (ETComplex64 | ETComplex128) -> false
        | IRTScalar _ -> true
        | _ -> false

/// Does a body COMMUTE WITH COMPLEX CONJUGATION in `p` -- f(conj z) =
/// conj(f z)? Hermitian twin of the sign law: each compact class recovers
/// its missing triangle via a mirror involution on the VALUE (negation for
/// AntisymIdx, conjugation for HermitianIdx, identity for SymIdx). A kernel
/// keeps its class iff it commutes with that involution: antisymmetric asks
/// `signParityOf ... = SOdd`, symmetric asks nothing, Hermitian asks this.
///
/// Conjugation is a FIELD AUTOMORPHISM fixing the reals, so the certificate
/// is syntactic (p, real constants, field ops, conjugation-commuting unary
/// ops = "real"; excluded: complex constants, `imag`/`arg`, `^`/OpMath). Unlisted: FALSE.
let rec private conjCommutesIn (p: IRId) (e: TypedExpr) : bool =
    StackGuard.check "type checking" e.Span
    let cc = conjCommutesIn p
    match e.Kind with
    // Base case: a p-free subtree is a constant of the map; conj(c)=c iff c is real.
    | _ when not (usesVar p e) -> isRealConstant e
    | TExprVar (_, id, _) -> id = p   // the identity map trivially commutes
    | TExprBinOp (_, (OpAdd | OpSub | OpMul | OpDiv), l, r) -> cc l && cc r
    // conj(-z)=-conj z; conj(conj z)=z; Re(conj z)=Re z is real, so conj
    // fixes it (`!` yields bool; rest are on the reject list above).
    | TExprUnaryOp ((OpNeg | OpConj | OpReal), inner) -> cc inner
    // An arm chosen independently of p is the same for z and conj z, so it carries its own law.
    | TExprIf (c, t, f) -> not (usesVar p c) && cc t && cc f
    | _ -> false

/// Per-parameter conjugation-linearity summary, in declaration order -- the
/// `deduceSignParities` shape for the Hermitian half. Intraprocedural: a
/// call certifies nothing (no summary side-channel), landing on FALSE.
let deduceConjCommutes (parms: TypedParam list) (body: TypedExpr) : bool list =
    StackGuard.abstainWhenTooDeep
        (fun () ->
            let body = flattenBindings body
            parms |> List.map (fun p -> conjCommutesIn p.VarId body))
        (fun () -> parms |> List.map (fun _ -> false))

/// Parity of one subtree under the swap (pi pj): a bare occurrence of
/// either swapped param with no enclosing mirror is PBottom. `resolver` is
/// the sign-summary lookup used by the call rule below.
let rec private parityOf (resolver: IRId -> SignParity list option)
                         (pi: IRId) (pj: IRId) (e: TypedExpr) : Parity =
    StackGuard.check "type checking" e.Span
    let allInv ps = if ps |> List.forall ((=) PInv) then PInv else PBottom
    let par = parityOf resolver pi pj
    match e.Kind with
    | TExprLit _ | TExprSection _ -> PInv
    | TExprVar (_, id, _) -> if id = pi || id = pj then PBottom else PInv
    | TExprBinOp (_, op, l, r) ->
        // The mirror rule answers only when the op HAS a swap class. A mirror
        // hit under a non-commuting op (`(x + y) / (y + x)`) certifies nothing
        // by itself, but the operands may each be invariant on their own --
        // so it must fall through to the chain rule, not stop at PBottom.
        // Answering PBottom here was sound but INCOMPLETE, and it let a wrong
        // `anticomm` pin on such a body through unrefuted
        // (proofs/BladeDeduceExact.v: shipped_rule_incomplete, parfix_exact).
        if mirrorEq pi pj l r && opSwapClass op <> PBottom && not (joinsText e) then opSwapClass op
        else
            // A SIGN law proved from the children outranks the conjugate
            // mirror below. The two can hold at once -- `x*y + conj(x)*conj(y)`
            // is z + conj z with each side invariant, so e[swap] = e AND
            // e[swap] = conj e, which only says the value is real -- and when
            // they do, the sign law is the one storage reads: comm (identity
            // mirror) is then exactly right, and PConj's refutation would be a
            // false positive. PNeg with PConj likewise means purely imaginary,
            // where anticomm is right. PConj only speaks when no sign law does.
            let combined = combineBinOp op (par l) (par r)
            if combined <> PBottom then combined
            // The PConj birth site: swap(l) = conj(r) makes swap(l op r) =
            // conj(r) op conj(l) = conj(r op l), which is conj(l op r) exactly
            // when the op commutes AND conj distributes over it -- OpAdd/OpMul
            // only (OpSub/OpDiv fail commutation; booleans absorb conj's law).
            elif (match op with OpAdd | OpMul -> true | _ -> false)
                 && conjMirrorEq pi pj l r then PConj
            else PBottom
    | TExprUnaryOp (op, inner) ->
        (match op, par inner with
         | _, PInv -> PInv
         // R-linear ops commute with sign (conj(-z) = -conj(z) included).
         | (OpNeg | OpReal | OpImag | OpConj), PNeg -> PNeg
         // `abs` is EVEN: abs of an antisymmetric argument is symmetric
         // (abs(y - x) = abs(x - y), exactly, in every lane).
         | OpMath "abs", PNeg -> PInv
         // The conjugate mirror composes: -conj(w) = conj(-w) and
         // conj(conj(w)) re-conjugates on both sides, so PConj survives...
         | (OpNeg | OpConj), PConj -> PConj
         // ...collapses to invariance under real(): real(conj w) = real(w)...
         | OpReal, PConj -> PInv
         // ...and to ANTIsymmetry under imag(): imag(conj w) = -imag(w).
         | OpImag, PConj -> PNeg
         | _ -> PBottom)
    | TExprApp (f, args) ->
        // Invariant when callee and every argument are invariant; else the
        // same chain rule as signParityOf's App arm: call = (-1)^k times
        // itself, k = count of PNeg args in SOdd callee positions. Makes
        // `mymean(x - y)` PNeg and `mymean(x-y) * mymean(x-y)` PInv via
        // combineBinOp's PNeg*PNeg (invisible to the mirror rule). PBottom
        // arg, unsummarized callee, SUnknown position, or arity mismatch: no claim.
        let fp = par f
        let argPs = args |> List.map par
        if fp = PInv && argPs |> List.forall ((=) PInv) then PInv
        elif fp <> PInv then PBottom
        else
            match f.Kind with
            | TExprVar (_, fid, _) ->
                (match resolver fid with
                 | Some summary when summary.Length = args.Length ->
                     let rec walk ps ss flips =
                         match ps, ss with
                         | [], _ -> if flips % 2 = 1 then PNeg else PInv
                         | PInv :: pr, _ :: sr -> walk pr sr flips
                         | PNeg :: pr, SOdd :: sr -> walk pr sr (flips + 1)
                         | PNeg :: pr, SEven :: sr -> walk pr sr flips
                         | _ -> PBottom   // PBottom argument or SUnknown position
                     walk argPs summary 0
                 | _ -> PBottom)
            | _ -> PBottom
    | TExprReduce (arr, kernel, init) ->
        // The kernel is part of the fold: one that reads the swapped pair
        // (`reduce(xs, lambda(a, b) -> a + b * y)`) folds another function
        // after the swap, unless its own body is invariant.
        let kernelInvariant =
            not (usesVar pi kernel || usesVar pj kernel)
            || (match kernel.Kind with
                | TExprLambda li -> par li.Body = PInv
                | _ -> false)
        (match par arr, init with
         | _ when not kernelInvariant -> PBottom
         | PInv, None -> PInv
         | PInv, Some i -> (match par i with PInv -> PInv | _ -> PBottom)
         | PNeg, None when (match kernel.Kind with TExprSection OpAdd -> true | _ -> false) ->
             PNeg   // Sum(-x) = -Sum(x); reduce(*) and seeded folds certify nothing
         | PConj, None when (match kernel.Kind with TExprSection OpAdd -> true | _ -> false) ->
             PConj   // Sum(conj x) = conj(Sum x) -- the Hermitian dot product's law
         | _ -> PBottom)
    | TExprExtents arr ->
        (match par arr with PInv -> PInv | _ -> PBottom)
    | TExprIndex (arr, idxs, _) ->
        allInv (par arr :: (idxs |> List.map par))
    | TExprTuple es -> allInv (es |> List.map par)
    | TExprIf (c, t, f) ->
        // The condition must be INVARIANT (else it could select a
        // different branch, and no law relates two different branches).
        // With it pinned, matching branches propagate, including PNeg/PNeg.
        if par c <> PInv then PBottom
        else
            (match par t, par f with
             | PInv, PInv -> PInv
             | PNeg, PNeg -> PNeg
             | PConj, PConj -> PConj
             | _ -> PBottom)
    | TExprMatch (scrut, cases) when not (List.isEmpty cases) ->
        // The multi-way TExprIf. Also why PATTERN-BOUND vars need no
        // substitution: an INVARIANT scrutinee decomposes to the same
        // sub-values under the swap, so binders are invariant too (matches
        // the TExprVar arm). Guards, including in-pattern ones, must be invariant, not merely agreeing.
        let guards =
            cases |> List.collect (fun c ->
                (match c.Guard with Some g -> [g] | None -> [])
                @ patGuardExprs c.Pattern)
        if par scrut <> PInv then PBottom
        elif guards |> List.exists (fun g -> par g <> PInv) then PBottom
        else
            let bodies = cases |> List.map (fun c -> par c.Body)
            if bodies |> List.forall ((=) PInv) then PInv
            elif bodies |> List.forall ((=) PNeg) then PNeg
            elif bodies |> List.forall ((=) PConj) then PConj
            else PBottom
    | TExprField (o, _, _) ->
        (match par o with PInv -> PInv | _ -> PBottom)
    | _ -> PBottom   // closed world: unlisted node kinds certify nothing

// THE RING NORMAL FORM -- a complete prover beside the parity tables.
//
// The tables are compositional node by node: a swap law is certified when
// each node's children carry laws its table combines, or when the node's two
// operands are each other's mirror image (`mirrorEq`). That is not complete
// for sums and products of more than two terms: `a * b + a + b` parses as
// `((a * b) + a) + b`, whose top-level operands `(a * b) + a` and `b` are not
// mirrors and whose left operand has no law of its own, so the tables answer
// PBottom although the body is plainly commutative (`a * a * b + b * b * a`
// is deduced only because its two halves happen to be mirrors). What is
// missing is associativity and commutativity of `+` and `*` -- and, past
// that, distributivity: `(a + b) * (a - b) + b * b` is `a * a`, which is
// symmetric in no pair, while `(a - b) * (a - b)` is.
//
// The complete method for the RING FRAGMENT is a normal form: expand
// body(x, y) and body(y, x) as polynomials with exact rational coefficients
// and compare. The fragment: literals, the parameters and every other free
// variable (captures and the other parameters as symbols), `+ - *` and
// negation, `^` with a small non-negative integer literal exponent, and,
// over co-iterated rows, `reduce(p, (+))` of a fragment body (the sum of the
// cellwise polynomial: equal cellwise normal forms sum to equal values).
// Within that fragment the test is complete: a body is symmetric (or
// antisymmetric) as a polynomial exactly when the two expansions agree (or
// sum to zero). Anything else becomes an UNINTERPRETED ATOM keyed by the
// normal forms of its arguments -- sound for any pure operation, since equal
// arguments give equal results: a call of a pure user function (inlined
// first, when the witness table has its body), a math intrinsic or a cast
// (`abs` is EVEN: its argument is taken up to sign, so `abs(a - b)` is
// symmetric; the odd intrinsics `sin`, `tan`, `tanh`, `asin`, `atan`, `sinh`
// carry the sign out), a division (a float `p / q` is `p * inv(q)`, an
// integer one an atom of both), `extents` of a swapped row (both rows have
// one length, the co-iteration rule), a positional read. A comparison, an
// `if`, a `match`, a block with statements or anything else outside the
// fragment answers "not proved" -- the conditional `if a < b then f(a, b)
// else f(b, a)` stays for the evaluator (CONSISTENT at best).
//
// Exactness: an identity of integer polynomials holds in wrapping Int64
// (Z / 2^64 is a ring), so an integer body is proved exactly. A float body
// is proved as real arithmetic: the two evaluation orders can round
// differently (`(x * y + x) + y` against `(y * x + y) + x`), within the
// rounding the fast default already licenses for every fold; the same
// is true of the mirror rule's own `x * y * z` proofs. A float atom is kept
// only for a CONTINUOUS operation (comparison-like discontinuities --
// `floor`, `ceil`, a float-to-integer cast -- are outside), so a rounding
// difference in an argument stays a rounding difference in the value.

/// An exact rational (BigInteger numerator / positive denominator, reduced).
type private Q = { Num: System.Numerics.BigInteger; Den: System.Numerics.BigInteger }

module private Rat =
    let make (n: System.Numerics.BigInteger) (d: System.Numerics.BigInteger) : Q =
        let g = System.Numerics.BigInteger.GreatestCommonDivisor(n, d)
        let g = if g.IsZero then System.Numerics.BigInteger.One else g
        let s = if d.Sign < 0 then System.Numerics.BigInteger.MinusOne else System.Numerics.BigInteger.One
        { Num = s * n / g; Den = s * d / g }
    let ofInt (i: int64) = make (System.Numerics.BigInteger i) System.Numerics.BigInteger.One
    let zero = ofInt 0L
    let one = ofInt 1L
    /// A finite double is a dyadic rational: exact.
    let ofFloat (f: float) : Q option =
        if not (System.Double.IsFinite f) then None
        else
            let bits = System.BitConverter.DoubleToInt64Bits f
            let neg = bits < 0L
            let exp = int ((bits >>> 52) &&& 0x7FFL)
            let mant = bits &&& 0xFFFFFFFFFFFFFL
            if exp = 0 && mant = 0L then Some zero
            else
                let m, e = if exp = 0 then mant, -1074 else (mant ||| (1L <<< 52)), exp - 1075
                let mb = System.Numerics.BigInteger m
                let mb = if neg then -mb else mb
                if e >= 0 then Some (make (mb * System.Numerics.BigInteger.Pow(2I, e)) System.Numerics.BigInteger.One)
                else Some (make mb (System.Numerics.BigInteger.Pow(2I, -e)))
    let add (a: Q) (b: Q) = make (a.Num * b.Den + b.Num * a.Den) (a.Den * b.Den)
    let mul (a: Q) (b: Q) = make (a.Num * b.Num) (a.Den * b.Den)
    let neg (a: Q) = { a with Num = -a.Num }
    let isZero (a: Q) = a.Num.IsZero
    let inv (a: Q) = make a.Den a.Num
    let compare (a: Q) (b: Q) = sign (a.Num * b.Den - b.Num * a.Den)
    let render (a: Q) = if a.Den.IsOne then a.Num.ToString() else a.Num.ToString() + "/" + a.Den.ToString()

/// A polynomial: monomial (sorted atom keys with multiplicity) -> coefficient.
type private Poly = Map<string list, Q>

module private Pn =
    let constQ (q: Q) : Poly = if Rat.isZero q then Map.empty else Map.ofList [ ([], q) ]
    let atom (key: string) : Poly = Map.ofList [ ([ key ], Rat.one) ]
    let add (a: Poly) (b: Poly) : Poly =
        b |> Map.fold (fun acc m c ->
            let c' = match Map.tryFind m acc with Some c0 -> Rat.add c0 c | None -> c
            if Rat.isZero c' then Map.remove m acc else Map.add m c' acc) a
    let neg (a: Poly) : Poly = a |> Map.map (fun _ c -> Rat.neg c)
    let mul (a: Poly) (b: Poly) : Poly =
        Seq.fold (fun acc (KeyValue (ma, ca)) ->
            Seq.fold (fun acc (KeyValue (mb, cb)) ->
                add acc (Map.ofList [ (List.sort (ma @ mb), Rat.mul ca cb) ])) acc b) Map.empty a
    let size (a: Poly) = a |> Seq.sumBy (fun (KeyValue (m, _)) -> 1 + m.Length)
    /// Canonical text: monomials in key order (Map order is canonical).
    let render (a: Poly) : string =
        if a.IsEmpty then "0"
        else
            a |> Seq.map (fun (KeyValue (m, c)) -> Rat.render c + "*" + String.concat "*" m)
            |> String.concat " + "
    /// The canonical sign class of `a`: (a', s) with a = s * a', a' the
    /// smaller rendering of a and -a. An even function f has f(a) = f(a'),
    /// an odd one f(a) = s * f(a').
    let canonicalSign (a: Poly) : Poly * bool =
        let ra = render a
        let rn = render (neg a)
        if System.String.CompareOrdinal(ra, rn) <= 0 then (a, false) else (neg a, true)
    /// A non-zero constant.
    let isConstant (a: Poly) = a.Count = 1 && (Seq.head a).Key.IsEmpty
    /// The term counts past which the operations below give up.
    let private cap = 512
    let private times (a: Poly) (b: Poly) : Poly option =
        if a.Count * b.Count > 20000 then None
        else
            let p = mul a b
            if p.Count > cap then None else Some p
    let private power (a: Poly) (n: int) : Poly option =
        List.replicate n a |> List.fold (fun acc x -> acc |> Option.bind (fun p -> times p x)) (Some (constQ Rat.one))
    let private countOf (k: string) (m: string list) = m |> List.filter ((=) k) |> List.length
    /// Each monomial of `a` that holds `n` factors `k` multiplied by `f n`
    /// with those factors removed.
    let private replaceAtom (k: string) (f: int -> Poly option) (a: Poly) : Poly option =
        a |> Map.fold (fun acc m c ->
            acc |> Option.bind (fun sum ->
                let n = countOf k m
                let rest = Map.ofList [ (List.filter ((<>) k) m, c) ]
                f n |> Option.bind (times rest) |> Option.bind (fun p ->
                    let s = add sum p
                    if s.Count > cap then None else Some s))) (Some Map.empty)
    /// `a` over one common denominator: (N, M) with a = N / M, where neither
    /// holds an `inv[q]` factor (`reg` gives the q of each). None past the caps.
    let rec clearDenominators (reg: System.Collections.Generic.Dictionary<string, Poly>) (a: Poly) : (Poly * Poly) option =
        let rec go (n: Poly) (m: Poly) (fuel: int) =
            match n |> Seq.tryPick (fun kv -> kv.Key |> List.tryFind (fun k -> k.StartsWith "inv[" && reg.ContainsKey k)) with
            | None -> Some (n, m)
            | Some _ when fuel = 0 -> None
            | Some k ->
                // 1 / q = mq / nq once q itself is cleared.
                match clearDenominators reg reg[k] with
                | Some (nq, mq) when not nq.IsEmpty ->
                    let top = n |> Seq.map (fun kv -> countOf k kv.Key) |> Seq.max
                    let cleared =
                        replaceAtom k (fun c ->
                            match power mq c, power nq (top - c) with
                            | Some x, Some y -> times x y
                            | _ -> None) n
                    (match cleared, power nq top |> Option.bind (times m) with
                     | Some n', Some m' -> go n' m' (fuel - 1)
                     | _ -> None)
                | _ -> None
        go a (constQ Rat.one) 12
    /// `sqrt(p) * sqrt(p)` as p and `|p| * |p|` as p * p, everywhere in `a`.
    let private squares (reg: System.Collections.Generic.Dictionary<string, Poly>) (a: Poly) : Poly =
        let rec go (a: Poly) (fuel: int) =
            let twice =
                if fuel = 0 then None
                else
                    a |> Seq.tryPick (fun kv ->
                        kv.Key |> List.tryFind (fun k -> (k.StartsWith "sqrt[" || k.StartsWith "abs[") && reg.ContainsKey k && countOf k kv.Key >= 2))
            match twice with
            | None -> a
            | Some k ->
                let square = if k.StartsWith "sqrt[" then Some reg[k] else times reg[k] reg[k]
                match square |> Option.bind (fun s -> replaceAtom k (fun c -> power s (c / 2) |> Option.bind (fun p -> if c % 2 = 1 then times p (atom k) else Some p)) a) with
                | Some a' -> go a' (fuel - 1)
                | None -> a
        go a 8
    /// Is `a` zero as a rational function (wherever its denominators are not)?
    let vanishes (reg: System.Collections.Generic.Dictionary<string, Poly>) (a: Poly) : bool =
        let a = squares reg a
        a.IsEmpty
        || (match clearDenominators reg a with
            | Some (n, _) -> (squares reg n).IsEmpty
            | None -> false)
    /// `d` rewritten by the equation `eq = 0`: an atom that `eq` holds once,
    /// alone, with coefficient 1 or -1, is replaced by what it equals (and
    /// |u| = |v| also replaces u * u by v * v). `d` itself when there is none.
    let modulo (reg: System.Collections.Generic.Dictionary<string, Poly>) (eq: Poly) (d: Poly) : Poly =
        let unit (c: Q) = c = Rat.one || c = Rat.neg Rat.one
        // An atom, up to sign (its square is what counts).
        let single (p: Poly) =
            match List.ofSeq p with
            | [ kv ] when unit kv.Value -> (match kv.Key with [ k ] -> Some k | _ -> None)
            | _ -> None
        let byAbs (d: Poly) =
            match List.ofSeq eq with
            | [ x; y ] when x.Value = Rat.neg y.Value && unit x.Value ->
                (match x.Key, y.Key with
                 | [ kx ], [ ky ] when kx.StartsWith "abs[" && ky.StartsWith "abs[" && reg.ContainsKey kx && reg.ContainsKey ky ->
                     let replace (u: Poly) (v: Poly) =
                         single u |> Option.bind (fun k ->
                             times v v |> Option.bind (fun s ->
                                 replaceAtom k (fun c -> power s (c / 2) |> Option.bind (fun p -> if c % 2 = 1 then times p (atom k) else Some p)) d))
                     replace reg[kx] reg[ky] |> Option.orElseWith (fun () -> replace reg[ky] reg[kx]) |> Option.defaultValue d
                 | _ -> d)
            | _ -> d
        let solvable =
            eq |> Seq.tryPick (fun kv ->
                match kv.Key with
                | [ k ] when unit kv.Value && (eq |> Seq.sumBy (fun o -> countOf k o.Key)) = 1 -> Some (k, kv.Value)
                | _ -> None)
        let d = byAbs d
        match solvable with
        | None -> d
        | Some (k, c) ->
            let rest = Map.remove [ k ] eq
            let value = if c = Rat.one then neg rest else rest
            replaceAtom k (power value) d |> Option.defaultValue d

/// The normal form of a body, or None outside the fragment (see above).
/// `ren0` renames variables (the swap: pi <-> pj), so one walk gives both
/// body(x, y) and body(y, x) with every node keeping its own type. `canon`
/// maps both members of the pair to one: inside `extents(..)` only the
/// SHAPE matters, and the two swapped rows have one shape.
/// THE CAP: a normal form of more than `ringTermCap` terms, or a product
/// whose operands' term counts multiply past `ringProductCap`, abstains (no
/// proof) -- `(a + b + c) ^ 8` inside a product would otherwise expand
/// without bound. Calls inline at most `ringInlineBudget` times per body.
let ringTermCap = 512
let ringProductCap = 20000
let ringInlineBudget = 64
/// Nodes one normal form may visit: substituting a kept binding shares the
/// value, so a chain of doubling lets is a DAG whose walk is exponential --
/// past this the normal form abstains (symmetry/035).
let ringVisitCap = 50000

/// The static extent of a rank-1 array type with one plain axis whose extent
/// is a literal (`Array<T like Idx<9>>` -> 9), else None.
let staticRank1Extent (resolve: IRType -> IRType) (t: IRType) : int64 option =
    match stripUnits (resolve t) with
    | ArrayElem at ->
        (match at.IndexTypes with
         | [ ix ] when ix.IxKind = IxKPlain && ix.Symmetry = SymNone && ix.Rank <= 1 ->
             (match ix.Extent with
              | IRLit (IRLitInt n) when n >= 0L -> Some n
              | _ -> None)
         | _ -> None)
    | _ -> None

/// Does the expression bind nothing (no lambda, `let`, match, loop or block
/// statement)? Only such a callee body is expanded in place by the case
/// split (`expandCallIn`): a copy of a body with binders inside another
/// copy would share binder ids.
let rec private binderFree (e: TypedExpr) : bool =
    StackGuard.check "type checking" e.Span
    match e.Kind with
    | TExprLambda _ | TExprLet _ | TExprMatch _ | TExprApply _ -> false
    | TExprBlock (stmts, _) when not stmts.IsEmpty -> false
    | _ ->
        match claimChildren e with
        | Some cs -> List.forall binderFree cs
        | None -> false

/// A call of a function `inlineFn` resolves, with a binder-free body, as that
/// body with the arguments substituted for the parameters simultaneously (so
/// an argument that reads a variable named like a parameter keeps its own).
let private expandCallIn (inlineFn: IRId -> (IRId list * TypedExpr) option) (e: TypedExpr) : TypedExpr option =
    match e.Kind with
    | TExprApp ({ Kind = TExprVar (_, fid, _) }, args) ->
        (match inlineFn fid with
         | Some (ps, fbody) when ps.Length = args.Length && binderFree fbody ->
             let ph (k: int) = System.Int32.MinValue + 12000 + k
             let step1 =
                 List.zip ps args |> List.indexed |> List.fold (fun acc (k, (p, a)) ->
                     acc |> Option.bind (substVar p { a with Kind = TExprVar ("__arg", ph k, None) })) (Some fbody)
             args |> List.indexed |> List.fold (fun acc (k, a) -> acc |> Option.bind (substVar (ph k) a)) step1
         | _ -> None)
    | _ -> None

/// What the provers are told about the program beside the body: the pure
/// functions they may read through (`InlineFn`), each captured array's
/// identity (`ArrayKey`), the type substitution, and the constructors of a
/// sum type given one of them (`TagsOf`; [] when unknown).
type private NfCtx =
    { InlineFn: IRId -> (IRId list * TypedExpr) option
      ArrayKey: string -> IRId -> IRId
      Resolve: IRType -> IRType
      TagsOf: string -> string list
      /// An `if` condition's truth, when the case split has decided it.
      Cond: TypedExpr -> bool option
      /// A variable the case split has pinned to a constant.
      Pin: IRId -> Q option
      /// Both members of the swapped pair to one: inside `extents(..)` only the
      /// SHAPE matters, and the two swapped rows have one shape.
      Canon: IRId -> IRId
      /// What an atom stands for, by key: the argument of a `sqrt`, `log`,
      /// `abs` or `inv` atom (filled as the normal forms are built).
      Reg: System.Collections.Generic.Dictionary<string, Poly>
      /// The swap law of a two-parameter CELL kernel with conditions in it,
      /// by the case split (None: not proved).
      CellLaw: IRId -> IRId -> TypedExpr -> Parity option }

/// The context of a plain reading: no case decided, nothing pinned.
let private nfPlain (inlineFn: IRId -> (IRId list * TypedExpr) option) (arrayKey: string -> IRId -> IRId)
                    (resolve: IRType -> IRType) (tagsOf: string -> string list) : NfCtx =
    { InlineFn = inlineFn; ArrayKey = arrayKey; Resolve = resolve; TagsOf = tagsOf
      Cond = (fun _ -> None); Pin = (fun _ -> None); Canon = id
      Reg = System.Collections.Generic.Dictionary<string, Poly>()
      CellLaw = (fun _ _ _ -> None) }

/// THE EXACT STRUCTURAL KEY of a pure expression: two expressions with one
/// key are the same computation on the same inputs, bit for bit. Variables
/// are named through `ren` (the input each reads on its side of the swap),
/// bound variables by depth, `let`s by their value; the operands of `+ * ==
/// !=` are sorted and `>` / `>=` written as `<` / `<=` -- only exchanges IEEE
/// arithmetic makes exactly. A call is a key only for a function known pure
/// (`InlineFn`). None for anything else.
let private exactKey (ctx: NfCtx) (ren: IRId -> IRId) (e0: TypedExpr) : string option =
    let opText (op: BinOp) =
        match op with
        | OpMath2 n -> n
        | _ ->
            let case, _ = Microsoft.FSharp.Reflection.FSharpValue.GetUnionFields(op, typeof<BinOp>)
            case.Name
    let unText (op: UnaryOp) =
        match op with
        | OpMath n | OpCast n -> n
        | _ ->
            let case, _ = Microsoft.FSharp.Reflection.FSharpValue.GetUnionFields(op, typeof<UnaryOp>)
            case.Name
    let inv = System.Globalization.CultureInfo.InvariantCulture
    let isArray (t: IRType) = match stripUnits (ctx.Resolve t) with ArrayElem _ -> true | _ -> false
    let isFunction (t: IRType) = match stripUnits (ctx.Resolve t) with FuncElem _ -> true | _ -> false
    let isText (t: IRType) = match stripUnits (ctx.Resolve t) with IRTScalar ETString -> true | _ -> false
    let mutable visits = 0
    // TAILCALLS-OFF: recurses over the expression; StackGuard line.
    let rec key (bound: Map<IRId, string>) (depth: int) (e: TypedExpr) : string option =
        StackGuard.check "type checking" e.Span
        visits <- visits + 1
        let k = key bound depth
        let all (es: TypedExpr list) =
            let ks = es |> List.map k
            if ks |> List.forall Option.isSome then Some (ks |> List.map Option.get |> String.concat ", ") else None
        let both (l: TypedExpr) (r: TypedExpr) = match k l, k r with Some a, Some b -> Some (a, b) | _ -> None
        let ordered (a: string) (b: string) = if System.String.CompareOrdinal(a, b) <= 0 then (a, b) else (b, a)
        if visits > ringVisitCap then None else
        match e.Kind with
        | TExprLit (LitInt v) -> Some ("i" + v.ToString(inv))
        | TExprLit (LitFloat f) -> Some ("f" + (litAtWidth (ctx.Resolve e.Type) f).ToString("R", inv))
        | TExprLit (LitBool b) -> Some (if b then "true" else "false")
        | TExprLit (LitString s) -> Some ("s\"" + s + "\"")
        | TExprZero -> Some "zero"
        | TExprVar (n, id, _) ->
            (match Map.tryFind id bound with
             | Some t -> Some t
             | None ->
                 // A function is nameable only when it is known pure.
                 if isFunction e.Type && (ctx.InlineFn id).IsNone then None
                 else Some $"v{ren (if isArray e.Type then ctx.ArrayKey n id else id)}")
        | TExprBlock ([], Some x) | TExprCompute x | TExprPure x -> k x
        | TExprLet (_, vid, v, b) -> k v |> Option.bind (fun t -> key (Map.add vid t bound) depth b)
        | TExprBlock (TStmtLet b :: rest, (Some _ as fin)) when b.Destructure = DSPositional && List.isEmpty b.SubBindings && List.isEmpty b.PostChecks ->
            k b.Value |> Option.bind (fun t -> key (Map.add b.VarId t bound) depth { e with Kind = TExprBlock (rest, fin) })
        | TExprBinOp (Elementwise, op, l, r) ->
            both l r |> Option.map (fun (a, b) ->
                match op with
                // Commutative in IEEE arithmetic too: the operands are sorted.
                | OpAdd | OpMul | OpEq | OpNeq | OpMinMax | OpMath2 "hypot" when not (op = OpAdd && isText e.Type) ->
                    let (p, q) = ordered a b
                    $"({p} {opText op} {q})"
                | OpGt -> $"({b} OpLt {a})"
                | OpGe -> $"({b} OpLe {a})"
                | _ -> $"({a} {opText op} {b})")
        | TExprUnaryOp (op, x) -> k x |> Option.map (fun a -> $"{unText op}({a})")
        | TExprArrayNegate x -> k x |> Option.map (fun a -> $"OpNeg({a})")
        | TExprArrayConjugate x -> k x |> Option.map (fun a -> $"OpConj({a})")
        | TExprExtents x -> k x |> Option.map (fun a -> $"extents({a})")
        | TExprIf (c, t, f) -> all [ c; t; f ] |> Option.map (fun s -> $"if({s})")
        | TExprTuple es -> all es |> Option.map (fun s -> $"tuple({s})")
        | TExprZip es -> all es |> Option.map (fun s -> $"zip({s})")
        | TExprArrayLit (es, _) -> all es |> Option.map (fun s -> $"array({s})")
        | TExprFma (a, b, c) -> all [ a; b; c ] |> Option.map (fun s -> $"fma({s})")
        | TExprComplexLit (a, b) -> all [ a; b ] |> Option.map (fun s -> $"complex({s})")
        | TExprTupleIndex (x, { Kind = TExprLit (LitInt n) }) -> k x |> Option.map (fun a -> $"{a}[{n}]")
        | TExprField (x, f, _) -> k x |> Option.map (fun a -> $"{a}.{f}")
        | TExprSection op -> Some $"section:{opText op}"
        | TExprLambda li when not (exprMayWrite li.Body) ->
            let bound' = li.Params |> List.indexed |> List.fold (fun m (i, p) -> Map.add p.VarId $"b{depth}_{i}" m) bound
            key bound' (depth + 1) li.Body |> Option.map (fun b -> "fn" + string li.Params.Length + "{" + b + "}")
        | TExprReduce (a, kern, init) ->
            (match all [ a; kern ], (match init with None -> Some "" | Some i -> k i) with
             | Some s, Some i ->
                 // A fold of one axis and a fold of every axis are two values.
                 let left = match stripUnits (ctx.Resolve e.Type) with ArrayElem at -> at.IndexTypes.Length | _ -> 0
                 Some $"fold{left}({s} | {i})"
             | _ -> None)
        | TExprSort (a, kern) -> all [ a; kern ] |> Option.map (fun s -> $"sort({s})")
        // A sum of products of two: the cell product commutes exactly.
        | TExprProdSum [ a; b ] ->
            both a b |> Option.map (fun (x, y) ->
                let (p, q) = ordered x y
                $"prodsum({p}, {q})")
        | TExprProdSum es -> all es |> Option.map (fun s -> $"prodsum({s})")
        | TExprRange ixs when literalRange ixs ->
            let one (ix: IRIndexType) =
                let n = match ix.Extent with IRLit (IRLitInt n) -> n | _ -> 0L
                let tag = defaultArg ix.Tag ""
                let plain = ix.IxKind = IxKPlain && ix.Symmetry = SymNone
                if plain then Some $"{tag}:{ix.Rank}:{n}" else None
            let ks = ixs |> List.map one
            if ks |> List.forall Option.isSome then Some ("range<" + (ks |> List.map Option.get |> String.concat ";") + ">") else None
        | TExprDotDot (lo, hi) -> both lo hi |> Option.map (fun (a, b) -> $"range({a}..{b})")
        | TExprApply info when not info.IsComposeApply ->
            let ranks = info.KernelInputRanks |> List.map string |> String.concat ","
            let way = if info.SharedIndexTypes.IsEmpty then "outer" else "zip"
            (match all info.Arrays, k info.Kernel with
             | Some ops, Some kern -> Some $"map({ops} | {kern} | {ranks} | {way})"
             | _ -> None)
        | TExprIndex (a, idxs, _) -> (match k a, all idxs with Some x, Some s -> Some $"{x}({s})" | _ -> None)
        | TExprApp ({ Kind = TExprLambda li }, args) when li.Params.Length = args.Length && not (exprMayWrite li.Body) ->
            let ks = args |> List.map k
            if ks |> List.forall Option.isSome then
                key (List.fold2 (fun m (p: TypedParam) t -> Map.add p.VarId (Option.get t) m) bound li.Params ks) depth li.Body
            else None
        // A call of a known pure function, a curried read of an array, or a
        // window's offset read.
        | TExprApp (({ Kind = TExprVar (_, id, _) } as f), args)
            when (ctx.InlineFn id).IsSome || isArray f.Type || (Map.containsKey id bound && not (isFunction f.Type)) ->
            // (A call is marked: its body, not read here, may tell +0 from -0.)
            let mark = if (ctx.InlineFn id).IsSome then "call:" else ""
            (match k f, all args with Some x, Some s -> Some $"{mark}{x}({s})" | _ -> None)
        | TExprMatch (scrut, cases) -> matchAsIf ctx.TagsOf e scrut cases |> Option.bind k
        | _ -> None
    StackGuard.abstainWhenTooDeep (fun () -> key Map.empty 0 e0) (fun () -> None)

/// The renamings of a loop's axes that only exchange axes with one range
/// (past three axes, only the identity): `order[axis]` is the axis's new name.
let private exchanges (doms: string list) : int list list =
    let n = doms.Length
    let same = List.init n id
    let rec perms (xs: int list) =
        match xs with
        | [] -> [ [] ]
        | _ -> xs |> List.collect (fun x -> perms (List.except [ x ] xs) |> List.map (fun r -> x :: r))
    if n > 3 then [ same ]
    else perms same |> List.filter (fun p -> List.forall2 (fun (a: int) (b: int) -> doms[a] = doms[b]) p same)

/// Does the node compute in an element `ok` accepts? Its resolved type answers;
/// where that is still open (a kernel's body before its operands decide its
/// parameters, a generic body) its operands do: nothing converts implicitly, so
/// one float operand makes the operation a float one (`(a * 0.5) / b`).
let rec private computesIn (ok: ElemType -> bool) (resolve: IRType -> IRType) (e: TypedExpr) : bool =
    StackGuard.check "type checking" e.Span
    let rec known (t: IRType) =
        match stripUnits (resolve t) with
        | IRTScalar et -> Some (ok et)
        | ArrayElem at -> known at.ElemType
        | IRTInfer _ -> None
        | _ -> Some false
    match known e.Type with
    | Some answer -> answer
    | None ->
        match e.Kind with
        | TExprLit (LitFloat _) -> ok ETFloat64
        | TExprBinOp (Elementwise, (OpAdd | OpSub | OpMul | OpDiv | OpMod), l, r) ->
            computesIn ok resolve l || computesIn ok resolve r
        | TExprBinOp (Elementwise, OpCaret, x, _) | TExprUnaryOp (OpNeg, x) | TExprArrayNegate x
        | TExprCompute x | TExprPure x | TExprBlock ([], Some x) -> computesIn ok resolve x
        | _ -> false

/// Floating-point arithmetic, complex included: such a division cannot fail.
let computesInFloats (resolve: IRType -> IRType) (e: TypedExpr) : bool =
    computesIn (function ETFloat32 | ETFloat64 | ETComplex64 | ETComplex128 -> true | _ -> false) resolve e

// TAILCALLS-OFF: `nfWith` recurses over the body (and every inlined callee
// body); it carries a StackGuard line, and `ringPairLaws` abstains (no proof)
// when the guard trips.
let private polyNormalFormWith (ctx: NfCtx) (ren0: IRId -> IRId) (body: TypedExpr) : Poly option =
    let inlineFn = ctx.InlineFn
    let arrayKey = ctx.ArrayKey
    let resolve = ctx.Resolve
    let canon = ctx.Canon
    let atomArg = ctx.Reg
    let maxSize = ringTermCap
    let mutable budget = ringInlineBudget
    let mutable visits = 0
    let isIntNode (e: TypedExpr) =
        match stripUnits (resolve e.Type) with
        | IRTScalar (ETInt32 | ETInt64) | IRTIdxTagged (IRTScalar (ETInt32 | ETInt64), _) -> true
        | ArrayElem at ->
            (match stripUnits at.ElemType with
             | IRTScalar (ETInt32 | ETInt64) -> true
             | _ -> false)
        | _ -> false
    let isFloatNode (e: TypedExpr) = computesIn (function ETFloat32 | ETFloat64 -> true | _ -> false) resolve e
    // A cast to a float, or a type-variable cast (`T(n)`, floating instances
    // only): a float whatever its node's type still is in a generic body.
    let isFloatCast (e: TypedExpr) =
        match e.Kind with
        | TExprUnaryOp (OpCast name, _) ->
            (match Blade.Types.castTargetOf name with
             | Some (ETFloat32 | ETFloat64) | None -> true
             | _ -> false)
        | _ -> false
    // The integer width of a node (32 or 64), or 0. A polynomial identity with
    // integer coefficients holds in Z / 2^32 as in Z / 2^64, so a body of ONE
    // width is exact either way; a body mixing the two (or casting between
    // them) is not modelled and abstains. Coefficients on the integer path are
    // integers: nothing below divides one (only a FLOAT division takes a
    // reciprocal).
    let intWidth (t: IRType) =
        let rec w (t: IRType) =
            match stripUnits (resolve t) with
            | IRTScalar ETInt32 | IRTIdxTagged (IRTScalar ETInt32, _) -> 32
            | IRTScalar ETInt64 | IRTIdxTagged (IRTScalar ETInt64, _) -> 64
            | ArrayElem at -> w at.ElemType
            | _ -> 0
        w t
    let mutable saw32 = false
    let mutable saw64 = false
    // A subscript, and the argument of a cast to a float, is an integer of its
    // own inside an atom: its width does not mix with the body's (mixing
    // within it still abstains).
    let enterApart () =
        let outer = (saw32, saw64)
        saw32 <- false
        saw64 <- false
        outer
    let leaveApart (outer32: bool, outer64: bool) =
        let mixed = saw32 && saw64
        saw32 <- outer32 || mixed
        saw64 <- outer64 || mixed
    // sqrt(p) * sqrt(p) is p and exp(log(p)) is p wherever they are defined (a
    // NaN is not a Blade value) -- what makes a hypot or a log-sum-exp fold
    // associative (`atomArg` holds each such atom's argument).
    let singleAtom (p: Poly) =
        if p.Count = 1 then
            let kv = Seq.head p
            match kv.Key with
            | [ k ] when kv.Value = Rat.one -> Some k
            | _ -> None
        else None
    // `key` of p's canonical sign class, negated back: an odd function of p.
    let signed (key: string -> string) (p: Poly) : Poly =
        let (c, flipped) = Pn.canonicalSign p
        let a = Pn.atom (key (Pn.render c))
        if flipped then Pn.neg a else a
    let rec peel (x: TypedExpr) =
        match x.Kind with
        | TExprCompute y | TExprPure y | TExprBlock ([], Some y) -> peel y
        | _ -> x
    let operandsOf (info: TypedApplyInfo) : TypedExpr list =
        match info.Arrays with
        | [ { Kind = TExprZip es } ] -> es
        | arrs -> arrs
    let isRange (x: TypedExpr) = x.Kind.IsTExprRange || x.Kind.IsTExprDotDot
    // A loop whose cells are named by INDEX: over a range or a halo window, or
    // an outer product of rank-1 arrays, each with a kernel of cells.
    let isIndexed (info: TypedApplyInfo) : bool =
        let ops = operandsOf info
        not info.IsComposeApply && info.KernelInputRanks |> List.forall (fun r -> r = 0)
        && (ops |> List.exists isRange || (ops.Length > 1 && info.SharedIndexTypes.IsEmpty))
    let rec hasCondition (x: TypedExpr) : bool =
        match x.Kind with
        | TExprIf _ | TExprMatch _ -> true
        | _ -> (match claimChildren x with Some cs -> List.exists hasCondition cs | None -> false)
    // Is the cell `p` read inside a fold, an extent or another loop of the
    // kernel? Putting the whole operand there would fold the operand, or run the
    // inner loop over it, instead.
    let rec cellUnderFold (p: IRId) (x: TypedExpr) : bool =
        match x.Kind with
        | TExprReduce _ | TExprProdSum _ | TExprExtents _ | TExprSort _ | TExprApply _ | TExprLambda _ -> usesVar p x
        | _ -> (match claimChildren x with Some cs -> List.exists (cellUnderFold p) cs | None -> usesVar p x)
    // Index variables of the loops over ranges being read: each level binds
    // fresh ids, the same on both sides of a comparison. A halo window's
    // variable is its output ordinal; `windowStart` holds its first centre.
    let mutable bindDepth = 0
    let indexAtoms = System.Collections.Generic.HashSet<string>()
    let windowStart = System.Collections.Generic.Dictionary<IRId, int64>()
    let rec nfWith (ren: IRId -> IRId) (e: TypedExpr) : Poly option =
        match nfRing ren e with
        | Some p -> Some p
        // OUTSIDE THE RING: the value of a pure expression is a function of
        // its inputs, so the expression itself, by its exact structural key, is
        // an atom. (A fold with a user kernel, a sort, an `if` no case has
        // decided, a discontinuous operation: equal only to the same
        // computation on the same inputs.)
        | None when visits <= ringVisitCap && not e.Kind.IsTExprTuple -> exactKey ctx ren e |> Option.map (fun k -> Pn.atom ("op{" + k + "}"))
        | None -> None
    and nfRing (ren: IRId -> IRId) (e: TypedExpr) : Poly option =
        StackGuard.check "type checking" e.Span
        visits <- visits + 1
        let nf = nfWith ren
        let guard (p: Poly) = if p.Count > maxSize then None else Some p
        let mulC (a: Poly) (b: Poly) = if a.Count * b.Count > ringProductCap then None else guard (Pn.mul a b)
        let fn (name: string) (args: TypedExpr list) =
            let rs = args |> List.map nf
            if rs |> List.forall Option.isSome then
                Some (Pn.atom (name + "[" + (rs |> List.map (Option.get >> Pn.render) |> String.concat " | ") + "]"))
            else None
        // 1 / q for a float q: a constant's exact reciprocal, else an atom of
        // q up to sign.
        let reciprocal (q: Poly) : Poly option =
            if q.IsEmpty then None
            elif Pn.isConstant q then Some (Pn.constQ (Rat.inv (q |> Seq.head).Value))
            else
                let (c, flipped) = Pn.canonicalSign q
                let key = "inv[" + Pn.render c + "]"
                atomArg[key] <- c
                Some (if flipped then Pn.neg (Pn.atom key) else Pn.atom key)
        // A READ of an array: an atom of the array (its identity: the alias
        // root `arrayKey` names, as the evaluator samples it) and the normal
        // forms of its subscripts. The array's declared storage class is a
        // law of every read: a SymIdx<r, N> slot is invariant under
        // permuting its r subscripts (sorted), an AntisymIdx<r, N> slot
        // changes sign with the permutation and is zero on a repeated
        // subscript. Any other structured slot, or a partial read of a
        // compact one, abstains.
        let readAtom (arrE: TypedExpr) (idxs: TypedExpr list) : Poly option =
            let key =
                match arrE.Kind with
                | TExprVar (n, id, _) -> Some $"v{ren (arrayKey n id)}"
                | _ -> nf arrE |> Option.map Pn.render
            let outer = enterApart ()
            let subs = idxs |> List.map nf
            leaveApart outer
            match key with
            | Some k when subs |> List.forall Option.isSome ->
                let rs = subs |> List.map (Option.get >> Pn.render)
                let slots =
                    match stripUnits (resolve arrE.Type) with
                    | ArrayElem at -> Some at.IndexTypes
                    | _ -> None
                let rec walk (sl: IRIndexType list) (cs: string list) (acc: string list) (sign: int) : (string list * int) option =
                    match sl, cs with
                    | _, [] -> Some (List.rev acc, sign)
                    | [], _ -> None
                    | ix :: rest, _ ->
                        let r = max 1 ix.Rank
                        if ix.Symmetry = SymNone && ix.IxKind = IxKPlain then
                            walk rest (List.skip (min r cs.Length) cs) (List.rev (List.truncate r cs) @ acc) sign
                        elif ix.IxKind <> IxKPlain || cs.Length < r then None
                        else
                            let mine = List.take r cs
                            let tail = List.skip r cs
                            match ix.Symmetry with
                            | SymSymmetric -> walk rest tail (List.rev (List.sortWith (fun x y -> System.String.CompareOrdinal(x, y)) mine) @ acc) sign
                            | SymAntisymmetric ->
                                if (List.distinct mine).Length < r then Some ([], 0)
                                else
                                    let arr = List.toArray mine
                                    let mutable inv = 0
                                    for a in 0 .. arr.Length - 1 do
                                        for b in a + 1 .. arr.Length - 1 do
                                            if System.String.CompareOrdinal(arr[a], arr[b]) > 0 then inv <- inv + 1
                                    walk rest tail (List.rev (List.sortWith (fun x y -> System.String.CompareOrdinal(x, y)) mine) @ acc) (if inv % 2 = 0 then sign else -sign)
                            | _ -> None
                let canonical =
                    match slots with
                    | Some sl -> walk sl rs [] 1
                    | None -> Some (rs, 1)
                match canonical with
                | None -> None
                | Some (_, 0) -> Some (Pn.constQ Rat.zero)
                | Some (cs, sign) ->
                    let a = Pn.atom ("read[" + k + (cs |> List.map (fun c -> " | " + c) |> String.concat "") + "]")
                    Some (if sign < 0 then Pn.neg a else a)
            | _ -> None
        (match intWidth e.Type with
         | 32 -> saw32 <- true
         | 64 -> saw64 <- true
         | _ -> ())
        if visits > ringVisitCap then None else
        match e.Kind with
        | TExprLit (LitInt v) -> Some (Pn.constQ (Rat.ofInt v))
        | TExprLit (LitFloat f) -> Rat.ofFloat (litAtWidth (resolve e.Type) f) |> Option.map Pn.constQ
        // A typed zero (the seed of a fold over a still-open element type).
        | TExprZero -> Some (Pn.constQ Rat.zero)
        | TExprVar (_, id, _) when windowStart.ContainsKey id ->
            Some (Pn.add (Pn.atom $"v{id}") (Pn.constQ (Rat.ofInt windowStart[id])))
        // A variable the case split has pinned to a constant (`x == 3` taken
        // true in this case) is that constant.
        | TExprVar (n, id, _) ->
            (match ctx.Pin (ren id) with
             | Some q -> Some (Pn.constQ q)
             | None ->
                 match stripUnits (resolve e.Type) with
                 | FuncElem _ -> None
                 | ArrayElem _ -> Some (Pn.atom $"v{ren (arrayKey n id)}")
                 | _ -> Some (Pn.atom $"v{ren id}"))
        | TExprBlock ([], Some f) | TExprCompute f | TExprPure f -> nf f
        // A binding the flattener kept (a duplicating value): substituted
        // here regardless, the term cap bounding the growth.
        | TExprLet (_, vid, value, rest) ->
            substVar vid value rest |> Option.bind (fun b -> nf (flattenBindings b))
        | TExprBlock (TStmtLet b :: stmts, Some f) when b.Destructure = DSPositional && List.isEmpty b.SubBindings && List.isEmpty b.PostChecks ->
            substVar b.VarId b.Value { e with Kind = TExprBlock (stmts, Some f) } |> Option.bind (fun x -> nf (flattenBindings x))
        | TExprBinOp (Elementwise, OpAdd, _, _) when (match stripUnits (resolve e.Type) with IRTScalar ETString -> true | _ -> false) -> None
        | TExprBinOp (Elementwise, OpAdd, l, r) ->
            (match nf l, nf r with Some a, Some b -> guard (Pn.add a b) | _ -> None)
        | TExprBinOp (Elementwise, OpSub, l, r) ->
            (match nf l, nf r with Some a, Some b -> guard (Pn.add a (Pn.neg b)) | _ -> None)
        | TExprBinOp (Elementwise, OpMul, l, r) ->
            (match nf l, nf r with
             | Some a, Some b ->
                 (match singleAtom a, singleAtom b with
                  | Some ka, Some kb when ka = kb && ka.StartsWith "sqrt[" && atomArg.ContainsKey ka -> Some atomArg[ka]
                  | _ -> mulC a b)
             | _ -> None)
        // fma is a * b + c with one rounding: the same polynomial.
        | TExprFma (a, b, c) ->
            (match nf a, nf b, nf c with
             | Some x, Some y, Some z -> mulC x y |> Option.bind (fun m -> guard (Pn.add m z))
             | _ -> None)
        | TExprBinOp (Elementwise, OpCaret, l, { Kind = TExprLit (LitInt n) }) when n >= 0L && n <= 8L ->
            (match nf l with
             | Some a ->
                 let rec pw k acc = if k = 0L then Some acc else (match mulC acc a with Some p -> pw (k - 1L) p | None -> None)
                 pw n (Pn.constQ Rat.one)
             | None -> None)
        // Any other power is a function of its operands' values.
        | TExprBinOp (Elementwise, OpCaret, l, r) -> fn "pow" [ l; r ]
        // A division is float when any of its nodes is typed float: nothing
        // converts implicitly, so a Float64 divisor makes a float quotient
        // even under a generic element (`reduce(row, (+)) / T(n)`).
        | TExprBinOp (Elementwise, OpDiv, l, r) when isFloatNode e || isFloatNode l || isFloatNode r || isFloatCast l || isFloatCast r ->
            // p / q = p * inv(q): a continuous atom of q's normal form.
            (match nf l, nf r with
             | Some a, Some b -> reciprocal b |> Option.bind (mulC a)
             | _ -> None)
        // An integer division, or one whose element type is still open (either
        // kind): a function of its operands' values.
        | TExprBinOp (Elementwise, ((OpDiv | OpMod) as op), l, r) when not (isFloatNode e || isFloatNode l || isFloatNode r) ->
            fn (if op = OpDiv then "idiv" else "imod") [ l; r ]
        | TExprUnaryOp (OpNeg, x) | TExprArrayNegate x -> nf x |> Option.map Pn.neg
        | TExprUnaryOp (OpMath "exp", x) when (match nf x |> Option.bind singleAtom with Some k -> k.StartsWith "log[" && atomArg.ContainsKey k | None -> false) ->
            nf x |> Option.bind singleAtom |> Option.map (fun k -> atomArg[k])
        | TExprUnaryOp (OpMath name, x) ->
            let even = [ "abs"; "cos"; "cosh" ]
            let odd = [ "sin"; "tan"; "tanh"; "asin"; "atan"; "sinh"; "erf" ]
            let continuous = [ "exp"; "log"; "log10"; "log2"; "log1p"; "expm1"; "sqrt"; "acos" ]
            // log(p / q): (p, q), when the argument is a quotient.
            let quotient (a: Poly) =
                if (name = "log" || name = "log10" || name = "log2") && isFloatNode x then
                    Pn.clearDenominators atomArg a |> Option.filter (fun (_, m) -> not (Pn.isConstant m))
                else None
            (match nf x with
             | Some a when List.contains name even ->
                 let (c, _) = Pn.canonicalSign a
                 let key = name + "[" + Pn.render c + "]"
                 // |p| * |p| is p * p for a real p.
                 if name = "abs" && (isFloatNode x || isIntNode x) then atomArg[key] <- c
                 Some (Pn.atom key)
             | Some a when List.contains name odd -> Some (signed (fun c -> name + "[" + c + "]") a)
             | Some a when List.contains name continuous ->
                 (match quotient a with
                  // log(p / q) = -log(q / p) wherever it is defined.
                  | Some (n, m) ->
                      let (rn, rm) = (Pn.render n, Pn.render m)
                      if System.String.CompareOrdinal(rn, rm) <= 0 then Some (Pn.atom (name + "[" + rn + " over " + rm + "]"))
                      else Some (Pn.neg (Pn.atom (name + "[" + rm + " over " + rn + "]")))
                  | None ->
                      let key = name + "[" + Pn.render a + "]"
                      if name = "sqrt" || name = "log" then atomArg[key] <- a
                      Some (Pn.atom key))
             | Some a when isIntNode x ->
                 // floor / ceil / round / trunc of an integer are the identity; any other
                 // intrinsic of an exact integer argument is a function of it.
                 if Blade.GradCommon.isRoundingIntrinsic name then Some a
                 else Some (Pn.atom (name + "[" + Pn.render a + "]"))
             | _ -> None)
        | TExprUnaryOp (OpCast name, x) ->
            // A widening of an integer or a float-to-float cast is a function
            // of the exact value; a float-to-integer cast is discontinuous.
            (match Blade.Types.castTargetOf name with
             // A type-variable cast (`T(n)`) converts to a floating instance's element: a function of the exact value.
             | Some (ETFloat32 | ETFloat64) | None ->
                 let outer = enterApart ()
                 let a = nf x
                 leaveApart outer
                 // An index of a loop being read is a small integer, and so is a
                 // small polynomial in them: its float is itself.
                 let small (c: Q) = c.Den.IsOne && System.Numerics.BigInteger.Abs c.Num <= System.Numerics.BigInteger 65536
                 let onlyIndices (p: Poly) = not p.IsEmpty && p |> Seq.forall (fun kv -> small kv.Value && kv.Key.Length <= 2 && kv.Key |> List.forall indexAtoms.Contains) && p.Count <= 32
                 a |> Option.map (fun a -> if onlyIndices a then a else Pn.atom ("cast" + name + "[" + Pn.render a + "]"))
             | Some ((ETInt32 | ETInt64) as t) when isIntNode x && intWidth x.Type = (if t = ETInt32 then 32 else 64) ->
                 nf x |> Option.map (fun a -> Pn.atom ("cast" + name + "[" + Pn.render a + "]"))
             | _ -> None)
        // The extent of a rank-1 array whose type declares it statically is
        // that constant: the type excludes every other extent.
        | TExprExtents a when (staticRank1Extent resolve a.Type).IsSome ->
            staticRank1Extent resolve a.Type |> Option.map (fun n -> Pn.constQ (Rat.ofInt n))
        | TExprExtents a -> shapeText ren a |> Option.map (fun s -> Pn.atom ("extents[" + s + "]"))
        | TExprReduce (arr, { Kind = TExprSection ((OpAdd | OpMul) as op) }, init) ->
            // A builtin fold of the cells is a function of the operand's cells
            // (both sides fold in one order): an atom of its normal form. The
            // fold's own identity as its seed is no seed.
            let identity (p: Poly) = if op = OpAdd then p.IsEmpty else p = Pn.constQ Rat.one
            let seed =
                match init with
                | None -> Some None
                | Some i -> nf i |> Option.map (fun p -> if identity p then None else Some p)
            (match seed with
             | None -> None
             | Some seed ->
                 // Named with the ranks of the operand and the result: a fold of
                 // one axis and a fold of every axis are two values.
                 let rankOf (x: TypedExpr) = match stripUnits (resolve x.Type) with ArrayElem at -> at.IndexTypes.Length | _ -> 0
                 let name = (if op = OpAdd then "sum" else "prod") + (if rankOf arr > 1 then $"{rankOf arr}to{rankOf e}" else "")
                 let s = match seed with None -> "" | Some p -> " | seed " + Pn.render p
                 // Sum(-x) = -Sum(x).
                 let atom (cells: string -> string) (p: Poly) =
                     if op = OpAdd && seed.IsNone then signed cells p else Pn.atom (cells (Pn.render p))
                 match (peel arr).Kind with
                 // The cells written in place: their sum or product.
                 | TExprArrayLit (es, _) when not es.IsEmpty && (match stripUnits (resolve es.Head.Type) with ArrayElem _ -> false | _ -> true) ->
                     let unit' = if op = OpAdd then Pn.constQ Rat.zero else Pn.constQ Rat.one
                     es |> List.fold (fun acc x ->
                         match acc, nf x with
                         | Some a, Some b -> if op = OpAdd then guard (Pn.add a b) else mulC a b
                         | _ -> None) (Some (defaultArg seed unit'))
                 | TExprApply info when isIndexed info ->
                     let full = match stripUnits (resolve e.Type) with ArrayElem _ -> false | _ -> true
                     // A fold of a whole index box is one value whatever order
                     // its axes are named in: the least normal form over the
                     // exchanges of axes with one range.
                     (match indexedMap ren info None with
                      | Some (doms, _) when full || doms.Length = 1 ->
                          let forms =
                              exchanges doms |> List.map (fun order ->
                                  indexedMap ren info (Some order)
                                  |> Option.map (fun (ds, p) -> atom (fun c -> "i" + name + "[" + String.concat ";" ds + " | " + c + s + "]") p))
                          if forms |> List.forall Option.isSome then
                              Some (forms |> List.map Option.get |> List.minBy (fun p -> Pn.render (fst (Pn.canonicalSign p))))
                          else None
                      | _ -> None)
                 | _ -> nf arr |> Option.map (atom (fun c -> name + "[" + c + s + "]")))
        | TExprProdSum args ->
            // prodsum(x1, .., xk) = sum of the cellwise product.
            let rs = args |> List.map nf
            if rs |> List.forall Option.isSome then
                let prod = rs |> List.map Option.get |> List.fold (fun acc p -> acc |> Option.bind (fun a -> mulC a p)) (Some (Pn.constQ Rat.one))
                prod |> Option.map (signed (fun c -> "sum[" + c + "]"))
            else None
        // A cell of an array written in place (a scratch array's current value).
        | TExprIndex ({ Kind = TExprArrayLit (es, _) }, [ { Kind = TExprLit (LitInt k) } ], _)
        | TExprApp ({ Kind = TExprArrayLit (es, _) }, [ { Kind = TExprLit (LitInt k) } ]) when k >= 0L && k < int64 es.Length -> nf es[int k]
        | TExprIndex (a, idxs, _) -> readAtom a idxs
        // A field of a variable (a struct's, or a sum type's tag or payload).
        | TExprField ({ Kind = TExprVar (_, id, _) }, f, _) -> Some (Pn.atom $"v{ren id}.{f}")
        | TExprField ({ Kind = TExprStruct (_, fields) }, f, _) ->
            fields |> List.tryFind (fun (n, _) -> n = f) |> Option.bind (snd >> nf)
        // A tuple member: of a tuple written in place (or a call whose body
        // is one), that member; of a variable, an atom of the variable and
        // the position -- the swap renames the variable, so `p[0] + q[0]` is
        // judged member by member (G449).
        | TExprTupleIndex (tup, { Kind = TExprLit (LitInt k) }) ->
            let rec members (x: TypedExpr) (depth: int) : TypedExpr list option =
                match x.Kind with
                | TExprTuple es -> Some es
                | TExprBlock ([], Some y) | TExprCompute y | TExprPure y -> members y depth
                | TExprApp _ when depth < 16 ->
                    (match expandCallIn inlineFn x with
                     | Some y -> members (flattenBindings y) (depth + 1)
                     | None -> None)
                | _ -> None
            (match members tup 0 with
             | Some es when k >= 0L && k < int64 es.Length -> nf es[int k]
             | Some _ -> None
             | None ->
                 match tup.Kind with
                 | TExprVar (_, id, _) -> Some (Pn.atom $"v{ren id}[{k}]")
                 | _ -> None)
        // `if` under a condition oracle (the case split): the arm it picks.
        | TExprIf (c, t, f) ->
            (match ctx.Cond c with
             | Some true -> nf t
             | Some false -> nf f
             | None -> None)
        | TExprMatch (scrut, cases) -> matchAsIf ctx.TagsOf e scrut cases |> Option.bind nf
        // conj / real of a REAL value is the value (formalism 2.4); an element
        // type still open here is not known to be real, and is left alone.
        | TExprUnaryOp ((OpConj | OpReal), x) when isFloatNode x || isIntNode x -> nf x
        // A map over a range, read as a value: an atom of its cells.
        | TExprApply info when isIndexed info ->
            indexedMap ren info None
            |> Option.map (fun (doms, p) -> signed (fun c -> "imap[" + String.concat ";" doms + " | " + c + "]") p)
        // IMPLICIT LIFTING, and a written cellwise map: `A op B` over arrays
        // is typed as `method_for(zip(A, B)) <@> lambda(l, r) -> l op r`, and
        // `A op s` as `method_for(A) <@> lambda(x) -> x op s`. A map or a
        // co-iteration whose kernel takes CELLS is the kernel's body with
        // each parameter replaced by its operand -- the cellwise polynomial
        // the elementwise fragment already reads. A row kernel or a composed
        // loop object is outside.
        | TExprApply info when not info.IsComposeApply ->
            let ops = operandsOf info
            let cellwise =
                (ops.Length = 1 || not info.SharedIndexTypes.IsEmpty)
                && info.KernelInputRanks.Length = ops.Length
                && info.KernelInputRanks |> List.forall (fun r -> r = 0)
                // A kernel that returns a row raises the rank: its cells are not
                // the operand's.
                && info.KernelOutputRank = 0
            // A kernel with conditions that the case split proves
            // (anti)commutative: an atom of the two cells, in order.
            let byLaw (ps: IRId list) (kbody: TypedExpr) =
                match ps, ops with
                | [ p; q ], [ x; y ] when hasCondition kbody ->
                    (match ctx.CellLaw p q kbody with
                     | Some ((PInv | PNeg) as law) ->
                         (match exactKey ctx ren info.Kernel, nf x, nf y with
                          | Some kern, Some a, Some b ->
                              let (ra, rb) = (Pn.render a, Pn.render b)
                              let first = System.String.CompareOrdinal(ra, rb) <= 0
                              let cell = Pn.atom ("cell{" + kern + "}[" + (if first then ra + " | " + rb else rb + " | " + ra) + "]")
                              Some (if law = PNeg && not first then Pn.neg cell else cell)
                          | _ -> None)
                     | _ -> None)
                | _ -> None
            let substitute (ps: IRId list) (kbody: TypedExpr) =
                // A kernel that reads no operand has their shape and not their
                // cells: no cellwise polynomial says which shape.
                if ps.Length <> ops.Length || not (ps |> List.exists (fun p -> usesVar p kbody)) then None
                elif ps |> List.exists (fun p -> cellUnderFold p kbody) then None
                else
                    match byLaw ps kbody with
                    | Some p -> Some p
                    | None ->
                        List.zip ps ops
                        |> List.fold (fun acc (p, a) -> acc |> Option.bind (substVar p a)) (Some kbody)
                        |> Option.bind (fun b -> nf (flattenBindings b))
            if not cellwise then None
            else
                match info.Kernel.Kind with
                | TExprLambda li -> substitute (li.Params |> List.map (_.VarId)) li.Body
                | TExprSection op when ops.Length = 2 ->
                    nf { e with Kind = TExprBinOp (Elementwise, op, ops[0], ops[1]) }
                | TExprVar (_, fid, _) ->
                    (match inlineFn fid with
                     | Some (ps, fbody) -> substitute ps fbody
                     | None -> None)
                | _ -> None
        // A lambda applied in place (a block's `let h = lambda ..; h(b)`
        // after the binding is inlined): its body with the arguments.
        | TExprApp ({ Kind = TExprLambda li }, args) when li.Params.Length = args.Length ->
            List.zip (li.Params |> List.map (_.VarId)) args
            |> List.fold (fun acc (p, a) -> acc |> Option.bind (substVar p a)) (Some li.Body)
            |> Option.bind (fun b -> nf (flattenBindings b))
        // A halo window read at an offset: the centre plus the offset.
        | TExprApp ({ Kind = TExprVar (_, w, _) }, [ k ]) when windowStart.ContainsKey w ->
            nf k |> Option.map (fun o -> Pn.add (Pn.add (Pn.atom $"v{w}") (Pn.constQ (Rat.ofInt windowStart[w]))) o)
        | TExprApp ({ Kind = TExprVar (fname, fid, _) } as f, args) ->
            budget <- budget - 1
            if budget < 0 then None
            else
                match inlineFn fid with
                | Some (ps, fbody) when ps.Length = args.Length ->
                    let substituted =
                        List.zip ps args
                        |> List.fold (fun acc (p, a) -> acc |> Option.bind (substVar p a)) (Some fbody)
                    (match substituted with
                     | Some b -> nf (flattenBindings b)
                     | None -> None)
                | _ ->
                    // Not a known function: an application of a variable
                    // (a curried read of an array) is a read; anything else
                    // is outside the fragment.
                    if fname.StartsWith "__" then None
                    else
                        match resolve f.Type with
                        | ArrayElem _ -> readAtom f args
                        | _ -> None
        | _ -> None
    /// What an array's SHAPE depends on: the two rows of the swapped pair have
    /// one shape, so a row (or a cellwise expression of one) is named up to the
    /// pair; anything else, whose shape may follow the pair's values
    /// (`0..(x * 100)`), by its own normal form.
    and shapeText (ren: IRId -> IRId) (x: TypedExpr) : string option =
        let isArr (y: TypedExpr) = match stripUnits (resolve y.Type) with ArrayElem _ -> true | _ -> false
        match (peel x).Kind with
        | TExprVar _ -> nfWith (ren >> canon) (peel x) |> Option.map Pn.render
        | TExprUnaryOp (_, y) | TExprArrayNegate y when isArr y -> shapeText ren y
        | TExprBinOp (Elementwise, _, l, r) when isArr l || isArr r -> shapeText ren (if isArr l then l else r)
        | TExprApply info when not info.IsComposeApply && not (isIndexed info) && info.KernelInputRanks |> List.forall (fun r -> r = 0) ->
            (match operandsOf info with
             | y :: _ when isArr y -> shapeText ren y
             | _ -> None)
        | _ -> nfWith ren x |> Option.map (fun p -> "value " + Pn.render p)
    /// An index-named loop (isIndexed) as (the range of each axis, the cell's
    /// normal form over the index variables). `order` renames the axes.
    and indexedMap (ren: IRId -> IRId) (info: TypedApplyInfo) (order: int list option) : (string list * Poly) option =
        let ops = operandsOf info
        let coIter = ops.Length > 1 && not info.SharedIndexTypes.IsEmpty
        let plain (ix: IRIndexType) = ix.IxKind = IxKPlain && ix.Symmetry = SymNone && ix.Rank <= 1
        let rank1Elem (x: TypedExpr) =
            match stripUnits (resolve x.Type) with
            | ArrayElem at when at.IndexTypes.Length = 1 && plain at.IndexTypes.Head -> Some at.ElemType
            | _ -> None
        // The axes one operand brings: (its range's text, a halo's first centre).
        let axesOf (x: TypedExpr) : (string * int64 option) list option =
            match x.Kind with
            | TExprRange ixs when literalRange ixs && ixs |> List.forall plain ->
                let one (ix: IRIndexType) =
                    let n = match ix.Extent with IRLit (IRLitInt n) -> n | _ -> 0L
                    let tag = defaultArg ix.Tag ""
                    match haloAccessOfTag tag with
                    | Some h when not h.IsCompound -> Some ($"{tag}:{n}", Some h.Start)
                    | None when not (tag.StartsWith haloWinTagPrefix) -> Some ($"{tag}:{n}", None)
                    | _ -> None
                let axes = ixs |> List.map one
                if axes |> List.forall Option.isSome then Some (axes |> List.map Option.get) else None
            | TExprDotDot (lo, hi) ->
                let outer = enterApart ()
                let ends = (nfWith ren lo, nfWith ren hi)
                leaveApart outer
                (match ends with
                 | Some a, Some b -> Some [ (Pn.render a + ".." + Pn.render b, None) ]
                 | _ -> None)
            | _ when (rank1Elem x).IsSome ->
                (match staticRank1Extent resolve x.Type with
                 | Some n -> Some [ ($"extent:{n}", None) ]
                 | None -> shapeText ren x |> Option.map (fun s -> [ ("extent[" + s + "]", None) ]))
            | _ -> None
        let kernel =
            match info.Kernel.Kind with
            | TExprLambda li when not (exprMayWrite li.Body) -> Some (li.Params |> List.map (_.VarId), li.Body)
            | TExprVar (_, fid, _) -> inlineFn fid
            | _ -> None
        let perOp = ops |> List.map axesOf
        match kernel with
        | Some (ps, kbody) when perOp |> List.forall Option.isSome
                                && ps.Length = (perOp |> List.sumBy (fun a -> a.Value.Length))
                                && not (coIter && perOp |> List.exists (fun a -> a.Value.Length <> 1))
                                // A window's centre is not its ordinal, at which the
                                // operands beside it are read.
                                && not (coIter && perOp |> List.exists (fun a -> a.Value |> List.exists (fun (_, start) -> start.IsSome))) ->
            let perOp = perOp |> List.map Option.get
            // Co-iterated operands share one axis, named by all their ranges.
            let axes =
                if coIter then
                    let named = List.zip ops perOp |> List.filter (fun (o, _) -> isRange o) |> List.map (fun (_, a) -> fst a.Head)
                    [ ((if named.IsEmpty then fst perOp.Head.Head else String.concat " & " named), None) ]
                else List.concat perOp
            let n = axes.Length
            let order = defaultArg order (List.init n id)
            let baseId = System.Int32.MinValue + 20000 + 64 * bindDepth
            if n > 8 || bindDepth > 16 then None
            else
                bindDepth <- bindDepth + 1
                // An index known to stay small (an axis of at most 2^20): see the
                // cast of an index expression.
                let smallAxis (x: TypedExpr) =
                    match x.Kind with
                    | TExprRange ixs -> ixs |> List.forall (fun ix -> match ix.Extent with IRLit (IRLitInt n) -> n <= 1048576L | _ -> false)
                    | TExprDotDot ({ Kind = TExprLit (LitInt lo) }, { Kind = TExprLit (LitInt hi) }) -> hi - lo <= 1048576L
                    | _ -> false
                let small = ops |> List.forall smallAxis
                for k in 0 .. n - 1 do
                    if small then indexAtoms.Add $"v{baseId + k}" |> ignore else indexAtoms.Remove $"v{baseId + k}" |> ignore
                let index (axis: int) = { kbody with Kind = TExprVar ("__ix", baseId + order[axis], None); Type = IRTScalar ETInt64 }
                // Each kernel parameter's value: an index, a window (its centre
                // read at offsets), or the operand's cell at the index.
                let values =
                    List.zip ops perOp
                    |> List.collect (fun (x, mine) -> mine |> List.map (fun (_, start) -> (x, start)))
                    |> List.mapi (fun k (x, start) ->
                        let a = if coIter then 0 else k
                        (match start with
                         | Some s -> windowStart[baseId + order[a]] <- s
                         | None -> ())
                        match rank1Elem x with
                        | Some elem when not (isRange x) -> { x with Kind = TExprIndex (x, [ index a ], None); Type = elem }
                        | _ ->
                            match x.Kind with
                            // `lo..hi` counts from lo.
                            | TExprDotDot (lo, _) -> { x with Kind = TExprBinOp (Elementwise, OpAdd, lo, index a); Type = IRTScalar ETInt64 }
                            | _ -> index a)
                let cell =
                    List.zip ps values
                    |> List.fold (fun acc (p, v) -> acc |> Option.bind (substVar p v)) (Some kbody)
                    |> Option.bind (fun b -> nfWith (fun id -> if id >= baseId && id < baseId + 64 then id else ren id) (flattenBindings b))
                for k in 0 .. n - 1 do windowStart.Remove (baseId + k) |> ignore
                bindDepth <- bindDepth - 1
                // The ranges, in the order the axes are now named.
                let doms = List.init n (fun slot -> fst axes[order |> List.findIndex (fun o -> o = slot)])
                cell |> Option.map (fun p -> (doms, p))
        | _ -> None
    let r = nfWith ren0 (flattenBindings body)
    if saw32 && saw64 then None else r

let private polyNormalForm (inlineFn: IRId -> (IRId list * TypedExpr) option)
                           (canon: IRId -> IRId) (ren0: IRId -> IRId) (body: TypedExpr) : Poly option =
    polyNormalFormWith { nfPlain inlineFn (fun _ v -> v) id (fun _ -> []) with Canon = canon } ren0 body

/// THE CASE SPLIT (lane s, batch 3; free conditions, deep review 2 decision
/// 2; comparisons by value, 2026-12-16). A body whose `if` conditions are
/// comparisons between two of its own SCALAR parameters is piecewise
/// polynomial: in each WEAK ORDERING of the parameters those conditions
/// mention (2 -> 3 orderings, 3 -> 13, 4 -> 75; more than 4 abstains) every
/// such condition is a constant, equal parameters are one value, and
/// body(x, y) and body(y, x) are polynomials the ring normal form compares
/// (the swap permutes the ordering).
///
/// Every OTHER condition is a FREE CONDITION, named by the exact structural
/// key of what it reads on its side (`exactKey`), so two conditions with one
/// name take one truth value at every input, floats included. Within an
/// ordering every case of the free conditions the two normal forms ask for is
/// tried (at most `caseSplitFreeCap` of them, else no proof); one case serves
/// body(x, y) and body(y, x) together, so a condition the swap leaves
/// unchanged (`x + y == 0`) selects the same arm on both sides, and one it
/// permutes (`x == 0` against `y == 0`) is split into cases.
///
/// A COMPARISON is split by VALUE: `l op r` is where one number T lies against
/// a constant c -- T = l for a literal r; T = l - r and c = 0 otherwise, up to
/// sign, so `abs(x) > abs(y)` and its swap, or `x - y > 1.0` and `y - x > 1.0`,
/// are one T -- below, at or above it. Places no one number takes (above 2 and
/// below 1; a difference whose sign the ordering fixes) are no case. At T = c
/// the case has an equation, used to compare the two values; `v == c` PINS the
/// variable to the constant (an integer, or a non-zero float: a float zero has
/// two signs). A sum type's tag tests exclude each other.
///
/// Every case agreeing is a proof: exact for integers; for floats up to the
/// sign of a zero (a NaN is not a value a Blade program holds). Where a case
/// makes two FLOATS equal, +0 and -0 are equal and still differ under `1 / x`:
/// there a condition or a value with a division in it abstains.
/// Under `negate` the two must be opposite in every case, which on the
/// ordering where the pair is equal makes that case zero.
let caseSplitFreeCap = 6
/// Cases one split may try in all.
let caseSplitBudget = 3000

/// Every `let` a body still holds substituted, every lambda applied in place
/// reduced, and a fold of cells written in place (`reduce([a, b, c], k)`)
/// unrolled (the case split reads through them; a value used many times grows
/// the tree, so within a node budget).
let private inlineLets (body: TypedExpr) : TypedExpr =
    let mutable visits = 0
    let rec go (e: TypedExpr) : TypedExpr =
        StackGuard.check "type checking" e.Span
        visits <- visits + 1
        if visits > 20000 then e else
        match e.Kind with
        | TExprLet (_, vid, v, b) ->
            (match substVar vid (go v) b with
             | Some b' -> go b'
             | None -> e)
        | TExprBlock (TStmtLet b :: rest, Some fin) when b.Destructure = DSPositional && List.isEmpty b.SubBindings && List.isEmpty b.PostChecks ->
            let tail = if rest.IsEmpty then fin else { e with Kind = TExprBlock (rest, Some fin) }
            (match substVar b.VarId (go b.Value) tail with
             | Some b' -> go b'
             | None -> e)
        | TExprBlock ([], Some x) -> go x
        | TExprApp ({ Kind = TExprLambda li }, args) when li.Params.Length = args.Length && not (exprMayWrite li.Body) ->
            let args = args |> List.map go
            (match List.zip li.Params args |> List.fold (fun acc (p, a) -> acc |> Option.bind (substVar p.VarId a)) (Some (flattenBindings li.Body)) with
             | Some b -> go b
             | None -> e)
        | TExprReduce ({ Kind = TExprArrayLit (first :: rest, _) }, ({ Kind = TExprLambda li } as kern), init) when li.Params.Length = 2 && rest.Length <= 8 ->
            let step (acc: TypedExpr) (x: TypedExpr) = { e with Kind = TExprApp (kern, [ acc; x ]) }
            go (match init with
                | Some i -> first :: rest |> List.fold step i
                | None -> rest |> List.fold step first)
        | TExprIf (c, t, f) -> { e with Kind = TExprIf (go c, go t, go f) }
        | TExprBinOp (m, op, l, r) -> { e with Kind = TExprBinOp (m, op, go l, go r) }
        | TExprUnaryOp (op, x) -> { e with Kind = TExprUnaryOp (op, go x) }
        | _ -> e
    go body

/// Where a comparison puts one number (see the case split): `l op r` as
/// `T op c`, or its truth when it has one.
type private Compared =
    | Known of bool
    | Against of term: string * op: BinOp * at: Q * isFloat: bool * difference: Poly option * pin: (IRId * Q) option

/// The case split's engine: do `bodyL` (variables read as themselves) and
/// `bodyR` (variables renamed by `mapR`) agree -- or, under `negate`, sum to
/// zero -- in every case? caseSplitLaw compares a body with its swap; the
/// associativity proof (proveFoldAssociative) f(f(a, b), c) with f(a, f(b, c)).
/// `pairVars`: variables added to the ordering when one of them is in it;
/// `canonP`: the identification `extents` reads (the swapped pair's shape).
/// `nested`: how many cell kernels deep this split is (its own cell kernels
/// are judged by another).
let rec private caseSplitCore (nested: int) (ctx0: NfCtx) (scalarParams: IRId list) (pairVars: IRId list) (mapR: IRId -> IRId)
                              (canonP: IRId -> IRId) (negate: bool) (bodyL: TypedExpr) (bodyR: TypedExpr) : bool =
    let inlineFn = ctx0.InlineFn
    let resolve = ctx0.Resolve
    let run () =
        let bodyL = inlineLets (flattenBindings bodyL)
        let bodyR = inlineLets (flattenBindings bodyR)
        let reg = System.Collections.Generic.Dictionary<string, Poly>()
        let cellLaw (p: IRId) (q: IRId) (kbody: TypedExpr) : Parity option =
            if nested >= 3 then None
            else
                let swap (v: IRId) = if v = p then q elif v = q then p else v
                let canon (v: IRId) = if v = q then p else v
                let law neg = caseSplitCore (nested + 1) ctx0 [ p; q ] [ p; q ] swap canon neg kbody kbody
                if law false then Some PInv elif law true then Some PNeg else None
        let ctxOf (cond: TypedExpr -> bool option) (pins: Map<IRId, Q>) : NfCtx =
            { ctx0 with Cond = cond; Pin = (fun v -> Map.tryFind v pins); Canon = canonP; Reg = reg; CellLaw = cellLaw }
        let plainCtx = ctxOf (fun _ -> None) Map.empty
        let isFloatT (t: IRType) =
            match stripUnits (resolve t) with
            | IRTScalar (ETFloat32 | ETFloat64) | IRTIdxTagged (IRTScalar (ETFloat32 | ETFloat64), _) -> true
            | _ -> false
        let intWidthOf (t: IRType) =
            match stripUnits (resolve t) with
            | IRTScalar ETInt32 | IRTIdxTagged (IRTScalar ETInt32, _) -> 32
            | IRTScalar ETInt64 | IRTIdxTagged (IRTScalar ETInt64, _) -> 64
            | _ -> 0
        let floatVars = System.Collections.Generic.HashSet<IRId>()
        // TAILCALLS-OFF: recurses over one condition; StackGuard line.
        let rec readsArray (e: TypedExpr) : bool =
            StackGuard.check "type checking" e.Span
            let isArr (x: TypedExpr) = match stripUnits (resolve x.Type) with ArrayElem _ -> true | _ -> false
            match e.Kind with
            | TExprVar _ -> isArr e
            // A one-cell read of an array is a scalar, and so is a whole fold.
            | TExprIndex ({ Kind = TExprVar _ } as a, idxs, _) ->
                (match stripUnits (resolve a.Type) with
                 | ArrayElem at when at.IndexTypes |> List.sumBy (fun ix -> max 1 ix.Rank) = idxs.Length -> List.exists readsArray idxs
                 | _ -> true)
            | TExprReduce _ | TExprProdSum _ | TExprExtents _ when not (isArr e) -> false
            | TExprApply _ | TExprLambda _ -> true
            | _ ->
                match claimChildren e with
                | Some cs -> List.exists readsArray cs
                | None -> true
        // An equivalent comparison between simpler floats, exactly: x - y
        // against zero is x against y (gradual underflow), and -x against -y is
        // y against x. (Not a common factor: 2 x and 2 y may both overflow.) Not
        // for integers, whose subtraction wraps.
        let rec normCmp (c: TypedExpr) : TypedExpr =
            let isZeroLit (x: TypedExpr) = match x.Kind with TExprLit (LitFloat 0.0) -> true | _ -> false
            let negated (x: TypedExpr) =
                match x.Kind with
                | TExprBinOp (Elementwise, OpMul, { Kind = TExprLit (LitFloat -1.0) }, y)
                | TExprBinOp (Elementwise, OpMul, y, { Kind = TExprLit (LitFloat -1.0) })
                | TExprUnaryOp (OpNeg, y) -> Some y
                | _ -> None
            match c.Kind with
            | TExprBinOp (m, ((OpLt | OpLe | OpGt | OpGe | OpEq | OpNeq) as op), l, r) when isFloatT l.Type && isFloatT r.Type ->
                (match l.Kind, r.Kind with
                 | TExprBinOp (Elementwise, OpSub, x, y), _ when isZeroLit r -> normCmp { c with Kind = TExprBinOp (m, op, x, y) }
                 | _, TExprBinOp (Elementwise, OpSub, x, y) when isZeroLit l -> normCmp { c with Kind = TExprBinOp (m, op, y, x) }
                 | _ ->
                     match negated l, negated r with
                     | Some x, Some y -> normCmp { c with Kind = TExprBinOp (m, op, y, x) }
                     | _ -> c)
            | _ -> c
        let cmpVars (c: TypedExpr) =
            match c.Kind with
            | TExprBinOp (_, (OpLt | OpLe | OpGt | OpGe | OpEq | OpNeq), ({ Kind = TExprVar (_, a, _) } as va), ({ Kind = TExprVar (_, b, _) } as vb))
                when a <> b && List.contains a scalarParams && List.contains b scalarParams ->
                (if isFloatT va.Type then floatVars.Add a |> ignore)
                (if isFloatT vb.Type then floatVars.Add b |> ignore)
                Some (a, b)
            | _ -> None
        // The conditions' variables (a condition of another form is a free
        // condition, decided per case below).
        let vars = System.Collections.Generic.List<IRId>()
        let mutable anyIf = false
        // TAILCALLS-OFF: `collect` recurses over the body; StackGuard line,
        // and the whole split abstains when it trips.
        let mutable condExpansions = 0
        let rec condVars (c: TypedExpr) =
            match c.Kind with
            | TExprUnaryOp (OpNot, x) -> condVars x
            | TExprBinOp (_, (OpAnd | OpOr), l, r) -> condVars l; condVars r
            // A comparison whose operand is itself an `if` (a selection: `max(max(a,
            // b), c)` inlined) compares one of the branches: collect each.
            | TExprBinOp (m, ((OpLt | OpLe | OpGt | OpGe | OpEq | OpNeq) as op), ({ Kind = TExprIf (c', t, f) }), r) ->
                condVars c'
                condVars { c with Kind = TExprBinOp (m, op, t, r) }
                condVars { c with Kind = TExprBinOp (m, op, f, r) }
            | TExprBinOp (m, ((OpLt | OpLe | OpGt | OpGe | OpEq | OpNeq) as op), l, ({ Kind = TExprIf (c', t, f) })) ->
                condVars c'
                condVars { c with Kind = TExprBinOp (m, op, l, t) }
                condVars { c with Kind = TExprBinOp (m, op, l, f) }
            // ... or a call read in place (`max(max(a, b), c)` through a function).
            | TExprBinOp (m, ((OpLt | OpLe | OpGt | OpGe | OpEq | OpNeq) as op), l, r)
                when condExpansions < 64 && ((expandCallIn inlineFn l).IsSome || (expandCallIn inlineFn r).IsSome) ->
                condExpansions <- condExpansions + 1
                let ex (x: TypedExpr) = defaultArg (expandCallIn inlineFn x) x
                condVars { c with Kind = TExprBinOp (m, op, ex l, ex r) }
            | _ ->
                match cmpVars (normCmp c) with
                | Some (a, b) -> (if not (vars.Contains a) then vars.Add a); (if not (vars.Contains b) then vars.Add b)
                | None -> ()
        let mutable expansions = 0
        let rec collect (e: TypedExpr) =
            StackGuard.check "type checking" e.Span
            match e.Kind with
            | TExprIf (c, t, f) ->
                anyIf <- true
                condVars c
                collect t
                collect f
            // A call through `inlineFn` is read in place (its conditions are
            // the case split's too), within a budget.
            | TExprApp ({ Kind = TExprVar _ }, args) when expansions < 64 && (expandCallIn inlineFn e).IsSome ->
                expansions <- expansions + 1
                List.iter collect args
                collect (expandCallIn inlineFn e).Value
            | _ ->
                if e.Kind.IsTExprMatch then anyIf <- true
                match claimChildren e with
                | Some cs -> List.iter collect cs
                | None -> ()
        collect bodyL
        collect bodyR
        if not anyIf then false
        else
            for v in pairVars do
                if pairVars |> List.exists vars.Contains then
                    if not (vars.Contains v) && List.contains v scalarParams then vars.Add v
            let vs = List.ofSeq vars
            let n = vs.Length
            let swap = mapR
            if n > 4 then false
            elif vs |> List.exists (fun v -> not (List.contains (swap v) vs)) then false
            else
                // Every rank map onto 0..m-1 (a weak ordering); none to make
                // when no condition compares two parameters.
                let rec maps (rest: IRId list) : Map<IRId, int> list =
                    match rest with
                    | [] -> [ Map.empty ]
                    | v :: more -> maps more |> List.collect (fun m -> List.init n (fun r -> Map.add v r m))
                let weak =
                    maps vs |> List.filter (fun m ->
                        let used = m |> Map.toList |> List.map snd |> List.distinct
                        used |> List.forall (fun r -> r < used.Length))
                let mutable budget = caseSplitBudget
                weak |> List.forall (fun rank ->
                    let repOf (v: IRId) =
                        match Map.tryFind v rank with
                        | Some r -> vs |> List.find (fun w -> rank[w] = r)
                        | None -> v
                    // Two float parameters made one value: +0 and -0 are equal
                    // and differ under a division, so a condition or a value
                    // with one abstains in this ordering.
                    let mergedFloat =
                        vs |> List.exists (fun a ->
                            floatVars.Contains a && vs |> List.exists (fun b -> b <> a && rank[a] = rank[b]))
                    let tellsZeros (key: string) =
                        key.Contains "OpDiv" || key.Contains "OpCaret" || key.Contains "atan2" || key.Contains "idiv["
                        || key.Contains "pow[" || key.Contains "inv[" || key.Contains "call:"
                    // Per case: the free conditions the normal forms asked for
                    // and could not answer (the first is split next: its key
                    // and the values it takes), and what each key stands for.
                    let mutable missing : (string * int list) option = None
                    let pinOfKey = System.Collections.Generic.Dictionary<string, (IRId * Q) option>()
                    let placeOf = System.Collections.Generic.Dictionary<string, Compared>()
                    let signOf = System.Collections.Generic.Dictionary<string, int>()
                    // The numbers known not to be negative: |x| of a FLOAT (an
                    // integer's wraps at the minimum).
                    let notNegative = System.Collections.Generic.HashSet<string>()
                    let ask (key: string) (values: int list) (assign: Map<string, int>) : int option =
                        match Map.tryFind key assign with
                        | Some v -> Some v
                        | None ->
                            if missing.IsNone then missing <- Some (key, values)
                            None
                    let holds (op: BinOp) (place: int) =
                        match op with
                        | OpLt -> place < 0
                        | OpLe -> place <= 0
                        | OpGt -> place > 0
                        | OpGe -> place >= 0
                        | OpEq -> place = 0
                        | _ -> place <> 0
                    let mirror (op: BinOp) = match op with OpLt -> OpGt | OpLe -> OpGe | OpGt -> OpLt | OpGe -> OpLe | o -> o
                    let rec literal (x: TypedExpr) : Q option =
                        match x.Kind with
                        | TExprLit (LitInt v) -> Some (Rat.ofInt v)
                        | TExprLit (LitFloat f) -> Rat.ofFloat (litAtWidth (resolve x.Type) f)
                        | TExprUnaryOp (OpNeg, y) -> literal y |> Option.map Rat.neg
                        | _ -> None
                    // `l op r` as one number against a constant; `m` names the
                    // inputs of this side (None: not keyed).
                    let compared (m: IRId -> IRId) (op: BinOp) (l: TypedExpr) (r: TypedExpr) : Compared option =
                        let ren = m >> repOf
                        let floatLit (x: TypedExpr) = match x.Kind with TExprLit (LitFloat _) -> true | _ -> false
                        let isFloat = isFloatT l.Type || isFloatT r.Type || floatLit l || floatLit r
                        // An open element type may be a float: its zero has two signs.
                        let maybeFloat = intWidthOf l.Type = 0 || intWidthOf r.Type = 0
                        let polyOf (x: TypedExpr) = polyNormalFormWith plainCtx ren x
                        // A TIE IS AN EQUATION only between values the comparison
                        // saw exactly: integers, or floats that are one input or one
                        // function's value up to sign. `a + 1.0 == b + 1.0` holds for
                        // two tiny floats that are not equal at all, and so does
                        // `a - b == 1.0` for many b.
                        let exactTie (p: Poly) =
                            not maybeFloat
                            || (p.Count = 1 && (let kv = Seq.head p in kv.Key.Length <= 1 && (kv.Key.IsEmpty || kv.Value = Rat.one || kv.Value = Rat.neg Rat.one)))
                        let difference (x: TypedExpr) (y: TypedExpr) (op: BinOp) (c: Q) : Compared option =
                            match exactKey plainCtx ren x, exactKey plainCtx ren y with
                            | Some a, Some b when a = b -> Some (Known (holds op (Rat.compare Rat.zero c)))
                            | Some a, Some b ->
                                let first = System.String.CompareOrdinal(a, b) < 0
                                let (a, b, x', y') = if first then (a, b, x, y) else (b, a, y, x)
                                let term = "d:" + a + "~" + b
                                // The ordering knows the sign of x - y.
                                (match x'.Kind, y'.Kind with
                                 | TExprVar (_, u, _), TExprVar (_, v, _) ->
                                     (match Map.tryFind (m u) rank, Map.tryFind (m v) rank with
                                      | Some ru, Some rv -> signOf[term] <- compare ru rv
                                      | _ -> ())
                                 | _ -> ())
                                let d =
                                    match polyOf x', polyOf y' with
                                    | Some p, Some q when exactTie p && exactTie q && (Rat.isZero c || not maybeFloat) -> Some (Pn.add p (Pn.neg q))
                                    | _ -> None
                                Some (Against (term, (if first then op else mirror op), (if first then c else Rat.neg c), maybeFloat, d, None))
                            | _ -> None
                        let rec side (x: TypedExpr) (op: BinOp) (c: Q) : Compared option =
                            match x.Kind with
                            | TExprUnaryOp (OpNeg, y) when isFloat -> side y (mirror op) (Rat.neg c)
                            | TExprBinOp (Elementwise, OpSub, u, v) when isFloat -> difference u v op c
                            | _ ->
                                exactKey plainCtx ren x |> Option.map (fun k ->
                                    (match x.Kind with
                                     | TExprUnaryOp (OpMath "abs", _) when isFloatT x.Type -> notNegative.Add ("t:" + k) |> ignore
                                     | _ -> ())
                                    let pin =
                                        match x.Kind with
                                        | TExprVar (_, id, _) when not maybeFloat || not (Rat.isZero c) -> Some (ren id, c)
                                        | _ -> None
                                    Against ("t:" + k, op, c, maybeFloat, polyOf x |> Option.filter exactTie, pin))
                        match literal l, literal r with
                        | Some a, Some b -> Some (Known (holds op (Rat.compare a b)))
                        | None, Some c -> side l op c
                        | Some c, None -> side r (mirror op) c
                        | None, None -> difference l r op Rat.zero
                    let rec oracle (m: IRId -> IRId) (assign: Map<string, int>) (pins: Map<IRId, Q>) (c: TypedExpr) : bool option =
                        let ren = m >> repOf
                        match c.Kind with
                        | TExprLit (LitBool b) -> Some b
                        | TExprBlock ([], Some x) -> oracle m assign pins x
                        | TExprUnaryOp (OpNot, x) -> oracle m assign pins x |> Option.map not
                        | TExprBinOp (_, OpAnd, l, r) ->
                            (match oracle m assign pins l with
                             | Some false -> Some false
                             | Some true -> oracle m assign pins r
                             | None -> None)
                        | TExprBinOp (_, OpOr, l, r) ->
                            (match oracle m assign pins l with
                             | Some true -> Some true
                             | Some false -> oracle m assign pins r
                             | None -> None)
                        // A comparison of a selection (`if p then x else y`) whose
                        // own condition this case decides compares that branch.
                        | TExprBinOp (bm, ((OpLt | OpLe | OpGt | OpGe | OpEq | OpNeq) as op), l, r)
                            when (let sel (x: TypedExpr) = (match x.Kind with TExprIf _ -> true | _ -> false) || (expandCallIn inlineFn x).IsSome
                                  sel l || sel r) ->
                            let rec pick (depth: int) (x: TypedExpr) : TypedExpr option =
                                match x.Kind with
                                | TExprIf (c', t, f) ->
                                    (match oracle m assign pins c' with
                                     | Some true -> pick depth t
                                     | Some false -> pick depth f
                                     | None -> None)
                                | _ ->
                                    match (if depth < 16 then expandCallIn inlineFn x else None) with
                                    | Some x' -> pick (depth + 1) x'
                                    | None -> Some x
                            let pick = pick 0
                            (match pick l, pick r with
                             | Some l', Some r' -> oracle m assign pins { c with Kind = TExprBinOp (bm, op, l', r') }
                             | _ -> None)
                        | _ ->
                        let c = normCmp c
                        match cmpVars c with
                        | Some (a, b) ->
                            (match Map.tryFind (m a) rank, Map.tryFind (m b) rank, c.Kind with
                             | Some x, Some y, TExprBinOp (_, op, _, _) -> Some (holds op (compare x y))
                             | _ -> None)
                        | None ->
                            // An integer comparison of two constants (after the
                            // pins and the static extents) is decided: integer
                            // normal forms are exact, and a constant within the
                            // width is the value itself.
                            let decided =
                                match c.Kind with
                                | TExprBinOp (_, ((OpLt | OpLe | OpGt | OpGe | OpEq | OpNeq) as op), l, r)
                                    when intWidthOf l.Type > 0 && intWidthOf l.Type = intWidthOf r.Type ->
                                    let w = intWidthOf l.Type
                                    let constOf (x: TypedExpr) =
                                        match polyNormalFormWith (ctxOf (oracle m assign pins) pins) ren x with
                                        | Some p when p.IsEmpty -> Some System.Numerics.BigInteger.Zero
                                        | Some p when Pn.isConstant p && (p |> Seq.head).Value.Den.IsOne -> Some (p |> Seq.head).Value.Num
                                        | _ -> None
                                    let inRange (v: System.Numerics.BigInteger) =
                                        if w = 32 then v >= System.Numerics.BigInteger(System.Int32.MinValue) && v <= System.Numerics.BigInteger(System.Int32.MaxValue)
                                        else v >= System.Numerics.BigInteger(System.Int64.MinValue) && v <= System.Numerics.BigInteger(System.Int64.MaxValue)
                                    (match constOf l, constOf r with
                                     | Some a, Some b when inRange a && inRange b -> Some (holds op (System.Numerics.BigInteger.Compare(a, b)))
                                     | _ -> None)
                                | _ -> None
                            match decided with
                            | Some b -> Some b
                            // A free condition is ONE truth value: a condition
                            // that reads an array (a kernel's cell parameter
                            // replaced by its operand inside a map) varies cell
                            // by cell, and is never one.
                            | None when readsArray c -> None
                            | None ->
                                // An integer `l == r` / `l != r` is named by l - r
                                // up to sign in the ring normal form: in wrapping
                                // integers l = r exactly when l - r = 0, so
                                // `x - y == 0` and `y - x == 0` are one condition.
                                let intEq =
                                    match c.Kind with
                                    | TExprBinOp (_, ((OpEq | OpNeq) as op), l, r) when intWidthOf l.Type > 0 && intWidthOf l.Type = intWidthOf r.Type ->
                                        (match polyNormalFormWith plainCtx ren l, polyNormalFormWith plainCtx ren r with
                                         | Some a, Some b ->
                                             let (d, _) = Pn.canonicalSign (Pn.add a (Pn.neg b))
                                             Some ($"eq{intWidthOf l.Type}[{Pn.render d}]", (op = OpNeq))
                                         | _ -> None)
                                    | _ -> None
                                match intEq, c.Kind with
                                | None, TExprBinOp (_, ((OpLt | OpLe | OpGt | OpGe | OpEq | OpNeq) as op), l, r)
                                    when not (l.Kind.IsTExprLit && (match l.Kind with TExprLit (LitString _ | LitBool _) -> true | _ -> false))
                                         && not (match r.Kind with TExprLit (LitString _ | LitBool _) -> true | _ -> false)
                                         && (match stripUnits (resolve l.Type) with IRTScalar (ETBool | ETString) | IRTNamed _ -> false | _ -> true) ->
                                    (match compared m op l r with
                                     | Some (Known b) -> Some b
                                     | Some (Against (term, op, at, _, _, _) as place) when not (mergedFloat && tellsZeros term) ->
                                         let key = term + " ? " + Rat.render at
                                         if not (placeOf.ContainsKey key) then placeOf[key] <- place
                                         ask key [ 1; 0; -1 ] assign |> Option.map (holds op)
                                     | _ -> None)
                                | _ ->
                                let keyed =
                                    match intEq with
                                    | Some (k, neg) -> Some (k, neg)
                                    | None ->
                                        exactKey plainCtx ren c
                                        |> Option.filter (fun k -> not (mergedFloat && tellsZeros k))
                                        |> Option.map (fun k -> (k, false))
                                match keyed with
                                | None -> None
                                | Some (k, negated) ->
                                    if not (pinOfKey.ContainsKey k) then
                                        // `v == c` pins v when the equality is taken true
                                        // (the key names the equality, under `!=` too).
                                        let pinOfLit (v: TypedExpr) (lit: TypedExpr) =
                                            match v.Kind, lit.Kind with
                                            | TExprVar (_, id, _), TExprLit (LitInt i) when intWidthOf v.Type > 0 -> Some (ren id, Rat.ofInt i)
                                            | _ -> None
                                        let pin =
                                            match c.Kind with
                                            | TExprBinOp (_, OpEq, l, r) -> pinOfLit l r |> Option.orElse (pinOfLit r l)
                                            | TExprBinOp (_, OpNeq, l, r) when negated -> pinOfLit l r |> Option.orElse (pinOfLit r l)
                                            | _ -> None
                                        pinOfKey[k] <- pin
                                    ask k [ 1; 0 ] assign |> Option.map (fun v -> (v = 1) <> negated)
                    // The places a case puts each number, and whether some
                    // number is at all of them.
                    let placesOf (assign: Map<string, int>) =
                        assign |> Map.toList |> List.choose (fun (k, v) ->
                            match placeOf.TryGetValue k with
                            | true, Against (term, _, at, isFloat, d, pin) -> Some (term, at, v, isFloat, d, pin)
                            | _ -> None)
                    let possible (assign: Map<string, int>) : bool =
                        let byTerm = placesOf assign |> List.groupBy (fun (t, _, _, _, _, _) -> t)
                        let consistent (term: string, places) =
                            let known = match signOf.TryGetValue term with | true, s -> [ (Rat.zero, s) ] | _ -> []
                            let ps = known @ (places |> List.map (fun (_, at, v, _, _, _) -> (at, v)))
                            ps |> List.forall (fun (c1, p1) ->
                                (not (notNegative.Contains term) || (let s = Rat.compare c1 Rat.zero in (s >= 0 || p1 = 1) && (s <> 0 || p1 >= 0)))
                                && ps |> List.forall (fun (c2, p2) ->
                                    match Rat.compare c1 c2 with
                                    | 0 -> p1 = p2
                                    // c1 < c2: at or above c2 is above c1, and at or below c1 is below c2.
                                    | s when s < 0 -> (p2 < 0 || p1 > 0) && (p1 > 0 || p2 < 0)
                                    | _ -> true))
                        // Of a sum type's tag tests at most one holds.
                        let tags =
                            assign |> Map.toList |> List.choose (fun (k, v) ->
                                let i = k.IndexOf ".__tag"
                                if v = 1 && i > 0 && k.Contains " OpEq " && k.Contains "s\"" then Some k else None)
                        let tagged = tags |> List.choose (fun k -> k.Split([| " OpEq " |], System.StringSplitOptions.None) |> Array.tryFind (fun s -> s.Contains ".__tag"))
                        (List.distinct tagged).Length = tagged.Length && byTerm |> List.forall consistent
                    // Do the two values agree, given the equations of the case?
                    let agree (assign: Map<string, int>) (a: Poly) (b: Poly) : bool =
                        let equations = placesOf assign |> List.choose (fun (_, at, v, isFloat, d, _) -> if v = 0 then d |> Option.map (fun d -> (Pn.add d (Pn.neg (Pn.constQ at)), isFloat && Rat.isZero at)) else None)
                        let d = if negate then Pn.add a b else Pn.add a (Pn.neg b)
                        let d = equations |> List.fold (fun d (eq, _) -> Pn.modulo reg eq d) d
                        // Two floats are equal here: a value that tells +0 from
                        // -0 is not decided, except one divided by what it
                        // holds as a factor (0 / 0 either way).
                        let equalFloats = mergedFloat || equations |> List.exists snd
                        let safe (p: Poly) =
                            p |> Seq.forall (fun (KeyValue (ms, _)) ->
                                ms |> List.forall (fun k ->
                                    if not (tellsZeros k) then true
                                    else
                                        match (if k.StartsWith "inv[" then reg.TryGetValue k else (false, Map.empty)) with
                                        | true, q when q.Count = 1 ->
                                            (match (Seq.head q).Key with
                                             | [ x ] when not (tellsZeros x) -> List.contains x ms
                                             | _ -> false)
                                        | _ -> false))
                        if equalFloats && not (safe a && safe b) then false
                        else Pn.vanishes reg d
                    let rec cases (assign: Map<string, int>) (depth: int) : bool =
                        budget <- budget - 1
                        if budget < 0 then false
                        elif not (possible assign) then true
                        else
                        // The pins of this case; two pins of one variable to
                        // different constants make it impossible (it holds vacuously).
                        let pinList =
                            (assign |> Map.toList |> List.choose (fun (k, v) ->
                                if v = 1 then (match pinOfKey.TryGetValue k with | true, Some p -> Some p | _ -> None) else None))
                            @ (placesOf assign |> List.choose (fun (_, _, v, _, _, pin) -> if v = 0 then pin else None))
                        let conflict =
                            pinList |> List.exists (fun (v, q) -> pinList |> List.exists (fun (w, q') -> v = w && q <> q'))
                        if conflict then true
                        else
                            let pins = Map.ofList pinList
                            missing <- None
                            let lhs = polyNormalFormWith (ctxOf (oracle id assign pins) pins) repOf bodyL
                            let rhs = polyNormalFormWith (ctxOf (oracle swap assign pins) pins) (swap >> repOf) bodyR
                            match lhs, rhs with
                            | Some a, Some b when agree assign a b -> true
                            | _ ->
                                match missing with
                                | Some (k, values) when depth < caseSplitFreeCap -> values |> List.forall (fun v -> cases (Map.add k v assign) (depth + 1))
                                | _ -> false
                    cases Map.empty 0)
    StackGuard.abstainWhenTooDeep run (fun () -> false)

/// The case split on one pair of a body (see above), the constructors of sum
/// types known through `tagsOf`.
let caseSplitLawWith (tagsOf: string -> string list) (inlineFn: IRId -> (IRId list * TypedExpr) option) (arrayKey: string -> IRId -> IRId)
                     (resolve: IRType -> IRType) (scalarParams: IRId list) (pi: IRId) (pj: IRId) (negate: bool) (body: TypedExpr) : bool =
    let swap (v: IRId) = if v = pi then pj elif v = pj then pi else v
    let canonP (v: IRId) = if v = pj then pi else v
    caseSplitCore 0 (nfPlain inlineFn arrayKey resolve tagsOf) scalarParams [ pi; pj ] swap canonP negate body body
let caseSplitLaw (inlineFn: IRId -> (IRId list * TypedExpr) option) (arrayKey: string -> IRId -> IRId)
                 (resolve: IRType -> IRType) (scalarParams: IRId list) (pi: IRId) (pj: IRId) (negate: bool) (body: TypedExpr) : bool =
    caseSplitLawWith (fun _ -> []) inlineFn arrayKey resolve scalarParams pi pj negate body

/// The plain context with the swap law of a cell kernel that has conditions
/// in it answered by the case split.
let private nfContext (inlineFn: IRId -> (IRId list * TypedExpr) option) (arrayKey: string -> IRId -> IRId)
                      (resolve: IRType -> IRType) (tagsOf: string -> string list) : NfCtx =
    let cellLaw (p: IRId) (q: IRId) (kbody: TypedExpr) : Parity option =
        let law neg = caseSplitLawWith tagsOf inlineFn arrayKey resolve [ p; q ] p q neg kbody
        if law false then Some PInv elif law true then Some PNeg else None
    { nfPlain inlineFn arrayKey resolve tagsOf with CellLaw = cellLaw }

/// The ring prover's verdict on each adjacent pair of `parms` (formalism 4,
/// "the ring normal form"): Some PInv / Some PNeg when the two expansions
/// agree / sum to zero, None when not proved. A body whose normal form is
/// ZERO satisfies both laws and is left to the tables (None). The body's own
/// normal form is computed once.
let ringPairLawsWith (tagsOf: string -> string list) (inlineFn: IRId -> (IRId list * TypedExpr) option) (arrayKey: string -> IRId -> IRId)
                     (resolve: IRType -> IRType)
                     (pairs: (IRId * IRId) list) (body: TypedExpr) : Parity option list =
    let ctx = nfContext inlineFn arrayKey resolve tagsOf
    let run () =
        let body = flattenBindings body
        // A quick refusal first: a body outside the fragment fails the same way
        // for every pair.
        match polyNormalFormWith ctx id body with
        | None -> pairs |> List.map (fun _ -> None)
        | Some _ ->
            pairs |> List.map (fun (pi, pj) ->
                if not (usesVar pi body && usesVar pj body) then None
                else
                    let swap (v: IRId) = if v = pi then pj elif v = pj then pi else v
                    let canon (v: IRId) = if v = pj then pi else v
                    match polyNormalFormWith { ctx with Canon = canon } id body, polyNormalFormWith { ctx with Canon = canon } swap body with
                    | Some p0, _ when p0.IsEmpty -> None
                    | Some p0, Some p1 ->
                        if (Pn.add p0 (Pn.neg p1)).IsEmpty then Some PInv
                        elif (Pn.add p0 p1).IsEmpty then Some PNeg
                        else None
                    | _ -> None)
    StackGuard.abstainWhenTooDeep run (fun () -> pairs |> List.map (fun _ -> None))

/// `ringPairLawsWith` with binder keys (every array its own identity).
let ringPairLaws (inlineFn: IRId -> (IRId list * TypedExpr) option)
                 (pairs: (IRId * IRId) list) (body: TypedExpr) : Parity option list =
    ringPairLawsWith (fun _ -> []) inlineFn (fun _ v -> v) id pairs body

/// Is body(y, x) equal to body(x, y) (or, under `negate`, to its negation) as
/// a RATIONAL FUNCTION: do the two agree once both stand over one common
/// denominator (`a / (a + b) - 0.5` is `(a - b) / (2 (a + b))`), and with
/// `sqrt(p)^2 = p`, `|p|^2 = p^2`? True wherever the two are finite; floats up
/// to rounding. Claims only: never a reorder licence, because moving a fold's
/// operands could meet a zero denominator the written order does not.
let rationalPairLaw (tagsOf: string -> string list) (inlineFn: IRId -> (IRId list * TypedExpr) option) (arrayKey: string -> IRId -> IRId)
                    (resolve: IRType -> IRType) (pi: IRId) (pj: IRId) (negate: bool) (body: TypedExpr) : bool =
    let run () =
        let body = flattenBindings body
        let swap (v: IRId) = if v = pi then pj elif v = pj then pi else v
        let canon (v: IRId) = if v = pj then pi else v
        let ctx = { nfContext inlineFn arrayKey resolve tagsOf with Canon = canon }
        match polyNormalFormWith ctx id body, polyNormalFormWith ctx swap body with
        | Some a, Some b -> Pn.vanishes ctx.Reg (if negate then Pn.add a b else Pn.add a (Pn.neg b))
        | _ -> false
    StackGuard.abstainWhenTooDeep run (fun () -> false)

/// ASSOCIATIVITY OF A FOLD KERNEL (ledger G444): the licence to reassociate a
/// fold needs f(f(a, b), c) = f(a, f(b, c)) besides commutativity. Judged
/// over the integers / reals, as the licensed-fold policy reads `+` and `*`
/// (rounding is not a counterexample): PROVED when the two are equal as
/// polynomials (the ring normal form, calls inlined through `inlineFn`), or
/// equal by cases on the order of a, b and c and the other conditions (the
/// case split: a maximum or a minimum by one comparison). Anything else is not
/// proved, and the fold keeps its ascending serial chain.
let proveFoldAssociative (inlineFn: IRId -> (IRId list * TypedExpr) option) (resolve: IRType -> IRType)
                         (p0: TypedParam) (p1: TypedParam) (body: TypedExpr) : FoldAssociativity =
    let run () =
      // A kernel that writes is never a reorder licence (its applications are
      // ordered side effects): nothing to prove.
      if exprMayWrite body then FoldAssocNotProved "associativity not judged: the kernel writes" else
        let body = claimForm body
        // The kernel is a function `fk` the normal form inlines at each use
        // (substituting arguments BEFORE an inner use is expanded, so a binder
        // of the body is never captured by a copy of itself).
        let fkId = System.Int32.MinValue + 8200
        let cId = System.Int32.MinValue + 8192
        let at (k: TypedExprKind) (t: IRType) : TypedExpr = mkTypedSpan k t body.Span
        // fk's own parameters are fresh ids, so an argument that reads a or b
        // is never renamed by the substitution of the other parameter.
        let (q0, q1) = (System.Int32.MinValue + 8210, System.Int32.MinValue + 8211)
        let fkBody =
            substVar p0.VarId (at (TExprVar (p0.Name, q0, None)) p0.Type) body
            |> Option.bind (substVar p1.VarId (at (TExprVar (p1.Name, q1, None)) p1.Type))
        let inl (id: IRId) =
            if id = fkId then fkBody |> Option.map (fun fb -> ([ q0; q1 ], fb)) else inlineFn id
        let fk = at (TExprVar ("__fold_kernel", fkId, None)) body.Type
        let app (args: TypedExpr list) = at (TExprApp (fk, args)) body.Type
        let a = at (TExprVar (p0.Name, p0.VarId, None)) p0.Type
        let b = at (TExprVar (p1.Name, p1.VarId, None)) p1.Type
        let c = at (TExprVar ("c", cId, None)) p1.Type
        let lhs = app [ app [ a; b ]; c ]
        let rhs = app [ a; app [ b; c ] ]
        let nf (x: TypedExpr) = polyNormalFormWith (nfPlain inl (fun _ v -> v) resolve (fun _ -> [])) id x
        let rec peelT (x: TypedExpr) =
            match x.Kind with
            | TExprBlock ([], Some y) | TExprCompute y | TExprPure y -> peelT y
            | _ -> x
        // A TUPLE-valued kernel (an accumulator of several statistics) is
        // associative exactly when every member of the composed kernel is
        // (G449): member k of f(f(a, b), c) against member k of f(a, f(b, c)).
        let members =
            match (peelT body).Kind with
            | TExprTuple es when not es.IsEmpty -> Some es
            | _ -> None
        let equalPolys (l: TypedExpr) (r: TypedExpr) =
            match nf l, nf r with
            | Some a, Some b -> (Pn.add a (Pn.neg b)).IsEmpty
            | _ -> false
        match members with
        | Some es ->
            let idx (x: TypedExpr) (k: int) (t: IRType) =
                at (TExprTupleIndex (x, at (TExprLit (LitInt (int64 k))) (IRTScalar ETInt64))) t
            if es |> List.mapi (fun k m -> equalPolys (idx lhs k m.Type) (idx rhs k m.Type)) |> List.forall id then
                FoldAssocProved "every member of f(f(a, b), c) equals that of f(a, f(b, c)) as polynomials (the ring normal form; floats up to rounding)"
            else FoldAssocNotProved "associativity not proved: a member of f(f(a, b), c) and of f(a, f(b, c)) are not equal as polynomials"
        | None ->
        match nf lhs, nf rhs with
        | Some l, Some r when (Pn.add l (Pn.neg r)).IsEmpty ->
            FoldAssocProved "f(f(a, b), c) and f(a, f(b, c)) are equal as polynomials (the ring normal form; floats up to rounding)"
        | _ ->
            // A scalar parameter (a generic one too: an array never reaches an
            // `if` condition) takes part in the orderings of the case split.
            let ordered (t: IRType) =
                match stripUnits (resolve t) with
                | ArrayElem _ | IRTTuple _ -> false
                | _ -> true
            let scalars = if ordered p0.Type && ordered p1.Type then [ p0.VarId; p1.VarId; cId ] else []
            if not scalars.IsEmpty && caseSplitCore 0 (nfPlain inl (fun _ v -> v) resolve (fun _ -> [])) scalars [] id id false lhs rhs then
                FoldAssocProved "f(f(a, b), c) and f(a, f(b, c)) are equal by cases on the order of a, b and c (a selection by comparison: a maximum or a minimum)"
            else FoldAssocNotProved "associativity not proved: f(f(a, b), c) and f(a, f(b, c)) are not equal as polynomials or by cases"
    StackGuard.abstainWhenTooDeep run (fun () -> FoldAssocNotProved "associativity not proved: a kernel body too deep to compose")

/// Deduce the swap parity of each ADJACENT parameter pair of a fixed-arity
/// kernel: n params yield n-1 entries (empty for arity < 2), matching the
/// Sn generator structure and the call site's consecutive-identity grouping
/// (H cap Stab). `resolver` supplies callee summaries (deduceSignParities).
///
/// A pair the tables leave at PBottom is put to the RING NORMAL FORM
/// (`ringPairLaws`, complete for the ring fragment): `a * b + a + b` is
/// commutative by associativity of `+`, which the node-by-node tables cannot
/// see. `inlineFn` is the checker's pure-function table (calls inline).
let deduceAdjacentPairs (inlineFn: IRId -> (IRId list * TypedExpr) option)
                        (resolver: IRId -> SignParity list option)
                        (parms: TypedParam list) (body: TypedExpr) : Parity list =
    match parms with
    | [] | [_] -> []
    | _ ->
        StackGuard.abstainWhenTooDeep
            (fun () ->
                let body = flattenBindings body
                let pairs = parms |> List.pairwise
                let tables = pairs |> List.map (fun (a, b) -> parityOf resolver a.VarId b.VarId body)
                if tables |> List.forall (fun p -> p <> PBottom) then tables
                else
                    let open' = List.zip pairs tables |> List.filter (fun (_, p) -> p = PBottom) |> List.map fst
                    let ring =
                        ringPairLaws inlineFn (open' |> List.map (fun (a, b) -> (a.VarId, b.VarId))) body
                        |> List.zip open' |> List.map (fun ((a, b), r) -> ((a.VarId, b.VarId), r)) |> Map.ofList
                    List.zip pairs tables
                    |> List.map (fun ((a, b), p) ->
                        if p <> PBottom then p
                        else
                            match Map.tryFind (a.VarId, b.VarId) ring with
                            | Some (Some law) -> law
                            | _ -> PBottom))
            (fun () -> parms |> List.pairwise |> List.map (fun _ -> PBottom))

/// The parity tables ALONE on one pair (no ring normal form): what makes a
/// proof MIRROR-EXACT -- the two orders are the same floating-point
/// computation -- as opposed to equal as polynomials. PBottom when too deep.
let tablesPairLaw (resolver: IRId -> SignParity list option) (pi: IRId) (pj: IRId) (body: TypedExpr) : Parity =
    StackGuard.abstainWhenTooDeep (fun () -> parityOf resolver pi pj (flattenBindings body)) (fun () -> PBottom)

/// SYNTACTIC: does `body` mention the binder `id`? (Conservative: a node kind
/// the walker does not model counts as a mention.)
let bodyReads (id: IRId) (body: TypedExpr) : bool = usesVar id (flattenBindings body)

// ---------------------------------------------------------------------------
// BIT-EXACT laws (the relative-action rule, formalism 8.3 "Relative views";
// TypeCheckInferApply.relativeActionIdentities is their one reader)
//
// The parity tables above answer laws that hold as VALUES up to the sign of
// a zero, away from one integer, and before contraction: `(-x) + (-y)` and
// `-(x + y)` are both +0 when x = -y, where the law wants -0; `(-x) / 2` is
// not `-(x / 2)` at the minimum integer, which is its own negation; and
// `a*a + b*b` contracted to `fma(a, a, b*b)` rounds a different product in
// each order. That is the right standard for a law a user CLAIMS. The
// relative-action rule DEDUCES a storage class from two laws nobody wrote,
// and half the cells are then never evaluated, so it asks for more: the
// kernel is written in a small CLOSED LANGUAGE that cannot fail, force a
// deferred value or diverge, and inside it the two evaluations are the same
// machine computation, or differ by sign flips that every operation on the
// way carries exactly, with or without FMA contraction. Each judgment is a
// closed world: a node kind it does not list answers "no".
// ---------------------------------------------------------------------------

/// The arithmetic a node's type computes in: wrapping integers (a ring, so
/// every polynomial law is exact), binary floats (a sign-symmetric product,
/// quotient and FMA, and a sum whose sign law fails at a cancellation), or
/// neither known (complex included: its product is a sum of products).
type private ExactNum = XInt | XFloat | XOther

let private exactNumOf (resolve: IRType -> IRType) (t: IRType) : ExactNum =
    let rec go (fuel: int) (t: IRType) =
        if fuel = 0 then XOther else
        match stripUnits (resolve t) with
        | IRTIdxTagged (inner, _) -> go (fuel - 1) inner
        | IRTScalar (ETInt32 | ETInt64) -> XInt
        | IRTScalar (ETFloat32 | ETFloat64) -> XFloat
        | ArrayElem at -> go (fuel - 1) at.ElemType
        | _ -> XOther
    go 8 t

/// The arithmetic of a NODE: its resolved type, or -- a kernel is judged
/// before its body is re-stamped, so a node's own type can still be open --
/// read off its operands, down to `typeOfVar` (a parameter's operand element
/// type) and the literals. Nothing converts implicitly, so `l + r`, `l * r`
/// and `l / r` compute in the arithmetic both operands have.
let rec private exactNumOfNode (resolve: IRType -> IRType) (typeOfVar: IRId -> IRType option) (e: TypedExpr) : ExactNum =
    let numOf = exactNumOfNode resolve typeOfVar
    match exactNumOf resolve e.Type with
    | XOther ->
        (match e.Kind with
         | TExprVar (_, id, _) ->
             (match typeOfVar id with
              | Some t -> exactNumOf resolve t
              | None -> XOther)
         | TExprLit (LitInt _) -> XInt
         | TExprLit (LitFloat _) -> XFloat
         | TExprBinOp (BinOpMode.Elementwise, (OpAdd | OpSub | OpMul | OpDiv), l, r) ->
             (match numOf l, numOf r with
              | a, b when a = b -> a
              | _ -> XOther)
         | TExprUnaryOp ((OpNeg | OpMath "abs"), x) | TExprArrayNegate x | TExprCompute x | TExprPure x
         | TExprBlock ([], Some x) | TExprReduce (x, _, _) -> numOf x
         | _ -> XOther)
    | known -> known

/// THE CLOSED KERNEL LANGUAGE of the relative-action rule, judged on the body
/// AS WRITTEN (before any binding is inlined, so an unused binding counts):
/// integer and float literals; the kernel's parameters; a `let` and the name
/// it binds; a captured variable whose type is a real SCALAR number (a scalar
/// `let` is evaluated at its let: reading it forces nothing); elementwise
/// `+`, `-`, `*`, `/`; unary minus and `abs`; whole-array negation; and a
/// two-operand `prodsum`. No call (a callee can diverge or fail), no captured
/// array (it can be a deferred map whose forcing fails), no `if`, `match`,
/// index, fold with a kernel, outer `[op]` (exchanging its operands
/// transposes the result) or block statement. Whether an integer `/` may
/// stay is the caller's failure judgment, not this one's.
let exactKernelLanguage (resolve: IRType -> IRType) (parms: IRId list) (body: TypedExpr) : bool =
    let scalarNumber (t: IRType) =
        let rec go (fuel: int) (t: IRType) =
            fuel > 0
            && (match stripUnits (resolve t) with
                | IRTIdxTagged (inner, _) -> go (fuel - 1) inner
                | IRTScalar (ETInt32 | ETInt64 | ETFloat32 | ETFloat64) -> true
                | _ -> false)
        go 8 t
    let rec ok (bound: Set<IRId>) (e: TypedExpr) : bool =
        StackGuard.check "type checking" e.Span
        match e.Kind with
        | TExprLit (LitInt _ | LitFloat _) -> true
        | TExprVar (_, id, _) -> bound.Contains id || scalarNumber e.Type
        | TExprBinOp (BinOpMode.Elementwise, (OpAdd | OpSub | OpMul | OpDiv), l, r) -> ok bound l && ok bound r
        | TExprUnaryOp ((OpNeg | OpMath "abs"), x) | TExprArrayNegate x
        | TExprCompute x | TExprPure x | TExprBlock ([], Some x) -> ok bound x
        | TExprProdSum [ x; y ] -> ok bound x && ok bound y
        | TExprLet (_, id, v, b) -> ok bound v && ok (bound.Add id) b
        | _ -> false
    StackGuard.abstainWhenTooDeep (fun () -> ok (Set.ofList parms) body) (fun () -> false)

/// Extra syntax for the strict float law only. Check every statement BEFORE
/// flattening (including unused ones). The final expression still has to be
/// in the closed language, and floatPairLaw checks the substituted divisor.
let floatDivisorBlock (resolve: IRType -> IRType) (parms: IRId list) (body: TypedExpr) =
    let rec unsigned (e: TypedExpr) =
        StackGuard.check "type checking" e.Span
        match e.Kind with
        | TExprUnaryOp (OpNeg, x) -> unsigned x
        | _ -> e.Kind
    let local (bound: Set<IRId>) e =
        match unsigned e with
        | TExprVar (_, id, _) -> bound.Contains id
        | _ -> false
    let rec check bound stmts (result: TypedExpr) =
        StackGuard.check "type checking" result.Span
        match stmts with
        | TStmtLet b :: rest when not b.IsLetMut && b.Destructure = DSPositional
                                  && b.SubBindings.IsEmpty && b.PostChecks.IsEmpty
                                  && (match unsigned b.Value with
                                      | TExprLit (LitFloat _) -> true
                                      | _ -> local bound b.Value) ->
            check (Set.add b.VarId bound) rest result
        | [] ->
            match result.Kind with
            | TExprBinOp (BinOpMode.Elementwise, OpDiv, _, d) when local bound d ->
                exactKernelLanguage resolve (Set.toList bound @ parms) result
            | _ -> false
        | _ -> false
    match body.Kind with
    | TExprBlock (_ :: _ as stmts, Some result) ->
        StackGuard.abstainWhenTooDeep (fun () -> check Set.empty stmts result) (fun () -> false)
    | _ -> false

/// Are `l` and `r` (closed language, bindings inlined) EXACT MIRRORS under
/// the exchange of `pi` and `pj`: does `l` evaluated at (y, x) give the bits
/// `r` gives at (x, y)? `l` and `r` are two different sites of the kernel's
/// code, so the answer may rest on no choice a compiler makes per site.
///   * Over INTEGERS (a ring, nothing is rounded): the same tree with the
///     parameters exchanged, up to exchanging the operands of `+` and `*`.
///   * Over FLOATS: the same, but with NO sum or difference anywhere in
///     either tree -- a float sum beside a product may be contracted to an
///     FMA at one site and not at the other, or round a different product
///     (`a*a + b*b` as `fma(a, a, b*b)`); products, quotients, unary minus
///     and `abs` leave a compiler nothing to choose, and `x * y` is `y * x`.
/// Stricter than `mirrorEq`, which commutes float sums at every depth
/// (`(a*a + b*b) * (a*a + b*b)`, a Codex review witness) and knows no
/// arithmetic. Any other arithmetic (complex, unknown) mirrors nothing.
let private exactMirror (numOf: TypedExpr -> ExactNum) (pi: IRId) (pj: IRId) (l: TypedExpr) (r: TypedExpr) : bool =
    let rec strip (e: TypedExpr) =
        match e.Kind with
        | TExprCompute x | TExprPure x | TExprBlock ([], Some x) -> strip x
        | _ -> e
    let rec xm (l: TypedExpr) (r: TypedExpr) : bool =
        StackGuard.check "type checking" l.Span
        let (l, r) = (strip l, strip r)
        match l.Kind, r.Kind with
        | TExprVar (_, idL, _), TExprVar (_, idR, _) ->
            (idL = pi && idR = pj) || (idL = pj && idR = pi) || (idL = idR && idL <> pi && idL <> pj)
        | TExprLit a, TExprLit b -> a = b
        | TExprBinOp (BinOpMode.Elementwise, oA, lA, rA), TExprBinOp (BinOpMode.Elementwise, oB, lB, rB) when oA = oB ->
            (match oA, numOf l, numOf r with
             // Integers: every ring identity is exact.
             | (OpAdd | OpMul), XInt, XInt -> (xm lA lB && xm rA rB) || (xm lA rB && xm rA lB)
             | OpSub, XInt, XInt -> xm lA lB && xm rA rB
             // Floats: no sum or difference inside a mirror pair.
             | OpMul, XFloat, XFloat -> (xm lA lB && xm rA rB) || (xm lA rB && xm rA lB)
             | OpDiv, XFloat, XFloat -> xm lA lB && xm rA rB
             | _ -> false)
        | TExprUnaryOp (oA, x), TExprUnaryOp (oB, y) when oA = oB && (oA = OpNeg || oA = OpMath "abs") -> xm x y
        | TExprArrayNegate x, TExprArrayNegate y -> xm x y
        | _ -> false
    xm l r

/// Is `body` (in the closed language, bindings inlined, a prodsum read as its
/// fold) with the parameters `pi` and `pj` exchanged THE SAME MACHINE
/// COMPUTATION as `body`? A node is invariant when it reads neither
/// parameter; when it is a PRODUCT whose operands are exact mirrors
/// (exactMirror: x * y against y * x is one multiplication, and one FMA step
/// when a parent sum contracts it -- fma is symmetric in its two factors);
/// when it is a SUM of two exact mirrors over INTEGERS; or when every operand
/// is invariant (each site then sees the same values, or its two factors
/// exchanged, in both orders).
let exactSwapInvariant (resolve: IRType -> IRType) (typeOfVar: IRId -> IRType option)
                       (pi: IRId) (pj: IRId) (body: TypedExpr) : bool =
    let uses (e: TypedExpr) = usesVar pi e || usesVar pj e
    let numOf = exactNumOfNode resolve typeOfVar
    let mirror = exactMirror numOf pi pj
    let rec inv (e: TypedExpr) : bool =
        StackGuard.check "type checking" e.Span
        if not (uses e) then true else
        match e.Kind with
        | TExprBinOp (BinOpMode.Elementwise, OpMul, l, r) when numOf e <> XOther && mirror l r -> true
        | TExprBinOp (BinOpMode.Elementwise, OpAdd, l, r) when numOf e = XInt && mirror l r -> true
        | TExprBinOp (BinOpMode.Elementwise, (OpAdd | OpSub | OpMul | OpDiv), l, r) -> inv l && inv r
        | TExprUnaryOp ((OpNeg | OpMath "abs"), x) | TExprArrayNegate x
        | TExprCompute x | TExprPure x | TExprBlock ([], Some x) -> inv x
        | TExprReduce (arr, { Kind = TExprSection OpAdd }, None) -> inv arr
        | _ -> false
    StackGuard.abstainWhenTooDeep (fun () -> inv (flattenBindings body)) (fun () -> false)

/// What `body` (in the closed language, a prodsum read as its fold) does, BIT
/// FOR BIT, when EVERY parameter in `ids` is negated at once: unchanged
/// (SEven), negated (SOdd), or no law (SUnknown). The rules, each exact in
/// the arithmetic it names, with or without FMA contraction:
///   * a subtree reading no tracked parameter is unchanged; a tracked
///     parameter is negated;
///   * unchanged operands give an unchanged result under any operation;
///   * `*` multiplies the two signs over INTEGERS and FLOATS (the sign of a
///     float product is the XOR of its operands' signs, zeros and infinities
///     included, inside an FMA too; integers are a ring) -- not over complex
///     numbers, whose product is a sum of products;
///   * `/` does the same over FLOATS only -- an integer quotient of a negated
///     operand is not the negated quotient at the minimum integer;
///   * `+` / `-` of two negated operands is negated over INTEGERS only -- a
///     float sum that cancels is +0 under either sign;
///   * unary minus and whole-array negation carry the sign; `abs` of a
///     negated operand is unchanged;
///   * the `(+)` fold of a prodsum carries a negation over INTEGERS only.
let exactJointSign (resolve: IRType -> IRType) (typeOfVar: IRId -> IRType option) (ids: IRId list) (body: TypedExpr) : SignParity =
    let uses (e: TypedExpr) = ids |> List.exists (fun id -> usesVar id e)
    let numOf = exactNumOfNode resolve typeOfVar
    let rec sign (e: TypedExpr) : SignParity =
        StackGuard.check "type checking" e.Span
        if not (uses e) then SEven else
        match e.Kind with
        | TExprVar (_, id, _) -> if List.contains id ids then SOdd else SEven
        | TExprBinOp (BinOpMode.Elementwise, op, l, r) ->
            let product (a: SignParity) (b: SignParity) =
                match a, b with
                | SEven, SEven | SOdd, SOdd -> SEven
                | SOdd, SEven | SEven, SOdd -> SOdd
                | _ -> SUnknown
            (match op, sign l, sign r with
             | (OpAdd | OpSub | OpMul | OpDiv), SEven, SEven -> SEven
             | OpMul, a, b when numOf e <> XOther -> product a b
             | OpDiv, a, b when numOf e = XFloat -> product a b
             | (OpAdd | OpSub), SOdd, SOdd when numOf e = XInt -> SOdd
             | _ -> SUnknown)
        | TExprUnaryOp (op, x) ->
            (match op, sign x with
             | (OpNeg | OpMath "abs"), SEven -> SEven
             | OpNeg, SOdd -> SOdd
             | OpMath "abs", SOdd -> SEven
             | _ -> SUnknown)
        | TExprArrayNegate x | TExprCompute x | TExprPure x | TExprBlock ([], Some x) -> sign x
        | TExprReduce (arr, { Kind = TExprSection OpAdd }, None) ->
            (match sign arr with
             | SEven -> SEven
             | SOdd when numOf e = XInt -> SOdd
             | _ -> SUnknown)
        | _ -> SUnknown
    StackGuard.abstainWhenTooDeep (fun () -> sign (flattenBindings body)) (fun () -> SUnknown)

/// Is the DIAGONAL of the pair space over a stable array and its negation
/// the stored zero: is `body` with `pb` read as `-pa` the ZERO POLYNOMIAL?
/// (The relative-action rule's antisymmetric result stores a strict triangle
/// and reads its diagonal as 0, so the cell nobody evaluates must be 0, not
/// merely its own negation -- the minimum integer is that too.) Judged in a
/// fragment where a polynomial identity over the integers IS an identity of
/// the machine: every node computes in wrapping integers (a commutative
/// ring), and the body is integer literals, variables, `+`, `-`, `*` and
/// unary minus, bindings inlined. No quotient, `abs`, fold or float: any
/// other node answers "no". The normal form is a map from monomials to
/// integer coefficients; a body past `diagonalTermCap` terms answers "no".
let diagonalTermCap = 256

let exactDiagonalZero (resolve: IRType -> IRType) (typeOfVar: IRId -> IRType option)
                      (pa: IRId) (pb: IRId) (body: TypedExpr) : bool =
    let numOf = exactNumOfNode resolve typeOfVar
    // A monomial: its variables with their exponents, ascending by id.
    let rec mmul (x: (IRId * int) list) (y: (IRId * int) list) : (IRId * int) list =
        match x, y with
        | [], m | m, [] -> m
        | (i, a) :: xs, (j, b) :: ys ->
            if i = j then (i, a + b) :: mmul xs ys
            elif i < j then (i, a) :: mmul xs y
            else (j, b) :: mmul x ys
    let padd (p: Map<(IRId * int) list, bigint>) (q: Map<(IRId * int) list, bigint>) =
        (p, q) ||> Map.fold (fun acc m c ->
            let s = (Map.tryFind m acc |> Option.defaultValue bigint.Zero) + c
            if s.IsZero then Map.remove m acc else Map.add m s acc)
    let pneg (p: Map<(IRId * int) list, bigint>) = p |> Map.map (fun _ c -> -c)
    let pmul (p: Map<(IRId * int) list, bigint>) (q: Map<(IRId * int) list, bigint>) =
        (Map.empty, p) ||> Map.fold (fun acc m1 c1 ->
            (acc, q) ||> Map.fold (fun acc m2 c2 -> padd acc (Map.ofList [ (mmul m1 m2, c1 * c2) ])))
    let small (p: Map<(IRId * int) list, bigint>) = if p.Count > diagonalTermCap then None else Some p
    let rec poly (e: TypedExpr) : Map<(IRId * int) list, bigint> option =
        StackGuard.check "type checking" e.Span
        if numOf e <> XInt then None else
        match e.Kind with
        | TExprLit (LitInt n) -> Some (if n = 0L then Map.empty else Map.ofList [ ([], bigint n) ])
        | TExprVar (_, id, _) ->
            if id = pb then Some (Map.ofList [ ([ (pa, 1) ], bigint.MinusOne) ])
            else Some (Map.ofList [ ([ (id, 1) ], bigint.One) ])
        | TExprBinOp (BinOpMode.Elementwise, ((OpAdd | OpSub | OpMul) as op), l, r) ->
            (match poly l, poly r with
             | Some p, Some q ->
                 small (match op with
                        | OpAdd -> padd p q
                        | OpSub -> padd p (pneg q)
                        | _ -> pmul p q)
             | _ -> None)
        | TExprUnaryOp (OpNeg, x) -> poly x |> Option.map pneg
        | TExprCompute x | TExprPure x | TExprBlock ([], Some x) -> poly x
        | _ -> None
    StackGuard.abstainWhenTooDeep
        (fun () -> match poly (flattenBindings body) with Some p -> p.IsEmpty | None -> false)
        (fun () -> false)

/// What a kernel of two FLOAT cells is under the exchange and the joint
/// negation of its two parameters (`floatPairLaw`).
type FloatPairLaw =
    { /// The body with its parameters exchanged is the body, up to the order
      /// of the two operands of a `+` or a `*`.
      Commutes: bool
      /// Negating both parameters leaves the value (SEven) or negates it
      /// (SOdd), up to the sign of a zero.
      JointSign: SignParity
      /// k(x, -x) is a zero whenever it is a number.
      DiagonalZero: bool }

/// Resolve a prefix of signed floating literals for the law query only
/// (BladeLiteralUses.prefix_substitution). The general let reducer limits
/// duplication by size. Here every binding is a linear chain of signs over
/// one literal or earlier binder. Each read shares that immutable tree.
/// Keep the signs for structural comparison. Do not fold them by parity.
/// The application still checks syntax and effects on the original body.
let private floatLawBody (body: TypedExpr) =
    let rec literal locals (e: TypedExpr) =
        StackGuard.check "type checking" e.Span
        match e.Kind with
        | TExprLit (LitFloat _) -> Some e
        | TExprVar (_, id, _) -> Map.tryFind id locals
        | TExprUnaryOp (OpNeg, x) ->
            literal locals x |> Option.map (fun arg -> { e with Kind = TExprUnaryOp (OpNeg, arg) })
        | _ -> None
    let rec collect locals (e: TypedExpr) =
        StackGuard.check "type checking" e.Span
        match e.Kind with
        | TExprLet (_, id, v, rest) ->
            match literal locals v with
            | Some value -> collect (Map.add id value locals) rest
            | None -> None
        | TExprBlock (stmts, Some result) -> block locals stmts result
        | _ -> Some (locals, e)
    and block locals stmts (result: TypedExpr) =
        StackGuard.check "type checking" result.Span
        match stmts with
        | [] -> collect locals result
        | TStmtLet b :: rest when not b.IsLetMut && b.Destructure = DSPositional
                                  && b.SubBindings.IsEmpty && b.PostChecks.IsEmpty ->
            match literal locals b.Value with
            | Some value -> block (Map.add b.VarId value locals) rest result
            | None -> None
        | _ -> None
    match collect Map.empty body with
    | Some (locals, result) when not locals.IsEmpty ->
        // Substitute only in the decision fragment. Unsupported nodes stay
        // opaque to the law. IDs are unique even when a name is shadowed.
        let rec visit (e: TypedExpr) =
            StackGuard.check "type checking" e.Span
            match e.Kind with
            | TExprVar (_, id, _) -> Map.tryFind id locals |> Option.defaultValue e
            | TExprBinOp (m, op, l, r) -> { e with Kind = TExprBinOp (m, op, visit l, visit r) }
            | TExprUnaryOp (op, x) -> { e with Kind = TExprUnaryOp (op, visit x) }
            | TExprCompute x -> { e with Kind = TExprCompute (visit x) }
            | TExprPure x -> { e with Kind = TExprPure (visit x) }
            | TExprBlock ([], Some x) -> { e with Kind = TExprBlock ([], Some (visit x)) }
            | _ -> e
        visit (flattenBindings result)
    | _ -> flattenBindings body

/// THE PAIR LAW OF A KERNEL OF TWO FLOAT CELLS, read off its tree (owner
/// ruling 2026-12-21: a deduced antisymmetric result over floats need not
/// reproduce the dense form at the ulp level). The exact judgments above
/// answer "one machine computation, bit for bit, whatever a compiler
/// contracts", which no float sum of two mirror terms is. This one allows the
/// one difference of the two the ruling allows: THE SIGN OF A ZERO (a
/// cancelled sum is +0 under either sign). The other, contraction rounding,
/// it leaves no room for (NOTHING TO CONTRACT below). It proves
/// nothing by algebra: no association is moved and nothing is cancelled, so
/// an intermediate that overflows or absorbs in one order does in the other
/// (a Codex review of a first version, which compared polynomials over the
/// reals, found both: `((a + 1e308) + b) - 1e308` is a real polynomial that
/// is commutative, odd and zero on the diagonal, and overflows on it; and a
/// divisor `((a + 1.0) - a) + 1.0` is the real constant 2 and the float 1).
///   * FRAGMENT: every node computes in floats; float literals, variables,
///     `+`, `-`, `*`, unary minus, `abs`, bindings inlined; `/` only by a
///     NON-ZERO LITERAL -- a divisor that reads a parameter turns the sign
///     of a zero into the sign of an infinity, and one that is a capture can
///     be zero. Anything else answers None.
///   * NOTHING TO CONTRACT: below a `+` or `-` stand only the two
///     parameters, literals, and sums, negations and `abs` of them -- no `*`
///     or `/`, no capture, no `x + x` (a product may stand above a sum:
///     `c * (a + b)`, `(a + b) * abs(a * b)`). A fused multiply-add needs a
///     product feeding a sum, so such a kernel, evaluated as written on
///     rounded cells, has ONE value, and no model of what a compiler
///     contracts inside it is needed. (What a build may still fuse at the
///     kernel's EDGES is not excluded by this: docs/proofs.md,
///     BladeFloatMirror, "What is proved, and what is not".) A first cut admitted sums of products and
///     listed the contractions (a product, or a negated one, fused into its
///     sum); three Codex passes kept finding spellings a compiler
///     simplifies exactly and then fuses outside the list (`-(-(a * c)) +
///     ..`, `x / 2.0 + c`, `(a * c) * 1.0 + ..`, `l - (-(a * c))`, `abs(a *
///     a) + ..`). `a * a * a + b * b * b` therefore stays dense until such
///     a kernel can be evaluated with contraction off.
///   * THE MODEL is proofs/BladeFloatMirror.v (`plain_antisymmetric_cell`,
///     `plain_diagonal`): under these judgments the value stored for a cell
///     is, up to the sign of a zero, THE value of the mirrored dense cell,
///     at every input; and the diagonal is a zero unless an intermediate
///     overflowed, when it is not a number (which is no Blade value). No
///     error bound is assumed.
///   * COMMUTES: node for node, the exchanged tree is the tree with the two
///     operands of some `+` and `*` in the other order -- each such node
///     computes the same two values, so without contraction the two orders
///     are the same bits.
///   * JOINT SIGN: a parameter is odd; a subtree reading neither is even;
///     `+` / `-` of two terms of one parity keeps it (a cancelled odd sum is
///     +0 under both signs: the sign of a zero); `*` and `/` multiply the
///     parities exactly; unary minus keeps it; `abs` is even.
///   * DIAGONAL: k(x, -x) is a zero, or not a number, when the body is a
///     sum `l + r` of a jointly ODD term and its exchange (r at (x, -x) is l
///     at (-x, x), the negation of l at (x, -x)); a product with such a
///     factor; a sum or difference of two such; such a term negated, under
///     `abs`, or divided by a literal. Under contraction a diagonal of
///     products may be a rounding residue instead of 0: the allowed
///     difference, which nothing here can enlarge (no divisor can be zero).
let floatPairLaw (resolve: IRType -> IRType) (typeOfVar: IRId -> IRType option)
                 (pa: IRId) (pb: IRId) (body: TypedExpr) : FloatPairLaw option =
    let numOf = exactNumOfNode resolve typeOfVar
    let reads (e: TypedExpr) = usesVar pa e || usesVar pb e
    let rec strip (e: TypedExpr) =
        match e.Kind with
        | TExprCompute x | TExprPure x | TExprBlock ([], Some x) -> strip x
        | _ -> e
    let rec nonZeroLiteral (e: TypedExpr) =
        StackGuard.check "type checking" e.Span
        match (strip e).Kind with
        | TExprLit (LitFloat c) -> litAtWidth (resolve e.Type) c <> 0.0 && float (float32 c) <> 0.0
        | TExprUnaryOp (OpNeg, x) -> nonZeroLiteral x
        | _ -> false
    // The same value by its tree: node for node, the two operands of a `+`
    // or a `*` in either order (a compiler numbers `a + b` and `b + a` as
    // one value).
    let rec identical (l: TypedExpr) (r: TypedExpr) : bool =
        let (l, r) = (strip l, strip r)
        match l.Kind, r.Kind with
        | TExprVar (_, idL, _), TExprVar (_, idR, _) -> idL = idR
        | TExprLit x, TExprLit y -> x = y
        | TExprBinOp (BinOpMode.Elementwise, oA, lA, rA), TExprBinOp (BinOpMode.Elementwise, oB, lB, rB) ->
            oA = oB
            && ((identical lA lB && identical rA rB)
                || ((oA = OpAdd || oA = OpMul) && identical lA rB && identical rA lB))
        | TExprUnaryOp (oA, x), TExprUnaryOp (oB, y) -> oA = oB && identical x y
        | _ -> false
    // A term with its unary minuses counted off: (negated an odd number of
    // times?, what is under them).
    let rec signedCore (neg: bool) (e: TypedExpr) : bool * TypedExpr =
        match (strip e).Kind with
        | TExprUnaryOp (OpNeg, x) -> signedCore (not neg) x
        | _ -> (neg, strip e)
    // `l + r` or `l - r` that IS x + x once its signs are counted (`a + a`,
    // `a - (-a)`, `a + -(-a)`, `(a + b) + (b + a)`): gcc rewrites a doubling
    // as `2 * x` and may fuse that into the sum around it, which differs
    // from the sum as written only where the doubling overflows. A guard,
    // not a proof that no compiler finds another doubling: that case is the
    // stated overflow exception of the claim.
    let doubles (subtract: bool) (l: TypedExpr) (r: TypedExpr) : bool =
        let (nl, cl) = signedCore false l
        let (nr, cr) = signedCore subtract r
        nl = nr && identical cl cr
    // An operand of a sum holds no `*` or `/` and no CAPTURE: only the two
    // parameters, literals, and sums, negations and `abs` of them. A capture
    // can be a product at its own binding (`let c = d * e`), which a build
    // may fuse into this sum past the binding (Codex review: `fma(d, e, 1)`
    // where `c + 1` was written). (The fragment's node kinds are listed; any
    // other node answers false, and inFragment refuses it too.)
    let rec productFree (e: TypedExpr) : bool =
        match (strip e).Kind with
        | TExprLit _ -> true
        | TExprVar (_, id, _) -> id = pa || id = pb
        | TExprBinOp (BinOpMode.Elementwise, ((OpAdd | OpSub) as op), l, r) ->
            productFree l && productFree r && not (doubles (op = OpSub) l r)
        | TExprUnaryOp ((OpNeg | OpMath "abs"), x) -> productFree x
        | _ -> false
    let rec inFragment (e: TypedExpr) : bool =
        StackGuard.check "type checking" e.Span
        numOf e = XFloat
        && (match (strip e).Kind with
            | TExprLit (LitFloat _) | TExprVar _ -> true
            | TExprBinOp (BinOpMode.Elementwise, ((OpAdd | OpSub) as op), l, r) ->
                inFragment l && inFragment r && productFree l && productFree r && not (doubles (op = OpSub) l r)
            | TExprBinOp (BinOpMode.Elementwise, OpMul, l, r) -> inFragment l && inFragment r
            | TExprBinOp (BinOpMode.Elementwise, OpDiv, l, r) -> inFragment l && nonZeroLiteral r
            | TExprUnaryOp ((OpNeg | OpMath "abs"), x) -> inFragment x
            | _ -> false)
    // `r` is `l` with the two parameters exchanged, up to the operand order
    // of `+` and `*`.
    let rec exchanged (l: TypedExpr) (r: TypedExpr) : bool =
        let (l, r) = (strip l, strip r)
        match l.Kind, r.Kind with
        | TExprVar (_, idL, _), TExprVar (_, idR, _) ->
            (idL = pa && idR = pb) || (idL = pb && idR = pa) || (idL = idR && idL <> pa && idL <> pb)
        | TExprLit x, TExprLit y -> x = y
        | TExprBinOp (BinOpMode.Elementwise, oA, lA, rA), TExprBinOp (BinOpMode.Elementwise, oB, lB, rB) when oA = oB ->
            (match oA with
             | OpAdd | OpMul -> (exchanged lA lB && exchanged rA rB) || (exchanged lA rB && exchanged rA lB)
             | OpSub | OpDiv -> exchanged lA lB && exchanged rA rB
             | _ -> false)
        | TExprUnaryOp (oA, x), TExprUnaryOp (oB, y) when oA = oB -> exchanged x y
        | _ -> false
    let rec parity (e: TypedExpr) : SignParity =
        if not (reads e) then SEven else
        let e = strip e
        let product (x: SignParity) (y: SignParity) =
            match x, y with
            | SEven, SEven | SOdd, SOdd -> SEven
            | SOdd, SEven | SEven, SOdd -> SOdd
            | _ -> SUnknown
        match e.Kind with
        | TExprVar (_, id, _) -> if id = pa || id = pb then SOdd else SEven
        | TExprBinOp (BinOpMode.Elementwise, (OpAdd | OpSub), l, r) ->
            (match parity l, parity r with
             | SEven, SEven -> SEven
             | SOdd, SOdd -> SOdd
             | _ -> SUnknown)
        | TExprBinOp (BinOpMode.Elementwise, (OpMul | OpDiv), l, r) -> product (parity l) (parity r)
        | TExprUnaryOp (OpNeg, x) -> parity x
        | TExprUnaryOp (OpMath "abs", x) -> (match parity x with SUnknown -> SUnknown | _ -> SEven)
        | _ -> SUnknown
    let rec zeroOnDiagonal (e: TypedExpr) : bool =
        let e = strip e
        match e.Kind with
        | TExprBinOp (BinOpMode.Elementwise, OpAdd, l, r) ->
            (exchanged l r && parity l = SOdd) || (zeroOnDiagonal l && zeroOnDiagonal r)
        | TExprBinOp (BinOpMode.Elementwise, OpSub, l, r) -> zeroOnDiagonal l && zeroOnDiagonal r
        | TExprBinOp (BinOpMode.Elementwise, OpMul, l, r) -> zeroOnDiagonal l || zeroOnDiagonal r
        | TExprBinOp (BinOpMode.Elementwise, OpDiv, l, _) -> zeroOnDiagonal l
        | TExprUnaryOp ((OpNeg | OpMath "abs"), x) -> zeroOnDiagonal x
        | _ -> false
    let law () =
        let body = floatLawBody body
        if not (inFragment body) then None
        else Some { Commutes = exchanged body body; JointSign = parity body; DiagonalZero = zeroOnDiagonal body }
    StackGuard.abstainWhenTooDeep law (fun () -> None)

/// Which deduction proved a claimed pair: the parity tables (MIRROR-EXACT:
/// both orders are the same floating-point computation), the ring normal
/// form (EQUAL AS POLYNOMIALS), the TRANSPOSED law proved from the kernel's
/// own law (the kernel proof inside), or a CASE SPLIT on the order of the
/// parameters.
type ProofKind =
    | ProofMirror
    | ProofRing
    /// Equal as rational functions, over one common denominator.
    | ProofRational
    | ProofTransposed of kernel: ProofKind
    | ProofCases

/// THE TRANSPOSED LAW FROM THE KERNEL. When the body is an outer product
/// `method_for(.., x, .., y, ..) <@> k` with the swapped pair each exactly
/// one operand, at one depth, and neither the kernel nor any other operand
/// reads them, then f(y, x) = (f(x, y) with the two axis groups exchanged)
/// exactly when k is commutative in its two parameters at those positions:
/// f(y, x)[i, j] = k(y_i, x_j) and the exchanged f(x, y)[i, j] = k(x_j, y_i).
/// Likewise anticomm from an anticommutative kernel (the diagonal law then
/// follows). `rankOf` is each parameter's sample rank.
let transposedKernelLaw (inlineFn: IRId -> (IRId list * TypedExpr) option) (resolver: IRId -> SignParity list option)
                        (rankOf: IRId -> int option) (pi: IRId) (pj: IRId) (negate: bool) (body: TypedExpr) : ProofKind option =
    let run () =
        let wanted = if negate then PNeg else PInv
        let rec peel (x: TypedExpr) =
            match x.Kind with
            | TExprCompute y | TExprPure y | TExprBlock ([], Some y) -> peel y
            | _ -> x
        match (peel (flattenBindings body)).Kind with
        | TExprApply info when not info.IsComposeApply && info.SharedIndexTypes.IsEmpty
                               && info.Arrays.Length >= 2 && info.KernelInputRanks.Length = info.Arrays.Length ->
            let ops = info.Arrays
            let isVar (id: IRId) (op: TypedExpr) = match op.Kind with TExprVar (_, v, _) -> v = id | _ -> false
            let posOf (id: IRId) =
                match ops |> List.indexed |> List.filter (fun (_, op) -> isVar id op) with
                | [ (k, _) ] -> Some k
                | _ -> None
            match posOf pi, posOf pj with
            | Some kp, Some kq ->
                let othersClean =
                    ops |> List.indexed |> List.forall (fun (k, op) ->
                        k = kp || k = kq || not (usesVar pi op || usesVar pj op))
                let depth (k: int) (id: IRId) = rankOf id |> Option.map (fun r -> r - info.KernelInputRanks[k])
                let sameDepth =
                    match depth kp pi, depth kq pj with
                    | Some a, Some b -> a = b && a > 0
                    | _ -> false
                if not (othersClean && sameDepth) then None
                else
                    let kernelLaw (ps: IRId list) (kbody: TypedExpr) =
                        if usesVar pi kbody || usesVar pj kbody || ps.Length <> ops.Length then None
                        else
                            let ka, kb = ps[kp], ps[kq]
                            if tablesPairLaw resolver ka kb kbody = wanted then Some ProofMirror
                            elif ringPairLaws inlineFn [ (ka, kb) ] kbody = [ Some wanted ] then Some ProofRing
                            else None
                    let inner =
                        match info.Kernel.Kind with
                        | TExprLambda li -> kernelLaw (li.Params |> List.map (_.VarId)) li.Body
                        | TExprVar (_, fid, _) ->
                            (match inlineFn fid with
                             | Some (ps, fbody) -> kernelLaw ps fbody
                             | None -> None)
                        | TExprSection op when ops.Length = 2 ->
                            (match op, negate with
                             | (OpAdd | OpMul | OpEq | OpNeq | OpAnd | OpOr), false -> Some ProofMirror
                             | OpSub, true -> Some ProofMirror
                             | _ -> None)
                        | _ -> None
                    inner |> Option.map ProofTransposed
            | _ -> None
        | _ -> None
    StackGuard.abstainWhenTooDeep run (fun () -> None)

/// Every deductive prover on one CLAIMED pair (adjacent or not), in order:
/// the parity tables, the ring normal form (array identities by
/// `arrayKey`), the transposed law from the kernel, the case split.
let rec provePair (tagsOf: string -> string list) (inlineFn: IRId -> (IRId list * TypedExpr) option) (arrayKey: string -> IRId -> IRId)
              (resolve: IRType -> IRType)
              (resolver: IRId -> SignParity list option) (rankOf: IRId -> int option) (scalarParams: IRId list)
              (pi: IRId) (pj: IRId) (negate: bool) (body: TypedExpr) : ProofKind option =
    let wanted = if negate then PNeg else PInv
    // A claim is proved on its claim form (a guarded `match` read as `if`).
    let body = claimFormWith tagsOf body
    let rec peelT (x: TypedExpr) =
        match x.Kind with
        | TExprBlock ([], Some y) | TExprCompute y | TExprPure y -> peelT y
        | _ -> x
    match (peelT body).Kind with
    // A TUPLE value obeys the law exactly when every member does (G449).
    | TExprTuple es when not es.IsEmpty ->
        let ks = es |> List.map (provePair tagsOf inlineFn arrayKey resolve resolver rankOf scalarParams pi pj negate)
        if ks |> List.forall Option.isSome then
            let ks = ks |> List.map Option.get
            Some (if ks |> List.forall ((=) ProofMirror) then ProofMirror
                  elif ks |> List.exists ((=) ProofCases) then ProofCases
                  elif ks |> List.exists ((=) ProofRational) then ProofRational
                  else ProofRing)
        else None
    | _ ->
    if tablesPairLaw resolver pi pj body = wanted then Some ProofMirror
    elif ringPairLawsWith tagsOf inlineFn arrayKey resolve [ (pi, pj) ] body = [ Some wanted ] then Some ProofRing
    elif usesVar pi body && usesVar pj body && rationalPairLaw tagsOf inlineFn arrayKey resolve pi pj negate body then Some ProofRational
    else
        match transposedKernelLaw inlineFn resolver rankOf pi pj negate body with
        | Some k -> Some k
        | None ->
            if caseSplitLawWith tagsOf inlineFn arrayKey resolve scalarParams pi pj negate body then Some ProofCases
            else None

// WITNESSED LAW FAILURE -- the refutation twin of PInv / PNeg.
//
// `parityOf` answers PBottom for two very different bodies: one the analysis
// cannot see through (`sqrt(x * y)` behind a call it has no summary for), and
// one that is PROVABLY not invariant (`x / y`, `x`, `x - 2.0 * y`). The first
// must stay trusted -- PBottom is the documented escape hatch, and a `comm`
// clause there is the author's claim. The second is a false claim the checker
// can DISPROVE, and trusting it stores a triangle and answers half the reads
// with the wrong value (x / y over (A, A) returned r(2, 0) = 0.25, true 4).
//
// The certificate is a CONCRETE COUNTEREXAMPLE: the body is evaluated at a few
// sample points (a, b) and at their swap (b, a); a clear difference at one
// point proves f(x, y) <> f(y, x) as a LAW. It is sound by construction -- a
// symmetric body evaluates to the same value either way (exactly over
// integers; up to rounding over floats, which the relative tolerance absorbs:
// every sample is a small dyadic number) -- and it refutes any false claim
// whose failure shows at one of the samples. The evaluator is closed-world:
// it runs only literals, the parameters, captured scalars (below), scalar
// arithmetic, comparisons, logic, `if`, casts and the math intrinsics.
// Anything else -- a call, an array read, a complex operand, a local binding
// that could not be inlined -- answers "no evaluation", and no witness is
// claimed (the body stays trusted exactly as before).
//
// ARITHMETIC IS FORMALISM 2.4, the contract every lane runs: integer values
// stay exact Int64 (Int32 nodes narrow to 32 bits), `+ - *` and negation WRAP,
// `/` and `%` truncate (MIN / -1 wraps to MIN, MIN % -1 is 0), integer `^` is
// exact modulo 2^64, and division/modulo by zero, a negative integer exponent
// and a NaN/out-of-range float->int cast PANIC (src/Interp/Numerics.fs is the
// reference). A float evaluator refuted TRUE claims under wrap (`(x - y) + c`
// at c = Int64.MinValue is honestly sign-antisymmetric) and could accept false
// ones. Each node's kind comes from its own type when that is concrete, else
// from `isInt` (kernel parameters are still inference variables at the
// lambda seam; the operand arrays decide).
//
// ARITY > 2. A claim on a pair of a wider kernel (`comm(x, y, z)` is the
// claim on every pair the group's transpositions generate) is a law for
// EVERY value of the remaining parameters, so it is disproved by a
// counterexample at ANY fixed values of them: `others` are bound to
// constants that stay fixed across the swap. (Each other parameter gets its
// own constant, so a body cannot be accidentally symmetric because two of
// them coincide.)
//
// CAPTURED SCALARS are free inputs of the claim in the same way. A kernel
// that reads a captured Int/Float variable declares a law for the body as
// written, and nothing ties the clause to the one value the capture has at
// this apply (the same kernel text is checked once, at its declaration or
// its apply, before any value flows). So a capture is bound to a sampled
// constant, fixed across the swap; a claim that holds only for the actual
// captured value is refused -- conservatively -- rather than trusted. Before,
// the evaluator gave up on a capture and the claim was trusted: `(x - y) + c`
// with a captured c = Int64.MinValue was stored on the strict triangle and
// its diagonal read as 0 against the dense -9223372036854775808.
//
// `negate` checks the ANTICOMMUTATIVE law instead: f(y, x) = -f(x, y), so a
// witness is a point where f(b, a) is not -f(a, b). It ALSO checks the
// DIAGONAL: strict `AntisymIdx` storage has no diagonal cell and answers
// every (i, i) read with 0, so `anticomm` asserts f(a, a) = 0. The sign law
// alone does not force that -- f(a, a) = -f(a, a) has the solution
// Int64.MinValue in wrapping Int64, and a body can satisfy the law off the
// diagonal and lie on it (`if x > y then 1.0 else -1.0`, f(a, a) = -1). The
// diagonal check runs even on a pair the parity tables PROVED:
// a structural PNeg proof gives f(a, a) = 0 exactly in Int64 except where
// the body panics there (`k / (x - y)`), and a panicking diagonal is not 0
// either. A non-finite FLOAT diagonal (inf - inf, 0.0 / 0.0) is skipped, not
// refused: that is the documented exception to the stored zero (formalism
// 3.4), the same non-finite exclusion the swap samples make.

/// One scalar of the witness evaluator: formalism 2.4 keeps integers and
/// floats apart, so the evaluator does too.
type WitnessVal =
    | WInt of int64
    | WFloat of float
    | WBool of bool
    /// A sampled array, or a value computed from one: its cells along the
    /// leading axis, each a scalar or a lower-rank WArr.
    | WArr of WitnessVal list
    /// A tuple of values (a fold kernel's accumulator of several statistics, G449).
    | WTup of WitnessVal list
    /// A value of a sum type: its constructor and payload.
    | WSum of tag: string * payload: WitnessVal option

/// A 2.4 panic raised while evaluating a witness sample (the message names it).
exception private WitnessPanic of string

/// How a declared swap law failed at a concrete point.
type LawFailure =
    /// f(.., a, .., b, ..) = u, but f(.., b, .., a, ..) = v where the law
    /// required `required` (u for comm, -u for anticomm). Values rendered.
    | SwapLawFails of a: string * b: string * u: string * v: string * required: string
    /// anticomm only: f(.., a, .., a, ..) is `value` (rendered; a panic reads
    /// "a panic (...)"), not the 0 strict-triangular storage answers there.
    | DiagonalNonzero of a: string * value: string

/// A witnessed law failure with the values the other inputs were held at.
type LawWitness =
    { Failure: LawFailure
      /// The other parameters' fixed values (binder id, rendered value).
      Fixed: (IRId * string) list
      /// The captured scalars the body read, with their sampled values (name, rendered).
      Captured: (string * string) list
      /// How the law was read: "" (equal values), or the transposed reading
      /// (the result's axes follow the swapped parameters; see checkSwapLaw).
      Reading: string }

/// What the counterexample evaluator concluded about one claimed pair: a
/// witnessed failure, the law held at every sample it evaluated (`samples`
/// evaluations, none failing -- evidence, not a proof), or it could not
/// evaluate the body (`blocker` names the first construct it stopped at).
type SwapLawOutcome =
    | LawRefuted of LawWitness
    | LawConsistent of samples: int * reading: string
    | LawUnevaluated of blocker: string
    /// SYNTACTIC: neither swapped parameter occurs in the body (comm only).
    | LawNotRead

/// A readable name for the construct the evaluator stopped at (the census
/// and `blade plan`'s symmetry-claim lines group by it).
let describeConstruct (e: TypedExpr) : string =
    match e.Kind with
    | TExprReduce _ -> "a reduction"
    | TExprProdSum _ -> "prodsum"
    | TExprExtents _ -> "extents"
    | TExprIndex _ -> "an array read"
    | TExprApply _ -> "a loop-object apply"
    | TExprMethodFor _ | TExprObjectFor _ -> "a loop former"
    | TExprMatch _ -> "a match"
    | TExprLet _ -> "a local binding"
    | TExprBlock _ -> "a block with statements"
    | TExprLambda _ -> "a lambda"
    | TExprTuple _ -> "a tuple"
    | TExprTupleIndex _ -> "a tuple or pack projection"
    | TExprField _ -> "a field read"
    | TExprFma _ -> "fma"
    | TExprComplexLit _ -> "a complex value"
    | TExprArrayNegate _ -> "an array negation"
    | TExprArrayConjugate _ -> "an array conjugation"
    | TExprArrayLit _ -> "an array literal"
    | TExprApp ({ Kind = TExprVar (n, _, _) }, _) -> $"a call to `{n}`"
    | TExprApp _ -> "a call"
    | TExprBinOp (Outer, _, _, _) -> "an outer-product operator"
    | TExprBinOp (_, OpMath2 name, _, _) -> $"`{name}`"
    | TExprBinOp (_, op, _, _) ->
        let case, _ = Microsoft.FSharp.Reflection.FSharpValue.GetUnionFields(op, typeof<BinOp>)
        $"the operator {case.Name}"
    | TExprUnaryOp ((OpMath name | OpCast name), _) -> $"`{name}`"
    | TExprUnaryOp (op, _) ->
        let case, _ = Microsoft.FSharp.Reflection.FSharpValue.GetUnionFields(op, typeof<UnaryOp>)
        $"the unary operator {case.Name}"
    | TExprRange _ | TExprDotDot _ -> "a range"
    | TExprZip _ -> "zip"
    | TExprCompute _ -> "compute"
    | TExprReynolds _ -> "reynolds"
    | TExprGram _ | TExprGramApply _ -> "gram"
    | TExprMatmul _ -> "matmul"
    | TExprStruct _ -> "a struct value"
    | TExprMask _ | TExprCompound _ -> "a mask or compound"
    | _ ->
        let case, _ = Microsoft.FSharp.Reflection.FSharpValue.GetUnionFields(e.Kind, typeof<TypedExprKind>)
        let n = case.Name
        if n.StartsWith "TExpr" then n.Substring 5 else n

let rec private renderWitnessVal (v: WitnessVal) : string =
    let inv = System.Globalization.CultureInfo.InvariantCulture
    match v with
    | WInt i -> i.ToString(inv)
    | WFloat f -> f.ToString("G6", inv)
    | WBool b -> if b then "true" else "false"
    | WArr cs -> "[" + (cs |> List.map renderWitnessVal |> String.concat ", ") + "]"
    | WTup cs -> "(" + (cs |> List.map renderWitnessVal |> String.concat ", ") + ")"
    | WSum (tag, None) -> tag
    | WSum (tag, Some p) -> tag + "(" + renderWitnessVal p + ")"

/// The scalar kind a node's type pins, if it is concrete.
[<TailCall>]
let rec private witnessKindOf (t: IRType) : ElemType option =
    match stripUnits t with
    | IRTIdxTagged (inner, _) -> witnessKindOf inner
    | IRTScalar ((ETInt32 | ETInt64 | ETFloat32 | ETFloat64 | ETBool) as et) -> Some et
    | _ -> None

/// `inlineFn` resolves a call head's binder id to a PURE, NON-RECURSIVE user
/// function's (parameter ids, typed body) -- the checker's FuncWitnessBodies
/// table -- so a body that calls one evaluates through it (D12). A call it
/// does not resolve leaves the body unevaluable (trusted), as before.
/// THE SAMPLING BUDGETS: one sampled array holds at most `sampleCellBudget`
/// cells (a declared static shape past it, or an open rank whose 3-long
/// sample would pass it, is not evaluated), and one evaluation builds at most
/// `evalCellBudget` cells of outer-product results -- both checked before
/// anything is allocated.
let sampleCellBudget = 4096
let evalCellBudget = 100000

/// How the evaluator samples one parameter (or a captured array) it reads:
/// a scalar (rank 0, the scalar pools) or a dense array of `rank` plain axes,
/// with its element kind when that is concrete. `SampleUnsupported` names a
/// shape the evaluator does not sample (a compact or structured slot) --
/// reading it leaves the body unevaluated.
type SampleShape =
    | SampleScalar
    /// `axes`: per axis, its declared static extent (Some n) or open (None);
    /// an empty list is every axis open. A declared axis is sampled at
    /// exactly its extent (never at one the type excludes), an open one at
    /// lengths 1, 2 and 3.
    /// `sym`: the compact index groups of the parameter's type, each (first
    /// axis, axis count, +1 for a SymIdx group or -1 for an AntisymIdx one).
    /// The sample is the DENSE logical array the type denotes, so it obeys
    /// the group's law: equal under every permutation of the group's
    /// subscripts, or signed by the permutation with a zero where two repeat.
    | SampleArray of rank: int * elemInt: bool option * axes: int option list * sym: (int * int * int) list
    /// A tuple of scalars, each member's kind (Some true: an integer).
    | SampleTuple of members: bool option list
    /// A sum type: each constructor with its payload's scalars (None: no
    /// payload; one or more: a scalar, or a tuple of them), integers Some true.
    | SampleSum of constructors: (string * bool option list option) list
    | SampleUnsupported of what: string

/// ROWS AND REDUCTIONS (lane s, deep review 2 row L12). A parameter of rank
/// k >= 1 is sampled as a small dense array -- every axis of length 1, 2 and
/// then 3 -- and the two swapped parameters are always sampled at the SAME
/// shape: the swap exchanges whole rows, and a claim about co-iterated rows
/// is a claim about rows of one length. Cell values follow the scalar rule:
/// small distinct integers first (exact in every lane), then dyadic
/// fractions. Elementwise arithmetic, comparisons, casts and the math
/// intrinsics lift over the cells; `reduce` with a builtin operator or an
/// evaluable two-parameter lambda folds the innermost axis as a LEFT fold in
/// ascending order (formalism: `reduce` is that fold), with or without a
/// seed; `prodsum` folds the cellwise products in ascending order;
/// `extents` answers a rank-1 sample's length; a positional read `a(i)`
/// reads the sample (an out-of-range read is not evaluated); a call into a
/// pure, non-recursive user function carries array arguments (`inlineFn`
/// resolves a call head to the function's parameters and body -- the
/// checker's FuncWitnessBodies table, D12). Integer
/// kernels stay exact Int64 throughout. Anything the evaluator does not
/// model exactly answers "no evaluation" -- the claim is UNEVALUATED, never
/// refuted by an approximation.
/// A match scrutinee the evaluator holds: a scalar, or a tuple written in place.
type private MatchVal =
    | MScalar of WitnessVal
    | MTuple of MatchVal list

let private checkSwapLawCore (inlineFn: IRId -> (IRId list * TypedExpr) option)
                             (arrayKey: string -> IRId -> IRId)
                             (shapeOf: IRId -> SampleShape)
                             (resolve: IRType -> IRType)
                             (pi: IRId) (pj: IRId) (others: IRId list) (negate: bool)
                             (inSequence: bool) (isInt: bool) (isKeyTag: string -> bool) (body: TypedExpr)
                             : SwapLawOutcome =
    let body = flattenPure (foldNests body)
    // Every kind below is read off the RESOLVED type: an open variable at the
    // lambda seam may be an Int32 the arithmetic must wrap at 32 bits.
    let witnessKindOf (t: IRType) = witnessKindOf (resolve t)
    // The first construct an evaluation could not run (the UNEVALUATED
    // verdict's reason). Set once, by the innermost node that gave up.
    let mutable blocker : string option = None
    let blocked (what: string) : WitnessVal option =
        if blocker.IsNone then blocker <- Some what
        None
    // A sample seed is a float (the float pool has halves); an occurrence
    // reads it at its own kind when that is concrete, else at `isInt`'s.
    let seedVal (v: float) = if isInt then WInt (int64 v) else WFloat v
    let paramVal (v: float) (e: TypedExpr) =
        match witnessKindOf e.Type with
        | Some (ETInt32 | ETInt64) -> WInt (int64 v)
        | Some (ETFloat32 | ETFloat64) -> WFloat v
        | _ -> seedVal v
    // The element kind of a node (an array node's cells), for Int32 narrowing.
    let rec elemKindOf (t: IRType) : ElemType option =
        match witnessKindOf t with
        | Some k -> Some k
        | None ->
            match stripUnits (resolve t) with
            | ArrayElem at -> elemKindOf at.ElemType
            | _ -> None
    // Fixed values of the other parameters: integers, rendered as the kind
    // each occurrence reads them at (float pools were dyadic for a reason --
    // exact in binary -- and the int pool's members are exact either way).
    let othersPoolInt = [ 3L; 5L; -2L; 7L; 4L; 6L; -3L; 8L ]
    let othersPoolFloat = [ 0.75; 1.25; -0.5; 2.5; 3.25; -1.75; 1.5; 4.5 ]
    let otherVal (k: int) (asInt: bool) =
        if asInt then WInt (othersPoolInt[k % othersPoolInt.Length] + int64 (k / othersPoolInt.Length))
        else WFloat (othersPoolFloat[k % othersPoolFloat.Length] + float (k / othersPoolFloat.Length))
    let fixedIdx = others |> List.mapi (fun k id -> (id, k)) |> Map.ofList
    let fixedSeen = System.Collections.Generic.Dictionary<IRId, WitnessVal>()
    // One value of a constructor from a seed, its payload's members 3 apart.
    let sumVal (tag: string, payload: bool option list option) (v: float) : WitnessVal =
        let scalar (m: int) (k: bool option) =
            let x = v + 3.0 * float m
            if defaultArg k isInt then WInt (int64 x) else WFloat x
        match payload with
        | None -> WSum (tag, None)
        | Some [ k ] -> WSum (tag, Some (scalar 0 k))
        | Some ks -> WSum (tag, Some (WTup (ks |> List.mapi scalar)))
    // ---- Array samples. The current sample's axis length (1, 2 or 3) and
    // value set (0 = integer-valued, 1 = fractional); a sampled array is a
    // pure function of (role, length, set), so a swap reuses the same two
    // arrays and an array input held fixed is the same on both sides.
    let mutable curLen = 1
    let mutable curSet = 0
    let poolA = [| 2L; -1L; 3L; 5L; -4L; 7L; 1L; -3L; 6L; 4L; -2L; 8L; -5L |]
    let poolB = [| 1L; 4L; -2L; 3L; 6L; -5L; 2L; 8L; -1L; 5L; -3L; 7L; 9L |]
    let poolO = [| 3L; -2L; 5L; 1L; -4L; 6L; 2L; -1L; 7L; 4L; -3L; 9L; 8L |]
    let poolC = [| 11L; -5L; 13L; 9L; -7L; 17L; 10L; -6L; 15L; 12L; -8L; 14L; 19L |]
    /// role 0 = the first swapped parameter's sample, 1 = the second's,
    /// 2 + k = the k-th fixed input's (others and captured arrays).
    /// The sample's axis lengths: its declared static shape, else every axis
    /// of the current length. The caller checks the budget first.
    /// A shape's per-axis declaration, one entry per axis (an empty or
    /// ill-sized list is every axis open).
    let axesOf (rank: int) (axes: int option list) =
        if axes.Length = rank then axes else List.replicate rank None
    let lensFor (rank: int) (axes: int option list) =
        axesOf rank axes |> List.map (fun a -> defaultArg a curLen)
    // Saturating (an extent can be any Int32): past a billion cells the exact
    // count no longer matters to either budget.
    let cellSaturation = 1000000000L
    let cellsOf (lens: int list) = lens |> List.fold (fun acc l -> if acc > cellSaturation then acc else acc * int64 l) 1L
    let cellsText (lens: int list) =
        let n = cellsOf lens
        if n > cellSaturation then "more than a billion cells" else $"{n} cells"
    // TAILCALLS-OFF: `build` recurses once per axis (bounded by the rank);
    // StackGuard line all the same.
    let sampleArray (role: int) (lens: int list) (asInt: bool) (sym: (int * int * int) list) : WitnessVal =
        let pool = match role with 0 -> poolA | 1 -> poolB | r when r % 2 = 0 -> poolO | _ -> poolC
        let shift = if role >= 2 then 3 * (role - 2) else 0
        let rank = lens.Length
        let cellVal (t: int) =
            let n = pool[(t + shift + 5 * curSet) % pool.Length]
            if asInt then WInt n
            elif curSet = 0 then WFloat (float n)
            // Dyadic fractions: exact in binary, distinct from the integers.
            else WFloat (float n * 0.5 + 0.25)
        let strides = List.init rank (fun d -> lens |> List.skip (d + 1) |> List.fold (*) 1) |> Array.ofList
        // A cell of a compact group reads its CANONICAL cell (the group's
        // subscripts sorted), signed for an antisymmetric group, zero where
        // two of an antisymmetric group's subscripts repeat.
        let symCell (ix: int[]) : WitnessVal =
            let mutable sign = 1
            for (start, count, s) in sym do
                if sign <> 0 && start >= 0 && start + count <= rank then
                    let seg = Array.sub ix start count
                    if s < 0 then
                        if (Array.distinct seg).Length < count then sign <- 0
                        else
                            let mutable inv = 0
                            for a in 0 .. count - 1 do
                                for b in a + 1 .. count - 1 do
                                    if seg[a] > seg[b] then inv <- inv + 1
                            if inv % 2 = 1 then sign <- -sign
                    Array.blit (Array.sort seg) 0 ix start count
            let offset = Array.fold2 (fun acc i st -> acc + i * st) 0 ix strides
            match sign, cellVal offset with
            | 0, WInt _ -> WInt 0L
            | 0, _ -> WFloat 0.0
            | s, WInt n when s < 0 -> WInt (0L - n)
            | s, WFloat f when s < 0 -> WFloat (-f)
            | _, v -> v
        let rec build (depth: int) (offset: int) (path: int list) =
            StackGuard.check "type checking" body.Span
            if depth = rank then
                if List.isEmpty sym then cellVal offset else symCell (path |> List.rev |> Array.ofList)
            else
                let len = lens[depth]
                WArr (List.init len (fun i -> build (depth + 1) (offset + i * strides[depth]) (i :: path)))
        build 0 0 []
    let rec rankOfVal (v: WitnessVal) =
        match v with
        | WArr (c :: _) -> 1 + rankOfVal c
        | WArr [] -> 1
        | _ -> 0
    let paramAsInt (eo: bool option) = defaultArg eo isInt
    // The current values of the swapped pair: a scalar seed or an array.
    let mutable curX : Choice<float, WitnessVal> = Choice1Of2 0.0
    let mutable curY : Choice<float, WitnessVal> = Choice1Of2 0.0
    let pairVal (c: Choice<float, WitnessVal>) (e: TypedExpr) =
        match c with
        | Choice1Of2 v -> paramVal v e
        | Choice2Of2 w -> w
    let fixedArrays = System.Collections.Generic.Dictionary<IRId * int * int, WitnessVal>()
    // Captured scalars: sampled from pools disjoint from the parameter
    // samples, assigned in first-read order (deterministic), stable across
    // every evaluation of this call.
    let capPoolInt = [ 11L; -5L; 13L; 9L; -7L; 17L ]
    let capPoolFloat = [ 0.375; -2.25; 1.625; 5.5; -0.875; 2.125 ]
    let captured = System.Collections.Generic.Dictionary<IRId, WitnessVal>()
    let capturedOrder = System.Collections.Generic.List<string * IRId>()
    let capture (name: string) (id: IRId) (e: TypedExpr) : WitnessVal option =
        match captured.TryGetValue id with
        | true, v -> Some v
        | _ ->
            let k = captured.Count
            let v =
                match witnessKindOf e.Type with
                | Some (ETInt32 | ETInt64) -> Some (WInt capPoolInt[k % capPoolInt.Length])
                | Some (ETFloat32 | ETFloat64) -> Some (WFloat capPoolFloat[k % capPoolFloat.Length])
                | _ -> None   // bool, aggregate, function, unresolved: no evaluation
            v |> Option.iter (fun v -> captured[id] <- v; capturedOrder.Add((name, id)))
            v
    // Captured ARRAY cells (D12): a read `w(i, j)` of a captured array at
    // integer coordinates evaluates to a sampled value, per cell -- the law
    // must hold for every content of the capture, exactly as for a captured
    // scalar. Keyed by (array KEY, coordinates), memoized, so the same cell
    // reads the same value across a swap; pools disjoint from the scalars'.
    // The key is the read's semantic operand key (`arrayKey`, the checker's
    // TypeCheckSupport.witnessArrayKey; plan-identity-transpose-compute 2.5):
    // the binder itself, except that the identity-transparent aliases of one
    // array, including copies of one certified view, share samples at
    // the same orientation. A written alias is no
    // such alias (it keeps its own binder, sampled independently).
    let cellPoolInt = [ 23L; -9L; 31L; 4L; -15L; 27L; 6L; -21L ]
    let cellPoolFloat = [ 0.3125; -1.875; 2.6875; 4.0625; -0.5625; 1.4375; 3.8125; -2.9375 ]
    let cells = System.Collections.Generic.Dictionary<IRId * int64 list, WitnessVal>()
    let cellOrder = System.Collections.Generic.List<string * (IRId * int64 list)>()
    // A cell read honours the captured array's DECLARED storage class: a
    // compact symmetric group answers every permutation of its coordinates
    // from one cell (coordinates sorted), an antisymmetric one negates by the
    // permutation's sign and reads 0 on a repeated coordinate -- the type
    // guarantees those laws, so sampling must not break them. Any other
    // structured slot (compound, sparse, orbit, Hermitian, a partial read)
    // is not sampled: the body stays unevaluable (trusted).
    let canonicalCell (arrTy: IRType) (coords: int64 list) : (int64 list * int) option =
        match stripUnits arrTy with
        | ArrayElem at ->
            let rec walk (slots: IRIndexType list) (cs: int64 list) (acc: int64 list) (sign: int) =
                match slots, cs with
                | [], [] -> Some (List.rev acc, sign)
                | [], _ | _, [] -> None
                | ix :: rest, _ ->
                    let r = max 1 ix.Rank
                    if ix.IxKind <> IxKPlain || cs.Length < r then None
                    else
                        let mine = List.take r cs
                        let tail = List.skip r cs
                        match ix.Symmetry with
                        | SymNone -> walk rest tail (List.rev mine @ acc) sign
                        | SymSymmetric -> walk rest tail (List.rev (List.sort mine) @ acc) sign
                        | SymAntisymmetric ->
                            if List.length (List.distinct mine) < r then Some ([], 0)
                            else
                                // Parity of the sorting permutation (count inversions).
                                let arr = List.toArray mine
                                let mutable inv = 0
                                for a in 0 .. arr.Length - 1 do
                                    for b in a + 1 .. arr.Length - 1 do
                                        if arr[a] > arr[b] then inv <- inv + 1
                                let s' = if inv % 2 = 0 then sign else -sign
                                walk rest tail (List.rev (List.sort mine) @ acc) s'
                        | _ -> None
            walk at.IndexTypes coords [] 1
        | _ -> Some (coords, 1)
    let cell (name: string) (id: IRId) (arrTy: IRType) (coords: int64 list) (e: TypedExpr) : WitnessVal option =
        match canonicalCell arrTy coords with
        | None -> None
        | Some (_, 0) ->
            (match witnessKindOf e.Type with
             | Some (ETInt32 | ETInt64) -> Some (WInt 0L)
             | Some (ETFloat32 | ETFloat64) -> Some (WFloat 0.0)
             | _ -> None)
        | Some (canon, sign) ->
        let negIf (v: WitnessVal) =
            if sign >= 0 then v
            else
                match v with
                | WInt i -> WInt (0L - i)
                | WFloat f -> WFloat (-f)
                | b -> b
        let key = (arrayKey name id, canon)
        match cells.TryGetValue key with
        | true, v -> Some (negIf v)
        | _ ->
            let k = cells.Count
            let v =
                match witnessKindOf e.Type with
                | Some (ETInt32 | ETInt64) -> Some (WInt (cellPoolInt[k % cellPoolInt.Length] + int64 (k / cellPoolInt.Length)))
                | Some (ETFloat32 | ETFloat64) -> Some (WFloat (cellPoolFloat[k % cellPoolFloat.Length] + float (k / cellPoolFloat.Length)))
                | _ -> None
            v |> Option.iter (fun v ->
                cells[key] <- v
                let label = name + "(" + (canon |> List.map string |> String.concat ", ") + ")"
                cellOrder.Add((label, key)))
            v |> Option.map negIf
    // Inlining guards: the resolver only answers non-recursive functions, so
    // the depth cap bounds a long call chain, not a cycle; the per-evaluation
    // budget bounds the fan-out of a chain that calls each callee more than
    // once (2^depth evaluations). Past either, the body answers None -- the
    // claim stays trusted, as for any body the evaluator cannot decide.
    let mutable inlineDepth = 0
    let mutable inlineBudget = 0
    let panic msg = raise (WitnessPanic msg)
    // A Float32 node's value is rounded to Float32, as the lanes round it; the
    // two orders are then compared at that width's precision.
    let mutable single = false
    let atWidth (kind: ElemType option) (f: float) =
        match kind with
        | Some ETFloat32 ->
            single <- true
            float (float32 f)
        | _ -> f
    let asFloat (v: WitnessVal) =
        match v with
        | WInt i -> float i
        | WFloat f -> f
        | WBool b -> if b then 1.0 else 0.0
        | WArr _ | WTup _ | WSum _ -> nan
    let truthy (v: WitnessVal) =
        match v with
        | WBool b -> b
        | WInt i -> i <> 0L
        | WFloat f -> f <> 0.0
        | WArr _ | WTup _ | WSum _ -> false
    // Integer `^`: exact modulo 2^64 (Numerics.intPow64At).
    let intPow (b: int64) (e: int64) =
        if e < 0L then panic "integer power with a negative exponent"
        let mutable r = 1UL
        let mutable x = uint64 b
        let mutable n = uint64 e
        while n <> 0UL do
            if n &&& 1UL <> 0UL then r <- r * x
            x <- x * x
            n <- n >>> 1
        int64 r
    // Real `^` (Numerics.realPow / realPowInt): x * x at exactly 2, repeated
    // squaring at an integer exponent, else pow.
    let floatPowInt (b: float) (e: int64) =
        let mutable r = 1.0
        let mutable x = b
        let mutable n = if e < 0L then uint64 (0L - e) else uint64 e
        while n <> 0UL do
            if n &&& 1UL <> 0UL then r <- r * x
            x <- x * x
            n <- n >>> 1
        if e < 0L then 1.0 / r else r
    let f2i (x: float) (target: ElemType) =
        match target with
        | ETInt32 ->
            if not (x >= -2147483648.0 && x < 2147483648.0) then
                panic "float-to-integer conversion of NaN or an out-of-range value"
            int64 (int32 x)
        | _ ->
            if not (x >= -9223372036854775808.0 && x < 9223372036854775808.0) then
                panic "float-to-integer conversion of NaN or an out-of-range value"
            int64 x
    // One scalar binary operation (formalism 2.4). `kind` is the node's
    // element kind (Int32 narrows); `e` names the construct when the
    // operator is not modelled.
    let scalarBinOp (kind: ElemType option) (op: BinOp) (e: TypedExpr) (a: WitnessVal) (b: WitnessVal) : WitnessVal option =
        let narrow (v: int64) =
            match kind with
            | Some ETInt32 -> int64 (int32 v)
            | _ -> v
        match a, b, op with
        | WInt p, WInt q, _ ->
            match op with
            | OpAdd -> Some (WInt (narrow (p + q)))
            | OpSub -> Some (WInt (narrow (p - q)))
            | OpMul -> Some (WInt (narrow (p * q)))
            | OpDiv ->
                if q = 0L then panic "integer division by zero"
                elif q = -1L then Some (WInt (narrow (0L - p)))
                else Some (WInt (narrow (p / q)))
            | OpMod ->
                if q = 0L then panic "integer modulo by zero"
                elif q = -1L then Some (WInt 0L)
                else Some (WInt (narrow (p % q)))
            | OpCaret -> Some (WInt (narrow (intPow p q)))
            | OpMath2 "atan2" -> Some (WFloat (System.Math.Atan2 (float p, float q)))
            | OpMath2 (("min" | "max") as name) -> Some (WInt (Blade.RealFns.integerPick name p q))
            | OpMath2 name when Map.containsKey name Blade.RealFns.binary -> Some (WFloat (atWidth kind (Blade.RealFns.binary[name] (float p) (float q))))
            | OpEq -> Some (WBool (p = q))
            | OpNeq -> Some (WBool (p <> q))
            | OpLt -> Some (WBool (p < q))
            | OpLe -> Some (WBool (p <= q))
            | OpGt -> Some (WBool (p > q))
            | OpGe -> Some (WBool (p >= q))
            | OpAnd -> Some (WBool (p <> 0L && q <> 0L))
            | OpOr -> Some (WBool (p <> 0L || q <> 0L))
            | _ -> blocked (describeConstruct e)
        | (WBool _, _, (OpAnd | OpOr | OpEq | OpNeq)) | (_, WBool _, (OpAnd | OpOr | OpEq | OpNeq)) ->
            (match op with
             | OpAnd -> Some (WBool (truthy a && truthy b))
             | OpOr -> Some (WBool (truthy a || truthy b))
             | OpEq -> Some (WBool (truthy a = truthy b))
             | _ -> Some (WBool (truthy a <> truthy b)))
        | _ ->
            // Real arithmetic (a mixed pair only arises from an
            // operand kind the checker could not pin; it promotes,
            // as the old all-float evaluator did).
            let p = asFloat a
            let q = asFloat b
            match op with
            | OpAdd -> Some (WFloat (atWidth kind (p + q)))
            | OpSub -> Some (WFloat (atWidth kind (p - q)))
            | OpMul -> Some (WFloat (atWidth kind (p * q)))
            | OpDiv -> Some (WFloat (atWidth kind (p / q)))
            | OpMod -> Some (WFloat (atWidth kind (p % q)))   // C's fmod, exact
            | OpCaret ->
                (match b with
                 | WInt n -> Some (WFloat (atWidth kind (floatPowInt p n)))
                 | _ -> Some (WFloat (atWidth kind (Blade.BladeMath.powOfBuild p q))))
            | OpMath2 "atan2" -> Some (WFloat (System.Math.Atan2 (p, q)))
            | OpMath2 name when Map.containsKey name Blade.RealFns.binary -> Some (WFloat (atWidth kind (Blade.RealFns.binary[name] p q)))
            | OpEq -> Some (WBool (p = q))
            | OpNeq -> Some (WBool (p <> q))
            | OpLt -> Some (WBool (p < q))
            | OpLe -> Some (WBool (p <= q))
            | OpGt -> Some (WBool (p > q))
            | OpGe -> Some (WBool (p >= q))
            | OpAnd -> Some (WBool (p <> 0.0 && q <> 0.0))
            | OpOr -> Some (WBool (p <> 0.0 || q <> 0.0))
            | _ -> blocked (describeConstruct e)
    // Elementwise lifting over sampled arrays: two arrays of one length
    // combine cell by cell, an array and a scalar broadcast the scalar.
    // Arrays of different lengths are not modelled (no evaluation).
    let rec lift2 (f: WitnessVal -> WitnessVal -> WitnessVal option) (a: WitnessVal) (b: WitnessVal) : WitnessVal option =
        let all (rs: WitnessVal option list) =
            if rs |> List.forall Option.isSome then Some (WArr (rs |> List.map Option.get)) else None
        match a, b with
        | WArr xs, WArr ys ->
            if xs.Length <> ys.Length then blocked "operands of different lengths"
            else all (List.map2 (lift2 f) xs ys)
        | WArr xs, s -> all (xs |> List.map (fun x -> lift2 f x s))
        | s, WArr ys -> all (ys |> List.map (fun y -> lift2 f s y))
        | _ -> f a b
    let rec lift1 (f: WitnessVal -> WitnessVal option) (a: WitnessVal) : WitnessVal option =
        match a with
        | WArr xs ->
            let rs = xs |> List.map (lift1 f)
            if rs |> List.forall Option.isSome then Some (WArr (rs |> List.map Option.get)) else None
        | _ -> f a
    let scalarUnary (kind: ElemType option) (op: UnaryOp) (e: TypedExpr) (a: WitnessVal) : WitnessVal option =
        let narrow (v: int64) =
            match kind with
            | Some ETInt32 -> int64 (int32 v)
            | _ -> v
        match op, a with
        | OpNeg, WInt i -> Some (WInt (narrow (0L - i)))
        | OpNeg, WFloat f -> Some (WFloat (-f))
        | OpNot, _ -> Some (WBool (not (truthy a)))
        | (OpReal | OpConj), (WInt _ | WFloat _) -> Some a
        | OpMath "abs", WInt i -> Some (WInt (narrow (if i < 0L then 0L - i else i)))
        | OpMath name, WInt _ when Blade.GradCommon.isRoundingIntrinsic name -> Some a
        | OpMath name, (WInt _ | WFloat _) ->
            let f = asFloat a
            let r =
                match name with
                | "exp" -> Some (exp f)
                | "log" -> Some (log f)
                | "sqrt" -> Some (sqrt f)
                | "sin" -> Some (sin f)
                | "cos" -> Some (cos f)
                | "tan" -> Some (tan f)
                | "tanh" -> Some (tanh f)
                | "abs" -> Some (abs f)
                | "floor" -> Some (floor f)
                | "ceil" -> Some (ceil f)
                | _ -> Map.tryFind name Blade.RealFns.unary |> Option.map (fun fn -> fn f)
            (match r with
             | Some f -> Some (WFloat (atWidth kind f))
             | None -> blocked (describeConstruct e))
        | OpCast name, (WInt _ | WFloat _) ->
            (match Blade.Types.castTargetOf name, a with
             | Some ((ETInt32 | ETInt64) as t), WFloat f -> Some (WInt (f2i f t))
             | Some ETInt32, WInt i -> Some (WInt (int64 (int32 i)))
             | Some ETInt64, WInt _ -> Some a
             | Some ((ETFloat32 | ETFloat64) as t), _ -> Some (WFloat (atWidth (Some t) (asFloat a)))
             // A type-variable cast (`T(n)`): a conversion to a floating instance's element, here a real one.
             | None, _ -> Some (WFloat (atWidth kind (asFloat a)))
             | _ -> blocked (describeConstruct e))
        | _ -> blocked (describeConstruct e)
    // Read a sampled array at integer coordinates (a partial read yields the
    // sub-array). Out of range: not evaluated (the read would panic, BL8006,
    // in every lane -- a panic is not modelled for array reads).
    let rec readAt (v: WitnessVal) (coords: int64 list) : WitnessVal option =
        match coords, v with
        | [], _ -> Some v
        | c :: rest, WArr cs ->
            if c >= 0L && c < int64 cs.Length then readAt cs[int c] rest
            else blocked "an array read outside the sampled extent"
        | _ -> blocked "a read of a scalar"
    // The result shape a node's type promises, when it is concrete: Some 0
    // for a scalar, Some k for a rank-k array, None when not resolved.
    let typeRank (t: IRType) : int option =
        match stripUnits (resolve t) with
        | ArrayElem at -> Some at.IndexTypes.Length
        | IRTScalar _ -> Some 0
        | IRTIdxTagged _ -> Some 0
        | _ -> None
    // COMPACT GROUPS. A sample of a SymIdx / AntisymIdx parameter is the dense
    // logical array, so whole-group operations on it are exact: a full read,
    // an elementwise operation, a loop that iterates whole groups. What a
    // PART of a group is (a partial read, a loop that stops inside one, a
    // fold of its innermost axis) is the storage's business, not modelled:
    // those are not evaluated. `splitsGroup t d`: do the first `d` logical
    // axes of a value of type `t` end inside a compact group?
    let compactGroups (t: IRType) : (int * int) list =
        match stripUnits (resolve t) with
        | ArrayElem at ->
            at.IndexTypes
            |> List.fold (fun (pos, acc) ix ->
                let r = max 1 ix.Rank
                (pos + r, (if r > 1 then (pos, r) :: acc else acc))) (0, [])
            |> snd
        | _ -> []
    let splitsGroup (t: IRType) (d: int) =
        compactGroups t |> List.exists (fun (s, c) -> d > s && d < s + c)
    // A `let` of a lambda inside the body: applied where the body calls it.
    let localLambdas = System.Collections.Generic.Dictionary<IRId, TypedLambdaInfo>()
    // READ AFTER WRITE: what the body has written in this evaluation (a
    // name's last write), emptied before each one, so both orders of a
    // claim start from the same state -- a captured `let mut` from its one
    // sampled value. A binding (a `let`, a parameter, a pattern binder)
    // starts its name afresh.
    let store = System.Collections.Generic.Dictionary<IRId, WitnessVal>()
    let bindFresh (m: Map<IRId, WitnessVal>) (id: IRId) (v: WitnessVal) =
        store.Remove id |> ignore
        Map.add id v m
    // The value of a statement-only block or an assignment (never read: such
    // a value has no claim of its own).
    let unitVal = WBool false
    let blockedU (what: string) : unit option = blocked what |> Option.map ignore
    // The arrays the body makes and writes cell by cell (scratchArraysOf).
    let scratch = scratchArraysOf body
    // The window parameters of the halo loops being run.
    let windows = System.Collections.Generic.HashSet<IRId>()
    // The cells of one range: its integers, or a halo's centres with its
    // access record. None for a range the evaluator does not sample (a run-time
    // extent, one past the budget, an EnumIdx range, whose values are keys).
    let rangeCells (ix: IRIndexType) : (WitnessVal list * Blade.Types.HaloAccess option) option =
        match ix.Extent with
        | IRLit (IRLitInt n) when n >= 0L && n <= int64 sampleCellBudget && ix.IxKind = IxKPlain && ix.Symmetry = SymNone && ix.Rank <= 1 ->
            let tag = defaultArg ix.Tag ""
            (match haloAccessOfTag tag with
             | Some h when not h.IsCompound -> Some (List.init (int n) (fun i -> WInt (h.Start + int64 i)), Some h)
             | None when not (tag.StartsWith haloWinTagPrefix) && not (isKeyTag tag) -> Some (List.init (int n) (fun i -> WInt (int64 i)), None)
             | _ -> None)
        | _ -> None
    // TAILCALLS-OFF: `ev` recurses over the body, every inlined callee body
    // and every kernel it applies; StackGuard line at its head, and
    // `checkSwapLaw` answers UNEVALUATED when the guard trips.
    let rec ev (locals: Map<IRId, WitnessVal>) (e: TypedExpr) : WitnessVal option =
        StackGuard.check "type checking" e.Span
        let go = ev locals
        let kind = elemKindOf e.Type
        let goAll (es: TypedExpr list) =
            let rs = es |> List.map go
            if rs |> List.forall Option.isSome then Some (rs |> List.map Option.get) else None
        match e.Kind with
        | TExprLit (LitInt v) -> Some (WInt v)
        | TExprLit (LitFloat v) -> Some (WFloat (atWidth kind v))
        | TExprLit (LitBool b) -> Some (WBool b)
        // A typed zero (the seed of a fold over a still-open element type).
        | TExprZero ->
            (match stripUnits (resolve e.Type), kind with
             | ArrayElem _, _ -> blocked "a zero array"
             | _, Some (ETInt32 | ETInt64) -> Some (WInt 0L)
             | _, Some (ETFloat32 | ETFloat64) -> Some (WFloat 0.0)
             | _, None -> Some (seedVal 0.0)
             | _ -> blocked (describeConstruct e))
        // A range read as an array: its integers.
        | TExprRange [ ix ] ->
            (match rangeCells ix with
             | Some (cells, None) -> Some (WArr cells)
             | _ -> blocked "a range the evaluator does not sample")
        // A halo window read at an offset: the centre plus the offset.
        | TExprApp ({ Kind = TExprVar (_, w, _) }, [ k ]) when windows.Contains w ->
            (match Map.tryFind w locals, go k with
             | Some (WInt c), Some (WInt o) -> Some (WInt (c + o))
             | _, None -> None
             | _ -> blocked "a window read the evaluator does not run")
        | TExprSort (arr, kern) ->
            let keyOf : (WitnessVal -> WitnessVal option) option =
                let one (p: IRId) (b: TypedExpr) =
                    let b = flattenBindings b
                    fun v -> ev (Map.add p v locals) b
                match kern.Kind with
                | TExprLambda li when li.Params.Length = 1 && not (exprMayWrite li.Body) -> Some (one li.Params[0].VarId li.Body)
                | TExprVar (_, fid, _) -> (match inlineFn fid with Some ([ p ], b) -> Some (one p b) | _ -> None)
                | _ -> None
            (match keyOf, go arr with
             | Some f, Some (WArr cs) when cs |> List.forall (fun c -> rankOfVal c = 0) ->
                 let ks = cs |> List.map f
                 if ks |> List.forall (function Some (WInt _ | WFloat _) -> true | _ -> false) then
                     // Ascending and stable, as `sort` is.
                     Some (WArr (List.zip cs ks |> List.sortBy (fun (_, k) -> match k with Some (WInt i) -> decimal i, 0.0 | Some v -> 0M, asFloat v | None -> 0M, 0.0) |> List.map fst))
                 else blocked "a sort key that is not a number"
             | None, _ -> blocked "a sort whose key is not an evaluable function"
             | _, None -> None
             | _ -> blocked "a sort of a value that is not a rank-1 sample")
        // A name the body has written reads what was last written to it.
        | TExprVar (_, id, _) when store.ContainsKey id -> Some store[id]
        | TExprVar (_, id, _) when locals.ContainsKey id -> Some locals[id]
        | TExprVar (_, id, _) when id = pi -> Some (pairVal curX e)
        | TExprVar (_, id, _) when id = pj -> Some (pairVal curY e)
        | TExprVar (_, id, _) when fixedIdx.ContainsKey id ->
            (match shapeOf id with
             | SampleArray (rank, eInt, sh, sym) ->
                 let key = (id, curLen, curSet)
                 (match fixedArrays.TryGetValue key with
                  | true, v -> Some v
                  | _ ->
                      let lens = lensFor rank sh
                      if cellsOf lens > int64 sampleCellBudget then blocked "an array input whose declared extent is past the sampling budget"
                      else
                          let v = sampleArray (2 + 2 * fixedIdx[id]) lens (paramAsInt eInt) sym
                          fixedArrays[key] <- v
                          Some v)
             | SampleUnsupported what -> blocked what
             | SampleSum [] -> blocked "a sum type with no constructor"
             | SampleSum (c :: _) ->
                 (match fixedSeen.TryGetValue id with
                  | true, v -> Some v
                  | _ ->
                      let v = sumVal c (float (3 + 2 * fixedIdx[id]))
                      fixedSeen[id] <- v
                      Some v)
             // A tuple held fixed: each member an other-parameter value.
             | SampleTuple ks ->
                 (match fixedSeen.TryGetValue id with
                  | true, v -> Some v
                  | _ ->
                      let v = WTup (ks |> List.mapi (fun m k -> otherVal (fixedIdx[id] + 3 * m) (defaultArg k isInt)))
                      fixedSeen[id] <- v
                      Some v)
             | SampleScalar ->
                 match fixedSeen.TryGetValue id with
                 | true, v -> Some v
                 | _ ->
                     let asInt =
                         match witnessKindOf e.Type with
                         | Some (ETInt32 | ETInt64) -> true
                         | Some (ETFloat32 | ETFloat64) -> false
                         | _ -> isInt
                     let v = otherVal fixedIdx[id] asInt
                     fixedSeen[id] <- v
                     Some v)
        // Every other variable the evaluator can reach is FREE in the body:
        // it descends into no binding form (a surviving `let`, a block with
        // statements, a match answer None below; a lambda binds its own
        // parameters in `locals`), so this is a capture, never a local.
        | TExprVar (name, id, _) ->
            (match capture name id e with
             | Some v -> Some v
             | None -> blocked $"the captured value `{name}` (not an Int or Float scalar)")
        | TExprBlock ([], Some f) -> go f
        // A binding the flattener kept (a duplicating or unrewritable value):
        // evaluate the value once and bind it, exactly as the program does.
        // A `let` of a lambda is not a value the evaluator holds: it is applied
        // at its call sites (below), its captures read where it is applied.
        | TExprLet (_, vid, { Kind = TExprLambda li }, rest) ->
            localLambdas[vid] <- li
            go rest
        | TExprLet (_, vid, value, rest) ->
            (match go value with
             | Some v -> ev (bindFresh locals vid v) rest
             | None -> None)
        // READ AFTER WRITE (deep review 2, decision 2): a block's statements
        // run in order -- a `let` binds, an assignment writes the store, an
        // expression statement runs for its effect -- and a later read sees
        // the last write (a write the value does NOT read was set aside
        // before the body came here: TypeCheckSupport.claimValueApartFromWrites).
        | TExprBlock (stmts, final) when not (List.isEmpty stmts) -> evBlock locals stmts final
        | TExprBlock ([], None) -> Some unitVal
        | TExprAssign (lhs, rhs) -> evAssign locals lhs rhs |> Option.map (fun () -> unitVal)
        // A rank-1 (or nested) array literal: its cells (a scratch array the
        // body may then write).
        | TExprArrayLit (es, _) when not es.IsEmpty
                                     && (match stripUnits (resolve e.Type) with
                                         | ArrayElem at -> at.IndexTypes |> List.forall (fun ix -> ix.IxKind = IxKPlain && ix.Symmetry = SymNone)
                                         | _ -> false) ->
            goAll es |> Option.map WArr
        // `&&` / `||` on scalars evaluate their right operand only when the
        // left does not decide (it may panic or write).
        | TExprBinOp (Elementwise, ((OpAnd | OpOr) as op), l, r) ->
            (match go l with
             | None -> None
             | Some (WArr _ as a) -> go r |> Option.bind (lift2 (scalarBinOp kind op e) a)
             | Some a when op = OpAnd && not (truthy a) -> Some (WBool false)
             | Some a when op = OpOr && truthy a -> Some (WBool true)
             | Some a -> go r |> Option.bind (lift2 (scalarBinOp kind op e) a))
        // A lambda applied in place.
        | TExprApp ({ Kind = TExprLambda li }, args) when li.Params.Length = args.Length ->
            (match goAll args with
             | Some vs ->
                 let ls = List.fold2 (fun (m: Map<IRId, WitnessVal>) (p: TypedParam) v -> bindFresh m p.VarId v) locals li.Params vs
                 ev ls (flattenPure li.Body)
             | None -> None)
        // A call of a lambda the body bound with `let`.
        | TExprApp ({ Kind = TExprVar (_, lid, _) }, args) when localLambdas.ContainsKey lid ->
            let li = localLambdas[lid]
            if li.Params.Length <> args.Length then blocked "a lambda applied to the wrong number of arguments"
            else
                (match goAll args with
                 | Some vs ->
                     let ls = List.fold2 (fun (m: Map<IRId, WitnessVal>) (p: TypedParam) v -> bindFresh m p.VarId v) locals li.Params vs
                     ev ls (flattenPure li.Body)
                 | None -> None)
        | TExprApply info -> evApply locals e info
        // A `match` on a scalar: literal, wildcard and binder patterns (a
        // pattern guard or an arm guard evaluated with the binder bound), the
        // first arm that matches, in order. No arm matching is not evaluated.
        | TExprMatch (scrut, cases) ->
            // The scrutinee: a scalar, or a tuple written in place (each
            // member evaluated, in order).
            let rec scrutOf (s: TypedExpr) : MatchVal option =
                match s.Kind with
                | TExprTuple es ->
                    let rs = es |> List.map scrutOf
                    if rs |> List.forall Option.isSome then Some (MTuple (rs |> List.map Option.get)) else None
                | _ ->
                    match go s with
                    | None -> None
                    | Some (WArr _) -> blocked "a match on an array" |> Option.map MScalar
                    | Some v -> Some (MScalar v)
            (match scrutOf scrut with
             | None -> None
             | Some mv ->
                 let litMatches (lit: Literal) (sv: WitnessVal) =
                     match lit, sv with
                     | LitInt n, WInt v -> Some (n = v)
                     | LitInt n, WFloat v -> Some (float n = v)
                     | LitFloat f, WFloat v -> Some (f = v)
                     | LitFloat f, WInt v -> Some (f = float v)
                     | LitBool b, WBool v -> Some (b = v)
                     | _ -> None
                 let rec bindPat (pat: TypedPattern) (v: MatchVal) (ls: Map<IRId, WitnessVal>) : Result<Map<IRId, WitnessVal> option, unit> =
                     match pat.Kind, v with
                     | TPatVariant (tag, _, _), MScalar (WSum (held, _)) when tag <> held -> Ok None
                     | TPatVariant (_, None, _), MScalar (WSum _) -> Ok (Some ls)
                     | TPatVariant (_, Some q, _), MScalar (WSum (_, Some payload)) -> bindPat q (MScalar payload) ls
                     | TPatTuple ps, MScalar (WTup vs) when ps.Length = vs.Length -> bindPat pat (MTuple (vs |> List.map MScalar)) ls
                     | TPatWild, _ -> Ok (Some ls)
                     | TPatVar (_, id), MScalar sv -> Ok (Some (bindFresh ls id sv))
                     | TPatLit lit, MScalar sv ->
                         (match litMatches lit sv with
                          | Some true -> Ok (Some ls)
                          | Some false -> Ok None
                          | None -> Error ())
                     | TPatTuple ps, MTuple vs when ps.Length = vs.Length ->
                         List.zip ps vs |> List.fold (fun acc (p, x) ->
                             match acc with
                             | Ok (Some m) -> bindPat p x m
                             | other -> other) (Ok (Some ls))
                     | TPatGuarded (inner, g), _ ->
                         (match bindPat inner v ls with
                          | Ok (Some ls') ->
                              (match ev ls' g with
                               | Some gv -> if truthy gv then Ok (Some ls') else Ok None
                               | None -> Error ())
                          | other -> other)
                     | _ -> Error ()
                 let rec tryArms (cs: TypedMatchCase list) =
                     match cs with
                     | [] -> blocked "a match no arm of which matches the sample"
                     | c :: rest ->
                         match bindPat c.Pattern mv locals with
                         | Error () -> blocked "a match pattern the evaluator does not run"
                         | Ok None -> tryArms rest
                         | Ok (Some ls) ->
                             match c.Guard with
                             | None -> ev ls c.Body
                             | Some g ->
                                 match ev ls g with
                                 | Some gv -> if truthy gv then ev ls c.Body else tryArms rest
                                 | None -> None
                 tryArms cases)
        // A range `lo..hi`: the sample of its integers.
        | TExprDotDot (lo, hi) ->
            (match go lo, go hi with
             | Some (WInt a), Some (WInt b) when b - a >= 0L && b - a <= 64L -> Some (WArr (List.init (int (b - a)) (fun k -> WInt (a + int64 k))))
             | Some _, Some _ -> blocked "a range the evaluator does not sample"
             | _ -> None)
        // `|> compute` on a scalar is the identity (the parser binds a
        // trailing `|> compute` into the last branch of a kernel's `if`).
        | TExprCompute inner | TExprPure inner -> go inner
        // A tuple and a member of one (G449).
        | TExprTuple es when not es.IsEmpty -> goAll es |> Option.map WTup
        | TExprTupleIndex (tup, { Kind = TExprLit (LitInt k) }) ->
            (match go tup with
             | Some (WTup vs) when k >= 0L && k < int64 vs.Length -> Some vs[int k]
             | Some _ -> blocked "a member of a value that is not a tuple the evaluator holds"
             | None -> None)
        // fma(a, b, c): one rounding for floats (FusedMultiplyAdd), the
        // wrapping a * b + c for integers.
        | TExprFma (a, b, c) ->
            (match go a, go b, go c with
             | Some x, Some y, Some z ->
                 let scalarFma (p: WitnessVal) (q: WitnessVal) (r: WitnessVal) : WitnessVal option =
                     match p, q, r with
                     | WInt i, WInt j, WInt k ->
                         scalarBinOp kind OpMul e (WInt i) (WInt j) |> Option.bind (fun m -> scalarBinOp kind OpAdd e m (WInt k))
                     | (WInt _ | WFloat _), (WInt _ | WFloat _), (WInt _ | WFloat _) ->
                         Some (WFloat (atWidth kind (System.Math.FusedMultiplyAdd (asFloat p, asFloat q, asFloat r))))
                     | _ -> blocked "fma of a value that is not a number"
                 (match x, y, z with
                  | (WInt _ | WFloat _), (WInt _ | WFloat _), (WInt _ | WFloat _) -> scalarFma x y z
                  | _ -> blocked "fma over arrays")
             | _ -> None)
        | TExprBinOp (Elementwise, op, l, r) ->
            (match go l, go r with
             | Some a, Some b -> lift2 (scalarBinOp kind op e) a b
             | _ -> None)
        | TExprUnaryOp (op, inner) ->
            (match go inner with
             | Some a -> lift1 (scalarUnary kind op e) a
             | None -> None)
        | TExprArrayNegate inner ->
            (match go inner with
             | Some a -> lift1 (scalarUnary kind OpNeg e) a
             | None -> None)
        | TExprIf (c, t, f) ->
            (match go c with
             | Some (WArr _) -> blocked "an `if` on an array condition"
             | Some cv -> if truthy cv then go t else go f
             | None -> None)
        | TExprReduce (arr, kernel, init) -> evReduce locals e arr kernel init
        | TExprProdSum args ->
            (match goAll args with
             | Some vs ->
                 let rows = vs |> List.map (function WArr cs when cs |> List.forall (fun c -> rankOfVal c = 0) -> Some cs | _ -> None)
                 if rows |> List.exists Option.isNone then blocked "prodsum of operands that are not rank-1 samples"
                 else
                     let rows = rows |> List.map Option.get
                     let n = rows.Head.Length
                     if rows |> List.exists (fun r -> r.Length <> n) then blocked "operands of different lengths"
                     else
                         let mulK = scalarBinOp kind OpMul e
                         let addK = scalarBinOp kind OpAdd e
                         let product (t: int) =
                             rows.Tail |> List.fold (fun acc r -> acc |> Option.bind (fun a -> mulK a r[t])) (Some rows.Head[t])
                         let zero = match rows.Head with WInt _ :: _ -> WInt 0L | _ -> WFloat 0.0
                         List.init n id
                         |> List.fold (fun acc t -> acc |> Option.bind (fun a -> product t |> Option.bind (addK a))) (Some zero)
             | None -> None)
        | TExprExtents arr ->
            (match go arr with
             | Some (WArr cs) when cs |> List.forall (fun c -> rankOfVal c = 0) -> Some (WInt (int64 cs.Length))
             | Some _ -> blocked "extents of a value that is not a rank-1 sample"
             | None -> None)
        // A positional read of a sampled array (a parameter, a lambda's
        // parameter, or any array-valued subexpression).
        | TExprIndex (arrE, idxs, _) when not (List.isEmpty idxs) && isSampled locals arrE && splitsGroup arrE.Type idxs.Length ->
            blocked "a partial read of a compact index group"
        | TExprApp (fE, idxs) when not (List.isEmpty idxs) && isSampled locals fE && splitsGroup fE.Type idxs.Length ->
            blocked "a partial read of a compact index group"
        | TExprIndex (arrE, idxs, _) when not (List.isEmpty idxs) && isSampled locals arrE ->
            (match go arrE, goAll idxs with
             | Some v, Some cs when cs |> List.forall (function WInt _ -> true | _ -> false) ->
                 readAt v (cs |> List.map (function WInt i -> i | _ -> 0L))
             | Some _, Some _ -> blocked "an array read at non-integer coordinates"
             | _ -> None)
        // Application IS indexing (curried): `a(i)` on a sampled array.
        | TExprApp (fE, idxs) when not (List.isEmpty idxs) && isSampled locals fE ->
            (match go fE, goAll idxs with
             | Some (WArr _ as v), Some cs when cs |> List.forall (function WInt _ -> true | _ -> false) ->
                 readAt v (cs |> List.map (function WInt i -> i | _ -> 0L))
             | Some _, Some _ -> blocked "an application of a value that is not a sampled array"
             | _ -> None)
        // A call of a pure, non-recursive user function: its body with the
        // arguments substituted for its parameters (D12). Substitution is
        // capture-free (binder ids are globally unique); a body outside the
        // rewritable world answers None, as an unevaluable kernel does.
        | TExprApp ({ Kind = TExprVar (fname, fid, _) }, args) when inlineDepth < 16 ->
            inlineBudget <- inlineBudget + 1
            if inlineBudget > 256 then blocked "a call chain past the inlining budget"
            // The callee's parameters are replaced by the argument expressions:
            // an argument that writes would run once per use.
            elif args |> List.exists exprMayWrite then blocked $"a call to `{fname}` with an argument that writes" else
            (match inlineFn fid with
             | Some (ps, fbody) when ps.Length = args.Length ->
                 let substituted =
                     List.zip ps args
                     |> List.fold (fun acc (p, a) -> acc |> Option.bind (substVar p a)) (Some fbody)
                 (match substituted with
                  | Some b ->
                      inlineDepth <- inlineDepth + 1
                      try go (flattenBindings b)
                      finally inlineDepth <- inlineDepth - 1
                  | None -> blocked $"a call to `{fname}` whose body could not be substituted")
             | _ -> blocked $"a call to `{fname}` (not a pure, non-recursive user function)")
        // A read of a CAPTURED array at integer coordinates (not a parameter
        // or a fixed other input): a sampled cell value (see `cell`).
        | TExprIndex ({ Kind = TExprVar (name, aid, _) } as arrE, idxs, _)
                when aid <> pi && aid <> pj && not (fixedIdx.ContainsKey aid) && not (List.isEmpty idxs) ->
            let coords = idxs |> List.map go
            if coords |> List.forall (function Some (WInt _) -> true | _ -> false) then
                (match cell name aid arrE.Type (coords |> List.map (function Some (WInt i) -> i | _ -> 0L)) e with
                 | Some v -> Some v
                 | None -> blocked $"a read of the captured array `{name}` through a structured index slot")
            elif coords |> List.exists Option.isNone then None
            else blocked $"a read of the captured array `{name}` at non-integer coordinates"
        | _ -> blocked (describeConstruct e)
    /// Does this expression evaluate to a sampled array (so a read of it is
    /// a positional read the evaluator answers)? A parameter or lambda
    /// parameter sampled as an array, or a non-variable array expression.
    /// A block's statements in order (READ AFTER WRITE), then its value.
    and evBlock (locals: Map<IRId, WitnessVal>) (stmts: TypedStmt list) (final: TypedExpr option) : WitnessVal option =
        let rec step (ls: Map<IRId, WitnessVal>) (ss: TypedStmt list) =
            match ss with
            | [] ->
                (match final with
                 | Some f -> ev ls f
                 | None -> Some unitVal)
            | TStmtLet b :: rest when b.Destructure = DSPositional && List.isEmpty b.SubBindings && List.isEmpty b.PostChecks ->
                (match b.Value.Kind with
                 | TExprLambda li ->
                     localLambdas[b.VarId] <- li
                     store.Remove b.VarId |> ignore
                     step ls rest
                 | _ ->
                     match ev ls (flattenPure b.Value) with
                     | Some v -> step (bindFresh ls b.VarId v) rest
                     | None -> None)
            | (TStmtAssign (lhs, rhs) | TStmtExpr { Kind = TExprAssign (lhs, rhs) }) :: rest ->
                (match evAssign ls lhs rhs with
                 | Some () -> step ls rest
                 | None -> None)
            | TStmtExpr x :: rest ->
                (match ev ls x with
                 | Some _ -> step ls rest
                 | None -> None)
            | _ :: _ -> blocked "a statement the evaluator does not run (a destructuring or mutual `let`)"
        step locals stmts
    /// One write: a whole name (a local, a captured `let mut`) takes the
    /// value; a cell of a scratch array (scratchArraysOf) is replaced. A
    /// write into any other array -- a captured one, a parameter, a view --
    /// could reach storage another name reads, and is not evaluated.
    and evAssign (locals: Map<IRId, WitnessVal>) (lhs: TypedExpr) (rhs: TypedExpr) : unit option =
        match lhs.Kind with
        | TExprVar (_, id, _) ->
            (match ev locals rhs with
             | Some v ->
                 store[id] <- v
                 Some ()
             | None -> None)
        | TExprIndex ({ Kind = TExprVar (name, id, _) }, [ ix ], _) | TExprApp ({ Kind = TExprVar (name, id, _) }, [ ix ]) ->
            if not (scratch.Contains id) then blockedU $"a write into `{name}`, an array the body does not make"
            else
                // The subscript and the value first (either may write the
                // array), then the array as it is at the write.
                match ev locals ix with
                | None -> None
                | Some (WInt k) ->
                    (match ev locals rhs with
                     | None -> None
                     | Some v ->
                         let current =
                             match store.TryGetValue id with
                             | true, w -> Some w
                             | _ -> Map.tryFind id locals
                         match current with
                         | Some (WArr cs) when k >= 0L && k < int64 cs.Length ->
                             store[id] <- WArr (cs |> List.mapi (fun i c -> if int64 i = k then v else c))
                             Some ()
                         | Some (WArr _) -> blockedU "a write outside the scratch array's extent"
                         | _ -> blockedU "a write into a scratch array the evaluator does not hold")
                | Some _ -> blockedU "a write into a scratch array at a non-integer coordinate"
        | TExprIndex ({ Kind = TExprVar (name, _, _) }, _, _) | TExprApp ({ Kind = TExprVar (name, _, _) }, _) ->
            blockedU $"a write into `{name}`, an array the body does not make"
        | _ -> blockedU "a write through a field, a view or a tuple member"
    and isSampled (locals: Map<IRId, WitnessVal>) (arrE: TypedExpr) : bool =
        match arrE.Kind with
        | TExprVar (_, id, _) when store.ContainsKey id ->
            (match store[id] with
             | WArr _ -> true
             | _ -> false)
        | TExprVar (_, id, _) ->
            (match Map.tryFind id locals with
             | Some (WArr _) -> true
             | Some _ -> false
             | None ->
                 if id = pi then (match curX with Choice2Of2 _ -> true | _ -> false)
                 elif id = pj then (match curY with Choice2Of2 _ -> true | _ -> false)
                 elif fixedIdx.ContainsKey id then (match shapeOf id with SampleArray _ -> true | _ -> false)
                 else false)
        // A curried read `a(i)(j)`: sampled when its head is.
        | TExprApp (f, _) | TExprIndex (f, _, _) -> isSampled locals f
        | _ -> true
    /// A loop-object apply `method_for(ops..) <@> k` (implicit lifting
    /// synthesizes these for elementwise array arithmetic too): each operand
    /// is iterated over its leading axes down to the kernel's input rank and
    /// the kernel runs per cell -- CO-ITERATED (zip, or one operand: one
    /// shared walk, operands of one length) or as an OUTER PRODUCT (operand
    /// order, each operand's iterated axes in turn). The kernel is a lambda,
    /// an operator section or a pure user function.
    and evApply (locals: Map<IRId, WitnessVal>) (e: TypedExpr) (info: TypedApplyInfo) : WitnessVal option =
        let ops =
            match info.Arrays with
            | [ { Kind = TExprZip es } ] -> es
            | arrs -> arrs
        // A range over several index types is the outer product of its axes: one
        // operand, and one kernel parameter, per axis.
        let coIter = (ops.Length = 1 && (match ops.Head.Kind with TExprRange ixs -> ixs.Length = 1 | _ -> true)) || not info.SharedIndexTypes.IsEmpty
        let single (op: TypedExpr) (ix: IRIndexType) = { op with Kind = TExprRange [ ix ] }
        let ops, inputRanks =
            if info.KernelInputRanks.Length <> ops.Length then ops, info.KernelInputRanks
            else
                List.zip ops info.KernelInputRanks
                |> List.collect (fun (op, r) ->
                    match op.Kind with
                    | TExprRange ixs when ixs.Length > 1 -> ixs |> List.map (fun ix -> (single op ix, r))
                    | _ -> [ (op, r) ])
                |> List.unzip
        // Halo operands hand the kernel a window, not an integer.
        (match info.Kernel.Kind with
         | TExprLambda li when li.Params.Length = ops.Length ->
             List.zip li.Params ops |> List.iter (fun (p, op) ->
                 match op.Kind with
                 | TExprRange [ ix ] when ix.Tag |> Option.exists (fun t -> t.StartsWith haloWinTagPrefix) -> windows.Add p.VarId |> ignore
                 | _ -> ())
         | _ -> ())
        let n = ops.Length
        let kind = elemKindOf e.Type
        let bindRun (ps: IRId list) (body: TypedExpr) (vs: WitnessVal list) =
            ev (List.fold2 (fun (m: Map<IRId, WitnessVal>) p v -> Map.add p v m) locals ps vs) body
        let kernel : (WitnessVal list -> WitnessVal option) option =
            match info.Kernel.Kind with
            // A kernel that writes runs once per cell in an order the
            // evaluator does not model: not evaluated.
            | TExprLambda li when li.Params.Length = n && not (exprMayWrite li.Body) ->
                let b = flattenBindings li.Body
                Some (bindRun (li.Params |> List.map (_.VarId)) b)
            | TExprSection op when n = 2 ->
                Some (fun vs -> lift2 (scalarBinOp kind op info.Kernel) vs[0] vs[1])
            | TExprVar (_, fid, _) ->
                (match inlineFn fid with
                 | Some (ps, fbody) when ps.Length = n -> Some (bindRun ps (flattenBindings fbody))
                 | _ -> None)
            | _ -> None
        if info.IsComposeApply then blocked "a composed loop object"
        elif inputRanks.Length <> n then blocked "a loop-object apply whose kernel inputs do not match its operands"
        else
        let operand (x: TypedExpr) =
            match x.Kind with
            | TExprRange [ ix ] ->
                (match rangeCells ix with
                 | Some (cells, _) -> Some (WArr cells)
                 | None -> blocked "a range the evaluator does not sample")
            | _ -> ev locals x
        let goAll (es: TypedExpr list) =
            let rs = es |> List.map operand
            if rs |> List.forall Option.isSome then Some (rs |> List.map Option.get) else None
        match kernel, goAll ops with
        | None, _ -> blocked "a loop-object apply whose kernel the evaluator does not run"
        | Some _, None -> None
        | Some k, Some vs ->
            let depths = List.map2 (fun v r -> rankOfVal v - r) vs inputRanks
            if depths |> List.exists (fun d -> d < 0) then blocked "a loop-object apply over an operand below its kernel's input rank"
            elif List.exists2 (fun (op: TypedExpr) d -> splitsGroup op.Type d) ops depths then blocked "a loop over part of a compact index group"
            elif coIter then
                let d = depths.Head
                if depths |> List.exists (fun x -> x <> d) then blocked "a co-iteration of operands of different depths"
                else
                    let rec walk (cur: WitnessVal list) (depth: int) : WitnessVal option =
                        if depth = 0 then k cur
                        else
                            let lens = cur |> List.map (function WArr cs -> cs.Length | _ -> -1)
                            if lens |> List.exists (fun l -> l <> lens.Head || l < 0) then blocked "operands of different lengths"
                            else
                                let rs = List.init lens.Head (fun i -> walk (cur |> List.map (function WArr cs -> cs[i] | v -> v)) (depth - 1))
                                if rs |> List.forall Option.isSome then Some (WArr (rs |> List.map Option.get)) else None
                    walk vs d
            else
                // The cells the outer product will hold, before any is built.
                let rec iterCells (v: WitnessVal) (d: int) =
                    if d = 0 then 1L
                    else
                        match v with
                        | WArr (c :: _ as cs) -> int64 cs.Length * iterCells c (d - 1)
                        | _ -> 0L
                let total = List.fold2 (fun acc v d -> acc * iterCells v d) 1L vs depths
                if total > int64 evalCellBudget then blocked "an outer product past the evaluator's cell budget" else
                let rec outer (pending: (WitnessVal * int) list) (acc: WitnessVal list) : WitnessVal option =
                    match pending with
                    | [] -> k (List.rev acc)
                    | (v, 0) :: rest -> outer rest (v :: acc)
                    | (WArr cs, d) :: rest ->
                        let rs = cs |> List.map (fun c -> outer ((c, d - 1) :: rest) acc)
                        if rs |> List.forall Option.isSome then Some (WArr (rs |> List.map Option.get)) else None
                    | _ -> blocked "a read of a scalar"
                outer (List.zip vs depths) []
    /// `reduce(arr, kernel[, init])`: the innermost axis folded LEFT in
    /// ascending order, the seed (when given) first. The result's rank must
    /// agree with what the node's type promises (a rank-k operand folds to
    /// rank k - 1), else the construct is not modelled.
    and evReduce (locals: Map<IRId, WitnessVal>) (e: TypedExpr) (arr: TypedExpr) (kernel: TypedExpr) (init: TypedExpr option) : WitnessVal option =
        let kind = elemKindOf e.Type
        let step : (WitnessVal -> WitnessVal -> WitnessVal option) option =
            match kernel.Kind with
            | TExprSection op -> Some (fun a b -> lift2 (scalarBinOp kind op kernel) a b)
            | TExprLambda info when info.Params.Length = 2 && not (exprMayWrite info.Body) ->
                let p0 = info.Params[0].VarId
                let p1 = info.Params[1].VarId
                let kbody = flattenBindings info.Body
                Some (fun a b -> ev (locals |> Map.add p0 a |> Map.add p1 b) kbody)
            | _ -> None
        match step with
        | None -> blocked "a reduction whose kernel is not a builtin operator or a two-parameter lambda"
        | Some _ when not (List.isEmpty (compactGroups arr.Type)) -> blocked "a reduction over a compact index group"
        | Some step ->
            let seed =
                match init with
                | None -> Some None
                | Some i -> ev locals i |> Option.map Some
            // A fold typed as a scalar over a rank-k operand folds every cell in
            // row-major order (`axes = k`, read back by foldNests).
            let rec cellsOf (v: WitnessVal) = match v with WArr cs -> cs |> List.collect cellsOf | c -> [ c ]
            let operand =
                match ev locals arr with
                | Some (WArr _ as v) when rankOfVal v > 1 && typeRank e.Type = Some 0 -> Some (WArr (cellsOf v))
                | v -> v
            match operand, seed with
            | Some (WArr _ as v), Some seedV ->
                let rec foldInner (v: WitnessVal) : WitnessVal option =
                    match v with
                    | WArr cs when cs |> List.forall (fun c -> rankOfVal c = 0) ->
                        (match seedV, cs with
                         | Some s, _ -> cs |> List.fold (fun acc c -> acc |> Option.bind (fun a -> step a c)) (Some s)
                         | None, c0 :: rest -> rest |> List.fold (fun acc c -> acc |> Option.bind (fun a -> step a c)) (Some c0)
                         | None, [] -> blocked "a reduction of an empty sample")
                    | WArr rows ->
                        let rs = rows |> List.map foldInner
                        if rs |> List.forall Option.isSome then Some (WArr (rs |> List.map Option.get)) else None
                    | _ -> blocked "a reduction of a scalar"
                (match foldInner v with
                 | Some r ->
                     (match typeRank e.Type with
                      | Some k when k <> rankOfVal r -> blocked "a reduction whose result shape the evaluator does not model"
                      | None when rankOfVal v > 1 -> blocked "a reduction whose result shape the evaluator does not model"
                      | _ -> Some r)
                 | None -> None)
            | Some _, Some _ -> blocked "a reduction of a value that is not a sampled array"
            | _ -> None
    /// One evaluation: Ok value, Error panic message, or None (no evaluation).
    let runFrom (keepState: bool) (a: Choice<float, WitnessVal>) (b: Choice<float, WitnessVal>) : Result<WitnessVal, string> option =
        inlineBudget <- 0
        if not keepState then store.Clear()
        curX <- a
        curY <- b
        try ev Map.empty body |> Option.map Ok
        with WitnessPanic msg -> Some (Error msg)
    let run = runFrom false
    /// The two orders of one sample. Both from one state; or, IN SEQUENCE (a
    /// value that reads what earlier calls left, G447), as the calls dense
    /// storage makes over the two-cell array [a, b]: f(a, a), then f(a, b),
    /// then f(b, a), each from the state the one before left -- compact
    /// storage makes the first two only and answers the third with the second.
    let bothOrders (a: Choice<float, WitnessVal>) (b: Choice<float, WitnessVal>) =
        if inSequence then
            match run a a with
            | None -> (None, None)
            | Some _ ->
                let u = runFrom true a b
                (u, runFrom true b a)
        else
            let u = run a b
            (u, run b a)
    let rec finite (v: WitnessVal) =
        match v with
        | WFloat f -> System.Double.IsFinite f
        | WArr cs | WTup cs -> cs |> List.forall finite
        | WSum (_, Some p) -> finite p
        | _ -> true
    // The wrapping negation the law is stated in, at the RESULT's width: in
    // Int32, the negation of Int32.MinValue is itself.
    let resultIs32 = elemKindOf body.Type = Some ETInt32
    let rec negV (v: WitnessVal) =
        match v with
        | WInt i -> WInt (if resultIs32 then int64 (0 - int32 i) else 0L - i)
        | WFloat f -> WFloat (-f)
        | WArr cs -> WArr (cs |> List.map negV)
        | WTup cs -> WTup (cs |> List.map negV)
        | b -> b
    // The tolerance: integers and booleans exactly; floats within 1e-9
    // relative (absolute below magnitude 1) -- every sample is a small
    // integer or a dyadic fraction, so only reassociation-free rounding of
    // the two evaluation orders is absorbed. Arrays compare cell by cell and
    // must agree in shape.
    let rec lawHolds (expected: WitnessVal) (v: WitnessVal) =
        match expected, v with
        | WInt p, WInt q -> p = q
        | WBool p, WBool q -> p = q
        | WArr xs, WArr ys | WTup xs, WTup ys -> xs.Length = ys.Length && List.forall2 lawHolds xs ys
        | WSum (a, x), WSum (b, y) -> a = b && (match x, y with Some p, Some q -> lawHolds p q | None, None -> true | _ -> false)
        | WArr _, _ | _, WArr _ | WTup _, _ | _, WTup _ | WSum _, _ | _, WSum _ -> false
        | _ ->
            let p = asFloat expected
            let q = asFloat v
            abs (q - p) <= (if single then 1e-5 else 1e-9) * (max 1.0 (max (abs p) (abs q)))
    let render = renderWitnessVal
    // THE TRANSPOSED READING (formalism 8.3, the sharing partition): when
    // the body's RESULT is an outer product whose axes are produced by
    // iterating the swapped parameters themselves -- `method_for(x, y) <@> k`
    // -- the law compact storage relies on is not f(y, x) = f(x, y) but
    // f(y, x) = f(x, y) with those two axis groups exchanged, which is what
    // makes f(A, A) symmetric. `transposed` is (the result's leading axis
    // count, new position -> old axis) when that is the body's shape.
    let transposed : (int * int list) option =
        let rec peel (x: TypedExpr) =
            match x.Kind with
            | TExprCompute y | TExprPure y | TExprBlock ([], Some y) -> peel y
            | _ -> x
        match (peel body).Kind with
        | TExprApply info when not info.IsComposeApply && info.SharedIndexTypes.IsEmpty
                               && info.Arrays.Length >= 2 && info.KernelInputRanks.Length = info.Arrays.Length ->
            let rankOf (op: TypedExpr) =
                match op.Kind with
                | TExprVar (_, id, _) when id = pi || id = pj || fixedIdx.ContainsKey id ->
                    (match shapeOf id with
                     | SampleArray (r, _, _, _) -> Some r
                     | SampleScalar -> Some 0
                     | SampleTuple _ | SampleSum _ | SampleUnsupported _ -> None)
                | _ -> None
            let posOf (id: IRId) =
                info.Arrays |> List.tryFindIndex (fun op -> match op.Kind with TExprVar (_, v, _) -> v = id | _ -> false)
            let depths = List.map2 (fun op r -> rankOf op |> Option.map (fun rk -> rk - r)) info.Arrays info.KernelInputRanks
            match posOf pi, posOf pj with
            | Some kp, Some kq when depths |> List.forall Option.isSome ->
                let ds = depths |> List.map Option.get
                if ds |> List.exists (fun d -> d < 0) || ds[kp] <> ds[kq] || ds[kp] = 0 then None
                else
                    let offsets = ds |> List.scan (+) 0
                    let starts = offsets |> List.take ds.Length
                    let total = List.sum ds
                    let perm =
                        List.init total (fun p ->
                            let k = starts |> List.findIndexBack (fun o -> o <= p)
                            let src = if k = kp then kq elif k = kq then kp else k
                            offsets[src] + (p - offsets[k]))
                    Some (total, perm)
            | _ -> None
        | _ -> None
    let transposedNote =
        (if transposed.IsSome then " (as the transposed law: the result's axes follow the swapped parameters)" else "")
        + (if inSequence then " (the value reads what earlier calls left, and the second call runs after the first: compact storage would skip it and answer with the first value)" else "")
    /// `v` with its leading axes permuted by `transposed` (None when the value
    /// does not have that many axes).
    let permuteResult (v: WitnessVal) : WitnessVal option =
        match transposed with
        | None -> Some v
        | Some (total, perm) ->
            let rec lens (x: WitnessVal) (d: int) =
                if d = 0 then Some []
                else
                    match x with
                    | WArr (c :: _ as cs) -> lens c (d - 1) |> Option.map (fun r -> cs.Length :: r)
                    | _ -> None
            let rec getAt (x: WitnessVal) (idx: int list) =
                match idx, x with
                | [], _ -> Some x
                | i :: rest, WArr cs when i < cs.Length -> getAt cs[i] rest
                | _ -> None
            match lens v total with
            | None -> None
            | Some ls ->
                let newLens = perm |> List.map (fun old -> ls[old])
                let rec build (prefix: int list) (remaining: int list) =
                    match remaining with
                    | [] ->
                        let ni = List.rev prefix
                        let oi = List.init total (fun a -> ni[perm |> List.findIndex (fun o -> o = a)])
                        getAt v oi
                    | l :: rest ->
                        let rs = List.init l (fun i -> build (i :: prefix) rest)
                        if rs |> List.forall Option.isSome then Some (WArr (rs |> List.map Option.get)) else None
                build [] newLens
    let witness (failure: LawFailure) =
        { Reading = transposedNote
          Failure = failure
          Fixed = others |> List.choose (fun id ->
                      match fixedSeen.TryGetValue id with
                      | true, v -> Some (id, render v)
                      | _ ->
                          match fixedArrays.TryGetValue ((id, curLen, curSet)) with
                          | true, v -> Some (id, render v)
                          | _ -> None)
          Captured =
              (capturedOrder |> Seq.map (fun (n, id) -> (n, render captured[id])) |> List.ofSeq)
              @ (cellOrder |> Seq.map (fun (label, key) -> (label, render cells[key])) |> List.ofSeq) }
    // The sample plan. Two scalar parameters: the five scalar pairs, as
    // before. Array parameters (either of the pair at rank >= 1): both at
    // one shape -- the pair of ranks must agree -- every axis of length 1,
    // 2, 3, each with the integer-valued and then the fractional value set.
    let shapeX = shapeOf pi
    let shapeY = shapeOf pj
    // A second scale (above 10 and below -10) reaches bodies whose domain is
    // shifted (`sqrt(a - 10.0)`).
    // LITERAL-DIRECTED SAMPLES: a body that tests its inputs against
    // constants (`match x + y with | 1 -> x`, `if a == 3`) differs from its
    // swap only near those constants, which the fixed pools rarely reach.
    // Every pair of distinct values from the body's literals, their
    // neighbours and -1, 0, 1 (at most 12 values) is sampled too, and each
    // such value on the diagonal.
    let directed : float list =
        let found = System.Collections.Generic.List<float>()
        // Up to 2^53, where every integer is exact (a literal near the end of
        // the Int32 range is where a body that tests it differs).
        let add (v: float) = if System.Double.IsFinite v && abs v <= 9007199254740992.0 && not (found.Contains v) then found.Add v
        let rec pat (p: TypedPattern) =
            match p.Kind with
            | TPatLit (LitInt n) -> add (float n)
            | TPatLit (LitFloat f) -> add f
            | TPatTuple ps -> List.iter pat ps
            | TPatGuarded (inner, _) -> pat inner
            | _ -> ()
        // TAILCALLS-OFF: recurses over the body; StackGuard line.
        let rec scan (e: TypedExpr) =
            StackGuard.check "type checking" e.Span
            match e.Kind with
            | TExprLit (LitInt n) -> add (float n)
            | TExprLit (LitFloat f) -> add f
            | TExprMatch (_, cases) -> cases |> List.iter (fun c -> pat c.Pattern)
            | _ -> ()
            match claimChildren e with
            | Some cs -> List.iter scan cs
            | None -> ()
        StackGuard.abstainWhenTooDeep (fun () -> scan body) (fun () -> ())
        let lits = found |> Seq.truncate 4 |> List.ofSeq
        if lits.IsEmpty then []
        else
            lits @ (lits |> List.collect (fun v -> [ v - 1.0; v + 1.0 ])) @ [ -1.0; 0.0; 1.0 ]
            |> List.filter (fun v -> not isInt || v = System.Math.Floor v)
            |> List.distinct |> List.truncate 12
    let directedPairs = [ for a in directed do for b in directed do if a < b then yield (a, b) ]
    let scalarSamples =
        (if isInt then [ (2.0, 1.0); (1.0, 3.0); (3.0, 5.0); (-2.0, 7.0); (4.0, 9.0); (12.0, 15.0); (-13.0, -11.0) ]
         else [ (2.0, 1.0); (1.0, 3.0); (0.5, 4.0); (-1.5, 2.5); (3.0, 5.0); (12.0, 15.0); (-13.0, -11.0) ])
        // Opposite values: where a body that compares magnitudes ties.
        @ (if isInt then [ (3.0, -3.0) ] else [ (3.0, -3.0); (0.5, -0.5) ])
        @ directedPairs
    let scalarDiagonal = (if isInt then [ 2.0; -3.0; 5.0; 12.0; -13.0 ] else [ 2.0; -1.5; 0.5; 12.0; -13.0 ]) @ directed
    // Rows: both at one shape -- every axis of length 1, 2, 3, each with the
    // integer-valued and then the fractional value set.
    // A declared static shape is sampled at exactly that shape (never at one
    // the type excludes); an open shape at every axis of length 1, 2, 3. A
    // sample past the cell budget is not taken: the claim is not evaluated.
    let rowPlan (rank: int) (ex: bool option) (ey: bool option) (axes: int option list) (sym: (int * int * int) list)
                : Result<((unit -> unit) * Choice<float, WitnessVal> * Choice<float, WitnessVal>) list * ((unit -> unit) * Choice<float, WitnessVal>) list, string> =
        let axes = axesOf rank axes
        // (the length the open axes take, the sample's shape): a static axis
        // keeps its extent in every sample; with no open axis there is one shape.
        let shapeLists =
            if axes |> List.forall Option.isSome then
                let sh = axes |> List.map Option.get
                [ ((match sh with l :: _ -> l | [] -> 1), sh) ]
            else [ 1; 2; 3 ] |> List.map (fun l -> (l, axes |> List.map (fun a -> defaultArg a l)))
        match shapeLists |> List.tryFind (fun (_, lens) -> cellsOf lens > int64 sampleCellBudget) with
        | Some (_, lens) ->
            Error (if axes |> List.exists Option.isSome then $"a declared extent past the sampling budget ({cellsText lens}, budget {sampleCellBudget})"
                   else $"a rank-{rank} sample past the sampling budget ({cellsText lens}, budget {sampleCellBudget})")
        | None ->
        let shapes = [ for (l, lens) in shapeLists do for set in [ 0; 1 ] do yield (l, lens, set) ]
        let at (l: int, _: int list, set) () =
            curLen <- l
            curSet <- set
        // Arrays are built under their own shape.
        let mk (l, lens, set) (role: int) (eInt: bool option) =
            at (l, lens, set) ()
            sampleArray role lens (paramAsInt eInt) sym
        Ok (shapes |> List.map (fun s -> (at s, Choice2Of2 (mk s 0 ex), Choice2Of2 (mk s 1 ey))),
            shapes |> List.map (fun s -> (at s, Choice2Of2 (mk s 0 ex))))
    /// Per sample: (set the current shape, first input, second input); per
    /// diagonal sample: (set the shape, the input).
    let plan : Result<((unit -> unit) * Choice<float, WitnessVal> * Choice<float, WitnessVal>) list * ((unit -> unit) * Choice<float, WitnessVal>) list, string> =
        let noSetup () = ()
        match shapeX, shapeY with
        | SampleUnsupported what, _ | _, SampleUnsupported what -> Error what
        | SampleScalar, SampleScalar ->
            Ok (scalarSamples |> List.map (fun (a, b) -> (noSetup, Choice1Of2 a, Choice1Of2 b)),
                scalarDiagonal |> List.map (fun a -> (noSetup, Choice1Of2 a)))
        // Two tuples of one arity (a fold's accumulators, G449): member m of a
        // sample is the scalar seed shifted by 3 * m, so the members differ.
        | SampleTuple kx, SampleTuple ky when kx.Length = ky.Length ->
            let tup (ks: bool option list) (v: float) =
                WTup (ks |> List.mapi (fun m k ->
                    let x = v + 3.0 * float m
                    if defaultArg k isInt then WInt (int64 x) else WFloat x))
            Ok (scalarSamples |> List.map (fun (a, b) -> (noSetup, Choice2Of2 (tup kx a), Choice2Of2 (tup ky b))),
                scalarDiagonal |> List.map (fun a -> (noSetup, Choice2Of2 (tup kx a))))
        // Two values of one sum type: every pair of constructors (the first
        // six), each at two seeds, and each constructor with itself.
        | SampleSum cx, SampleSum cy when cx = cy && not cx.IsEmpty ->
            let cs = cx |> List.truncate 6
            Ok ([ for a in cs do
                    for b in cs do
                        for (u, v) in [ (2.0, 1.0); (1.5, 4.0) ] do yield (noSetup, Choice2Of2 (sumVal a u), Choice2Of2 (sumVal b v)) ],
                [ for a in cs do for u in [ 2.0; -1.5 ] do yield (noSetup, Choice2Of2 (sumVal a u)) ])
        | SampleArray (rx, _, _, sx), SampleArray (ry, _, _, sy) when rx = ry && sx <> sy ->
            Error "two parameters of different storage classes"
        | SampleArray (rx, ex, lx, sx), SampleArray (ry, ey, ly, _) when rx = ry ->
            // Axis by axis: two declared extents must agree; one declared
            // extent is the axis's length for both (they are co-sampled).
            let merged =
                List.map2 (fun a b ->
                    match a, b with
                    | Some x, Some y when x <> y -> Error ()
                    | Some x, _ | _, Some x -> Ok (Some x)
                    | None, None -> Ok None) (axesOf rx lx) (axesOf ry ly)
            if merged |> List.exists Result.isError then Error "two parameters of different declared shapes"
            else rowPlan rx ex ey (merged |> List.map (function Ok v -> v | Error () -> None)) sx
        // One member of the pair is a row and the other is typed as a cell
        // (an open type defaults to one, and the checker can type an
        // elementwise partner of a row as its cell -- `a * a * b`): the claim
        // pairs interchangeable slots, and the storage it licenses keys on the
        // SAME array in both, which hands both the same rows. So both are
        // sampled as rows of that rank -- the claim as compact storage reads it.
        | SampleArray (r, e, l, s), SampleScalar | SampleScalar, SampleArray (r, e, l, s) -> rowPlan r e e l s
        | _ ->
            let txt (sh: SampleShape) =
                match sh with
                | SampleScalar -> "a scalar"
                | SampleArray (r, _, _, _) -> $"rank {r}"
                | SampleTuple ks -> $"a tuple of {ks.Length}"
                | SampleSum _ -> "a sum type"
                | SampleUnsupported w -> w
            Error $"two parameters of different shapes ({txt shapeX} and {txt shapeY})"
    // Every sample is tried (a refutation at any one decides), counting the
    // evaluations that ran to a value and noting whether any could not run.
    let mutable evaluated = 0
    let mutable unevaluable = false
    let renderIn (c: Choice<float, WitnessVal>) =
        match c with
        | Choice1Of2 v -> render (seedVal v)
        | Choice2Of2 w -> render w
    match plan with
    | Error what -> LawUnevaluated what
    | Ok (samples, diagonalSamples) ->
    let usesPair = usesVar pi body || usesVar pj body
    let swapFailure () =
        // Anticommutativity is a claim even about a body that ignores the pair:
        // a constant c != 0 has f(y, x) = c, not -c.
        if not usesPair && not negate && not inSequence then None
        else
            let shown (r: Result<WitnessVal, string>) =
                match r with
                | Ok w -> render w
                | Error msg -> $"a panic ({msg})"
            samples
            |> List.tryPick (fun (setup, a, b) ->
                setup ()
                match bothOrders a b with
                // ONE ORDER COMPLETES TO A FINITE VALUE AND THE OTHER DOES NOT
                // (a non-finite value or a panic): an observable difference,
                // a counterexample. Both not completing is no evidence.
                | Some ru, Some rv when (match ru with Ok u -> finite u | _ -> false) <> (match rv with Ok v -> finite v | _ -> false) ->
                    evaluated <- evaluated + 1
                    Some (witness (SwapLawFails (renderIn a, renderIn b, shown ru, shown rv, (if negate then "its negation" else shown ru))))
                | Some (Ok u), Some (Ok v) when finite u && finite v ->
                    evaluated <- evaluated + 1
                    match permuteResult u with
                    | None ->
                        unevaluable <- true
                        if blocker.IsNone then blocker <- Some "a result whose axes do not follow the swapped parameters"
                        None
                    | Some pu ->
                    let expected = if negate then negV pu else pu
                    if lawHolds expected v then None
                    else Some (witness (SwapLawFails (renderIn a, renderIn b, render u, render v, render expected)))
                | ru, rv ->
                    if ru.IsNone || rv.IsNone then unevaluable <- true
                    None)
    let diagonalFailure () =
        if not negate || inSequence then None
        else
            diagonalSamples
            |> List.tryPick (fun (setup, a) ->
                setup ()
                match run a a with
                | Some (Ok v) ->
                    evaluated <- evaluated + 1
                    let magnitude = match a with Choice1Of2 x -> abs x | Choice2Of2 _ -> 1.0
                    let rec isZero (v: WitnessVal) =
                        match v with
                        | WInt i -> i = 0L
                        | WBool _ -> true   // a boolean body has no sign law to store
                        | WFloat f -> not (System.Double.IsFinite f) || abs f <= (if single then 1e-5 else 1e-9) * (max 1.0 magnitude)
                        | WArr cs | WTup cs -> cs |> List.forall isZero
                        | WSum _ -> false
                    // Under the transposed reading the diagonal law is
                    // f(a, a) = -(f(a, a) with the axes exchanged).
                    let holds =
                        if transposed.IsSome then
                            match permuteResult v with
                            | Some pv -> lawHolds (negV pv) v
                            | None -> true
                        else isZero v
                    if holds then None
                    else Some (witness (DiagonalNonzero (renderIn a, render v)))
                | Some (Error msg) ->
                    Some (witness (DiagonalNonzero (renderIn a, $"a panic ({msg})")))
                | None ->
                    unevaluable <- true
                    None)
    match swapFailure () |> Option.orElseWith diagonalFailure with
    | Some w -> LawRefuted w
    | None ->
        if not usesPair && not negate && not inSequence then LawNotRead
        elif unevaluable then LawUnevaluated (defaultArg blocker "an unevaluable construct")
        elif evaluated = 0 then LawUnevaluated "no sample completed (every evaluation was non-finite or panicked)"
        else LawConsistent (evaluated, transposedNote)

/// The counterexample evaluator (checkSwapLawCore above). `isKeyTag`: is an
/// index type's name an EnumIdx, whose range yields keys? A body too deep to
/// walk is UNEVALUATED: the evaluator abstains, it never refutes (TAILCALLS-OFF).
let checkSwapLaw (inlineFn: IRId -> (IRId list * TypedExpr) option)
                 (arrayKey: string -> IRId -> IRId)
                 (shapeOf: IRId -> SampleShape)
                 (resolve: IRType -> IRType)
                 (pi: IRId) (pj: IRId) (others: IRId list) (negate: bool)
                 (isInt: bool) (isKeyTag: string -> bool) (body: TypedExpr)
                 : SwapLawOutcome =
    StackGuard.abstainWhenTooDeep
        (fun () -> checkSwapLawCore inlineFn arrayKey shapeOf resolve pi pj others negate false isInt isKeyTag body)
        (fun () -> LawUnevaluated "a body too deep to evaluate")

/// The same evaluator on a value that reads what EARLIER calls left (G447):
/// the two orders run one after the other, as dense storage runs them. Only
/// its refutations count (a real difference compact storage would hide); it
/// never makes such a claim CONSISTENT.
let checkSwapLawInSequence (inlineFn: IRId -> (IRId list * TypedExpr) option)
                           (arrayKey: string -> IRId -> IRId)
                           (shapeOf: IRId -> SampleShape)
                           (resolve: IRType -> IRType)
                           (pi: IRId) (pj: IRId) (others: IRId list) (negate: bool)
                           (isInt: bool) (isKeyTag: string -> bool) (body: TypedExpr)
                           : SwapLawOutcome =
    StackGuard.abstainWhenTooDeep
        (fun () -> checkSwapLawCore inlineFn arrayKey shapeOf resolve pi pj others negate true isInt isKeyTag body)
        (fun () -> LawUnevaluated "a body too deep to evaluate")

// Late tier: arity-polymorphic (Poly-pack) kernels -- the all-arity
// exchange law.
//
// A pack's adjacent pairs exist only per materialized arity, but the
// canonical head::tail recursion makes one decl-level check suffice for
// EVERY arity: g(x1) op...op g(xn) is fully symmetric when `op` is AC with
// the same g at base/step (AC-fold induction; antisymmetric `op` can't
// satisfy the SIGNED exchange law, so packs claim only PInv/PBottom, never
// PNeg). Wrapper kernels (comoment = mean(prod(a))) inherit this
// compositionally: invariant iff every pack-touching part whole-pack-calls an invariant function.

/// Unwrap a trivial block (`{ e }` with no statements) around an expression.
[<TailCall>]
let rec private unwrapBlock (e: TypedExpr) : TypedExpr =
    match e.Kind with
    | TExprBlock ([], Some inner) -> unwrapBlock inner
    | _ -> e

/// One arm of the pack-fold template: `{ let head :: tail = pack; EXPR }`.
/// Returns (headId, tailId, EXPR) when the arm has exactly that shape.
let private consArm (packId: IRId) (armBody: TypedExpr) : (IRId * IRId * TypedExpr) option =
    match (unwrapBlock armBody).Kind with
    | TExprBlock ([TStmtLet b], Some e) ->
        (match b.Destructure, b.SubBindings, b.Value.Kind with
         | DSConsRest, [(_, headId, _); (_, tailId, _)], TExprVar (_, vid, _) when vid = packId ->
             Some (headId, tailId, e)
         | _ -> None)
    | _ -> None

/// The all-arity pack-fold template check for Poly-pack function `fname` with pack parameter `packId`:
///
///     match arity(pack) with
///     | 1 -> { let head :: tail = pack; g(head) }
///     | _ -> { let head :: tail = pack; g(head) op fname(tail) }
///
/// PInv when `op` is associative AND commutative (+ * && ||), the two g's
/// are one function of the head, and neither touches a tail or the pack.
/// Else PBottom; PNeg is impossible (no signed exchange law).
///
/// ONE FUNCTION OF THE HEAD: structurally identical (mirrorEq over the head
/// binders), or equal in the ring normal form with the base's head renamed
/// to the step's -- which reads a term the node-by-node comparison does not
/// (`h - reduce(h, (+)) / Float64(extents(h))`, typed through implicit lifting).
///
/// A SELECTION BY ONE COMPARISON is the other associative, commutative step:
/// `if g(head) > fname(tail) then g(head) else fname(tail)`, in any spelling
/// (either comparison, either order of its operands, either order of the
/// arms), returns the larger of the two every time or the smaller every
/// time -- a maximum or a minimum fold over ordered values.
let deducePackFold (inlineFn: IRId -> (IRId list * TypedExpr) option)
                   (fname: string) (packName: string) (packId: IRId) (body: TypedExpr) : Parity =
    let isAcOp op = match op with OpAdd | OpMul | OpAnd | OpOr -> true | _ -> false
    let sameTerm (h1: IRId) (h2: IRId) (baseG: TypedExpr) (g: TypedExpr) =
        mirrorEq h1 h2 baseG g
        || StackGuard.abstainWhenTooDeep
               (fun () ->
                   match polyNormalForm inlineFn id (fun v -> if v = h1 then h2 else v) baseG, polyNormalForm inlineFn id id g with
                   | Some a, Some b -> (Pn.add a (Pn.neg b)).IsEmpty
                   | _ -> false)
               (fun () -> false)
    // Two spellings of one expression (variables by binder, no pair swapped).
    let same (x: TypedExpr) (y: TypedExpr) = mirrorEq System.Int32.MinValue System.Int32.MinValue x y
    // The step as a binary operation: written `l op r`, or the cellwise map
    // implicit lifting types an elementwise `l op r` over two arrays as
    // (`method_for(zip(l, r)) <@> lambda(p, q) -> p op q`, or a section).
    // (An array-valued arm is forced where it is written: `|> compute` wraps it.)
    let rec peel (e: TypedExpr) : TypedExpr =
        match (unwrapBlock e).Kind with
        | TExprCompute x | TExprPure x -> peel x
        | _ -> unwrapBlock e
    let asBinOp (e: TypedExpr) : (BinOp * TypedExpr * TypedExpr) option =
        match (peel e).Kind with
        | TExprBinOp (_, op, l, r) -> Some (op, l, r)
        | TExprApply info when not info.IsComposeApply && not info.SharedIndexTypes.IsEmpty
                               && info.KernelInputRanks = [ 0; 0 ] ->
            let ops =
                match info.Arrays with
                | [ { Kind = TExprZip es } ] -> es
                | arrs -> arrs
            (match ops, info.Kernel.Kind with
             | [ l; r ], TExprSection op -> Some (op, l, r)
             | [ l; r ], TExprLambda li when li.Params.Length = 2 ->
                 let (p, q) = (li.Params[0].VarId, li.Params[1].VarId)
                 (match (unwrapBlock li.Body).Kind with
                  | TExprBinOp (_, op, { Kind = TExprVar (_, a, _) }, { Kind = TExprVar (_, b, _) }) when a = p && b = q -> Some (op, l, r)
                  | TExprBinOp (_, op, { Kind = TExprVar (_, a, _) }, { Kind = TExprVar (_, b, _) }) when a = q && b = p -> Some (op, r, l)
                  | _ -> None)
             | _ -> None)
        | _ -> None
    match (unwrapBlock body).Kind with
    | TExprMatch (scrut, [case1; caseN]) ->
        let scrutIsArity =
            match (unwrapBlock scrut).Kind with
            | TExprArity n -> n = packName
            | _ -> false
        let case1Ok =
            match case1.Pattern.Kind, case1.Guard with
            | TPatLit (LitInt 1L), None -> true
            | _ -> false
        let caseNOk =
            match caseN.Pattern.Kind, caseN.Guard with
            | TPatWild, None -> true
            | _ -> false
        // The EMPTY-PACK base, `| 0 -> c` with `c` free of the pack: the fold
        // is g(x1) op ... op g(xn) op c, symmetric at every arity for the
        // same reason (one g, an associative and commutative `op`).
        let case0Ok =
            match case1.Pattern.Kind, case1.Guard with
            | TPatLit (LitInt 0L), None -> not (usesVar packId case1.Body)
            | _ -> false
        if not (scrutIsArity && (case1Ok || case0Ok) && caseNOk) then PBottom
        else
            match consArm packId caseN.Body with
            | Some (h2, t2, stepExpr) ->
                let selfCallOn (e: TypedExpr) =
                    match e.Kind with
                    | TExprApp ({ Kind = TExprVar (n, _, _) }, [{ Kind = TExprVar (_, aid, _) }]) ->
                        n = fname && aid = t2
                    | _ -> false
                let stepG =
                    match asBinOp stepExpr, (peel stepExpr).Kind with
                    | Some (op, l, r), _ when isAcOp op ->
                        if selfCallOn r then Some l
                        elif selfCallOn l then Some r
                        else None
                    | _, TExprIf ({ Kind = TExprBinOp (_, (OpLt | OpLe | OpGt | OpGe), a, b) }, t, f) ->
                        // The comparison is between the term and the fold of
                        // the tail; the arms are those same two.
                        let term =
                            if selfCallOn a && not (selfCallOn b) then Some b
                            elif selfCallOn b && not (selfCallOn a) then Some a
                            else None
                        term |> Option.filter (fun g ->
                            (same t g && selfCallOn f) || (selfCallOn t && same f g))
                    | _ -> None
                match stepG with
                | Some g when not (usesVar t2 g) && not (usesVar packId g) ->
                    if case0Ok then PInv
                    else
                        match consArm packId case1.Body with
                        | Some (h1, t1, baseG) when sameTerm h1 h2 baseG g
                                                    && not (usesVar t1 baseG) && not (usesVar packId baseG) ->
                            PInv
                        | _ -> PBottom
                | _ -> PBottom
            | None -> PBottom
    | _ -> PBottom

/// Compositional pack parity for WRAPPER functions: is the body invariant
/// under any permutation of the pack's elements? Invariance composes
/// through EVERY operator (permuting invariant subvalues changes nothing).
/// Base cases: expressions untouching the pack, `arity(pack)`, a whole-pack
/// call to an already-invariant function, and the bare pack itself (unknown).
///
/// A block's `let head :: tail = pack` names two more pack-touching binders
/// (`views`): the tail is a bare part of the pack (unknown), and the head is
/// read only as `extents(head)`. THE SHAPE OF THE HEAD is the same whichever
/// member is the head: the members a claim exchanges have one shape (compact
/// storage keys on ONE array in both slots; the evaluator samples a swapped
/// pair at one shape and the ring normal form reads their `extents` as one
/// atom). A plain `let` of an invariant value binds an invariant name.
let packParityOf (resolver: IRId -> Parity option) (packId: IRId) (body: TypedExpr) : Parity =
    let rec goIn (views: IRId list) (heads: IRId list) (e: TypedExpr) : Parity =
        let go = goIn views heads
        let touches (x: TypedExpr) = usesVar packId x || views |> List.exists (fun v -> usesVar v x)
        let allInv es = if es |> List.forall (fun x -> go x = PInv) then PInv else PBottom
        match e.Kind with
        | _ when not (touches e) -> PInv
        | TExprExtents { Kind = TExprVar (_, h, _) } when List.contains h heads -> PInv
        | TExprVar _ -> PBottom   // the bare pack, a tail, a head (pack-free vars hit the guard above)
        | TExprBlock (stmts, Some inner) when not (List.isEmpty stmts) ->
            let rec walk (vs: IRId list) (hs: IRId list) (ss: TypedStmt list) =
                match ss with
                | [] -> goIn vs hs inner
                | TStmtLet b :: rest ->
                    (match b.Destructure, b.SubBindings, (unwrapBlock b.Value).Kind with
                     | DSConsRest, [ (_, headId, _); (_, tailId, _) ], TExprVar (_, vid, _) when vid = packId ->
                         walk (headId :: tailId :: vs) (headId :: hs) rest
                     | DSPositional, [], _ when List.isEmpty b.PostChecks ->
                         if goIn vs hs b.Value = PInv then walk vs hs rest else PBottom
                     | _ -> PBottom)
                | _ -> PBottom
            walk views heads stmts
        | TExprApp ({ Kind = TExprVar (_, fid, _) }, args) ->
            let argOk (a: TypedExpr) =
                match a.Kind with
                | TExprVar (_, aid, _) when aid = packId ->
                    (match resolver fid with Some PInv -> true | _ -> false)
                | _ -> go a = PInv
            if args |> List.forall argOk then PInv else PBottom
        | TExprBinOp (_, _, l, r) -> allInv [l; r]
        | TExprUnaryOp (_, i) -> go i
        | TExprReduce (a, k, i) ->
            allInv ([a; k] @ (match i with Some x -> [x] | None -> []))
        | TExprExtents a -> go a
        | TExprIndex (a, idxs, _) -> allInv (a :: idxs)
        | TExprTuple es | TExprSequence es -> allInv es
        | TExprIf (c, t, f) -> allInv [c; t; f]
        | TExprField (o, _, _) -> go o
        | TExprMatch (scrut, cases) ->
            // Invariance composes through every construct, so each part need
            // only be invariant. Requiring the SCRUTINEE invariant keeps
            // pattern binders safe too: `match pack with h :: t` has a
            // bare-pack scrutinee (PBottom), so a decomposed binder is safe.
            allInv (scrut :: (cases |> List.collect (fun c ->
                c.Body :: (match c.Guard with Some g -> [g] | None -> [])
                        @ patGuardExprs c.Pattern)))
        | TExprBlock ([], Some inner) -> go inner
        | _ -> PBottom
    // Same normalization the fixed-arity entry points get: `{ let s =
    // prod(a); mean(s) }` flattens to `mean(prod(a))` for the wrapper walk
    // (deducePackFold keeps the RAW body; DSConsRest is skipped by flattening).
    goIn [] [] (flattenBindings body)

// Late tier, witness half: a declared comm/anticomm on a Poly pack.
//
// A pack is ONE declared parameter, so the decl-level witness (which builds
// its pairs from parameter indices) never saw a pair inside it, and IRMono
// expands the group per arity without re-checking it: `packdiv(a) where
// comm(a) = head / packdiv(tail)` stored a triangle and served 1/4 for 4
// (N2). The pack's pairs exist per ARITY, so the body is unrolled at small
// arities into the closed fixed-arity body `specializeFunction` builds for
// the primal -- `arity(view)` folded, `match arity(view)` reduced to its live
// arm, `let head :: tail = view` and `view[k]` resolved to expanded element
// parameters, the self call re-entered on the tail view -- and the ordinary
// witness runs on each claimed pair of the expanded group. Every shape
// outside that world answers None: no unrolled body, no witness, and the
// claim stays trusted exactly as before (a precision loss, never a false
// refusal).

/// The pack arities the witness tries. Two operands already exhibit most
/// failures; three and four catch folds whose small instances happen to hold.
let private packWitnessArities = [ 2; 3; 4 ]

/// Unroll a pack function body at a concrete view. `views` maps a pack-view
/// binder id (the declared pack, every `tail`) to the element expressions it
/// still holds; `viewNames` is the same by surface name, for `arity(name)`.
// TAILCALLS-OFF: `unrollPackBody` recurses over the pack body and every pack
// callee it unrolls; StackGuard line at its head, and `checkPackLaw` abstains
// (UNEVALUATED) when the guard trips.
let rec private unrollPackBody (packFn: IRId -> (string * IRId * string * IRId list * TypedExpr) option)
                               (fname: string) (declPackId: IRId) (declPackName: string)
                               (declBody: TypedExpr) (budget: int ref)
                               (views: Map<IRId, TypedExpr list>) (viewNames: Map<string, TypedExpr list>)
                               (e: TypedExpr) : TypedExpr option =
    StackGuard.check "type checking" e.Span
    let go = unrollPackBody packFn fname declPackId declPackName declBody budget views viewNames
    let gos (es: TypedExpr list) =
        let rs = es |> List.map go
        if rs |> List.forall Option.isSome then Some (rs |> List.map Option.get) else None
    let ok k = Some { e with Kind = k }
    let touchesView (x: TypedExpr) =
        views |> Map.exists (fun vid _ -> usesVar vid x)
    let viewOf (x: TypedExpr) =
        match (unwrapBlock x).Kind with
        | TExprVar (_, vid, _) -> Map.tryFind vid views
        | _ -> None
    match e.Kind with
    | TExprArity name ->
        (match Map.tryFind name viewNames with
         | Some elems -> ok (TExprLit (LitInt (int64 elems.Length)))
         | None -> None)
    | TExprVar (_, vid, _) when Map.containsKey vid views -> None   // a bare pack: not unrollable here
    | TExprTupleIndex (p, { Kind = TExprLit (LitInt k) }) when (viewOf p).IsSome ->
        let elems = (viewOf p).Value
        if k >= 0L && k < int64 elems.Length then Some elems[int k] else None
    | TExprApp ({ Kind = TExprVar (n, _, _) }, [arg]) when n = fname && (viewOf arg).IsSome ->
        budget.Value <- budget.Value - 1
        let elems = (viewOf arg).Value
        // An empty view is fine: `match arity(view)` picks a `| 0` base arm,
        // and a `let head :: tail` of it answers None in `walk`.
        if budget.Value < 0 then None
        else
            unrollPackBody packFn fname declPackId declPackName declBody budget
                (Map.ofList [ (declPackId, elems) ]) (Map.ofList [ (declPackName, elems) ]) declBody
    // A call of ANOTHER pure pack function with a view as its whole pack
    // (`comoment(a) = mean(comoment_prod(a))`): that function's body unrolled
    // over the same elements, its own self calls re-entering it.
    | TExprApp ({ Kind = TExprVar (_, gid, _) }, [arg]) when (viewOf arg).IsSome && (packFn gid).IsSome ->
        budget.Value <- budget.Value - 1
        let elems = (viewOf arg).Value
        match packFn gid with
        | Some (gname, gPackId, gPackName, [ onlyParam ], gBody) when onlyParam = gPackId && budget.Value >= 0 ->
            unrollPackBody packFn gname gPackId gPackName gBody budget
                (Map.ofList [ (gPackId, elems) ]) (Map.ofList [ (gPackName, elems) ]) gBody
        | _ -> None
    | TExprMatch (scrut, cases) ->
        (match (unwrapBlock scrut).Kind with
         | TExprArity name when Map.containsKey name viewNames ->
             let k = int64 viewNames[name].Length
             // The first arm that matches the literal arity, as the primal's
             // specialization reduces it; a guard or any other pattern is
             // outside the world (None), never skipped.
             let rec pick (cs: TypedMatchCase list) =
                 match cs with
                 | [] -> None
                 | c :: rest ->
                     match c.Pattern.Kind, c.Guard with
                     | TPatLit (LitInt n), None -> if n = k then Some c else pick rest
                     | TPatWild, None -> Some c
                     | _ -> None
             pick cases |> Option.bind (fun c -> go c.Body)
         | _ -> if touchesView e then None else Some e)
    | TExprBlock (stmts, final) ->
        // Thread the statements: a `let head :: tail = view` binds the head to
        // the view's first element (substituted into everything after it) and
        // the tail to the rest; a plain let is kept, its value unrolled.
        let rec walk (vs: Map<IRId, TypedExpr list>) (vns: Map<string, TypedExpr list>)
                     (ss: TypedStmt list) (acc: TypedStmt list) (substs: (IRId * TypedExpr) list) =
            let subAll (x: TypedExpr) =
                substs |> List.fold (fun st (vid, repl) -> st |> Option.bind (substVar vid repl)) (Some x)
            let goIn = unrollPackBody packFn fname declPackId declPackName declBody budget vs vns
            match ss with
            | [] ->
                (match final with
                 | None -> None
                 | Some f ->
                     subAll f |> Option.bind goIn
                     |> Option.map (fun f' -> { e with Kind = TExprBlock (List.rev acc, Some f') }))
            | TStmtLet b :: rest ->
                (match b.Destructure, b.SubBindings, (unwrapBlock b.Value).Kind with
                 | DSConsRest, [ (_, headId, _); (tailName, tailId, _) ], TExprVar (_, vid, _) when Map.containsKey vid vs ->
                     (match vs[vid] with
                      | h :: t -> walk (Map.add tailId t vs) (Map.add tailName t vns) rest acc ((headId, h) :: substs)
                      | [] -> None)
                 | DSPositional, [], _ when List.isEmpty b.PostChecks ->
                     subAll b.Value |> Option.bind goIn
                     |> Option.bind (fun v -> walk vs vns rest (TStmtLet { b with Value = v } :: acc) substs)
                 | _ -> None)
            | _ -> None
        walk views viewNames stmts [] []
    | TExprBinOp (m, op, l, r) ->
        (match go l, go r with
         | Some a, Some b -> ok (TExprBinOp (m, op, a, b))
         | _ -> None)
    | TExprUnaryOp (op, i) -> go i |> Option.bind (fun a -> ok (TExprUnaryOp (op, a)))
    | TExprIf (c, t, f) ->
        (match go c, go t, go f with
         | Some a, Some b, Some d -> ok (TExprIf (a, b, d))
         | _ -> None)
    | TExprCompute i -> go i |> Option.bind (fun a -> ok (TExprCompute a))
    // The rest of the ring fragment around a pack (a wrapper's
    // `reduce(cprod(a), (+)) / Float64(extents(h))`).
    | TExprReduce (arr, k, init) when not (touchesView k) ->
        (match go arr, (match init with None -> Some None | Some i -> go i |> Option.map Some) with
         | Some a, Some i -> ok (TExprReduce (a, k, i))
         | _ -> None)
    | TExprExtents a -> go a |> Option.bind (fun x -> ok (TExprExtents x))
    | TExprProdSum xs -> gos xs |> Option.bind (fun x -> ok (TExprProdSum x))
    | TExprIndex (a, idxs, ident) ->
        (match go a, gos idxs with
         | Some x, Some ix -> ok (TExprIndex (x, ix, ident))
         | _ -> None)
    | TExprPure i -> go i |> Option.bind (fun a -> ok (TExprPure a))
    | TExprLet (n, vid, value, body) ->
        (match go value, go body with
         | Some a, Some b -> ok (TExprLet (n, vid, a, b))
         | _ -> None)
    | TExprApp (f, args) when not (touchesView f) ->
        gos args |> Option.bind (fun a -> ok (TExprApp (f, a)))
    // A loop-object apply (implicit lifting): its operands unrolled, its
    // kernel left alone (one reading a view is outside).
    | TExprZip es -> gos es |> Option.bind (fun xs -> ok (TExprZip xs))
    | TExprApply info when not (touchesView info.Kernel) ->
        gos info.Arrays |> Option.bind (fun xs -> ok (TExprApply { info with Arrays = xs }))
    | _ -> if touchesView e then None else Some e

/// The outcome of the pack witness over every arity it tries: a failure
/// (arity, expanded positions p and q, the expanded parameter ids, the
/// witness), or the outcome that is not a failure -- unevaluated when the
/// body could not be unrolled or evaluated at some arity, else consistent
/// with the evaluations summed.
type PackLawOutcome =
    | PackRefuted of arity: int * p: int * q: int * expanded: IRId list * witness: LawWitness
    | PackConsistent of samples: int
    | PackUnevaluated of blocker: string
    /// The ring normal form proved every claimed pair of the unrolled body
    /// at each of these arities.
    | PackProved of arities: int list

/// A declared comm/anticomm group on a pack function, checked per arity.
/// Positions are counted over the EXPANDED parameter list -- a pack slot of
/// arity k occupies k consecutive positions, as IRMono's expandGroups lays
/// them out. `paramIds` are the declared parameters in order; `packIndex`
/// the pack's; `elemType` the pack's element type.
let private checkPackLawCore (inlineFn: IRId -> (IRId list * TypedExpr) option)
                 (packFn: IRId -> (string * IRId * string * IRId list * TypedExpr) option)
                 (shapeOf: IRId -> SampleShape) (elemShape: SampleShape) (resolve: IRType -> IRType)
                 (fname: string) (packName: string) (packId: IRId) (packIndex: int)
                 (paramIds: IRId list) (elemType: IRType)
                 (groups: int list list) (negate: bool) (isInt: bool) (body: TypedExpr)
                 : PackLawOutcome =
    let groupsWithPack = groups |> List.filter (List.contains packIndex)
    if List.isEmpty groupsWithPack then PackConsistent 0
    else
        let mutable ringArities : int list = []
        let mutable evaluated = 0
        let mutable blocker : string option = None
        let note (b: string) = if blocker.IsNone then blocker <- Some b
        let refuted =
            packWitnessArities |> List.tryPick (fun k ->
                // Element parameters get ids no binder can hold (binder ids are
                // positive and globally unique).
                let elemIds = List.init k (fun i -> System.Int32.MinValue + 16 + i)
                let elems =
                    elemIds |> List.mapi (fun i id ->
                        mkTypedSpan (TExprVar ($"{packName}[{i}]", id, None)) elemType body.Span)
                let budget = ref 64
                match unrollPackBody packFn fname packId packName body budget
                          (Map.ofList [ (packId, elems) ]) (Map.ofList [ (packName, elems) ]) body with
                | None ->
                    note $"a pack body outside the shapes the witness unrolls (arity {k})"
                    None
                | Some unrolled ->
                    let expanded =
                        paramIds |> List.mapi (fun i id -> if i = packIndex then elemIds else [ id ]) |> List.concat
                    let posOf (i: int) =
                        let start = if i <= packIndex then i else i + k - 1
                        if i = packIndex then List.init k (fun j -> start + j) else [ start ]
                    let claimed =
                        groupsWithPack
                        |> List.collect (fun g -> g |> List.distinct |> List.sort |> List.collect posOf |> List.pairwise)
                        |> List.distinct
                        |> List.filter (fun (p, q) -> not (p < 0 || q >= expanded.Length || p = q))
                    // The ring normal form first: every claimed pair of the
                    // unrolled body proved at this arity is a proof here.
                    let wanted = if negate then PNeg else PInv
                    let ring = ringPairLaws inlineFn (claimed |> List.map (fun (p, q) -> (expanded[p], expanded[q]))) unrolled
                    if not negate && not claimed.IsEmpty && ring |> List.forall (fun r -> r = Some wanted) then
                        ringArities <- ringArities @ [ k ]
                        None
                    else
                        claimed
                        |> List.tryPick (fun (p, q) ->
                            if p < 0 || q >= expanded.Length || p = q then None
                            else
                                let pi = expanded[p]
                                let pj = expanded[q]
                                let others = expanded |> List.filter (fun id -> id <> pi && id <> pj)
                                // A pack kernel's body: binder keys (as a declared
                                // function's body; the alias rule is module-level).
                                let shapeIn (id: IRId) = if List.contains id elemIds then elemShape else shapeOf id
                                match checkSwapLaw inlineFn (fun _ vid -> vid) shapeIn resolve pi pj others negate isInt (fun _ -> true) unrolled with
                                | LawRefuted w -> Some (k, p, q, expanded, w)
                                | LawConsistent (n, _) ->
                                    evaluated <- evaluated + n
                                    None
                                | LawNotRead -> None
                                | LawUnevaluated b ->
                                    note b
                                    None))
        match refuted with
        | Some (k, p, q, expanded, w) -> PackRefuted (k, p, q, expanded, w)
        | None ->
            if ringArities = packWitnessArities then PackProved ringArities
            else
                match blocker with
                | Some b -> PackUnevaluated b
                | None -> PackConsistent evaluated

/// The pack witness (checkPackLawCore above): unrolled at arities 2, 3 and 4.
/// A body too deep to walk is UNEVALUATED (TAILCALLS-OFF).
let checkPackLaw (inlineFn: IRId -> (IRId list * TypedExpr) option)
                 (packFn: IRId -> (string * IRId * string * IRId list * TypedExpr) option)
                 (shapeOf: IRId -> SampleShape) (elemShape: SampleShape) (resolve: IRType -> IRType)
                 (fname: string) (packName: string) (packId: IRId) (packIndex: int)
                 (paramIds: IRId list) (elemType: IRType)
                 (groups: int list list) (negate: bool) (isInt: bool) (body: TypedExpr)
                 : PackLawOutcome =
    StackGuard.abstainWhenTooDeep
        (fun () -> checkPackLawCore inlineFn packFn shapeOf elemShape resolve fname packName packId packIndex paramIds elemType groups negate isInt body)
        (fun () -> PackUnevaluated "a pack body too deep to unroll")
