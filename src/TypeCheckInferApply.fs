// The type checker's APPLY STAGES, outside the inference chain (cleanup round 2, K5): buildApplyInfo and the stage
// pipeline it hands off to (buildApplySymmetry, buildApplyKernelShape, buildApplyKernelGrid, buildApplyKernelBody,
// buildApplyBodyUnits, buildApplyResult), which turn an inferred `<@>` application into its typed node, with their
// helpers (the tuple-node spine, functor-map output types, operand element hints, inferApplyMethodForZero).
// Nothing here calls back into TypeCheckInfer's recursive core, so these functions take no entry points; the
// chain's inferApply / inferApplyObjectFor call them directly.
module Blade.TypeCheckInferApply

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

/// The operands and the kernel of one map application, handed from each buildApply* stage to the next
/// (buildApplySymmetry .. buildApplyResult). The caller builds it from its CURRENT bindings at the call (a
/// stage may rebind them: buildApplyInfo and buildApplyKernelShape rebind the operand lists, buildApplyInfo
/// the lambda); the callee binds every field back under its old name in one destructuring let. A carrier,
/// never compared. RequireQualifiedAccess keeps its labels out of the unqualified record-label scope, where
/// TypedApplyInfo, TypedMethodForInfo and TypedObjectForInfo use the same ones.
[<NoEquality; NoComparison; RequireQualifiedAccess>]
type ApplyOperands =
    { Arrays: TypedExpr list
      Identities: ArrayIdentity list
      ArrayTypes: IRArrayType list
      SharedIndexTypes: IRIndexType list
      LambdaInfo: TypedLambdaInfo
      Loop: TypedExpr
      Kernel: TypedExpr
      IsReynolds: bool
      IsReynoldsAntisym: bool }

/// The kernel's iteration groups (the comm groups, then the anticomm groups) and its antisymmetric storage
/// groups: known from buildApplySymmetry on, handed to the stages through buildApplyBodyUnits. A carrier,
/// never compared (see ApplyOperands).
[<NoEquality; NoComparison; RequireQualifiedAccess>]
type ApplyGroups =
    { IterGroups: int list list
      AntisymStorageGroups: int list list
      /// The kernel's deduced adjacent-pair parities (buildApplySymmetry's
      /// stage 3), for the claim check at buildApplyKernelGrid.
      Stage3Pairs: Blade.Deduce.Parity list
      /// The parameter names those parities speak of (a named function's own,
      /// behind its wrapper); empty under `reynolds`.
      Stage3Names: string list }

// ---------------------------------------------------------------------------
// RELATIVE ACTION (docs/plans/plan-identity-transpose-compute.md, "What to
// implement in Blade" step 2, first slice; formalism 8.3 "Relative views";
// proof link relative-action: `relative_sound`, `derive_exchange`,
// `triangle_read`; rule `relative-action v1`)
//
// `method_for(Q, -Q) <@> k` reads ONE stable array through two views that
// differ by a whole-array negation rho. The result is R(i, j) = k(q_i, -q_j),
// and R(j, i) = k(q_j, -q_i). When the kernel is
//   * written in a small CLOSED LANGUAGE (Deduce.exactKernelLanguage) that
//     cannot fail, force a deferred value or diverge, and is also judged
//     unable to fail (Effects.isMovable): half the pairs are not evaluated,
//   * EXACTLY commutative, k(x, y) and k(y, x) one machine computation, with
//     or without FMA contraction (Deduce.exactSwapInvariant), and
//   * EXACTLY jointly sign-even, k(-x, -y) = k(x, y) with every sign flip
//     carried exactly by the operations on the way (Deduce.exactJointSign =
//     SEven),
// then k(q_j, -q_i) = k(-q_i, q_j) = k(q_i, -q_j): R is symmetric, cell for
// cell and bit for bit, so the pair space is ONE group and the result is the
// packed SymIdx<2, I> the same-array spelling has. The two operands stay TWO
// arrays (Types.AIDRelated): every lane reads each by position, and nothing
// that asks whether two operands hold the same cells is told they do.
//
// The two laws are NOT the parity tables' (tablesPairLaw, deduceSignParities):
// those hold as values up to the sign of a cancelled zero and away from the
// minimum integer, the standard for a law a user claims, and a Codex review
// of this rule showed both gaps change a packed cell (`(a / 2) * (b / 2)` at
// the minimum Int64; `1.0 / ((a + b) * ((a - a) + (b - b)))`). Its second
// pass found four more through wider kernels: a complex product, an outer
// `a [*] b`, `a*a + b*b` under FMA contraction, and a failure reached through
// a captured deferred map or a recursive callee. Hence the closed language.
//
// First slice, fail closed everywhere else (the dense result, as before):
// exactly two operands of a map application whose kernel declares
// `comm(a, b)`; both views of one stable root (structuralRootStability) with
// one coordinate map and a residual action of negation only; plain axes; a
// kernel whose value is repeatable and writes nothing outside itself, with no
// `cuda` / `mpi` strategy.
//
// THE ANTISYMMETRIC RESULT (step 3, "reuse an existing public index type when
// the whole read contract matches"). A jointly ODD kernel (k(x, y) = x + y)
// gives R(j, i) = k(q_j, -q_i) = k(-q_i, q_j) = -k(q_i, -q_j) = -R(i, j): the
// effective kernel over the one array is anticommutative. `AntisymIdx<2, I>`
// stores the strict triangle, negates a swapped read and reads its diagonal
// as 0, so its contract matches when, further,
//   * the kernel takes two CELLS (the diagonal proof is for a scalar kernel);
//   * over Int32 / Int64 cells the odd law and the negated read are exact,
//     and the diagonal k(x, -x) is proved the ZERO POLYNOMIAL
//     (Deduce.exactDiagonalZero) -- oddness alone gives z = -z, which the
//     minimum integer satisfies too;
//   * over Float32 / Float64 cells (owner ruling 2026-12-21: a deduced
//     antisymmetric result need not reproduce the dense form at the ulp
//     level) the law is read off the kernel's TREE (Deduce.floatPairLaw):
//     its two orders differ only in the operand order of `+` and `*`, it
//     is jointly sign-odd, and its diagonal is an odd term plus its
//     exchange. `a + b` gives q_i - q_j, whose mirror is its exact
//     negation; a wider kernel differs from its dense form in contraction
//     rounding and in the sign of a zero, and in nothing else -- no
//     association is moved and no divisor can be zero (a first version
//     compared real polynomials; a Codex review broke it with an overflow
//     on the diagonal and a divisor that cancels to a constant).
// The pair is then handed to the storage decision as an antisymmetric
// storage group and the application's own copy of the kernel is marked
// anticommutative in the two positions (the lanes read strictness off the
// kernel they are handed); the DECLARED clause is what the claim check reads.
// ---------------------------------------------------------------------------

/// The storage class a proved pair law gives a pair space: the inclusive
/// triangle with a plain mirrored read, or the strict one with a negated
/// mirrored read and a zero diagonal.
[<RequireQualifiedAccess>]
type PairLayout =
    | Symmetric
    | Antisymmetric

/// `[relative-action v1]` -- the rule name of every record below.
let internal relativeActionRule = "relative-action"

/// A kernel body with every two-operand `prodsum(x, y)` read as its
/// definition, `reduce(x * y, (+))`, for the two exact queries below: they
/// are a closed world that lists the fold and the product but not their fused
/// spelling. The two are the same computation for both laws asked here --
/// each cell's product commutes exactly (as one FMA step too), and a jointly
/// EVEN product is the same bits under both signs, so the fold adds the same
/// terms in whatever order it associates. (A jointly ODD product under the
/// fold gets no float law from exactJointSign: its sum can cancel.) The
/// failure judgment reads the body as written, where a prodsum cannot fail
/// and an unseeded `reduce` can. Only the node kinds the exact rules read are
/// descended; any other node is left as written and certifies nothing.
let rec private prodsumAsFold (e: TypedExpr) : TypedExpr =
    let f = prodsumAsFold
    let k (kind: TypedExprKind) = { e with Kind = kind }
    match e.Kind with
    | TExprProdSum [ x; y ] ->
        let (x, y) = (f x, f y)
        let product = { x with Kind = TExprBinOp (BinOpMode.Elementwise, OpMul, x, y) }
        k (TExprReduce (product, { e with Kind = TExprSection OpAdd }, None))
    | TExprBinOp (m, op, l, r) -> k (TExprBinOp (m, op, f l, f r))
    | TExprUnaryOp (op, x) -> k (TExprUnaryOp (op, f x))
    | TExprArrayNegate x -> k (TExprArrayNegate (f x))
    | TExprArrayConjugate x -> k (TExprArrayConjugate (f x))
    | TExprIf (c, t, el) -> k (TExprIf (f c, f t, f el))
    | TExprCompute x -> k (TExprCompute (f x))
    | TExprPure x -> k (TExprPure (f x))
    | TExprBlock ([], Some x) -> k (TExprBlock ([], Some (f x)))
    | TExprLet (n, id, v, b) -> k (TExprLet (n, id, f v, f b))
    | _ -> e

/// THE PAIR KERNEL: the checks every DEDUCED pair law shares (the
/// relative-action rule and the private mirror below), in the order their
/// declines are reported, up to the law itself. Ok = the kernel body read for
/// the law queries (a prodsum as its fold) and the arithmetic each parameter
/// computes in; the kernel declares `comm` over its two parameters, is
/// written in the closed language and is a pure value that cannot fail.
/// `stability` is the caller's proof that the operands read one version of
/// their storage, asked where the rule always asked it.
let private pairKernel (floatBlock: bool) (env: TypeEnv) (arrayTypes: IRArrayType list) (sharedIndexTypes: IRIndexType list)
                            (lambdaInfo: TypedLambdaInfo) (kernelInputRanks: int list) (isReynolds: bool)
                            (stability: unit -> Result<string, string>)
                            : Result<TypedExpr * (IRId -> IRType option) * string, string> =
    let plainAxes (at: IRArrayType) =
        not at.IsVirtual && not at.IndexTypes.IsEmpty
        && at.IndexTypes |> List.forall (fun ix -> ix.IxKind = IxKPlain && ix.Symmetry = SymNone && ix.Rank <= 1)
    if isReynolds then Error "under `reynolds` the wrapper owns the output symmetry"
    elif not sharedIndexTypes.IsEmpty then Error "a co-iteration reads one cell of each operand, not a pair space"
    elif lambdaInfo.Params.Length <> 2 then Error "the kernel does not take exactly the two operands"
    elif (match kernelInputRanks with [ ra; rb ] -> ra <> rb | _ -> true) then
        Error "the kernel consumes a different part of each operand (a row of one, a cell of the other): the two positions are not one pair space"
    elif arrayTypes.Length <> 2 || not (arrayTypes |> List.forall plainAxes) then
        Error "an operand is not a stored array over plain axes"
    elif not lambdaInfo.AntisymGroups.IsEmpty
         || not (lambdaInfo.CommGroups |> List.exists (fun g -> List.contains 0 g && List.contains 1 g)) then
        Error "the kernel does not declare `comm` over its two parameters (structure is declared; the law below is then proved, never trusted)"
    elif lambdaInfo.Parallel |> List.exists (function Blade.Ast.Cuda _ | Blade.Ast.Mpi -> true | Blade.Ast.Omp _ -> false) then
        Error "the kernel carries a `cuda` or `mpi` strategy (v1 is proved for the host lanes)"
    else
    match stability () with
    | Error why -> Error why
    | Ok stable ->
    let body = lambdaInfo.Body
    let (a, b) = (lambdaInfo.Params[0], lambdaInfo.Params[1])
    // Both judged on the body AS WRITTEN: an unused binding that
    // can fail still fails in the dense elaboration, and a call
    // or a captured array can fail or diverge where no effect
    // summary says so (a deferred map forced inside, a recursion).
    let effects = effectsOfBody env None body
    if not floatBlock && not (Blade.Deduce.exactKernelLanguage env.Shared.Subst.Resolve [ a.VarId; b.VarId ] body) then
        Error "the kernel is outside the closed language v1 proves exact: its parameters, scalar captures and literals under elementwise `+ - * /`, unary minus, `abs` and a two-operand `prodsum` (no call, captured array, `if`, index, fold, outer `[op]` or block statement)"
    elif not (Blade.Effects.isMovable effects)
         || not (outerWritesOfBody env env body).IsEmpty
         || (parallelCalleeWriteError env [ a.VarId; b.VarId ] body).IsSome then
        Error $"the kernel is not a pure value that cannot fail ({Blade.Effects.describe effects}): a packed result evaluates half the pairs, so an evaluation it skips must be unable to write or to fail"
    else
    let body = prodsumAsFold body
    // The arithmetic a parameter computes in is its operand's
    // element type: the parameter is a cell or a row of that
    // operand, unified with it just below this stage's grouping
    // (the body's own nodes are re-stamped later still).
    let typeOfVar (id: IRId) =
        if id = a.VarId then Some arrayTypes[0].ElemType
        elif id = b.VarId then Some arrayTypes[1].ElemType
        else None
    Ok (body, typeOfVar, stable)

/// The decline of a kernel whose two orders are not one machine computation.
let private notExactlyCommutative (lambdaInfo: TypedLambdaInfo) : string =
    let (a, b) = (lambdaInfo.Params[0], lambdaInfo.Params[1])
    $"`comm({a.Name}, {b.Name})` is not proved EXACT: the two orders must be one machine computation, which a product of two mirror operands is, a float sum of two mirror products is not (a contraction rounds a different product in each order), and a law that holds as values, as polynomials or on samples is not"

/// THE EXACT PAIR KERNEL: `pairKernel`, and its two orders are one machine
/// computation (Deduce.exactSwapInvariant).
let private exactPairKernel (env: TypeEnv) (arrayTypes: IRArrayType list) (sharedIndexTypes: IRIndexType list)
                            (lambdaInfo: TypedLambdaInfo) (kernelInputRanks: int list) (isReynolds: bool)
                            (stability: unit -> Result<string, string>)
                            : Result<TypedExpr * (IRId -> IRType option) * string, string> =
    match pairKernel false env arrayTypes sharedIndexTypes lambdaInfo kernelInputRanks isReynolds stability with
    | Error why -> Error why
    | Ok (body, typeOfVar, stable) ->
        let (a, b) = (lambdaInfo.Params[0], lambdaInfo.Params[1])
        if Blade.Deduce.exactSwapInvariant env.Shared.Subst.Resolve typeOfVar a.VarId b.VarId body
        then Ok (body, typeOfVar, stable)
        else Error (notExactlyCommutative lambdaInfo)

/// THE RELATIVE PAIR LAW of two operands that are views `cl`, `cr` of one
/// root class with one coordinate map and a residual negation: the storage
/// class of the pair space with its evidence, or the first failed condition.
/// Records nothing (its two callers record under their own rules).
let private relativePairLaw (env: TypeEnv) (cl: StructuralChain) (cr: StructuralChain) (conjugated: bool)
                            (arrayTypes: IRArrayType list) (sharedIndexTypes: IRIndexType list)
                            (lambdaInfo: TypedLambdaInfo) (kernelInputRanks: int list) (isReynolds: bool)
                            : Result<PairLayout * string list, string> =
    if conjugated then Error "the views differ by a conjugation (v1 relates two operands by a negation only)"
    else
    let stability () =
        match structuralRootStability env cl.Root cl.RootId, structuralRootStability env cr.Root cr.RootId with
        | Error why, _ | _, Error why -> Error why
        | Ok stable, Ok _ -> Ok stable
    let elementsAre (accepted: ElemType list) =
        arrayTypes |> List.forall (fun at ->
            match IR.stripUnits (env.Shared.Subst.Resolve at.ElemType) with
            | IRTScalar et -> List.contains et accepted
            | _ -> false)
    let ofCells = kernelInputRanks |> List.forall (fun r -> r = 0)
    let floatCells = ofCells && elementsAre [ ETFloat32; ETFloat64 ]
    let floatBlock =
        floatCells && Blade.Deduce.floatDivisorBlock env.Shared.Subst.Resolve (lambdaInfo.Params |> List.map _.VarId) lambdaInfo.Body
    match pairKernel floatBlock env arrayTypes sharedIndexTypes lambdaInfo kernelInputRanks isReynolds stability with
    | Error why -> Error why
    | Ok (body, typeOfVar, stable) ->
    let (a, b) = (lambdaInfo.Params[0], lambdaInfo.Params[1])
    let views = $"both operands are views of `{cl.Root}` under one coordinate map; the second is the first negated"
    let odd = $"the kernel is jointly sign-ODD, k(-{a.Name}, -{b.Name}) = -k({a.Name}, {b.Name}): the result is antisymmetric"
    // THE FLOAT LAW (owner ruling 2026-12-21): over Float32 / Float64 cells
    // an antisymmetric result is stored on the law read off the kernel's
    // tree (Deduce.floatPairLaw) -- its two orders differ only in the order
    // of the operands of `+` and `*`, it is jointly sign-odd, and its
    // diagonal is a sum of an odd term and its exchange. The strict triangle
    // then differs from the dense form in contraction rounding and in the
    // sign of a zero only. Asked where no exact law answers.
    // The cells a float kernel adds must be ROUNDED values: a stored array's
    // (a pure deferred map's cell is an expression, and a product in it could
    // be fused into the kernel's sum).
    let storedRoots =
        [ cl.RootId; cr.RootId ] |> List.forall (fun id ->
            env.Shared.StoredAliasRoots.ContainsKey id && not (env.Shared.DeferredAliasRoots.ContainsKey id))
    let realAntisymmetric () : (PairLayout * string list) option =
        if not floatCells || not storedRoots then None else
        match Blade.Deduce.floatPairLaw env.Shared.Subst.Resolve typeOfVar a.VarId b.VarId body with
        | Some { Commutes = true; JointSign = Blade.Deduce.SOdd; DiagonalZero = true } ->
            Some (PairLayout.Antisymmetric,
                  [ views
                    $"the kernel's two orders differ only in the order of the operands of `+` and `*`, it is jointly sign-odd, k(-{a.Name}, -{b.Name}) = -k({a.Name}, {b.Name}), and its diagonal k(x, -x) is an odd term plus its exchange: the result is antisymmetric up to the sign of a zero"
                    "below a sum stand only the two stored cells and literals (no product a build could fuse inside the kernel), no association is moved and every divisor is a non-zero literal: evaluated as written, the stored cell is the mirrored cell's own value"
                    "the kernel cannot fail and writes nothing: the pairs and the diagonal a strict triangle skips are not observable"
                    "one storage and iteration group (AntisymIdx: a swapped read is negated); the operands stay two arrays, each read by position"
                    stable
                    Blade.ProofLinks.evidence "float-pair-law" ])
        | _ -> None
    let notRealOdd = "it is not a kernel of two float cells whose tree is commutative up to the operand order of `+` and `*`, jointly sign-odd and zero on the diagonal (`+ - *`, unary minus, `abs`, `/` by a non-zero literal; below a `+` or `-` only the two cells of a STORED array, literals, and sums, negations and `abs` of them, so that no build fuses a product into a sum: the law an antisymmetric result over floats is stored on)"
    // A literal block qualifies for the float law alone, never an exact law.
    if floatBlock || not (Blade.Deduce.exactSwapInvariant env.Shared.Subst.Resolve typeOfVar a.VarId b.VarId body) then
        match realAntisymmetric () with
        | Some law -> Ok law
        | None when elementsAre [ ETFloat32; ETFloat64 ] -> Error $"{notExactlyCommutative lambdaInfo}; and {notRealOdd}"
        | None -> Error (notExactlyCommutative lambdaInfo)
    else
    match Blade.Deduce.exactJointSign env.Shared.Subst.Resolve typeOfVar [ a.VarId; b.VarId ] body with
    | Blade.Deduce.SEven ->
        Ok (PairLayout.Symmetric,
            [ views
              $"`comm({a.Name}, {b.Name})` is exact and the kernel is exactly jointly sign-even, k(-{a.Name}, -{b.Name}) = k({a.Name}, {b.Name}): the result is symmetric bit for bit"
              "the kernel cannot fail and writes nothing: the pairs a packed result skips are not observable"
              "one storage and iteration group; the operands stay two arrays, each read by position"
              stable
              Blade.ProofLinks.evidence "relative-action" ])
    | Blade.Deduce.SOdd when elementsAre [ ETInt32; ETInt64 ] ->
        // (wrapping arithmetic keeps the law: proof link wrapping-triangle)
        if not ofCells then
            Error $"{odd}, and the diagonal is proved the stored zero for a kernel of two cells only (this one takes rows)"
        elif not (Blade.Deduce.exactDiagonalZero env.Shared.Subst.Resolve typeOfVar a.VarId b.VarId body) then
            Error $"{odd}, but its diagonal k(x, -x) is not proved the zero polynomial (integer literals, variables, `+`, `-`, `*` and unary minus): oddness alone gives a diagonal that is its own negation, which the minimum integer is too"
        else
            Ok (PairLayout.Antisymmetric,
                [ views
                  $"`comm({a.Name}, {b.Name})` is exact and {odd}, bit for bit in wrapping integers"
                  "the diagonal k(x, -x) is the zero polynomial: the strict triangle reads it as the stored 0"
                  "the kernel cannot fail and writes nothing: the pairs and the diagonal a strict triangle skips are not observable"
                  "one storage and iteration group (AntisymIdx: a swapped read is negated); the operands stay two arrays, each read by position"
                  stable
                  Blade.ProofLinks.evidence "relative-action" ])
    | Blade.Deduce.SOdd | Blade.Deduce.SUnknown as sign ->
        match realAntisymmetric () with
        | Some law -> Ok law
        | None when sign = Blade.Deduce.SOdd ->
            Error $"{odd}, and a strict triangle is stored on a deduced law over Int32 / Int64 cells (exact in wrapping integers) or over two Float32 / Float64 cells whose tree is commutative up to the operand order of `+` and `*` and zero on the diagonal (`+ - *`, unary minus, `abs`, `/` by a non-zero literal)"
        | None ->
            let exactly = "the kernel is not proved exactly jointly sign-even or sign-odd: a float sum of sign-odd terms cancels to +0 under either sign, an integer quotient is not sign-odd at the minimum integer, and a complex product carries no sign law"
            Error (if elementsAre [ ETFloat32; ETFloat64 ] then $"{exactly}; and {notRealOdd}" else exactly)

/// The two operands of a map application as views of ONE root class under
/// one coordinate map with DIFFERENT actions (the relative-action rule's
/// candidates): the two chains and whether the residual conjugates.
let private relativeCandidate (env: TypeEnv) (l: TypedExpr) (r: TypedExpr) : (StructuralChain * StructuralChain * bool) option =
    match structuralOperandOf env l, structuralOperandOf env r with
    | Some cl, Some cr when cl.ClassId = cr.ClassId && cl.Rank = cr.Rank ->
        let pl, al = Blade.StructuralTransform.summarize cl.Rank cl.Ops
        let pr, ar = Blade.StructuralTransform.summarize cr.Rank cr.Ops
        let rho = Blade.StructuralTransform.compose al ar
        if pl <> pr || (not rho.Negated && not rho.Conjugated) then None
        else Some (cl, cr, rho.Conjugated)
    | _ -> None

/// The identities of a map application's operands with a proved relative
/// pair made ONE GROUP (the header above): `identities` unchanged, or with
/// the second operand `AIDRelated (first, second)`, and the storage class the
/// law gives the group (None = no group was made). Records the decision for
/// every CANDIDATE -- two operands that are views of one stable root with one
/// coordinate map and different actions -- and nothing for any other pair.
let relativeActionIdentities (env: TypeEnv) (arrays: TypedExpr list) (identities: ArrayIdentity list)
                             (arrayTypes: IRArrayType list) (sharedIndexTypes: IRIndexType list)
                             (lambdaInfo: TypedLambdaInfo) (kernelInputRanks: int list) (isReynolds: bool) (span: Span)
                             : ArrayIdentity list * PairLayout option =
    match arrays, identities with
    | [ l; r ], [ idL; idR ] when not env.DenseAscription && not (sameIdentity idL idR) ->
        (match relativeCandidate env l r with
         | Some (cl, cr, conjugated) ->
             let record (outcome: Blade.Effects.DecisionOutcome) (evidence: string list) =
                 if Blade.Effects.Decisions.active () then
                     Blade.Effects.Decisions.record
                         { Rule = relativeActionRule; Version = 1; Span = span; Subject = $"{cl.Text}, {cr.Text}"
                           Outcome = outcome; Evidence = evidence }
             (match relativePairLaw env cl cr conjugated arrayTypes sharedIndexTypes lambdaInfo kernelInputRanks isReynolds with
              | Ok (layout, evidence) ->
                  record Blade.Effects.Applied evidence
                  ([ idL; AIDRelated (idL, idR) ], Some layout)
              | Error why ->
                  record (Blade.Effects.Declined why) [ "the operands are two arrays for the identity groups: the result is dense" ]
                  (identities, None))
         | None -> (identities, None))
    | _ -> (identities, None)

// ---------------------------------------------------------------------------
// THE PRIVATE MIRROR'S CERTIFICATE (docs/plans/plan-identity-transpose-compute.md,
// "What to implement in Blade" steps 3 to 5, option B; formalism 8.3 "Private
// mirrors"; rule `private-mirror v1`; the selection is
// OptimizePrivateMirror.selectModule)
//
// A declared DENSE layout fixes the layout and the elaboration of the value it
// annotates: under it every operand is its own identity, no group forms, and
// every pair is evaluated. That stays so in the typed tree. But where the
// value is a COMPUTED two-operand application whose pair space the ordinary
// elaboration would pack, and the law behind that packing is PROVED exact
// with a kernel that cannot fail -- the same array twice under an exactly
// commutative kernel (exactPairKernel), equal views of one stable root, or a
// stable array beside its negation under an exactly even kernel
// (relativePairLaw) -- which pairs are evaluated is not observable, and the
// second operand's identity is given the certificate (Types.AIDMirror) that
// lets the compiled lanes evaluate the inclusive triangle and reconstruct the
// declared layout. A law a user CLAIMS (`comm` on a kernel outside the closed
// language) certifies nothing here: the claim licenses the canonical
// evaluation of a packed result, and the declared dense layout declined it.
// Decided where `|> compute` meets the application: an uncomputed dense map
// has no storage of its own and borrows its operands, and a triangle is a
// snapshot.
// ---------------------------------------------------------------------------

/// `[private-mirror v1]` -- the rule name of the certificate's declines (the
/// selection records the applications).
let internal privateMirrorRule = Blade.OptimizePrivateMirror.privateMirrorRule

/// THE TRAVERSAL JUDGMENT of a private mirror (plan-identity-transpose-compute,
/// "What to implement in Blade" step 4: "enforce traversal independently").
/// The pair law says the triangle and its mirror hold the right VALUES; this
/// says, separately, that computing them so is a schedule worth having. Every
/// bulk stream of the PRODUCTION is proved forward and contiguous, the
/// CONVERSION is named for what it is, and the work saved is weighed against
/// what the conversion costs. The first failed condition declines; Ok = the
/// facts established. `l`, `r` are the operands as written.
///   * RESULT. The kernel returns a scalar: the pair space is the whole
///     result (a kernel returning a row adds axes the mirror does not cover).
///   * ROWS. The kernel takes one ROW of each operand, the operands are
///     matrices, and the rows are their innermost axis: a row is one
///     contiguous run of row-major storage.
///   * STORAGE ORDER. Each operand is a stored array read in storage order:
///     a variable, or a chain over one whose coordinate map is the identity
///     (a negation is cellwise and keeps the order). A transposed view's rows
///     are strided through its root, or cost a copy: declined.
///   * KERNEL ACCESSES. The kernel reads its rows only as whole operands of a
///     `prodsum`, through cellwise arithmetic: each fold walks both rows
///     forward at unit stride, once.
///   * WORK. The kernel folds its rows at least once (a kernel with no
///     `prodsum` does no row work to save, whatever its rows' length); the
///     row length is a compile-time constant and a pair costs at least
///     `minWork` cells of arithmetic (the row length times the kernel's
///     folds; OptimizePrivateMirror.minPairWork for one array twice,
///     minRelativePairWork beside a negation) -- below that the conversion
///     costs more than the evaluations it saves (measured; the tables are
///     beside the constants);
///     and the pair space has a pair below its diagonal (an outer axis known
///     to hold one row saves nothing).
/// The triangle itself is written in forward packed order by the packed nest
/// every same-array pair space has (proof link private-mirror: `b_forward`),
/// and the dense layout is produced by the existing compact-to-dense
/// conversion, whose mirrored half is a gather: the one stream that is not
/// forward, admitted as the language's own conversion and paid for under
/// WORK, never as a consequence of the algebra.
let private mirrorTraversal (idEnv: TypeEnv) (info: TypedApplyInfo) (lambdaInfo: TypedLambdaInfo)
                            (minWork: int64) (l: TypedExpr) (r: TypedExpr) : Result<string list, string> =
    let storageOrder (e: TypedExpr) : bool =
        match e.Kind with
        | TExprVar _ -> true
        | _ ->
            match structuralOperandOf idEnv e with
            | Some chain ->
                let perm, _ = Blade.StructuralTransform.summarize chain.Rank chain.Ops
                List.ofArray perm = [ 0 .. chain.Rank - 1 ]
            | None -> false
    let rowLength =
        let last (at: IRArrayType) =
            match List.tryLast at.IndexTypes with
            | Some { Extent = IRLit (IRLitInt m) } -> Some m
            | _ -> None
        match info.ArrayTypes |> List.map last with
        | [ Some m; Some m' ] when m = m' -> Some m
        | _ -> None
    let isParam (id: IRId) = lambdaInfo.Params |> List.exists (fun p -> p.VarId = id)
    // Every read of a row parameter sits inside a `prodsum`.
    let rec rowsInFolds (inFold: bool) (e: TypedExpr) : bool =
        match e.Kind with
        | TExprVar (_, id, _) -> inFold || not (isParam id)
        | TExprLit _ -> true
        | TExprProdSum args -> args |> List.forall (rowsInFolds true)
        | TExprBinOp (_, _, x, y) -> rowsInFolds inFold x && rowsInFolds inFold y
        | TExprUnaryOp (_, x) | TExprArrayNegate x | TExprCompute x | TExprPure x | TExprBlock ([], Some x) -> rowsInFolds inFold x
        | TExprLet (_, _, v, body) -> rowsInFolds inFold v && rowsInFolds inFold body
        | _ -> false
    let rec folds (e: TypedExpr) : int64 =
        match e.Kind with
        | TExprProdSum args -> 1L + (args |> List.sumBy folds)
        | TExprBinOp (_, _, x, y) -> folds x + folds y
        | TExprUnaryOp (_, x) | TExprArrayNegate x | TExprCompute x | TExprPure x | TExprBlock ([], Some x) -> folds x
        | TExprLet (_, _, v, body) -> folds v + folds body
        | _ -> 0L
    if info.KernelOutputRank <> 0 || not info.KernelTDims.IsEmpty then
        Error "the kernel returns an array: the pair space is not the whole result"
    elif info.KernelInputRanks <> [ 1; 1 ] then
        Error "the kernel does not take one row of each operand: a skipped pair of cells saves a contiguous read, and the reconstruction's mirrored read is a gather"
    elif info.ArrayTypes |> List.exists (fun at -> at.IndexTypes.Length <> 2) then
        Error "an operand is not a matrix (v1 schedules the rows of a rank-2 array, its innermost axis)"
    elif not (storageOrder l && storageOrder r) then
        Error "an operand is not a stored array read in storage order: the rows of a transposed view are strided through its root, or cost a copy"
    elif not (rowsInFolds false lambdaInfo.Body) then
        Error "the kernel reads a row outside a `prodsum`: v1 schedules whole-row folds, each read forward at unit stride"
    else
    match rowLength with
    | None ->
        Error $"the rows' length is not a compile-time constant: the reconstruction costs about {minWork} cells of arithmetic per pair (measured), and v1 does not prove a row long enough at run time"
    | Some m ->
        let nFolds = folds lambdaInfo.Body
        let work = m * nFolds
        // The outer axis, when its extent is a compile-time constant.
        let outer =
            match info.ArrayTypes with
            | at :: _ ->
                (match List.tryHead at.IndexTypes with
                 | Some { Extent = IRLit (IRLitInt n) } -> Some n
                 | _ -> None)
            | [] -> None
        if nFolds = 0L then
            Error "the kernel folds no row (no `prodsum` reads its parameters): a skipped pair saves no row work, and the reconstruction would only add a packed temporary"
        elif work < minWork then
            Error $"a pair costs {work} cells of arithmetic (rows of {m}): below {minWork} the reconstruction costs more than the evaluations it saves (measured)"
        elif (match outer with Some n -> n < 2L | None -> false) then
            Error "the pair space has no pair below its diagonal (one row): the triangle is the whole result and nothing is saved"
        else
            Ok [ "production: the canonical triangle, each operand's rows contiguous in its storage and read forward by the kernel's folds"
                 "conversion: the existing compact-to-dense conversion (its mirrored half is copied out of the upper triangle, the one stream that is not forward)"
                 $"work: {work} cells of arithmetic per pair, at least {minWork}" ]

/// The application `info`, computed under a declared dense layout, with the
/// private mirror's certificate on its second operand when its pair law is
/// proved exact and its traversal is legal; unchanged otherwise. Records a
/// decline for every CANDIDATE (two operands the ordinary elaboration reads as
/// one array, as equal views, or as a relative pair) that fails.
let privateMirrorCertificate (env: TypeEnv) (info: TypedApplyInfo) (span: Span) : TypedApplyInfo =
    match info.Arrays, info.Identities, info.Kernel.Kind with
    | [ l; r ], [ idL; idR ], TExprLambda lambdaInfo when env.DenseAscription && not info.IsComposeApply ->
        // The pair as the ordinary elaboration reads it.
        let idEnv = { env with DenseAscription = false }
        let exactComm (who: string) (stability: unit -> Result<string, string>) () : Result<string list, string> =
            exactPairKernel idEnv info.ArrayTypes info.SharedIndexTypes lambdaInfo info.KernelInputRanks info.HasReynolds stability
            |> Result.map (fun (_, _, stable) ->
                let (a, b) = (lambdaInfo.Params[0], lambdaInfo.Params[1])
                [ who
                  $"`comm({a.Name}, {b.Name})` is exact: the two orders are one machine computation, so the pair space is symmetric bit for bit"
                  "the kernel cannot fail and writes nothing: the pairs a triangle skips are not observable" ]
                @ (if stable = "" then [] else [ stable ]))
        // Two names that are one array are a candidate as they stand; any
        // other pair -- two names that are different views of one root
        // (`let N = -Q`: Q beside N), or a chain -- is read structurally
        // (ChatGPT review of 7c232bd6, finding 3: the names used to stop here).
        let oneArray =
            match l.Kind, r.Kind with
            | TExprVar (nl, vl, _), TExprVar (nr, vr, _)
                when sameIdentity (loopOperandIdentity idEnv nl vl) (loopOperandIdentity idEnv nr vr) -> Some (nl, nr)
            | _ -> None
        let sameWork = Blade.OptimizePrivateMirror.minPairWork
        let candidate : (string * string * string * int64 * (unit -> Result<string list, string>)) option =
            match oneArray with
            | Some (nl, nr) ->
                Some (nl, nr, $"{nl}, {nr}", sameWork, exactComm $"both operands are the array `{nl}`" (fun () -> Ok ""))
            | None ->
                match structuralOperandOf idEnv l, structuralOperandOf idEnv r with
                | Some cl, Some cr when cl.ClassId = cr.ClassId && cl.Rank = cr.Rank ->
                    let pl, al = Blade.StructuralTransform.summarize cl.Rank cl.Ops
                    let pr, ar = Blade.StructuralTransform.summarize cr.Rank cr.Ops
                    let rho = Blade.StructuralTransform.compose al ar
                    let subject = $"{cl.Text}, {cr.Text}"
                    if pl <> pr then None
                    elif not rho.Negated && not rho.Conjugated then
                        let stability () =
                            match structuralRootStability idEnv cl.Root cl.RootId, structuralRootStability idEnv cr.Root cr.RootId with
                            | Error why, _ | _, Error why -> Error why
                            | Ok stable, Ok _ -> Ok stable
                        Some (cl.Text, cr.Text, subject, sameWork, exactComm $"both operands are one view of `{cl.Root}`" stability)
                    else
                        Some (cl.Text, cr.Text, subject, Blade.OptimizePrivateMirror.minRelativePairWork, fun () ->
                            match relativePairLaw idEnv cl cr rho.Conjugated info.ArrayTypes info.SharedIndexTypes lambdaInfo info.KernelInputRanks info.HasReynolds with
                            | Ok (PairLayout.Symmetric, evidence) -> Ok evidence
                            | Ok (PairLayout.Antisymmetric, _) ->
                                Error "the pair law is antisymmetric: v1 reconstructs a plain mirror only (a negated one is a kernel of cells, which the traversal judgment declines)"
                            | Error why -> Error why)
                | _ -> None
        (match candidate with
         | None -> info
         | Some (textL, textR, subject, minWork, law) ->
             // Two judgments, each on its own: the LAW (the values), then the
             // TRAVERSAL (the schedule, mirrorTraversal).
             match law () |> Result.bind (fun _ -> mirrorTraversal idEnv info lambdaInfo minWork l r) with
             | Ok _ ->
                 let anchor = AIDAlias (idL, textL)
                 { info with Identities = [ anchor; AIDMirror (anchor, AIDAlias (idR, textR)) ] }
             | Error why ->
                 if Blade.Effects.Decisions.active () then
                     Blade.Effects.Decisions.record
                         { Rule = privateMirrorRule; Version = 1; Span = span; Subject = subject
                           Outcome = Blade.Effects.Declined why; Evidence = [ "every pair is evaluated, as declared" ] }
                 info)
    | _ -> info

/// The CLAIM CHECK of a lambda kernel's declared `comm` / `anticomm` groups
/// (formalism 4; TypeCheckIde.ClaimVerdicts): every claimed pair -- the
/// consecutive members of each group, in parameter order, which generate the
/// group's permutations -- is PROVED by the deduced parities (`stage3Pairs`,
/// adjacent pairs only), or put to the counterexample evaluator
/// (Deduce.checkSwapLaw) with the other parameters held fixed. Returns the
/// first refutation (BL4013's witness errors) or None. `shapeOf` says how the
/// evaluator samples each parameter (a scalar, or a row of the kernel's
/// input rank); with `record`, one verdict per declared group is recorded
/// (`blade plan`, `ide check`). Under `reynolds` the clause is an iteration
/// licence, recorded as such and never checked. Complex pairs stay
/// unevaluated (the evaluator has no complex numbers).
let kernelClaimCheck (env: TypeEnv) (owner: string) (ps: TypedParam list) (body: TypedExpr) (arrayTypes: IRArrayType list)
                     (stage3Pairs: Blade.Deduce.Parity list) (commGroups: int list list) (antisymGroups: int list list)
                     (isReynolds: bool) (kernelSpan: Span) (shapeOf: IRId -> Blade.Deduce.SampleShape) (record: bool)
                     : TypeError option =
    let claimedPairs (groups: int list list) =
        groups
        |> List.collect (fun g -> g |> List.distinct |> List.sort |> List.pairwise)
        |> List.distinct
    let slotElemIs (pred: IRType -> bool) (slots: int list) =
        if ps.Length = arrayTypes.Length then
            slots |> List.exists (fun k -> k >= 0 && k < arrayTypes.Length && pred (arrayTypes[k].ElemType))
        else
            arrayTypes |> List.exists (fun at -> pred at.ElemType)
    let rec complexElemT (t: IRType) =
        match IR.stripUnits (env.Shared.Subst.Resolve t) with
        | IRTScalar (ETComplex64 | ETComplex128) -> true
        | ArrayElem arr -> complexElemT arr.ElemType
        | _ -> false
    let rec textElemT (t: IRType) =
        match IR.stripUnits (env.Shared.Subst.Resolve t) with
        | IRTScalar ETString -> true
        | ArrayElem arr -> textElemT arr.ElemType
        | _ -> false
    let rec intElemT (t: IRType) =
        match IR.stripUnits (env.Shared.Subst.Resolve t) with
        | IRTIdxTagged (inner, _) -> intElemT inner
        | IRTScalar (ETInt32 | ETInt64 | ETNat32 | ETNat64) -> true
        | ArrayElem arr -> intElemT arr.ElemType
        | _ -> false
    // A synthesized eta wrapper's clause (`lambda(__k) -> f(__k)`, a named
    // function as a kernel) is its function's, judged and recorded at the
    // declaration. Recognised by its whole shape, not by a `__` spelling a
    // user may write.
    let recordable =
        let rec peel (x: TypedExpr) =
            match x.Kind with
            | TExprCompute y | TExprPure y | TExprBlock ([], Some y) -> peel y
            | _ -> x
        let isEtaWrapper =
            not ps.IsEmpty
            && ps |> List.forall (fun p -> p.Name.StartsWith "__")
            && (match (peel body).Kind with
                | TExprApp ({ Kind = TExprVar _ }, args) ->
                    args.Length = ps.Length
                    && List.forall2 (fun (a: TypedExpr) (p: TypedParam) ->
                        match a.Kind with
                        | TExprVar (_, id, _) -> id = p.VarId
                        | _ -> false) args ps
                | _ -> false)
        record && not isEtaWrapper
    // The claim is judged on the kernel's VALUE: writes it does not read are
    // set aside and named in the verdict (claimValueApartFromWrites).
    let (body, written) = claimValueApartFromWrites env body
    let writeNote = claimWriteNote written + claimFollowedNote body
    // A value that reads state earlier calls left is not judged (G447).
    let stale = Blade.Deduce.staleStateRead (ps |> List.map (_.VarId)) body
    let groupText (kw: string) (g: int list) =
        let names = g |> List.distinct |> List.sort |> List.filter (fun k -> k >= 0 && k < ps.Length) |> List.map (fun k -> ps[k].Name)
        $"""{kw}({String.concat ", " names})"""
    // One pair's outcome: Error = the refusal (it stops the walk), Ok =
    // (verdict, reason) for the group's record.
    let pairOutcome (negate: bool) (provedLaw: Blade.Deduce.Parity)
                    (mk: string * string * string -> TypeError) (p: int, q: int)
                    : Result<string * string, TypeError> =
      let (a, b) = (ps[p], ps[q])
      let others = ps |> List.indexed |> List.filter (fun (k, _) -> k <> p && k <> q) |> List.map snd
      // Complexity is judged per pair (an operand slot of the pair, or any
      // operand when rows and params are not 1:1); integer semantics likewise.
      let isComplex =
          if ps.Length = arrayTypes.Length then slotElemIs complexElemT [ p; q ]
          else slotElemIs complexElemT []
      let isInt = [ p; q ] |> List.exists (fun k -> k < arrayTypes.Length && intElemT (arrayTypes[k].ElemType))
      // String operands: `+` joins in order. The parity tables read the types the
      // body had when it was first checked, still open, so only the provers that
      // resolve them answer, and the evaluator has no Strings.
      let isText = slotElemIs textElemT [ p; q ]
      let refusal (w: Blade.Deduce.LawWitness) (note: string) =
          let named =
              w.Fixed |> List.choose (fun (id, c) ->
                  others |> List.tryFind (fun o -> o.VarId = id) |> Option.map (fun o -> (o.Name, c)))
          let text = swapWitnessText a.Name b.Name named negate w + note
          match w.Failure with
          | Blade.Deduce.DiagonalNonzero _ -> AnticommDiagonalNonzero (a.Name, b.Name, text)
          | Blade.Deduce.SwapLawFails _ -> mk (a.Name, b.Name, text)
      match stale with
      // A value that may read what earlier calls left: refused when two calls
      // in a row show the difference, else not judged.
      | Some n ->
          (match (if isComplex then Blade.Deduce.LawUnevaluated "a complex element type"
                  else Blade.Deduce.checkSwapLawInSequence (witnessInlineFn env) (witnessArrayKey env) shapeOf env.Shared.Subst.Resolve
                          a.VarId b.VarId (others |> List.map (_.VarId)) negate isInt (isEnumIndexTag env) body) with
           | Blade.Deduce.LawRefuted w -> Error (refusal w "")
           | _ -> Ok (ClaimVerdicts.unevaluated, ClaimVerdicts.staleReason n))
      | None ->
        let resolver (cid: IRId) =
            match env.Shared.FuncSignParities.TryGetValue cid with
            | true, sp -> Some sp
            | _ -> None
        let rankOf (id: IRId) =
            match shapeOf id with
            | Blade.Deduce.SampleArray (r, _, _, _) -> Some r
            | Blade.Deduce.SampleScalar -> Some 0
            | Blade.Deduce.SampleTuple _ | Blade.Deduce.SampleSum _ | Blade.Deduce.SampleUnsupported _ -> None
        let scalarParams =
            ps |> List.filter (fun x ->
                match IR.stripUnits (env.Shared.Subst.Resolve x.Type) with
                | IRTScalar _ | IRTIdxTagged _ -> true
                // An OPEN parameter the evaluator samples as a scalar: the case split
                // admits it only as a direct operand of a comparison that is an `if`
                // condition, which no array instantiation typechecks (BL3001: "used
                // as a scalar ... an `if` condition").
                | IRTInfer _ -> (match shapeOf x.VarId with Blade.Deduce.SampleScalar -> true | _ -> false)
                | _ -> false)
            |> List.map (_.VarId)
        // Every deductive prover on the claimed pair, adjacent or not
        // (Deduce.provePair); an adjacent pair stage 3 proved keeps that proof.
        let proof =
            if isText then
                if Blade.Deduce.ringPairLawsWith (constructorsOf env) (witnessInlineFn env) (witnessArrayKey env) env.Shared.Subst.Resolve [ (ps[p].VarId, ps[q].VarId) ] body = [ Some provedLaw ]
                then Some Blade.Deduce.ProofRing
                else None
            elif q = p + 1 && p < stage3Pairs.Length && stage3Pairs[p] = provedLaw then
                if Blade.Deduce.tablesPairLaw resolver (ps[p].VarId) (ps[q].VarId) body = provedLaw then Some Blade.Deduce.ProofMirror
                else Some Blade.Deduce.ProofRing
            else
                Blade.Deduce.provePair (constructorsOf env) (witnessInlineFn env) (witnessArrayKey env) env.Shared.Subst.Resolve resolver rankOf scalarParams
                    (ps[p].VarId) (ps[q].VarId) negate body
        // The evaluator runs on EVERY claimed pair, proved or not, in the pass
        // that records and reports (`recordable`, rows as rows): its
        // counterexample outranks a proof (ClaimVerdicts.decide). The scalar-
        // sampled pre-pass leaves a proved pair to it, and a synthesized wrapper
        // (`__k`) to its declaration, whose claim check evaluated the same body
        // (declSymmetryContradiction). Only a proved COMM pair is left to
        // another pass: under anticomm the diagonal is evaluated in every
        // pass, since a kernel whose parameters are merely spelled `__a` has
        // no declaration behind it.
        let outcome =
            if isComplex || (not recordable && proof.IsSome && not negate) then None
            elif isText then Some (Blade.Deduce.LawUnevaluated "a String value")
            else
                Some (Blade.Deduce.checkSwapLaw (witnessInlineFn env) (witnessArrayKey env) shapeOf env.Shared.Subst.Resolve
                          a.VarId b.VarId (others |> List.map (_.VarId)) negate isInt (isEnumIndexTag env) body)
        match ClaimVerdicts.decide proof negate (Blade.Deduce.isDivisionFreePolynomial body) outcome with
        | Ok vr -> Ok vr
        | Error (w, note) -> Error (refusal w note)
    let check (kw: string) (groups: int list list) (negate: bool) (provedLaw: Blade.Deduce.Parity)
              (mk: string * string * string -> TypeError) : TypeError option =
        if List.isEmpty groups || ps.Length < 2 then None
        elif isReynolds then
            if recordable then
                for g in groups do
                    ClaimVerdicts.record kernelSpan owner (groupText kw g) ClaimVerdicts.licence
                        "under reynolds the clause is an iteration licence over the symmetrized kernel, not a claim about the kernel"
            None
        else
            let valid (p, q) = not (p < 0 || q >= ps.Length || p = q)
            let rec walk (pairs: (int * int) list) (acc: ((int * int) * (string * string)) list) =
                match pairs with
                | [] -> Ok (List.rev acc)
                | pq :: rest ->
                    match pairOutcome negate provedLaw mk pq with
                    | Error e -> Error e
                    | Ok vr -> walk rest ((pq, vr) :: acc)
            match walk (claimedPairs groups |> List.filter valid) [] with
            | Error e -> Some e
            | Ok results ->
                // One verdict per declared group; an UNEVALUATED one warns
                // (BL4023, ClaimVerdicts.warns) in the pass that records.
                if recordable then
                    for g in groups do
                      let members = g |> List.distinct |> List.sort |> List.filter (fun k -> k >= 0 && k < ps.Length)
                      // A group naming fewer than two parameters claims nothing.
                      if members.Length >= 2 then
                        let mine =
                            results |> List.choose (fun ((p, q), (v, r)) ->
                                if List.contains p members && List.contains q members then
                                    Some ($"{ps[p].Name}, {ps[q].Name}", v, r)
                                else None)
                        let (v, r) = ClaimVerdicts.combine mine
                        ClaimVerdicts.recordVerdict env kernelSpan owner (groupText kw g) v (if ClaimVerdicts.warns v then r else r + writeNote)
                None
    check "comm" commGroups false Blade.Deduce.PInv CommContradictsWitness
    |> Option.orElseWith (fun () ->
        check "anticomm" antisymGroups true Blade.Deduce.PNeg AnticommContradictsWitness)

/// THE CLAIM CHECK OF A FOLD KERNEL (ledger G444; the owner's decision 2): a
/// `where comm` / `where anticomm` on the lambda a `reduce` folds with gets a
/// verdict by the same machinery as a loop-object kernel's -- REFUTED is
/// BL4013, UNEVALUATED warns (BL4023), and it is recorded under `claims:`. Each
/// parameter is sampled by its own type (a fold folds cells, or rows of a
/// rank the type says). Run once the fold is typed, so the parameters are
/// unified with the operand's cells. A named function as the kernel (its eta
/// wrapper) is judged at its declaration. Whether the claim licenses
/// REASSOCIATING the fold is a separate question (associativity,
/// Deduce.proveFoldAssociative at lowering).
let foldKernelClaimCheck (env: TypeEnv) (tKernel: TypedExpr) : TypeError option =
    match tKernel.Kind with
    | TExprLambda li when not (List.isEmpty li.CommGroups && List.isEmpty li.AntisymGroups) ->
        let resolver (cid: IRId) =
            match env.Shared.FuncSignParities.TryGetValue cid with
            | true, sp -> Some sp
            | _ -> None
        let stage3 = Blade.Deduce.deduceAdjacentPairs (witnessInlineFn env) resolver li.Params li.Body
        let shapeOf (id: IRId) =
            match li.Params |> List.tryFind (fun p -> p.VarId = id) with
            | Some p -> witnessShapeOf env p.Type None
            | None -> Blade.Deduce.SampleScalar
        // An anticomm group rides CommGroups too (Lowering); the check takes
        // the comm groups that are not anticomm ones.
        let commOnly = li.CommGroups |> List.filter (fun g -> not (List.contains g li.AntisymGroups))
        kernelClaimCheck env "<fold kernel>" li.Params li.Body [] stage3 commOnly li.AntisymGroups false tKernel.Span shapeOf true
    | _ -> None
/// The kernel's grid shape, all of it known once buildApplyKernelGrid has computed it (the input ranks come
/// from buildApplyKernelShape, the rest from buildApplyKernelGrid): handed to buildApplyKernelBody,
/// buildApplyBodyUnits and buildApplyResult. A carrier, never compared (see ApplyOperands).
[<NoEquality; NoComparison; RequireQualifiedAccess>]
type ApplyKernelShape =
    { KernelInputRanks: int list
      GridArrayTypes: IRArrayType list
      KernelTDims: IRIndexType list
      KernelSignParities: KernelSignParity list
      States: SymcomState list
      TriLevels: bool list
      KernelOutputRank: int
      Speedup: int64 }

/// WHICH row parameter does a row kernel RETURN -- the operand its result's
/// length comes from (its position; G534)? Read down the body's return spine:
/// a parameter, an elementwise form of rows (two co-iterated rows have one
/// length, checked where they meet), a call of a function whose body is known.
/// None where the spine does not end at one parameter: an `if` of two rows, a
/// row the body builds itself.
let private returnedRowParam (env: TypeEnv) (info: TypedLambdaInfo) : int option =
    let isRow (t: IRType) =
        match IR.stripUnits (env.Shared.Subst.Resolve t) with
        | ArrayElem _ -> true
        | IRTInfer id ->
            (env.Shared.Subst.GetArityConstraint id |> Option.exists (fun k -> k >= 1))
            || (match IR.stripUnits (env.Shared.Subst.Resolve info.ReturnType) with
                | IRTInfer r -> r = id
                | _ -> false)
        | _ -> false
    // `ps`: the variables of the body being read, each with the kernel
    // parameter it stands for.
    let rec go (fuel: int) (ps: Map<IRId, int option>) (e: TypedExpr) : int option =
        if fuel <= 0 then None else
        let sub = go (fuel - 1) ps
        match e.Kind with
        | TExprVar (_, vid, _) -> Map.tryFind vid ps |> Option.flatten
        | TExprBlock (stmts, Some fin) ->
            // A name the block assigns whole may hold another row later.
            let ps =
                stmts |> List.fold (fun ps s ->
                    match s with
                    | TStmtLet b -> Map.add b.VarId (go (fuel - 1) ps b.Value) ps
                    | TStmtAssign ({ Kind = TExprVar (_, vid, _) }, _) -> Map.add vid None ps
                    | _ -> ps) ps
            go (fuel - 1) ps fin
        | TExprLet (_, vid, v, body) -> go (fuel - 1) (Map.add vid (sub v) ps) body
        | TExprCompute x | TExprUnaryOp (_, x) -> sub x
        | TExprBinOp (Elementwise, _, l, r) ->
            [ l; r ] |> List.filter (fun x -> isRow x.Type) |> List.tryPick sub
        | TExprIf (_, t, f) ->
            (match sub t, sub f with
             | Some a, Some b when a = b -> Some a
             | _ -> None)
        | TExprApp (f, args) ->
            (match calleeDeclId env f |> Option.bind (rowInlineFn env) with
             | Some (paramIds, body) when paramIds.Length = args.Length ->
                 go (fuel - 1) (List.zip paramIds (args |> List.map sub) |> Map.ofList) body
             | _ -> None)
        | _ -> None
    go 64 (info.Params |> List.mapi (fun i p -> (p.VarId, Some i)) |> Map.ofList) info.Body

/// The TOP-LEVEL TUPLE WIDTH of a value, by its STATIC type, seen through any
/// number of alias hops (docs/plan-tuples-vs-arg-packs.md 6c, rule 1). `None`
/// for anything that is not a tuple. This is the only thing the matcher reads
/// off a node: its spine width, never its depth.
let rec tupleNodeWidth (env: TypeEnv) (e: TypedExpr) : int option =
    match env.Shared.Subst.Resolve e.Type with
    | IRTTuple ts when ts.Length >= 2 -> Some ts.Length
    | _ -> None

/// The COMPONENTS of a tuple node, if they can be named as expressions.
/// A tuple-typed value whose alias chain does not end at a written tuple (a
/// `<&!>` fusion result, say) has a width but no component expressions; the
/// callers report that rather than inventing projections.
and tupleNodeParts (env: TypeEnv) (e: TypedExpr) : TypedExpr list option =
    match (resolveTypedExprDeep env e).Kind with
    | TExprTuple es when es.Length >= 2 -> Some es
    | _ -> None

/// The SPINE of a pack (docs/plan-tuples-vs-arg-packs.md 6c, rules 1 and 3).
///
/// Each element of a written operand list is ONE NODE, and its internal
/// structure is DATA that survives -- this is the one-level rule that replaced
/// 6b's free-monoid deep-flatten. The single transformation applied here is
/// rule 3's ONE-LEVEL SPLICE: a pack that is a single tuple node opens into its
/// components, which is what makes `f((a, b)) == f(a, b)` and, with the alias
/// fixpoint below it, what makes `K <@> (A, B)`, `let P = (A, B); K <@> P` and
/// `let Q = P; K <@> Q` one program (3.1's M1, 3.2's M4).
///
/// It does NOT recurse: `(A, (B, C))` splices to the two nodes `A` and
/// `(B, C)`, and the second stays a tuple. Under 6b it became three leaves,
/// which silently equated `(A, (B, C))` with `(A, B, C)`, destroyed nested
/// tuples as data, and broke `Poly`'s documented "arity counts top level"
/// (formalism.md:787). 6c's ruling restores all three, at the cost of the
/// cross-level recount (`Tuple<4>` over `((a,b),(c,d))`, which is now an error
/// steering to the flat spelling).
///
/// A node that came through an alias is reported as the ALIAS EXPRESSION, not
/// the chased binding: identities (`AIDVariable name`) are read off these
/// nodes, and a plain non-tuple binding must keep naming itself exactly as it
/// does today. Only the outermost tuple structure is seen through.
and packSpine (env: TypeEnv) (operands: TypedExpr list) : TypedExpr list =
    match operands with
    | [single] ->
        match tupleNodeParts env single with
        | Some parts -> parts
        | None -> operands
    | _ -> operands

/// The `<$>` half of the compact-class inheritance check (see
/// compactClassInheritError). `f <$> c` applies f to every element of c, so f
/// must commute with the mirror involution of c's storage class before the
/// result may keep that class -- and it does keep it: the arms below copy c's
/// index-type record wholesale, `Symmetry` included, for ANY f.
///
/// The question is asked of the MAPPED-OVER computation `tC`, not of the
/// deduced output type, because the two can disagree. When f's return type is
/// still an inference variable the arms fall through to `retTy` and the output
/// carries no records at all at this point; codegen then folds f into the inner
/// kernel (applyFunctorWrappers / mapKernelInner) and allocates from the INNER
/// apply's type -- which was deduced before f existed and so certified only the
/// inner kernel's parity. Keying off `tC` covers both routes.
///
/// f is unary by construction here (it maps one element), so the law is always
/// its parameter 0's.
/// The type of `f <$> c` (both spellings, binary and `object_for(<$>)`): c's
/// array with f's result as its cell (formalism 10.1, `<$>` maps each value
/// c yields). A wrapper whose parameter is still OPEN -- a generic `lambda(v)
/// -> v * v` instantiated here -- takes c's cell, so its result resolves; and
/// an array keeps its shape when that result is still open. Before (R20) an
/// open result replaced the whole type: `sq <$> (reynolds map)` was typed a
/// scalar, and every lane printed the array as one (a heap pointer). A
/// wrapper over a map the pipeline fusion composes never reached here.
/// The cell is what the map `method_for(c) <@> f` types it (G651): a tuple, a
/// struct and an index value are cells as a number is, and a number carries the
/// unit f's body computes from the cell's (stageCellUnits). A stage that hands
/// back an ARRAY per cell has the row map's extra axes: it is typed as that map
/// (TypeCheckInfer.inferStageOver, gap G671), and what reaches here is one whose
/// function is no kernel a map takes, refused.
and functorMapOutputType (env: TypeEnv) (tF: TypedExpr) (tC: TypedExpr) : TypeResult<IRType> =
    meetStageCell env tF tC
    match env.Shared.Subst.Resolve tF.Type, env.Shared.Subst.Resolve tC.Type with
    | FuncElem (_, retTy), ArrayElem arr ->
        match env.Shared.Subst.Resolve retTy with
        | IRTInfer _ as r -> Ok (mkArrayLike { arr with ElemType = r })
        | r when isCellType r || (IR.stripUnits r).IsIRTInfer ->
            let walked =
                match stageCellUnits env tF with
                // the `<@>` seam's own deferral (buildApplyBodyUnits): inside a
                // lambda whose parameters are still open the units are provisional
                | Error _ when env.InLambdaBody
                               && (typedExprHasProvisionalUnits env tC || typedExprHasProvisionalUnits env tF) -> Ok None
                | u -> u
            walked |> Result.map (fun units ->
                let cell =
                    match IR.stripUnits r, units with
                    | (IRTScalar _ as bare), Some (Some u) -> IRTUnitAnnotated (bare, u)
                    | (IRTScalar _ as bare), Some None -> bare
                    | _ -> r
                mkArrayLike { arr with ElemType = cell })
        | ArrayElem _ ->
            Error (BuiltinArgErr "`f <$> c` with an f that returns an array for a cell is the map `method_for(c) <@> f`, whose result has the array's axes after c's. A map's kernel is a lambda or a named function, and this f is neither: write a function that applies it, and use that one")
        | r -> Ok r
    | FuncElem (_, retTy), _ -> Ok retTy
    | _ -> Ok tC.Type  // fallback: preserve computation type

/// A stage's parameter still open takes c's cell.
and meetStageCell (env: TypeEnv) (tF: TypedExpr) (tC: TypedExpr) : unit =
    (match env.Shared.Subst.Resolve tF.Type, env.Shared.Subst.Resolve tC.Type with
     | FuncElem ([ p ], _), ArrayElem arr ->
         (match env.Shared.Subst.Resolve p with
          | IRTInfer _ -> unify env.Shared.Subst p arr.ElemType |> ignore
          | _ -> ())
         notePinnedParamUnits env (resolveTypedExprDeep env tF) [ arr.ElemType ]
     | _ -> ())
    // (F2: the wrapper's field reads / tuple projections of its now-known
    // parameter take their types before its return is read)
    settleOpenProjections env tF

/// Does the stage f hand back an ARRAY for a cell of the array c?
and stageReturnsRow (env: TypeEnv) (tF: TypedExpr) (tC: TypedExpr) : bool =
    match env.Shared.Subst.Resolve tF.Type, env.Shared.Subst.Resolve tC.Type with
    | FuncElem ([ _ ], _), ArrayElem _ ->
        meetStageCell env tF tC
        (match env.Shared.Subst.Resolve tF.Type with
         | FuncElem (_, retTy) -> (match env.Shared.Subst.Resolve retTy with ArrayElem _ -> true | _ -> false)
         | _ -> false)
    | _ -> false

/// The unit of the cells a `<$>` stage yields, computed from its BODY as a map
/// kernel's is (G651): the body was typed while its parameter was open, so the
/// units its type carries may be the cell's own where the body squares it. The
/// answer is stageBodyUnits'; a stage inside a kernel body whose parameters are
/// still open is walked again by that kernel's second pass (nestedStageElemUnits).
and stageCellUnits (env: TypeEnv) (tF: TypedExpr) : TypeResult<UnitSig option option> =
    let subst = env.Shared.Subst
    match subst.Resolve tF.Type with
    | FuncElem ([ p ], _) -> stageBodyUnits env Map.empty (IR.getUnits (subst.Resolve p) |> Option.map Some) tF
    | _ -> Ok None

/// A parameter whose type is a WRITTEN TUPLE meets the cell its operand hands
/// it (G622): member by member, as an unannotated parameter takes the cell's
/// own type -- nothing converts (formalism 2.4), so `(Int32, Float64)` over
/// `(Int64, Float64)` cells is a type error. Two things `unify` alone does not
/// say: an index value meets a member declared `Int64`, the position it is, as
/// it meets an `Int64` parameter; and each member is RESOLVED at its turn, so
/// two members sharing one open variable (a `Tuple<2>` whose body ties them)
/// are refused over cells of two types, where unify would promote the variable
/// to the wider one. Any other pair of types is unify's.
and meetTupleCell (env: TypeEnv) (paramTy: IRType) (cell: IRType) : TypeResult<unit> =
    let resolve (t: IRType) = env.Shared.Subst.Resolve t
    match resolve paramTy, resolve cell with
    | IRTTuple ps, IRTTuple cs when ps.Length = cs.Length ->
        let meetMember (acc: TypeResult<unit>) (p: IRType, c: IRType) =
            acc |> Result.bind (fun () ->
                match resolve p, resolve c with
                | IRTScalar ETInt64, (IRTNat _ | IRTIdxTagged (IRTScalar ETInt64, _)) -> Ok ()
                | IRTTuple _, IRTTuple _ -> meetTupleCell env p c
                | pr, cr -> unify env.Shared.Subst pr cr)
        List.zip ps cs |> List.fold meetMember (Ok ())
    | _ -> unify env.Shared.Subst paramTy cell

/// `f <$> c` meets the cells as the map `method_for(c) <@> f` does.
/// functorMapOutputType binds only a parameter still wholly open, so an
/// annotation went unread here. Its UNITS, a plain parameter's and each
/// member's of a tuple one (G636), get the `<@>` seam's verdicts; where the
/// parameter is a WRITTEN tuple the cells must be that tuple (meetTupleCell). A
/// plain parameter's element class is judged at lowering (acJudgeSlot). A generic
/// declaration arrives as an instance (TypeCheckInfer.stageInstance); one still
/// unfinished (a stage of itself in its own body) holds its own GENERIC
/// variables, which one use may not bind: left as it was.
and functorMapParamClash (env: TypeEnv) (tF: TypedExpr) (tC: TypedExpr) : TypeError option =
    match env.Shared.Subst.Resolve tF.Type, env.Shared.Subst.Resolve tC.Type with
    | FuncElem ([ p ], _), ArrayElem arr ->
        let judged (judge: string -> IRType -> IRType -> TypeError option) =
            slotAndMembersClash env judge (fun () -> kernelSlotLabel env (resolveTypedExpr env tF) 0) p arr.ElemType
        judged (quantitySlotClash env)
        |> Option.orElseWith (fun () -> judged (unitSlotClash env))
        |> Option.orElseWith (fun () ->
         match env.Shared.Subst.Resolve p, IR.stripUnits (env.Shared.Subst.Resolve arr.ElemType) with
         | IRTTuple _, (IRTTuple _ | IRTScalar _)
             when not (freeInferVars env.Shared.Subst p |> Set.exists env.Shared.Subst.IsPolymorphicId) ->
             (match meetTupleCell env p arr.ElemType with
              | Ok () -> None
              | Error e -> Some e)
         | _ -> None)
    | _ -> None

and functorMapInheritError (env: TypeEnv) (tF: TypedExpr) (tC: TypedExpr)
                           : TypeError option =
    match env.Shared.Subst.Resolve tC.Type with
    // SymWreath joins the filter: a wreath class whose mirror negates (any '-'
    // level) needs the same certificate, and leaving it out would let an inner
    // '-' level inherit through a `<$>` map uncertified.
    | ArrayElem arr when
            arr.IndexTypes |> List.exists (fun ix ->
                ix.Rank > 1
                && (ix.Symmetry = SymAntisymmetric || ix.Symmetry = SymHermitian
                    || ix.Symmetry = SymWreath)) ->
        let signResolver (calleeId: IRId) =
            match env.Shared.FuncSignParities.TryGetValue calleeId with
            | true, ps -> Some ps
            | _ -> None
        // An f that surfaces as neither a lambda nor a summarized top-level
        // function certifies nothing and lands on the conservative refusal.
        let (signParities, conjCommutes, fName) =
            match (resolveTypedExpr env tF).Kind with
            | TExprLambda li ->
                (Blade.Deduce.deduceSignParities signResolver li.Params li.Body,
                 Blade.Deduce.deduceConjCommutes li.Params li.Body,
                 (match li.Params, li.Body.Kind with
                  // (the wrapper a generic declaration is a stage by: its function's name)
                  | p :: _, TExprApp ({ Kind = TExprVar (name, _, _) }, _) when p.Name.StartsWith "__k" -> name
                  | p :: _, _ -> p.Name
                  | [], _ -> "the mapped element"))
            | TExprVar (name, id, _) ->
                // A top-level `function` is bound with TypedValue = None, so
                // resolveTypedExpr can never surface it as a lambda; read its
                // recorded interprocedural sign summary instead. There is no
                // conjugation side-channel, so a Hermitian input refuses here.
                ((match env.Shared.FuncSignParities.TryGetValue id with
                  | true, ps -> ps
                  | _ -> []), [], name)
            | _ -> ([], [], "the mapped element")
        arr.IndexTypes
        |> List.filter (fun ix -> ix.Rank > 1)
        |> List.tryPick (fun ix ->
            compactClassInheritError ix.Symmetry (orbitLevelsOf ix) 0 fName signParities conjCommutes)
    | _ -> None

/// A reynolds map read where a PACKED one is refused -- by a `<$>` / `@>>` stage,
/// by another map (a comparison or `F + 1.0` among them), beside another
/// computation in a choice: record the WRAPPED KERNEL of every apply `tC` can be
/// (through named deferred maps, `|> compute`, earlier stages, a guard and both
/// sides of a choice), so the held-back antisymmetric reynolds advice naming that
/// kernel is dropped (SharedTables.ReynoldsAntiAdvice; design-finding note 9):
/// with the clause on the kernel every map of it is packed; a stage or map over
/// one must then be sign-odd (BL4015), and a choice's two sides must be packed
/// alike (BL3001).
and noteStagedReynolds (env: TypeEnv) (tC: TypedExpr) : unit =
    // (a typed-tree spine: any other node maps no apply, and then no advice is dropped)
    let rec note (depth: int) (e: TypedExpr) =
        if depth <= 32 then
            match (resolveTypedExpr env e).Kind with
            | TExprApply info ->
                (match (resolveTypedExpr env info.Kernel).Kind with
                 | TExprReynolds (lam, _) ->
                     (match (resolveTypedExpr env lam).Kind with
                      | TExprLambda li -> env.Shared.ReynoldsStagedKernels.Add li.Body.Span |> ignore
                      | _ -> ())
                 | _ -> ())
            | TExprCompute inner | TExprFunctorMap (_, inner) | TExprGuard (_, inner) -> note (depth + 1) inner
            | TExprChoice (l, r) ->
                note (depth + 1) l
                note (depth + 1) r
            | _ -> ()
    note 0 tC

/// Eta-expand a bare named-function reference used in KERNEL position:
///   lkm  ==>  lambda(__k0..__kn) -> lkm(__k0..__kn)
/// A top-level `function` is bound with TypedValue = None (bindVarSimple),
/// so resolveTypedExpr can never surface it as a TExprLambda -- hence
/// `method_for(...) <@> lkm` and `object_for(lkm)` never match a kernel arm.
/// This mirrors the prefix partial-application eta-expansion (the FuncElem
/// arm of the ExprApp case) but for the 0-args case that path deliberately
/// excludes, so the synthesized lambda rides the entire existing lambda
/// pipeline (captures, lifting, std::function emission, kernel wrappers).
/// Returns None when `kernelExpr` is not a bare function reference -- callers
/// then fall back to their ordinary `inferExpr env kernelExpr`. Gated to
/// kernel positions only, so bare function VALUES elsewhere are unaffected.
/// G114: the element (any `hintableElem`) a map operand
/// expression delivers, read syntactically WITHOUT typing it (the operand is
/// typed after its kernel): a named array (any rank) or scalar, elementwise
/// `+ - * /` and negation of such leaves and literals, every non-literal
/// leaf the same element. Anything else (a call, a mixed width) is None, so
/// the kernel parameter's literal partners are wide. A hint only, so
/// a wrong guess cannot change a shape: the parameter stays open.
and operandElemHint (env: TypeEnv) (e: Expr) : ElemType option =
    // Some (Some et): an operand of element et; Some None: a literal.
    let rec guess (fuel: int) (e: Expr) : ElemType option option =
        if fuel <= 0 then None else
        match e.Kind with
        | ExprKind.ExprLit (LitInt _ | LitFloat _) -> Some None
        | ExprKind.ExprVar v ->
            (match lookupVar v env with
             | Some vi ->
                 let elemOf (t: IRType) =
                     match IR.stripUnits (env.Shared.Subst.Resolve t) with
                     | IRTScalar et when litClassOf et >= 0 -> Some (Some et)
                     | _ -> None
                 (match IR.stripUnits (env.Shared.Subst.Resolve vi.Type) with
                  | ArrayElem at -> elemOf at.ElemType
                  | t -> elemOf t)
             | None -> None)
        | ExprKind.ExprUnaryOp (OpNeg, x) -> guess (fuel - 1) x
        | ExprKind.ExprBinOp (Elementwise, (OpAdd | OpSub | OpMul | OpDiv), l, r) ->
            (match guess (fuel - 1) l, guess (fuel - 1) r with
             | Some (Some a), Some (Some b) when a = b -> Some (Some a)
             | Some (Some a), Some None | Some None, Some (Some a) -> Some (Some a)
             | Some None, Some None -> Some None
             | _ -> None)
        | _ -> None
    match guess 32 e with
    | Some (Some et) when hintableElem et -> Some et
    | _ -> None

/// Pick the zero literal for an element type. ETIndexRef _ requires looking up
/// the alias in env.TypeDefs: a string-valued EnumIdx needs LitString "" (the
/// empty string is the natural zero for std::string), an int-valued EnumIdx
/// uses LitInt 0L. ETString itself uses LitString "". Other types follow the
/// obvious pattern. This is consulted by every site that synthesizes a "zero
/// kernel" for a method_for / object_for with `<@> zero` -- the runtime value
/// is rarely meaningful semantically (no obvious string identity for fold),
/// but the literal kind must match the element type or codegen produces
/// invalid C++.
/// An element type still OPEN (a generic body's polymorphic element): the
/// implicit `(+)` seed of a fused fold is then a typed TExprZero, not a
/// literal of the Float64 default.
and isOpenElemType (env: TypeEnv) (t: IRType) : bool =
    match env.Shared.Subst.Resolve t with
    | IRTInfer _ | IRTUnitAnnotated (IRTInfer _, _) -> true
    | _ -> false

and zeroLitForElem (_env: TypeEnv) (et: ElemType) : TypedExprKind =
    match et with
    | ETInt32 | ETInt64 | ETNat32 | ETNat64 -> TExprLit (LitInt 0L)
    | ETBool -> TExprLit (LitBool false)
    | ETString -> TExprLit (LitString "")
    | _ -> TExprLit (LitFloat 0.0)

and inferApplyMethodForZero (env: TypeEnv) (mfInfo: TypedMethodForInfo) (tLeft: TypedExpr) : TypeResult<TypedExpr> =
    // M <@> zero: synthesize a lambda that returns 0 for each index point.
    // Infer element type from first array, default to Float64. Extract
    // the primitive scalar for the literal-choice match below;
    // non-primitive elem types (struct/named) fall through to Float64 --
    // this path semantically requires a primitive-typed array anyway,
    // since `zero` produces literal 0/false values.
    let elemTypeIR =
        mfInfo.ArrayTypes |> List.tryHead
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
    // Create one parameter per array (all rank-0 element types)
    let nArrays = mfInfo.Arrays.Length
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
        Parallel = []  // synthesized (zero kernel): no user clause
        SelfBinding = None  // anonymous: cannot self-reference
    }
    let tZeroKernel = mkTyped (TExprLambda lambdaInfo) (IRTScalar elemType)
    buildApplyInfo env mfInfo.Arrays mfInfo.Identities mfInfo.ArrayTypes mfInfo.SDimsPerArray mfInfo.SharedIndexTypes lambdaInfo tLeft tZeroKernel false false

and buildApplyInfo (env: TypeEnv)
    (arrays: TypedExpr list) (identities: ArrayIdentity list)
    (arrayTypes: IRArrayType list) (sDimsPerArray: int list)
    (sharedIndexTypes: IRIndexType list)
    (lambdaInfo: TypedLambdaInfo)
    (tLoop: TypedExpr) (tKernel: TypedExpr)
    (isReynolds: bool) (isReynoldsAntisym: bool)
    : TypeResult<TypedExpr> = typed {

    // ---- THE SPINE MATCHER (docs/plan-tuples-vs-arg-packs.md 6c, rule 2) ----
    // The operand pack arrives here as a SPINE: one node per top-level element,
    // with nested tuples still intact. This is where the schema and the spine
    // meet -- and it has to be here rather than at the former, because
    // `method_for(...)` is built before the kernel is known.
    //
    // Greedy, left to right:
    //   * an UNANNOTATED parameter takes one non-tuple node. Facing a tuple
    //     node it is an error demanding an annotation -- 5.2's rule one level
    //     out: the pack reading and the whole-tuple reading both type and
    //     disagree, and the body cannot vote (5.1).
    //   * a `Tuple<k>` parameter takes one tuple node of top-level width k
    //     (direct bind) and nothing else (the regroup of k consecutive plain
    //     nodes is retired, below).
    //
    // Greedy is deterministic, and the other grouping is now spellable, because
    // structure survives: `(t1, a, b)` against `[y: Tuple<2>, z]` takes t1 for
    // y, and `((t1, a), b)` is how you say the other thing (rule 4).
    //
    // Whatever a `Tuple<k>` parameter binds, the LOOP still iterates k operands
    // -- a tuple of arrays has nothing to iterate as a unit -- so a directly
    // bound tuple node opens into its k components here, and the tuple is
    // rebuilt per iteration by the surface rewrite further down.
    //
    // Runs ONLY when some node is tuple-typed or some parameter is a tuple
    // parameter; every other pack is untouched, which keeps this off the hot
    // path.
    //
    // REGROUP RETIRED (design-finding note 7, owner ruling 2026-12-19: "Keep
    // the splice, retire the regroup"): a `Tuple<k>` parameter takes ONE
    // tuple node of width k, and k plain operands are no longer gathered into
    // it -- `K2 <@> (A, B, C)` against `lambda(x, p: Tuple<2>)` is an arity
    // error, and the grouping is written, `K2 <@> (A, (B, C))`. So the
    // matcher also runs when no node is a tuple but some parameter is.
    //
    // A ZIP is the one operand list that IS a tuple node without being
    // written as one: `method_for(zip(B, C))` iterates PAIRS, and its arrays
    // arrive here as the pair's components (sharedIndexTypes non-empty). Its
    // two readings are the splice (`lambda(a, b)`, the pair unpacked into two
    // parameters) and the direct bind (`lambda(p: Tuple<2>)`, the pair whole);
    // any other schema over a zip would regroup inside the pair.
    //
    // A CELL THAT IS A TUPLE (G622). An operand array whose cells are tuples
    // (`Array<(Int64, Float64) like I>`) is one plain NODE of the spine, and it
    // hands the kernel one tuple per iteration: a tuple parameter facing it
    // names that cell's type, exactly what the unannotated parameter is given by
    // inference. Its width is then ONE operand, everywhere below: the matcher,
    // the defaults fill, the expansion into rows (there are no rows to rebuild
    // it from), the `comm` refusal and the omp remap all see the ordinary
    // parameter the unannotated spelling has, and the row unification judges the
    // annotation (meetTupleCell). Nothing is gathered: over plain operands the
    // parameter keeps its written width, and the refusal below.
    let writtenWidth (p: TypedParam) =
        match env.Shared.DeclaredTupleWidths.TryGetValue p.VarId with
        | true, w -> w
        | _ -> 1
    let zipTakenWhole =
        not sharedIndexTypes.IsEmpty
        && (match lambdaInfo.Params with
            | p :: rest ->
                writtenWidth p = arrays.Length
                && rest |> List.forall (fun q -> writtenWidth q = 1 && q.Default.IsSome)
            | [] -> false)
    let tupleCellParams : TypeResult<Set<IRId>> =
        // The parameters in step with the operands: one each, except that a
        // virtual operand (`range<I, J>`) hands one per index it iterates.
        let rec pair (ps: TypedParam list) (ops: (TypedExpr * IRArrayType) list) (acc: Set<IRId>) =
            match ps, ops with
            | [], _ | _, [] -> Ok acc
            | p :: pt, (n, at) :: rest ->
                if (tupleNodeWidth env n).IsSome then pair pt rest acc
                elif at.IsVirtual then
                    let slots = at.IndexTypes |> List.sumBy (_.Rank)
                    pair (List.skip (min slots ps.Length) ps) rest acc
                elif writtenWidth p = 1 || at.IndexTypes.IsEmpty then pair pt rest acc
                else
                    match IR.stripUnits (env.Shared.Subst.Resolve at.ElemType) with
                    | IRTTuple ts when ts.Length <> writtenWidth p ->
                        Error (KernelPackArity
                                 ($"kernel parameter '{p.Name}' is declared a {writtenWidth p}-tuple, but each cell of the operand in that position is a {ts.Length}-tuple. Annotate the cell's own type, or leave the parameter unannotated to take it."))
                    | IRTTuple _ -> pair pt rest (Set.add p.VarId acc)
                    // Cells still open: this parameter decides them, as `lambda(x: Float64)`
                    // does. An enclosing lambda's row is judged against its operand by the
                    // outer application; a declaration's own type variable (`ts: T^1`) is the
                    // tuple from here on, for every call (decision G635).
                    | IRTInfer v when (env.Shared.Subst.GetLiteralDefault v).IsNone
                                      && (env.Shared.Subst.GetElemCast v).IsNone ->
                        // (`Tuple<2>` says a pair and not of what: its members are the declaration's
                        // to keep open, for each call to decide)
                        if env.Shared.Subst.IsPolymorphicId v then
                            freeInferVars env.Shared.Subst (env.Shared.Subst.Resolve p.Type) |> Set.iter env.Shared.Subst.MarkPolymorphic
                        pair pt rest (Set.add p.VarId acc)
                    | _ -> pair pt rest acc
        if zipTakenWhole || arrays.Length <> arrayTypes.Length
           || not (lambdaInfo.Params |> List.exists (fun p -> writtenWidth p > 1)) then Ok Set.empty
        else pair lambdaInfo.Params (List.zip arrays arrayTypes) Set.empty
    let! tupleCellParams = tupleCellParams
    let widthOfParam (p: TypedParam) =
        if tupleCellParams.Contains p.VarId then 1 else writtenWidth p
    let anyWideParam = lambdaInfo.Params |> List.exists (fun p -> widthOfParam p > 1)
    let zipPack = not sharedIndexTypes.IsEmpty
    let spineMatch : TypeResult<(TypedExpr list * ArrayIdentity list * IRArrayType list * int list) option> =
        if zipPack then
            match lambdaInfo.Params with
            | p :: rest when anyWideParam
                             && not (widthOfParam p = arrays.Length
                                     && rest |> List.forall (fun q -> widthOfParam q = 1 && q.Default.IsSome)) ->
                Error (KernelPackArity
                         ($"this kernel declares a `Tuple<{widthOfParam p}>`-style tuple parameter, but its operand is a zip of {arrays.Length} arrays, which hands the kernel ONE {arrays.Length}-tuple per iteration. Take it whole (`lambda(p: Tuple<{arrays.Length}>)`) or as {arrays.Length} parameters (`lambda(a, b, ...)`); plain operands are never regrouped into a tuple parameter."))
            | _ -> Ok None
        elif not anyWideParam && not (arrays |> List.exists (fun a -> (tupleNodeWidth env a).IsSome)) then Ok None
        else
            let widthOf = widthOfParam
            // A SYNTHESIZED parameter (`__`-prefixed: the eta wrappers built for
            // a named-function kernel, the Poly deferred former, sections, zero)
            // is not a name the user can annotate, so the annotation demand is
            // not addressed to anyone -- it gets its own message naming the
            // OPERAND instead.
            //
            // `Poly` reaches here having already counted TOP-LEVEL arity
            // (formalism.md:787), which is the property 6c restores: the pack
            // width the deferred former eta-expands to is the number of NODES,
            // so `(A, (B,C))` is arity 2 with a tuple second argument, not
            // arity 3. Passing that tuple to a `Poly` pack is 3.8's M9 and is
            // broken in every spelling, so it is refused here rather than
            // allowed to reach codegen as an undeclared temporary (measured:
            // `psum_arity_2_...(A____i0, __v18)` with `__v18` never declared).
            let rec walk (ps: TypedParam list) (ns: TypedExpr list)
                         (acc: TypedExpr list) : TypeResult<TypedExpr list> =
                match ps, ns with
                | [], [] -> Ok (List.rev acc)
                | [], _ -> Ok (List.rev acc @ ns)   // arity is settled downstream
                | _, [] -> Ok (List.rev acc)        // ditto (defaults may fill)
                | p :: pt, n :: nt ->
                    let w = widthOf p
                    // An operator SECTION's two params are synthesized as plain
                    // `a`/`b` rather than `__`-prefixed, so it needs its own
                    // test: `(+)` has no parameter list to annotate either.
                    let synthetic =
                        env.Shared.Builder.IsCompilerName p.Name
                        || tKernel.Kind.IsTExprSection
                    match tupleNodeWidth env n, w with
                    | Some tw, 1 when not synthetic ->
                        Error (KernelPackArity
                                 ($"kernel parameter '{p.Name}' is unannotated but the operand in that position is a {tw}-tuple. Tuple-ness is never inferred: annotate the parameter `Tuple<{tw}>` to take the group as one tuple, or write {tw} parameters and pass the components separately."))
                    | Some tw, 1 ->
                        Error (KernelPackArity
                                 ($"this kernel takes the {tw}-tuple in operand position {(arrays.Length - nt.Length)} as ONE argument (its parameter list counts top-level operands), and a tuple of arrays has nothing to iterate. Pass the components as separate operands, or use a kernel whose parameter in that position is annotated `Tuple<{tw}>`."))
                    | Some tw, k when tw = k ->
                        // DIRECT BIND. Opened into components for the loop; the
                        // tuple is rebuilt at kernel entry by the surface rewrite.
                        (match tupleNodeParts env n with
                         | Some parts -> walk pt nt (List.rev parts @ acc)
                         | None ->
                             Error (KernelPackArity
                                      ($"kernel parameter '{p.Name}' is declared `Tuple<{k}>` and the operand in that position is a {tw}-tuple VALUE whose components cannot be named (a fused or computed tuple). Bind the components to their own names and pass them as separate operands.")))
                    | Some tw, k ->
                        Error (KernelPackArity
                                 ($"kernel parameter '{p.Name}' is declared `Tuple<{k}>` but the operand in that position is a {tw}-tuple. Widths are matched at the TOP LEVEL only -- a `Tuple<{k}>` cannot re-count across nesting. Write the operands flat, or change the annotation to `Tuple<{tw}>`."))
                    | None, 1 -> walk pt nt (n :: acc)
                    | None, k ->
                        // The REGROUP is retired: k plain operands are not
                        // gathered into a `Tuple<k>` parameter.
                        Error (KernelPackArity
                                 ($"kernel parameter '{p.Name}' is declared `Tuple<{k}>`, so it takes ONE {k}-tuple operand, but the operand in that position is a plain value. Plain operands are never gathered into a tuple parameter: write the grouping, e.g. `K <@> (x, (y, z))` for `lambda(x, p: Tuple<2>)`."))
            walk lambdaInfo.Params arrays []
            |> Result.map (fun expanded ->
                if expanded.Length = arrays.Length then None
                else
                    let ids =
                        expanded |> List.map (operandIdentity env)
                    let ats =
                        expanded |> List.map (fun (ta: TypedExpr) ->
                            match ta.Type with
                            | ArrayElem at -> at
                            | _ -> { ElemType = IRTScalar ETFloat64; IndexTypes = []; IsVirtual = false; Identity = None })
                    Some (expanded, ids, ats, computeSDimsPerArray ats))

    let! spineExpansion = spineMatch
    let (arrays, identities, arrayTypes, sDimsPerArray) =
        match spineExpansion with
        | Some (a, i, at, sd) -> (a, i, at, sd)
        | None -> (arrays, identities, arrayTypes, sDimsPerArray)

    // DEFAULTED TRAILING KERNEL PARAMS: when the kernel declares more params
    // than the sources supply rows and every EXCESS trailing param carries a
    // default, the apply is a defaults fill -- the omitted params become
    // body-entry lets over their (declaration-typed) default exprs, so each
    // kernel invocation evaluates them at entry with the row params bound:
    //   method_for(A) <@> lambda(x, s = 2.0) -> x * s
    //     ==  method_for(A) <@> lambda(x) -> { let s = 2.0; x * s }
    // The let reuses the param's own VarId, so body references resolve
    // unchanged. Done FIRST so every downstream consumer (deduction, ranks,
    // param unification, grouping) sees the shrunk, ordinary kernel. The
    // co-iteration INDEX-PARAM form (params = arrays + shared index slots)
    // is checked first and wins -- its trailing params are index receivers,
    // not omitted defaults.
    let lambdaInfo =
        let expectedRows =
            arrayTypes |> List.sumBy (fun (at: IRArrayType) ->
                if at.IsVirtual then at.IndexTypes |> List.sumBy (_.Rank) else 1)
        let idxParamCount = sharedIndexTypes |> List.sumBy (_.Rank)
        let coIterIndexForm =
            not sharedIndexTypes.IsEmpty
            && idxParamCount > 0
            && not (arrayTypes |> List.exists (_.IsVirtual))
            && lambdaInfo.Params.Length = arrays.Length + idxParamCount
        // WIDTH-AWARE prefix (docs/plan-tuples-vs-arg-packs.md 6c, 5.3's
        // "defaulted kernel params" seam): the satisfied prefix is the one
        // whose WIDTHS sum to expectedRows, not its first `expectedRows`
        // entries -- `lambda(x, y: Tuple<2>, s = 1.0)` over 3 rows keeps two
        // params, not three. With every width 1 this is `expectedRows`
        // exactly, so the ordinary case is unchanged.
        let widthOf = widthOfParam
        let satisfiedPrefix =
            let mutable acc = 0
            let mutable n = 0
            for p in lambdaInfo.Params do
                if acc < expectedRows then
                    acc <- acc + widthOf p
                    n <- n + 1
            if acc = expectedRows then Some n else None
        if not coIterIndexForm
           && expectedRows > 0
           && (match satisfiedPrefix with
               | Some n -> n < lambdaInfo.Params.Length
                           && (lambdaInfo.Params |> List.skip n |> List.forall (_.Default.IsSome))
               | None -> false) then
            let n = Option.get satisfiedPrefix
            let kept = lambdaInfo.Params |> List.truncate n
            let dropped = lambdaInfo.Params |> List.skip n
            let newBody =
                (dropped, lambdaInfo.Body)
                ||> List.foldBack (fun p body ->
                    mkTypedSpan (TExprLet (p.Name, p.VarId, Option.get p.Default, body)) body.Type body.Span)
            { lambdaInfo with Params = kept; Body = newBody }
        else lambdaInfo

    // ---- TUPLE PARAMS: the schema's re-nesting half ----
    // docs/plan-tuples-vs-arg-packs.md 6c. A `Tuple<k>` parameter consumes k
    // consecutive leaves and receives them AS A TUPLE. It is realized here, in
    // the surface, by the same body-entry-let mechanism the defaults fill
    // above uses: the tuple param is replaced by k fresh row params and the
    // body opens with `let p = (__tp_0, ..., __tp_{k-1})`, reusing p's own
    // VarId so every body reference (`p[0]`) resolves unchanged.
    //
    // Doing it as a SURFACE rewrite rather than in codegen is what keeps this
    // ~30 lines: after it, the schema is all-width-1, so ranks, deduction,
    // grouping, unification, lowering and emission are the flattened path they
    // already were, and `t[i]` is the existing TExprTupleIndex -> std::get<i>.
    // It is the Poly whole-pack arm's move (2.5: eta-expand to the pack width,
    // re-absorb inside) at a width the annotation makes static. The
    // std::make_tuple the let builds is a register shuffle every optimizer
    // folds away -- and it is the ONLY shape that needs no new IR node.
    //
    // The synthesized params take p's OWN element types (its annotation
    // lowered to `IRTTuple [a1..ak]`), so unifying them against the rows
    // downstream also pins the annotation's element slots -- the tuple the let
    // builds then has exactly p's declared type, with nothing left to reconcile.
    let declaredParamCount = lambdaInfo.Params.Length
    let declaredParamWidths = lambdaInfo.Params |> List.map widthOfParam
    let declaredTotalWidth = List.sum declaredParamWidths
    // A `where` clause on a kernel that also declares a tuple parameter splits
    // by CONJUNCT CLASS, because the two classes address parameters in
    // different ways and only one of them survives the expansion below.
    //
    //   * `comm` / `anticomm` are POSITIONAL index lists (CommGroups /
    //     AntisymGroups). The expansion renumbers positions, so a surviving
    //     group would land on the wrong slot -- silently, since a misplaced
    //     comm group degrades to dense storage with no diagnostic. Worse, there
    //     is nothing settled to remap TO: "comm(p, q)" between two PAIRS has no
    //     agreed meaning. REFUSED.
    //
    //   * The PARALLEL STRATEGIES (`WhereClause.Parallel`: `omp`, `cuda`,
    //     `mpi`, and any future member of `ParallelStrategy`) are resolved BY
    //     NAME against the operand a parameter contributes, and under one-level
    //     structural matching (docs/plan-tuples-vs-arg-packs.md 6c) a `Tuple<k>`
    //     parameter is ONE schema node -- so the name still designates a
    //     well-defined unit of the nest after expansion. ALLOWED, with the
    //     licence rewritten onto the synthesized row params by
    //     `remapTupleParallel` below. Strategies carrying no variable names
    //     (`cuda`, `mpi`) are unaffected by the renaming and pass through.
    //
    // The split is on the CLASS, not on a per-strategy allowlist, so a new
    // `ParallelStrategy` case inherits the permitted behaviour automatically.
    let tupleParamWhereClash =
        if declaredTotalWidth = declaredParamCount then None
        elif not (List.isEmpty lambdaInfo.CommGroups)
             || not (List.isEmpty lambdaInfo.AntisymGroups) then
            Some (WhereClauseErr "a `comm`/`anticomm` clause on a kernel that also declares a `Tuple<N>` parameter is not supported: those clauses address parameters by POSITION, and a tuple parameter is expanded into its k row parameters (renumbering every later position). `comm` between two PAIRS has no settled meaning to remap to. Write the parameters flat (one per operand) to use `comm`/`anticomm` here. (The parallel strategies -- `omp`/`cuda`/`mpi` -- ARE supported on a tuple parameter: they resolve by name to the operand node.)")
        else None
    do! requireNone tupleParamWhereClash
    let lambdaInfo =
        if declaredTotalWidth = declaredParamCount then lambdaInfo
        else
            let uid = env.Shared.Builder.FreshId()
            let mutable nextIdx = 0
            let mutable wraps : (TypedParam * TypedParam list) list = []
            let newParams =
                List.map2 (fun (p: TypedParam) w ->
                    if w = 1 then
                        let p' = { p with Index = nextIdx }
                        nextIdx <- nextIdx + 1
                        [p']
                    else
                        let elemTys =
                            match env.Shared.Subst.Resolve p.Type with
                            | IRTTuple ts when ts.Length = w -> ts
                            | _ -> List.init w (fun _ -> env.Shared.Subst.Fresh())
                        let subs =
                            elemTys |> List.mapi (fun i ty ->
                                let sp : TypedParam =
                                    { Name = $"__tp{uid}_{p.Name}_{nextIdx}"
                                      Type = ty; Index = nextIdx
                                      VarId = env.Shared.Builder.FreshId()
                                      Default = None; NameSpan = p.NameSpan
                                      Stated = p.Stated |> List.choose (fun s ->
                                                   match s.Path with
                                                   | j :: rest when j = i -> Some { s with Path = rest }
                                                   | _ -> None) }
                                nextIdx <- nextIdx + 1
                                sp)
                        wraps <- wraps @ [(p, subs)]
                        subs) lambdaInfo.Params declaredParamWidths
                |> List.concat
            let newBody =
                (wraps, lambdaInfo.Body)
                ||> List.foldBack (fun (p, subs) body ->
                    let tupleTy = IRTTuple (subs |> List.map (_.Type))
                    let items = subs |> List.map (fun sp ->
                        mkTypedSpan (TExprVar (sp.Name, sp.VarId, None)) sp.Type body.Span)
                    let tupleExpr = mkTypedSpan (TExprTuple items) tupleTy body.Span
                    mkTypedSpan (TExprLet (p.Name, p.VarId, tupleExpr, body)) body.Type body.Span)
            // PARALLEL LICENCE carry-over across the expansion. `omp(p: n)`
            // names the tuple parameter, which no longer exists in `newParams`
            // -- Lowering.extractParallelism resolves omp vars by NAME against
            // the callable's params, so leaving it alone would drop the whole
            // licence and emit a serial nest whose C++ is indistinguishable
            // from a program that never asked (the failure the refusal above
            // used to prevent by rejecting the program).
            //
            // A `Tuple<k>` parameter is one schema NODE, and the depth counts
            // levels OF THAT NODE, outermost first -- the same rule a rank-k
            // array parameter follows (`omp(a: 2)` on `a: T^2`). The node's
            // levels are its k rows in order, so `omp(p: n)` licenses its first
            // n rows: row j keeps the residual budget `n - j`, and rows past
            // the budget are dropped rather than licensed. `omp(p: 1)` on a
            // 2-tuple therefore threads one level, not two -- the co-iterated
            // tuple contributes ONE licensed axis, exactly as written.
            //
            // Conservative where a row is itself multi-rank: row j is offered
            // `n - j` levels when a strict level count would offer
            // `n - (levels of rows 0..j-1)`. Under-licensing is the safe
            // direction for a cap, and rows of a co-iterated tuple are rank-1
            // in every spelling that exists today.
            // Snapshot before the closure: `wraps` is a mutable local.
            let wrapsFinal = wraps
            let remapTupleParallel (strategies: ParallelStrategy list) =
                if List.isEmpty wrapsFinal then strategies
                else
                    let subNamesOf (n: string) =
                        wrapsFinal |> List.tryPick (fun ((p: TypedParam), subs) ->
                            if p.Name = n then Some (subs |> List.map (fun (s: TypedParam) -> s.Name))
                            else None)
                    strategies |> List.map (function
                        | Omp o ->
                            Omp { o with
                                    Vars =
                                      o.Vars |> List.collect (fun (n, dims) ->
                                        match subNamesOf n with
                                        | Some subs ->
                                            subs
                                            |> List.mapi (fun j s -> (s, dims - j))
                                            |> List.filter (fun (_, d) -> d > 0)
                                        | None -> [(n, dims)]) }
                        // `cuda` / `mpi` carry no variable names: nothing to remap.
                        | s -> s)
            { lambdaInfo with Params = newParams; Body = newBody
                              Parallel = remapTupleParallel lambdaInfo.Parallel }

    // Every buildApply* stage hand-off is BOUND (`let! applied = ..; return applied`), not `return!`:
    // a returned hand-off is a tail call, which makes the whole stage chain tail-call critical, so F#
    // marks every call into it `.tail` (inferApply's seven included) -- and a `.tail` call into an
    // 11-to-23-parameter stage goes through the runtime's tail-call helper. Bound, the chain makes no
    // tail call: about 1.5 % of `blade check` on lsdft (cleanup speed finding, 2026-11-21).
    // TAILCALLS-OFF: the build has had tail calls off since 2026-11-30 (Blade.fsproj), so this binding is no
    // longer needed for speed and may be removed if it is ever in the way.
    let! applied = buildApplySymmetry env
                       { ApplyOperands.Arrays = arrays; ApplyOperands.Identities = identities
                         ApplyOperands.ArrayTypes = arrayTypes; ApplyOperands.SharedIndexTypes = sharedIndexTypes
                         ApplyOperands.LambdaInfo = lambdaInfo; ApplyOperands.Loop = tLoop; ApplyOperands.Kernel = tKernel
                         ApplyOperands.IsReynolds = isReynolds; ApplyOperands.IsReynoldsAntisym = isReynoldsAntisym }
                       sDimsPerArray declaredTotalWidth declaredParamCount
    return applied
}

and buildApplySymmetry (env: TypeEnv) (applyOps: ApplyOperands) (sDimsPerArray: int list) (declaredTotalWidth: int) (declaredParamCount: int) : TypeResult<TypedExpr> = typed {
    let { ApplyOperands.Arrays = arrays; ApplyOperands.Identities = identities
          ApplyOperands.ArrayTypes = arrayTypes; ApplyOperands.SharedIndexTypes = sharedIndexTypes
          ApplyOperands.LambdaInfo = lambdaInfo; ApplyOperands.Loop = tLoop; ApplyOperands.Kernel = tKernel
          ApplyOperands.IsReynolds = isReynolds; ApplyOperands.IsReynoldsAntisym = isReynoldsAntisym } = applyOps
    let commGroups = lambdaInfo.CommGroups
    // Declared `where anticomm(...)` positions. Same axis grouping and the
    // same iteration license as comm (the exchange is licensed either way --
    // only the SIGN and the diagonal differ), so `iterGroups` is what every
    // grouping consumer sees. `antisymStorageGroups` is the narrower list that
    // decides the licensed simplex is the STRICT one (AntisymIdx, no
    // diagonal): under `reynolds` the wrapper owns the output symmetry, so a
    // declared clause there degrades to an iteration license exactly as `comm`
    // does on a reynolds-wrapped kernel (index-types/050, symmetry/019).
    let iterGroups = commGroups @ lambdaInfo.AntisymGroups
    let antisymStorageGroups = if isReynolds then [] else lambdaInfo.AntisymGroups

    // ---- Stage 3: symmetry deduction (early tier), at the ONE seam every
    // apply arm funnels through. Deduce the kernel's adjacent-pair swap
    // parity; an eta-expanded named-function wrapper (body = f(p0..pn-1) in
    // order) defers to the function's recorded summary. Under reynolds a
    // `comm` clause is an ITERATION LICENSE over the signed permutation sum,
    // not a claim about the bare kernel -- validation and suggestions both
    // stand down (isReynolds).
    let (stage3Names, stage3Pairs) =
        if isReynolds || lambdaInfo.Params.Length < 2 then ([], [])
        else
            let etaSummary =
                match lambdaInfo.Body.Kind with
                | TExprApp ({ Kind = TExprVar (_, fnId, _) }, args)
                        when args.Length = lambdaInfo.Params.Length
                             && List.forall2 (fun (arg: TypedExpr) (p: TypedParam) ->
                                    match arg.Kind with
                                    | TExprVar (_, aid, _) -> aid = p.VarId
                                    | _ -> false) args lambdaInfo.Params ->
                    (match env.Shared.FuncDeducedPairs.TryGetValue fnId with
                     | true, (names, ps) when ps.Length = lambdaInfo.Params.Length - 1 ->
                         Some (names, ps)
                     | _ ->
                         // Fixed-arity wrapper over a PACK-summarized kernel
                         // (`lambda(x, y) -> comoment(x, y)`): invariance at
                         // every arity specializes to full pairwise symmetry
                         // at this one. Suggestion names the LAMBDA's own
                         // params -- that is where this spelling pins.
                         (match env.Shared.PackDeducedComm.TryGetValue fnId with
                          | true, (_, Blade.Deduce.PInv) ->
                              Some (lambdaInfo.Params |> List.map (_.Name),
                                    List.replicate (lambdaInfo.Params.Length - 1) Blade.Deduce.PInv)
                          | _ -> None))
                | _ -> None
            match etaSummary with
            | Some (names, ps) -> (names, ps)
            | None ->
                // Same sign-linearity resolver as checkFunctionDecl: a lambda
                // kernel calling an already-summarized helper (`lambda(x, y) ->
                // mymean(x - y)`) gets the callee's per-parameter sign law.
                let signResolver (calleeId: IRId) =
                    match env.Shared.FuncSignParities.TryGetValue calleeId with
                    | true, ps -> Some ps
                    | _ -> None
                (lambdaInfo.Params |> List.map (_.Name),
                 Blade.Deduce.deduceAdjacentPairs (witnessInlineFn env) signResolver lambdaInfo.Params lambdaInfo.Body)
    // RECORDING ONLY (channel (f)): the kernel's proved adjacent-pair
    // parities, so the editor can distinguish "you declared this" from "the
    // checker proved it". Deliberately BROADER than the confirm-and-pin
    // suggestion below, which additionally requires the same array in both
    // positions -- that extra condition is about the STORAGE decision, while
    // provenance is worth surfacing whether or not compaction is on the table.
    // Synthesized `__`-prefixed wrapper params are filtered for the same reason
    // the suggestion filters them: they are not names a user can see.
    if List.isEmpty iterGroups then
        List.indexed stage3Pairs
        |> List.iter (fun (i, par) ->
            if (par = Blade.Deduce.PInv || par = Blade.Deduce.PNeg)
               && i + 1 < stage3Names.Length
               && not (stage3Names[i].StartsWith "__")
               && not (stage3Names[i + 1].StartsWith "__") then
                Blade.TypeEnv.DeducedFacts.add
                    (Blade.TypeEnv.DeducedPairSym
                        ("<kernel>", stage3Names[i], stage3Names[i + 1], i,
                         par = Blade.Deduce.PNeg))
                    (if tKernel.Span = noSpan then tLoop.Span else tKernel.Span))

    // IDE: record this kernel's deduction snapshot, span-keyed (`ide check
    // --json` kernels[]). Unconditional -- declared and reynolds kernels
    // record too (parities are empty under reynolds by construction). Skip
    // synthesized eta-wrappers over named functions (`__k...`/`__of...`
    // params): the named function's own binding entry covers those with
    // names a user can actually write.
    let kParams = lambdaInfo.Params |> List.map (_.Name)
    if not (kParams |> List.exists (fun n -> n.StartsWith "__")) then
        let renderGroups kw (groups: int list list) =
            groups |> List.choose (fun g ->
                let names = g |> List.choose (fun i ->
                    if i >= 0 && i < kParams.Length then Some (kParams[i]) else None)
                if List.isEmpty names then None
                else Some ($"""{kw}({(String.concat ", " names)})"""))
        IdeDeductions.addKernel {
            KSpan = (if tKernel.Span = noSpan then tLoop.Span else tKernel.Span)
            KParams = kParams
            KParities = stage3Pairs
            KDeclared = renderGroups "comm" lambdaInfo.CommGroups
                        @ renderGroups "anticomm" lambdaInfo.AntisymGroups
            KRanks = lambdaInfo.Params |> List.map (fun p ->
                let rank =
                    match env.Shared.Subst.Resolve p.Type with
                    | ArrayElem arr -> arr.IndexTypes.Length
                    | _ -> 0
                (p.Name, rank)) }
    // Declared comm + provably antisymmetric body = the silent-corruption
    // case: triangular storage would drop the sign flips. Hard error;
    // PBottom stays trusted (status quo escape hatch). The mirror case --
    // declared anticomm + provably COMMUTATIVE body -- is the same error with
    // the signs exchanged: strict-simplex storage would drop the diagonal and
    // return the negation for half the reads. (Both stand down under
    // reynolds, where stage3Pairs is empty by construction.)
    // The Hermitian third of the family (needsComplexPair rows below): a
    // CONJUGATING body (deduced PConj, f(y,x) = conj(f(x,y))) contradicts
    // comm AND anticomm -- the identity mirror returns mirrored cells
    // un-conjugated, the sign mirror returns them negated -- but ONLY over
    // complex elements: conj is the identity on reals, where the same body
    // is genuinely invariant. Kernel param types are still unresolved
    // inference vars at this seam (unification with the operands comes
    // later), so the OPERAND ARRAYS' element types are the judges; an
    // unresolved element stays trusted, the same shape as PBottom's escape hatch.
    let pairElemIsComplex (i: int) =
        let rec complexElem (t: IRType) =
            match IR.stripUnits (env.Shared.Subst.Resolve t) with
            | IRTScalar (ETComplex64 | ETComplex128) -> true
            | ArrayElem arr -> complexElem arr.ElemType
            | _ -> false
        if lambdaInfo.Params.Length = arrayTypes.Length then
            // One param per operand: the pair's own operands decide.
            [i; i + 1] |> List.exists (fun k ->
                k >= 0 && k < arrayTypes.Length && complexElem (arrayTypes[k].ElemType))
        else
            // Rows and params are not 1:1 (virtual expansion, index-param
            // co-iteration, defaults): any complex operand keeps the refusal armed.
            arrayTypes |> List.exists (fun at -> complexElem at.ElemType)
    // WITNESSED LAW FAILURE, every claimed pair at every arity (kernelClaimCheck,
    // above the stage chain). Here every parameter is sampled as a SCALAR: the
    // kernel's input ranks are known only at buildApplyKernelGrid, which runs
    // the check again with rows sampled as rows and records the verdicts.
    let kernelSpan = if tKernel.Span = noSpan then tLoop.Span else tKernel.Span
    let commWitnessError () =
        kernelClaimCheck env "<kernel>" lambdaInfo.Params lambdaInfo.Body arrayTypes stage3Pairs commGroups lambdaInfo.AntisymGroups
            isReynolds kernelSpan (fun _ -> Blade.Deduce.SampleScalar) false
    let contradictsIn (groups: int list list) (wanted: Blade.Deduce.Parity)
                      (needsComplexPair: bool) (mk: string -> string -> TypeError) =
        if List.isEmpty stage3Pairs || List.isEmpty groups then None
        else
            List.indexed stage3Pairs
            |> List.tryPick (fun (i, par) ->
                if par = wanted
                   && (not needsComplexPair || pairElemIsComplex i)
                   && groups |> List.exists (fun g ->
                          List.contains i g && List.contains (i + 1) g) then
                    Some (mk (stage3Names[i]) (stage3Names[i + 1]))
                else None)
    let stage3Err =
        [ commGroups, Blade.Deduce.PNeg, false, (fun a b -> CommContradictsBody (a, b))
          lambdaInfo.AntisymGroups, Blade.Deduce.PInv, false, (fun a b -> AntisymmContradictsBody (a, b))
          commGroups, Blade.Deduce.PConj, true, (fun a b -> CommContradictsConjBody (a, b))
          lambdaInfo.AntisymGroups, Blade.Deduce.PConj, true, (fun a b -> AntisymmContradictsConjBody (a, b)) ]
        |> List.tryPick (fun (g, wanted, needsComplexPair, mk) ->
               contradictsIn g wanted needsComplexPair mk)
        // WITNESSED ASYMMETRY (see Deduce.checkSwapLaw): a declared
        // comm pair whose body the parity tables leave at PBottom may still
        // be DISPROVABLE by a concrete counterexample -- `x / y`, a lone `x`,
        // `x - 2.0 * y`. Same refusal, same stand-down under reynolds (where
        // comm is an iteration license, not a claim about the bare kernel).
        |> Option.orElseWith (fun () -> commWitnessError ())
    do! requireNone stage3Err
    // Confirm-and-pin suggestion: kernel provably commutative (or provably
    // ANTI-commutative) in an adjacent pair, nothing declared for that pair,
    // and the SAME array occupies both positions (H  intersect  Stab would license
    // compaction). Output stays DENSE until the user pins -- the suggestion is
    // the compiler proposing, never deciding. PInv proposes the inclusive
    // triangle (`comm`), PNeg the strict one (`anticomm`, zero diagonal).
    //
    // OUTER PRODUCTS ONLY. The suggestion's whole content is "your output is a
    // square with a redundant half; pin the symmetry and store the triangle",
    // and that presupposes the two operand slots span two SEPARATE axes. A
    // ZIPPED apply co-iterates: `zip(A, A) <@> lambda(x, y) -> x * y` walks ONE
    // axis feeding both slots, so the output is rank-1 and there is no triangle
    // in existence to compact (pinning `where comm` on it changes nothing --
    // sql-reduce/017). `sharedIndexTypes` is non-empty exactly for the zipped
    // arms (both inferMethodFor zip shapes via zipSharedRecords, and
    // inferObjectFor's `hasZip` split); every outer-product former passes `[]`,
    // so this gate cannot reach a real square. Note `A * A` desugars to a zip
    // too, and is likewise co-iteration, not a suppressed true positive.
    let isCoIterApply = not (List.isEmpty sharedIndexTypes)
    // FOLD LEAVES STORE NOTHING. An apply that is the direct operand of a
    // `reduce` (see `FoldOperandApplies`) has no output storage to compact, and
    // pinning `where comm` there would store one for the fold to read (decision
    // L11) -- the suggestion would be false ("DENSE today") and a loss.
    let isFoldLeaf = FoldOperandApplies.contains tLoop.Span || FoldOperandApplies.contains tKernel.Span
    // TEXT OPERANDS GET NO ADVICE (G502): stage 3 read `x + y` while the parameters' types were still open, as a
    // sum; over Strings it joins, in order, and a pinned `comm` would read half the table back wrong.
    let textOperand =
        let rec isText (t: IRType) =
            match IR.stripUnits (env.Shared.Subst.Resolve t) with
            | IRTScalar ETString -> true
            | ArrayElem arr -> isText arr.ElemType
            | _ -> false
        arrayTypes |> List.exists (fun at -> isText at.ElemType)
    if List.isEmpty iterGroups && not (List.isEmpty stage3Pairs) && not isCoIterApply && not isFoldLeaf && not textOperand then
        List.indexed stage3Pairs
        |> List.iter (fun (i, par) ->
            if (par = Blade.Deduce.PInv || par = Blade.Deduce.PNeg)
               && i + 1 < identities.Length
               && sameIdentity (identities[i]) (identities[i + 1])
               // Synthesized wrapper params (`__of13_0`, `__k13_0`) are not
               // names a user can write in a pin -- suppress; the pack-level
               // suggestion at the deferred-former seam names the REAL pack
               // param for exactly these kernels (and under --strict-pins an
               // unactionable suggestion would be an unfixable build break).
               && not (stage3Names[i].StartsWith "__")
               && not (stage3Names[i + 1].StartsWith "__") then
                let (n1, n2) = (stage3Names[i], stage3Names[i + 1])
                let msg =
                    if par = Blade.Deduce.PInv then
                        $"kernel deduces commutative in ({n1}, {n2}) and both positions receive the same array: output storage is DENSE today. Pin `where comm({n1}, {n2})` on the kernel to opt into compact symmetric (triangular) storage."
                    else
                        $"kernel deduces ANTIcommutative in ({n1}, {n2}) (f({n2}, {n1}) = -f({n1}, {n2})) and both positions receive the same array: output storage is DENSE today. Pin `where anticomm({n1}, {n2})` on the kernel to opt into compact anticommutative (strict-triangular, zero-diagonal) storage."
                // Synthesized kernels (eta wrappers, sections) carry noSpan;
                // fall back to the former expression's source span so the
                // ghost annotation lands on `object_for(f)` / `method_for(..)`.
                // Hoisted above the warning so BOTH channels carry one span.
                let span = if tKernel.Span = noSpan then tLoop.Span else tKernel.Span
                emitWarning env "BL4010" span msg
                PinSuggestions.add msg span)

    // THE REYNOLDS ADVICE (design-finding note 9, ruled 2026-12-19: "keep and
    // advise"). A clause-free `reynolds(g)` packs nothing -- its storage needs
    // the written licence, as a deduced `comm` needs its pin -- so where the
    // SAME array occupies adjacent positions (a run the licence would store
    // as a triangle) it draws the advice a plain kernel draws, naming the
    // clause for the run. The symmetric output stays packed under any stage,
    // so its advice is emitted here; the antisymmetric one is held back
    // (SharedTables.ReynoldsAntiAdvice, keyed by the wrapped kernel, where the
    // clause goes) and dropped if a stage, another map or a choice reads any map of
    // that kernel (noteStagedReynolds): a packed map admits only a sign-odd one
    // (BL4015). Same
    // stand-downs as the plain advice: zipped co-iteration, fold leaves, text
    // operands, synthesized parameter names.
    arrays |> List.iter (noteStagedReynolds env)
    if isReynolds && List.isEmpty iterGroups && not isCoIterApply && not isFoldLeaf && not textOperand
       && lambdaInfo.Params.Length >= 2 && lambdaInfo.Params.Length = identities.Length then
        let names = lambdaInfo.Params |> List.map _.Name
        // maximal runs of adjacent positions receiving the same array
        let runs =
            let rec go (start: int) (i: int) (acc: (int * int) list) =
                if i >= identities.Length then List.rev ((start, i - 1) :: acc)
                elif sameIdentity (identities[i - 1]) (identities[i]) then go start (i + 1) acc
                else go i (i + 1) ((start, i - 1) :: acc)
            go 0 1 []
            |> List.filter (fun (a, b) -> b > a)
        let span = if tKernel.Span = noSpan then tLoop.Span else tKernel.Span
        runs |> List.iter (fun (a, b) ->
            let run = names[a .. b]
            if not (run |> List.exists (fun n -> n.StartsWith "__")) then
                let clauseArgs = String.concat ", " run
                if isReynoldsAntisym then
                    let msg =
                        $"reynolds(g, Antisymmetric) over the same array in positions ({clauseArgs}): output storage is DENSE today. Pin `where anticomm({clauseArgs})` on the wrapped kernel to opt into compact antisymmetric (strict-triangular, zero-diagonal) storage; on a reynolds kernel the clause is a packing licence, not a claim about the kernel (formalism 5.3)."
                    // keyed by the WRAPPED KERNEL: the clause goes on it, so a
                    // stage over any map of it decides
                    let key = lambdaInfo.Body.Span
                    let held = match env.Shared.ReynoldsAntiAdvice.TryGetValue key with | true, l -> l | _ -> []
                    if not (held |> List.exists (fun (m, _) -> m = msg)) then
                        env.Shared.ReynoldsAntiAdvice[key] <- held @ [ (msg, span) ]
                else
                    let msg =
                        $"reynolds(g) over the same array in positions ({clauseArgs}): output storage is DENSE today. Pin `where comm({clauseArgs})` on the wrapped kernel to opt into compact symmetric (triangular) storage; on a reynolds kernel the clause is a packing licence, not a claim about the kernel (formalism 5.3)."
                    emitWarning env "BL4010" span msg
                    PinSuggestions.add msg span)

    // The BL4010 suggestion's MIRROR: the user already wrote the clause, and it
    // licenses nothing.
    //
    // Compaction -- triangular storage AND triangular iteration -- keys on an
    // IDENTITY GROUP: the SAME array occupying the commuting operand slots
    // (docs/formalism.md 11.2/12.4; `rawAxisGroups.mergesWith.acrossArray`
    // requires `sameArrayIdentity`, and shared_units_insufficient refutes the
    // weaker shared-index-space rule). A VIRTUAL `range<...>` operand never
    // materializes, so `mkVirtualArrayArrow` forces `Identity = None` and the
    // formers hand each one a fresh `AIDLiteral` -- no two range operands can
    // ever be the same array. The comm group therefore merges no axes and is
    // dropped on the floor: the emitted C++ is BYTE-IDENTICAL to the same
    // kernel with no `where` clause at all (dense `Array<T, r>`, full
    // rectangular bounds). The user asked for a storage and iteration change
    // and silently got neither -- which is the bug this warning closes.
    //
    // WARNING, not an error, and deliberately NARROWER than "comm without an
    // identity group":
    //   * Nothing is disproved (BL4013's job) and nothing unsound is licensed
    //     (BL4016's job). The program is correct, just not the one asked for --
    //     the same shape as the dropped-`omp`-clause note below, which is also
    //     a warning.
    //   * symmetry/004 and /014 are the same inertness over two distinct REAL
    //     arrays and stay silent on purpose: a real array CAN be its own
    //     identity partner at a different call site (symmetry/003 is that call
    //     site), so the clause on the kernel is not dead, merely unused here.
    //     A range operand is incapable of it at EVERY call site. "Provably
    //     inert, always" is what earns a diagnostic; "inert at this call site"
    //     does not.
    //
    // Stands down under `reynolds` (the wrapper manufactures the symmetry and a
    // clause there is an iteration licence, not a storage claim) and on a
    // co-iterated apply (one axis feeds both slots -- no square exists to
    // compact, sql-reduce/017). The `Params.Length = identities.Length` gate
    // keeps this to the one-param-per-operand outer product, where a group's
    // parameter indices ARE operand indices: a multi-rank operand
    // (`range<SymIdx<2, N>>` -- the very fix suggested below) spends two
    // parameters on one array, and its `comm(i, j)` is redundant, not inert.
    if not isReynolds && not isCoIterApply
        && lambdaInfo.Params.Length = identities.Length then
        let nameOf i =
            if i >= 0 && i < lambdaInfo.Params.Length then lambdaInfo.Params[i].Name
            else $"#{i}"
        let inertGroup (g: int list) =
            let slots = g |> List.filter (fun k -> k >= 0 && k < identities.Length)
            if slots.Length < 2 then None
            elif slots |> List.exists (fun k ->
                     slots |> List.exists (fun q ->
                         q <> k && sameIdentity (identities[k]) (identities[q]))) then None
            elif slots |> List.exists (fun k ->
                     k < arrayTypes.Length && arrayTypes[k].IsVirtual) then Some slots
            else None
        let report (kw: string) (idxTy: string) (pool: string) (g: int list) =
            match inertGroup g with
            | None -> ()
            | Some slots ->
                let names = slots |> List.map nameOf |> String.concat ", "
                let span = if tKernel.Span = noSpan then tLoop.Span else tKernel.Span
                emitWarning env "BL4017" span (sprintf
                    "`where %s(%s)` licenses nothing on this apply and is DROPPED: compact storage and triangular iteration key on an IDENTITY GROUP -- the same array occupying the commuting slots -- and a virtual `range<...>` operand never materializes, so there is no identity to key on. Storage stays dense and iteration stays rectangular; the emitted C++ is identical to this kernel with no `where` clause. Declare the symmetry in the INDEX TYPE instead: `method_for(range<%s<%d, N>>) <@> lambda(%s) -> ...` allocates the %s and visits only canonical cells."
                    kw names idxTy slots.Length names pool)
        commGroups |> List.iter (report "comm" "SymIdx" "triangular pool")
        lambdaInfo.AntisymGroups
        |> List.iter (report "anticomm" "AntisymIdx" "strict-triangular pool (no stored diagonal)")

    // NON-ADJACENT REPEAT: the same array in two commuting slots that are not
    // neighbours (`method_for(A, B, A) <@> lambda(x, y, z) where comm(x, z)`).
    // Identity groups are runs of NEIGHBOURING identical arguments
    // (docs/formalism.md 8.3), so this pair licenses nothing and the result
    // is stored dense in operand order -- correct, and exactly what the
    // reader's `K(i, j, k)` means. The by-name quotient would be the optimal
    // count (proof link aba-orbit-count, `aba_orbit_count_forced`: n*C(n+1,2) cells
    // against n^3) and the user can have it by making the repeats adjacent;
    // until 2026-10-12 the compiler took it silently and typed the result in
    // the regrouped axis order, so source-order subscripts read the wrong
    // cells. ADVISORY (BL4010, the storage-suggestion channel; not a pin
    // suggestion, so `--strict-pins` leaves it alone): the program is right,
    // a faster spelling exists, and restructuring the user's operand list is
    // the user's call (plan-fastest-way-principles P3: advise, never rewrite).
    if not isReynolds && not isCoIterApply
        && lambdaInfo.Params.Length = identities.Length then
        let nameOf i =
            if i >= 0 && i < lambdaInfo.Params.Length then lambdaInfo.Params[i].Name
            else $"#{i}"
        let operandName i =
            if i < 0 || i >= identities.Length then $"#{i + 1}"
            else
                match identities[i] with
                | AIDVariable n -> n
                | AIDAlias (_, n) -> n
                | AIDParameter (n, _) -> n
                | _ -> $"operand {i + 1}"
        let real k = k >= 0 && k < identities.Length
                     && not (k < arrayTypes.Length && arrayTypes[k].IsVirtual)
        // p and q (p < q) merge iff every step p..q-1 is an adjacent pair of
        // identical operands inside the same comm group -- the chain
        // rawAxisGroups.mergesWith.acrossArray builds.
        let inSameGroup (g: int list) a b = List.contains a g && List.contains b g
        let chained (g: int list) p q =
            [ p .. q - 1 ] |> List.forall (fun i ->
                inSameGroup g i (i + 1) && real i && real (i + 1)
                && sameIdentity (identities[i]) (identities[i + 1]))
        let splitPair (g: int list) =
            let slots = g |> List.filter real |> List.distinct |> List.sort
            slots |> List.tryPick (fun p ->
                slots |> List.tryPick (fun q ->
                    if p < q && sameIdentity (identities[p]) (identities[q]) && not (chained g p q)
                    then Some (p, q) else None))
        match commGroups |> List.tryPick splitPair with
        | None -> ()
        | Some (p, q) ->
            let span = if tKernel.Span = noSpan then tLoop.Span else tKernel.Span
            let operands = [ 0 .. identities.Length - 1 ] |> List.map operandName
            let shown = operands |> String.concat ", "
            // The suggested order: move operand q to right after operand p;
            // the kernel's parameters follow the same move.
            let moved (xs: string list) =
                let x = xs[q]
                let without = xs |> List.indexed |> List.filter (fun (i, _) -> i <> q) |> List.map snd
                let before, after = List.splitAt (p + 1) without
                before @ [ x ] @ after
            let reordered = moved operands |> String.concat ", "
            let paramIdx = [ 0 .. lambdaInfo.Params.Length - 1 ]
            let reparams = moved (paramIdx |> List.map nameOf) |> String.concat ", "
            // The clause as it reads after the move: the group's members in
            // the moved parameter order.
            let group = commGroups |> List.find (fun g -> inSameGroup g p q)
            let reclause =
                moved (paramIdx |> List.map string)
                |> List.map int
                |> List.filter (fun i -> List.contains i group)
                |> List.map nameOf |> String.concat ", "
            emitWarning env "BL4010" span (sprintf
                "`where comm` pairs `%s` with `%s` (operands %d and %d, both `%s`), but a commuting pair compacts only when its two slots are ADJACENT -- in the operand list and in the parameter list (formalism 8.3: identity groups are runs of neighbouring identical operands) -- so `method_for(%s)` is stored dense in operand order. The compact form stores one cell per orbit (n*C(n+1, 2) cells instead of n^3 for three rank-1 operands): put the pair side by side -- `method_for(%s) <@> lambda(%s) where comm(%s)` -- and read the result in that order."
                (nameOf p) (nameOf q) (p + 1) (q + 1) (operandName p) shown reordered reparams reclause)

    // Dropped-parallel-clause guard. This is the apply seam -- the ONE place a
    // loop and a kernel meet -- so it is where "the kernel declared `omp(...)`"
    // and "the lambda reaching the loop carries it" can be compared at all.
    //
    // A named function used in kernel position is eta-expanded into a wrapper
    // lambda built with NO where-clause, so its `Parallel` starts empty and the
    // callee's clause has to be surfaced explicitly (etaExpandFunctionKernel /
    // the deferred-former eta). When that surfacing is missing the clause
    // vanishes with no other trace: `Parallel = []` becomes IsOmpParallel =
    // false, the nest is emitted serial, and the generated C++ is identical to
    // a program that never asked. That was a real, long-lived silent bug. This
    // is its regression guard -- it should never fire, and firing means some
    // apply path grew a wrapper that forgets the clause again.
    if List.isEmpty lambdaInfo.Parallel then
        match lambdaInfo.Body.Kind with
        | TExprApp ({ Kind = TExprVar (fname, fnId, _) }, args)
                when args.Length = lambdaInfo.Params.Length
                     && List.forall2 (fun (arg: TypedExpr) (p: TypedParam) ->
                            match arg.Kind with
                            | TExprVar (_, aid, _) -> aid = p.VarId
                            | _ -> false) args lambdaInfo.Params ->
            match env.Shared.FuncParallel.TryGetValue fnId with
            | true, (_, strategies) when not (List.isEmpty strategies) ->
                // Two different situations share this shape, and only one of
                // them is a compiler bug. A SYNTHESIZED eta wrapper's params
                // are all `__`-prefixed (`__k<uid>_<i>` / `__of<uid>_<i>`);
                // reaching here means a surfacing site forgot the clause. A
                // wrapper the USER wrote (`lambda(x, y) -> cov(x, y)`) has
                // ordinary names, and its empty `Parallel` is just an
                // unwritten clause -- blaming the compiler for that sends the
                // reader to a bug report instead of to their own where-clause.
                let synthesized =
                    lambdaInfo.Params |> List.forall (fun p -> p.Name.StartsWith "__")
                let span = if tKernel.Span = noSpan then tLoop.Span else tKernel.Span
                if synthesized then
                    // BL9001 -- it says "this is a compiler bug" in so many
                    // words, so it renders under the internal-compiler-error code.
                    emitWarning env "BL9001" span
                        ($"internal: `where` parallel clause on '{fname}' was dropped by kernel-position eta-expansion -- the loop nest will be emitted serial. This is a compiler bug, not a source error; please report it.")
                else
                    // BL4001 -- a source-level fact, same class as the other
                    // "this clause licenses nothing here" warnings. The clause
                    // on '%s' licenses a nest built around '%s' ITSELF; this
                    // nest is built around the LAMBDA, which declared none.
                    emitWarning env "BL4001" span
                        ($"the `where` parallel clause on '{fname}' does not carry through a hand-written wrapper lambda: this nest's kernel is the lambda, and it declares none, so the nest is emitted SERIAL. Write the clause on the lambda (`lambda(..) where omp(..) -> {fname}(..)`), or drop the wrapper and use '{fname}' as the kernel directly.")
            | _ -> ()
        | _ -> ()

    let! applied = buildApplyKernelShape env
                       { ApplyOperands.Arrays = arrays; ApplyOperands.Identities = identities
                         ApplyOperands.ArrayTypes = arrayTypes; ApplyOperands.SharedIndexTypes = sharedIndexTypes
                         ApplyOperands.LambdaInfo = lambdaInfo; ApplyOperands.Loop = tLoop; ApplyOperands.Kernel = tKernel
                         ApplyOperands.IsReynolds = isReynolds; ApplyOperands.IsReynoldsAntisym = isReynoldsAntisym }
                       { ApplyGroups.IterGroups = iterGroups; ApplyGroups.AntisymStorageGroups = antisymStorageGroups; ApplyGroups.Stage3Pairs = stage3Pairs; Stage3Names = stage3Names }
                       sDimsPerArray declaredTotalWidth declaredParamCount
    return applied
}

and buildApplyKernelShape (env: TypeEnv) (applyOps: ApplyOperands) (applyGroups: ApplyGroups) (sDimsPerArray: int list) (declaredTotalWidth: int) (declaredParamCount: int) : TypeResult<TypedExpr> = typed {
    let { ApplyOperands.Arrays = arrays; ApplyOperands.Identities = identities
          ApplyOperands.ArrayTypes = arrayTypes; ApplyOperands.SharedIndexTypes = sharedIndexTypes
          ApplyOperands.LambdaInfo = lambdaInfo; ApplyOperands.Loop = tLoop; ApplyOperands.Kernel = tKernel
          ApplyOperands.IsReynolds = isReynolds; ApplyOperands.IsReynoldsAntisym = isReynoldsAntisym } = applyOps
    // Co-iteration INDEX-PARAM form: a co-iterated kernel may declare
    // N + R parameters -- one value per co-iterated array plus the R shared
    // iteration indices -- e.g. `for (uq, ph) in range<Y, X> <@>
    // lambda(zu, zp, i, j) -> ...`. The indices ride as a TRAILING synthetic
    // range<...> operand over the shared records: expandedRows then expands
    // it to one tagged Nat<...> param per slot (unifying + tag-checking the
    // index params exactly like an explicit range<> source), and the loop
    // builder's VirtualRange elements bind them to the loop indices. The
    // virtual operand is appended LAST so the value params keep their
    // positions. Values-only kernels (arity N) are untouched, as is every
    // non-co-iteration apply.
    let (arrays, identities, arrayTypes, sDimsPerArray) =
        let idxParamCount = sharedIndexTypes |> List.sumBy (_.Rank)
        let alreadyVirtual = arrayTypes |> List.exists (_.IsVirtual)
        if not sharedIndexTypes.IsEmpty
           && idxParamCount > 0
           && not alreadyVirtual
           && lambdaInfo.Params.Length = arrays.Length + idxParamCount then
            let elemT =
                match List.tryLast sharedIndexTypes with
                | Some i -> elemTypeForIterationIndex env i
                | None -> IRTScalar ETInt64
            let vExpr = mkTyped (TExprRange sharedIndexTypes) (mkVirtualArrayArrow sharedIndexTypes elemT)
            let vAt =
                match vExpr.Type with
                | ArrayElem at -> at
                | _ -> { ElemType = elemT; IndexTypes = sharedIndexTypes; IsVirtual = true; Identity = None }
            (arrays @ [vExpr],
             identities @ [AIDLiteral (env.Shared.Builder.FreshId())],
             arrayTypes @ [vAt],
             sDimsPerArray @ [idxParamCount])
        else (arrays, identities, arrayTypes, sDimsPerArray)

    // Resolve param types through Subst before reading rank. A kernel
    // param may have started as IRTInfer at lambda
    // creation but been refined during the kernel body's typecheck (e.g.,
    // reduce's kernel-arg deduction synthesizes a rank-1 IRTArray binding).
    // If we read p.Type directly here, we'd see the stale IRTInfer and
    // compute kRank = 0, which makes perRowType think the kernel takes a
    // scalar -- leading to a shape mismatch when we later unify against
    // the real rank-N source per-row type.
    //
    // When the param's resolved type is
    // STILL IRTInfer after body typechecking -- i.e., the body didn't
    // structurally constrain the param's shape (e.g. `lambda(g) -> g(0)`,
    // where g(0) is ambiguous between array indexing and function
    // application) -- fall back to the array-side rank: the kernel sees
    // a slice of rank (array rank - iterated S-dimensions). For a
    // typical `method_for(arr)` with one iterated outer dim, kRank
    // becomes (arrTy.rank - 1). This recovers the array shape
    // information that the body alone couldn't supply, and lets the
    // subsequent perRowType unification pin the param to the correct
    // Array<T, N> type rather than collapsing to the scalar element.
    let resolvedParamTypes =
        lambdaInfo.Params |> List.map (fun p -> env.Shared.Subst.Resolve p.Type)
    // Param rank: if the param's resolved type is an array, read its
    // rank directly. If the param is still IRTInfer -- meaning the body
    // didn't structurally constrain the param's shape (e.g.
    // `lambda(g) -> g(0)`, where the application is ambiguous between
    // array indexing and function application) -- fall back to the
    // array-side rank.
    //
    // The array-side rank isn't naively `(array rank - iterated
    // S-dimensions)`. For ragged-inner-dim arrays (group_by results,
    // ragged literals, depidx-inner shapes), `computeSDimsPerArray`
    // counts every SDimension equally -- the inner ragged dim included.
    // But codegen's ragged-peel pass treats those inner dims as
    // KERNEL-SIDE (peeled into a per-row binding), not iterated. To
    // match codegen semantics here, we adjust: every index with a
    // ragged-family tag contributes to the kernel's rank, not to the
    // iterated count. The result is the kernel's effective rank as
    // codegen actually sees it.
    let isRaggedInnerKind (k: IxKind) : bool =
        isRaggedRowKind k || k = IxKErrorRaggedNoPrior
    // Does the kernel body use parameter `pname` AS AN ARRAY (indexed, applied,
    // or passed to reduce/extents/rank/arity)? Distinguishes a CONSUMING
    // kernel (`lambda(g) -> reduce(g, ...)`, param is a sub-array along a
    // ragged inner dim) from an ELEMENTWISE kernel (`lambda(e) -> e * 2.0`,
    // param is a scalar). Can't rely on the param's resolved scalar type: mixed
    // int/float arithmetic legitimately leaves an untyped scalar param
    // flexible (`i * 2.0` stays Int64, promoted, not unifiable to Float64).
    // The structural use is the reliable signal.
    let paramUsedAsArray (pname: string) (body: TypedExpr) : bool =
        let isParamVar (e: TypedExpr) =
            match e.Kind with TExprVar (n, _, _) -> n = pname | _ -> false
        let rec walk (e: TypedExpr) : bool =
            let here =
                match e.Kind with
                | TExprIndex (arr, _, _) when isParamVar arr -> true
                | TExprApp (f, _) when isParamVar f -> true            // g(0) as application
                | TExprReduce (arr, _, _) when isParamVar arr -> true
                | TExprProdSum args when List.exists isParamVar args -> true
                | TExprExtents arr when isParamVar arr -> true
                | TExprRank arr when isParamVar arr -> true
                | TExprArity n when n = pname -> true
                | _ -> false
            here || childrenAny e
        and childrenAny (e: TypedExpr) : bool =
            match e.Kind with
            | TExprBinOp (_, _, l, r) -> walk l || walk r
            | TExprUnaryOp (_, x) -> walk x
            | TExprApp (f, args) -> walk f || List.exists walk args
            | TExprIndex (a, idxs, _) -> walk a || List.exists walk idxs
            | TExprReduce (a, k, i) ->
                walk a || walk k || (match i with Some e -> walk e | None -> false)
            | TExprProdSum args -> List.exists walk args
            | TExprExtents a | TExprRank a | TExprArrayNegate a
            | TExprArrayConjugate a | TExprUnique a -> walk a
            | TExprMask (a, p) -> walk a || walk p
            | TExprCompound (a, p) | TExprSparse (a, p) -> walk a || walk p
            | TExprSort (a, k) -> walk a || walk k
            | TExprIf (c, t, e2) -> walk c || walk t || walk e2
            | TExprBlock (_, Some fe) -> walk fe
            | TExprSequence es -> List.exists walk es
            | TExprTuple es -> List.exists walk es
            | TExprLet (_, _, v, b) -> walk v || walk b
            | _ -> false
        walk body
    // When the param is passed as an ARGUMENT to a function whose parameter at
    // that position is an array, that callee fixes the rank the kernel
    // consumes: `rowsum(x)` with `rowsum : Array<_,1> -> _` means `x` is a
    // rank-1 fiber. Plain application does NOT unify arg types against param
    // types, so such a param stays IRTInfer -- recover the rank from the
    // callee's signature here so the former peels the right number of outer
    // dims and perRowType below pins the param to the concrete fiber.
    let rankOfCalleeParam (pty: IRType) : int option =
        // A `Poly<T^k>` pack's base is an arity-k inference VAR (from `T^k`), not
        // a concrete array -- read the rank off its arity constraint. `mean(row: T^1)`
        // is the same: a bare `T^1` param is an arity-1 var, not `Array<..>`.
        let rankOfTy t =
            match env.Shared.Subst.Resolve t with
            | ArrayElem arr -> Some arr.IndexTypes.Length
            | IRTInfer id ->
                match env.Shared.Subst.GetArityConstraint id with
                | Some k when k > 0 -> Some k
                | _ -> None
            | _ -> None
        match env.Shared.Subst.Resolve pty with
        | IRTPoly (baseTy, _) -> rankOfTy baseTy
        | other -> rankOfTy other
    let paramRankFromFuncArg (pname: string) (body: TypedExpr) : int option =
        let isParamVar (e: TypedExpr) =
            match e.Kind with TExprVar (n, _, _) -> n = pname | _ -> false
        let mutable found : int option = None
        let rec walk (e: TypedExpr) =
            (match e.Kind with
             | TExprApp (f, args) ->
                 match env.Shared.Subst.Resolve f.Type with
                 | FuncElem (paramTys, _) ->
                     args |> List.iteri (fun i a ->
                         if found.IsNone && isParamVar a then
                             // Poly packs are variadic: every arg maps to the
                             // single pack param's element rank.
                             let pIdx = if i < paramTys.Length then i else paramTys.Length - 1
                             if pIdx >= 0 then
                                 match rankOfCalleeParam (paramTys[pIdx]) with
                                 | Some r -> found <- Some r
                                 | None -> ())
                 | _ -> ()
             | _ -> ())
            typedExprChildren e |> List.iter walk
        walk body
        found
    let kernelInputRanks =
        resolvedParamTypes |> List.mapi (fun i t0 ->
            // Match through the UNIT wrapper. A `T<day>^1` annotation resolves
            // to `IRTUnitAnnotated(IRTInfer _, day)`, so matching `t0` directly
            // sends every unit-carrying abstract param past the IRTInfer arms
            // to the rank-0 default -- the unit-free twin of the same program
            // took a different path. Units say what a value MEASURES, never
            // whether its shape is known. `ArrayElem` already sees through the
            // wrapper, so it keeps reading the original.
            let t = IR.stripUnits t0
            match t with
            | ArrayElem arr -> arr.IndexTypes.Length
            | IRTInfer _ when
                (let pn = if i < lambdaInfo.Params.Length then lambdaInfo.Params[i].Name else ""
                 (paramRankFromFuncArg pn lambdaInfo.Body).IsSome) ->
                let pn = lambdaInfo.Params[i].Name
                (paramRankFromFuncArg pn lambdaInfo.Body).Value
            | IRTInfer id when i < arrayTypes.Length && i < sDimsPerArray.Length ->
                let arrTy = arrayTypes[i]
                let sDims = sDimsPerArray[i]
                let raggedInnerCount =
                    arrTy.IndexTypes
                    |> List.filter (fun idx -> isRaggedInnerKind idx.IxKind)
                    |> List.length
                // Re-attribute ragged inner dims to the kernel side ONLY when the
                // param is structurally used as an array (consuming kernel). For
                // an elementwise scalar use, the inner dim is NOT consumed and
                // must stay on the iteration/output side -> kernel rank 0, so the
                // ragged/DepIdx inner dim propagates to the output.
                //
                // A WRITTEN rank-1 annotation overrides that body scan. `T^1`,
                // `T<day>^1` and friends leave the param an ARITY-CONSTRAINED
                // inference var rather than a concrete `Array<..>` (see
                // rankOfCalleeParam), so the `ArrayElem` arm above never fires
                // for them and the structural scan below never sees the intent:
                // a body that only forwards the row into a tuple or a call
                // argument (`hanning((trow, srow), ..)`) reads as elementwise
                // and the param silently binds one ELEMENT. The annotation is a
                // declaration of the row, not a hint -- honour it directly.
                let annotatedRank =
                    match env.Shared.Subst.GetArityConstraint id with
                    | Some k when k > 0 -> Some k
                    | _ -> None
                let pname =
                    if i < lambdaInfo.Params.Length then lambdaInfo.Params[i].Name else ""
                if raggedInnerCount > 0 && annotatedRank.IsNone
                   && not (paramUsedAsArray pname lambdaInfo.Body) then
                    0
                else
                    let trueIteratedDims = max 0 (sDims - raggedInnerCount)
                    let structural = max 0 (arrTy.IndexTypes.Length - trueIteratedDims)
                    // ...and over a DENSE operand too. There every axis is an
                    // S-dim, so the structural count above is 0, and a `R^k`
                    // row param whose body only forwards the row into a tuple
                    // (`lambda(row: R^1) -> f((row, tt))`, `lsdft((row, ts),
                    // omegas)` -- a pack argument is not a direct argument,
                    // and plain application does not unify a callee's
                    // parameter into it) was bound one ELEMENT: the apply
                    // then unified the rank-1 claim with Float64 and refused
                    // the program (BL3999). The written rank is the row
                    // depth: honour it when it names a proper fiber of a
                    // scalar-element operand.
                    match annotatedRank with
                    | Some k when structural = 0 && raggedInnerCount = 0
                                  && k < arrTy.IndexTypes.Length
                                  && (match IR.stripUnits (env.Shared.Subst.Resolve arrTy.ElemType) with
                                      | IRTScalar _ -> true
                                      | _ -> false) -> k
                    | _ -> structural
            | _ -> 0)

    // MIXED ROW/ELEMENT ANNOTATIONS over an ALL-ragged operand pack.
    // The peel binds every param off ONE offsets table at one __g, so the
    // params must agree on what a "step" is: all rows, or all elements. A
    // rank-1 annotation on one param and a rank-0 (or absent) annotation on
    // another asks for both at once, which the peel cannot express -- and
    // which would otherwise reach codegen as a silently half-bound kernel.
    //
    // Every operand must be ragged for this to be the right diagnosis. A
    // ragged operand BESIDE a dense one is a different (and still refused)
    // shape whose refusal already lands in codegen, with a message about
    // mixing -- taking it over here would move that pin's stage.
    let allRaggedOperandPack =
        not (List.isEmpty arrayTypes)
        && arrayTypes |> List.forall (fun at ->
            at.IndexTypes |> List.exists (fun idx -> isRaggedInnerKind idx.IxKind))
    let mixedRowElementAnnotations =
        allRaggedOperandPack
        && arrayTypes.Length > 1
        && kernelInputRanks.Length = arrayTypes.Length
        && (kernelInputRanks |> List.exists (fun r -> r > 0))
        && (kernelInputRanks |> List.exists (fun r -> r = 0))

    if mixedRowElementAnnotations then
        return! Error (IndexSpaceErr "co-iterating ragged or grouped arrays needs every kernel parameter to bind the same way: all ROWS (each annotated rank-1 -- `T^1`, `T<unit>^1`, or `Array<T like RaggedIdx<_>>`) or all ELEMENTS (none annotated rank-1). One offsets table drives the shared walk, so a row parameter beside an element parameter has no single step to take. Annotate every parameter, or none.")
    else
    // A claim exchanges its parameters, so they bind values of one rank: a cell
    // and a row have no exchanged call, and the pool the claim licensed held
    // more cells than its type (wrong values, or a crash on annotated ranks).
    do! requireNone
            ([ "comm", lambdaInfo.CommGroups; "anticomm", lambdaInfo.AntisymGroups ]
             |> List.tryPick (fun (clause, groups) ->
                 groups |> List.tryPick (fun g ->
                     match g |> List.filter (fun i -> i < kernelInputRanks.Length && i < lambdaInfo.Params.Length) with
                     | first :: rest ->
                         rest
                         |> List.tryFind (fun i -> kernelInputRanks[i] <> kernelInputRanks[first])
                         |> Option.map (fun i ->
                             // (a named function's wrapper: the function's own parameter names)
                             let nameOf k =
                                 if applyGroups.Stage3Names.Length = lambdaInfo.Params.Length then applyGroups.Stage3Names[k]
                                 else lambdaInfo.Params[k].Name
                             ClaimOverUnlikeRanks (clause, nameOf first, kernelInputRanks[first], nameOf i, kernelInputRanks[i]))
                     | [] -> None)))
    let! applied = buildApplyKernelGrid env
                       { ApplyOperands.Arrays = arrays; ApplyOperands.Identities = identities
                         ApplyOperands.ArrayTypes = arrayTypes; ApplyOperands.SharedIndexTypes = sharedIndexTypes
                         ApplyOperands.LambdaInfo = lambdaInfo; ApplyOperands.Loop = tLoop; ApplyOperands.Kernel = tKernel
                         ApplyOperands.IsReynolds = isReynolds; ApplyOperands.IsReynoldsAntisym = isReynoldsAntisym }
                       applyGroups
                       kernelInputRanks resolvedParamTypes declaredTotalWidth declaredParamCount
    return applied
}

and buildApplyKernelGrid (env: TypeEnv) (applyOps: ApplyOperands) (applyGroups: ApplyGroups) (kernelInputRanks: int list) (resolvedParamTypes: IRType list) (declaredTotalWidth: int) (declaredParamCount: int) : TypeResult<TypedExpr> = typed {
    let { ApplyOperands.Arrays = arrays; ApplyOperands.Identities = identities
          ApplyOperands.ArrayTypes = arrayTypes; ApplyOperands.SharedIndexTypes = sharedIndexTypes
          ApplyOperands.LambdaInfo = lambdaInfo; ApplyOperands.Loop = tLoop; ApplyOperands.Kernel = tKernel
          ApplyOperands.IsReynolds = isReynolds; ApplyOperands.IsReynoldsAntisym = isReynoldsAntisym } = applyOps
    let { ApplyGroups.IterGroups = iterGroups } = applyGroups

    // RELATIVE ACTION (rule `relative-action v1`): two views of one stable
    // array that differ by a negation are ONE storage / iteration group when
    // the kernel's laws are proved exact. Decided HERE, the first stage that
    // knows how much of each operand the kernel consumes, and rebinds
    // `identities` for every grouping decision below and every later stage;
    // `sameIdentity` still answers two arrays.
    let (identities, relativeLayout) =
        relativeActionIdentities env arrays identities arrayTypes sharedIndexTypes lambdaInfo kernelInputRanks isReynolds
            (if tKernel.Span = noSpan then tLoop.Span else tKernel.Span)
    // An ANTISYMMETRIC relative pair is an antisymmetric storage group for
    // every stage below (the strict simplex, AntisymIdx), and the kernel the
    // lanes are handed is marked anticommutative in the two positions at the
    // hand-off to buildApplyKernelBody; the claim check there still reads the
    // clause as DECLARED (`comm`).
    let relativeAntisym = (relativeLayout = Some PairLayout.Antisymmetric)
    let applyGroups =
        if relativeAntisym then { applyGroups with ApplyGroups.AntisymStorageGroups = [ [ 0; 1 ] ] } else applyGroups
    let antisymStorageGroups = applyGroups.AntisymStorageGroups

    // THE LENGTH OF A ROW ONLY THE RUN KNOWS (gaps G562, G670). An axis of
    // computed length has the anonymous unknown for an extent, so a returned row
    // as long as it had a length with no name, and the output could not be
    // allocated (BL7004). While the output's row axes are decided below, each
    // such axis of a row the kernel is handed, and of an array it captures, has
    // an identity (mkAbstractAxisExtent); where one is the output's, the operand
    // or the capture keeps it, and the lanes read the length there
    // (`operandAxisCarrying`).
    let openNames = System.Collections.Generic.Dictionary<struct (int * int), IRExpr>()
    // (`shared`: a minted length an earlier row carries too, `g(m: T^2, k: T^2)`: it
    // is read there, so the later row's own needs a name)
    let nameOpenAxis (shared: IRExpr -> bool) (slot: int) (axis: int) (ix: IRIndexType) : IRIndexType =
        if ix.IxKind = IxKPlain && ix.Rank = 1 && ix.Symmetry = SymNone
           && (match ix.Extent with IRParam ("?", 0, _) -> true | e -> shared e) then
            let key = struct (slot, axis)
            if not (openNames.ContainsKey key) then openNames[key] <- mkAbstractAxisExtent (env.Shared.Builder.FreshId())
            { ix with Extent = openNames[key] }
        else ix
    let declaredArrayTypes = arrayTypes
    // (one array handed over twice has one length: its first position names it)
    let firstPosition (i: int) =
        if i >= identities.Length then i
        else identities |> List.tryFindIndex (fun id -> sameIdentity id identities[i]) |> Option.defaultValue i
    let arrayTypes =
        arrayTypes |> List.mapi (fun i at ->
            let irank = List.tryItem i kernelInputRanks |> Option.defaultValue 0
            if irank <= 0 || at.IsVirtual then at
            else
                let shared (e: IRExpr) =
                    e.IsIRParam && (tryEvalIntIR e).IsNone
                    && declaredArrayTypes |> List.indexed |> List.exists (fun (p, earlier) ->
                        p < i && firstPosition p <> firstPosition i && not earlier.IsVirtual
                        && earlier.IndexTypes |> List.exists (fun ix -> ix.Extent = e))
                { at with IndexTypes = at.IndexTypes |> List.mapi (fun j ix -> if j >= at.IndexTypes.Length - irank then nameOpenAxis shared (firstPosition i) j ix else ix) })
    // The arrays the kernel captures; one a named kernel's own body reads joins
    // them where the output's length is read from it. (A capture's slot is its
    // position, from -1 down.)
    let captures = ResizeArray<TypedVarInfo>(lambdaInfo.Captures)
    let captureSlot (name: string) (vid: IRId) =
        match captures |> Seq.tryFindIndex (fun c -> c.VarId = vid) with
        | Some i -> Some (-1 - i)
        | None ->
            match Map.tryFind name env.OuterScope |> Option.orElse (Map.tryFind name env.Variables) with
            | Some v when v.VarId = vid && not (env.Shared.DeclaredFuncIds.Contains vid) ->
                captures.Add { Name = name; Type = v.Type; Identity = v.Identity; IsMutable = (v.Assign <> ReadOnly); VarId = vid }
                Some (-captures.Count)
            | _ -> None

    let placeholderKey (e: IRExpr) : string option =
        match e with
        | IRParam (n, _, _) when n.StartsWith "__" && n.Contains "_inferred_n" -> Some n
        | IRParam ("?", k, _) when isAbstractAxisExtent e -> Some $"?#{k}"
        | _ -> None
    let isMintedPlaceholder (e: IRExpr) = (placeholderKey e).IsSome
    let placeholderAxes : (string * IRIndexType) list =
        lambdaInfo.Params
        |> List.mapi (fun i p ->
            match IR.stripUnits (env.Shared.Subst.Resolve p.Type) with
            | ArrayElem pArr when i < arrayTypes.Length && i < kernelInputRanks.Length ->
                let irank = kernelInputRanks[i]
                let at = arrayTypes[i]
                if irank > 0 && pArr.IndexTypes.Length = irank && at.IndexTypes.Length >= irank then
                    let fiber = at.IndexTypes |> List.skip (at.IndexTypes.Length - irank)
                    List.zip pArr.IndexTypes fiber
                    |> List.choose (fun (pIx, fIx) ->
                        placeholderKey pIx.Extent |> Option.map (fun key -> (key, fIx)))
                else []
            | _ -> [])
        |> List.concat
    let placeholderFibers : Map<string, IRIndexType> = Map.ofList placeholderAxes
    // the same, of a captured array whose length only the run knows
    let openCapturedAxis (name: string) (vid: IRId) (axis: int) : IRIndexType option =
        captureSlot name vid |> Option.bind (fun slot ->
            let c = captures[-1 - slot]
            // (a generic parameter, `w: T^1`, is an array of a length minted here;
            // the grouped nest reads an unknown length off its first row)
            if declaredArrayTypes |> List.forall (fun at -> at.IndexTypes |> List.forall (fun ix -> ix.IxKind = IxKPlain)) then
                materializeArityVar env (mkTyped (TExprVar (c.Name, c.VarId, c.Identity)) c.Type) "map"
            match IR.stripUnits (env.Shared.Subst.Resolve c.Type) with
            | ArrayElem a when axis < a.IndexTypes.Length && a.IndexTypes |> List.forall (fun ix -> ix.Rank = 1) ->
                // (one length shared with a row or another capture, as two parameters of one variable are typed)
                let shared (e: IRExpr) =
                    let carries (t: IRType) = match IR.stripUnits (env.Shared.Subst.Resolve t) with ArrayElem a -> a.IndexTypes |> List.exists (fun ix -> ix.Extent = e) | _ -> false
                    e.IsIRParam && (tryEvalIntIR e).IsNone
                    && (declaredArrayTypes |> List.exists (fun at -> at.IndexTypes |> List.exists (fun ix -> ix.Extent = e))
                        || captures |> Seq.exists (fun o -> o.VarId <> vid && carries o.Type))
                let ix = nameOpenAxis shared slot axis a.IndexTypes[axis]
                if isMintedPlaceholder ix.Extent then Some ix else None
            | _ -> None)
    let oneLength (a: IRIndexType) (b: IRIndexType) =
        match tryEvalIntIR a.Extent, tryEvalIntIR b.Extent with
        | Some x, Some y -> x = y
        | _ -> a.Extent = b.Extent
    // TWO ROWS, ONE PLACEHOLDER (G561): `lambda(a: T^1, b: T^1) -> a *
    // reduce(b, (+))` gives both parameters, and the result, the one
    // record minted for `T`. Over rows of two lengths the record does
    // not say which row the result is as long as; the body does.
    let sharedByTwoLengths (key: string) =
        match placeholderAxes |> List.filter (fun (k, _) -> k = key) with
        | (_, first) :: rest -> rest |> List.exists (fun (_, f) -> not (oneLength first f))
        | [] -> false
    // A placeholder an ENCLOSING array carries (a captured parameter of
    // the function this map is in) names that array's axis, and the
    // instance fills it in: such a record is left as it is below.
    let namedOutside (key: string) =
        lambdaInfo.Captures |> List.exists (fun c ->
            match IR.stripUnits (env.Shared.Subst.Resolve c.Type) with
            | ArrayElem a -> a.IndexTypes |> List.exists (fun ix -> placeholderKey ix.Extent = Some key)
            | _ -> false)
    // A placeholder NO parameter carries: the return is a CALL of a
    // length-preserving callee (`lambda(x) -> unit_scale(center(x))`).
    // Plain application does not unify a callee's parameter into the
    // argument, so `x` stays unpinned and the return carries the
    // CALLEE's placeholder (`__elementwise_inferred_n_31`) -- emitted
    // as an undeclared `out_extents[1]`, at top level as much as in a
    // generic body. The callee's own signature says where that length
    // comes from: a parameter axis carrying the SAME record as the
    // returned axis. Follow it down the return spine to a kernel
    // parameter and read that operand's fiber axis. A callee whose
    // returned axis is not one of its parameter's (a different length)
    // stops the walk, and the record stays as it was.
    let paramFiberAxis (pname: string) (axis: int) : IRIndexType option =
        lambdaInfo.Params
        |> List.tryFindIndex (fun p -> p.Name = pname)
        |> Option.bind (fun i ->
            if i < arrayTypes.Length && i < kernelInputRanks.Length then
                let irank = kernelInputRanks[i]
                let at = arrayTypes[i]
                if irank > 0 && axis < irank && at.IndexTypes.Length >= irank then
                    List.tryItem (at.IndexTypes.Length - irank + axis) at.IndexTypes
                else None
            else None)
    // The spine can also end at a CAPTURED array rather than a kernel
    // parameter: `lambda(row: R^1) -> scaled(row, ws)` with
    // `scaled(v: T^1, w: U^1) = w <@> ...` returns a row as long as
    // `ws`. The walk used to stop there and the output kept the
    // callee's placeholder, which reached g++ as an undeclared
    // `__method_for_inferred_n_k` (BL9002). A captured array's own
    // type names its extent outright -- read it when it is a literal.
    let capturedAxis (e: TypedExpr) (axis: int) : IRIndexType option =
        match IR.stripUnits (env.Shared.Subst.Resolve e.Type) with
        | ArrayElem a when axis < a.IndexTypes.Length ->
            let ix = a.IndexTypes[axis]
            (match ix.Extent with
             | IRLit (IRLitInt _) -> Some ix
             | _ -> None)
        | _ -> None
    //
    // Where a signature does not say, the BODY does (G561). `dbl(pick(a,
    // b))` with `pick(v: T^1, w: T^1) -> T^1 = w` stopped at `pick`,
    // whose result is an open variable both its rows share, and the
    // output kept `dbl`'s placeholder: `out_extents[1] =
    // __elementwise_inferred_n_6`, which nothing declares. So a callee
    // whose body is known is read with its parameters standing for the
    // arguments, a let-bound name stands for its value, and an
    // elementwise map or operator is as long as the row it walks (two
    // co-iterated rows have one length, checked where they meet).
    // `names`: what the variables of the body being read stand for;
    // `inCallee`: that body is not the kernel's own, so its names are
    // not the kernel's parameters. `follow` is false for a record an
    // ENCLOSING array carries (`namedOutside`), which already has an
    // answer: it is read from signatures alone, as it always was.
    let isRowType (t: IRType) =
        match IR.stripUnits (env.Shared.Subst.Resolve t) with
        | ArrayElem _ -> true
        | IRTInfer id -> env.Shared.Subst.GetArityConstraint id |> Option.exists (fun k -> k >= 1)
        | _ -> false
    // Of rows walked together, one whose length is a literal, else one whose
    // length has a name of its own, else the last.
    let coIterated (axes: IRIndexType list) =
        axes |> List.tryFindBack (fun ix -> (tryEvalIntIR ix.Extent).IsSome)
        |> Option.orElse (axes |> List.tryFindBack (fun ix -> not (isAbstractAxisExtent ix.Extent)))
        |> Option.orElse (List.tryLast axes)
    // (a budget for the whole kernel: nested calls are read by body, then by signature)
    let steps = ref 20000
    let rec spineFiberIn (follow: bool) (names: Map<IRId, int -> IRIndexType option>) (inCallee: bool) (e: TypedExpr) (axis: int) (depth: int) : IRIndexType option =
        steps.Value <- steps.Value - 1
        if depth > 32 || steps.Value < 0 then None else
        let sub (x: TypedExpr) = spineFiberIn follow names inCallee x axis (depth + 1)
        // A name the program assigns may hold another row later.
        let bindName (name: string) (vid: IRId) (value: TypedExpr) (names: Map<IRId, int -> IRIndexType option>) =
            if not follow || env.Shared.AssignedNames.Contains name then names
            else Map.add vid (fun ax -> spineFiberIn follow names inCallee value ax (depth + 1)) names
        match e.Kind with
        | TExprVar (pn, vid, _) ->
            // (a name bound on the way here may be spelled as a parameter of the kernel is)
            (if inCallee || Map.containsKey vid names then None else paramFiberAxis pn axis)
            |> Option.orElseWith (fun () -> capturedAxis e axis)
            |> Option.orElseWith (fun () -> Map.tryFind vid names |> Option.bind (fun at -> at axis))
            |> Option.orElseWith (fun () -> if follow then openCapturedAxis pn vid axis else None)
        | TExprBlock (stmts, Some fe) ->
            let names =
                stmts |> List.fold (fun ns s ->
                    match s with
                    | TStmtLet b when b.SubBindings.IsEmpty -> bindName b.Name b.VarId b.Value ns
                    | _ -> ns) names
            spineFiberIn follow names inCallee fe axis (depth + 1)
        | TExprLet (name, vid, v, b) -> spineFiberIn follow (bindName name vid v names) inCallee b axis (depth + 1)
        | TExprCompute x | TExprUnaryOp (_, x) | TExprArrayNegate x | TExprArrayConjugate x | TExprSort (x, _) when follow -> sub x
        | TExprApply info when follow && not info.IsComposeApply && info.KernelOutputRank = 0 && info.KernelTDims.IsEmpty
                               && info.KernelInputRanks |> List.forall ((=) 0)
                               && (info.Arrays.Length = 1 || info.IsCoIteration) ->
            capturedAxis e axis
            |> Option.orElseWith (fun () ->
                info.Arrays
                |> List.filter (fun a -> match IR.stripUnits (env.Shared.Subst.Resolve a.Type) with ArrayElem at -> not at.IsVirtual | _ -> true)
                |> List.choose sub
                |> coIterated)
        | TExprBinOp (Elementwise, _, l, r) when follow ->
            [ l; r ] |> List.filter (fun x -> isRowType x.Type) |> List.choose sub |> coIterated
        | TExprIf (_, t, f) when follow ->
            (match sub t, sub f with
             | Some a, Some b when oneLength a b -> Some a
             | _ -> None)
        | TExprApp (f, args) ->
            // the callee's body, its parameters standing for the arguments
            let byBody () =
                match calleeDeclId env f |> Option.bind (rowInlineFn env) with
                | Some (paramIds, body) when follow && paramIds.Length = args.Length ->
                    let bound =
                        List.zip paramIds args
                        |> List.map (fun (pid, a) -> (pid, fun ax -> spineFiberIn follow names inCallee a ax (depth + 1)))
                        |> Map.ofList
                    spineFiberIn follow bound true body axis (depth + 1)
                | _ -> None
            (match env.Shared.Subst.Resolve f.Type with
             | FuncElem (paramTys, retTy) ->
                 (match IR.stripUnits (env.Shared.Subst.Resolve retTy) with
                  | ArrayElem rArr when axis < rArr.IndexTypes.Length ->
                      let rec_ = rArr.IndexTypes[axis]
                      if not (isMintedPlaceholder rec_.Extent) then
                          (match rec_.Extent with
                           | IRLit (IRLitInt _) when follow -> Some rec_
                           | _ -> byBody ())
                      else
                          let carriers () =
                              paramTys
                              |> List.mapi (fun pi pt -> (pi, pt))
                              |> List.choose (fun (pi, pt) ->
                                  match IR.stripUnits (env.Shared.Subst.Resolve pt) with
                                  | ArrayElem pArr when pi < args.Length ->
                                      pArr.IndexTypes
                                      |> List.tryFindIndex (fun ix -> ix.Extent = rec_.Extent)
                                      |> Option.map (fun pAxis -> spineFiberIn follow names inCallee (args[pi]) pAxis (depth + 1))
                                  | _ -> None)
                          // The body decides: `-> T^1` may hand back a
                          // global array of another length (`d * a(0)`).
                          // Where it does not say, the parameters that
                          // carry the record do, if each can be traced
                          // and all have one length.
                          byBody ()
                          |> Option.orElseWith (fun () ->
                              let carriers = carriers ()
                              match List.choose id carriers with
                              | first :: rest when rest.Length + 1 = carriers.Length && rest |> List.forall (oneLength first) -> Some first
                              | _ -> None)
                  | _ -> byBody ())
             | _ -> None)
        // an axis of the row a nested nest's kernel hands back (`(method_for(e) <@> lambda(b) -> pick(b, a)) |> compute`,
        // G1052): its body says, its parameters standing for the rows of the nest's operands
        | TExprApply info when follow && not info.IsComposeApply && not info.KernelTDims.IsEmpty
                               && (match IR.stripUnits (env.Shared.Subst.Resolve e.Type) with
                                   | ArrayElem a -> axis >= a.IndexTypes.Length - info.KernelTDims.Length
                                   | _ -> false) ->
            let outer = match IR.stripUnits (env.Shared.Subst.Resolve e.Type) with ArrayElem a -> a.IndexTypes.Length - info.KernelTDims.Length | _ -> 0
            capturedAxis e axis
            |> Option.orElseWith (fun () ->
                match info.Kernel.Kind with
                | TExprLambda li when li.Params.Length = info.Arrays.Length && info.KernelInputRanks.Length = li.Params.Length ->
                    let rows =
                        List.zip3 li.Params info.Arrays info.KernelInputRanks
                        |> List.fold (fun ns (p, x, k) ->
                            let row (ax: int) =
                                match IR.stripUnits (env.Shared.Subst.Resolve x.Type) with
                                | ArrayElem at when ax < k -> spineFiberIn follow names inCallee x (at.IndexTypes.Length - k + ax) (depth + 1)
                                | _ -> None
                            Map.add p.VarId row ns) names
                    spineFiberIn follow rows inCallee li.Body (axis - outer) (depth + 1)
                | _ -> None)
        // a nest whose own output is as long as a row it is handed or captures
        | TExprApply info when follow ->
            capturedAxis e axis
            |> Option.orElseWith (fun () ->
                match IR.stripUnits (env.Shared.Subst.Resolve e.Type) with
                | ArrayElem a when axis < a.IndexTypes.Length && isMintedPlaceholder a.IndexTypes[axis].Extent ->
                    let carried (t: IRType) =
                        match IR.stripUnits t with
                        | ArrayElem c -> c.IndexTypes |> List.tryFindIndex (fun ix -> ix.Extent = a.IndexTypes[axis].Extent)
                        | _ -> None
                    let captured =
                        match info.Kernel.Kind with
                        | TExprLambda li ->
                            li.Captures |> List.tryPick (fun c ->
                                carried c.Type |> Option.map (fun ax -> (mkTyped (TExprVar (c.Name, c.VarId, c.Identity)) c.Type, ax)))
                        | _ -> None
                    List.zip info.Arrays info.ArrayTypes
                    |> List.tryPick (fun (x, at) -> carried (mkArrayLike at) |> Option.map (fun ax -> (x, ax)))
                    |> Option.orElse captured
                    |> Option.bind (fun (x, ax) -> spineFiberIn follow names inCallee x ax (depth + 1))
                | _ -> None)
        // any other value whose own type fixes its length
        | _ when follow -> capturedAxis e axis
        | _ -> None
    let spineFiber (key: string) (axis: int) : IRIndexType option =
        spineFiberIn (not (namedOutside key)) Map.empty false lambdaInfo.Body axis 0
    // THE BODY MAY HAND BACK A ROW THAT IS NO PARAMETER'S: an array the kernel
    // captures (gap G670: `lambda(a) -> f(a, v)`, one variable for both rows).
    // `guess` is the row the types name; the row the body returns decides, and
    // where it cannot be read, a captured array of another length leaves the
    // length unknown (BL7004).
    let returnedAxis (axis: int) = spineFiberIn true Map.empty false lambdaInfo.Body axis 0
    let settledAxis (rank: int) (axis: int) (guess: IRIndexType) : IRIndexType =
        match returnedAxis axis with
        | Some f when oneLength guess f -> guess
        | Some f -> f
        | None ->
            let other =
                (returnedRowParam env lambdaInfo).IsNone
                && lambdaInfo.Captures |> List.exists (fun c ->
                    match IR.stripUnits (env.Shared.Subst.Resolve c.Type) with
                    | ArrayElem a -> a.IndexTypes.Length = rank && not (oneLength guess a.IndexTypes[axis])
                    | _ -> false)
            if other then { guess with Extent = IRParam ("?", 0, IRTNat None) } else guess

    // An enclosing array carries the result's record, and the body does not say which
    // row comes back: with a second row at hand the record may be the wrong one's
    // (`if k == 0 then a else r`), so the length is unknown (BL7004).
    let mayBeAnother (rank: int) =
        let rows = kernelInputRanks |> List.filter ((=) rank) |> List.length
        let held =
            lambdaInfo.Captures |> List.filter (fun c ->
                match IR.stripUnits (env.Shared.Subst.Resolve c.Type) with
                | ArrayElem a -> a.IndexTypes.Length = rank
                | IRTInfer id -> env.Shared.Subst.GetArityConstraint id = Some rank
                | _ -> false)
        rows + held.Length > 1

    // Infer T-dimensions from the kernel's resolved return type (section 9.2).
    // If the kernel returns an array, its index types become T-dimensions
    // in the output. If it returns a scalar, there are no T-dimensions.
    let (kernelTDims, kernelOutputRank) =
        let resolved = env.Shared.Subst.Resolve(lambdaInfo.ReturnType)
        match resolved with
        | ArrayElem arr ->
            // COMPILER-MINTED EXTENTS ARE NOT OUTPUT EXTENTS. A row kernel's
            // body shapes its `T^k` parameter before this seam unifies it
            // with the row: `r * 2.0` (the elementwise demand,
            // materializeArityVar) and `reduce(r, (+))` (the fold's own
            // demand) both mint index records whose Extent is a
            // `__..._inferred_n..` placeholder, and unify never compares --
            // so never replaces -- extents. The return of `r * 2.0` then
            // carried the placeholder into the output's T-dims and codegen
            // allocated `out_extents[1] = __elementwise_inferred_n_6`, a g++
            // error (`r - mean(r)` escaped only because its partner is an
            // unresolved var, which pins nothing). The placeholder HAS an
            // answer right here: the parameter it was minted for is aligned,
            // axis for axis, with the fiber of the operand it binds. Map each
            // placeholder the resolved params carry to that fiber record and
            // read the return's placeholder records through it. Records that
            // are not placeholders (loops/121's `fs`, a kernel returning a
            // row over a DIFFERENT index) are untouched.
            //
            // The fiber may be a placeholder ITSELF -- a generic `A: T^2`
            // parameter's axes are -- and it is still the right record to map
            // to (loops/213): it names the OPERAND's axis, which the
            // shape-specialized clone substitutes with the real extent and
            // the emitter reads at run time (`A.extents[1]`), where the
            // kernel's own placeholder named nothing anywhere.
            //
            // An ABSTRACT annotation axis (`row: R<u>^1`, `w: U<u>^1` -- the
            // unit-carrying caret builds a real array type whose axes are
            // unknown, rather than the arity var a bare `R^1` is) is the same
            // kind of record: it names one parameter axis and no length, via
            // the identity mkAbstractAxisExtent gives it. It is mapped and
            // followed exactly like a minted placeholder, keyed by that
            // identity; before it was, its `?` reached the output as
            // `out_extents[1] = ?` (BL9002).
            let tDims =
                arr.IndexTypes |> List.mapi (fun j idx -> (j, idx)) |> List.map (fun (j, idx) ->
                    match placeholderKey idx.Extent with
                    | Some key when sharedByTwoLengths key ->
                        (match spineFiber key j with
                         | Some f -> { f with Kind = TDimension }
                         // (neither row can be named: refused where it is stored, BL7004)
                         | None -> { idx with Extent = IRParam ("?", 0, IRTNat None); Kind = TDimension })
                    | Some key when placeholderFibers.ContainsKey key ->
                        { settledAxis arr.IndexTypes.Length j placeholderFibers[key] with Kind = TDimension }
                    | Some key ->
                        // (an enclosing array's record, which a row of another length may
                        // carry too, `lambda(r: T^1) -> 2.0 * pick(a, r)`: the body says)
                        (match spineFiber key j |> Option.orElseWith (fun () -> if namedOutside key then returnedAxis j else None) with
                         | Some f -> { f with Kind = TDimension }
                         | None when namedOutside key && mayBeAnother arr.IndexTypes.Length ->
                             { idx with Extent = IRParam ("?", 0, IRTNat None); Kind = TDimension }
                         | None -> { idx with Kind = TDimension })
                    // a length only the run knows: of the row it is traced to
                    // (`?`, or the name of a call's own result: runTimeSizedReturn)
                    | None when idx.IxKind = IxKPlain && idx.Rank = 1
                                && (match idx.Extent with
                                    | IRParam ("?", 0, _) -> true
                                    | IRParam (n, 0, _) when n.StartsWith callLengthPrefix ->
                                        not (declaredArrayTypes |> List.exists (fun at -> at.IndexTypes |> List.exists (fun ix -> ix.Extent = idx.Extent)))
                                    | _ -> false) ->
                        { defaultArg (returnedAxis j) { idx with Extent = IRParam ("?", 0, IRTNat None) } with Kind = TDimension }
                    | _ -> { idx with Kind = TDimension })
            (tDims, tDims.Length)
        | _ ->
            // ABSTRACT rank-k return (`T^k` / `T<u>^k`). `Resolve` leaves such a
            // return an ARITY-CONSTRAINED inference var rather than a concrete
            // `Array<..>` -- the identical situation `kernelInputRanks` above has
            // to read through `GetArityConstraint`, for the identical reason
            // (see rankOfCalleeParam). Reading only `ArrayElem` here meant a
            // row-in/row-out kernel deduced ZERO T-dims: the output came out one
            // rank short, its cells typed scalar, and codegen emitted
            // `out[i] = kernel(..)` assigning an `Array<T,1>` into a `double`.
            // That is docs/formalism.md sections 7.2 / 8.4 step 5 ("T-dims of output:
            // from the kernel's `T^m`") simply not being applied when the `T^m`
            // is written abstractly -- and it is the shape of quickstart-1's
            // section 9 covariance kernel, `(a - mean(a)) * (b - mean(b))`.
            //
            // The T-dims are the FIBER the kernel consumed. A body built only
            // from rank-k parameters is rank-k over those same index types: the
            // centered row above is a row over the row axis it was handed. This
            // arm is sound precisely because it is unreachable once the body's
            // own type is concrete -- a kernel returning a DIFFERENT extent
            // (loops/121's `fs`, rank 1 over Idx<4> from a row over Idx<3>)
            // resolves to `ArrayElem` and takes the arm above, which stays
            // authoritative.
            //
            // THE RETURN IS A PARAMETER. With no arity constraint the return
            // var can still BE a row parameter's own var: in a generic body
            // (`function f(A: T^2) = object_for(lambda(x) -> x - mean(x)) <@>
            // A`) nothing pins `x` to an array while the body is checked --
            // plain application does not unify `mean`'s `T^1` into it -- so
            // `x - m` simply returns `x`'s type, and the row's axis was
            // dropped (BL3001: the output came out rank 1). The parameter's
            // rank is known (kernelInputRanks, here from `mean`'s signature),
            // and a return that IS the parameter is a row over exactly the
            // fiber that parameter consumes -- so that operand's fiber, not
            // merely the first deep-enough one, supplies the T-dims.
            let returnIsParam : (int * int) option =
                match IR.stripUnits resolved with
                | IRTInfer id ->
                    resolvedParamTypes
                    |> List.mapi (fun i pt -> (i, pt))
                    |> List.tryPick (fun (i, pt) ->
                        match IR.stripUnits (env.Shared.Subst.Resolve pt) with
                        | IRTInfer pid when pid = id
                                            && i < kernelInputRanks.Length
                                            && kernelInputRanks[i] >= 1 ->
                            Some (kernelInputRanks[i], i)
                        | _ -> None)
                | _ -> None
            let abstractRank =
                match IR.stripUnits resolved with
                | IRTInfer id ->
                    match env.Shared.Subst.GetArityConstraint id with
                    | Some k when k >= 1 -> Some k
                    | _ -> returnIsParam |> Option.map fst
                | _ -> None
            match abstractRank with
            | None -> ([], 0)
            | Some k ->
                // First operand whose kernel actually consumes k or more dims;
                // its innermost k are the fiber. Indexed rather than zipped:
                // a Poly pack makes kernelInputRanks and arrayTypes differ in
                // length. A return that IS a parameter reads that parameter's
                // operand first.
                let fiberAt (i: int) (at: IRArrayType) =
                    let irank =
                        if i < kernelInputRanks.Length then kernelInputRanks[i] else 0
                    if irank >= k && at.IndexTypes.Length >= k then
                        Some (at.IndexTypes
                              |> List.skip (at.IndexTypes.Length - k)
                              |> List.map (fun idx -> { idx with Kind = TDimension }))
                    else None
                let fiberOf =
                    let preferred =
                        match returnIsParam with
                        | Some (_, i) when i < arrayTypes.Length -> fiberAt i (arrayTypes[i])
                        | _ -> None
                    let guess =
                        match preferred with
                        | Some _ -> preferred
                        | None -> arrayTypes |> List.mapi fiberAt |> List.tryPick id
                    // SEVERAL ROWS, ONE VARIABLE (G534): `pick(v: T^1, w: T^1)
                    // -> T^1 = w` types both rows and the result at one
                    // variable, so the type cannot say WHICH row comes back,
                    // and the first one's length sized an output holding the
                    // second's cells (truncated, or copied from past a
                    // shorter row's end). Rows of one length answer alike;
                    // otherwise the body says which parameter it returns, and
                    // where it does not the length is unknown (BL7004).
                    let isCandidate (i: int) =
                        returnIsParam.IsNone
                        || (match List.tryItem i resolvedParamTypes |> Option.map (fun t -> IR.stripUnits (env.Shared.Subst.Resolve t)), IR.stripUnits resolved with
                            | Some (IRTInfer pid), IRTInfer id -> pid = id
                            | _ -> false)
                    let candidates =
                        arrayTypes |> List.mapi fiberAt |> List.indexed
                        |> List.choose (fun (i, f) -> if isCandidate i then f |> Option.map (fun f -> (i, f)) else None)
                    let lengths (f: IRIndexType list) =
                        f |> List.map (fun ix -> match tryEvalIntIR ix.Extent with Some n -> Choice1Of2 n | None -> Choice2Of2 ix.Extent)
                    match candidates |> List.distinctBy (snd >> lengths) with
                    | [] | [ _ ] -> guess
                    | _ ->
                        match returnedRowParam env lambdaInfo |> Option.bind (fun i -> List.tryFind (fun (j, _) -> j = i) candidates) with
                        | Some (_, f) -> Some f
                        | None -> guess |> Option.map (List.map (fun ix -> { ix with Extent = IRParam ("?", 0, IRTNat None) }))
                let fiberOf =
                    match fiberOf with
                    | Some f -> Some (f |> List.mapi (settledAxis k))
                    | None ->
                        let traced = List.init k returnedAxis
                        if traced |> List.forall Option.isSome then Some (List.choose id traced) else None
                let fiberOf = fiberOf |> Option.map (List.map (fun ix -> { ix with Kind = TDimension }))
                match fiberOf with
                | Some tDims -> (tDims, k)
                // No operand supplies a k-deep fiber: leave it alone rather
                // than invent an extent, so the pre-existing behaviour (and
                // whatever diagnostic follows from it) is unchanged.
                | None -> ([], 0)

    // the names the output reads stay with their rows and captures; the others go
    let keptName (ix: IRIndexType) (declared: IRIndexType) =
        if kernelTDims |> List.exists (fun t -> t.Extent = ix.Extent) then ix else declared
    let arrayTypes =
        List.map2 (fun (named: IRArrayType) (d: IRArrayType) -> { named with IndexTypes = List.map2 keptName named.IndexTypes d.IndexTypes })
                  arrayTypes declaredArrayTypes
    let lambdaInfo =
        if captures.Count = lambdaInfo.Captures.Length && openNames.Keys |> Seq.forall (fun (struct (slot, _)) -> slot >= 0) then lambdaInfo
        else
            { lambdaInfo with
                Captures = captures |> List.ofSeq |> List.mapi (fun i c ->
                    match IR.stripUnits (env.Shared.Subst.Resolve c.Type) with
                    | ArrayElem a when Seq.exists (fun (struct (slot, _)) -> slot = -1 - i) openNames.Keys ->
                        let ixs =
                            a.IndexTypes |> List.mapi (fun axis ix ->
                                match openNames.TryGetValue (struct (-1 - i, axis)) with
                                | true, e -> keptName { ix with Extent = e } ix
                                | _ -> ix)
                        { c with Type = mkArrayLike { a with IndexTypes = ixs } }
                    | _ -> c)
                    |> List.indexed
                    |> List.filter (fun (i, c) ->
                        i < lambdaInfo.Captures.Length
                        || (match IR.stripUnits (env.Shared.Subst.Resolve c.Type) with
                            | ArrayElem a -> kernelTDims |> List.exists (fun t -> a.IndexTypes |> List.exists (fun ix -> ix.Extent = t.Extent))
                            | _ -> false))
                    |> List.map snd }

    // Mark each array's consumed fiber dimensions as T-dimensions (section 9.2). The
    // kernel consumes its innermost irank(f,i) = kernelInputRanks.[i] dims as a
    // fiber argument (e.g. a TimeIdx fiber reduced inside the kernel). Those
    // dims are NOT part of the symmetric iteration grid: re-tagging them
    // Kind = TDimension makes every downstream consumer consistent at once --
    // computeSDimsPerArray (counts only SDimension) yields the grid count,
    // buildLoopLevelStructure (builds levels only for SDimension) emits grid-
    // depth loops and leaves the fiber as the kernel's array slice, and
    // deduceOutputType symmetrizes only the grid dims. For scalar kernels
    // irank = 0, so nothing is re-tagged and behavior is unchanged.
    let gridArrayTypes =
        arrayTypes |> List.mapi (fun i at ->
            let irank = if i < kernelInputRanks.Length then kernelInputRanks[i] else 0
            if irank <= 0 then at
            else
                // The fiber is the innermost irank dims; mark them TDimension.
                let n = at.IndexTypes.Length
                let retagged =
                    at.IndexTypes |> List.mapi (fun j idx ->
                        if j >= n - irank then { idx with Kind = TDimension } else idx)
                { at with IndexTypes = retagged })

    // A deduced WREATH TIE (docs/plan-orbit-index-types.md section 9 step 4) takes the
    // whole application off the generic axis-group thread: its iteration is the
    // segment-peeled `orb_visit` nest, driven from the OUTPUT class, and none of
    // the three analyses below has a meaning for it. They are skipped rather
    // than computed-and-ignored because all three funnel into
    // `buildLoopLevelStructure`, which REFUSES a wreath input outright -- the
    // depth-3 shape `let P = f(A,A) in g(P,P)` would otherwise die here, before
    // `deduceOutputType` ever ran. Same predicate, same arguments, one rule
    // (`IRLoopStructure.deduceWreathTie`), so this cannot disagree with what the output type
    // ends up being.
    // Per-parameter SIGN parities of the kernel body, for the tie rule's
    // soundness gate (deduceWreathTie condition 6: a '-' inner level requires
    // the kernel provably sign-odd in every tied argument). Computed ONCE with
    // the same resolver checkFunctionDecl uses -- an eta wrapper over a named
    // function resolves through the callee's FuncSignParities summary -- and
    // used three ways: the verdict below, deduceOutputType's identical call,
    // and recorded on the kernel (resolvedLambdaInfo.SignParities ->
    // IRCallable.SignParities) so codegen and the interpreter hand the tie
    // rule the SAME values. Skipped where no tie can fire (reynolds, arity
    // < 2); the gate reads a missing list as all-unknown.
    let kernelSignParities : KernelSignParity list =
        if isReynolds || lambdaInfo.Params.Length < 2 then []
        else
            let signResolver (calleeId: IRId) =
                match env.Shared.FuncSignParities.TryGetValue calleeId with
                | true, ps -> Some ps
                | _ -> None
            Blade.Deduce.deduceSignParities signResolver lambdaInfo.Params lambdaInfo.Body
            |> List.map (function
                | Blade.Deduce.SOdd -> KspOdd
                | Blade.Deduce.SEven -> KspEven
                | Blade.Deduce.SUnknown -> KspUnknown)
    let wreathVerdict =
        deduceWreathTie gridArrayTypes identities iterGroups antisymStorageGroups
                        kernelTDims (kernelInputRanks |> List.exists (fun r -> r > 0)) isReynolds
                        kernelSignParities
    // Surface the gate's refusal HERE -- the one seam that can say it to the
    // user (codegen and the interpreter run downstream of a successful
    // typecheck; their arms are loud backstops). KspEven is the
    // CommContradictsBody analog one level up; KspUnknown refuses too, because
    // per-argument oddness is a claim no clause declares, so there is no user
    // word to trust -- the BL4015 inheritance-gate precedent (the rationale is
    // spelled out at deduceWreathTie condition 6).
    let wreathGateErr =
        match wreathVerdict with
        | IRLoopStructure.WreathKernelNotOdd (argPos, parity, innerLevels) ->
            let pname =
                match List.tryItem argPos lambdaInfo.Params with
                | Some (p: TypedParam) -> p.Name
                | None -> $"argument {argPos}"
            let proved =
                match parity with
                | KspEven -> "provably sign-EVEN (h(-p, q) = h(p, q))"
                | _ -> "of UNKNOWN sign parity"
            Some (WreathTieKernelNotOdd (pname, proved, ppOrbitLevels innerLevels))
        | _ -> None
    do! requireNone wreathGateErr
    let wreathTie =
        match wreathVerdict with IRLoopStructure.WreathTied t -> Some t | _ -> None
    // A wreath INPUT that did NOT earn a tie has no iteration at all: only
    // the segment-peeled `orb_visit` nest walks a wreath pool, driven by the
    // OUTPUT class, so an application that doesn't produce one (unary map,
    // non-comm binary, distinct wreath operands) can't be iterated.
    // `buildRawLoopLevels` already refuses it via `failwith` (surfaces as
    // BL9001 "internal compiler error"), but this is a language limitation,
    // not a compiler bug -- say so on the user-facing channel before the
    // three analyses below reach that backstop (kept as a loud fallback for
    // any future producer that slips past this gate).
    let wreathInputRefusal =
        if wreathTie.IsSome then None
        else
            gridArrayTypes
            |> List.tryPick (fun at ->
                at.IndexTypes |> List.tryFind (fun ix ->
                    ix.Kind = SDimension && ix.Symmetry = SymWreath))
            |> Option.map (fun ix ->
                OrbitStorageUnsupported (ppOrbitLevels (orbitLevelsOf ix),
                                         "kernel application over a wreath-typed argument \
(only a comm/anticomm tie over EVERY argument produces a wreath output, and only that shape has a traversal nest)"))
    do! requireNone wreathInputRefusal
    // Grouping/iteration reads `iterGroups` (comm  union  anticomm): a declared
    // antisymmetric pair fuses its axes and iterates the simplex exactly like
    // a comm pair -- only the strictness (IR's StrictOffset) and the stored
    // symmetry class differ, and both of those are decided downstream.
    let states =
        if wreathTie.IsSome then []
        else computeAllSymcomStates identities gridArrayTypes iterGroups (computeSDimsPerArray gridArrayTypes)
    let triLevels =
        if wreathTie.IsSome then []
        else computeTriangularLevels gridArrayTypes identities iterGroups (computeSDimsPerArray gridArrayTypes)
    let speedup =
        if wreathTie.IsSome then 1L
        else computePartialProductSpeedup gridArrayTypes identities iterGroups (computeSDimsPerArray gridArrayTypes)

    // Unify each kernel parameter with the source array's per-row type.
    // This catches mismatches like a String-typed kernel param applied to
    // a Float64 array, which would otherwise silently miscompile because
    // elem types weren't compared.
    //
    // Per-row type: for a source array of rank R and kernel param of rank K,
    // the kernel sees the array sliced at the outer R-K dims: kRank=0 -> the
    // elem type; kRank=R -> the whole array (degenerate); 0<kRank<R -> an
    // array with the inner kRank dims preserved. Length mismatches (arity
    // errors) are caught earlier, so a defensive zip is sufficient.
    let perRowType (arrTy: IRArrayType) (kRank: int) : IRType =
        let r = arrTy.IndexTypes.Length
        if kRank <= 0 then
            arrTy.ElemType  // Scalar kernel param sees one element per iter.
        elif kRank >= r then
            mkArrayLike arrTy  // Kernel wants the whole array (degenerate).
        else
            let nOuter = r - kRank
            let innerDims = arrTy.IndexTypes |> List.skip nOuter
            mkArrayLike { arrTy with IndexTypes = innerDims }

    // Expand each source into its kernel-facing param row type(s). A REAL array
    // contributes ONE param (its per-row slice). A VIRTUAL source (range<...>)
    // contributes ONE param PER index-type slot -- the index value at that slot --
    // so range<I1, I2> presents (i1, i2) to the kernel. For a single-slot virtual
    // source this equals perRowType's single-slot result (the arrow's
    // ElemType), so single-index behavior is unchanged.
    let expandedRows =
        arrayTypes
        |> List.mapi (fun i at ->
            if at.IsVirtual then
                // One param per RANK SLOT: a multi-rank index type (e.g. SymIdx<2,N>,
                // or a CompoundIdx of mask-rank R) contributes Rank coordinate params,
                // per the rank rule (kernel index slots = iteration rank). For rank-1
                // (dense) indices this is one param per index type, unchanged from 1b.
                // For a TRIANGULAR slot (SymIdx / AntisymIdx) the value at a slot is
                // the cell's CANONICAL index component (i1 <= ... <= ir, strict for
                // AntisymIdx), typed with the component space's tag
                // (docs/formalism.md 7.3; tests/corpus/loops/170-175).
                at.IndexTypes |> List.collect (iterationComponentTypes env)
            else
                let kRank = if i < kernelInputRanks.Length then kernelInputRanks[i] else 0
                [perRowType at kRank])
        |> List.concat

    // ---- THE WIDTH-SCHEMA MATCH ----
    // docs/plan-tuples-vs-arg-packs.md 6c. The parameter
    // list is a WIDTH SCHEMA over the pack's flat leaf sequence: an
    // unannotated parameter consumes one leaf, a `Tuple<k>` parameter consumes
    // k. Totals must agree, or it is a hard error.
    //
    // `expandedRows` IS the leaf sequence at this seam. Its two existing rules
    // are preserved verbatim because they are what makes the leaf count right:
    // a REAL array contributes one row (its per-row slice), a VIRTUAL source
    // (`range<I, J>`) contributes one row PER INDEX SLOT -- which is why the
    // co-iteration index-param form needs no special case here (the synthetic
    // range operand appended above already widened the leaf sequence by
    // exactly the number of index params). `zip` contributed its children as
    // separate operands upstream, so it is already k leaves.
    //
    // The SLICING half already happened: the tuple-param expansion at the top
    // of this function turned every `Tuple<k>` param into k row params plus a
    // body-entry let. So by here the schema is all-width-1 and the match is a
    // length comparison again -- but now it is CHECKED (`declaredTotalWidth`
    // is what the pack must supply), where it used to be waved through.
    let schemaRows : IRType list option =
        if lambdaInfo.Params.Length <> expandedRows.Length then None
        else Some expandedRows

    // STRICT quantity slots for KERNEL parameters (BL3010, the <@> twin of
    // the dispatch-seam check in dispatchAppOrIndex): a lambda param DECLARED
    // with a quantity type (`lambda(x: Float<speed>) -> ...`) rejects a row
    // whose element signature does not carry that nominal. Unannotated params
    // (still inference vars, sig None) and structural-unit params keep the
    // permissive unification below exactly. A tuple parameter is judged member
    // by member (G636), its rows' twin of a member of the tuple type.
    let rowLabel (i: int) () : string * string option =
        List.tryItem i (kernelRowLabels env lambdaInfo) |> Option.defaultValue ($"argument {i + 1}", None)
    let kernelQuantityClash =
        match schemaRows with
        | None -> None
        | Some expandedRows ->
            List.zip resolvedParamTypes expandedRows
            |> List.indexed
            |> List.tryPick (fun (i, (paramTy, row)) ->
                slotAndMembersClash env (quantitySlotClash env) (rowLabel i) paramTy row)

    // STRICT static EXTENT agreement for KERNEL parameters (BL3016, the <@>
    // twin of the extentClash check at the dispatch seam). The unification
    // below is real, but it is blind here: `unify`'s ArrayElem arm compares
    // element type, tag and symmetry and explicitly NOT extents ("extents
    // never compared", Unify.fs) -- correct for inference, wrong as an
    // agreement check, because codegen does not treat a literal extent as a
    // runtime value. A parameter's LITERAL extent is baked into the emitted
    // subscripts and loop bounds, so `lambda(row: Array<Float64 like Idx<5>>)`
    // iterated over a 3-wide row emits `row[3]`/`row[4]` past the row -- and
    // past the whole allocation on the last row. Observed as silent wrong
    // data, not a reliable crash.
    //
    // Literal-vs-literal only, ranks equal. When either side's extent is
    // symbolic (`Idx<n>`, ragged/compound/opaque markers) codegen emits a
    // runtime `.extents[d]` read and is already correct; those keep the
    // historical looseness, as does an unresolved row.
    let kernelExtentClash =
        match schemaRows with
        | None -> None
        | Some expandedRows ->
            List.zip resolvedParamTypes expandedRows
            |> List.mapi (fun i pair -> (i, pair))
            |> List.tryPick (fun (i, (paramTy, row)) ->
                match env.Shared.Subst.Resolve paramTy, env.Shared.Subst.Resolve row with
                | ArrayElem pa, ArrayElem ra when pa.IndexTypes.Length = ra.IndexTypes.Length ->
                    List.zip pa.IndexTypes ra.IndexTypes
                    |> List.mapi (fun d pair -> (d, pair))
                    |> List.tryPick (fun (d, (pi, ri)) ->
                        match tryEvalIntIR pi.Extent, tryEvalIntIR ri.Extent with
                        | Some pe, Some re when pe <> re ->
                            Some (ExtentArgMismatch (i + 1, d + 1, pe, re))
                        | _ -> None)
                | _ -> None)

    // A PACK parameter (`Poly<T^k>`) absorbs the whole argument list and has no
    // fixed width, so the schema does not describe it. Every supported spelling
    // eta-expands to the pack width BEFORE reaching this seam (the deferred-
    // former arm in inferApply), so a Poly param surviving here means some
    // other route built the kernel -- stand down rather than invent a width.
    // Disjoint from the tuple arm by construction: Unify has no
    // `IRTPoly ~ IRTTuple` rule (5.3).
    let hasPolyParam =
        resolvedParamTypes |> List.exists (_.IsIRTPoly)

    let kernelParamUnifyResult =
        match kernelQuantityClash, kernelExtentClash with
        | Some err, _ -> Error err
        | None, Some err -> Error err
        | None, None ->
        match schemaRows with
        | Some rows ->
            // Use resolved types so the unify call sees the same shape we used
            // to compute kRank. (Reading param.Type directly could be stale.)
            // An INDEX VALUE fed to a parameter declared a plain INTEGER is
            // the integer position it is (formalism 3.10) -- the rule a call
            // already applies (`lambda(i) -> g(i)` over `range<I>` with
            // `g(i: Int64)`). Unifying `Int64` with `Nat<I>` refused the same
            // program spelled `method_for(range<I>) <@> g` (the named kernel
            // is eta-wrapped with its signature's parameter types) or with an
            // annotated `lambda(i: Int64)`. Only where `unify` refuses exactly
            // that pair (every pairing it accepts keeps its binding), and only
            // the tag is dropped: a float or a bool row is still refused.
            let indexMeetsIntParam (paramTy: IRType) (row: IRType) =
                match env.Shared.Subst.Resolve paramTy, env.Shared.Subst.Resolve row with
                | IRTScalar (ETInt64 | ETInt32 | ETNat32 | ETNat64),
                  (IRTNat _ | IRTIdxTagged (IRTScalar (ETInt32 | ETInt64), _)) -> true
                | _ -> false
            // Two parameters the body gave one type variable (`td(x, y)`, one type for
            // both) take cells of two units: the later one its row without the unit,
            // which notePinnedParamUnits records and the unit walk judges (G949).
            let vars = resolvedParamTypes |> List.map (freeInferVars env.Shared.Subst)
            let sharesEarlier (i: int) = List.truncate i vars |> List.exists (fun earlier -> not (Set.intersect earlier vars[i]).IsEmpty)
            let ofLater (i: int) (paramTy: IRType) (row: IRType) =
                if sharesEarlier i && (carriedUnits env paramTy).IsSome then IR.dropElemUnits (env.Shared.Subst.Resolve row) else row
            // ...and where the cells do not agree, the call that made the two one type says so, judged at the cells (`td(x,
            // y)` over a length and an integer, as `td(h, n)` is).
            let clashOfLinkingCall () =
                let rowOf (a: TypedExpr) =
                    match a.Kind with
                    | TExprVar (_, vid, _) -> lambdaInfo.Params |> List.tryFindIndex (fun p -> p.VarId = vid) |> Option.bind (fun i -> List.tryItem i rows)
                    | _ -> None
                let rec find (e: TypedExpr) =
                    // TAILCALLS-OFF: recurses over one expression; guarded by StackGuard.
                    StackGuard.check "type checking" e.Span
                    match e.Kind with
                    // (a lambda the program wrote; a function named as the kernel has no call in the source)
                    | _ when lambdaInfo.Params |> List.exists (fun p -> env.Shared.Builder.IsCompilerName p.Name) -> None
                    | TExprApp (f, args) when (args |> List.choose rowOf).Length > 1 && not (env.Shared.Subst.Resolve f.Type).IsIRTInfer ->
                        let atCells = args |> List.map (fun a -> match rowOf a with Some row -> { a with Type = row } | None -> a)
                        // (the function as it is declared: the body's own node has the first cell's type by now)
                        let declared =
                            match f.Kind with
                            | TExprVar (name, vid, _) ->
                                (match lookupVar name env with
                                 | Some vi when vi.VarId = vid -> { f with Type = vi.Type }
                                 | _ -> f)
                            | _ -> f
                        (match dispatchAppOrIndex env declared atCells with
                         | Error e -> Some e
                         | Ok _ -> None)
                    | _ -> typedExprChildren e |> List.tryPick find
                find lambdaInfo.Body
            // ...and where one of the two cells is still open (the rows of a function's own parameter, of an outer
            // kernel's), it keeps its variable: bound to the other's type it would take that unit too, for every call.
            // Its number is demanded instead, at each call or once it is known; its unit is the walk's (G949).
            let openCellMeets (i: int) (paramTy: IRType) (row: IRType) : TypeResult<unit> option =
                let subst = env.Shared.Subst
                let number (t: IRType) =
                    match subst.Resolve t with
                    | ArrayElem at -> subst.Resolve at.ElemType
                    | r -> r
                let known (u: UnitSig option) = match u with Some u -> not u.Open | None -> false
                let demand (e: int) (et: ElemType) =
                    if (subst.GetElemCast e).IsSome || (subst.GetDerived e).IsSome || (subst.GetLiteralDefault e).IsSome then None
                    else
                        let meets =
                            match subst.Resolve paramTy, subst.Resolve row with
                            | ArrayElem p, ArrayElem r -> Some (unify subst paramTy (mkArrayLike { r with ElemType = p.ElemType }))
                            | ArrayElem _, _ | _, ArrayElem _ -> None
                            | _ -> Some (Ok ())
                        match meets, env.CurrentGenericObligations with
                        | Some (Ok ()), Some acc when subst.IsPolymorphicId e -> acc.Add (GOElemIs (e, et))
                        | Some (Ok ()), _ when not (subst.IsPolymorphicId e) -> env.Shared.OpenCellElems.Add ((e, et, tKernel.Span, clashOfLinkingCall))
                        | _ -> ()
                        if subst.IsPolymorphicId e && env.CurrentGenericObligations.IsNone then None else meets
                if not (sharesEarlier i) then None
                else
                    match carriedUnits env paramTy, IR.stripUnits (number paramTy), carriedUnits env row, IR.stripUnits (number row) with
                    | held, IRTScalar et, cell, IRTInfer e when known held && not (known cell) -> demand e et
                    | held, IRTInfer e, cell, IRTScalar et when known cell && not (known held) -> demand e et
                    | _ -> None
            // Rows over differently named axes may meet at one `T^1`, as two arguments of a call may (judgeCallInstance):
            // the letter keeps no name there, and the body is judged for what it walks together (kernelCoIterClash).
            let rows =
                let letterOf (t: IRType) = match IR.stripUnits (env.Shared.Subst.Resolve t) with IRTInfer v -> Some v | _ -> None
                let axesOf (t: IRType) = match IR.stripUnits (env.Shared.Subst.Resolve t) with ArrayElem at -> Some at | _ -> None
                let mixed =
                    List.zip resolvedParamTypes rows
                    |> List.choose (fun (p, row) -> match letterOf p, axesOf row with Some v, Some at -> Some (v, at.IndexTypes) | _ -> None)
                    |> List.groupBy fst
                    |> List.choose (fun (v, arrays) -> axesOfTwoNames env (arrays |> List.map snd) |> Option.map (fun mixed -> (v, mixed)))
                    |> Map.ofList
                if mixed.IsEmpty || not (coIterationsRead env (lambdaInfo.Params |> List.map (_.VarId)) lambdaInfo.Body) then rows
                else
                    List.map2 (fun p row ->
                        match letterOf p |> Option.bind (fun v -> Map.tryFind v mixed), env.Shared.Subst.Resolve row with
                        | Some names, IRTUnitAnnotated (ArrayElem at, u) -> IRTUnitAnnotated (withoutNames names at, u)
                        | Some names, ArrayElem at -> withoutNames names at
                        | _ -> row) resolvedParamTypes rows
            (List.zip resolvedParamTypes rows)
            |> List.indexed
            |> List.fold (fun acc (i, (paramTy, row)) ->
                acc |> Result.bind (fun () ->
                    match openCellMeets i paramTy row with
                    | Some r -> r
                    | None ->
                    let row = ofLater i paramTy row
                    match meetTupleCell env paramTy row with
                    | Error _ when indexMeetsIntParam paramTy row -> Ok ()
                    | Error e when sharesEarlier i -> Error (clashOfLinkingCall () |> Option.defaultValue e)
                    | r -> nameMemberClash env (rowLabel i) paramTy row r))
                (Ok ())
        | None when hasPolyParam || lambdaInfo.Params.IsEmpty || expandedRows.IsEmpty ->
            Ok ()
        // (an operand whose declaration failed: its error is reported, and how many cells it delivers is not known)
        | None when arrays |> List.exists (fun a ->
                        match (resolveTypedExprDeep env a).Kind with
                        | TExprVar (_, id, _) -> env.Shared.FailedNames.Contains id
                        | _ -> false) ->
            Ok ()
        | None ->
            // THE HARD ARITY ERROR. This slot used to read
            //   `Ok ()  // Arity mismatch handled elsewhere`
            // and "elsewhere" did not exist (2.4): under-arity silently dropped
            // operands and still iterated their axes (3.4's 12-cell program),
            // over-arity passed `check` and died in g++ on an undeclared temp.
            // Both are now this message.
            let widthDesc =
                if declaredTotalWidth = declaredParamCount then
                    $"""{declaredParamCount} parameter{(if declaredParamCount = 1 then "" else "s")}"""
                else
                    $"""{declaredParamCount} parameter{(if declaredParamCount = 1 then "" else "s")} of total width {declaredTotalWidth}"""
            let steer =
                // (a parameter that already names a tuple, over an operand with
                // tuple cells, is not told to write the annotation it has: G622)
                let namesTuple =
                    resolvedParamTypes |> List.exists (fun t -> (env.Shared.Subst.Resolve t).IsIRTTuple)
                if declaredParamCount = 1 && declaredTotalWidth = 1 && expandedRows.Length > 1 && not namesTuple then
                    // 5.2's genuinely undecidable shape: one unannotated param
                    // over a width-k pack. The pack reading and the tuple
                    // reading are both well-formed and disagree, and the body
                    // cannot vote (it is inferred before the param is bound).
                    // Demand the annotation, exactly as BL3010 does for
                    // quantities.
                    $" Write {expandedRows.Length} parameters to take the operands separately, or annotate the single parameter `Tuple<{expandedRows.Length}>` to receive them as one tuple."
                elif declaredTotalWidth > expandedRows.Length then
                    " Drop the extra parameters, or supply more operands."
                else
                    " Add parameters for the extra operands, or group them into a parameter annotated `Tuple<N>`."
            Error (KernelPackArity
                     (sprintf "kernel arity: this application supplies %d operand%s to a kernel with %s.%s"
                              expandedRows.Length
                              (if expandedRows.Length = 1 then "" else "s")
                              widthDesc steer))

    do! kernelParamUnifyResult
    let _ = schemaRows |> Option.iter (notePinnedParamUnits env (mkTyped (TExprLambda lambdaInfo) IRTUnit))
    // THE CLAIM CHECK, rows as rows (kernelClaimCheck): the kernel's input
    // ranks are known and its parameters unified with the rows, so a row
    // parameter is sampled as a small array of its rank (Deduce.checkSwapLaw)
    // and the verdict on each declared group is recorded. buildApplySymmetry
    // already refused what the scalar samples refute.
    let claimShapes =
        lambdaInfo.Params
        |> List.mapi (fun i (p: TypedParam) ->
            (p.VarId, witnessShapeOf env p.Type (if i < kernelInputRanks.Length then Some (kernelInputRanks[i]) else None)))
        |> Map.ofList
    do! requireNone
            (if List.isEmpty lambdaInfo.CommGroups && List.isEmpty lambdaInfo.AntisymGroups then None
             else
                 kernelClaimCheck env "<kernel>" lambdaInfo.Params lambdaInfo.Body arrayTypes applyGroups.Stage3Pairs
                     lambdaInfo.CommGroups lambdaInfo.AntisymGroups isReynolds
                     (if tKernel.Span = noSpan then tLoop.Span else tKernel.Span)
                     (fun id -> defaultArg (Map.tryFind id claimShapes) Blade.Deduce.SampleScalar) true)
    let! applied = buildApplyKernelBody env
                       { ApplyOperands.Arrays = arrays; ApplyOperands.Identities = identities
                         ApplyOperands.ArrayTypes = arrayTypes; ApplyOperands.SharedIndexTypes = sharedIndexTypes
                         ApplyOperands.LambdaInfo =
                             (if relativeAntisym then
                                  { lambdaInfo with
                                      CommGroups = lambdaInfo.CommGroups |> List.filter (fun g -> not (List.contains 0 g && List.contains 1 g))
                                      AntisymGroups = [ [ 0; 1 ] ]
                                      IsCommutative = false }
                              else lambdaInfo)
                         ApplyOperands.Loop = tLoop; ApplyOperands.Kernel = tKernel
                         ApplyOperands.IsReynolds = isReynolds; ApplyOperands.IsReynoldsAntisym = isReynoldsAntisym }
                       applyGroups
                       { ApplyKernelShape.KernelInputRanks = kernelInputRanks
                         ApplyKernelShape.GridArrayTypes = gridArrayTypes; ApplyKernelShape.KernelTDims = kernelTDims
                         ApplyKernelShape.KernelSignParities = kernelSignParities; ApplyKernelShape.States = states
                         ApplyKernelShape.TriLevels = triLevels; ApplyKernelShape.KernelOutputRank = kernelOutputRank
                         ApplyKernelShape.Speedup = speedup }
                       schemaRows
    return applied
}

and buildApplyKernelBody (env: TypeEnv) (applyOps: ApplyOperands) (applyGroups: ApplyGroups) (kernelShape: ApplyKernelShape) (schemaRows: IRType list option) : TypeResult<TypedExpr> = typed {
    let { ApplyOperands.Arrays = arrays; ApplyOperands.Identities = identities
          ApplyOperands.ArrayTypes = arrayTypes; ApplyOperands.SharedIndexTypes = sharedIndexTypes
          ApplyOperands.LambdaInfo = lambdaInfo; ApplyOperands.Loop = tLoop; ApplyOperands.Kernel = tKernel
          ApplyOperands.IsReynolds = isReynolds; ApplyOperands.IsReynoldsAntisym = isReynoldsAntisym } = applyOps
    let { ApplyKernelShape.KernelInputRanks = kernelInputRanks
          ApplyKernelShape.GridArrayTypes = gridArrayTypes; ApplyKernelShape.KernelTDims = kernelTDims
          ApplyKernelShape.KernelSignParities = kernelSignParities; ApplyKernelShape.States = states
          ApplyKernelShape.TriLevels = triLevels; ApplyKernelShape.KernelOutputRank = kernelOutputRank
          ApplyKernelShape.Speedup = speedup } = kernelShape
    // Reject unsupported / miscompiling kernel-body shapes now that the
    // params are bound to the iterated element/row types:
    // (1) Complex accessor on a ROW param (`real(z)` etc. whose operand
    //     unified to an ARRAY, e.g. a zip row): DEFERRED at body-inference
    //     time (operand was still an infer var, typed scalar Float64
    //     without constraining it), so lowering would embed the
    //     uncaptured param in a broadcast kernel, giving an IR
    //     dangling-VarId (BL6001). Steer to a scalar-per-element map.
    // (2) Array-valued ELEMENTWISE body (`ra * rb` between two row
    //     params): re-synthesizes into compute(method_for(zip...)) with
    //     output rank >= 1, which codegen collapses to (sum ra)(sum rb)
    //     in expression position -- a silent miscompile. A bare
    //     array-param passthrough is fine; reject and steer to
    //     prodsum/reduce otherwise.
    let rec findBadComplexAccessor (e: TypedExpr) : string option =
        match e.Kind with
        // (where the accessor was typed as the row it is given, its value is that row's and is lifted, G1115)
        | TExprUnaryOp ((OpReal | OpImag | OpArg) as op, operand)
                when (match env.Shared.Subst.Resolve operand.Type, env.Shared.Subst.Resolve e.Type with
                      | ArrayElem _, ArrayElem _ -> false
                      | ArrayElem _, _ -> true
                      | _ -> false) ->
            Some (match op with OpReal -> "real" | OpImag -> "imag" | _ -> "arg")
        | _ -> typedExprChildren e |> List.tryPick findBadComplexAccessor
    // (3) A REAL-ONLY math intrinsic whose operand unified to COMPLEX.
    //     Scalar position rejects this eagerly, but in a kernel body the
    //     operand is a param, and both real-only families DEFER rather than
    //     pin so the unit walk can see the element's annotation
    //     (floor/ceil/log10's IRTInfer arm, inferBinaryIntrinsic's `pin`).
    //     Nothing downstream catches it: kernelBodyUnits is units-only, and
    //     the complex re-stamp below keys on the OPERAND's element type
    //     without consulting isComplexMathIntrinsic, so it would UPGRADE
    //     floor to complex and lower to std::floor(std::complex<double>)
    //     -- measured: g++ answers "no matching function", which is a C++
    //     error where a Blade one belongs. Reject here instead.
    //
    //     Membership in mathIntrinsics, not a name list, is what excludes
    //     `abs`: it is spelled OpMath "abs" but is not one of the
    //     intrinsics, and abs of a complex is the legal real magnitude.
    //     Every binaryMathIntrinsic is real-only by construction, so
    //     OpMath2 needs no such filter.
    //
    //     Only a RESOLVED complex operand fires. An unresolved one belongs
    //     to an enclosing kernel still being inferred, and its own second
    //     pass rechecks this body (see the NESTED-APPLY DEFERRAL below).
    let rec findBadComplexIntrinsic (e: TypedExpr) : string option =
        let isComplexOperand (o: TypedExpr) =
            match IR.stripUnits (env.Shared.Subst.Resolve o.Type) with
            | IRTScalar (ETComplex64 | ETComplex128) -> true
            | _ -> false
        match e.Kind with
        | TExprUnaryOp (OpMath name, operand)
                when isMathIntrinsic name && not (isComplexMathIntrinsic name)
                     && isComplexOperand operand -> Some name
        | TExprBinOp (_, OpMath2 name, l, r)
                when isComplexOperand l || isComplexOperand r -> Some name
        | _ -> typedExprChildren e |> List.tryPick findBadComplexIntrinsic
    // (3b) A CAST whose deferred operand resolved to a class the cast
    //     refuses eagerly in scalar position: a complex source under a
    //     real/int target, or the float->int rounding gate. Same
    //     deferral story as (3): in a kernel body the operand is a
    //     param, so inferNumericCast stamps the (fixed) target type and
    //     leaves the legality judgment to this walk, once apply-site
    //     unification has bound the param. The gate reads the operand's
    //     KIND -- `Int64(floor(v))` licenses, `Int64(v)` refuses -- which
    //     is final regardless of when the types resolved.
    let rec findBadDeferredCast (e: TypedExpr) : TypeError option =
        let srcElem (o: TypedExpr) =
            match IR.stripUnits (env.Shared.Subst.Resolve o.Type) with
            | IRTScalar et -> Some et
            // (a row: the cast lifts over its cells)
            | ArrayElem at -> (match IR.stripUnits (env.Shared.Subst.Resolve at.ElemType) with IRTScalar et -> Some et | _ -> None)
            | _ -> None
        let bad =
            match e.Kind with
            | TExprUnaryOp (OpCast cname, operand) ->
                (match srcElem operand, castTargetOf cname with
                 // The cast domain (formalism 2.4): numbers and Bool only.
                 | Some ((ETString | ETUnit) as s), Some _ ->
                     Some (InvalidCast $"{cname}() expects a numeric operand; got {ppIRType (IRTScalar s)}.")
                 | Some (ETComplex64 | ETComplex128), Some (ETInt32 | ETInt64 | ETNat32 | ETNat64 | ETFloat32 | ETFloat64) ->
                     Some (InvalidCast ($"{cname}() cannot cast a complex value: project a real component first -- "
                                        + "real(z), imag(z), abs(z), or arg(z)."))
                 | Some (ETFloat32 | ETFloat64), Some (ETInt32 | ETInt64 | ETNat32 | ETNat64) when
                         (match operand.Kind with
                          | TExprUnaryOp (OpMath name, _) when Blade.GradCommon.isRoundingIntrinsic name -> false
                          | _ -> true) ->
                     Some (InvalidCast ($"{cname}() would truncate a float: spell the rounding at the cast site -- "
                                        + $"{cname}(floor(x)), {cname}(ceil(x)), {cname}(round(x)) or {cname}(trunc(x))."))
                 | _ -> None)
            | _ -> None
        match bad with
        | Some _ -> bad
        | None -> typedExprChildren e |> List.tryPick findBadDeferredCast
    // AN ARRAY-VALUED KERNEL RETURN IS NOW SUPPORTED (stage S3,
    // docs/plan-kernel-body-materialization.md manifestation M-C). The S0
    // guard that stood here -- "kernelOutputRank >= 1 and the body is not a
    // bare row passthrough" -> reject -- is gone, together with its pin
    // (diagnostics/069_array_valued_kernel_return_rejects, deleted; its
    // value twin is loops/121).
    //
    // What it was holding the line against, and what replaced it:
    // `kernelTDims` is computed just above and `deduceOutputType` has always
    // appended it to the output TYPE, so the deduced grid was already
    // rank-(outer+inner). Nothing sized the emitted grid to match: codegen
    // built the extents table from the LOOP BINDINGS alone, so a rank-2 grid
    // got a one-entry table ({ 2 }), the inner extent read as 0, and the
    // program printed `[[], []]` with no diagnostic anywhere -- the same
    // silent-wrong-answer class as func-arrays/011's rank-2 literal of
    // computed rows. S3 closes exactly that gap in CodeGen (the trailing
    // T-dim extents now come from the output type, and the nest writes a
    // whole row per outer cell); the type side needed no change at all.
    //
    // Rejection (2) below survives on its own terms: a complex ACCESSOR
    // (real/imag/arg) applied to an array operand is still refused, because
    // that is an elementwise array-valued body the inline path collapses to
    // a scalar -- a different failure from the one S3 fixed.
    do! requireNone (findBadComplexAccessor lambdaInfo.Body |> Option.map IntrinsicComplexScalarOnly)
    do! requireNone (findBadComplexIntrinsic lambdaInfo.Body |> Option.map IntrinsicNotComplex)
    do! requireNone (findBadDeferredCast lambdaInfo.Body)
    // (3c) THE MIXING RULE over the kernel body, now that apply-site
    //     unification has bound its parameters (formalism 2.4): an
    //     operator whose operand was an open parameter when the body was
    //     typed (`lambda(x) -> x * 2` over a Float64 array) is judged on
    //     the bound element -- refused when concrete, recorded as a
    //     generic obligation when the element is the enclosing
    //     declaration's own variable.
    let rec findImplicitMix (e: TypedExpr) : (Span * string) option =
        let here =
            match e.Kind with
            | TExprBinOp ((Elementwise | Outer), op, l, r) ->
                recordGenericMixObligation env op l r
                judgeNumericMix env op l r
                |> Option.map (fun (leftOff, msg) -> ((if leftOff then l.Span else r.Span), msg))
            | _ -> None
        match here with
        | Some _ -> here
        | None -> typedExprChildren e |> List.tryPick findImplicitMix
    do! (match findImplicitMix lambdaInfo.Body with
         | Some (sp, msg) ->
             if sp.StartLine > 0 then setCurrentExprSpan sp
             Error (ImplicitNumericMix msg)
         | None -> Ok ())
    // A kernel PARAMETER applied to arguments, now that apply-site
    // unification has bound it: `lambda(i, j, a, b) -> a(i, j)` over
    // `for (A, B) in range<M, N>` binds `a` to the M index (cells come
    // first, then indices) and applying it reached g++. See
    // TypeCheckSupport.nonCallableHead.
    let paramIds = lambdaInfo.Params |> List.map (_.VarId) |> Set.ofList
    let rec appliedParam (e: TypedExpr) : TypeError option =
        match e.Kind with
        | TExprApp ({ Kind = TExprVar (_, vid, _) } as f, args)
                when paramIds.Contains vid && not (List.isEmpty args) ->
            (match nonCallableHead env f with
             | Some t -> Some (InvalidApplication t)
             | None -> args |> List.tryPick appliedParam)
        | _ -> typedExprChildren e |> List.tryPick appliedParam
    do! requireNone (appliedParam lambdaInfo.Body)
    // A HALO WINDOW PASSED ON, now that apply-site unification has bound
    // the kernel's parameter to it: `lambda(w) -> d(w)` with a LAMBDA `d`
    // whose body applies its parameter (`d = lambda(w) -> A(w(1)) - ..`).
    // That call was judged while `w` was open, so nothing compared the
    // window with `d`'s parameter, which settled as a function of Int64
    // and g++ was handed the window's integer for it (BL9002). A window is
    // read only in the kernel that binds it (TypeEnv HaloWindowEscapes);
    // a declared callee is refused by dischargeArrowApp instead.
    let windowParams =
        lambdaInfo.Params
        |> List.filter (fun p ->
            match IR.stripUnits (env.Shared.Subst.Resolve p.Type) with
            | IRTIdxTagged (_, IRefNamed t) -> t.StartsWith haloWinTagPrefix
            | _ -> false)
        |> List.map (_.VarId)
        |> Set.ofList
    let rec windowEscape (e: TypedExpr) : TypedExpr option =
        let here =
            match e.Kind with
            | TExprApp (f, args) ->
                (match IR.stripUnits (env.Shared.Subst.Resolve f.Type) with
                 | FuncElem (slots, _) ->
                     let n = min slots.Length args.Length
                     List.zip (List.truncate n args) (List.truncate n slots)
                     |> List.tryPick (fun (a, s) ->
                         match a.Kind with
                         | TExprVar (_, vid, _) when windowParams.Contains vid ->
                             (match IR.stripUnits (env.Shared.Subst.Resolve s) with
                              | IRTInfer sid ->
                                  let applied =
                                      env.Shared.PendingArrowApps.Exists(fun app ->
                                          match IR.stripUnits (env.Shared.Subst.Resolve app.Head.Type) with
                                          | IRTInfer h -> h = sid
                                          | _ -> false)
                                  if applied then Some a else None
                              | ArrayElem _ | IRTArrow _ -> Some a
                              | _ -> None)
                         | _ -> None)
                 | _ -> None)
            | _ -> None
        match here with
        | Some a -> Some a
        | None -> typedExprChildren e |> List.tryPick windowEscape
    do! (match (if windowParams.IsEmpty then None else windowEscape lambdaInfo.Body) with
         | Some a ->
             if a.Span.StartLine > 0 then setCurrentExprSpan a.Span
             Error (HaloWindowEscapes ())
         | None -> Ok ())
    // A KERNEL PARAMETER PASSED TO A DECLARED INDEX PARAMETER of another
    // index type: `method_for(range<I>) <@> lambda(i) -> g(A, i)` with
    // `g(.., i: Nat<J>)`. The call was judged while `i` was open, so the
    // judgment compared nothing, and the kernel's binding of `i` to
    // `Nat<I>` (above) never met `g`'s declared `Nat<J>` -- the call
    // `g(A, (1 : I))` refuses was accepted here. Judged now, located at
    // the argument, with the same refusal (BL3001). Only a NAMED index on
    // both sides, and only a bare kernel parameter as the argument (the
    // one argument the judgment saw open).
    let kernelParamIds = lambdaInfo.Params |> List.map (_.VarId) |> Set.ofList
    let rec kernelIndexArgClash (e: TypedExpr) : (TypedExpr * TypeError) option =
        let here =
            match e.Kind with
            | TExprApp (f, args) ->
                (match IR.stripUnits (env.Shared.Subst.Resolve f.Type) with
                 | FuncElem (slots, _) when not (slots |> List.exists (fun s -> (env.Shared.Subst.Resolve s).IsIRTPoly)) ->
                     let n = min slots.Length args.Length
                     List.zip (List.truncate n args) (List.truncate n slots)
                     |> List.indexed
                     |> List.tryPick (fun (i, (a, s)) ->
                         match a.Kind with
                         | TExprVar (_, vid, _) when kernelParamIds.Contains vid ->
                             (match IR.stripUnits (env.Shared.Subst.Resolve a.Type), IR.stripUnits (env.Shared.Subst.Resolve s) with
                              | (IRTIdxTagged (_, IRefNamed an) as aTy), (IRTIdxTagged (_, IRefNamed sn) as sTy)
                                  when an <> sn && not (an.StartsWith "__") && not (sn.StartsWith "__") ->
                                  let desc = match f.Kind with TExprVar (nm, _, _) -> $"'{nm}'" | _ -> "this function"
                                  Some (a, ArgTypeMismatch (i + 1, desc, ppIRType sTy, ppIRType aTy))
                              | _ -> None)
                         | _ -> None)
                 | _ -> None)
            | _ -> None
        match here with
        | Some r -> Some r
        | None -> typedExprChildren e |> List.tryPick kernelIndexArgClash
    do! (match kernelIndexArgClash lambdaInfo.Body with
         | Some (a, err) ->
             if a.Span.StartLine > 0 then setCurrentExprSpan a.Span
             Error err
         | None -> Ok ())
    // KERNEL CO-ITERATION AGREEMENT (BL3016 extent / BL3027 name), the
    // `<@>` twin of the call-site ladder's coIterClash. A kernel body that
    // zips its parameters -- directly, through elementwise maps, or by
    // forwarding them to a function that does (the eta wrapper of a named
    // kernel is `lambda(__k0, __k1) -> cov(__k0, __k1)`) -- was inferred
    // while those parameters were open, so the zip had no extents and no
    // names to compare, and the call inside the wrapper saw open
    // arguments. Only HERE, after the parameters met their operands, are
    // the fibers known: `method_for(R, H) <@> cov` walked a DayIdx fiber
    // with an HourIdx one (and, with unequal literal extents, ran off the
    // shorter one's end) while `cov(R(0), H(0))` was refused. Derived now
    // rather than read from FuncCoIterObligations so a plain lambda kernel
    // gets the same judgment as a named one.
    let kernelCoIterClash =
        let obs = coIterObligations env (lambdaInfo.Params |> List.map (_.VarId)) lambdaInfo.Body
        if List.isEmpty obs then None
        else
            let owner =
                match lambdaInfo.Body.Kind with
                | TExprApp ({ Kind = TExprVar (fname, _, _) }, _)
                        when lambdaInfo.Params |> List.forall (fun p -> p.Name.StartsWith "__k") ->
                    $"the kernel '{fname}'"
                | _ -> "this kernel"
            // Judged on the ROWS this application hands each parameter,
            // not on the parameters' own types: a body that materialized
            // `a` and `b` while they were open gave them one UNNAMED type
            // (and unify is name-permissive and blind to extents), so after
            // the bind they still say nothing about the fibers.
            let typeAt (i: int) =
                match schemaRows with
                | Some rows -> List.tryItem i rows
                | None -> List.tryItem i lambdaInfo.Params |> Option.map (_.Type)
            coIterVerdict env obs typeAt
            |> Option.map (function
                | CoIterExtentArgs (a, b, ea, eb) -> CoIterKernelExtentMismatch (owner, a + 1, Some (b + 1), ea, eb)
                | CoIterExtentBody (a, ea, l) -> CoIterKernelExtentMismatch (owner, a + 1, None, ea, l)
                | CoIterNameArgs (a, b, ha, hb) ->
                    CoIterIndexMismatch ($"kernel operands {a + 1} and {b + 1}", owner,
                                         coIterHeadName ha, coIterHeadName hb, ppExtentOf ha.Extent)
                | CoIterNameBody (a, h, bh) ->
                    CoIterIndexMismatch ($"kernel operand {a + 1} and an array the kernel body fixes", owner,
                                         coIterHeadName h, coIterHeadName bh, ppExtentOf h.Extent))
    do! requireNone kernelCoIterClash
    // HALO-EXTENT AGREEMENT (BL3016, the halo twin of kernelExtentClash).
    // A halo's declared inner extent is written by hand while the array it
    // windows over has its own extent; nothing else ever compares them.
    // The window walk is bounded by the DECLARED extent, so an oversized
    // halo reads past the array's allocation (access violation) and an
    // undersized one silently emits fewer windows -- a wrong answer with
    // no symptom. Literal-vs-literal only, here: a runtime operand extent
    // (a group count) is guarded by the emitted runtime check in
    // genApplyCombinator's haloExtentGuards instead.
    //
    // A window read is `A(w(o))`: the index arg is an application whose
    // HEAD carries a "__halowin|" tag (the same shape Lowering's
    // window-read arm keys on). The declared extent is recovered from the
    // operand slot: the slot's extent is the interior-SHRUNK one, so
    // original = shrunk + shrink, with the shrink re-derived from the
    // tag's offset set (haloShrinkOfTag). Compound-inner halos ("c:") get
    // NO extent entry -- their extent is a runtime mask cardinality -- but
    // they are still walked, for the offset checks that do not need one.
    let haloExtentClash : TypeError option =
        // Is there any halo slot at all? The extent map below is
        // dense-only, so gating the walk on it would skip a
        // compound-only kernel entirely -- which is what let an
        // out-of-reach compound read through.
        let anyHalo =
            arrayTypes
            |> List.collect (_.IndexTypes)
            |> List.exists (fun ix ->
                match ix.Tag with
                | Some tag -> tag.StartsWith haloWinTagPrefix
                | None -> false)
        let haloDeclared =
            arrayTypes
            |> List.collect (_.IndexTypes)
            |> List.choose (fun ix ->
                match ix.Tag with
                | Some tag when tag.StartsWith (haloWinTagPrefix + "d:") ->
                    // N = the window's forward demand over the whole
                    // shrunk output, M + Shrink.
                    (match tryEvalIntIR ix.Extent, haloAccessOfTag tag with
                     | Some shrunk, Some h -> Some (tag, snd (haloDemand h (0L, shrunk)))
                     | _ -> None)
                | _ -> None)
            // The tag encodes inner NAME + offsets, not the extent, so two
            // anonymous halos with the same offsets but different extents
            // share one tag. Ambiguous -- drop the tag (fail-open) rather
            // than check one window against the other's extent.
            |> List.groupBy fst
            |> List.choose (fun (tag, entries) ->
                match entries |> List.map snd |> List.distinct with
                | [ n ] -> Some (tag, n)
                | _ -> None)
            |> Map.ofList
        // THE SLOT OF A WINDOW (K10 finding F9, ledger G351): a tag the map
        // above dropped (two anonymous halos with the same offsets and
        // different extents) is resolved by the window's PARAMETER instead --
        // when the kernel takes one scalar parameter per slot, in slot order
        // (an outer product or zip of rank-1 halos), the read `B(v(1))` names
        // v, so it is judged against v's own slot. Before, both reads went
        // unchecked: an oversized one read past its array (BL8006 at run
        // time) and an undersized one silently emitted fewer windows. Only a
        // tag the map dropped is resolved this way, so every program the map
        // judged is judged exactly as before.
        let slotDeclaredByParam : Map<int, int64> =
            let slots = arrayTypes |> List.collect (_.IndexTypes)
            if slots.Length <> lambdaInfo.Params.Length then Map.empty
            else
                List.zip lambdaInfo.Params slots
                |> List.choose (fun (prm, ix) ->
                    match ix.Tag with
                    | Some tag when tag.StartsWith (haloWinTagPrefix + "d:") && not (haloDeclared.ContainsKey tag) ->
                        (match tryEvalIntIR ix.Extent, haloAccessOfTag tag with
                         | Some shrunk, Some h -> Some (prm.VarId, snd (haloDemand h (0L, shrunk)))
                         | _ -> None)
                    | _ -> None)
                |> Map.ofList
        if not anyHalo then None
        else
            // A window read's tag and, when the offset is a literal
            // (`w(1)`, `w(-1)`), the offset itself. BOTH inner kinds:
            // dense ("d:") and compound ("c:"). The reach check below
            // applies to each -- over a compound inner the ordinal walks
            // the PRESENT cells, and the interior is shrunk by the same
            // reach, so an out-of-reach offset runs off the rank table
            // exactly as the dense one runs off the pool. The two
            // literal shapes are the ones Lowering recognizes
            // (src/Lowering.fs, the window-read arm).
            let haloReadOfArg (arg: TypedExpr) : (string * int option * int option) option =
                match arg.Kind with
                | TExprApp (f, offArgs) ->
                    (match env.Shared.Subst.Resolve f.Type with
                     | IRTIdxTagged (_, IRefNamed t) when t.StartsWith haloWinTagPrefix ->
                         let lit =
                             match offArgs |> List.map throughFixedLiteral with
                             | [ { Kind = TExprLit (LitInt k) } ] -> Some (int k)
                             | [ { Kind = TNegIntLit k } ] -> Some (int -k)
                             | _ -> None
                         // the window parameter the read names, if it is one
                         let windowParam =
                             match f.Kind with
                             | TExprVar (_, vid, _) when slotDeclaredByParam.ContainsKey vid -> Some vid
                             | _ -> None
                         Some (t, lit, windowParam)
                     | _ -> None)
                | _ -> None
            let checkSite (arr: TypedExpr) (args: TypedExpr list) : TypeError option =
                let targetName =
                    match arr.Kind with
                    | TExprVar (n, _, _) -> n
                    | _ -> "<array>"
                match env.Shared.Subst.Resolve arr.Type with
                | ArrayElem at when args.Length <= at.IndexTypes.Length ->
                    args
                    |> List.mapi (fun d a -> (d, a))
                    |> List.tryPick (fun (d, a) ->
                        match haloReadOfArg a with
                        | None -> None
                        | Some (tag, lit, windowParam) ->
                            // BL4019 first: a literal offset outside the
                            // declared REACH reads past the pool whatever
                            // the extents say. The reach is [min, max]
                            // over the declared offsets and 0 -- the
                            // interior shrink covers that whole span
                            // (haloShrinkOfTag), so an unlisted offset
                            // INSIDE it (`w(1)` under `[-2, 0, 2]`, `w(0)`
                            // under `[-2, -1]`) is safe and stays legal.
                            //
                            // A COMPOUND inner additionally needs its
                            // offset to be a literal at all: the neighbor
                            // is the (center + o)-th PRESENT cell, whose
                            // coordinate comes from the rank table, and
                            // nothing proves a runtime offset in reach.
                            // Lowering used to discover that with a bare
                            // `failwith` (an internal-error shape for a
                            // user mistake); refuse it here instead, in
                            // the same family as the non-static offset
                            // set (loops/075).
                            let outside =
                                match lit, haloAccessOfTag tag with
                                | Some o, Some h when not (haloOffsetInReach h o) ->
                                    Some (HaloOffsetOutsideSet (o, h.Offsets, targetName))
                                | None, Some h when h.IsCompound ->
                                    let set = h.Offsets |> List.map string |> String.concat ", "
                                    Some (HaloFormErr $"halo window read over a masked domain: the offset must be an integer literal (one of [{set}], e.g. w(0)). Over a CompoundIdx inner the window walks the PRESENT cells, so the neighbor's coordinate is looked up in the rank table -- a runtime offset cannot be shown to stay inside the interior the way a dense ordinal can.")
                                | _ -> None
                            match outside with
                            | Some e -> Some e
                            | None ->
                                let declaredOpt =
                                    match Map.tryFind tag haloDeclared with
                                    | Some declared -> Some declared
                                    | None -> windowParam |> Option.bind (fun vid -> Map.tryFind vid slotDeclaredByParam)
                                match declaredOpt with
                                | Some declared ->
                                    (match tryEvalIntIR (at.IndexTypes[d].Extent) with
                                     | Some actual when actual <> declared ->
                                         Some (HaloExtentMismatch (declared, d + 1, targetName, actual))
                                     | _ -> None)
                                | None -> None)
                | _ -> None
            let rec walk (e: TypedExpr) : TypeError option =
                let self =
                    match e.Kind with
                    | TExprIndex (arr, args, _) -> checkSite arr args
                    | TExprApp (f, args) when (match env.Shared.Subst.Resolve f.Type with ArrayElem _ -> true | _ -> false) ->
                        checkSite f args
                    | _ -> None
                match self with
                | Some _ -> self
                | None -> typedExprChildren e |> List.tryPick walk
            walk lambdaInfo.Body
    do! requireNone haloExtentClash
    let! applied = buildApplyBodyUnits env
                       { ApplyOperands.Arrays = arrays; ApplyOperands.Identities = identities
                         ApplyOperands.ArrayTypes = arrayTypes; ApplyOperands.SharedIndexTypes = sharedIndexTypes
                         ApplyOperands.LambdaInfo = lambdaInfo; ApplyOperands.Loop = tLoop; ApplyOperands.Kernel = tKernel
                         ApplyOperands.IsReynolds = isReynolds; ApplyOperands.IsReynoldsAntisym = isReynoldsAntisym }
                       applyGroups
                       { ApplyKernelShape.KernelInputRanks = kernelInputRanks
                         ApplyKernelShape.GridArrayTypes = gridArrayTypes; ApplyKernelShape.KernelTDims = kernelTDims
                         ApplyKernelShape.KernelSignParities = kernelSignParities; ApplyKernelShape.States = states
                         ApplyKernelShape.TriLevels = triLevels; ApplyKernelShape.KernelOutputRank = kernelOutputRank
                         ApplyKernelShape.Speedup = speedup }
                       paramIds
    return applied
}

/// Is `vid` -- the open type of a kernel's value -- the element of an array parameter of a lambda AROUND the kernel?
/// Whatever the kernel read to reach the cell, its number type is that array's, which the outer application decides.
and isEnclosingParamCell (env: TypeEnv) (vid: int) : bool =
    let rootOf (t: IRType) = match IR.stripUnits (env.Shared.Subst.Resolve t) with IRTInfer root -> Some root | _ -> None
    let source = match env.Shared.Subst.GetDerived vid with Some (src, ElementOf) -> rootOf (IRTInfer src) | _ -> None
    env.LambdaParamVars |> List.exists (List.exists (fun p ->
        match IR.stripUnits (env.Shared.Subst.Resolve (IRTInfer p)) with
        | ArrayElem array -> rootOf array.ElemType = Some vid
        | IRTInfer root -> source = Some root
        | _ -> false))

/// Is `vid` -- the open type of this kernel's value -- the type of an
/// unannotated parameter of a lambda AROUND the kernel, and does the value read
/// none of the kernel's own parameters? (A value over both, `lambda(j) -> i + j`,
/// takes the left operand's variable while both are open: it says nothing of
/// where the value comes from, and keeps the operand's element. A condition
/// chooses a value and is no part of it. A part of the value that is typed, and leaves
/// the element that parameter is hinted with as it is, says nothing either: the value of
/// `a + Float64(t)` over Float64 cells `a` is a's.)
/// Is the open variable the value of an application whose head is still open (SharedTables.PendingArrowApps), or
/// computed from one: `a(i, j)` where `a` is the parameter of a lambda bound to a name? What reaches `a` decides it.
and awaitsApplication (env: TypeEnv) (vid: int) : bool =
    let subst = env.Shared.Subst
    let results =
        env.Shared.PendingArrowApps |> Seq.choose (fun app ->
            match IR.stripUnits (subst.Resolve app.Result) with
            | IRTInfer r -> Some r
            | _ -> None)
        |> Set.ofSeq
    let rec from (fuel: int) (v: int) =
        results.Contains v
        || (fuel > 0 && subst.GetElemCastSources v @ subst.GetDerivedSources v
                        |> List.exists (fun s ->
                            match IR.stripUnits (subst.Resolve (IRTInfer s)) with
                            | IRTInfer leaf -> from (fuel - 1) leaf
                            | _ -> false))
    not results.IsEmpty && from 16 vid

and returnsEnclosingParam (env: TypeEnv) (lambdaInfo: TypedLambdaInfo) (vid: int) : bool =
    let own = lambdaInfo.Params |> List.map (_.VarId) |> Set.ofList
    // (any reference outside an `if` condition answers "reads it", which is the operand's element, as before)
    // (a program with units: the answer is that parameter's unit too, `sin(w * t)`'s is not)
    let keepsHinted (e: TypedExpr) =
        Map.isEmpty env.Units
        && env.Shared.Subst.GetElemHint vid |> Option.exists (fun h -> partnerKeepsElem env.Shared.Subst h e)
    // (a block is its last expression: what a `let` of it reads counts where the name is read, G1075)
    let rec readsOwn (own: Set<IRId>) (e: TypedExpr) : bool =
        match e.Kind with
        | _ when keepsHinted e -> false
        | TExprVar (_, v, _) -> own.Contains v
        | TExprIf (_, a, b) -> readsOwn own a || readsOwn own b
        | TExprLet (_, id, value, body) -> readsOwn (if readsOwn own value then Set.add id own else own) body
        | TExprBlock (stmts, Some last) when stmts |> List.forall _.IsTStmtLet ->
            let own =
                stmts |> List.fold (fun own stmt ->
                    match stmt with
                    | TStmtLet b when readsOwn own b.Value ->
                        b.SubBindings |> List.fold (fun s (_, id, _) -> Set.add id s) (Set.add b.VarId own)
                    | _ -> own) own
            readsOwn own last
        | _ -> typedExprChildren e |> List.exists (readsOwn own)
    env.LambdaParamVars |> List.exists (List.exists (fun p ->
        match IR.stripUnits (env.Shared.Subst.Resolve (IRTInfer p)) with
        | IRTInfer v -> v = vid
        | _ -> false))
    && not (readsOwn own lambdaInfo.Body)

and buildApplyBodyUnits (env: TypeEnv) (applyOps: ApplyOperands) (applyGroups: ApplyGroups) (kernelShape: ApplyKernelShape) (paramIds: Set<IRId>) : TypeResult<TypedExpr> = typed {
    let { ApplyOperands.Arrays = arrays; ApplyOperands.Identities = identities
          ApplyOperands.ArrayTypes = arrayTypes; ApplyOperands.SharedIndexTypes = sharedIndexTypes
          ApplyOperands.LambdaInfo = lambdaInfo; ApplyOperands.Loop = tLoop; ApplyOperands.Kernel = tKernel
          ApplyOperands.IsReynolds = isReynolds; ApplyOperands.IsReynoldsAntisym = isReynoldsAntisym } = applyOps
    let { ApplyGroups.IterGroups = iterGroups; ApplyGroups.AntisymStorageGroups = antisymStorageGroups } = applyGroups
    let { ApplyKernelShape.KernelInputRanks = kernelInputRanks
          ApplyKernelShape.GridArrayTypes = gridArrayTypes; ApplyKernelShape.KernelTDims = kernelTDims
          ApplyKernelShape.KernelSignParities = kernelSignParities; ApplyKernelShape.States = states
          ApplyKernelShape.TriLevels = triLevels; ApplyKernelShape.KernelOutputRank = kernelOutputRank
          ApplyKernelShape.Speedup = speedup } = kernelShape
    // After param-type unification, inference variables that flowed into
    // the body's TExprIndex sites may now resolve to nominally-tagged
    // types (e.g., `r` in `lambda(r) -> by_country(r)` is unified with
    // the iterated array's elem type `Nat<RegionIdx>`). Re-run the tag
    // check across the body so cross-tag indexing through kernel
    // parameters surfaces as a real type error rather than silently
    // typechecking. See revalidateBodyTagChecks for rationale.
    // (F2: and a field read / tuple projection of a parameter the body
    // typed while it was open takes the field's type now, before the
    // output cells are read off the kernel's return.)
    settleOpenProjections env lambdaInfo.Body
    do! revalidateBodyTagChecks env lambdaInfo.Body
    // Unit-only second pass over the kernel body, now that the params
    // are bound to the input element types (see kernelBodyUnits). The
    // computed signature replaces whatever annotation the return type
    // resolution leaked, and op mismatches inside the body reject here.
    // NESTED-APPLY DEFERRAL, the array sibling of the scalar OpMath
    // deferral. This apply may itself be nested inside an enclosing lambda
    // body that is STILL being inferred (`lambda(w) -> { let e =
    // exp <@> (i * w * ts); ... }`): our params have just unified with the
    // operands' element types, but every unit reachable from here was
    // computed while the ENCLOSING param was an unresolved infer var
    // contributing no units, so a signature judged now can be exactly the
    // dimensioned capture's own even when the product cancels. Defer the
    // REJECTION (never an acceptance) to the enclosing kernel's own second
    // pass, whose TExprApply arm rechecks this map with the outer params
    // bound and the enclosing kernel-local lets modelled in `bound`.
    //
    // Staleness reaches this apply by three routes, and the trigger is the
    // SHARED provisional-units predicate because only it sees all three:
    // an operand that is itself provisional; a LET-BOUND operand, a bare
    // var with no children, so a plain node walk never reaches the
    // unresolved param inside its defining expression; and a CAPTURE read
    // by the kernel body (`let w = 2.0 * f; ts <@> lambda(t) ->
    // sin(w * t)`), where every operand is fully resolved and only `w` is
    // stale. `typedExprHasProvisionalUnits` chases lets, so routes 2 and 3
    // are visible from the operands and the kernel body alike -- this is
    // the same predicate the scalar OpMath deferral uses, deliberately, so
    // the next manifestation of this shape has one place to be fixed.
    //
    // Second condition: defer only when pass 2 can actually RE-MODEL this
    // apply -- a lambda kernel (reynolds peeled) whose arity matches the
    // operand count, which is exactly what `nestedApplyElemUnits` handles.
    // Anything it would answer "no claim" for is judged here and now, so a
    // deferral cannot decay into silent acceptance. (The scalar site needs
    // no such condition: pass 2's TExprUnaryOp arm re-models every scalar
    // OpMath node unconditionally.) The one loss is the seam Theme C
    // already documents: a lambda that is never `<@>`-applied runs no
    // second pass at all.
    let pass2CanRemodel =
        let rec kernelLambda (k: TypedExpr) =
            match k.Kind with
            | TExprLambda li -> Some li
            | TExprReynolds (inner, _) -> kernelLambda inner
            | _ -> None
        match kernelLambda tKernel with
        | Some li -> li.Params.Length = arrays.Length
        | None -> false
    // LAZY, and asked last: the predicate chases every let-bound operand
    // into its defining expression, so evaluating it eagerly at EVERY apply
    // (each elementwise `A op B` is one) walked the whole history of a
    // chain of lifted bindings per binding -- exponential in the chain's
    // depth (examples/physics/29 spent 210 s here). It only matters on the
    // rejection path.
    let operandsProvisional =
        lazy ((arrays |> List.exists (typedExprHasProvisionalUnits env))
              || typedExprHasProvisionalUnits env lambdaInfo.Body)
    do! (match kernelOperands env lambdaInfo.Params.Length arrays with
         | Some operands ->
             plainParamsMeet env Map.empty lambdaInfo.Params (operands |> List.map (fun a -> UnitLeaf (carriedUnits env a.Type |> Option.filter (fun u -> not u.Open)))) lambdaInfo.Body
         | None -> Ok ())
    let! bodyUnits =
        match kernelBodyUnits env Map.empty lambdaInfo.Body with
        | Error _ when env.InLambdaBody && pass2CanRemodel && operandsProvisional.Value -> Ok None
        | r -> r
    // Infer output element type from kernel return type, falling back to input arrays.
    // Returns IRType (Phase B2). Primitives are wrapped IRTScalar.
    let restampScalar (t: IRType) =
        match IR.stripUnits t with
        | IRTScalar _ as bare ->
            match bodyUnits with
            | Some u -> IRTUnitAnnotated (bare, u)
            | None -> bare
        | _ -> t
    // Post-unification COMPLEX re-stamp: the kernel body was typed while
    // its params were unresolved, so scalar promotion collapsed
    // prematurely to real (`lambda(z) -> z * 2.0` over a complex array
    // stamped Float64 because z hadn't unified with Complex128 yet). Now
    // that params ARE unified, redo the promotion bottom-up. Conservative:
    // re-stamps ONLY when recomputed is complex and stamped is real --
    // and (R18) when an intrinsic over an INTEGER operand widened.
    // Set when such an intrinsic was re-stamped Float64, so adoptBodyElem
    // may adopt the floating return.
    let intMathWidened = ref false
    // Set when the whole body is a real intrinsic of a Float32, stamped Float32.
    let float32Whole = ref false
    let restampedBody =
        let elemOfType (ty: IRType) : ElemType option =
            match IR.stripUnits (env.Shared.Subst.Resolve ty) with
            | IRTScalar et -> Some et
            | _ -> None
        let isComplexElem = function ETComplex64 | ETComplex128 -> true | _ -> false
        let isRealScalar = function
            | Some (ETFloat32 | ETFloat64 | ETInt32 | ETInt64 | ETNat32 | ETNat64) -> true
            | _ -> false
        // Upgrade a node's scalar type, preserving a unit-annotation wrapper.
        let withElem (node: TypedExpr) (et: ElemType) : TypedExpr =
            let newTy =
                match node.Type with
                | IRTUnitAnnotated (_, u) -> IRTUnitAnnotated (IRTScalar et, u)
                | _ -> IRTScalar et
            { node with Type = newTy }
        // Upgrade `node` iff its stamp is a real scalar and `computed` is
        // complex; otherwise keep it (byte-identical for real kernels).
        let maybeUpgrade (node: TypedExpr) (computed: ElemType option) : TypedExpr =
            match computed, elemOfType node.Type with
            | Some ce, cur when isComplexElem ce && isRealScalar cur -> withElem node ce
            // R18: the INTEGER alias of a real intrinsic's result. A
            // deferred intrinsic over an unresolved operand is typed AT
            // the operand's own variable (the complex arm of the scalar
            // rule needs that), so once the parameter unifies with an
            // integer element every node over the intrinsic's value --
            // a negation, arithmetic between two of them, a let, an if,
            // the kernel's return -- reads the INTEGER, while the scalar
            // rule (formalism 2.4: an integer operand widens to double)
            // gives Float64. A node stamped integer whose recomputed
            // operands are floating is exactly that alias: adopt the
            // floating element (an integer-valued node over floating
            // operands has no other source).
            | Some ((ETFloat32 | ETFloat64) as fe), Some (ETInt32 | ETInt64 | ETNat32 | ETNat64) -> withElem node fe
            | _ -> node
        // Let-bound values whose stamp the walk changed: a reference to
        // the binding reads the new element (`{ let e = exp(v); e }`).
        let restampedLets = System.Collections.Generic.Dictionary<IRId, ElemType>()
        let rec walk (t: TypedExpr) : TypedExpr =
            match t.Kind with
            | TExprVar (_, vid, _) when restampedLets.ContainsKey vid ->
                maybeUpgrade t (Some (restampedLets[vid]))
            | TExprBinOp (bmode, ((OpAdd | OpSub | OpMul | OpDiv | OpCaret | OpMinMax) as bop), l, r) ->
                let l2, r2 = walk l, walk r
                let node = { t with Kind = TExprBinOp (bmode, bop, l2, r2) }
                match elemOfType l2.Type, elemOfType r2.Type with
                | Some le, Some re ->
                    match IR.promoteElemType le re with
                    | Some pe when isComplexElem pe -> maybeUpgrade node (Some pe)
                    // R18: both operands floating after the re-stamp, node
                    // stamped INTEGER -- the integer alias (see
                    // maybeUpgrade). Guarded on the integer stamp so it
                    // never shadows the complex alias arm below (there a
                    // complex-stamped product of two real `abs` values goes
                    // real; intrinsics/024).
                    | Some ((ETFloat32 | ETFloat64) as pe)
                            when (match le, re, elemOfType node.Type with
                                  | (ETFloat32 | ETFloat64), (ETFloat32 | ETFloat64), Some (ETInt32 | ETInt64 | ETNat32 | ETNat64) -> true
                                  | _ -> false) -> withElem node pe
                    // BOTH operands real after the re-stamp, node stamped
                    // complex: the stamp is a deferred ALIAS, not a
                    // promotion. `abs(w) * abs(w)` over a complex `w`
                    // types each `abs` at w's own variable (the deferred
                    // arm of the scalar `abs` rule), so the product
                    // unified two aliases of w and resolved to w's
                    // Complex128 -- while the abs arm below corrects both
                    // operands to Float64. Arithmetic on two real
                    // operands is real: adopt the promotion.
                    | Some pe when (match elemOfType node.Type with
                                    | Some ne -> isComplexElem ne
                                    | None -> false) -> withElem node pe
                    | _ -> node
                | _ -> node
            | TExprUnaryOp (((OpNeg | OpConj) as uop), e) ->
                let e2 = walk e
                let node = { t with Kind = TExprUnaryOp (uop, e2) }
                match uop, elemOfType e2.Type, elemOfType node.Type with
                // The same alias through a negation: `-abs(w)`.
                | OpNeg, Some ee, Some ne when not (isComplexElem ee) && isComplexElem ne ->
                    withElem node ee
                | _ -> maybeUpgrade node (elemOfType e2.Type)
            | TExprUnaryOp (OpMath name, e) ->
                let e2 = walk e
                let node = { t with Kind = TExprUnaryOp (OpMath name, e2) }
                match name, elemOfType e2.Type with
                // (typed by its operand from the start: Subst.ProjectionVar)
                | "abs", _ -> node
                // Transcendentals preserve a complex operand's type.
                | _, Some ((ETComplex64 | ETComplex128) as ce) ->
                    maybeUpgrade node (Some ce)
                // Deferred REAL operand (see the intrinsic's IRTInfer
                // arm): a real intrinsic of an integer or a Float64 is a Float64.
                | _, Some ((ETInt32 | ETInt64 | ETNat32 | ETNat64 | ETFloat32 | ETFloat64) as oe) ->
                    (match oe with
                     | ETInt32 | ETInt64 | ETNat32 | ETNat64 -> intMathWidened.Value <- true
                     | _ -> ())
                    // (a Float32 cell's is rounded to Float32, formalism 2.4: `exp(x) + x` is one width)
                    (match elemOfType node.Type with
                     | Some ETFloat64 -> node
                     | _ -> withElem node (if oe = ETFloat32 then ETFloat32 else ETFloat64))
                | _ -> node
            | TExprUnaryOp (((OpReal | OpImag) as uop), e) ->
                { t with Kind = TExprUnaryOp (uop, walk e) }
            | TExprUnaryOp (OpCast cname, e) ->
                // A cast's stamp is always its target: never upgrade the
                // node itself; still walk the operand so ITS deferred
                // stamps are corrected. (Legality of a complex operand
                // under a real target is findBadDeferredCast's judgment,
                // not a stamp.)
                let e2 = walk e
                { t with Kind = TExprUnaryOp (OpCast cname, e2) }
            | TExprIf (c, a, b) ->
                let a2, b2 = walk a, walk b
                let node = { t with Kind = TExprIf (c, a2, b2) }
                match elemOfType a2.Type, elemOfType b2.Type with
                // R18: the integer alias only when BOTH arms are floating
                // (an integer arm beside a floating one is a mix, not an
                // alias, and keeps its stamp).
                | Some ((ETInt32 | ETInt64 | ETNat32 | ETNat64)), _ | _, Some ((ETInt32 | ETInt64 | ETNat32 | ETNat64)) ->
                    (match elemOfType a2.Type, elemOfType b2.Type with
                     | Some le, Some re when isComplexElem le || isComplexElem re ->
                         maybeUpgrade node (IR.promoteElemType le re)
                     | _ -> node)
                | Some le, Some re -> maybeUpgrade node (IR.promoteElemType le re)
                | _ -> node
            | TExprLet (name, vid, value, body) ->
                let v2 = walk value
                // R18: a value the walk re-stamped (an intrinsic over an
                // integer operand) is read at its new element below.
                (match elemOfType value.Type, elemOfType v2.Type with
                 | Some (ETInt32 | ETInt64 | ETNat32 | ETNat64), Some ((ETFloat32 | ETFloat64) as fe) -> restampedLets[vid] <- fe
                 | _ -> ())
                let b2 = walk body
                let node = { t with Kind = TExprLet (name, vid, v2, b2) }
                maybeUpgrade node (elemOfType b2.Type)
            // A kernel body BLOCK: its plain lets carry their own declared
            // type, so an R18 re-stamp of a let's value re-stamps the
            // binding too (`{ let e = exp(v); e }`); every other statement
            // is walked as it is.
            // Untouched (as before R18) unless an intrinsic over an integer
            // operand widened inside it.
            | TExprBlock (stmts, final) ->
                let widenedBefore = intMathWidened.Value
                intMathWidened.Value <- false
                let stmts2 =
                    stmts |> List.map (fun st ->
                        match st with
                        | TStmtLet tb when tb.SubBindings.IsEmpty ->
                            let v2 = walk tb.Value
                            (match elemOfType tb.Value.Type, elemOfType v2.Type with
                             | Some (ETInt32 | ETInt64 | ETNat32 | ETNat64), Some ((ETFloat32 | ETFloat64) as fe) ->
                                 restampedLets[tb.VarId] <- fe
                                 TStmtLet { tb with Value = v2; Type = (withElem { v2 with Type = tb.Type } fe).Type }
                             | _ -> st)
                        | other -> other)
                let final2 = final |> Option.map walk
                let widenedHere = intMathWidened.Value
                intMathWidened.Value <- widenedBefore || widenedHere
                if not widenedHere then t
                else
                    let node = { t with Kind = TExprBlock (stmts2, final2) }
                    (match final2 with
                     | Some f -> maybeUpgrade node (elemOfType f.Type)
                     | None -> node)
            | _ -> t
        match walk lambdaInfo.Body with
        // `floor` given by name (`floor <@> xs`, `floor(xs)`) was typed with no word of its cells: over Float32 ones
        // its value is a Float32 (formalism 2.4). The whole body only: a literal beside it has taken its own width.
        | { Kind = TExprUnaryOp (OpMath _, x) } as body
                when elemOfType x.Type = Some ETFloat32 && elemOfType body.Type = Some ETFloat64 ->
            float32Whole.Value <- true
            withElem body ETFloat32
        | body -> body
    // The re-stamped body overrides the resolved return type in BOTH
    // directions.
    //   real -> complex: the collapse hit the return type too (the body was
    //     typed while its params were unresolved).
    //   complex -> real: the four complex -> real intrinsics. `abs <@>
    //     complexArray` eta-expands to lambda(__k) -> abs(__k), and the
    //     scalar `abs` arm types a deferred operand's application AT the
    //     operand's own type var -- which is the lambda's return-type var.
    //     Unifying the param with Complex128 therefore made the RESOLVED
    //     return complex, so `abs` came out complex-with-zero-imag and
    //     propagated into every downstream binding. The walk above already
    //     corrected the body node to its real answer; adopt it. Narrow on
    //     purpose: only when the body's TOP node is one of those four
    //     intrinsics applied to a complex operand, or real arithmetic /
    //     negation over one (two aliased `abs` stamps multiplied together
    //     resolved complex the same way: `abs(w) * abs(w)`).
    let adoptBodyElem (r: IRType) =
        let isRealStamp (t: TypedExpr) =
            match IR.stripUnits (env.Shared.Subst.Resolve t.Type) with
            | IRTScalar (ETFloat32 | ETFloat64 | ETInt32 | ETInt64 | ETNat32 | ETNat64) -> true
            | _ -> false
        // One of the four complex -> real intrinsics over a complex
        // operand, or real arithmetic over one (the walk's alias arms:
        // `abs(w) * abs(w)`, `-abs(w)`), whose re-stamp is real.
        let rec complexToReal (t: TypedExpr) =
            match t.Kind with
            | TExprUnaryOp ((OpMath "abs" | OpReal | OpImag | OpArg), operand) ->
                (match IR.stripUnits (env.Shared.Subst.Resolve operand.Type) with
                 | IRTScalar (ETComplex64 | ETComplex128) -> true
                 | _ -> false)
            | TExprBinOp (_, (OpAdd | OpSub | OpMul | OpDiv | OpCaret), l, rr) ->
                isRealStamp t && isRealStamp l && isRealStamp rr
                && (complexToReal l || complexToReal rr)
            | TExprUnaryOp (OpNeg, e) -> isRealStamp t && complexToReal e
            | _ -> false
        let bodyIsComplexToReal = complexToReal restampedBody
        match IR.stripUnits r, IR.stripUnits restampedBody.Type with
        | IRTScalar (ETFloat32 | ETFloat64 | ETInt32 | ETInt64 | ETNat32 | ETNat64), (IRTScalar (ETComplex64 | ETComplex128) as ct) -> ct
        | IRTScalar (ETComplex64 | ETComplex128), (IRTScalar (ETFloat32 | ETFloat64) as rt) when bodyIsComplexToReal -> rt
        // R18: integer -> real. A real intrinsic over an INTEGER operand
        // is Float64 (formalism 2.4; the scalar rule's answer), and the
        // return var resolved integer only through the deferred alias
        // (maybeUpgrade above). `exp(A)` over an Int64 array lifts to
        // this kernel, as do `method_for(A) <@> exp`, `exp <@> A` and
        // `lambda(v) -> exp(v)`: one answer for all of them.
        | IRTScalar (ETInt32 | ETInt64 | ETNat32 | ETNat64), (IRTScalar (ETFloat32 | ETFloat64) as rt) when intMathWidened.Value -> rt
        | IRTScalar ETFloat64, (IRTScalar ETFloat32 as rt) when float32Whole.Value -> rt
        | _ -> r
    let! tupleMembers =
        if (memberTypes env lambdaInfo.ReturnType).IsNone then Ok None
        else
            match tupleUnits env Map.empty lambdaInfo.Body with
            | Error _ when env.InLambdaBody && pass2CanRemodel && operandsProvisional.Value -> Ok None
            | members -> members
    let outputElemType =
        let resolved = adoptBodyElem (env.Shared.Subst.Resolve(lambdaInfo.ReturnType))
        match resolved with
        | IRTScalar _ as t -> restampScalar t                  // stamp walk-computed units
        // already IRType; a unit the first pass left open is the one the walk computed
        | ArrayElem arr ->
            (match env.Shared.Subst.Resolve arr.ElemType, bodyUnits with
             | (IRTUnitAnnotated (_, u) as cell), Some _ when u.Open -> restampScalar cell
             | (IRTTuple _ as cell), _ -> tupleMembers |> Option.map (fun tree -> stampMembers env tree cell) |> Option.defaultValue cell
             | _ -> arr.ElemType)
        | IRTUnitAnnotated (IRTScalar _, _) as t -> restampScalar t
        // a cell of `a: T<meters>^1`: the signature's variable, kept as below (gap G948)
        | IRTUnitAnnotated (inner, _) as t
                when (match IR.stripUnits (env.Shared.Subst.Resolve inner) with
                      | IRTInfer vid -> env.Shared.Subst.IsPolymorphicId vid || returnsEnclosingParam env lambdaInfo vid || isEnclosingParamCell env vid
                      | _ -> false) ->
            (match bodyUnits with
             | Some u -> IRTUnitAnnotated (IR.stripUnits (env.Shared.Subst.Resolve inner), u)
             | None -> t)
        | IRTNamed _ as t -> t                                 // struct/sum rows: Array<Struct> output
        // tuple rows: Array<(..,..)> output, each member a number with the unit the walk computes for it
        | IRTTuple _ as t ->
            tupleMembers |> Option.map (fun tree -> stampMembers env tree t) |> Option.defaultValue t
        // AN HM-POLYMORPHIC RETURN SURVIVES THE FALLBACK. A kernel that
        // reads a captured generic array (`lambda(k) -> a(k)` with
        // `a: Array<T like Idx<n>>`) types its body as the SIGNATURE var
        // `T`, which is unresolved on purpose -- monomorphization fills it
        // per call site. The fallback below would overwrite it with the
        // ITERATED array's element type, and when the iteration is a
        // `range<I>` those elements are `Nat<I>`: the map's output was
        // typed as the LOOP INDEX rather than what the body reads.
        // Measured on stdlib/plot.blade's decimation ladder, where the
        // helpers carry a `* 1.0` for exactly this reason -- which is also
        // why an integer grid used to decimate to floating-point JSON.
        // Only MARKED vars are kept: an ordinary unconstrained var is
        // monomorphic by construction and still takes the fallback.
        | IRTInfer vid when env.Shared.Subst.IsPolymorphicId vid -> resolved
        // The same for an ENCLOSING LAMBDA'S parameter (gap G566): the value of
        // `method_for(range<I>) <@> lambda(i) -> v` inside `lambda(v) -> ..` is
        // v's, whose type the outer application decides later. The fallback
        // typed it as the loop index of `range<I>`, and v beside it was refused
        // as an index value beside a Float64 (BL3020).
        // Its number type is that parameter's; its unit need not be (`cos(w * t)` over the cells `t`, for a `w` made of
        // the parameter): in a program with units it is open, and the walk of the outer body decides it.
        // ...or a projection of one (`lambda(v) -> real(v)` over a row whose cells are open): its cells are the part's.
        // (or a cell of one, `lambda(b: T^1) -> method_for(range<I>) <@> lambda(j) -> b(j)`: met with G1121)
        | OpenVar vid when returnsEnclosingParam env lambdaInfo vid
                           || not (env.Shared.Subst.ShapeSources vid).IsEmpty
                           || isEnclosingParamCell env vid
                           // ...or what an open parameter of a lambda around this one answers (`lambda(a) -> .. a(i, j)`)
                           || awaitsApplication env vid ->
            if Map.isEmpty env.Units then resolved else IR.unitAnnotate (IRTInfer vid) unitOpen
        // The kernel's value is a halo window read (`lambda(w) -> w(1)`) that
        // was typed while its window was open and is not settled yet
        // (dischargeArrowApp): over an EnumIdx its cells are the neighbour's
        // value, not the window the fallback below would answer.
        | IRTInfer vid when (openLabelWindowRead env vid).IsSome -> (openLabelWindowRead env vid).Value
        // A `Nat<_>` result over values of an integer EnumIdx is the plain
        // integer the parameter was bound to, the written value (formalism
        // 3.10, Zonk.observeKernel): the fallback below would type it as the
        // operand's EnumIdx, whose values are held as positions.
        | IRTIdxTagged (inner, IRefAny) when arrayTypes |> List.exists (feedsEnumKeys env) ->
            env.Shared.Subst.Resolve inner
        // An index or a label of a named type is its own type's, whatever axis
        // is walked: over `range<M, N>` the fallback below typed M's value as
        // N's (gap G992).
        | IRTIdxTagged (_, IRefNamed tag) when not (tag.StartsWith haloWinTagPrefix) -> resolved
        | _ ->
            // Fall back to common element type of input arrays when the
            // return type is unresolved (IRTInfer) or has no
            // element-position meaning.
            let cell = arrayTypes |> List.tryPick (fun at -> Some at.ElemType) |> Option.defaultValue (IRTScalar ETFloat64)
            // A cell still a variable (a row of an outer kernel that is not typed yet, a generic row `x: T<time>^1`)
            // gives its number type; the unit of what the kernel made of it is open, as above.
            match IR.stripUnits (env.Shared.Subst.Resolve cell) with
            | IRTInfer v when not (Map.isEmpty env.Units) -> IR.unitAnnotate (IRTInfer v) unitOpen
            | _ -> restampScalar cell
    // A kernel CONSUMES an inner dimension when it has an array-typed
    // parameter of rank > 0 (e.g. reduce over a ragged row). A purely
    // elementwise kernel (all scalar params) consumes nothing, so the
    // consumed-dim filter in deduceOutputType must NOT drop ragged/dep
    // inner dims -- they propagate through the elementwise map.
    let kernelConsumesInner = kernelInputRanks |> List.exists (fun r -> r > 0)
    let outputType = deduceOutputType gridArrayTypes identities iterGroups antisymStorageGroups (computeSDimsPerArray gridArrayTypes) kernelTDims outputElemType isReynolds isReynoldsAntisym kernelConsumesInner kernelSignParities env.Shared.Builder

    // Compact-class inheritance (stage 3, unary seam): deduceOutputType's
    // rank-0 elementwise arm hands the input group's compact class to
    // the output VERBATIM. Certify the kernel commutes with that class's
    // mirror involution, or refuse (see compactClassInheritError). A
    // rank > 1 compact record never joins a CROSS-argument axis group,
    // so each belongs to exactly one array/parameter; a consuming
    // position (kernelInputRanks > 0) is skipped since its record is
    // re-tagged TDimension. Under reynolds the wrapper OWNS the output
    // class, so no input producer of an antisymmetric output is in scope.
    let compactInheritErr : TypeError option =
        let inheritedClaims =
            if isReynolds || lambdaInfo.Params.Length <> gridArrayTypes.Length then []
            else
                match outputType with
                | ArrayElem outArr ->
                    let claimed =
                        outArr.IndexTypes
                        // SymWreath joins the filter for the reason spelled
                        // out at compactClassInheritError: an inner '-'
                        // level negates on mirror, so an inherited wreath
                        // class needs the same BL4015 certificate.
                        |> List.filter (fun ix ->
                            ix.Rank > 1
                            && (ix.Symmetry = SymAntisymmetric || ix.Symmetry = SymHermitian
                                || ix.Symmetry = SymWreath))
                        |> List.map (_.Symmetry)
                        |> Set.ofList
                    if Set.isEmpty claimed then []
                    else
                        gridArrayTypes
                        |> List.indexed
                        |> List.collect (fun (i, at) ->
                            if (kernelInputRanks |> List.tryItem i |> Option.defaultValue 0) > 0
                            then []
                            else
                                at.IndexTypes
                                |> List.filter (fun ix ->
                                    ix.Kind = SDimension && ix.Rank > 1
                                    && Set.contains ix.Symmetry claimed)
                                // The level list travels with the class: two
                                // wreath records of the same Symmetry can
                                // need DIFFERENT verdicts (all-'+' needs no
                                // certificate, any '-' does), so distinct-ing
                                // on Symmetry alone would collapse them.
                                |> List.map (fun ix -> (i, ix.Symmetry, orbitLevelsOf ix)))
                        |> List.distinct
                | _ -> []
        if List.isEmpty inheritedClaims then None
        else
            let signResolver (calleeId: IRId) =
                match env.Shared.FuncSignParities.TryGetValue calleeId with
                | true, ps -> Some ps
                | _ -> None
            let signParities =
                Blade.Deduce.deduceSignParities signResolver lambdaInfo.Params restampedBody
            let conjCommutes =
                Blade.Deduce.deduceConjCommutes lambdaInfo.Params restampedBody
            // CO-ITERATION (zip) asks the JOINT question (G16). Every zip
            // operand reads the SAME cell of the one shared record, so the
            // antisymmetric mirror negates them TOGETHER: the output keeps
            // the strict class iff f(-x, -y, ..) = -f(x, y, ..). The
            // per-parameter summaries answer a different question --
            // `x * y` is odd in each argument alone yet jointly EVEN (the
            // product of two antisymmetric arrays is SYMMETRIC, and keeping
            // the strict class negated every mirrored read, silently);
            // `x + y` is odd in neither alone yet jointly ODD (refused
            // before, wrongly). An outer product keeps the per-parameter
            // rule: there each record belongs to one parameter only.
            let jointAntisym =
                if List.isEmpty sharedIndexTypes then None
                else
                    let positions =
                        inheritedClaims
                        |> List.choose (fun (i, cls, _) -> if cls = SymAntisymmetric then Some i else None)
                        |> List.distinct
                    let parms = positions |> List.choose (fun i -> List.tryItem i lambdaInfo.Params)
                    if parms.IsEmpty || parms.Length <> positions.Length then None
                    else Some (parms, Blade.Deduce.deduceJointSignParity signResolver parms restampedBody)
            let jointErr =
                match jointAntisym with
                | Some (_, Blade.Deduce.SOdd) | None -> None
                | Some (parms, verdict) ->
                    let names = parms |> List.map (_.Name) |> String.concat ", "
                    let proved =
                        match verdict with
                        | Blade.Deduce.SEven ->
                            "provably sign-EVEN when its co-iterated antisymmetric operands flip sign TOGETHER (f(-x, -y) = f(x, y): the result is SYMMETRIC)"
                        | _ -> "of UNKNOWN joint sign parity when its co-iterated antisymmetric operands flip sign together"
                    Some (AntisymMapNotOdd (names, proved))
            let inheritedClaims =
                if jointAntisym.IsSome then
                    inheritedClaims |> List.filter (fun (_, cls, _) -> cls <> SymAntisymmetric)
                else inheritedClaims
            if jointErr.IsSome then jointErr else
            inheritedClaims |> List.tryPick (fun (i, cls, lvls) ->
                let pname =
                    match List.tryItem i lambdaInfo.Params with
                    | Some (p: TypedParam) -> p.Name
                    | None -> $"argument {i}"
                compactClassInheritError cls lvls i pname signParities conjCommutes)
    do! requireNone compactInheritErr
    let! applied = buildApplyResult env
                       { ApplyOperands.Arrays = arrays; ApplyOperands.Identities = identities
                         ApplyOperands.ArrayTypes = arrayTypes; ApplyOperands.SharedIndexTypes = sharedIndexTypes
                         ApplyOperands.LambdaInfo = lambdaInfo; ApplyOperands.Loop = tLoop; ApplyOperands.Kernel = tKernel
                         ApplyOperands.IsReynolds = isReynolds; ApplyOperands.IsReynoldsAntisym = isReynoldsAntisym }
                       { ApplyKernelShape.KernelInputRanks = kernelInputRanks
                         ApplyKernelShape.GridArrayTypes = gridArrayTypes; ApplyKernelShape.KernelTDims = kernelTDims
                         ApplyKernelShape.KernelSignParities = kernelSignParities; ApplyKernelShape.States = states
                         ApplyKernelShape.TriLevels = triLevels; ApplyKernelShape.KernelOutputRank = kernelOutputRank
                         ApplyKernelShape.Speedup = speedup }
                       restampedBody adoptBodyElem outputType outputElemType paramIds
    return applied
}

and buildApplyResult (env: TypeEnv) (applyOps: ApplyOperands) (kernelShape: ApplyKernelShape) (restampedBody: TypedExpr) (adoptBodyElem: IRType -> IRType) (outputType: IRType) (outputElemType: IRType) (_paramIds: Set<IRId>) : TypeResult<TypedExpr> = typed {
    let { ApplyOperands.Arrays = arrays; ApplyOperands.Identities = identities
          ApplyOperands.ArrayTypes = arrayTypes; ApplyOperands.SharedIndexTypes = sharedIndexTypes
          ApplyOperands.LambdaInfo = lambdaInfo; ApplyOperands.Loop = tLoop; ApplyOperands.Kernel = tKernel
          ApplyOperands.IsReynolds = isReynolds; ApplyOperands.IsReynoldsAntisym = isReynoldsAntisym } = applyOps
    let { ApplyKernelShape.KernelInputRanks = kernelInputRanks
          ApplyKernelShape.GridArrayTypes = gridArrayTypes; ApplyKernelShape.KernelTDims = kernelTDims
          ApplyKernelShape.KernelSignParities = kernelSignParities; ApplyKernelShape.States = states
          ApplyKernelShape.TriLevels = triLevels; ApplyKernelShape.KernelOutputRank = kernelOutputRank
          ApplyKernelShape.Speedup = speedup } = kernelShape

    let reynoldsSpeedup =
        if isReynolds then
            let r = identities.Length
            if r > 1 then factorial r else 1L
        else 1L

    // The substitution holds the refined param types but
    // `lambdaInfo.Params[i].Type` still holds the original (often
    // IRTInfer) values -- F# records are immutable, and lifted lambdas
    // can get `(double)` parameters where the substitution bound them
    // to `Array<...>`. Rebuild the lambda info with explicitly-resolved
    // param/return types and the body, so the resolved kernel carries
    // refined types directly, independent of downstream zonking.
    let resolvedLambdaInfo =
        { lambdaInfo with
            Params =
                lambdaInfo.Params |> List.map (fun p ->
                    { p with Type = env.Shared.Subst.Resolve p.Type })
            // Record the seam's sign summary so Lowering stamps it onto
            // the lifted IRCallable -- codegen's and the interpreter's
            // deduceWreathTie calls then judge from these same values.
            SignParities = kernelSignParities
            // The complex re-stamp above must flow into the lifted lambda
            // too: with a stale Float64 stamp the lifted C++ function
            // would declare a double return around a std::complex body.
            Body = restampedBody
            ReturnType = adoptBodyElem (env.Shared.Subst.Resolve lambdaInfo.ReturnType) }

    // Store the kernel with resolved types in the typed AST. Lowering
    // walks this typed lambda and emits a lifted IRCallable referenced
    // via IRVar(callable.Id) at the kernel slot.
    let resolvedKernel =
        let lambdaExpr = mkTyped (TExprLambda resolvedLambdaInfo) tKernel.Type
        if isReynolds then mkTyped (TExprReynolds (lambdaExpr, isReynoldsAntisym)) tKernel.Type
        else lambdaExpr

    // Co-iterated records = the leading (nRecords - kernelSliceRank)
    // shared records; the kernel consumes the trailing kernelSliceRank
    // records as a per-iteration slice. One trim serves three shapes:
    // scalar kernel (kR=0, FULL product co-iterated, multi-axis);
    // row-mode kernel (loops/085, kR=1, only outer records co-iterate,
    // inner rides as a rank-1 slice); single packed record (SymIdx,
    // kR=0, walked as its Rank flat canonical levels). Operand shape
    // agreement is enforced where records are collected, so
    // kernelInputRanks.[0] is representative.
    let coIterSharedRecords =
        match sharedIndexTypes with
        | [] -> []
        | full ->
            let kR = kernelInputRanks |> List.tryHead |> Option.defaultValue 0
            let nShared = full.Length - kR
            if nShared <= 0 then [] else full |> List.truncate nShared
    let isCoIter = not (List.isEmpty coIterSharedRecords)
    // For co-iteration, output type spans the co-iterated records (not the
    // operands' outer product) -- PLUS the kernel's T-dimensions, exactly as
    // `deduceOutputType`'s step 4 appends them on the outer-product path.
    //
    // S3, manifestation M-C. This override replaces deduceOutputType's
    // result wholesale, so before S3 it silently dropped the kernel's array
    // return: `method_for(zip(A, B)) <@> lambda(ra, rb) -> ra * rb` came out
    // rank 1 (just the co-iterated Y axis) even though every cell holds a
    // whole X row, and lswosa's `family_spectra` grid came out rank 1
    // Float64 instead of rank 2 Complex128 -- which is why `transpose(grid,
    // [0,1])` reported "axis 1 out of range" and `grid <@> mag2` reported a
    // Complex128/Float64 mismatch one line later. Both are the same missing
    // append. Fresh ids and Kind = TDimension mirror deduceOutputType so the
    // two paths produce structurally identical records.
    let outputType =
        if isCoIter then
            let outputTDims =
                kernelTDims
                |> List.map (fun idx -> { idx with Kind = TDimension; Id = env.Shared.Builder.FreshId() })
            mkArrayArrow (coIterSharedRecords @ outputTDims) outputElemType None
        else outputType
    // G67: a kernel returning a COMPACT array makes every output cell a
    // packed pool (a per-group SymIdx H: `method_for(range<G>) <@>
    // lambda(g) -> group_h(jt(g))` with group_h a `comm` self-contraction).
    // No lane stores that shape -- the C++ extents table is per group
    // (bad_array_new_length at run time), the LLVM lane refuses it, the
    // interpreter's row write panics -- so it is refused HERE, once, before
    // any lane (gap register G67; the grouped compact output is NOT BUILT).
    //
    // BOUNDARY (W4B-C, formalism 7.2 "Zero S-dimensions" / 8.4 step 5):
    // the refusal needs an OUTER ITERATION DIMENSION. A ZERO-LEVEL
    // application -- an `object_for` loop whose kernel consumes every
    // operand WHOLE (no S-dimension on any operand, each operand's rank
    // its parameter's), no co-iteration, no Reynolds -- has no outer cell
    // to hold a pool: `object_for(group_h) <@> jg` IS the call
    // `group_h(jg)`, its value the kernel's packed array. It is lowered to
    // that call HERE, before the refusal and before any lane, so every
    // lane runs the direct call (symmetry/174; the direct-call control is
    // symmetry/144). The predicate is Lowering.isZeroLevelWholeArrayApply's
    // (the scalar zero-level apply, G64) for a compact result; only a
    // compact-returning kernel reaches it, every other result keeps the
    // apply node exactly as before.
    let zeroLevelCompactCall =
        (match tLoop.Kind with TExprObjectFor _ -> true | _ -> false)
        && not (List.isEmpty arrays)
        && not isReynolds
        && not isCoIter
        && (match resolvedKernel.Kind with TExprLambda _ -> true | _ -> false)
        && gridArrayTypes.Length = arrays.Length
        && kernelInputRanks.Length = arrays.Length
        && computeSDimsPerArray gridArrayTypes |> List.forall ((=) 0)
        && List.forall2 (fun (at: IRArrayTypeG<IRExpr>) (k: int) -> k > 0 && (at.IndexTypes |> List.sumBy _.Rank) = k)
               gridArrayTypes kernelInputRanks
    match kernelTDims |> List.tryFind (fun ix -> ix.Symmetry <> SymNone) with
    | Some _ when zeroLevelCompactCall ->
        // A NAMED kernel (`object_for(group_h)`) is called BY NAME -- the
        // direct call itself, so a failure inside it carries exactly the
        // direct call's frames (`at group_h`), not an extra one for the
        // apply's eta-wrapper; an inline lambda kernel is called as the
        // lambda it is.
        // The named kernel reaches here eta-expanded (`lambda(jg) ->
        // group_h(jg)`, etaExpandFunctionKernel): that COMPILER-SYNTHESIZED
        // wrapper -- recognised by its construction, every parameter named
        // `__k<uid>_<position>` with one shared uid, no captures, a body
        // that is exactly the call of the named callee with the
        // parameters in order, the callee's arity the wrapper's -- is
        // reduced back to that callee (its comm / anticomm / omp clauses
        // are the callee's own, surfaced, so nothing of the wrapper's is
        // lost). A USER-written wrapper (`object_for(lambda(jg) ->
        // gfail(jg))`, with or without its own `where` clause, permuted or
        // dropped arguments) is NOT reduced: it is called as the lambda it
        // is, its own frame kept.
        let synthesizedWrapper =
            let ps = resolvedLambdaInfo.Params
            let ms = ps |> List.map (fun p -> System.Text.RegularExpressions.Regex.Match(p.Name, @"^__k(\d+)_(\d+)$"))
            not ps.IsEmpty
            && List.isEmpty resolvedLambdaInfo.Captures
            && ms |> List.forall _.Success
            && (ms |> List.map (fun m -> m.Groups[1].Value) |> List.distinct |> List.length) = 1
            && (ms |> List.mapi (fun i m -> m.Groups[2].Value = string i) |> List.forall id)
        let callee =
            let paramIds = resolvedLambdaInfo.Params |> List.map _.VarId
            match resolvedLambdaInfo.Body.Kind with
            | TExprApp ({ Kind = TExprVar _ } as f, args)
                when synthesizedWrapper
                     && (match env.Shared.Subst.Resolve f.Type with
                         | FuncElem (pts, _) -> pts.Length = paramIds.Length
                         | _ -> false)
                     && args.Length = paramIds.Length
                     && List.forall2 (fun (a: TypedExpr) pid ->
                            match a.Kind with
                            | TExprVar (_, vid, _) -> vid = pid
                            | _ -> false) args paramIds ->
                f
            | _ -> resolvedKernel
        return mkTyped (TExprApp (callee, arrays)) resolvedLambdaInfo.ReturnType
    | Some ix ->
        let cell =
            match ix.Symmetry with
            | SymSymmetric -> "is a packed SymIdx group"
            | SymAntisymmetric -> "is a packed AntisymIdx group"
            | SymHermitian -> "is a packed HermitianIdx group"
            | _ -> "has a compact index group"
        return! Error (RowMapCompactCell cell)
    | None ->
    // G90 (rule group-rowmap v1, docs/plans/plan-group-rowmap-ungroup.md
    // section 3): a map over ONE group_by result whose OUTPUT keeps the
    // group-member axis is a per-group ROW MAP, and its rows must be
    // exactly as long as the group's. That is a TYPE fact, but not one the
    // index records carry: every group_by mints a structurally identical
    // member record (Tag "__group_member", Extent "__groupsz"), unify never
    // compares their ids or extents, and deduceOutputType refreshes every
    // output id -- so an `if` arm, a captured row of the same or another
    // grouping (`g(0)`), or a callee whose abstract return is positional
    // would all LOOK length-preserving. The proof is therefore the
    // kernel's SHAPE, a closed grammar (fail closed):
    //   * an ELEMENT parameter (kernel input rank 0): cell for cell;
    //   * a ROW parameter (rank 1): a spine of SCALAR lets ending in an
    //     elementwise expression whose every array operand is the row
    //     parameter itself (arithmetic / comparisons / unary ops, scalar
    //     partners broadcast) -- `r - reduce(r, (+)) / Float64(extents(r))`.
    // Anything else that keeps the member axis is refused here (before G90
    // every such map died in the C++ emitter with BL7004). A preserved map
    // registers its output OUTER slot as derived from the operand's, so
    // `ungroup(h)` and the group read guards follow it (transitively).
    let groupRowMapErr : TypeError option =
        let isGroupedOperand (at: IRArrayType) =
            match at.IndexTypes with
            | outer :: rest -> outer.IxKind = IxKGroupOuter && rest |> List.exists (fun ix -> ix.IxKind = IxKGroupMember)
            | [] -> false
        let groupShapedOut =
            match IR.stripUnits outputType with
            | ArrayElem oa ->
                (match oa.IndexTypes with
                 | outer :: rest when rest |> List.exists (fun ix -> ix.IxKind = IxKGroupMember) -> Some outer
                 | _ -> None)
            | _ -> None
        match arrayTypes, groupShapedOut with
        | [ at ], Some outOuter when isGroupedOperand at && not isCoIter && resolvedLambdaInfo.Params.Length = 1 ->
            let pid = resolvedLambdaInfo.Params[0].VarId
            // A SCALAR operand, judged STRUCTURALLY: a literal's type is
            // unified with its partner's (the literal-width rule), so beside
            // the row a literal -- and arithmetic over one -- can carry the
            // row's ARRAY type at this seam. Scalars by construction: a
            // literal; a fold, prodsum or extents of a rank-1 operand; a
            // numeric cast, arithmetic or unary op of scalars; a captured name
            // or any other node whose resolved type is a concrete scalar.
            let concreteScalar (t: IRType) =
                match IR.stripUnits (env.Shared.Subst.Resolve t) with
                | IRTScalar _ | IRTIdxTagged _ | IRTNat _ -> true
                | _ -> false
            let rankOne (a: TypedExpr) =
                match a.Kind with
                | TExprVar (_, vid, _) when vid = pid -> true
                | _ ->
                    match IR.stripUnits (env.Shared.Subst.Resolve a.Type) with
                    | ArrayElem at -> at.IndexTypes.Length = 1
                    | _ -> false
            let rec holdsScalarExpr (e: TypedExpr) : bool =
                match (throughFixedLiteral e).Kind with
                | TExprLit _ -> true
                | TExprReduce (a, _, _) | TExprExtents a -> rankOne a
                | TExprProdSum args -> args |> List.forall rankOne
                | TExprBinOp (Elementwise, _, l, r) -> holdsScalarExpr l && holdsScalarExpr r
                | TExprUnaryOp (_, x) -> holdsScalarExpr x
                | TExprApp ({ Kind = TExprVar (n, _, _) }, [ x ])
                    when (match n with
                          | "Float64" | "Float32" | "Int64" | "Int32" | "Nat" | "Nat32" | "Nat64" -> true
                          | _ -> false) -> holdsScalarExpr x
                | TExprVar (_, vid, _) when vid = pid -> false
                | _ -> concreteScalar e.Type
            let rec rowExpr (e: TypedExpr) : bool =
                match e.Kind with
                | TExprVar (_, vid, _) -> vid = pid
                | TExprBinOp (Elementwise, _, l, r) ->
                    (rowExpr l && (rowExpr r || holdsScalarExpr r)) || (holdsScalarExpr l && rowExpr r)
                | TExprUnaryOp (_, x) -> rowExpr x
                // The checker has already lifted `r - s` / `r * r` into an
                // apply over the row (`object_for(k) <@> r`), and an explicit
                // `method_for(r) <@> lambda(x) -> ..` is the same node: a
                // CELLWISE map (every kernel input rank 0, a scalar kernel)
                // whose every operand is itself row-shaped and whose result is
                // rank 1 (co-iteration, never an outer product) is as long as
                // the row.
                | TExprApply info ->
                    not info.Arrays.IsEmpty
                    && info.Arrays |> List.forall rowExpr
                    && info.KernelInputRanks |> List.forall ((=) 0)
                    && info.KernelOutputRank = 0
                    && (match IR.stripUnits (env.Shared.Subst.Resolve e.Type) with
                        | ArrayElem a -> a.IndexTypes.Length = 1
                        | _ -> false)
                // `lambda(r) -> r * 2.0 |> compute`: the pipe binds INTO the
                // lambda, and forcing a row expression is the same row.
                | TExprCompute x -> rowExpr x
                | _ -> false
            let rec spine (e: TypedExpr) : bool =
                match e.Kind with
                | TExprLet (_, _, v, b) -> holdsScalarExpr v && spine b
                | TExprBlock (stmts, Some fe) ->
                    stmts |> List.forall (fun s ->
                        match s with
                        | TStmtLet b -> b.SubBindings.IsEmpty && holdsScalarExpr b.Value
                        | _ -> false)
                    && spine fe
                | TExprCompute x -> spine x
                | _ -> rowExpr e
            let rank = kernelInputRanks |> List.tryHead |> Option.defaultValue (-1)
            // An ELEMENT kernel must return a scalar: one that returns a row
            // (`lambda(e) -> g(0) * 2.0`, the element unused) adds axes.
            let admitted = (rank = 0 && List.isEmpty kernelTDims) || (rank = 1 && spine resolvedLambdaInfo.Body)
            if not admitted then
                Some (IndexSpaceErr "a per-group row map over a group_by result must return a row exactly as long as its group (G90, group-rowmap v1): its kernel takes one ELEMENT, or takes the ROW and returns an elementwise expression of that row and scalars, after scalar lets (`lambda(r) -> r - reduce(r, (+)) / Float64(extents(r))`). This kernel's result keeps the group-member axis without that proof (an `if` choosing a row, a row of a captured grouped array, a call or a nested map returning a row); reduce the row to a scalar, or map the values before grouping")
            else
                let srcOuter = at.IndexTypes.Head.Id
                env.Shared.GroupRowMapOuters[outOuter.Id] <- srcOuter
                (match env.Shared.SegmentedOuters.TryGetValue srcOuter with
                 | true, a -> env.Shared.SegmentedOuters[outOuter.Id] <- a
                 | _ -> ())
                (match env.Shared.GroupOuters.TryGetValue srcOuter with
                 | true, gk -> env.Shared.GroupOuters[outOuter.Id] <- gk
                 | _ -> ())
                None
        | _ -> None
    do! requireNone groupRowMapErr
    let info : TypedApplyInfo = {
        Loop = tLoop; Kernel = resolvedKernel
        Arrays = arrays; Identities = identities
        ArrayTypes = gridArrayTypes; SharedIndexTypes = coIterSharedRecords
        SymcomStates = states; TriangularLevels = triLevels
        // Grid S-dim count from the fiber-retagged array types (consumed
        // fiber dims are now TDimension, excluded from the count). Matches
        // SymcomStates/TriangularLevels and the grid-depth loop nest codegen
        // builds from ArrayTypes. Scalar kernels: irank=0, unchanged.
        SDimsPerArray = computeSDimsPerArray gridArrayTypes
        KernelInputRanks = kernelInputRanks; KernelOutputRank = kernelOutputRank
        KernelTDims = kernelTDims
        SpeedupFactor = speedup; ReynoldsSpeedup = reynoldsSpeedup
        HasReynolds = isReynolds; OutputType = outputType
        AlgebraRequest = None; IsCoIteration = isCoIter  // derived: non-empty co-iterated records
        IsComposeApply = false
        IsRowStage = false
    }
    return mkTyped (TExprApply info) outputType
}
