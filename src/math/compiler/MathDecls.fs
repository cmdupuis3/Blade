/// Math-module decl builders: dense linear-algebra and tensor-decomposition kernels (one-sided Jacobi SVD, cyclic Jacobi
/// eigh, mode-n unfolding, mode products, HOSVD) synthesized as plain Blade source.
///
/// Rank polymorphism lives HERE: each builder is ONE order-generic F# function that emits a fixed-rank Blade FunctionDecl per
/// requested tensor order (F# loops over the order, the generated code is straight per-rank nests).
///
/// House style for generated bodies (long scalar let-chains inline exponentially in codegen -- never emit them):
///   - flat rank-1 `mut` work arrays with static-literal strides,
///   - for-in loop nests (runtime-expression bounds allowed),
///   - if-EXPRESSIONS for guards (no statement-level control flow),
///   - rank-2+ inputs copied in via `w(i*n+j) = a(i, j)`,
///   - BUT where every cell is written once (and, for a sum, from +0.0 in ascending order) the body is a map / seeded
///     `(+)` fold instead (`mapRanges`, `sumRange`; P3-24, docs/features.md "Domain-elaborated routine forms"): the
///     for-in nests below are the in-place sequential algorithms and the forms a map measured slower in,
///   - work arrays zero-initialized and rank-2+ outputs reshaped by `method_for(range<..>)` maps (`zerosLit`,
///     `reshapeFlat`) -- O(1) source text per buffer, never an O(cells) literal.
///
/// Unfolding convention (documented once, used everywhere): Kolda-Bader mode-n matricization, 0-based -- X(i_0..i_{N-1}) maps
/// to M(i_mode, j) with j = Sum_{k<>mode} i_k * J_k, J_k = Prod_{m<k, m<>mode} I_m.
module Blade.Math.Decls

open Blade.Ast

/// The failure channel (K17): this component contradicting itself is an internal failure (BL9001).
let private internalError (message: string) : 'a = Blade.Failure.internalError "math declarations" message

// AST construction helpers (mirroring MLElaborate's style)
let v (n: string) = syn (ExprVar n)
// These generated kernels have an explicit Float64/Complex128 contract. Their
// coefficients, work buffers, and Int64 coordinates must not inherit user literal defaults.
let fLit (x: float) = syn (ExprApp (v "Float64", [syn (ExprLit (LitFloat x))]))
let iLit (n: int) = syn (ExprApp (v "Int64", [syn (ExprLit (LitInt (int64 n)))]))
let add a b = syn (ExprBinOp (Elementwise, OpAdd, a, b))
let sub a b = syn (ExprBinOp (Elementwise, OpSub, a, b))
let mul a b = syn (ExprBinOp (Elementwise, OpMul, a, b))
let divE a b = syn (ExprBinOp (Elementwise, OpDiv, a, b))
let idx (arr: string) (i: Expr) = syn (ExprApp (v arr, [i]))
let sLet n value = StmtLet { Pattern = synPat (PatVar n); Type = None; Value = value; Mutability = BindLet }
let sLetMut n value = StmtLet { Pattern = synPat (PatVar n); Type = None; Value = value; Mutability = BindMut }
let sAccum lhs e = StmtExpr (syn (ExprAssign (lhs, add lhs e)))
let sAssign lhs e = StmtExpr (syn (ExprAssign (lhs, e)))
let sFor var lo hi body = StmtForIn (var, syn (ExprDotDot (iLit lo, iLit hi)), body)
/// for-in with expression bounds (runtime lower bounds proven: ml's tpDecl iterates table-driven ranges).
let sForE var loE hiE body = StmtForIn (var, syn (ExprDotDot (loE, hiE)), body)
/// A zero-initialized flat work array of n cells in O(1) source text: `method_for(range<Idx<n>>) <@> lambda(i) -> 0.0
/// |> compute`. It used to be an n-element `[0.0, ...]` literal -- at eigh n = 150 two of those plus the output reshape
/// emitted ~68k C++ lines and g++ timed out. (Not `replicate(n, pure(0.0))`: lowering expands a replicate into an
/// n-way sequence, the same O(n) text again.) Under reverse-mode AD the eager-map lowering turns this back into its
/// zero-literal construction buffer, exactly the shape the literal had.
let zerosLit (n: int) =
    let ps : LambdaParam list = [ { Name = "__zi"; Type = None; Default = None; NameSpan = noSpan } ]
    syn (ExprCompute (syn (ExprBinOp (Elementwise, OpApply,
                                      syn (ExprMethodFor [ syn (ExprRange [ TyIdx (iLit n) ]) ]),
                                      syn (ExprLambda (ps, None, fLit 0.0))))))
/// `zerosLit`'s Int64 twin: n cells of `Int64(0)` (the index permutation of `stableDescPerm`).
let zerosIntLit (n: int) =
    let ps : LambdaParam list = [ { Name = "__zi"; Type = None; Default = None; NameSpan = noSpan } ]
    syn (ExprCompute (syn (ExprBinOp (Elementwise, OpApply,
                                      syn (ExprMethodFor [ syn (ExprRange [ TyIdx (iLit n) ]) ]),
                                      syn (ExprLambda (ps, None, iLit 0))))))
/// An axis length of a generated routine: baked when the operand declares it, or an Int64 name the routine binds from
/// its operand at entry (`eighRuntimeDecl`). The baked spelling is the one the static routines always had.
type Extent =
    | Baked of int
    | Bound of string

let extentE (n: Extent) = match n with Baked k -> iLit k | Bound nm -> v nm
/// n - 1
let extentPred (n: Extent) = match n with Baked k -> iLit (k - 1) | Bound nm -> sub (v nm) (iLit 1)
/// a * b
let extentMul (a: Extent) (b: Extent) =
    match a, b with
    | Baked x, Baked y -> iLit (x * y)
    | _ -> mul (extentE a) (extentE b)
/// The iteration space 0 .. n - 1: a virtual range has no run-time extent (BL3028), so a bound length is an ordinal span.
let private extentSpace (n: Expr) (baked: bool) =
    if baked then syn (ExprRange [ TyIdx n ]) else syn (ExprDotDot (iLit 0, n))
let private isBaked (n: Extent) = match n with Baked _ -> true | Bound _ -> false
let private fillE (n: Expr) (baked: bool) (cell: Expr) =
    let ps : LambdaParam list = [ { Name = "__zi"; Type = None; Default = None; NameSpan = noSpan } ]
    syn (ExprCompute (syn (ExprBinOp (Elementwise, OpApply,
                                      syn (ExprMethodFor [ extentSpace n baked ]),
                                      syn (ExprLambda (ps, None, cell))))))
let tyFloat = TyNamed ("Float64", [])
let tyFloatArr (n: int) = TyArray (tyFloat, [ TyIdx (iLit n) ])

/// The width a generated routine computes at, with the constants that belong to that width (an op works at the width
/// of its operands, formalism 2.4). Every generator below takes one; the Float64 record holds the constants the
/// routines always had, so a Float64 program's generated source is unchanged.
type Prec = {
    Width: Blade.ElabShapes.FloatWidth
    /// The element type the routine's parameters, buffers and results are spelled with.
    Ty: TypeExpr
    /// Relative threshold under which a Jacobi pair is treated as already rotated (about 4.5 ulp at either width).
    RotTol: float
    /// eigh's absolute floor under that threshold (keeps the guard alive on a zero diagonal); a square-root-of-tiny
    /// magnitude the width represents.
    Floor: float
    /// "Effectively zero" for a norm or a sum of squares: far below any data, above the width's smallest normal.
    Tiny: float
    /// The convergence verdicts' relative tolerance: far above the residual a converged factorization leaves at this
    /// width, far below one that would show in its printed digits.
    ConvTol: float
    /// eig's relative deflation threshold for a subdiagonal (Francis QR).
    EigEps: float
}

let prec64 : Prec =
    { Width = Blade.ElabShapes.W64; Ty = TyNamed ("Float64", [])
      RotTol = 1.0e-15; Floor = 1.0e-150; Tiny = 1.0e-300; ConvTol = 1.0e-8; EigEps = 1.0e-12 }

/// Float32: eps32 = 1.19e-7, FLT_MIN = 1.18e-38. RotTol keeps the Float64 value's ulp ratio (1e-15 is 4.5 eps64);
/// ConvTol 1e-5 is ~84 eps32, above the ~eps * sqrt(n) off-diagonal a converged Float32 Jacobi leaves and below the
/// 6 printed digits; EigEps 1e-6 is ~8 eps32 (LAPACK's slahqr deflates at one ulp).
let prec32 : Prec =
    { Width = Blade.ElabShapes.W32; Ty = TyNamed ("Float32", [])
      RotTol = 5.0e-7; Floor = 1.0e-18; Tiny = 1.0e-36; ConvTol = 1.0e-5; EigEps = 1.0e-6 }

let precOf (w: Blade.ElabShapes.FloatWidth) = match w with Blade.ElabShapes.W32 -> prec32 | Blade.ElabShapes.W64 -> prec64

/// A float literal at the routine's width: `Float32(x)` / `Float64(x)` (a cast of a literal takes the cast's width).
let fLitP (p: Prec) (x: float) = syn (ExprApp (v (Blade.ElabShapes.widthName p.Width), [syn (ExprLit (LitFloat x))]))
let tyArrP (p: Prec) (dims: int list) = TyArray (p.Ty, dims |> List.map (fun d -> TyIdx (iLit d)))
/// `zerosLit` at the routine's width.
let zerosLitP (p: Prec) (n: int) =
    let ps : LambdaParam list = [ { Name = "__zi"; Type = None; Default = None; NameSpan = noSpan } ]
    syn (ExprCompute (syn (ExprBinOp (Elementwise, OpApply,
                                      syn (ExprMethodFor [ syn (ExprRange [ TyIdx (iLit n) ]) ]),
                                      syn (ExprLambda (ps, None, fLitP p 0.0))))))

let mkFunc name (ps: (string * TypeExpr) list) retTy body : FunctionDecl =
    { Name = name
      TypeParams = []
      Params = ps |> List.map (fun (n, t) -> { Name = n; Type = Some t; Mutability = Immutable; Default = None; NameSpan = noSpan })
      WhereClause = None
      ReturnType = Some retTy
      Body = body
      IsStatic = false
      NameSpan = noSpan }

/// mkFunc for a kernel with a native body (blade_dense.hpp, blade_fft.hpp): the source stays the definition.
let mkNativeFunc (kernel: string) name ps retTy body : FunctionDecl =
    { mkFunc name ps retTy body with
        WhereClause = Some { Commutativity = []; Antisymmetry = []; Parallel = []; Repro = false; TDims = []
                             Custom = [ (Blade.Constraints.nativeBodyConjunct, [ kernel ]) ] } }

let absE e = syn (ExprApp (v "abs", [e]))
let sqrtE e = syn (ExprApp (v "sqrt", [e]))
let negOne = syn (ExprUnaryOp (OpNeg, fLit 1.0))
let cmp op a b = syn (ExprBinOp (Elementwise, op, a, b))
/// a(i, j) -- multi-subscript read (runtime indices proven, func-arrays/010).
let idx2 (arr: string) (i: Expr) (j: Expr) = syn (ExprApp (v arr, [i; j]))
/// Flat row-major cell arr(i*stride + j) of a rank-1 work array.
let flat (arr: string) (stride: int) (i: Expr) (j: Expr) =
    idx arr (add (mul i (iLit stride)) j)
/// Rank-N reshape of a flat row-major work array: `method_for(range<Idx<d0>>, ..., range<Idx<dk>>) <@> lambda(i0, ..,
/// ik) -> arr(i0*s0 + ... + ik) |> compute` -- O(rank) source text. It replaces a nested array literal of one runtime
/// read per cell (O(cells) text; see `zerosLit`). The cells, and so the values, are the same.
let reshapeFlat (arr: string) (dims: int list) : Expr =
    let names = dims |> List.mapi (fun k _ -> $"__rs{k}")
    let strides = [ for k in 0 .. dims.Length - 1 -> List.fold (*) 1 (List.skip (k + 1) dims) ]
    let flatE =
        List.map2 (fun nm st -> if st = 1 then v nm else mul (v nm) (iLit st)) names strides
        |> List.reduce add
    let ops = dims |> List.map (fun d -> syn (ExprRange [ TyIdx (iLit d) ]))
    let ps : LambdaParam list = names |> List.map (fun nm -> { Name = nm; Type = None; Default = None; NameSpan = noSpan })
    syn (ExprCompute (syn (ExprBinOp (Elementwise, OpApply, syn (ExprMethodFor ops), syn (ExprLambda (ps, None, idx arr flatE))))))

/// Rank-2 reshape of a flat work array (corpus math/005).
let nestedFromFlat (arr: string) (rows: int) (cols: int) : Expr = reshapeFlat arr [ rows; cols ]
/// `nestedFromFlat` for an n x n work array of either kind of extent.
let squareFromFlat (arr: string) (n: Extent) : Expr =
    match n with
    | Baked k -> nestedFromFlat arr k k
    | Bound _ ->
        let ps : LambdaParam list = [ "__rs0"; "__rs1" ] |> List.map (fun nm -> { Name = nm; Type = None; Default = None; NameSpan = noSpan })
        let space = extentSpace (extentE n) false
        syn (ExprCompute (syn (ExprBinOp (Elementwise, OpApply, syn (ExprMethodFor [ space; space ]),
                                          syn (ExprLambda (ps, None, idx arr (add (mul (v "__rs0") (extentE n)) (v "__rs1"))))))))
let tyFloatMat (rows: int) (cols: int) =
    TyArray (tyFloat, [ TyIdx (iLit rows); TyIdx (iLit cols) ])

/// Default Jacobi sweep budget: converges quadratically once sweeps begin; 6-8 reach machine epsilon at n <= ~100, 10 gives margin.
let defaultSweeps = 10

/// The convergence verdict a fixed-budget iteration checks once its budget is
/// spent: `__math_converged(cond, msg)` types as a BL8008 runtime check
/// (TypeCheckInfer), so a NaN/Inf operand or a matrix the budget cannot
/// finish PANICS in every lane -- the code the LAPACK route raises on a
/// non-zero info -- instead of returning a silently unconverged result.
let sConverged (cond: Expr) (msg: string) =
    StmtExpr (syn (ExprApp (v "__math_converged", [ cond; syn (ExprLit (LitString msg)) ])))

/// `sConverged`'s budget form: a false `cond` panics BL8010, the language's "iteration budget ran out" code (the one a
/// `while`-guarded recursion raises). For an iteration whose operand was already checked finite, so running out of
/// iterations is the only way to fail it (eig's Francis QR).
let sBudgetSpent (cond: Expr) (msg: string) =
    StmtExpr (syn (ExprApp (v "__math_converged", [ cond; syn (ExprLit (LitString msg)); syn (ExprLit (LitString "BL8010")) ])))

// The relative tolerance of those verdicts is the width's own (`Prec.ConvTol`): far above the threshold the rotations
// aim for (a converged factorization is many orders inside it), far below any residual that would make the result
// wrong in print.

/// Is `x` finite: `|x|` is at most the width's largest number. False for an
/// infinity and for a NaN, and no NaN is made to find out (`x - x == 0.0`, the
/// usual spelling, makes one out of an infinity).
let isFiniteP (p: Prec) (x: Expr) =
    let largest = match p.Width with
                  | Blade.ElabShapes.W32 -> float System.Single.MaxValue
                  | Blade.ElabShapes.W64 -> System.Double.MaxValue
    cmp OpLe (absE x) (fLitP p largest)

/// `cond`, but false when `x` is not finite: an Inf operand -- whose norms are
/// Inf, against which every relative test passes (inf <= tol * inf) -- is
/// refused too.
let finiteAndP (p: Prec) (x: Expr) (cond: Expr) =
    syn (ExprIf (isFiniteP p x, cond, syn (ExprLit (LitBool false))))

let private svdRefused = "svd: the one-sided Jacobi iteration did not converge within its sweep budget -- the operand holds NaN/Inf or the budget is too small for it"
let private eighRefused = "eigh: the Jacobi iteration did not converge within its sweep budget -- the operand holds NaN/Inf or the budget is too small for it"
let private eigRefused = "eig: the operand holds NaN/Inf -- the Francis QR iteration did not converge"

/// Under the NaN rule (BLADE_NAN_POISON), the refusal of an operand with an infinity BEFORE the iteration: its first
/// rotation makes NaNs of the infinities and stores them, which would stop with the rule's BL8018 instead of the
/// routine's own BL8008. With the rule off there is nothing here, and the verdict behind the iteration says it.
let finiteOperandOf (p: Prec) (rows: Extent) (cols: Extent) (msg: string) : Stmt list =
    if not (Blade.Knobs.nanPoisonOn ()) then [] else
    [ sLetMut "unbounded" (fLitP p 0.0)
      sForE "i" (iLit 0) (extentE rows)
        [ sForE "j" (iLit 0) (extentE cols)
            [ sLet "cell" (idx2 "a" (v "i") (v "j"))
              sAccum (v "unbounded") (syn (ExprIf (isFiniteP p (v "cell"), fLitP p 0.0, fLitP p 1.0))) ] ]
      sConverged (cmp OpEq (v "unbounded") (fLitP p 0.0)) msg ]
let finiteOperand (p: Prec) (rows: int) (cols: int) msg = finiteOperandOf p (Baked rows) (Baked cols) msg

/// Statements setting the mut `amaxName` to max |cell| over the flat work
/// array cells `cellAt i j` (i < rows, j < cols), and `invName` (a fresh let)
/// to 1/amax (0 for an all-zero array). The convergence verdicts measure the
/// array SCALED by inv: squaring raw entries overflows at scales the solvers
/// themselves handle (math/091's 1e160 eigh), which would read as "not
/// converged". A NaN cell is skipped by the max but poisons every scaled sum.
let maxAbsScaleOf (p: Prec) (amaxName: string) (invName: string) (rows: Extent) (cols: Extent) (cellAt: Expr -> Expr -> Expr) : Stmt list =
    let fLit = fLitP p
    [ sAssign (v amaxName) (fLit 0.0)
      sForE "i" (iLit 0) (extentE rows)
        [ sForE "j" (iLit 0) (extentE cols)
            [ sLet "mag" (absE (cellAt (v "i") (v "j")))
              sAssign (v amaxName) (syn (ExprIf (cmp OpGt (v "mag") (v amaxName), v "mag", v amaxName))) ] ]
      sLet invName (syn (ExprIf (cmp OpGt (v amaxName) (fLit 0.0), divE (fLit 1.0) (v amaxName), fLit 0.0))) ]
let maxAbsScaleP (p: Prec) amaxName invName (rows: int) (cols: int) cellAt = maxAbsScaleOf p amaxName invName (Baked rows) (Baked cols) cellAt

let prodInts (xs: int list) = List.fold (*) 1 xs
/// Rank-N dense tensor type: Array<Float like Idx<d0>, Idx<d1>, ...>.
let tyFloatTensor (dims: int list) =
    TyArray (tyFloat, dims |> List.map (fun d -> TyIdx (iLit d)))
/// Rank-N reshape of a flat row-major work array (the rank-N generalization of nestedFromFlat); `offset` must be 0.
let nestedFromFlatN (arr: string) (dims: int list) (offset: int) : Expr =
    if dims.IsEmpty then internalError "nestedFromFlatN: empty dims"
    if offset <> 0 then internalError "nestedFromFlatN: only a whole-buffer reshape (offset 0) is supported"
    reshapeFlat arr dims
/// N-deep loop nest: vars/extents outermost first, around the given body.
let loopNest (vars: string list) (extents: int list) (body: Stmt list) : Stmt list =
    List.foldBack2 (fun name extent acc -> [ sFor name 0 extent acc ]) vars extents body

// Span-stamping wrappers for the raw combinators used in decl bodies (full-span AST): each attributes to the ambient synthSpan.
let ifE (c, t, f) = syn (ExprIf (c, t, f))
let blockE (stmts, fin) = syn (ExprBlock (stmts, fin))
let tupleE (xs: Expr list) = syn (ExprTuple xs)

/// THE SIGN CONVENTION of a singular or eigen vector (G342; formalism 6.3): the LEADING component -- the first one whose
/// magnitude is at least this fraction of the vector's largest -- is positive. A singular or eigen vector is defined only
/// up to its sign, so the rule must not read a quantity rounding decides:
///   * "the largest component is positive" does: a matrix with any structure has vectors with several components of ONE
///     magnitude ((-1, 1, 1)/sqrt 3), and which of them rounds largest depends on the build's contraction;
///   * so does a fraction such as 1/2: (1, -2, 1)/sqrt 6 sits exactly on it.
/// Some vector sits on the boundary of any rule. 1/e puts it where no matrix a program can hold has one: the component
/// ratios of an eigenvector are algebraic over the matrix's entries, floats are rational, and 1/e is not algebraic. The
/// chosen component is at least 1/e of the largest, so its own sign is far above rounding. Low rather than near 1,
/// because the sampled lobes of an oscillating vector have peaks at every ratio just under 1.
///
/// One constant for every route: the generated svd / eigh below, the interpreter's `eighArrays`, and
/// `blade_lapack.hpp`'s `kLeadingFraction`; `oracles/math/Jacobi.fs` (a separate project) restates it.
let leadingFraction = 0.36787944117144233

/// Statements binding `flip` (a fresh let) to the factor, 1 or -1, that makes the vector `cellAt i` (i < n) follow the
/// convention: one scan for the largest magnitude, one down to the leading component. `bigv` (float) and `best` (Int64)
/// are the caller's hoisted scratch muts. An all-zero vector keeps its sign.
let leadingSignFlipOf (p: Prec) (flip: string) (n: Extent) (cellAt: Expr -> Expr) : Stmt list =
    let fLit = fLitP p
    [ sAssign (v "bigv") (fLit 0.0)
      sForE "i" (iLit 0) (extentE n)
        [ sLet "mag" (absE (cellAt (v "i")))
          sAssign (v "bigv") (ifE (cmp OpGt (v "mag") (v "bigv"), v "mag", v "bigv")) ]
      sLet "lead" (mul (fLit leadingFraction) (v "bigv"))
      sAssign (v "best") (iLit 0)
      sForE "ii" (iLit 0) (extentE n)
        [ sLet "i" (sub (extentPred n) (v "ii"))
          sAssign (v "best") (ifE (cmp OpGe (absE (cellAt (v "i"))) (v "lead"), v "i", v "best")) ]
      sLet flip (ifE (cmp OpLt (cellAt (v "best")) (fLit 0.0), syn (ExprUnaryOp (OpNeg, fLit 1.0)), fLit 1.0)) ]
let leadingSignFlip (p: Prec) flip (n: int) cellAt = leadingSignFlipOf p flip (Baked n) cellAt

/// One insertion sort of the index array `perm` (declared and filled by the caller): the entry at kk moves down past
/// every entry it belongs before, by adjacent compare-swaps. `before later earlier` is the integer 1 where the later of
/// two neighbours belongs first and 0 where it does not, so entries that are equal keep their order.
let private permPassOf (perm: string) (n: Extent) (before: Expr -> Expr -> Expr) : Stmt =
    sForE "kk" (iLit 1) (extentE n)
        [ sForE "jj" (iLit 0) (v "kk")
            [ sLet "pj" (sub (sub (v "kk") (iLit 1)) (v "jj"))
              sLet "pa" (idx perm (v "pj"))
              sLet "pb" (idx perm (add (v "pj") (iLit 1)))
              // d = (pb - pa) * before(pb, pa), exact integer arithmetic (no if-values: the write rules' cost is per `if`)
              sLet "pd" (mul (sub (v "pb") (v "pa")) (before (v "pb") (v "pa")))
              sAssign (idx perm (v "pj")) (add (v "pa") (v "pd"))
              sAssign (idx perm (add (v "pj") (iLit 1))) (sub (v "pb") (v "pd")) ] ]

let private permPass perm (n: int) before = permPassOf perm (Baked n) before

/// The descending order svd / eigh / eig return their values (and value-carrying columns) in: STABLE -- descending by
/// the key, equal keys in EXTRACTION order (the order the algorithm produced them before the sort; R26). Fills the mut
/// Int64 work array `perm` (n cells, `zerosIntLit`, declared by the caller) so that output position kk takes extracted
/// position perm(kk); the caller then applies it with ONE gather per output (values, and each column-carrying matrix).
///
/// An insertion sort of the INDEX array: index kk moves down past every strictly smaller key by adjacent compare-swaps
/// of perm entries (an equal key never swaps, so ties keep their order) -- O(n^2) scalar steps, the selection sort's
/// count, and no column moves. Each pass runs to position 0 (no statement-level control flow): once the new index stops,
/// the prefix is already sorted and the rest of the pass swaps nothing. Always a permutation, whatever the keys hold.
let stableDescPermOf (perm: string) (n: Extent) (keyAt: Expr -> Expr) : Stmt list =
    [ sForE "j" (iLit 0) (extentE n) [ sAssign (idx perm (v "j")) (v "j") ]
      permPassOf perm n (fun later earlier -> syn (ExprApp (v "Int64", [ cmp OpGt (keyAt later) (keyAt earlier) ]))) ]
let stableDescPerm perm (n: int) keyAt = stableDescPermOf perm (Baked n) keyAt

// matmul is NOT synthesized here: `math.matmul` is a first-class codegen intrinsic (MathElaborate rewrites the call to the
// `__math_matmul` marker, TypeCheck.inferMatmul types it, codegen emits one `blade_linalg::blade_matmul` call). The native
// fallback reproduces the naive i, j, t-ascending triple loop with one accumulator seeded at +0.0, so values match a
// BLAS-linked build's blocked/microkernel dgemm to print precision. Every OTHER op in this file stays synthesized.

// svd (one-sided / Hestenes cyclic Jacobi)

/// Thin SVD for fixed (m, n, sweeps), m >= n: A ~= U*diag(S)*V^T with S descending (stable: a repeated singular value
/// keeps its columns' sweep order, `stableDescPerm`), U m x n (columns orthonormal; zero sigma -> zero column), V n x n
/// (COLUMNS are the right singular vectors: A(i,j) = Sum_k U(i,k)*S(k)*V(j,k)).
///
/// One-sided Jacobi on a working copy W: for each column pair (p, q) the rotation angle comes from the 2x2 Gram entries
/// a=|wp|^2, b=|wq|^2, c=wp.wq via the stable smaller-root formula (t^2 + 2*zeta*t - 1 = 0, zeta=(b-a)/2c); a pair with
/// |c| <= 1e-15*sqrt(a)*sqrt(b) guards (split roots: sqrt(a*b) overflows once the entries pass ~1e77, which froze every
/// pair as converged and returned non-orthogonal factors) to the identity through if-EXPRESSIONS. V accumulates the same column rotations from an
/// identity. Post: S = column norms, ordered by `stableDescPerm` and gathered into S / U / V, U = normalized columns, sign fix
/// (`leadingSignFlip` on each V column; U and V columns flip together, so U*diag(S)*V^T is unchanged). V decides, not U: V's
/// column is a unit vector as accurate as its singular value is separated, while U's is A*v/sigma -- rounding noise, or
/// zero, for the null directions of a rank-deficient operand (centered data has one), whose V column is still well defined.
///
/// Scratch muts are hoisted to the top and re-zeroed per use (no `let mut` inside loop bodies).
let svdDecl (p: Prec) (name: string) (m: int) (n: int) (sweeps: int) : FunctionDecl =
    let fLit = fLitP p
    let negOne = syn (ExprUnaryOp (OpNeg, fLit 1.0))
    let zerosLit = zerosLitP p
    let maxAbsScale = maxAbsScaleP p
    let finiteAnd = finiteAndP p
    let tyFloatMat (r: int) (c: int) = tyArrP p [ r; c ]
    let tyFloatArr (k: int) = tyArrP p [ k ]
    let wAt = flat "w" n
    let vAt = flat "vv" n
    let uAt = flat "u" n
    let body =
        blockE (
            finiteOperand p m n svdRefused
            @ [ // working copy of a (row-major flat, stride n)
              sLetMut "w" (zerosLit (m * n))
              sFor "i" 0 m
                [ sFor "j" 0 n [ sAssign (wAt (v "i") (v "j")) (idx2 "a" (v "i") (v "j")) ] ]
              // V accumulator = identity
              sLetMut "vv" (zerosLit (n * n))
              sFor "i" 0 n [ sAssign (vAt (v "i") (v "i")) (fLit 1.0) ]
              // hoisted scratch
              sLetMut "aa" (fLit 0.0)
              sLetMut "bb" (fLit 0.0)
              sLetMut "cc" (fLit 0.0)
              sLetMut "best" (iLit 0)
              sLetMut "bigv" (fLit 0.0)
              // cyclic one-sided Jacobi sweeps
              sFor "sweep" 0 sweeps
                [ sFor "p" 0 (n - 1)
                    [ sForE "q" (add (v "p") (iLit 1)) (iLit n)
                        [ sAssign (v "aa") (fLit 0.0)
                          sAssign (v "bb") (fLit 0.0)
                          sAssign (v "cc") (fLit 0.0)
                          sFor "i" 0 m
                            [ sLet "wp" (wAt (v "i") (v "p"))
                              sLet "wq" (wAt (v "i") (v "q"))
                              sAccum (v "aa") (mul (v "wp") (v "wp"))
                              sAccum (v "bb") (mul (v "wq") (v "wq"))
                              sAccum (v "cc") (mul (v "wp") (v "wq")) ]
                          sLet "conv" (cmp OpLe (absE (v "cc"))
                                                (mul (fLit p.RotTol) (mul (sqrtE (v "aa")) (sqrtE (v "bb")))))
                          sLet "zeta" (divE (sub (v "bb") (v "aa"))
                                            (ifE (v "conv", fLit 1.0, mul (fLit 2.0) (v "cc"))))
                          sLet "tt" (divE (ifE (cmp OpGe (v "zeta") (fLit 0.0), fLit 1.0, negOne))
                                          (add (absE (v "zeta"))
                                               (sqrtE (add (fLit 1.0) (mul (v "zeta") (v "zeta"))))))
                          sLet "cs" (ifE (v "conv", fLit 1.0,
                                             divE (fLit 1.0) (sqrtE (add (fLit 1.0) (mul (v "tt") (v "tt"))))))
                          sLet "sn" (ifE (v "conv", fLit 0.0, mul (v "cs") (v "tt")))
                          // rotate columns p, q of w (scalar-buffered, no aliasing)
                          sFor "i" 0 m
                            [ sLet "tp" (wAt (v "i") (v "p"))
                              sLet "tq" (wAt (v "i") (v "q"))
                              sAssign (wAt (v "i") (v "p")) (sub (mul (v "cs") (v "tp")) (mul (v "sn") (v "tq")))
                              sAssign (wAt (v "i") (v "q")) (add (mul (v "sn") (v "tp")) (mul (v "cs") (v "tq"))) ]
                          // accumulate the same rotation into vv
                          sFor "i" 0 n
                            [ sLet "tp" (vAt (v "i") (v "p"))
                              sLet "tq" (vAt (v "i") (v "q"))
                              sAssign (vAt (v "i") (v "p")) (sub (mul (v "cs") (v "tp")) (mul (v "sn") (v "tq")))
                              sAssign (vAt (v "i") (v "q")) (add (mul (v "sn") (v "tp")) (mul (v "cs") (v "tq"))) ] ] ] ]
              // converged: the columns of w are mutually orthogonal, sqrt(sum c_pq^2) <= tol * ||w||_F^2
              // (a global scale, so noise-level columns of a rank-deficient operand cannot trip it), measured on
              // w / max|w| so no square overflows; NaN fails it, an Inf max fails finiteAnd
              sLetMut "wmax" (fLit 0.0) ]
            @ maxAbsScale "wmax" "winv" m n wAt
            @ [
              sLetMut "offc" (fLit 0.0)
              sLetMut "nrm2" (fLit 0.0)
              sFor "j" 0 n
                [ sFor "i" 0 m
                    [ sLet "wj" (mul (wAt (v "i") (v "j")) (v "winv"))
                      sAccum (v "nrm2") (mul (v "wj") (v "wj")) ] ]
              sFor "p" 0 (n - 1)
                [ sForE "q" (add (v "p") (iLit 1)) (iLit n)
                    [ sAssign (v "cc") (fLit 0.0)
                      sFor "i" 0 m [ sAccum (v "cc") (mul (mul (wAt (v "i") (v "p")) (v "winv"))
                                                          (mul (wAt (v "i") (v "q")) (v "winv"))) ]
                      sAccum (v "offc") (mul (v "cc") (v "cc")) ] ]
              sConverged (finiteAnd (v "wmax") (cmp OpLe (sqrtE (v "offc")) (mul (fLit p.ConvTol) (v "nrm2"))))
                  svdRefused
              // singular values, in extraction order = column norms of w
              sLetMut "sraw" (zerosLit n)
              sFor "j" 0 n
                [ sAssign (v "aa") (fLit 0.0)
                  sFor "i" 0 m
                    [ sLet "wj" (wAt (v "i") (v "j"))
                      sAccum (v "aa") (mul (v "wj") (v "wj")) ]
                  sAssign (idx "sraw" (v "j")) (sqrtE (v "aa")) ]
              // the stable descending order (ties keep column order), applied by one gather per output below
              sLetMut "perm" (zerosIntLit n) ]
            @ stableDescPerm "perm" n (idx "sraw")
            @ [
              sLetMut "s" (zerosLit n)
              sFor "j" 0 n [ sAssign (idx "s" (v "j")) (idx "sraw" (idx "perm" (v "j"))) ]
              // the factors, gathered: column j of U and of V is column perm(j) of w and of vv, both flipped by the sign
              // V's column decides. Two loops, U first: w is dead before V's pool is made, so the peak holds w, vv and u
              // or vv, u and vs, never all four (one n x n pool less than a single loop; the flip is read twice, n cells
              // each time). U is normalized (zero sigma -> zero column, documented)
              sLetMut "u" (zerosLit (m * n))
              sFor "j" 0 n
                ([ sLet "pc" (idx "perm" (v "j")) ]
                 @ leadingSignFlip p "flip" n (fun i -> vAt i (v "pc"))
                 @ [ sLet "inv" (ifE (cmp OpGt (idx "s" (v "j")) (fLit p.Tiny),
                                         divE (v "flip") (idx "s" (v "j")), fLit 0.0))
                     sFor "i" 0 m [ sAssign (uAt (v "i") (v "j")) (mul (wAt (v "i") (v "pc")) (v "inv")) ] ])
              sLetMut "vs" (zerosLit (n * n))
              sFor "j" 0 n
                ([ sLet "pc" (idx "perm" (v "j")) ]
                 @ leadingSignFlip p "flip" n (fun i -> vAt i (v "pc"))
                 @ [ sFor "i" 0 n [ sAssign (flat "vs" n (v "i") (v "j")) (mul (vAt (v "i") (v "pc")) (v "flip")) ] ])
              // assemble rank-2 outputs as named lets: array literals are NOT supported inside a tuple (codegen IRArrayLit gap)
              sLet "uo" (nestedFromFlat "u" m n)
              sLet "vo" (nestedFromFlat "vs" n n) ],
            Some (tupleE [ v "uo"; v "s"; v "vo" ]))
    mkFunc name [ ("a", tyFloatMat m n) ]
        (TyTuple [ tyFloatMat m n; tyFloatArr n; tyFloatMat n n ]) body

// eigh (cyclic two-sided Jacobi, symmetric input assumed)

/// Symmetric eigendecomposition for fixed (n, sweeps): S ~= Q*diag(LAM)*Q^T with LAM descending (stable: a repeated
/// eigenvalue's eigenvector columns keep their diagonal order, `stableDescPerm`) and Q's COLUMNS the eigenvectors.
/// Symmetry of the input is ASSUMED, not checked.
///
/// Cyclic two-sided Jacobi on a working copy AW: for pivot (p, q) the angle comes from theta = (a_qq - a_pp)/(2*a_pq) via
/// the same stable smaller-root formula as svd (t^2 + 2*theta*t - 1 = 0); |a_pq| <= 1e-15*(sqrt|a_pp|*sqrt|a_qq| + 1e-150)
/// guards to the identity (the tiny absolute floor keeps the guard alive on indefinite/zero diagonals; the roots are split
/// so the product cannot overflow at large scale). Each rotation updates AW's
/// columns AND rows (AW <- R^T AW R) and accumulates the column rotation into QM. Post: eigenvalues = diagonal,
/// ordered by `stableDescPerm` and gathered into LAM / Q, sign fix on Q's columns (`leadingSignFlip`).
/// Mirrors math/Jacobi.fs `eigh` operation-for-operation, so values agree to the ulp.
let private eighBody (p: Prec) (n: Extent) (sweeps: int) (entry: Stmt list) : Expr =
    let fLit = fLitP p
    let negOne = syn (ExprUnaryOp (OpNeg, fLit 1.0))
    let nE = extentE n
    let square = extentMul n n
    let zeros (cells: Expr) = fillE cells (isBaked n) (fLit 0.0)
    let maxAbsScale = maxAbsScaleOf p
    let finiteAnd = finiteAndP p
    let cell (arr: string) (i: Expr) (j: Expr) = idx arr (add (mul i nE) j)
    let aAt = cell "aw"
    let qAt = cell "qm"
    let sAll var body = sForE var (iLit 0) nE body
    blockE (
            entry
            @ finiteOperandOf p n n eighRefused
            @ [ // working copy of the symmetric input
              sLetMut "aw" (zeros square)
              sAll "i"
                [ sAll "j" [ sAssign (aAt (v "i") (v "j")) (idx2 "a" (v "i") (v "j")) ] ]
              // eigenvector accumulator = identity
              sLetMut "qm" (zeros square)
              sAll "i" [ sAssign (qAt (v "i") (v "i")) (fLit 1.0) ]
              // hoisted scratch
              sLetMut "best" (iLit 0)
              sLetMut "bigv" (fLit 0.0)
              // cyclic two-sided Jacobi sweeps
              sFor "sweep" 0 sweeps
                [ sForE "p" (iLit 0) (extentPred n)
                    [ sForE "qq" (add (v "p") (iLit 1)) nE
                        [ sLet "apq" (aAt (v "p") (v "qq"))
                          sLet "app" (aAt (v "p") (v "p"))
                          sLet "aqq" (aAt (v "qq") (v "qq"))
                          sLet "conv" (cmp OpLe (absE (v "apq"))
                                                (mul (fLit p.RotTol)
                                                     (add (mul (sqrtE (absE (v "app"))) (sqrtE (absE (v "aqq")))) (fLit p.Floor))))
                          sLet "theta" (divE (sub (v "aqq") (v "app"))
                                             (ifE (v "conv", fLit 1.0, mul (fLit 2.0) (v "apq"))))
                          sLet "tt" (divE (ifE (cmp OpGe (v "theta") (fLit 0.0), fLit 1.0, negOne))
                                          (add (absE (v "theta"))
                                               (sqrtE (add (fLit 1.0) (mul (v "theta") (v "theta"))))))
                          sLet "cs" (ifE (v "conv", fLit 1.0,
                                             divE (fLit 1.0) (sqrtE (add (fLit 1.0) (mul (v "tt") (v "tt"))))))
                          sLet "sn" (ifE (v "conv", fLit 0.0, mul (v "cs") (v "tt")))
                          // AW <- AW*R (columns p, qq), scalar-buffered
                          sAll "i"
                            [ sLet "tp" (aAt (v "i") (v "p"))
                              sLet "tq" (aAt (v "i") (v "qq"))
                              sAssign (aAt (v "i") (v "p")) (sub (mul (v "cs") (v "tp")) (mul (v "sn") (v "tq")))
                              sAssign (aAt (v "i") (v "qq")) (add (mul (v "sn") (v "tp")) (mul (v "cs") (v "tq"))) ]
                          // AW <- R^T*AW (rows p, qq)
                          sAll "i"
                            [ sLet "tp" (aAt (v "p") (v "i"))
                              sLet "tq" (aAt (v "qq") (v "i"))
                              sAssign (aAt (v "p") (v "i")) (sub (mul (v "cs") (v "tp")) (mul (v "sn") (v "tq")))
                              sAssign (aAt (v "qq") (v "i")) (add (mul (v "sn") (v "tp")) (mul (v "cs") (v "tq"))) ]
                          // accumulate the column rotation into QM
                          sAll "i"
                            [ sLet "tp" (qAt (v "i") (v "p"))
                              sLet "tq" (qAt (v "i") (v "qq"))
                              sAssign (qAt (v "i") (v "p")) (sub (mul (v "cs") (v "tp")) (mul (v "sn") (v "tq")))
                              sAssign (qAt (v "i") (v "qq")) (add (mul (v "sn") (v "tp")) (mul (v "cs") (v "tq"))) ] ] ] ]
              // converged: the off-diagonal is negligible, sqrt(sum_{p<q} a_pq^2) <= tol * ||aw||_F, measured on
              // aw / max|aw| so no square overflows; NaN fails it, an Inf max fails finiteAnd
              sLetMut "amx" (fLit 0.0) ]
            @ maxAbsScale "amx" "ainv" n n aAt
            @ [
              sLetMut "offa" (fLit 0.0)
              sLetMut "nrma" (fLit 0.0)
              sAll "i"
                [ sAll "j"
                    [ sLet "aij" (mul (aAt (v "i") (v "j")) (v "ainv"))
                      sAccum (v "nrma") (mul (v "aij") (v "aij")) ] ]
              sForE "p" (iLit 0) (extentPred n)
                [ sForE "qq" (add (v "p") (iLit 1)) nE
                    [ sLet "apq" (mul (aAt (v "p") (v "qq")) (v "ainv"))
                      sAccum (v "offa") (mul (v "apq") (v "apq")) ] ]
              sConverged (finiteAnd (v "amx") (cmp OpLe (sqrtE (v "offa")) (mul (fLit p.ConvTol) (sqrtE (v "nrma")))))
                  eighRefused
              // eigenvalues, in extraction order = diagonal
              sLetMut "ld" (zeros nE)
              sAll "j" [ sAssign (idx "ld" (v "j")) (aAt (v "j") (v "j")) ]
              // the stable descending order (ties keep diagonal order), applied by one gather per output below
              sLetMut "perm" (fillE nE (isBaked n) (iLit 0)) ]
            @ stableDescPermOf "perm" n (idx "ld")
            @ [
              sLetMut "lam" (zeros nE)
              sAll "j" [ sAssign (idx "lam" (v "j")) (idx "ld" (idx "perm" (v "j"))) ]
              // sign fix on the eigenvector columns: Q's column j is QM's column perm(j), gathered as it is flipped
              sLetMut "qs" (zeros square)
              sAll "j"
                ([ sLet "pc" (idx "perm" (v "j")) ]
                 @ leadingSignFlipOf p "flip" n (fun i -> qAt i (v "pc"))
                 @ [ sAll "i" [ sAssign (cell "qs" (v "i") (v "j")) (mul (qAt (v "i") (v "pc")) (v "flip")) ] ])
              // tuple-of-variables boundary (IRArrayLit-in-tuple gap)
              sLet "qo" (squareFromFlat "qs" n) ],
            Some (tupleE [ v "qo"; v "lam" ]))

let eighDecl (p: Prec) (name: string) (n: int) (sweeps: int) : FunctionDecl =
    mkFunc name [ ("a", tyArrP p [ n; n ]) ] (TyTuple [ tyArrP p [ n; n ]; tyArrP p [ n ] ]) (eighBody p (Baked n) sweeps [])

/// `eighDecl` for an operand whose lengths are known only when the program runs: one routine per (sweeps, width), its
/// n read from the operand at entry and checked square (BL8001). Same steps, so the same values as the baked routine.
let eighRuntimeDecl (p: Prec) (name: string) (sweeps: int) : FunctionDecl =
    let lengthOf k = syn (ExprTupleIndex (syn (ExprExtents (v "a")), syn (ExprLit (LitInt (int64 k)))))
    let square = cmp OpEq (v "n") (v "ncols")
    let notSquare = syn (ExprLit (LitString "eigh: the argument must be square; symmetry is assumed, not checked"))
    let entry =
        [ sLet "n" (lengthOf 0)
          sLet "ncols" (lengthOf 1)
          StmtExpr (syn (ExprApp (v "__math_converged", [ square; notSquare; syn (ExprLit (LitString "BL8001")) ]))) ]
    let ty = TyArray (p.Ty, [ TyIdx (v "__rows"); TyIdx (v "__cols") ])
    { mkFunc name [ ("a", ty) ] ty (eighBody p (Bound "n") sweeps entry) with ReturnType = None }

// expm (scaling and squaring over the degree-18 Taylor polynomial)

/// Matrix exponential e^A for a fixed n, solve-free: scale X = 2^-s A so that ||X||_1 <= theta_18 = 1.0909, evaluate
/// the degree-18 Taylor polynomial by Horner (Y <- I + X Y / k, k = 18 .. 1), square s times. In exact arithmetic
/// T_18(2^-s A)^(2^s) = e^(A + dA) with ||dA||_1 <= u ||A||_1 (Higham 2005's backward-error argument transplanted to
/// Taylor; theta_18 computed with exact rational coefficients -- docs/research/latent-symmetry/RIGOR.md B6.2). s is the
/// smallest s >= 0 with ||A||_1 / 2^s <= theta, found by a 64-step bounded halving loop with if-EXPRESSION updates
/// (no statement-level control flow in generated bodies; 64 halvings cover ||A||_1 up to theta * 2^64) and drives a
/// runtime-bounded squaring loop. The squaring phase can lose accuracy for highly non-normal A (Al-Mohy & Higham
/// 2010); it is benign for the near-antisymmetric generators the symmetry-discovery lane exponentiates. Plain products
/// throughout, so forward mode / a later reverse rule differentiate the algorithm itself -- the Fréchet derivative of
/// the computed approximant (B6.3). theta_18 is the Float64 bound; at Float32 it is stricter than needed (a larger u
/// admits a larger theta), so one constant serves both widths.
let expmDecl (p: Prec) (name: string) (n: int) : FunctionDecl =
    let fLit = fLitP p
    let zerosLit = zerosLitP p
    let tyFloatMat (r: int) (c: int) = tyArrP p [ r; c ]
    let xAt = flat "x" n
    let yAt = flat "y" n
    let tAt = flat "t" n
    let theta = 1.0909
    // t <- lhs * rhs (flat n x n operands; one accumulator seeded at +0.0, ascending kk -- the matmul convention)
    let product (lhs: Expr -> Expr -> Expr) (rhs: Expr -> Expr -> Expr) =
        sFor "i" 0 n
            [ sFor "j" 0 n
                [ sAssign (v "acc") (fLit 0.0)
                  sFor "kk" 0 n [ sAccum (v "acc") (mul (lhs (v "i") (v "kk")) (rhs (v "kk") (v "j"))) ]
                  sAssign (tAt (v "i") (v "j")) (v "acc") ] ]
    let copyTToY = sFor "i" 0 n [ sFor "j" 0 n [ sAssign (yAt (v "i") (v "j")) (tAt (v "i") (v "j")) ] ]
    // one Horner step: y <- I + (x y) / k
    let hornerStep (k: int) =
        [ product xAt yAt
          sFor "i" 0 n
            [ sFor "j" 0 n
                [ sAssign (yAt (v "i") (v "j"))
                          (add (ifE (cmp OpEq (v "i") (v "j"), fLit 1.0, fLit 0.0))
                               (divE (tAt (v "i") (v "j")) (fLit (float k)))) ] ] ]
    let body =
        blockE (
            [ sLetMut "x" (zerosLit (n * n))
              sFor "i" 0 n [ sFor "j" 0 n [ sAssign (xAt (v "i") (v "j")) (idx2 "a" (v "i") (v "j")) ] ]
              // ||A||_1 = the largest column sum of |entries|
              sLetMut "nrm" (fLit 0.0)
              sLetMut "cs" (fLit 0.0)
              sFor "j" 0 n
                [ sAssign (v "cs") (fLit 0.0)
                  sFor "i" 0 n [ sAccum (v "cs") (absE (xAt (v "i") (v "j"))) ]
                  sAssign (v "nrm") (ifE (cmp OpGt (v "cs") (v "nrm"), v "cs", v "nrm")) ]
              // s squarings and the scale 2^-s, by bounded halving
              sLetMut "s" (iLit 0)
              sLetMut "scale" (fLit 1.0)
              sFor "h" 0 64
                [ sLet "need" (cmp OpGt (mul (v "nrm") (v "scale")) (fLit theta))
                  sAssign (v "scale") (ifE (v "need", mul (v "scale") (fLit 0.5), v "scale"))
                  sAssign (v "s") (ifE (v "need", add (v "s") (iLit 1), v "s")) ]
              sFor "i" 0 n [ sFor "j" 0 n [ sAssign (xAt (v "i") (v "j")) (mul (xAt (v "i") (v "j")) (v "scale")) ] ]
              // Horner from y = I
              sLetMut "y" (zerosLit (n * n))
              sFor "i" 0 n [ sAssign (yAt (v "i") (v "i")) (fLit 1.0) ]
              sLetMut "t" (zerosLit (n * n))
              sLetMut "acc" (fLit 0.0) ]
            @ (List.concat [ for k in 18 .. -1 .. 1 -> hornerStep k ])
            @ [ // s squarings: y <- y y
                sForE "q" (iLit 0) (v "s") [ product yAt yAt; copyTToY ]
                sLet "r" (nestedFromFlat "y" n n) ],
            Some (v "r"))
    mkFunc name [ ("a", tyFloatMat n n) ] (tyFloatMat n n) body

// eig (general non-symmetric: Hessenberg + Francis double-shift QR)

/// The moduli of two eigenvalues of `m.eig` are a TIE when they differ by at most this many times n * EigEps, relative
/// to the largest modulus (decision G570): 4e-12 n at Float64, 4e-6 n at Float32. EigEps, the size of a subdiagonal the
/// iteration drops, sets the scale and not machine epsilon, because that is what decides the last digits of a modulus.
/// Measured on `oracles/math/Eig.fs` with matrices Q T Q^T of known moduli, 2,000 for each size: for a normal matrix
/// (n = 3 .. 12) the largest error was 30 eps; with an upper triangle of size 0.1 it was 1.5e4 eps (3.4e-12), and with
/// one of size 1 it was over the tolerance in under 1% of the matrices up to n = 8.
let eigTieFactor = 4.0

/// General real eigenvalues for a fixed (n, maxIter): (LRE, LIM) sorted by DESCENDING modulus. Moduli that are a tie
/// (`eigTieFactor`) are ordered by the larger real part, then by the larger imaginary part, so 0.7 comes before -0.7 and
/// a conjugate pair is adjacent with +im first. A tie is not transitive, so it is a RUN that is ordered: the sorted
/// moduli are cut where one is more than the tolerance below the one before it.
/// A non-finite operand panics BL8008; a budget the iteration does not converge within panics BL8010.
/// Mirrors math/Eig.fs operation-for-operation (Householder Hessenberg, windowed Francis double-shift QR with a
/// fixed budget, quasi-triangular extraction), so values agree with the oracle to the ulp.
///
/// Control flow discipline (no statement-level branching in Blade): conditional work runs as EMPTY loop ranges (runtime
/// bounds), IDENTITY rotations (cs=1, sn=0), zero Householder betas, and self-assign guards; composite conditions are Int
/// 0/1 flags composed by multiplication (OpAnd/OpOr never reach codegen). Indices that would go out of range in the
/// guarded-off case are CLAMPED to safe in-bounds dummies (lc/ec) whose writes are identity ops; n <= 2 emits no
/// Hessenberg/QR code at all (the extraction's exact 1x1/2x2 solve covers it).
///
/// No exceptional shifts (documented): adversarial cyclic-permutation spectra (exact equal-modulus roots of unity) can
/// stall within the budget; generic data-derived matrices (Koopman/EDMD) converge normally.
let eigDecl (p: Prec) (name: string) (n: int) (maxIter: int) : FunctionDecl =
    let fLit = fLitP p
    let zerosLit = zerosLitP p
    let tyFloatMat (r: int) (c: int) = tyArrP p [ r; c ]
    let tyFloatArr (k: int) = tyArrP p [ k ]
    let hAt = flat "hw" n
    let bint c = ifE (c, iLit 1, iLit 0)
    let isOne e = cmp OpEq e (iLit 1)
    let one_ = iLit 1
    /// A comparison as the integer 0 or 1.
    let flag (op: BinOp) a b = syn (ExprApp (v "Int64", [ cmp op a b ]))
    let epsE = fLit p.EigEps
    let tinyE = fLit p.Tiny
    let kp1 = add (v "k") one_
    let kp2 = add (v "k") (iLit 2)
    let kp3 = add (v "k") (iLit 3)
    let km1 = sub (v "k") one_
    let ecm1 = sub (v "ec") one_
    let copyIn =
        [ sLetMut "hw" (zerosLit (n * n))
          sFor "i" 0 n [ sFor "j" 0 n [ sAssign (hAt (v "i") (v "j")) (idx2 "a" (v "i") (v "j")) ] ] ]
    let scratch =
        [ sLetMut "hv" (zerosLit n)
          sLetMut "acc" (fLit 0.0)
          sLetMut "sm" (fLit 0.0)
          sLetMut "hi" (iLit n)
          sLetMut "l" (iLit 0)
          sLetMut "x" (fLit 0.0)
          sLetMut "y" (fLit 0.0)
          sLetMut "z" (fLit 0.0)
          sLetMut "skip" (iLit 0) ]
    // ---- Householder Hessenberg (emitted only for n >= 3) ----
    let hess =
        if n < 3 then [] else
        [ sFor "k" 0 (n - 2)
            [ sAssign (v "acc") (fLit 0.0)
              sForE "i" kp1 (iLit n)
                [ sLet "hik" (hAt (v "i") (v "k"))
                  sAccum (v "acc") (mul (v "hik") (v "hik")) ]
              sLet "nrm" (sqrtE (v "acc"))
              sLet "fok" (bint (cmp OpGt (v "nrm") tinyE))
              sLet "alpha" (ifE (cmp OpGe (hAt kp1 (v "k")) (fLit 0.0),
                                    syn (ExprUnaryOp (OpNeg, v "nrm")), v "nrm"))
              sFor "i" 0 n [ sAssign (idx "hv" (v "i")) (fLit 0.0) ]
              sAssign (idx "hv" kp1) (sub (hAt kp1 (v "k")) (v "alpha"))
              sForE "i" kp2 (iLit n) [ sAssign (idx "hv" (v "i")) (hAt (v "i") (v "k")) ]
              sAssign (v "acc") (fLit 0.0)
              sForE "i" kp1 (iLit n)
                [ sLet "hvi" (idx "hv" (v "i"))
                  sAccum (v "acc") (mul (v "hvi") (v "hvi")) ]
              sLet "beta" (ifE (isOne (mul (v "fok") (bint (cmp OpGt (v "acc") tinyE))),
                                   divE (fLit 2.0) (v "acc"), fLit 0.0))
              // H <- (I - beta v vT) H
              sFor "j" 0 n
                [ sAssign (v "sm") (fLit 0.0)
                  sForE "i" kp1 (iLit n) [ sAccum (v "sm") (mul (idx "hv" (v "i")) (hAt (v "i") (v "j"))) ]
                  sForE "i" kp1 (iLit n)
                    [ sAssign (hAt (v "i") (v "j"))
                              (sub (hAt (v "i") (v "j")) (mul (mul (v "beta") (v "sm")) (idx "hv" (v "i")))) ] ]
              // H <- H (I - beta v vT)
              sFor "i" 0 n
                [ sAssign (v "sm") (fLit 0.0)
                  sForE "j" kp1 (iLit n) [ sAccum (v "sm") (mul (idx "hv" (v "j")) (hAt (v "i") (v "j"))) ]
                  sForE "j" kp1 (iLit n)
                    [ sAssign (hAt (v "i") (v "j"))
                              (sub (hAt (v "i") (v "j")) (mul (mul (v "beta") (v "sm")) (idx "hv" (v "j")))) ] ]
              // exact zeros below the subdiagonal in column k
              sAssign (hAt kp1 (v "k")) (ifE (isOne (v "fok"), v "alpha", hAt kp1 (v "k")))
              sForE "i" kp2 (iLit n)
                [ sAssign (hAt (v "i") (v "k")) (ifE (isOne (v "fok"), fLit 0.0, hAt (v "i") (v "k"))) ] ] ]
    // ---- windowed Francis double-shift QR (emitted only for n >= 3) ----
    let francis =
        if n < 3 then [] else
        [ sFor "it" 0 maxIter
            [ // window start l = largest small subdiagonal below hi
              sAssign (v "l") (iLit 0)
              sForE "k" one_ (v "hi")
                [ sLet "sd" (absE (hAt (v "k") km1))
                  sLet "thr" (add (mul epsE (add (absE (hAt km1 km1)) (absE (hAt (v "k") (v "k"))))) tinyE)
                  sAssign (v "l") (ifE (cmp OpLe (v "sd") (v "thr"), v "k", v "l")) ]
              sLet "fact" (bint (cmp OpGe (v "hi") (iLit 2)))
              sLet "fchase" (mul (v "fact") (bint (cmp OpGt (sub (v "hi") (v "l")) (iLit 2))))
              // clamped window bounds: in-bounds dummies when not chasing
              sLet "lc" (ifE (isOne (v "fchase"), v "l", iLit 0))
              sLet "ec" (ifE (isOne (v "fchase"), sub (v "hi") one_, iLit 2))
              // double shift from the trailing 2x2 of the window
              sLet "sv" (add (hAt ecm1 ecm1) (hAt (v "ec") (v "ec")))
              sLet "tv" (sub (mul (hAt ecm1 ecm1) (hAt (v "ec") (v "ec")))
                             (mul (hAt ecm1 (v "ec")) (hAt (v "ec") ecm1)))
              // first column of (H - aI)(H - bI) e1
              sAssign (v "x") (add (sub (add (mul (hAt (v "lc") (v "lc")) (hAt (v "lc") (v "lc")))
                                             (mul (hAt (v "lc") (add (v "lc") one_)) (hAt (add (v "lc") one_) (v "lc"))))
                                        (mul (v "sv") (hAt (v "lc") (v "lc"))))
                                   (v "tv"))
              sAssign (v "y") (mul (hAt (add (v "lc") one_) (v "lc"))
                                   (sub (add (hAt (v "lc") (v "lc")) (hAt (add (v "lc") one_) (add (v "lc") one_))) (v "sv")))
              sAssign (v "z") (mul (hAt (add (v "lc") (iLit 2)) (add (v "lc") one_)) (hAt (add (v "lc") one_) (v "lc")))
              // bulge chase (empty range when not chasing)
              sForE "k" (v "lc") (ifE (isOne (v "fchase"), sub (v "ec") one_, v "lc"))
                [ sLet "cn" (sqrtE (add (add (mul (v "x") (v "x")) (mul (v "y") (v "y"))) (mul (v "z") (v "z"))))
                  sLet "okc" (bint (cmp OpGt (v "cn") tinyE))
                  sLet "calpha" (ifE (cmp OpGe (v "x") (fLit 0.0), syn (ExprUnaryOp (OpNeg, v "cn")), v "cn"))
                  sLet "w0" (sub (v "x") (v "calpha"))
                  sLet "w1" (v "y")
                  sLet "w2" (v "z")
                  sLet "cvv" (add (add (mul (v "w0") (v "w0")) (mul (v "w1") (v "w1"))) (mul (v "w2") (v "w2")))
                  sLet "cbeta" (ifE (isOne (mul (v "okc") (bint (cmp OpGt (v "cvv") tinyE))),
                                        divE (fLit 2.0) (v "cvv"), fLit 0.0))
                  // rows k..k+2 from the left
                  sFor "j" 0 n
                    [ sAssign (v "sm") (add (add (mul (v "w0") (hAt (v "k") (v "j")))
                                                 (mul (v "w1") (hAt kp1 (v "j"))))
                                            (mul (v "w2") (hAt kp2 (v "j"))))
                      sAssign (hAt (v "k") (v "j")) (sub (hAt (v "k") (v "j")) (mul (mul (v "cbeta") (v "sm")) (v "w0")))
                      sAssign (hAt kp1 (v "j")) (sub (hAt kp1 (v "j")) (mul (mul (v "cbeta") (v "sm")) (v "w1")))
                      sAssign (hAt kp2 (v "j")) (sub (hAt kp2 (v "j")) (mul (mul (v "cbeta") (v "sm")) (v "w2"))) ]
                  // cols k..k+2 from the right
                  sFor "i" 0 n
                    [ sAssign (v "sm") (add (add (mul (v "w0") (hAt (v "i") (v "k")))
                                                 (mul (v "w1") (hAt (v "i") kp1)))
                                            (mul (v "w2") (hAt (v "i") kp2)))
                      sAssign (hAt (v "i") (v "k")) (sub (hAt (v "i") (v "k")) (mul (mul (v "cbeta") (v "sm")) (v "w0")))
                      sAssign (hAt (v "i") kp1) (sub (hAt (v "i") kp1) (mul (mul (v "cbeta") (v "sm")) (v "w1")))
                      sAssign (hAt (v "i") kp2) (sub (hAt (v "i") kp2) (mul (mul (v "cbeta") (v "sm")) (v "w2"))) ]
                  // restore exact Hessenberg zeros behind the bulge (k > lc; the k=0 flat index (k+1)*n+(k-1)=n-1 is
                  // in-bounds, and the guard self-assigns there)
                  sLet "fclean" (mul (v "okc") (bint (cmp OpGt (v "k") (v "lc"))))
                  sAssign (hAt kp1 km1) (ifE (isOne (v "fclean"), fLit 0.0, hAt kp1 km1))
                  sAssign (hAt kp2 km1) (ifE (isOne (v "fclean"), fLit 0.0, hAt kp2 km1))
                  sAssign (v "x") (hAt kp1 (v "k"))
                  sAssign (v "y") (hAt kp2 (v "k"))
                  sAssign (v "z") (ifE (cmp OpLt (v "k") (sub (v "ec") (iLit 2)), hAt kp3 (v "k"), fLit 0.0)) ]
              // final Givens on (x, y) over rows/cols ec-1, ec (identity rotation at clamped dummy indices when not chasing)
              sLet "gn" (sqrtE (add (mul (v "x") (v "x")) (mul (v "y") (v "y"))))
              sLet "okg" (mul (v "fchase") (bint (cmp OpGt (v "gn") tinyE)))
              sLet "cs" (ifE (isOne (v "okg"), divE (v "x") (v "gn"), fLit 1.0))
              sLet "sn" (ifE (isOne (v "okg"), divE (v "y") (v "gn"), fLit 0.0))
              sFor "j" 0 n
                [ sLet "tp" (hAt ecm1 (v "j"))
                  sLet "tq" (hAt (v "ec") (v "j"))
                  sAssign (hAt ecm1 (v "j")) (add (mul (v "cs") (v "tp")) (mul (v "sn") (v "tq")))
                  sAssign (hAt (v "ec") (v "j")) (sub (mul (v "cs") (v "tq")) (mul (v "sn") (v "tp"))) ]
              sFor "i" 0 n
                [ sLet "tp" (hAt (v "i") ecm1)
                  sLet "tq" (hAt (v "i") (v "ec"))
                  sAssign (hAt (v "i") ecm1) (add (mul (v "cs") (v "tp")) (mul (v "sn") (v "tq")))
                  sAssign (hAt (v "i") (v "ec")) (sub (mul (v "cs") (v "tq")) (mul (v "sn") (v "tp"))) ]
              sAssign (hAt (v "ec") (sub (v "ec") (iLit 2)))
                      (ifE (isOne (v "okg"), fLit 0.0, hAt (v "ec") (sub (v "ec") (iLit 2))))
              // freeze windows of size <= 2 (extraction solves them exactly)
              sLet "ffreeze" (mul (v "fact") (bint (cmp OpLe (sub (v "hi") (v "l")) (iLit 2))))
              sAssign (v "hi") (ifE (isOne (v "ffreeze"), v "l", v "hi")) ] ]
    // ---- converged: the operand is finite (BL8008 otherwise, as svd / eigh), then every window closed (hi <= 1)
    //      within the budget -- a stall (no exceptional shifts, so an adversarial equal-modulus spectrum can stall) or
    //      a budget too small for the operand leaves one open: BL8010, the language's "budget ran out" code ----
    let converged =
        if n < 3 then [] else
        // one scan of the operand: the number of cells that are not finite
        [ sLetMut "fin" (fLit 0.0)
          sFor "i" 0 n
            [ sFor "j" 0 n
                [ sLet "cell" (idx2 "a" (v "i") (v "j"))
                  sAccum (v "fin") (ifE (isFiniteP p (v "cell"), fLit 0.0, fLit 1.0)) ] ]
          sConverged (cmp OpEq (v "fin") (fLit 0.0))
              eigRefused
          sBudgetSpent (cmp OpLe (v "hi") (iLit 1))
              $"eig: the Francis QR iteration did not converge within its budget (MAXITER = {maxIter}) -- its spectrum stalls the shift strategy (e.g. equal-modulus roots of unity) or the budget is too small for it: raise it with m.eig(A, MAXITER)" ]
    // ---- extraction: 1x1 blocks real, 2x2 blocks via the quadratic ----
    let extract =
        [ sLetMut "lre" (zerosLit n)
          sLetMut "lim" (zerosLit n)
          sFor "k" 0 n
            [ sLet "fhand" (v "skip")
              sLet "flast" (bint (cmp OpEq (v "k") (iLit (n - 1))))
              sLet "sd" (ifE (isOne (v "flast"), fLit 0.0, absE (hAt kp1 (v "k"))))
              sLet "thr" (ifE (isOne (v "flast"), fLit 1.0,
                                  add (mul epsE (add (absE (hAt (v "k") (v "k"))) (absE (hAt kp1 kp1)))) tinyE))
              sLet "freal" (ifE (isOne (v "flast"), iLit 1, bint (cmp OpLe (v "sd") (v "thr"))))
              sLet "a2" (hAt (v "k") (v "k"))
              sLet "b2" (ifE (isOne (v "flast"), fLit 0.0, hAt (v "k") kp1))
              sLet "c2" (ifE (isOne (v "flast"), fLit 0.0, hAt kp1 (v "k")))
              sLet "d2" (ifE (isOne (v "flast"), fLit 0.0, hAt kp1 kp1))
              sLet "pp" (mul (fLit 0.5) (add (v "a2") (v "d2")))
              sLet "disc" (add (mul (mul (fLit 0.25) (sub (v "a2") (v "d2"))) (sub (v "a2") (v "d2")))
                               (mul (v "b2") (v "c2")))
              sLet "rt" (sqrtE (absE (v "disc")))
              sLet "fdpos" (bint (cmp OpGe (v "disc") (fLit 0.0)))
              sLet "fnothand" (sub one_ (v "fhand"))
              sLet "fpair" (mul (v "fnothand") (sub one_ (v "freal")))
              sAssign (idx "lre" (v "k"))
                      (ifE (isOne (v "fnothand"),
                               ifE (isOne (v "freal"), v "a2",
                                       ifE (isOne (v "fdpos"), add (v "pp") (v "rt"), v "pp")),
                               idx "lre" (v "k")))
              sAssign (idx "lim" (v "k"))
                      (ifE (isOne (mul (v "fpair") (sub one_ (v "fdpos"))), v "rt",
                               ifE (isOne (v "fnothand"), fLit 0.0, idx "lim" (v "k"))))
              // second of pair (safe self-index when not a pair)
              sLet "k2" (ifE (isOne (v "fpair"), kp1, v "k"))
              sAssign (idx "lre" (v "k2"))
                      (ifE (isOne (v "fpair"),
                               ifE (isOne (v "fdpos"), sub (v "pp") (v "rt"), v "pp"),
                               idx "lre" (v "k2")))
              sAssign (idx "lim" (v "k2"))
                      (ifE (isOne (v "fpair"),
                               ifE (isOne (v "fdpos"), fLit 0.0, syn (ExprUnaryOp (OpNeg, v "rt"))),
                               idx "lim" (v "k2")))
              sAssign (v "skip") (v "fpair") ]
          // the moduli, over the largest component: no square overflows or underflows
          sLetMut "big" (fLit 0.0)
          sFor "j" 0 n
            [ sAssign (v "big") (ifE (cmp OpGt (absE (idx "lre" (v "j"))) (v "big"), absE (idx "lre" (v "j")), v "big"))
              sAssign (v "big") (ifE (cmp OpGt (absE (idx "lim" (v "j"))) (v "big"), absE (idx "lim" (v "j")), v "big")) ]
          sLet "scale" (ifE (cmp OpGt (v "big") (fLit 0.0), v "big", fLit 1.0))
          sLetMut "mk" (zerosLit n)
          sLetMut "top" (fLit 0.0)
          sFor "j" 0 n
            [ sLet "xr" (divE (idx "lre" (v "j")) (v "scale"))
              sLet "xi" (divE (idx "lim" (v "j")) (v "scale"))
              sAssign (idx "mk" (v "j")) (sqrtE (add (mul (v "xr") (v "xr")) (mul (v "xi") (v "xi"))))
              sAssign (v "top") (ifE (cmp OpGt (idx "mk" (v "j")) (v "top"), idx "mk" (v "j"), v "top")) ]
          sLetMut "perm" (zerosIntLit n) ]
        // descending modulus; then the runs of moduli that are a tie, and the tie rule inside each run
        @ stableDescPerm "perm" n (idx "mk")
        @ [ sLet "tie" (mul (fLit (eigTieFactor * float n * p.EigEps)) (v "top"))
            sLetMut "run" (zerosIntLit n)
            sFor "kk" 1 n
              [ sLet "pa" (idx "perm" (sub (v "kk") one_))
                sLet "pb" (idx "perm" (v "kk"))
                sAssign (idx "run" (v "pb"))
                        (add (idx "run" (v "pa")) (flag OpGt (sub (idx "mk" (v "pa")) (idx "mk" (v "pb"))) (v "tie"))) ]
            permPass "perm" n (fun later earlier ->
                let at (arr: string) (op: BinOp) = flag op (idx arr later) (idx arr earlier)
                mul (at "run" OpEq) (add (at "lre" OpGt) (mul (at "lre" OpEq) (at "lim" OpGt)))) ]
        @ [ sLetMut "sre" (zerosLit n)
            sLetMut "sim" (zerosLit n)
            sFor "j" 0 n
              [ sLet "pc" (idx "perm" (v "j"))
                sAssign (idx "sre" (v "j")) (idx "lre" (v "pc"))
                sAssign (idx "sim" (v "j")) (idx "lim" (v "pc")) ] ]
    let body =
        blockE ((if n < 3 then [] else finiteOperand p n n eigRefused) @ copyIn @ scratch @ hess @ francis @ converged @ extract,
                   Some (tupleE [ v "sre"; v "sim" ]))
    mkFunc name [ ("a", tyFloatMat n n) ] (TyTuple [ tyFloatArr n; tyFloatArr n ]) body

// unfold / mode_product -- the rank-generic generators: one F# definition, instantiated per tensor rank by the elaborator.
// All strides/weights are computed here in F# and baked as int literals; the generated code is a straight rank-N nest.

/// Mode-n matricization for a fixed shape (Kolda-Bader, 0-based): X(i_0..i_{N-1}) -> M(i_mode, j), j = Sum_{k<>mode} i_k*J_k
/// with J_k = Prod_{m<k, m<>mode} I_m. Rows = I_mode, cols = Prod_{k<>mode} I_k.
let unfoldDecl (p: Prec) (name: string) (dims: int list) (mode: int) : FunctionDecl =
    let zerosLit = zerosLitP p
    let tyFloatMat (r: int) (c: int) = tyArrP p [ r; c ]
    let tyFloatTensor (dims: int list) = tyArrP p dims
    let nRank = dims.Length
    let rows = dims[mode]
    let cols = prodInts dims / rows
    let jw =
        [ for k in 0 .. nRank - 1 ->
            if k = mode then 0
            else prodInts [ for mm in 0 .. k - 1 do if mm <> mode then yield dims[mm] ] ]
    let ivars = [ for k in 0 .. nRank - 1 -> $"i{k}" ]
    let colIdx =
        [ for k in 0 .. nRank - 1 do
            if k <> mode then yield mul (v ivars[k]) (iLit jw[k]) ]
        |> List.reduce add
    let flatIdx = add (mul (v ivars[mode]) (iLit cols)) colIdx
    let inner = [ sAssign (idx "o" flatIdx) (syn (ExprApp (v "x", ivars |> List.map v))) ]
    let body =
        blockE (
            sLetMut "o" (zerosLit (rows * cols)) :: loopNest ivars dims inner,
            Some (nestedFromFlat "o" rows cols))
    mkFunc name [ ("x", tyFloatTensor dims) ] (tyFloatMat rows cols) body

/// The forced rank-N map over static ranges: `method_for(range<Idx<d0>>, .., range<Idx<dk>>) <@> lambda(n0, .., nk)
/// -> cell |> compute`. The declarative form of a loop nest whose every iteration writes its own output cell once
/// (class P of the P3-24 census): the cell is computed straight into the result's pool, no flat work array, no reshape.
let mapRanges (dims: int list) (names: string list) (cell: Expr) : Expr =
    let ops = dims |> List.map (fun d -> syn (ExprRange [ TyIdx (iLit d) ]))
    let ps : LambdaParam list = names |> List.map (fun nm -> { Name = nm; Type = None; Default = None; NameSpan = noSpan })
    syn (ExprCompute (syn (ExprBinOp (Elementwise, OpApply, syn (ExprMethodFor ops), syn (ExprLambda (ps, None, cell))))))

/// The seeded sum of `term` over `var` in 0 .. n-1: `reduce(method_for(range<Idx<n>>) <@> lambda(var) -> term, (+),
/// seed)` -- the fused fold (no temporary). Its kernel is the builtin `(+)`, so it is LICENSED: under
/// `BLADE_FP_REPRO=1` it is the ascending chain from `seed`, bitwise the `acc = seed; acc = acc + term` loop it
/// replaces; the default build may take its K-lane / simd form (a licensed association change).
let sumRange (n: int) (var: string) (term: Expr) (seed: Expr) : Expr =
    let ps : LambdaParam list = [ { Name = var; Type = None; Default = None; NameSpan = noSpan } ]
    let m = syn (ExprBinOp (Elementwise, OpApply, syn (ExprMethodFor [ syn (ExprRange [ TyIdx (iLit n) ]) ]),
                            syn (ExprLambda (ps, None, term))))
    syn (ExprReduce (m, syn (ExprSection OpAdd), Some seed, None))

/// Mode-n product for a fixed shape: Y = X x_mode U with U: jOut x I_mode -- Y(..., r, ...) = Sum_t U(r,t)*X(..., t, ...).
/// Output shape = dims with dims[mode] := jOut. The declarative form, one map over the output's multi-index whose cell
/// is a sum over t: a contraction of two dense operands, which the C++ lane runs on matmul's register tile
/// (CodeGenLoopNest.tryGenContraction). No work array, no reshape: the map writes the result.
let modeProductDecl (p: Prec) (name: string) (dims: int list) (mode: int) (jOut: int) : FunctionDecl =
    let outDims = dims |> List.mapi (fun k d -> if k = mode then jOut else d)
    let ovars = dims |> List.mapi (fun k _ -> $"o{k}")
    let readX = syn (ExprApp (v "x", ovars |> List.mapi (fun k o -> if k = mode then v "t" else v o)))
    let cell = sumRange dims[mode] "t" (mul (idx2 "u" (v ovars[mode]) (v "t")) readX) (fLitP p 0.0)
    mkFunc name [ ("x", tyArrP p dims); ("u", tyArrP p [ jOut; dims[mode] ]) ] (tyArrP p outDims)
        (mapRanges outDims ovars cell)

// det / inv / cholesky / qr -- the direct (one-pass, no iteration budget) dense kernels

/// `reduce(method_for(lo..hi) <@> lambda(var) -> term, (+), 0)`: `sumRange` with bounds the enclosing loops give.
let private sumBetween (p: Prec) (lo: Expr) (hi: Expr) (var: string) (term: Expr) : Expr =
    let ps : LambdaParam list = [ { Name = var; Type = None; Default = None; NameSpan = noSpan } ]
    let m = syn (ExprBinOp (Elementwise, OpApply, syn (ExprMethodFor [ syn (ExprDotDot (lo, hi)) ]), syn (ExprLambda (ps, None, term))))
    syn (ExprReduce (m, syn (ExprSection OpAdd), Some (fLitP p 0.0), None))

/// The determinant of an n x n matrix: Gaussian elimination with partial pivoting on a copy, the product of the pivots,
/// one sign flip per row exchange. A column with no nonzero pivot left makes it 0.0 (a singular matrix has a
/// determinant, so this does not go through `m.lu`, which refuses one: BL8007). A NaN cell gives NaN.
let detDecl (p: Prec) (name: string) (n: int) : FunctionDecl =
    let fLit = fLitP p
    let wAt = flat "w" n
    let k1 = add (v "k") (iLit 1)
    let body =
        blockE (
            [ sLetMut "w" (zerosLitP p (n * n))
              sFor "i" 0 n [ sFor "j" 0 n [ sAssign (wAt (v "i") (v "j")) (idx2 "a" (v "i") (v "j")) ] ]
              sLetMut "d" (fLit 1.0)
              sLetMut "piv" (iLit 0)
              sLetMut "big" (fLit 0.0)
              sFor "k" 0 n
                [ sAssign (v "piv") (v "k")
                  sAssign (v "big") (absE (wAt (v "k") (v "k")))
                  sForE "i" k1 (iLit n)
                    [ sLet "mag" (absE (wAt (v "i") (v "k")))
                      sLet "larger" (cmp OpGt (v "mag") (v "big"))
                      sAssign (v "piv") (ifE (v "larger", v "i", v "piv"))
                      sAssign (v "big") (ifE (v "larger", v "mag", v "big")) ]
                  sForE "j" (v "k") (iLit n)
                    [ sLet "top" (wAt (v "k") (v "j"))
                      sLet "low" (wAt (v "piv") (v "j"))
                      sAssign (wAt (v "piv") (v "j")) (v "top")
                      sAssign (wAt (v "k") (v "j")) (v "low") ]
                  sLet "pivot" (wAt (v "k") (v "k"))
                  sAssign (v "d") (mul (v "d") (ifE (cmp OpEq (v "piv") (v "k"), v "pivot", syn (ExprUnaryOp (OpNeg, v "pivot")))))
                  // a zero pivot is the whole rest of its column: nothing to eliminate, and nothing to divide by
                  sLet "safe" (ifE (cmp OpEq (v "pivot") (fLit 0.0), fLit 1.0, v "pivot"))
                  sForE "i" k1 (iLit n)
                    [ sLet "factor" (divE (wAt (v "i") (v "k")) (v "safe"))
                      sForE "j" k1 (iLit n)
                        [ sAssign (wAt (v "i") (v "j")) (sub (wAt (v "i") (v "j")) (mul (v "factor") (wAt (v "k") (v "j")))) ] ] ] ],
            // (`+ 0.0`: a zero determinant is +0.0 whatever the exchanges did to its sign)
            Some (add (v "d") (fLit 0.0)))
    mkNativeFunc "det" name [ ("a", tyArrP p [ n; n ]) ] p.Ty body

/// The inverse of an n x n matrix, row by row from one LU factorization: row j of A^-1 is the x with A^T x = e_j, so each
/// row is written in place by one `lu_solve_t`. A singular matrix is BL8007, raised by the factorization.
let invDecl (p: Prec) (name: string) (n: int) : FunctionDecl =
    let lambda1 (var: string) (e: Expr) =
        let ps : LambdaParam list = [ { Name = var; Type = None; Default = None; NameSpan = noSpan } ]
        syn (ExprLambda (ps, None, e))
    let over (var: string) (e: Expr) =
        syn (ExprCompute (syn (ExprBinOp (Elementwise, OpApply, syn (ExprMethodFor [ syn (ExprRange [ TyIdx (iLit n) ]) ]), lambda1 var e))))
    let half (i: int64) = syn (ExprTupleIndex (v "f", syn (ExprLit (LitInt i))))
    let body =
        blockE (
            [ sLet "f" (syn (ExprApp (v "__math_lu", [ v "a" ]))) ],
            Some (over "j"
                    (blockE (
                        [ sLet "e" (over "i" (ifE (cmp OpEq (v "i") (v "j"), fLitP p 1.0, fLitP p 0.0))) ],
                        Some (syn (ExprApp (v "__math_lu_solve_t", [ half 0L; half 1L; v "e" ])))))))
    mkNativeFunc "inv" name [ ("a", tyArrP p [ n; n ]) ] (tyArrP p [ n; n ]) body

/// The Cholesky factor of a symmetric positive-definite n x n matrix: lower-triangular L with A = L L^T and a positive
/// diagonal. Row by row (Cholesky-Banachiewicz): every inner sum runs along two rows of the row-major factor. Only the
/// lower triangle of the operand is read; its symmetry is assumed, not checked (as for eigh). A pivot that is not
/// positive (or is NaN) means the matrix is not positive definite: BL8008.
let choleskyDecl (p: Prec) (name: string) (n: int) : FunctionDecl =
    let lAt = flat "l" n
    let body =
        blockE (
            [ sLetMut "l" (zerosLitP p (n * n))
              sFor "i" 0 n
                [ sForE "j" (iLit 0) (v "i")
                    [ sLet "s" (sumBetween p (iLit 0) (v "j") "k" (mul (lAt (v "i") (v "k")) (lAt (v "j") (v "k"))))
                      sAssign (lAt (v "i") (v "j")) (divE (sub (idx2 "a" (v "i") (v "j")) (v "s")) (lAt (v "j") (v "j"))) ]
                  sLet "s" (sumBetween p (iLit 0) (v "i") "k" (mul (lAt (v "i") (v "k")) (lAt (v "i") (v "k"))))
                  sLet "d" (sub (idx2 "a" (v "i") (v "i")) (v "s"))
                  sConverged (cmp OpGt (v "d") (fLitP p 0.0)) "cholesky: the matrix is not positive definite"
                  sAssign (lAt (v "i") (v "i")) (sqrtE (v "d")) ] ],
            Some (nestedFromFlat "l" n n))
    mkNativeFunc "cholesky" name [ ("a", tyArrP p [ n; n ]) ] (tyArrP p [ n; n ]) body

/// The thin QR factorization of an m x n matrix, r = min(m, n): A = Q R with Q m x r (orthonormal columns) and R r x n,
/// upper triangular with a diagonal that is not negative -- which makes the factors unique when A has full rank.
///
/// Householder reflections. The copy `c` and the factor `q` are held by COLUMN (c(j*m + i) = a(i, j)), so every sum and
/// update runs along contiguous cells. Reflection k is kept in column k from row k down, scaled by the column's largest
/// magnitude so that no square overflows; `beta(k)` is 2 / v.v (0 for a zero column, whose reflection is the identity).
/// Q is the reflections applied to the first r unit columns, last one first; column k and row k then take the sign that
/// makes R(k, k) >= 0.
let qrDecl (p: Prec) (name: string) (m: int) (n: int) : FunctionDecl =
    let fLit = fLitP p
    let zeros = zerosLitP p
    let r = min m n
    let cAt = flat "c" m
    let qAt = flat "q" m
    let neg e = syn (ExprUnaryOp (OpNeg, e))
    // the sign change of a factor's cell: a zero cell stays +0.0
    let flip e = sub (fLit 0.0) e
    /// Reflection k (in column k of c) applied to column `col` of `target`.
    let reflect (target: Expr -> Expr -> Expr) (col: Expr) =
        [ sLet "s" (mul (idx "beta" (v "k")) (sumBetween p (v "k") (iLit m) "i" (mul (cAt (v "k") (v "i")) (target col (v "i")))))
          sForE "i" (v "k") (iLit m)
            [ sAssign (target col (v "i")) (sub (target col (v "i")) (mul (v "s") (cAt (v "k") (v "i")))) ] ]
    let body =
        blockE (
            [ sLetMut "c" (zeros (m * n))
              sFor "j" 0 n [ sFor "i" 0 m [ sAssign (cAt (v "j") (v "i")) (idx2 "a" (v "i") (v "j")) ] ]
              sLetMut "beta" (zeros r)
              sLetMut "diag" (zeros r)
              sLetMut "big" (fLit 0.0)
              sFor "k" 0 r
                [ sAssign (v "big") (fLit 0.0)
                  sForE "i" (v "k") (iLit m)
                    [ sLet "mag" (absE (cAt (v "k") (v "i")))
                      // `!(mag <= big)`: a NaN is taken, so it reaches the factors
                      sAssign (v "big") (ifE (cmp OpLe (v "mag") (v "big"), v "big", v "mag")) ]
                  sLet "scale" (ifE (cmp OpEq (v "big") (fLit 0.0), fLit 1.0, v "big"))
                  sForE "i" (v "k") (iLit m) [ sAssign (cAt (v "k") (v "i")) (divE (cAt (v "k") (v "i")) (v "scale")) ]
                  sLet "norm" (sqrtE (sumBetween p (v "k") (iLit m) "i" (mul (cAt (v "k") (v "i")) (cAt (v "k") (v "i")))))
                  sLet "x0" (cAt (v "k") (v "k"))
                  sLet "alpha" (ifE (cmp OpGt (v "x0") (fLit 0.0), neg (v "norm"), v "norm"))
                  // v.v = 2 norm (norm + |x0|)
                  sLet "vv" (mul (v "norm") (add (v "norm") (absE (v "x0"))))
                  sAssign (idx "beta" (v "k")) (ifE (cmp OpEq (v "vv") (fLit 0.0), fLit 0.0, divE (fLit 1.0) (v "vv")))
                  sAssign (idx "diag" (v "k")) (mul (v "alpha") (v "scale"))
                  sAssign (cAt (v "k") (v "k")) (sub (v "x0") (v "alpha"))
                  sForE "j" (add (v "k") (iLit 1)) (iLit n) (reflect cAt (v "j")) ]
              sLetMut "q" (zeros (r * m))
              sFor "j" 0 r [ sAssign (qAt (v "j") (v "j")) (fLit 1.0) ]
              sFor "kk" 0 r
                [ sLet "k" (sub (iLit (r - 1)) (v "kk"))
                  sForE "j" (v "k") (iLit r) (reflect qAt (v "j")) ]
              sLet "qm" (mapRanges [ m; r ] [ "i"; "j" ]
                            (ifE (cmp OpLt (idx "diag" (v "j")) (fLit 0.0), flip (qAt (v "j") (v "i")), qAt (v "j") (v "i"))))
              sLet "rm" (mapRanges [ r; n ] [ "i"; "j" ]
                            (ifE (cmp OpLt (v "j") (v "i"), fLit 0.0,
                                  ifE (cmp OpEq (v "i") (v "j"), absE (idx "diag" (v "i")),
                                       ifE (cmp OpLt (idx "diag" (v "i")) (fLit 0.0), flip (cAt (v "j") (v "i")), cAt (v "j") (v "i")))))) ],
            Some (tupleE [ v "qm"; v "rm" ]))
    mkNativeFunc "qr" name [ ("a", tyArrP p [ m; n ]) ] (TyTuple [ tyArrP p [ m; r ]; tyArrP p [ r; n ] ]) body

// hosvd -- orchestration over generated helpers (never inlined: the body only chains calls, respecting the g++ compile budget)

/// Mode-n Gram for a fixed shape: G(a,b) = Sum_{other indices} X(..a..)*X(..b..) (= X_(n)*X_(n)^T by the Kolda-Bader
/// identity), formed directly by a loop nest without materializing the unfolding.
let gramDecl (p: Prec) (name: string) (dims: int list) (mode: int) : FunctionDecl =
    let fLit = fLitP p
    let zerosLit = zerosLitP p
    let tyFloatMat (r: int) (c: int) = tyArrP p [ r; c ]
    let tyFloatTensor (dims: int list) = tyArrP p dims
    let nRank = dims.Length
    let g = dims[mode]
    let otherVars = [ for k in 0 .. nRank - 1 do if k <> mode then yield $"i{k}" ]
    let otherExts = [ for k in 0 .. nRank - 1 do if k <> mode then yield dims[k] ]
    let readAt (modeVar: string) =
        syn (ExprApp (v "x", [ for k in 0 .. nRank - 1 -> if k = mode then v modeVar else v $"i{k}" ]))
    let othersNest = loopNest otherVars otherExts [ sAccum (v "acc") (mul (readAt "a") (readAt "b")) ]
    let body =
        blockE (
            [ sLetMut "gm" (zerosLit (g * g))
              sLetMut "acc" (fLit 0.0)
              sFor "a" 0 g
                [ sFor "b" 0 g
                    ([ sAssign (v "acc") (fLit 0.0) ]
                     @ othersNest
                     @ [ sAssign (flat "gm" g (v "a") (v "b")) (v "acc") ]) ] ],
            Some (nestedFromFlat "gm" g g))
    mkFunc name [ ("x", tyFloatTensor dims) ] (tyFloatMat g g) body

/// Transposed truncated mode product: Y(..., r, ...) = Sum_t Q(t, r)*X(..., t, ...) with Q the FULL I_mode x I_mode
/// eigenvector matrix and r < rOut -- contracts a mode with U_n^T (leading rOut columns of Q) without materializing
/// either the transpose or the column slice.
let modeProdTDecl (p: Prec) (name: string) (dims: int list) (mode: int) (rOut: int) : FunctionDecl =
    let fLit = fLitP p
    let zerosLit = zerosLitP p
    let tyFloatMat (r: int) (c: int) = tyArrP p [ r; c ]
    let tyFloatTensor (dims: int list) = tyArrP p dims
    let nRank = dims.Length
    let iMode = dims[mode]
    let outDims = dims |> List.mapi (fun k d -> if k = mode then rOut else d)
    let outStrides = [ for k in 0 .. nRank - 1 -> prodInts (List.skip (k + 1) outDims) ]
    let ovars = [ for k in 0 .. nRank - 1 -> $"o{k}" ]
    let flatOut =
        [ for k in 0 .. nRank - 1 -> mul (v ovars[k]) (iLit outStrides[k]) ]
        |> List.reduce add
    let readX =
        syn (ExprApp (v "x", [ for k in 0 .. nRank - 1 -> if k = mode then v "t" else v ovars[k] ]))
    let inner =
        [ sAssign (v "acc") (fLit 0.0)
          sFor "t" 0 iMode [ sAccum (v "acc") (mul (idx2 "q" (v "t") (v ovars[mode])) readX) ]
          sAssign (idx "o" flatOut) (v "acc") ]
    let body =
        blockE (
            sLetMut "o" (zerosLit (prodInts outDims))
            :: sLetMut "acc" (fLit 0.0)
            :: loopNest ovars outDims inner,
            Some (nestedFromFlatN "o" outDims 0))
    mkFunc name [ ("x", tyFloatTensor dims); ("q", tyFloatMat iMode iMode) ]
        (tyFloatTensor outDims) body

/// (Truncated) HOSVD for a fixed shape: per mode n, U_n = leading R_n eigenvectors (descending eigenvalues) of the mode-n
/// Gram; core = X x0 U0^T x1 U1^T ... -- X ~= core x0 U0 x1 U1 .... Returns (core, U0, ..., U{N-1}); the tuple arity is
/// fixed per rank at elaboration time, rank polymorphism lives in this F# generator.
///
/// The body is pure orchestration: it calls the per-mode generated Gram, eigh, and transposed-mode-product helpers (whose
/// names the elaborator passes in; the eigh helpers are shared with user m.eigh calls of the same shape).
let hosvdDecl (p: Prec) (name: string) (dims: int list) (ranks: int list)
              (gramNames: string list) (eighNames: string list) (mptNames: string list)
    : FunctionDecl =
    let tyFloatMat (r: int) (c: int) = tyArrP p [ r; c ]
    let tyFloatTensor (dims: int list) = tyArrP p dims
    let nRank = dims.Length
    let stmts =
        [ for mode in 0 .. nRank - 1 do
            yield sLet $"g{mode}" (syn (ExprApp (v gramNames[mode], [ v "x" ])))
            yield StmtLet { Pattern = synPat (PatTuple [ synPat (PatVar $"q{mode}"); synPat (PatVar $"l{mode}") ])
                            Type = None
                            Value = syn (ExprApp (v eighNames[mode], [ v $"g{mode}" ]))
                            Mutability = BindLet } ]
        @ [ for mode in 0 .. nRank - 1 ->
              let src = if mode = 0 then "x" else $"c{mode - 1}"
              sLet $"c{mode}" (syn (ExprApp (v mptNames[mode], [ v src; v $"q{mode}" ]))) ]
        @ [ for mode in 0 .. nRank - 1 ->
              // U_mode = leading ranks[mode] columns of q_mode (literal-index reads; bound to a let, tuple-of-variables boundary)
              sLet $"u{mode}"
                   (syn (ExprArrayLit
                        [ for i in 0 .. dims[mode] - 1 ->
                            syn (ExprArrayLit
                                [ for r in 0 .. ranks[mode] - 1 ->
                                    idx2 $"q{mode}" (iLit i) (iLit r) ]) ])) ]
    let retTuple =
        tupleE(v $"c{nRank - 1}" :: [ for mode in 0 .. nRank - 1 -> v $"u{mode}" ])
    let retTy =
        TyTuple (tyFloatTensor ranks :: [ for mode in 0 .. nRank - 1 -> tyFloatMat dims[mode] ranks[mode] ])
    mkFunc name [ ("x", tyFloatTensor dims) ] retTy (blockE (stmts, Some retTuple))
