// The typed AST resulting from type checking. Every expression node carries
// its inferred type, enabling IDE hover info, incremental type checking, and
// a clean separation of type inference from IR lowering. Mirrors Ast's
// structure but with type annotations and pre-computed symmetry information
// for combinator applications.

module Blade.TypedAst

open Blade.Ast
open Blade.IR
open Blade.Types

// Span and noSpan are inherited from Blade.Ast via 'open'.

type TypedVarInfo = {
    Name: string
    Type: IRType
    Identity: ArrayIdentity option
    IsMutable: bool
    VarId: IRId
}

type TypedParam = {
    Name: string
    Type: IRType
    Index: int
    VarId: IRId
    /// Typed default value expression, checked at the lambda declaration with
    /// the params in scope (it references required params by their VarIds).
    /// Consumed by the kernel-apply seam, which binds an omitted trailing
    /// param as a body-entry TExprLet over this expr; direct calls re-type
    /// the SURFACE default at the call site instead. None on required params
    /// and every synthesized param.
    Default: TypedExpr option
    /// The literal lengths this parameter's type states at its declaration
    /// (TypeCheckSupport.statedLengthsOf), kept through every instance.
    Stated: StatedLength list
    /// Source span of the parameter's NAME TOKEN, carried through from
    /// Ast.ParamDecl/LambdaParam so `references[]` can point go-to-definition
    /// at it. `noSpan` on synthesized params (the kernels elaborators invent).
    NameSpan: Span
}

// (`and`, not `type`: TypedParam.Default references TypedExpr, so it joins
// the TypedLambdaInfo/TypedExpr recursive group.)
and TypedLambdaInfo = {
    Params: TypedParam list
    Body: TypedExpr
    ReturnType: IRType
    CommGroups: int list list
    /// `where anticomm(...)` groups, by parameter index: the signed twin of
    /// CommGroups. Licensed output storage is the strict simplex (AntisymIdx<r,
    /// n>: no diagonal, negate on swapped reads), not the inclusive triangle.
    /// Kept separate from CommGroups so validators can distinguish a declared
    /// comm on a PNeg body from a declared anticomm on a PInv body.
    AntisymGroups: int list list
    /// Per-parameter sign parity of the body (`Types.KernelSignParity`, decl
    /// order), feeding `IRLoopStructure.deduceWreathTie`'s soundness gate. Populated only
    /// when this lambda reaches the seam as a kernel; other construction sites
    /// leave it empty (read as all-unknown). Lowering copies it onto the
    /// lifted `IRCallable` so codegen and the interpreter agree on the tie.
    SignParities: KernelSignParity list
    Captures: TypedVarInfo list
    IsCommutative: bool
    // Parallelization strategy assignments (see WhereClause.Parallel),
    // propagated from the lambda's where-clause. Today 0 or 1 element.
    Parallel: ParallelStrategy list
    // Self-binding for a named, recursive lambda: Some (name, id) when this is
    // `let const name = lambda(...)` (including the nested-`function` desugar)
    // and its body refers to itself. Threaded to Lowering so the lifted
    // callable keeps the real name/id and can call itself in emitted C++.
    SelfBinding: (string * IRId) option
}

and TypedMethodForInfo = {
    Arrays: TypedExpr list
    Identities: ArrayIdentity list
    ArrayTypes: IRArrayType list
    SDimsPerArray: int list
    TotalSDims: int
    SharedIndexTypes: IRIndexType list  // For co-iteration: shared iteration records (empty = not co-iteration; multi = product space)
}

and TypedObjectForInfo = {
    Kernel: TypedExpr
    CommGroups: int list list
    InputRanks: int list
    OutputRank: int
}

// Application info for the <@> combinator.
and TypedApplyInfo = {
    AlgebraRequest: (IRId * Span) option
    Loop: TypedExpr                         // Provenance: TExprMethodFor, TExprObjectFor, or TExprCompose(OpComposeObj,...)
    Kernel: TypedExpr
    Arrays: TypedExpr list                  // The actual array expressions
    Identities: ArrayIdentity list          // Array identity tracking (for symmetry)
    ArrayTypes: IRArrayType list            // Array type info
    SharedIndexTypes: IRIndexType list      // For co-iteration (zip): shared records (empty = not co-iteration)
    SymcomStates: SymcomState list
    TriangularLevels: bool list
    SDimsPerArray: int list
    KernelInputRanks: int list
    KernelOutputRank: int
    KernelTDims: IRIndexType list           // T-dimension index types from kernel return type
    SpeedupFactor: int64
    ReynoldsSpeedup: int64
    HasReynolds: bool
    OutputType: IRType
    IsCoIteration: bool
    /// True when Loop = TExprCompose(OpComposeObj, _, _) (or a TExprVar
    /// resolving to one), which puts input arrays in the Kernel slot rather
    /// than a callable; Lowering routes to IRComposeApply instead of
    /// IRApplyCombinator. Defaults to false for ordinary applies.
    IsComposeApply: bool
    /// The application was written as a stage, `f <$> c` with an f that returns
    /// an array for a cell (gap G671; TypeCheckInfer.inferStageOver): StageZero
    /// judges it as it judges a stage.
    IsRowStage: bool
}

and TypedStmt =
    | TStmtLet of TypedBinding
    | TStmtAssign of lhs: TypedExpr * rhs: TypedExpr
    | TStmtExpr of TypedExpr
    | TStmtForIn of varName: string * varId: IRId * lo: TypedExpr * hi: TypedExpr * body: TypedStmt list

and TypedExpr = {
    /// A retyping can keep the very same variable or structural chain
    /// for lowering without preserving the operand's sharing evidence.
    /// Checked identities return their operand intact, including this flag.
    IdentityBoundary: bool
    /// The written type that stands on this node (IdentityBoundary) has a type LETTER where a unit would stand: the unit
    /// is the call's, and the program wrote none (decision G769).
    UnitLeft: bool
    Kind: TypedExprKind
    Type: IRType
    Span: Span
}

and TypedExprKind =
    // Literals
    | TExprLit of Literal
    // Wildcard hole `_` (typed sibling of TPatWild). Carries a hole type so it
    // flows through tuple inference; reaching lowering/codegen unconsumed is an error.
    | TExprWildcard
    
    // Variables and names
    | TExprVar of name: string * varId: IRId * identity: ArrayIdentity option
    | TExprQualified of names: string list
    
    // Binary and unary operations
    | TExprBinOp of BinOpMode * BinOp * TypedExpr * TypedExpr
    | TExprUnaryOp of UnaryOp * TypedExpr
    
    // Function application (also used for array indexing)
    | TExprApp of func: TypedExpr * args: TypedExpr list
    
    // Poly-tuple indexing: args[k]
    | TExprTupleIndex of tuple: TypedExpr * index: TypedExpr

    // Pack tail from cons-destructuring `let head :: tail = pack`; `drop` is
    // the number of leading elements peeled. Lowers to IRPolyTail, expanded
    // into trailing pack params by arity-monomorphization. Only for Poly pack
    // scrutinees (tuples keep the TExprTuple-of-projections desugaring).
    | TExprPolyTail of pack: TypedExpr * drop: int
    
    // Field access
    | TExprField of TypedExpr * field: string * fieldIndex: int
    
    // Lambda
    | TExprLambda of TypedLambdaInfo
    
    // Let binding
    | TExprLet of name: string * varId: IRId * value: TypedExpr * body: TypedExpr
    
    // Match expression
    | TExprMatch of scrutinee: TypedExpr * cases: TypedMatchCase list
    
    // If-then-else
    | TExprIf of cond: TypedExpr * thenBr: TypedExpr * elseBr: TypedExpr
    
    // Tuple construction
    | TExprTuple of TypedExpr list
    
    // Complex literal `complex(re, im)`. Distinct from TExprTuple to preserve
    // scalar nature: runtime layout is two floats (std::complex<double>),
    // typed as scalar IRTScalar ETComplex64/128. Lowering routes to IRLitComplex.
    | TExprComplexLit of re: TypedExpr * im: TypedExpr

    // Fused multiply-add `fma(a, b, c)` = a*b + c with ONE rounding. A
    // dedicated node rather than a binop chain because the fusion is the
    // semantics: an IR pass that saw `a*b` and `+ c` as separate nodes could
    // legally split them, and a split fma is not an fma (TwoProd's error
    // term would come out exactly 0). All three operands Float64; lowers to
    // IRFma, rendered std::fma / Math.FusedMultiplyAdd / llvm.fma.f64.
    | TExprFma of a: TypedExpr * b: TypedExpr * c: TypedExpr
    
    // Array literal
    | TExprArrayLit of elems: TypedExpr list * arrayType: IRArrayType
    
    // Loop constructs
    | TExprMethodFor of TypedMethodForInfo
    | TExprObjectFor of TypedObjectForInfo
    
    // Combinator application (with pre-computed symmetry info)
    | TExprApply of TypedApplyInfo
    
    // Other combinators (simpler, no symmetry analysis needed)
    | TExprBind of TypedExpr * TypedExpr
    | TExprParallel of TypedExpr * TypedExpr
    | TExprFusion of TypedExpr * TypedExpr
    | TExprFunctorMap of func: TypedExpr * comp: TypedExpr
    | TExprChoice of TypedExpr * TypedExpr
    // <|:> allocated-fallback: read left where its storage has the cell,
    // else right. Distinct from TExprChoice (zero-vs-nonzero on VALUES):
    // fallback keys on STORAGE (compound mask bit / dense pointer chain).
    | TExprFallback of TypedExpr * TypedExpr
    | TExprCompose of BinOp * TypedExpr * TypedExpr
    
    // Virtual arrays
    | TExprRange of indexTypes: IRIndexType list
    | TExprDotDot of lo: TypedExpr * hi: TypedExpr
    | TExprReverse of indexType: IRIndexType
    // halo<Inner, [offsets]> has no typed node -- it typechecks to a
    // TExprRange over a "__halowin|"-tagged slot (TypeCheck.haloSlotOf); the
    // per-slot center offset is re-derived from the tag at loop building.
    
    // Zip and stack
    | TExprZip of TypedExpr list
    | TExprStack of TypedExpr list
    | TExprJoin of arrays: TypedExpr list * dim: int
    /// subset(A, d, lo..hi): the positions lo, ..., hi - 1 of axis `dim`; a bound that folds is its literal
    | TExprSubset of array: TypedExpr * dim: int * lo: TypedExpr * hi: TypedExpr
    
    // Special forms
    | TExprPure of TypedExpr
    | TExprCompute of TypedExpr
    | TExprRead of TypedExpr
    // fill_random(mod): internal builtin, random-filled array constructor. Type
    // comes from the binding annotation, so only appears as an annotated
    // let-binding value. Lowering records it in RandomInits; `modulus` is the
    // argument to rand() % modulus.
    | TExprFillRandom of modulus: TypedExpr
    // rand.<fam>(key, params..., shape): internal builtin, deterministic
    // random-array constructor, self-typed from the shape argument. Lowering
    // records (kind, key, pars, weights) in RandomInits. `kind` is the family
    // name ("uniform" | "normal" | "exponential" | "gamma" | "poisson" |
    // "bernoulli" | "beta" | "categorical"); `pars` are the family's runtime
    // Float64 SCALAR parameters in surface order (empty for uniform/normal, one
    // for exponential/poisson/bernoulli, two for gamma/beta) -- ordinary typed
    // expressions, evaluated once per fill, NOT per draw; `dims` are the
    // static extents.
    //
    // `weights` is the SECOND parameter channel, and is `Some` only for
    // `categorical` (whose `pars` is correspondingly empty). It is an
    // ARRAY-valued parameter -- a rank-1 Float64 array -- carried separately
    // from `pars` because it is shaped differently at every stage downstream:
    // codegen passes a pool pointer plus a length where a scalar par passes one
    // `(double)` cast, and the interpreter unwraps a VArray where a scalar par
    // evaluates to a number. Folding it into `pars` would make every consumer
    // re-discover which entries are arrays.
    //
    // The paired int is the weights array's STATIC extent, pinned by the
    // checker off the argument's own type. It rides along rather than being
    // re-read from the TypedExpr's type downstream so that the "is this extent
    // static?" question is asked (and refused) in exactly one place.
    //
    // `inlineDraw`: for an ADDRESSED (`_at`) draw, the same samples as an ordinary
    // expression -- a map over the shape whose cell is `__rand_sample_at` of
    // the cell's own address (D13). A top-level `let` keeps the fill
    // (Lowering's TDeclLet intercept); anywhere else -- a function body, a
    // nested expression -- lowers this instead. `dims = []` with no inline is
    // that per-sample draw itself (a scalar). `typedExprChildren` deliberately
    // does NOT list `inlineDraw` (its operands are the node's own children,
    // re-typed), so module-wide typed walkers do not see the block; it is
    // consumed only by Lowering.
    | TExprRandGen of kind: string * key: TypedExpr * pars: TypedExpr list * weights: (TypedExpr * int) option * address: (TypedExpr * TypedExpr) option * dims: int list * inlineDraw: TypedExpr option
    | TExprGuard of cond: TypedExpr * body: TypedExpr
    | TExprZero
    | TExprReynolds of kernel: TypedExpr * isAntisymmetric: bool
    
    // Arity special forms
    | TExprArity of paramName: string
    | TExprRank of TypedExpr
    
    // Filtered array
    | TExprMask of array: TypedExpr * pred: TypedExpr
    | TExprCompound of dense: TypedExpr * mask: TypedExpr
    | TExprSparse of values: TypedExpr * keys: TypedExpr
    | TExprIntersect of TypedExpr * TypedExpr
    | TExprUnion of TypedExpr * TypedExpr
    | TExprUnique of array: TypedExpr
    | TExprContains of array: TypedExpr * value: TypedExpr
    /// `display.emit(mime, data[, meta])`: write one display frame to stdout,
    /// evaluate to `true`. Everything except `data` is fixed at elaboration
    /// time (Blade.Display.Elaborate) -- `head` is the frame JSON up to and
    /// including `"data":`, `quoted` says whether the payload goes out as a
    /// quoted JSON string or an inline JSON value, `metaTail` is the user
    /// `meta` object minus its braces. Byte format: Blade.Display.Frame.
    ///
    /// `id` is `None` for `display.emit` -- the frame's `meta.id` is then the
    /// run's `<SessionTag><ordinal>` -- and `Some e` for `display.emit_id`,
    /// whose id is that runtime String instead. One node rather than two
    /// because the two spellings differ in exactly this operand: everything
    /// downstream (typing, lowering, both back ends) would otherwise be
    /// duplicated verbatim.
    | TExprDisplayEmit of head: string * quoted: bool * data: TypedExpr * metaTail: string * id: TypedExpr option
    /// `display.json_array(A)`: render a rank-1 or rank-2 numeric array as
    /// JSON text (String). `rank` is pinned at typecheck so both back ends
    /// pick the 1-D/2-D serializer without re-resolving the type. Number
    /// formatting is the byte-parity 15-significant-digit print rule.
    /// `mask` is the second form, `display.json_array(A, m)`: a Bool array of
    /// A's shape; a cell where it is false is written as `null`.
    | TExprDisplayJson of rank: int * data: TypedExpr * mask: TypedExpr option
    /// `display.json_num(x)`: render a numeric scalar as JSON text (String),
    /// same formatting rule as TExprDisplayJson.
    | TExprDisplayNum of data: TypedExpr
    /// `display.json_string(s)`: render a String as a QUOTED, escaped JSON
    /// string. The escape table is Blade.Display.Frame.escape's, shared with
    /// the quoted-payload path.
    | TExprDisplayStr of data: TypedExpr
    | TExprGroupBy of values: TypedExpr * grouping: TypedExpr
    | TExprGroupKeys of keys: TypedExpr list
    /// group_bucket(gk): row -> bucket over the grouping's source index space.
    | TExprGroupBucket of grouping: TypedExpr
    /// segments(A): the STRUCTURAL grouping of a `Chunked` axis
    /// (docs/plans/structural/07 §2.2) -- a GroupKeys whose partition is
    /// the segment table: `offsets` are the run boundaries `[0; ..; N]`,
    /// `labels` the file labels of a file-segmented axis. No key array,
    /// no CSR: the permutation is the identity.
    | TExprSegments of alias: string * offsets: int64 list * labels: string list option
    /// segments(C0, C1): the PRODUCT grouping of two segmented slots of a
    /// rank-2 array (docs/plans/structural/07 §4.1b): one group per tile
    /// (g0, g1) in slot order, the member the tile's cells row-major.
    /// `bounds` are the per-slot run boundaries `[0; ..; N_d]`.
    | TExprSegmentsGrid of aliases: string list * bounds: int64 list list
    /// ungroup(G) of a grid grouping: the tiles written back over the two
    /// source axes.
    | TExprUngroupGrid of grouped: TypedExpr * sources: IRIndexType list * bounds: int64 list list
    /// ungroup(G): the inverse of `group_by(_, segments(A))` -- G's rows
    /// reassembled over the SOURCE axis `source` (§2.3, §3.3).
    | TExprUngroup of grouped: TypedExpr * source: IRIndexType
    /// ungroup([r1, .., rF], A): the per-file arrays of a file-segmented axis
    /// assembled over the axis (§2.7: the inverse of `files(A)` applied to
    /// explicit rows -- how a variable that lives in several stores is
    /// named over the tiled axis). Rows are bare names; `offsets` are the
    /// file boundaries.
    | TExprUngroupRows of rows: TypedExpr list * offsets: int64 list * source: IRIndexType
    | TExprSort of array: TypedExpr * key: TypedExpr
    | TExprReduce of array: TypedExpr * kernel: TypedExpr * init: TypedExpr option
    | TExprProdSum of args: TypedExpr list  // prodsum(x1..xk): fused sum_t prod_l x_l(t) over rank-1 arrays
    | TExprTranspose of array: TypedExpr * dim1: int * dim2: int
    | TExprDecompact of array: TypedExpr * dim: int
    | TExprGram of left: TypedExpr * right: TypedExpr * isSameArray: bool
    /// gram_apply(A, B, x) = A * (B^H * x): the action of gram(A, B) on x
    /// (rank-1 result over A's leading axis); no m x p matrix is formed.
    | TExprGramApply of left: TypedExpr * right: TypedExpr * vec: TypedExpr
    /// matmul(A, B): A(m x k) * B(k x n) -> dense m x n, routed through
    /// blade_linalg rather than synthesized as a Blade triple loop.
    | TExprMatmul of left: TypedExpr * right: TypedExpr
    /// eigh(S): symmetric/Hermitian eigendecomposition of a rank-2 square
    /// operand, yielding (Q, LAM): Q's columns the eigenvectors, LAM
    /// descending. Routed through blade_lapack when available at elaboration
    /// time; otherwise `math.eigh` expands to Blade Jacobi source instead.
    | TExprEigh of operand: TypedExpr
    /// solve(A, b): the general dense linear solve A.x = b by partial-pivoted
    /// LU, A rank-2 square and b rank-1 of the matching extent, yielding x.
    /// ALWAYS a first-class node (unlike eigh): the native arm is emitted LU
    /// loops whose operation order the interpreter's `A.solveArray` mirrors, so
    /// the byte-identity differential covers the code an ordinary build runs.
    /// The LAPACK `dgesv` route is an availability-gated replacement for those
    /// loops, not a precondition for the node existing.
    | TExprSolve of matrix: TypedExpr * rhs: TypedExpr
    /// `m.lu(A)` -> (LU, piv): the FACTORIZATION VALUE of plan-fortran-killer-2
    /// section 6.2 -- an ordinary tuple of two fresh arrays (the packed L\U
    /// factor, n x n Float64; the pivot rows, n Int64), immutable by
    /// construction (A was copied), consumed by the solve actions below.
    | TExprLu of matrix: TypedExpr
    /// `m.lu_solve(LU, piv, b)` / `m.lu_solve_t(LU, piv, b)`: x with A x = b
    /// (or A^T x = b) from a stored factorization, no refactoring.
    | TExprLuSolve of lu: TypedExpr * piv: TypedExpr * rhs: TypedExpr * transposed: bool
    | TExprArrayNegate of array: TypedExpr
    | TExprArrayConjugate of array: TypedExpr
    | TExprExtents of array: TypedExpr
    
    // Struct construction
    | TExprStruct of typeName: string * fields: (string * TypedExpr) list
    
    // Index expression (array indexing result)
    | TExprIndex of array: TypedExpr * indices: TypedExpr list * identity: ArrayIdentity option
    
    // Block expression (preserves statement structure for IDE support)
    | TExprBlock of stmts: TypedStmt list * finalExpr: TypedExpr option
    
    // Assignment expression
    | TExprAssign of lhs: TypedExpr * rhs: TypedExpr
    
    // Sequence (evaluated in order, result is last)
    | TExprSequence of TypedExpr list
    
    // Replicate
    | TExprReplicate of count: TypedExpr * body: TypedExpr
    
    // Alignment
    | TExprAlign of exprs: TypedExpr list * spec: Ast.AlignSpec option
    
    // Sectioned operator (e.g., (+) becomes a lambda)
    | TExprSection of BinOp

    // Partial application of operator (e.g., (+ 3) or (3 +))
    | TExprPartialApp of op: BinOp * arg: TypedExpr * isLeft: bool

    // Runtime constraint guard: emits `if (!(cond)) { panic(code, message); }`.
    // Synthesized by the checker for mutual-group joint bindings, struct
    // constraint checks, and the rec-array budget abort; not expressible in
    // surface syntax. `code` is the BLxxxx the panic renders (BL8001 for
    // value-constraint guards, BL8010 for the while-guard budget abort).
    | TExprConstraintCheck of cond: TypedExpr * code: string * message: string

    // Early exit from the ENCLOSING for-in loop when cond is true. Synthesized
    // ONLY by inferRecArray for the `while` guard on a recursive array's
    // inductive arm -- never parser-reachable, and only legal in for-in
    // statement position (the emitters refuse it anywhere a C++ `break`
    // could not stand).
    | TExprBreakIf of cond: TypedExpr

and TypedMatchCase = {
    Pattern: TypedPattern
    Guard: TypedExpr option
    Body: TypedExpr
}

and TypedPattern = {
    Kind: TypedPatternKind
    Type: IRType
    Bindings: (string * IRId * IRType) list  // Variables bound by this pattern
}

and TypedPatternKind =
    | TPatWild
    | TPatVar of name: string * varId: IRId
    | TPatLit of Literal
    | TPatTuple of TypedPattern list
    | TPatCons of TypedPattern * TypedPattern
    | TPatVariant of tag: string * payload: TypedPattern option * isEnum: bool
    | TPatStruct of typeName: string * fields: (string * TypedPattern) list
    | TPatGuarded of TypedPattern * TypedExpr

and TypedBinding = {
    Name: string
    VarId: IRId
    Type: IRType
    Identity: ArrayIdentity option
    IsMutable: bool
    /// Declared `let mut` (`IsMutable` is true for a plain `let` too: both
    /// are assignable in their scope). Read by lowering for the rule on who
    /// may write a captured binding (formalism 2.7; deep review D9).
    IsLetMut: bool
    /// The binding carries a written type (`let r: Float64<meter> = ..`): its
    /// unit is the annotation's, whatever the value's nodes say (the unit walks).
    Ascribed: bool
    Value: TypedExpr
    /// Destructured sub-bindings: (name, varId, type) for PatTuple/PatCons/PatStruct
    SubBindings: (string * IRId * IRType) list
    /// How Lowering derives each SubBindings entry -- without it, `head ::
    /// tail` is indistinguishable from a tuple pattern and miscompiles into
    /// two positional projections. See DestructureShape.
    Destructure: DestructureShape
    /// Constraint guards run right after this binding (mutual-group joint
    /// checks). IRIds are allocated directly after the SubBinding ids, since
    /// module emission is IRId-ordered and later fresh ids would run too late.
    /// A check whose id is BELOW the binding's runs before it: it reads what the
    /// binding copies (TypeCheckSupport.takeLengthChecks).
    PostChecks: (IRId * TypedExpr) list
    /// The binding's REAL type when the checker emitted it INERT (`Type` =
    /// `IRTUnit`, `Value` a unit literal) -- today only a DEFERRED former,
    /// `object_for(f)` over a `Poly<...>` kernel, which has no standalone
    /// runtime value (every `<@>` use rebuilds it inline). Display surfaces
    /// only (`ide check` bindings, the REPL echo): nothing downstream of the
    /// checker reads it, so its unresolved pack element type never reaches IR.
    ErasedType: IRType option
}

/// How a TypedBinding's SubBindings relate to its value. Lives on the binding
/// rather than each sub-binding entry because SubBindings' element shape is
/// consumed positionally by Cli.fs/Ide.fs/Zonk.fs for information only
/// Lowering needs.
and DestructureShape =
    /// Sub-binding i is element i of a tuple (or the field with its own name,
    /// for a struct scrutinee). Also the shape when there is no destructuring.
    | DSPositional
    /// Tuple pattern with each leaf's place stated explicitly: sub-binding k
    /// reads the component at `paths[k]`, one STRUCTURAL projection per step,
    /// outermost first (`let ((a, b), c) = v` reads `a` at [0; 0]). Stated
    /// rather than derived because a pattern position that binds NOTHING (a
    /// wildcard, a literal) still covers its component: deriving the place
    /// from the sub-binding's list position instead -- which is what
    /// DSPositional means -- compacts every later binder onto the leading
    /// components, so `let (_, g) = f(x)` silently bound g to element 0.
    /// The checker computes the paths once (TypeCheckIde.tuplePatternLeaves),
    /// from the same walk that types each leaf.
    | DSTupleAt of paths: int list list
    /// Cons split over a tuple scrutinee. `::` is right-associative, so a chain
    /// `a :: b :: rest` flattens into leading leaves [a; b] plus one rest leaf.
    /// Every leaf but the last is positional; the last takes the whole
    /// remainder (re-tupled), or the bare element if the remainder is one
    /// element (Blade has no 1-tuple).
    | DSConsRest

and TypedFunctionDecl = {
    /// The declaration's EMITTED name, unique in the program.
    Name: string
    /// The name the PROGRAM wrote, the one every user-facing surface shows.
    /// Equal to `Name`, except on an ARRAY INSTANCE of an arrow-parameter
    /// declaration (TypeEnv.ArrowVariant): its `Name` is the internal
    /// `<origin>__arrow<n>`, this is the origin's name (formalism 4.3 -- the
    /// instance is the same declaration, not a second one). Carried onto the
    /// IR callable (IRCallable.SourceName); `isArrayInstance` tells the two
    /// kinds apart.
    SourceName: string
    FuncId: IRId
    TypeParams: string list
    Params: TypedParam list
    ReturnType: IRType
    WhereClause: WhereClause option
    Body: TypedExpr
    CommGroups: int list list
    IsStatic: bool
    /// Source span of the function's NAME TOKEN (see Ast.FunctionDecl.NameSpan).
    NameSpan: Span
    /// Conservative effect summary of `Body` (Blade.Effects), computed by
    /// checkFunctionDecl with callees resolved through TypeEnv.FuncEffects;
    /// Lowering grafts it onto the IR callable.
    Effects: Blade.Effects.EffectSummary
}

// Typed type definitions, resolved from raw TypeDecl.
and TypedTypeDef =
    | TTDAlias of name: string * typeParams: string list * resolved: IRType
    | TTDStruct of name: string * typeParams: string list * fields: (string * IRType) list
    | TTDVariant of name: string * typeParams: string list * variants: (string * IRType option) list
    /// Index-type alias (`type RegionIdx = Idx<3>`), distinguished from
    /// TTDAlias so codegen emits `using RegionIdx = int64_t;` rather than a
    /// generic IRType alias.
    | TTDIndexType of name: string * idx: IRIndexType
    /// EnumIdx alias (`type LandType = EnumIdx<[101, 205, 307]>`), carrying
    /// the concrete value list for downstream reverse-lookup codegen.
    | TTDEnumIdx of name: string * idx: IRIndexType * values: EnumValue list
    /// Mutually constrained alias group (`type P1 = T1 and P2 = T2 where ...`);
    /// the joint constraint itself lives in TypeEnv.MutualGroups, not here.
    | TTDMutualGroup of members: (string * IRType) list

and TypedImplDecl = {
    ForType: TypeExpr
    TypeName: string
    Methods: TypedFunctionDecl list
}

and TypedDecl =
    | TDeclLet of TypedBinding
    | TDeclFunction of TypedFunctionDecl
    | TDeclType of TypedTypeDef
    | TDeclInterface of InterfaceDecl
    | TDeclImpl of TypedImplDecl
    | TDeclStatic of TypedBinding
    | TDeclUnit of UnitDecl
    | TDeclImport of QualifiedName * ImportStyle

type TypedModule = {
    Name: string list option     // Qualified module name
    Decls: TypedDecl list
}

type TypedProgram = {
    StructuralIdentities: Blade.StructuralReplay.Pending list
    Modules: TypedModule list
    /// What the checker recorded of the generic declarations' variables (Subst.DerivedVar): open source variable ->
    /// the open variables that are its real counterpart or its element. Monomorphization binds them with the source.
    DerivedTypeVars: Map<int, (int * DerivedKind) list>
}

/// An ARRAY INSTANCE of an arrow-parameter declaration (TypeEnv.ArrowVariant,
/// TypedFunctionDecl.SourceName): the origin re-checked with an arrow
/// parameter fixed to an array. It is the SAME declaration as far as the
/// program is concerned -- its body is the origin's source, its spans the
/// origin's -- so a surface listing what the program declares skips it.
let isArrayInstance (f: TypedFunctionDecl) : bool = f.Name <> f.SourceName

/// Each array instance's binder id -> its ORIGIN declaration's, for the
/// instances whose origin is in `tp` (the declaration of the instance's
/// SourceName at the instance's own name span -- the instance is checked from
/// the origin's source, so the two share it). A call that targets an instance
/// (`walk(A, 2)` names the instance's id) is a use of the origin.
let arrayInstanceOrigins (tp: TypedProgram) : Map<IRId, IRId> =
    let funcs =
        [ for m in tp.Modules do
            for d in m.Decls do
                match d with
                | TDeclFunction f -> yield f
                | _ -> () ]
    let origins =
        funcs
        |> List.filter (isArrayInstance >> not)
        |> List.map (fun f -> ((f.Name, f.NameSpan), f.FuncId))
        |> Map.ofList
    funcs
    |> List.filter isArrayInstance
    |> List.choose (fun f ->
        Map.tryFind (f.SourceName, f.NameSpan) origins |> Option.map (fun o -> (f.FuncId, o)))
    |> Map.ofList

/// The typed program as the PROGRAM wrote it: every array instance dropped
/// (isArrayInstance). What the editor-facing collectors (Ide.fs) and the
/// REPL's session listing read; lowering keeps the instances. A use of an
/// instance elsewhere in the program still names the instance's id --
/// arrayInstanceOrigins maps it back to the declaration.
let withoutArrayInstances (tp: TypedProgram) : TypedProgram =
    { tp with
        Modules =
            tp.Modules |> List.map (fun m ->
                { m with
                    Decls =
                        m.Decls |> List.filter (fun d ->
                            match d with
                            | TDeclFunction f -> not (isArrayInstance f)
                            | _ -> true) }) }

/// A negative integer literal as the typed AST spells it: a negation whose
/// operand is an integer literal; answers n, the literal UNDER the negation
/// (cleanup K11). Does NOT match a negation of any other operand nor a bare
/// integer literal. The parser's spelling is Ast.(|AstNegIntLit|_|), the IR's
/// IR.(|NegIntLit|_|).
[<return: Struct>]
let (|TNegIntLit|_|) (kind: TypedExprKind) : int64 voption =
    match kind with
    | TExprUnaryOp (OpNeg, { Kind = TExprLit (LitInt n) }) -> ValueSome n
    | _ -> ValueNone

/// An expression made only of numeric literals, by SHAPE alone: the arms of
/// TypeCheckSupport.isLiteralOnly without its judgment of the types, for a
/// reader that runs once every width is settled (Zonk).
let rec literalShaped (e: TypedExpr) : bool =
    match e.Kind with
    | TExprLit (LitInt _ | LitFloat _) -> true
    | TExprUnaryOp ((OpNeg | OpMath _), x) -> literalShaped x
    | TExprBinOp (Elementwise, (OpAdd | OpSub | OpMul | OpDiv | OpMod | OpCaret | OpMath2 _), l, r) ->
        literalShaped l && literalShaped r
    | TExprComplexLit (re, im) -> literalShaped re && literalShaped im
    | _ -> false

/// Create a typed expression with a given kind and type
let mkTyped kind ty : TypedExpr =
    { IdentityBoundary = false; UnitLeft = false; Kind = kind; Type = ty; Span = noSpan }

/// Create a typed expression with span
let mkTypedSpan kind ty span : TypedExpr = 
    { IdentityBoundary = false; UnitLeft = false; Kind = kind; Type = ty; Span = span }

/// Create a typed literal
let mkLit lit ty = mkTyped (TExprLit lit) ty

/// THE UNSEEDED MARKER (gap G74). An unseeded `(+)` fold over a deferred
/// computation has no seed: its value is the left fold of its cells. The
/// checker still synthesizes the fold's base seed (the section's `+0.0` /
/// `0` / `zero`, exactly as before) because the fused terminal needs one, and
/// marks it with THIS span, which no source expression can carry (line 0, a
/// file name no path has). Lowering (`lowerUnseededSeed`) turns the mark into
/// the IR node `IRUnseededSeed`, which keeps the provenance until
/// `resolveUnseededSeedsModule` (after monomorphization, before the optimizer)
/// knows the fold's EFFECTIVE route: on an obligatorily serial one --
/// `BLADE_FP_REPRO=1`, a `where repro` body, a repro-vetoed kernel, a deferred
/// map body that may WRITE -- the seed becomes the EXACT identity (`-0.0` for a
/// real float, `(-0.0, -0.0)` complex; formalism 2.4's identity insertion), so
/// the seeded chain is the head-peeled one bit for bit; on a licensed route the
/// base seed is kept unchanged (a licensed fold's signed zero is the
/// licence's, G40). The mark is never a value: nothing but Lowering reads it.
/// (The rank >= 2 full fold's accumulator loop is serial on every route and
/// takes the identity at the checker directly; it carries no mark.)
let unseededSeedSpan : Span =
    { StartLine = 0; StartCol = -74; EndLine = 0; EndCol = -74; File = Some "<unseeded fold seed>" }

/// Mark a checker-synthesized `(+)` seed as the seed of an UNSEEDED fold.
let markUnseeded (e: TypedExpr) : TypedExpr = { e with Span = unseededSeedSpan }

/// Is this typed expression a marked unseeded-fold seed?
let isUnseededSeed (e: TypedExpr) : bool = e.Span = unseededSeedSpan

/// THE KEPT SPINE NAME (gap G235 (a), formalism 10.2 / G214). A fused fold
/// `reduce(p, k, s)` over a named deferred map p normally splices p's RESOLVED
/// producer into the terminal, so the fold re-walks p's inputs. When a capture
/// of the fold kernel forces p under its own name before the traversal (a
/// captured map of p, an alias of p, p itself), the traversal must read that
/// SNAPSHOT -- a seed that writes an input of p runs after the force. The
/// checker then keeps the spine's NAME as the terminal's child, wrapped in a
/// `TExprCompute` carrying THIS span (no source expression has it: line 0, a
/// file name no path has), and Lowering lowers exactly such a child to
/// `IRReduceCompute (IRVar p, ..)`, whose fused-terminal path in every lane runs
/// the ordered capture prelude and then folds the stored spine. The decision
/// rides on the FOLD NODE itself (spans survive zonking, as the unseeded mark
/// does): an earlier side table keyed on the spine occurrence's (binder, span)
/// could confuse two folds over one p whose synthesized nodes share a span
/// (Ast.setSynthSpan; wave-end fable review). The wrapper is never a value:
/// nothing but Lowering's TExprReduce arm reads it.
let keptSpineSpan : Span =
    { StartLine = 0; StartCol = -235; EndLine = 0; EndCol = -235; File = Some "<kept fold spine>" }

/// Mark a fold's spine variable as KEPT (the child of the fused terminal).
let markKeptSpine (spine: TypedExpr) : TypedExpr =
    mkTypedSpan (TExprCompute spine) spine.Type keptSpineSpan

/// Create a typed variable reference
let mkVar name varId identity ty = 
    mkTyped (TExprVar (name, varId, identity)) ty

/// Create a typed binary operation
let mkBinOp mode op left right ty =
    mkTyped (TExprBinOp (mode, op, left, right)) ty

/// Create a typed application
let mkApp func args ty =
    mkTyped (TExprApp (func, args)) ty

/// Create a typed let binding expression
let mkLet name varId value body ty =
    mkTyped (TExprLet (name, varId, value, body)) ty

/// Create a typed if-then-else
let mkIf cond thenBr elseBr ty =
    mkTyped (TExprIf (cond, thenBr, elseBr)) ty

/// Create a typed tuple
let mkTuple elems ty =
    mkTyped (TExprTuple elems) ty
