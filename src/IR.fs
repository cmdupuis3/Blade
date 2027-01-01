// Blade-DSL Intermediate Representation
// Lowered from AST, ready for optimization and code generation
// Implements the Structural Trinity: Loop Reification, Arity Polymorphism, Dimensional Currying

module Blade.IR

open Blade.Types

open System

// Core Type Definitions

/// Unique identifier for IR values
/// Index type in IR - represents a single dimension's structure
type IRLit =
    | IRLitInt of int64
    | IRLitFloat of float
    /// A float literal RECONCILED to a Float32 position (lowerLiteralValued):
    /// width is part of the literal so `typeOf` answers ETFloat32 and codegen
    /// emits an `f`-suffixed C++ literal -- a width-less `1.0` beside float
    /// operands promotes the op to double and then narrows at the store,
    /// which -Werror=float-conversion rejects.
    | IRLitFloat32 of float32
    | IRLitBool of bool
    | IRLitString of string
    | IRLitUnit

/// Binary operations
type IRBinOp =
    | IRAdd | IRSub | IRMul | IRDiv | IRMod | IRCaret  // ^ for power
    | IREq | IRNeq | IRLt | IRLe | IRGt | IRGe
    | IRAnd | IROr
    /// Binary math intrinsic (atan2 / log_base / hypot / min / max), lowered from Ast.OpMath2.
    /// Renders as a CALL, not an infix operator -- the same shape IRCaret
    /// already needs (`pow(l, r)`). Always real-valued Float64.
    | IRMath2 of string

/// Mode for binary array operations
type IRBinOpMode =
    | IRElementwise   // a + b (zip iteration)
    | IROuter         // a [+] b (cross iteration)

/// WHERE IN THE SOURCE an IR node came from -- carried by the two node kinds
/// whose evaluation can PANIC at run time with no other way to say where:
/// `IRBinOp` (integer `/` `%` by zero, a negative integer exponent: BL8013)
/// and `IRCast` (float->int of NaN / out of range: BL8014). The panic prints
/// `  --> file:line` from it, exactly as IRConstraintCheck's span does.
///
/// NOT part of the node's identity. Equality, hashing and comparison all
/// treat every SrcLoc as the same value, so two `a / b` written on different
/// lines are still the same expression to every pass that compares nodes
/// structurally -- let-level CSE (Optimize.fs, HashIdentity.Structural),
/// fusion keys, the kernel dedup tables. Without that, carrying a location
/// would silently cost the optimizations that depend on structural equality.
///
/// Zero run-time cost: the location is two constants emitted into the cold
/// panic branch the guard already had; the hot path is unchanged.
///
/// It also carries ONE PROOF about an integer `/` or `%` by a positive literal:
/// `SignFree` = the dividend is never negative at any run of this node (rule
/// `sign-free-division`, OptimizeRanges.markSignFreeModule), so a generator may
/// divide unsigned. That mark IS part of the identity: two divisions of the
/// same text, one proved and one not, must never be merged.
[<AllowNullLiteral>]
type SrcLoc(span: Blade.Ast.Span, signFree: bool, platformMath: bool) =
    new(span: Blade.Ast.Span) = SrcLoc(span, false, false)
    new(span: Blade.Ast.Span, signFree: bool) = SrcLoc(span, signFree, false)
    member _.Span = span
    member _.SignFree = signFree
    /// On a `^` with a floating exponent: the platform libm's pow, not Blade's own (what `libmMark` is to the names of
    /// `IRMath`). Part of the identity, as SignFree is.
    member _.PlatformMath = platformMath
    /// The anonymous location: no file, no line. Synthesized nodes (an
    /// optimizer's rebuild, an elaborator's generated arithmetic) carry it.
    static member Nowhere = SrcLoc(Blade.Ast.noSpan)
    static member Of(span: Blade.Ast.Span) = SrcLoc(span)
    override _.Equals(other: obj) =
        match other with
        | :? SrcLoc as o -> o.SignFree = signFree && o.PlatformMath = platformMath
        | _ -> not signFree && not platformMath
    override _.GetHashCode() = (if signFree then 1 else 0) + (if platformMath then 2 else 0)
    override _.ToString() =
        match span.File with
        | Some f when span.StartLine > 0 -> $"{f}:{span.StartLine}"
        | _ -> if span.StartLine > 0 then $"line {span.StartLine}" else "<no location>"
    interface System.IComparable with
        member _.CompareTo(other: obj) =
            match other with
            | :? SrcLoc as o -> compare (signFree, platformMath) (o.SignFree, o.PlatformMath)
            | _ -> compare (signFree, platformMath) (false, false)
    // Its key text (StableKey.text) is its location, as the percent-A keys it
    // replaced printed it: a key over-distinguishes locations (never merges two
    // values a cache keeps apart), so the caches keyed on types dedupe as before.
    interface Blade.StableKey.IStableKey with
        member this.StableKeyText = (if signFree then "@+" else "@") + (if platformMath then "p" else "") + Blade.StableKey.quote (this.ToString())

/// The functions Blade defines itself (src/BladeMath.fs, src/cpp/blade_math.h): in `IRMath name` the plain name is
/// Blade's function. The lowering puts `libmMark` before the name of a call that keeps the platform libm's value: one in
/// a `where repro` function, and every call under BLADE_FP_REPRO=1 or BLADE_MATH=libm. The mark is part of the name, so
/// it survives inlining and no pass merges the two. Over a COMPLEX operand both names are the C library's function.
let [<Literal>] libmMark = "libm."
let ownMathNames : string list = Blade.BladeMath.names
let mathBaseName (name: string) : string = if name.StartsWith libmMark then name.Substring libmMark.Length else name
/// Is this call Blade's own function (over a real operand)?
let isOwnMath (name: string) : bool = List.contains name ownMathNames
/// The name the lowering gives a call of `name`.
let markMath (inRepro: bool) (name: string) : string =
    // (`log_base` is a quotient of two logs: marked, both are the libm's)
    if (List.contains name ownMathNames || name = "log_base") && (inRepro || Blade.Toolchain.platformMath ()) then libmMark + name else name

/// What a NaN test guards (decision G848, docs/plans/plan-nan-poison.md): the
/// store a NaN would reach, or the decision it would make. `name` is the
/// binding the program wrote, where one is known.
type NanSite =
    /// The names it may be stored under: more than one where a build computes
    /// several stores in one loop and tests the last (NanPoison.dropRedundant).
    | NanStored of names: string list
    /// `what` as the program spells it (`>`, `hypot`, `a sort key`); `computing`
    /// names the binding or function whose value needs it.
    | NanDecides of what: string * computing: string option

/// The sentence BL8018 prints for a site, the same in every lane.
let nanSiteMessage (site: NanSite) : string =
    match site with
    | NanStored names ->
        // (`let (c, d) = ...` is one binding of the name `_(c,d)`)
        let names = names |> List.collect (fun n -> if n.StartsWith "_(" then n.Substring(2).TrimEnd(')').Split ',' |> List.ofArray else [ n ])
        // (the parser's name of an expression on its own line)
        match names |> List.partition (fun n -> n.StartsWith "__expr") with
        | [], [] -> "a NaN would be stored in an array"
        | _, [] -> "a NaN would be printed"
        | _, stored -> $"""a NaN would be stored in {stored |> List.map (fun n -> $"'{n}'") |> String.concat " or "}"""
    | NanDecides (what, Some n) -> $"a NaN would decide `{what}` while computing '{n}'"
    | NanDecides (what, None) -> $"a NaN would decide `{what}`"

/// Unary operations
type IRUnaryOp =
    | IRNeg | IRNot | IRConj
    | IRReal | IRImag | IRArg  // complex component/phase accessors
                              // (real/imag: identity/0 on real operands)
    | IRMath of string  // scalar math intrinsic (exp/log/sqrt/...);
                        // renders as std::<name>(arg), result Float64
                        // (complex operand preserves the complex type,
                        //  except abs which always yields the real magnitude)
    | IRCast of ElemType * SrcLoc  // explicit numeric cast (Float32(x)/Int64(floor(x))):
                          // result type is always the target element type.
                          // The SrcLoc is the cast's source position, for the
                          // BL8014 panic a float->int cast of NaN raises.
                          // Renders as static_cast<T>(arg) for real/int
                          // targets and the std::complex<T>(arg) constructor
                          // for complex targets. Legality (complex source
                          // never casts real; float->int only through a
                          // visible floor/ceil) is TypeCheck's job -- by the
                          // time this node exists the conversion is licensed.
    /// THE NaN TEST (BL8018): the operand itself, or a stop if it is a NaN (a
    /// complex number is one when either part is). Built only by
    /// NanPoison.markModule, under BLADE_NAN_POISON, on a scalar. A pass that
    /// moves an expression moves its tests; one that does not know the operator
    /// declines, and none may drop it but NanPoison.dropRedundant. See through it
    /// with `NanTested`, put it back with `nanRetest`.
    | IRNanTest of NanSite * SrcLoc
    /// Is the operand a NaN: the internal `isnan`. No program can write it.
    | IRIsNan

/// IR Expressions - SSA-like representation
type IRExpr =
    | IRLit of IRLit
    | IRVar of id: IRId * ty: IRTypeG<IRExpr>
    | IRParam of name: string * idx: int * ty: IRTypeG<IRExpr>
    | IRBinOp of IRBinOpMode * IRBinOp * IRExpr * IRExpr * SrcLoc
    | IRUnaryOp of IRUnaryOp * IRExpr
    | IRArrayLit of IRExpr list * IRArrayTypeG<IRExpr>
    | IRIndex of array: IRExpr * index: IRExpr list * identity: ArrayIdentity option
    | IRCurry of array: IRExpr * index: IRExpr * resultRank: int
    /// A call. `loc` is the source position of the call (R11: the
    /// post-monomorphization argument judgment, Lowering.refuseArgumentConversions,
    /// reports a refused argument there); equality-inert like every SrcLoc.
    /// Written and matched through the `IRApp` constructor / view below, which
    /// carry no location: only the builders that know the span (Lowering) and
    /// the rebuilders that must keep it (IR.withChildren, substTypes, the
    /// monomorphizers' call redirections) name `IRAppAt`.
    | IRAppAt of func: IRExpr * args: IRExpr list * retType: IRTypeG<IRExpr> * loc: SrcLoc
    | IRTuple of IRExpr list
    // std::complex<double>(re, im) at codegen. Distinct from IRTuple: Complex
    // is a scalar throughout the IR. Components are arbitrary float-typed
    // IRExpr, not just literals -- supports `complex(x, y)` for x, y: Float64.
    | IRComplex of re: IRExpr * im: IRExpr
    /// Fused multiply-add a*b + c, ONE rounding (std::fma / Math.FusedMultiplyAdd
    /// / llvm.fma.f64). Lowered from TExprFma; a scalar Float64 node. The
    /// fusion is the meaning, which is why it is a node and not an IRBinOp
    /// pair: it is bit-identical on every lane REGARDLESS of BLADE_FP_CONTRACT,
    /// where a*b + c is not (see the header of Build.fs).
    | IRFma of a: IRExpr * b: IRExpr * c: IRExpr
    /// ONE SAMPLE of an addressed rand family (`<fam>_at`, D13): args are the
    /// key, the stream key, the sample index, then the family's Float64
    /// parameters; `weights` is categorical's array and its static extent.
    /// A pure function of its operands -- `blade_rand::<kind>_one` in C++,
    /// RandMirror.drawsAt at one sample in the interpreter -- so it is an
    /// ordinary scalar (Float64; Int64 for categorical_at). Its range guards
    /// are explicit checks beside it (TypeCheckInfer's inline draw).
    | IRRandAt of kind: string * args: IRExpr list * weights: (IRExpr * int) option
    | IRTupleProj of IRExpr * int * bool  // expr, index, isFlat (true=flat leaf index, false=structural type index)
    | IRTupleCons of head: IRExpr * tail: IRExpr
    | IRTupleDecons of tuple: IRExpr
    | IRFieldAccess of obj: IRExpr * field: string  // Struct field access: obj.field
    | IRStructLit of typeName: string * fields: (string * IRExpr) list  // Struct literal: T { f1 = e1, ... }
    | IRIf of cond: IRExpr * thenBr: IRExpr * elseBr: IRExpr
    | IRMatch of scrutinee: IRExpr * cases: IRMatchCase list
    | IRLet of IRId * value: IRExpr * body: IRExpr
    /// Resource statements, bound by unit lets. The begin let's id is the
    /// lifetime identity; the release names that id and the owned pools as
    /// ordinary IRVar children, so cloning/substitution cannot strand ids.
    /// This is an allocation boundary, not a source write or numeric licence.
    | IRBeginPoolScope of call: string
    | IRReleasePools of scope: IRExpr * pools: IRExpr list * call: string
    | IRMethodFor of MethodForInfo
    | IRObjectFor of ObjectForInfo
    | IRApplyCombinator of ApplyInfo
    /// Slot-inverted apply: `(object_for(f) >>@ object_for(g)) <@> arrays`.
    /// A canonical apply's kernel slot holds a callable; the compose case
    /// threads arrays through a composed-object chain instead. Kept as a
    /// separate variant so no consumer needs to inspect Loop's shape to tell
    /// the two apart. See `ComposeApplyInfo` below.
    | IRComposeApply of ComposeApplyInfo
    | IRBind of comp: IRExpr * cont: IRExpr
    | IRParallel of IRExpr * IRExpr * fusionDepth: int option
    | IRFusion of IRExpr * IRExpr
    | IRChoice of IRExpr * IRExpr
    // <|:> allocated-fallback: left where storage holds the cell, else right.
    // Distinct from IRChoice (value-level zero test) -- see TExprFallback.
    | IRFallback of IRExpr * IRExpr
    | IRArrayProduct of IRExpr * IRExpr
    | IRComposeObj of IRExpr * IRExpr
    | IRComposeMeth of IRExpr * IRExpr
    | IRCompose of IRExpr * IRExpr
    | IRFunctorMap of func: IRExpr * comp: IRExpr
    | IRPure of IRExpr
    | IRCompute of IRExpr
    | IRReynolds of kernel: IRExpr * isAntisymmetric: bool  // Reynolds combinator
    | IRGuard of cond: IRExpr * body: IRExpr
    | IRSequence of IRExpr list
    | IRReplicate of count: IRExpr * body: IRExpr
    | IRMask of array: IRExpr * pred: IRExpr  // mask(array, pred) - filter array by predicate
    /// `compound(dense, mask)` or `sparse(values, keys)` where it is no module binding of its own (decision
    /// D2.5): `ty` is the array it makes, whose first index says which of the two. A module binding of
    /// one is recorded beside the module (IRModule.CompoundInits / SparseInits), which the compaction plans read.
    | IRFiltered of source: IRExpr * selector: IRExpr * ty: IRTypeG<IRExpr>
    | IRIntersect of IRExpr * IRExpr          // intersect(A, B) - set intersection (deduplicated, order from A)
    | IRUnion of IRExpr * IRExpr              // union(A, B) - set union (deduplicated, A's elements first)
    | IRUnique of array: IRExpr               // unique(A) - dedup, first-occurrence order
    | IRContains of array: IRExpr * value: IRExpr  // contains(A, x) - membership test, returns bool
    /// display.emit(mime, data[, meta]) -- one display-frame line on stdout,
    /// evaluating to `true`. The only EFFECTFUL expression node in the IR:
    /// `head`/`quoted`/`metaTail` are elaboration-time constants (see
    /// TypedAst.TExprDisplayEmit) and `data` is the runtime String payload.
    /// Both back ends share Blade.Display.Frame's byte format -- the
    /// interpreter buffers, the compiled binary writes std::cout, and the
    /// differential gate pins the two together.
    ///
    /// `id` is None for `display.emit` (the frame's `meta.id` is the run's
    /// `<SessionTag><ordinal>`) and Some for `display.emit_id`, whose id is
    /// that runtime String. One node, one operand of difference: every walker,
    /// both back ends and the interpreter would otherwise carry a second arm
    /// that is a copy of the first.
    | IRDisplayEmit of head: string * quoted: bool * data: IRExpr * metaTail: string * id: IRExpr option
    /// display.json_array(A): rank-1/rank-2 numeric array -> JSON text
    /// (String). Pure (unlike IRDisplayEmit). `rank` pinned at typecheck;
    /// formatting is the shared 15-significant-digit byte-parity rule. `mask`
    /// (Bool, the data's shape): a cell where it is false goes out as `null`.
    | IRDisplayJson of rank: int * data: IRExpr * mask: IRExpr option
    /// display.json_num(x): numeric scalar -> JSON text (String). Pure.
    | IRDisplayNum of data: IRExpr
    /// display.json_string(s): String -> a QUOTED, escaped JSON string. Pure.
    | IRDisplayStr of data: IRExpr
    | IRGroupBy of values: IRExpr * grouping: IRExpr  // group_by(vals, gk) - apply grouping
    | IRGroupKeys of keys: IRExpr list               // group_keys(keys1, keys2, ...) - CSR grouping; multi-key => compound dispatch
    | IRGroupBucket of grouping: IRExpr              // group_bucket(gk) - row -> bucket over the source index space, -1 for dropped rows
    | IRSegments of offsets: int64 list * labels: string list option  // segments(A): structural grouping, run boundaries [0; ..; N], identity permutation
    | IRSegmentsGrid of bounds: int64 list list                        // segments(C0, C1): the product grouping of two slots, one group per tile, per-slot boundaries
    | IRUngroupGrid of grouped: IRExpr * sources: IRIndexTypeG<IRExpr> list * bounds: int64 list list  // ungroup of a grid grouping: tiles back over the two axes
    | IRUngroupRows of rows: IRExpr list * offsets: int64 list * source: IRIndexTypeG<IRExpr>  // ungroup([r1..rF], A): per-file arrays assembled over the tiled axis
    | IRUngroup of grouped: IRExpr * source: IRIndexTypeG<IRExpr>  // ungroup(G): rows of a segment-grouped array reassembled over the source axis
    | IRGroupSizes of grouping: IRExpr               // extents(gk) - per-group sizes over the group axis; no gather
    | IRSort of array: IRExpr * key: IRExpr          // sort(arr, key) - stable ascending sort by key
    | IRReduce of array: IRExpr * kernel: IRExpr * init: IRExpr option  // reduce(arr, op[, init]) - fold innermost dim; init seeds the fold and defines the empty result
    // reduce(deferred, op[, init]): the FUSED reduction terminal -- folds a
    // deferred computation (IRApplyCombinator, or an IRFusion tree of them)
    // without materializing the array(s). ONE loop nest; one scalar
    // accumulator per fusion leaf (tuple of scalars for trees). init is
    // ALWAYS filled by the checker (identity for (+)/(*) sections, user's
    // init otherwise -- arbitrary kernels REQUIRE an explicit init).
    //
    // THE JOIN ENCODING (docs/plan-reduction-joins.md). A REDUCTION JOIN --
    // `object_for(<&!>) <@> (r1, .., rk)` / `reduce([r1, .., rk], (<&!>))` --
    // is the same node with PER-LEG folds: `kernel` and `init` are each an
    // `IRTuple` of k entries in leaf order, one per fusion leaf. Legs need
    // their own seed even when they share an operator (`prodsum` seeds at 0,
    // `reduce(x, (+), 10.0)` at 10.0), and their own kernel when they do not.
    // A single (non-tuple) kernel/init is the shared-fold form `<&!>` maps
    // have always used; every generic walker treats both slots as opaque
    // children, so only typeOf, the fold emitter, and the interpreter's fold
    // read the distinction.
    | IRReduceCompute of computation: IRExpr * kernel: IRExpr * init: IRExpr
    | IRProdSum of args: IRExpr list  // prodsum(x1..xk): fused sum_t prod_l x_l(t) over rank-1 arrays of equal extent; empty extent => 0
    | IRZip of IRExpr list
    | IRAlign of arrays: IRExpr list * spec: AlignSpec
    | IRStack of IRExpr list
    | IRTranspose of array: IRExpr * dim1: int * dim2: int
    | IRDecompact of array: IRExpr * dim: int
    | IRGram of left: IRExpr * right: IRExpr * isSameArray: bool  // A * B^H contraction; symmetric/Hermitian when isSameArray
    | IRGramApply of left: IRExpr * right: IRExpr * vec: IRExpr  // A * (B^H * x): the action of gram(A, B) on x; rank-1 result, no m x p matrix
    | IRMatmul of left: IRExpr * right: IRExpr  // A(m x k) * B(k x n) -> dense m x n; the math package's matmul, emitted through blade_linalg
    /// eigh(S): eigendecomposition of a rank-2 square operand -> the TUPLE
    /// (Q, LAM), emitted through `blade_lapack`. TUPLE-typed with TWO fresh
    /// pools; for complex input Q is complex but LAM is real (eigenvalues of
    /// a Hermitian matrix are real). Exists only when `lapackAvailable ()`
    /// held at elaboration; gate off, `math.eigh` expands to synthesized
    /// Jacobi source instead and this node is never built.
    | IREigh of operand: IRExpr
    /// solve(A, b): A.x = b by partial-pivoted LU -> a fresh dense rank-1 x.
    /// UNCONDITIONAL, unlike IREigh: the native arm is the emitted LU loop
    /// nest (byte-pinned against `Interp/ArrayOps.solveArray`), and the LAPACK
    /// `dgesv` route only replaces those loops when the gate is on.
    | IRSolve of matrix: IRExpr * rhs: IRExpr
    /// `m.lu(A)` -> (LU, piv): the factorization value (tuple of two pools),
    /// the partial-pivoted LU `m.solve` computes, kept. Same pivot rule, same
    /// arithmetic order, so `lu_solve(lu(A), b)` is bitwise `solve(A, b)`.
    | IRLu of matrix: IRExpr
    /// `lu_solve(LU, piv, b[, transposed])`: apply the stored factors.
    | IRLuSolve of lu: IRExpr * piv: IRExpr * rhs: IRExpr * transposed: bool
    | IRArrayNegate of array: IRExpr     // whole-array elementwise negation (eager); type-preserving
    | IRArrayConjugate of array: IRExpr  // whole-array elementwise conjugation (eager); type-preserving
    | IRReverse of array: IRExpr * dim: int
    | IRShift of array: IRExpr * dim: int * offset: IRExpr * boundary: BoundaryMode
    | IRDiag of array: IRExpr
    | IRJoin of arrays: IRExpr list * dim: int
    /// subset(A, d, lo..hi): an eager COPY of the positions lo, ..., hi - 1 of axis `dim` (`subsetRange`)
    | IRSubset of array: IRExpr * dim: int * lo: IRExpr * hi: IRExpr
    | IRRange of IRIndexTypeG<IRExpr> list * offset: IRExpr option
    | IRVirtualReverse of IRIndexTypeG<IRExpr>
    // halo<CompoundIdx<m>> window read w(o): the COORDINATE of the present
    // cell at ordinal (window + offset). Renders via the peel-emitted local
    // alias `<w>_hcidx` of the materialized compound index (dense halo reads
    // stay plain `(w + o)` arithmetic and never build this node). This node
    // is also the future carousel seam: buffered reads replace its rendering.
    | IRHaloUnhash of window: IRExpr * offset: int64
    | IRArity of resolved: int option * paramName: string  // None = unresolved (use paramName), Some n = bound
    | IRNth
    /// `zero` at a type lowering could not yet name a literal for: a generic
    /// element variable (`a + zero` in `addz(a: T^0)`), resolved to the
    /// instance's own zero once monomorphization makes it concrete
    /// (IRMono.resolveTypedZerosModule, via `zeroLiteralOf`). The type rides
    /// the node so HM substitution reaches it like any other carried type.
    | IRZero of ty: IRTypeG<IRExpr>
    /// THE SEED OF AN UNSEEDED FOLD (gap G74): the checker-synthesized `(+)`
    /// seed of a fused fold the program wrote WITHOUT an init, carried with
    /// its provenance from Lowering.lowerUnseededSeed (the only builder; no
    /// source syntax reaches it) to Lowering.resolveUnseededSeedsModule, which
    /// runs after monomorphization and BEFORE the optimizer and replaces every
    /// one by an ordinary seed: on an OBLIGATORILY SERIAL route -- the
    /// reproducible build, a `where repro` body (`inRepro`), a repro-vetoed
    /// kernel, or a deferred map body that MAY WRITE (the fact each compiled
    /// lane's effective licence reads: C++ `licensedFold`, LLVM
    /// `foldFmfLicensed`) -- by the EXACT identity (`addIdentityLiteralOf`:
    /// `-0.0`, `-0.0f`, `(-0.0, -0.0)`, `0`), so the chain is the left fold of
    /// the cells; on a licensed route by `baseSeed`, unchanged byte for byte.
    /// No pass after that one, no emitter and no interpreter sees the node.
    | IRUnseededSeed of baseSeed: IRExpr * ty: IRTypeG<IRExpr> * inRepro: bool
    /// THE SEED OF AN UNSEEDED FOLD THAT MAY FOLD NO CELL (design-finding
    /// note 4, ruled 2026-12-19: a fold with no starting value over no cells
    /// fails, stored or deferred). Built only by
    /// Lowering.resolveUnseededSeedsModule, around the seed it picked for an
    /// `IRReduceCompute` (each leg's seed of a join) whose computation is not
    /// proved to have a cell. It evaluates to `seed`; the fold it seeds panics
    /// BL8003 when it folds no cell (the interpreter counts the cells it
    /// folds; the C++ lane tests the nest's extents after the fold, the LLVM
    /// lane before it). A seed that is not a literal, so a plan that needs
    /// a literal or total seed declines the fold.
    | IRNonEmptySeed of seed: IRExpr
    /// A FRESH array of the carried (dense, statically shaped) array type
    /// whose cells are written before any is read, so no fill is emitted:
    /// the recursive-array buffer when the desugar PROVED every row is
    /// written before it is read (TypeCheckInfer's let-rec desugar,
    /// `__recu_` buffers; formalism 7.5 "Zero-fill elision"). Built ONLY
    /// there, and only for a binding (`Lowering.lowerTypedBlock`). The
    /// compiled lanes allocate without filling (allocate<> / blade_alloc_cells
    /// already return uninitialized storage); the interpreter allocates
    /// zeros, which no read can observe -- the license is that none happens.
    | IRUninit of ty: IRTypeG<IRExpr>
    | IRRank of array: IRExpr

    | IRPolyIndex of pack: IRExpr * index: IRExpr  // Dynamic poly-pack indexing: args[k]
    // Pack tail from cons-destructuring `let head :: tail = A`: a "shifted
    // pack view" behaving as a Poly pack of arity one less than `pack`,
    // dropping the first `drop` elements. Pre-monomorphization only --
    // specializeFunction rewrites it into concrete params, so it never
    // survives to codegen/interp.
    | IRPolyTail of pack: IRExpr * drop: int
    | IRExtent of array: IRExpr * dim: int
    // Ragged-extent marker: where this appears as an Extent, codegen emits a
    // lookup into the lengths array at the current iteration's flat outer
    // position. The lengths array is shaped to match the prior index
    // dimensions (e.g. Array<Nat like Idx<M>, Idx<N>> for `Idx<M>, Idx<N>,
    // RaggedIdx<lengths>`). Distinct from IRExtent (queries an array's
    // extent metadata): this reads a value from the lengths array itself.
    | IRRaggedLookup of lengths: IRExpr
    // Compound-index marker (formalism 4.5): where this appears as an Extent,
    // the index type is a CompoundIdx -- a masked product space whose valid
    // coordinates are selected by `mask`, a RUNTIME array (a CompoundIdx is
    // identified by a whole-mask hash). Rank = mask rank; per-dim extents
    // come from the mask's array type at codegen. Cardinality is NOT
    // closed-form -- compound_index_t builds its rank<->tuple table at
    // construction and reports cardinality at runtime. Distinct from
    // IRRaggedLookup: a compound mask couples all dimensions at once.
    // `axes`: the index type each coordinate of a kept tuple belongs to, by name
    // (the mask's own axes; None for an unnamed one), so a key is judged and
    // looked up as a subscript of that axis is (coordinateTags).
    | IRCompoundMask of mask: IRExpr * axes: string option list
    // Residual-compound marker (formalism 4.5, partial indexing): where this
    // appears as an Extent, the index type is a CompoundIdx from PARTIALLY
    // indexing a parent compound -- pinning the first `prefixLen` (= j) of
    // the parent's k coordinates, k-j left free. Rank = k-j. Representation:
    // SHARED DATA, MATERIALIZED INDEX -- data is a non-copied window into the
    // parent's lex-sorted pool (prefix_range [lo,hi)); the index is a freshly
    // materialized compound_index_t<k-j> over that window. Cost is O(window),
    // not O(n). `parent` is the parent compound array; `prefixLen` is j --
    // pinned coordinate VALUES live at the indexing site (IRIndex), not here.
    // The indexing site builds the residual through the runtime's window /
    // gather helpers (CodeGenExpr's compound read); a form those helpers do
    // not cover is a coded refusal there.
    // `axes`: the axes left free, as IRCompoundMask's.
    | IRCompoundProject of parent: IRExpr * prefixLen: int * axes: string option list
    // Sparse extent marker (formalism 3.5): where this appears as an Extent,
    // the index type is a SparseIdx -- an explicit valid-tuple enumeration
    // with hash lookup, keys in GIVEN order (never sorted). Twin of
    // IRCompoundMask, mask replaced by SkStatic (compile-time-folded key
    // list, baked as literals) or SkRuntime (runtime rank-1 tuple-element
    // array; sparse_index_t built from it at runtime). Rank = key tuple
    // arity; Cardinality = key count. Drives PlaceTabulated, like IRCompoundMask.
    | IRSparseKeys of source: SparseKeysSource
    // Orbit (iterated-wreath) class marker: where this appears as an Extent,
    // the index type is an `OrbIdx` of DEPTH >= 2 (docs/plan-orbit-index-types.md
    // section 2). Twin of IRSparseKeys: carries the flat level list
    // [(r1,s1), ..., (rd,sd)], outermost-last, `true` = '+' -- has nowhere
    // else to live without a field every other index kind carries as None.
    // `extent` is the BASE extent n (the fold's M0), an ordinary extent
    // expression reached like a plain Idx extent by folding/varref/subst.
    // Rank = PRODUCT of the level ranks. Cardinality is closed-form (section
    // 4's iterated binomial, `Blade.OrbRank.cellCountChecked`), so this
    // drives PlaceCombinatorial, NOT PlaceTabulated. DEPTH <= 1 NEVER
    // PRODUCES THIS: `OrbIdx<[(r,+)],n>` lowers to the exact SymIdx record,
    // `OrbIdx<[],n>` to the exact Idx record.
    // `baseTag` is the name of the base axis when the program gave it one
    // (`EnumIdx`, `type L = Idx<n>`): the record's own Tag is the kind marker.
    | IROrbitClass of levels: (int * bool) list * extent: IRExpr * baseTag: string option
    // Opaque-extent marker: an Extent determined by surrounding context
    // rather than declared up front (e.g. kernel-parameter type
    // `RaggedIdx<_>`, where the peeled param is bound to a sub-array whose
    // `_extents[0]` carries the actual length). Unlike IRRaggedLookup it
    // carries no data -- the loop binding's ExtentArrayRef tells codegen
    // where to read the concrete extent from. Should not normally reach
    // codegen directly; the loop builder reads it via ExtentArrayRef.
    | IROpaqueExtent
    /// An assignment: a whole rebinding (`v = e`), an element, row or field
    /// store. `loc` is the source position of the assignment (G305: the write
    /// rules of Lowering and the lift's rebinding refusals report a refused
    /// write there); equality-inert like every SrcLoc, and no emitter reads it.
    /// Written and matched through the `IRAssign` constructor / view below,
    /// which carry no location: only the builder that knows the span
    /// (Lowering), the rebuilders that must keep it (IR.withChildren,
    /// `withAssignParts`), an exhaustive match and the refusals name
    /// `IRAssignAt`.
    | IRAssignAt of target: IRExpr * value: IRExpr * loc: SrcLoc
    | IRForRange of varId: IRId * lo: IRExpr * hi: IRExpr * body: IRExpr
    /// Runtime constraint guard, statement-positioned:
    /// `if (!(cond)) { blade_rt::panic(code, message, file, line); }`.
    /// Synthesized (mutual-group joint checks, struct constraint checks,
    /// the rec-array while-guard budget abort); value type is unit. `code`
    /// is the BLxxxx the panic renders (BL8001 for value-constraint guards,
    /// BL8010 for the budget abort). The span carries source provenance for
    /// runtime traces; noSpan degrades the panic to a nullptr file / 0 line.
    /// Safe to add here: IRConstraintCheck is statement-positioned and never
    /// hits the structural `=` fast paths other IRExpr cases flow through.
    | IRConstraintCheck of cond: IRExpr * code: string * message: string * span: Blade.Ast.Span
    /// Early exit from the ENCLOSING IRForRange when cond is true -- the
    /// `while` guard on a recursive array's inductive arm (a C++ `break`).
    /// Statement-positioned and unit-valued like IRConstraintCheck, and only
    /// synthesized into rec-array recursion loops by inferRecArray; the
    /// emitters refuse it anywhere a `break` could not stand. The C++ break
    /// path must run the per-iteration frees accumulated so far FIRST
    /// (genForRangeBinding's alloc scope) or each guarded loop leaks its
    /// breaking iteration's slice materializations.
    | IRBreakIf of cond: IRExpr
    /// PRINT REPLAY of a module-level recursive array (rec-print-replay v1,
    /// round 4 wave 4 B1): one row of `target`'s trajectory, completed by
    /// the ring sweep of the hidden `__replay_<x>` binding that holds it.
    /// Statement-positioned and unit-valued. Only the C++ lane executes it
    /// (the sweep runs once at x's slot filling the snapshots, again at x's
    /// print slot printing each row); the interpreter and the LLVM lane skip
    /// the whole replay binding (IR.isRecReplayBinding) and keep x's full
    /// buffer. Counted as an effect (never moved, merged or dropped).
    | IRReplayRow of target: IRId * row: IRExpr

/// Abstract callable in IR: the merged form of source-level functions and
/// lambdas. Lives in the IRExpr mutual-recursion group because
/// `IRCallable.Body : IRExpr` cycles with IRExpr's variants.
///
/// Field roles by source kind: Id/Name always populated (lambdas get
/// synthesized "__lambda_<id>"); Captures empty for functions, populated for
/// lambdas by lambda-lifting; IsCommutative/CommGroups default false/[] when
/// unannotated; Parallelism fields populate identically for both kinds
/// (omp/cuda/mpi clauses from a where-clause or a strategy list); IsStatic/
/// IsArityPoly/ArityParam are function-only (false/None for lambdas);
/// RetType comes from declaration for functions, inference for lambdas.
///
/// Codegen renders all callables as top-level C++ functions
/// (originalParams..., captures...); call sites referencing a callable with
/// non-empty Captures get a thin C++ lambda wrapper forwarding captures by
/// reference, preserving OCaml-style capture semantics.
and IRCallable = {
    Id: IRId
    /// The emitted (C++) name, unique in the program: a specialization's
    /// `_HM_`/`_arity_`/`_shape_` clone name, a module-prefixed name, an
    /// array instance's `<origin>__arrow<n>`.
    Name: string
    /// The name the PROGRAM wrote -- what every user-facing surface prints
    /// (a runtime panic's `at <name>` frame in both lanes, `blade plan`
    /// subjects, diagnostics naming a function). Set once, from the typed
    /// declaration (TypedFunctionDecl.SourceName, which names an array
    /// instance by its origin) or the callable's own name, and never touched
    /// again: every renaming above is a `{ f with Name = .. }` copy, so it
    /// keeps this. A lambda's is the `let` binding it is bound to, else
    /// `lambda in <scope>` (anonymousCallableName); an operator function's is
    /// its section, `(/) in <scope>`. An emitted `__lambda_<id>` never is.
    SourceName: string
    Params: IRParam list
    RetType: IRTypeG<IRExpr>
    Body: IRExpr
    IsStatic: bool
    IsCommutative: bool
    CommGroups: int list list
    // AntisymGroups: positions a `where anticomm(...)` clause declared
    // anti-invariant. Also appear in CommGroups (same grouping/iteration
    // license as comm); this list is the extra bit saying the simplex is
    // STRICT (no diagonal, sign flip on swap). Empty unless declared, so the
    // reynolds antisymmetrization path (its own flag on IRReynolds) is
    // untouched.
    AntisymGroups: int list list
    // Is the kernel associative, as a fold's reorder licence needs besides
    // commutativity (ledger G444; Types.FoldAssociativity). Grafted by the
    // two construction sites that have a typed body (Lowering's lambda and
    // function lowering); FoldAssocUnjudged everywhere else, which
    // foldReorderLicensed reads as "not proved" for a clause licence.
    FoldAssoc: FoldAssociativity
    // Per-(param-index, dim-count) detail from an `omp(...)` clause.
    // IsOmpParallel is the derived "requested OpenMP" opt-in flag driving
    // loop parallelization (buildLoopNestCodeGen).
    Parallelism: (int * int) list
    IsOmpParallel: bool
    // Opt-in flag for the `cuda` strategy: true emits a flat-launch
    // __global__ kernel + host launch instead of a host loop nest
    // (genCudaKernel). CudaBlockSize is the launch block size (default 256).
    // omp/cuda/mpi are mutually exclusive; all false means serial host loop.
    IsCudaKernel: bool
    CudaBlockSize: int
    // Opt-in flag for `mpi`: iteration domain decomposed across MPI ranks
    // (SPMD; output restored via Allgatherv). Gated like cuda -- inert
    // unless mpiEmitMode is on (genApplyCombinator).
    IsMpiParallel: bool
    IsArityPoly: bool
    ArityParam: string option
    // `where repro` (functions only): the emitted body must keep the
    // interpreter's operation sequence. Codegen discharges it as the
    // BLADE_REPRO_FN attribute (noinline + fp-contract off) on the emitted
    // definition, a veto inside `foldReorderLicensed` (which also covers the
    // BLADE_FP_REASSOC lanes and the LLVM lane's fast-math flags), and
    // BLAS/LAPACK routing declined while this body emits. Grafted like
    // AntisymGroups by the ONE construction site that has the clause
    // (Lowering.lowerTypedFuncDecl); every other site leaves it false.
    IsRepro: bool
    // The library kernel this function is the source of (`inv`, `det`, ...;
    // Constraints.nativeBodyConjunct): a licensed C++ build may run its native
    // body instead (CodeGen.nativeFuncBody). Grafted and inherited like IsRepro.
    NativeBody: string option
    Captures: CaptureInfo list
    // Per-parameter SIGN parity of the body (KspOdd/KspEven/KspUnknown, in
    // declaration order), consumed by `deduceWreathTie`'s soundness gate.
    // Populated by the TypeCheck apply seam (including eta wrappers, via the
    // callee's FuncSignParities) and carried through Lowering so codegen and
    // the interpreter see the same values. Empty for non-kernel callables --
    // missing entries read as KspUnknown.
    SignParities: KernelSignParity list
    // Conservative effect summary of the body (Blade.Effects), computed
    // from the TYPED body at checkFunctionDecl with callees resolved and
    // grafted here by Lowering.lowerTypedFuncDecl -- the one legality fact
    // every cost-only rewrite consults (fusion's splice, freeze
    // recognition's callee test). `unknown` for every callable built
    // anywhere else (lambdas, synthesized kernels, specialized clones of
    // unmarked callables), which each consumer reads as "run your own
    // analysis or decline" -- never as pure.
    Effects: Blade.Effects.EffectSummary
    // `Some compiledLanesCall` marks a KERNEL-INVARIANT HOIST HELPER
    // (Optimize.hoistKernelInvariantsModule): the part of a map kernel that
    // does not read the element, evaluated once before the nest. Its shadow
    // frame must be the one the PER-CELL evaluation had (gap G151: same
    // failure site, same frames). The compiled lanes CALL a kernel per cell
    // exactly when its body is not expression-shaped
    // (`IRLift.kernelBodyIsExpressionShaped`, the C++ lane's
    // `routeKernelBodyThroughCall`) and inline it otherwise, so the C++ and
    // LLVM lanes push this helper's frame iff `compiledLanesCall`; the
    // interpreter evaluates every such kernel inline (its nests push no
    // kernel frame) and never pushes it. `None` = an ordinary callable,
    // whose frame every lane pushes as always. `Some false` also marks a G239
    // READ HELPER (Lowering.splitDeferredBodyReadsModule): a one-statement
    // function forcing a deferred module map at a read position, inline code
    // of its caller -- no frame in any lane, located at the caller's
    // declaration, and not counted against the interpreter's depth budget.
    HoistFrame: bool option
}

/// Semantic-marker alias for IRCallable naming "top-level function in
/// module.Functions" -- distinct in intent from codegen-internal synthetic
/// callables and let-bound aliases; same underlying record.
and IRFuncDef = IRCallable

and CaptureInfo = {
    Id: IRId
    Name: string
    /// Lifted-lambda codegen extends the C++ signature with one parameter
    /// per capture, typed as a reference (`T&`) so mutation propagates and
    /// the value stays alive via the wrapper's `[&]` capture. Irrelevant for
    /// source-level functions (no captures).
    Type: IRTypeG<IRExpr>
    IsMutable: bool
}

/// Information about a method_for construction
and MethodForInfo = {
    Arrays: IRExpr list
    Identities: ArrayIdentity list
    ArrayTypes: IRArrayTypeG<IRExpr> list
    SDimsPerArray: int list
    TotalSDims: int
    SharedIndexTypes: IRIndexTypeG<IRExpr> list  // For co-iteration: shared iteration records (empty = not co-iteration; multi = product space)
}

/// Information about an object_for construction
and ObjectForInfo = {
    Kernel: IRExpr
    CommGroups: int list list
    InputRanks: int list  // irank(f, i) for each parameter
    OutputRank: int       // orank(f) - T-dimensions added by kernel
}

/// Information about combinator application (<@>)
and ApplyInfo = {
    AlgebraRequest: (IRId * Blade.Ast.Span) option
    Loop: IRExpr                            // Provenance: IRMethodFor or IRObjectFor
    Kernel: IRExpr
    Arrays: IRExpr list                     // The actual array expressions
    Identities: ArrayIdentity list          // Array identity tracking (for symmetry)
    ArrayTypes: IRArrayTypeG<IRExpr> list            // Array type info
    SharedIndexTypes: IRIndexTypeG<IRExpr> list      // For co-iteration (zip): shared records (empty = not co-iteration)
    SymcomStates: SymcomState list
    TriangularLevels: bool list
    SDimsPerArray: int list
    KernelInputRanks: int list
    KernelOutputRank: int
    KernelTDims: IRIndexTypeG<IRExpr> list           // T-dimension index types from kernel return type
    SpeedupFactor: int64
    ReynoldsSpeedup: int64        // Reynolds permutation count (n!); actual terms may be fewer after dedup
    HasReynolds: bool              // Whether kernel has Reynolds annotation
    OutputType: IRTypeG<IRExpr>             // Deduced output array type
    IsCoIteration: bool            // True for 'for ... in' co-iteration
}

/// Information for slot-inverted compose application:
///   (object_for(f) >>@ object_for(g)) <@> A
/// In a canonical `IRApplyCombinator` the `Kernel` slot is a callable
/// reference; in the compose case the kernel slot of `<@>` instead
/// holds the input arrays threaded through the composed-object chain.
/// `Composition` is the chain itself (`IRComposeObj`, or an `IRVar`
/// let-bound to one -- codegen resolves the latter via
/// `ctx.DeferredComputations`). `InputArrays` are the arrays the
/// chain is applied to. Unlike `ApplyInfo`, no symmetry/triangulation
/// metadata is carried: the composition's leaves carry their own.
and ComposeApplyInfo = {
    Composition: IRExpr     // Provenance: IRComposeObj (or IRVar bound to one)
    InputArrays: IRExpr list
    OutputType: IRTypeG<IRExpr>
}

and IRParam = {
    Name: string
    Type: IRTypeG<IRExpr>
    Index: int
    VarId: IRId   // The variable ID used in the lambda body
    /// The literal lengths the checker holds this parameter to (StatedLength):
    /// what Lowering.compareDeclaredLengths compares an argument with. Empty on
    /// every parameter a pass invents.
    Stated: StatedLength list
}

and IRMatchCase = {
    Pattern: IRPattern
    Guard: IRExpr option
    Body: IRExpr
}

and IRPattern =
    | IRPatWild
    | IRPatVar of IRId
    | IRPatLit of IRLit
    | IRPatTuple of IRPattern list
    | IRPatCons of IRPattern * IRPattern
    | IRPatVariant of name: string * tag: int * IRPattern option * isEnum: bool
    /// Struct destructuring with its field NAMES kept. Lowering used to
    /// collapse this to `IRPatTuple` in pattern order, which lost two
    /// different things: the C++ lane then read a real struct with
    /// `std::get<i>` (which does not compile), and a pattern listing fields
    /// out of DECLARATION order -- `Point { y, x }` -- bound every field to
    /// the wrong slot, silently, in both evaluators. The name is the only
    /// thing that makes either decodable, so it rides the node.
    | IRPatStruct of typeName: string * fields: (string * IRPattern) list

and BoundaryMode =
    | BndShrink
    | BndPad of IRExpr
    | BndPeriodic
    | BndReflect

and AlignSpec = {
    Offsets: (int * int) list
    Boundary: BoundaryMode
}

/// The key source of an IRSparseKeys extent (see that case's doc). SkStatic
/// carries the compile-time-folded entry list (outer = keys in given order,
/// inner = one tuple's coordinates); SkRuntime references the runtime keys
/// array expression. Its `labels` say how a coordinate held as TEXT becomes a
/// position: per coordinate, the `EnumIdx` it is a value of and that type's labels
/// in position order, None for a coordinate that is an integer; [] when all are.
and SparseKeysSource =
    | SkStatic of entries: int64 list list
    | SkRuntime of keys: IRExpr * labels: (string * string list) option list
    /// Enumerable constrained domain (docs/plans/structural/06): the keys are
    /// the solutions of a static struct's linear constraints, enumerated in
    /// closed form at RUN time (the C++ key builder) and at compile time
    /// (the interpreter, the certificate) from one plan -- never a baked
    /// table, so the domain is not box-capped.
    | SkDomain of plan: DomainPlan


// Concrete instantiations of the Types.fs generic family at IRExpr --
// the prototype's extent representation. Everything downstream uses
// these names; swapping the extent representation (the rewrite's
// dedicated Extent DU) is a type-argument change here, nothing more.
/// A call with no source location (a synthesized call): see IRAppAt.
let IRApp (func: IRExpr, args: IRExpr list, retType: IRTypeG<IRExpr>) : IRExpr =
    IRAppAt (func, args, retType, SrcLoc.Nowhere)
/// The location-free view of a call: matches every IRAppAt.
[<return: Struct>]
let (|IRApp|_|) (e: IRExpr) : (IRExpr * IRExpr list * IRTypeG<IRExpr>) voption =
    match e with
    | IRAppAt (f, args, rt, _) -> ValueSome (f, args, rt)
    | _ -> ValueNone
/// The same call with new parts, keeping its location.
let withAppParts (call: IRExpr) (func: IRExpr, args: IRExpr list, retType: IRTypeG<IRExpr>) : IRExpr =
    match call with
    | IRAppAt (_, _, _, loc) -> IRAppAt (func, args, retType, loc)
    | _ -> IRApp (func, args, retType)
/// An assignment with no source location (a synthesized store): see IRAssignAt.
let IRAssign (target: IRExpr, value: IRExpr) : IRExpr =
    IRAssignAt (target, value, SrcLoc.Nowhere)
/// The location-free view of an assignment: matches every IRAssignAt.
[<return: Struct>]
let (|IRAssign|_|) (e: IRExpr) : (IRExpr * IRExpr) voption =
    match e with
    | IRAssignAt (t, v, _) -> ValueSome (t, v)
    | _ -> ValueNone
/// The same assignment with new parts, keeping its location.
let withAssignParts (assign: IRExpr) (target: IRExpr, value: IRExpr) : IRExpr =
    match assign with
    | IRAssignAt (_, _, loc) -> IRAssignAt (target, value, loc)
    | _ -> IRAssign (target, value)

type IRType = IRTypeG<IRExpr>
type IRIndexType = IRIndexTypeG<IRExpr>
type IRArrayType = IRArrayTypeG<IRExpr>
type IdxRef = IdxRefG<IRExpr>
type IRArrowSlot = IRArrowSlotG<IRExpr>
type LoopType = LoopTypeG<IRExpr>

/// THE one way to look through a NaN test: the test (operator and all) and what
/// it tests. `nanRetest` puts the same test around another expression.
[<return: Struct>]
let (|NanTested|_|) (e: IRExpr) : (IRUnaryOp * IRExpr) voption =
    match e with
    | IRUnaryOp ((IRNanTest _ as test), x) -> ValueSome (test, x)
    | _ -> ValueNone
let nanRetest (test: IRUnaryOp) (x: IRExpr) : IRExpr = IRUnaryOp (test, x)

// Named shapes that recur across the passes (cleanup K11). Each matches
// EXACTLY the inline spelling it names, nothing wider.

/// A call whose callee is a NAMED value, `f(args)` with f an IRVar:
/// (callee id, callee type, arguments, return type). Does NOT match a call of
/// any other callee expression (an object_for, a projection, a nested call).
[<return: Struct>]
let (|CallOfNamed|_|) (e: IRExpr) : (IRId * IRType * IRExpr list * IRType) voption =
    match e with
    | IRAppAt (IRVar (id, fty), args, rt, _) -> ValueSome (id, fty, args, rt)
    | _ -> ValueNone

/// A subscript of a NAMED array, `a(i, ..)` with a an IRVar: (array id, array
/// type, index list, identity). Does NOT match a subscript of any other array
/// expression (a curried `A(i)(j)`, a view, a call result).
[<return: Struct>]
let (|IndexOfNamed|_|) (e: IRExpr) : (IRId * IRType * IRExpr list * ArrayIdentity option) voption =
    match e with
    | IRIndex (IRVar (id, ty), idxs, ident) -> ValueSome (id, ty, idxs, ident)
    | _ -> ValueNone

/// A fold of a NAMED array, `reduce(a, k[, s])` with a an IRVar: (array id,
/// array type, kernel, seed). Does NOT match a fold of any other operand, nor
/// the fused terminal IRReduceCompute.
[<return: Struct>]
let (|ReduceOfNamed|_|) (e: IRExpr) : (IRId * IRType * IRExpr * IRExpr option) voption =
    match e with
    | IRReduce (IRVar (id, ty), kernel, init) -> ValueSome (id, ty, kernel, init)
    | _ -> ValueNone

/// A projection of a NAMED tuple, `t[k]` with t an IRVar: (tuple id, tuple
/// type, index, isFlat). Does NOT match a projection of any other expression.
[<return: Struct>]
let (|ProjOfNamed|_|) (e: IRExpr) : (IRId * IRType * int * bool) voption =
    match e with
    | IRTupleProj (IRVar (id, ty), k, flat) -> ValueSome (id, ty, k, flat)
    | _ -> ValueNone

/// A negative integer literal as the IR spells it, a negation of an IRLitInt:
/// the literal under the negation (n, not -n). Does NOT match an IRLitInt that
/// is already negative, nor a negation of anything else.
[<return: Struct>]
let (|NegIntLit|_|) (e: IRExpr) : int64 voption =
    match e with
    | IRUnaryOp (IRNeg, IRLit (IRLitInt n)) -> ValueSome n
    | _ -> ValueNone

// The two TYPE shapes, Tagged and IntTaggedIndex, live beside IRTypeG in
// Types.fs, generic over the extent type.

// OrbIdx (iterated-wreath) accessors. The level list rides the Extent slot as
// an IROrbitClass marker (see that case), so every consumer reads it through
// these three functions rather than pattern-matching the extent inline -- one
// place to change if the carrier ever moves to a record field.

/// The (rank, isPlus) level list of a wreath class, OUTERMOST-LAST. `[]` for
/// every non-wreath record, so `not (List.isEmpty (orbitLevelsOf ix))` is
/// exactly "this is a depth >= 2 OrbIdx".
let orbitLevelsOf (ix: IRIndexType) : (int * bool) list =
    match ix.Extent with
    | IROrbitClass (levels, _, _) -> levels
    | _ -> []

/// The BASE extent (the section 4 fold's M0) of a wreath class; the record's own
/// Extent for anything else, so extent-reading code that does not care about
/// the class can go through here uniformly.
let orbitBaseExtent (ix: IRIndexType) : IRExpr =
    match ix.Extent with
    | IROrbitClass (_, n, _) -> n
    | other -> other

/// The name of the axis a wreath class is built over, None for one without.
let orbitBaseTag (ix: IRIndexType) : string option =
    match ix.Extent with
    | IROrbitClass (_, _, tag) -> tag
    | _ -> None

/// What ONE COORDINATE of a flat read addresses. A wreath class takes `Rank` of
/// them, each a position (or a label) of its base axis -- which is what a compact
/// group over that axis asks of its coordinates, so it is judged as one. Every
/// other record is its own slot.
let coordinateSlot (ix: IRIndexType) : IRIndexType =
    if ix.Symmetry = SymWreath then
        { ix with Symmetry = SymSymmetric; IxKind = IxKPlain; Extent = orbitBaseExtent ix; Tag = orbitBaseTag ix }
    else ix

/// Render a level list in the surface spelling: `[(2,-), (2,+)]`.
let ppOrbitLevels (levels: (int * bool) list) : string =
    "[" + (levels |> List.map (fun (r, plus) -> $"""({r},{(if plus then "+" else "-")})""")
                  |> String.concat ", ") + "]"

/// The ONE text for the hard refusal at the storage boundary: every refusal
/// site (typecheck gates, allocator, loop builder, compact read/print,
/// providers) calls this instead of spelling its own string. `where_` names
/// the seam ("let binding 'R'", "reduce()", ...) and reads as a prefix.
let orbitStorageUnsupported (where_: string) (levels: (int * bool) list) : string =
    sprintf "%s: OrbIdx<%s, n> is a declarable index class of depth %d, and a DEDUCED one can now be \
allocated, written, printed, READ at an arbitrary tuple (the per-level canon fold, the accumulated \
character, the zero set), FULLY DECOMPACTED to its dense tensor, and round-tripped through a Zarr \
store (the spec_version 2 'orbit' head -- providers/ZarrTriangularSpec.md). What is still missing is every \
path that would put a wreath pool anywhere but under its own traversal nest: an OrbIdx ANNOTATION \
(a store is now a producer, but the annotation also admits classes nothing produces), reduce/prodsum \
over the pool, transpose, PARTIAL (per-level) decompaction, a WINDOWED or distributed store read, and \
provider I/O outside Zarr (CSV and NetCDF have no pool axis to carry the class on). So the \
compiler refuses here rather than compute an address it cannot compute. \
The depth-1 spellings work through the existing compact machinery instead: OrbIdx<[(r,+)], n> is \
exactly SymIdx<r, n>, OrbIdx<[(r,-)], n> is exactly AntisymIdx<r, n>, and OrbIdx<[], n> is exactly \
Idx<n>."
            where_ (ppOrbitLevels levels) (List.length levels)

/// Bridge to `Blade.OrbRank`'s own level spelling: OrbRank is a
/// dependency-free module (no Blade namespace, so proofs/scripts can `#load`
/// it standalone) and owns `OrbSign`; the IR side keeps a bare bool. The ONE
/// conversion point.
let orbRankLevels (levels: (int * bool) list) : Blade.OrbRank.Level list =
    levels |> List.map (fun (r, plus) ->
        (r, (if plus then Blade.OrbRank.OPlus else Blade.OrbRank.OMinus)))

/// section 7.2's normalization: a level with r = 1 is the trivial group S_1,
/// a no-op at EITHER sign, so it's dropped. Mirrors `OrbRank.normalizeLevels`
/// over the IR's level representation (the ONE conversion point above keeps
/// the two spellings from growing separate rules).
let normalizeOrbitLevels (levels: (int * bool) list) : (int * bool) list =
    levels |> List.filter (fun (r, _) -> r <> 1)

/// Which of the three record shapes a normalized level list takes. THE ONE
/// normalization rule: both producers of an OrbIdx class -- the SURFACE type
/// (`TypeCheck.orbitIndexRecord`) and DEDUCTION (`deduceWreathTie`) -- route
/// through here, so they cannot disagree about the same class.
type OrbitNormalForm =
    /// `[]` -- the trivial class. The plain `Idx<n>` record.
    | OrbNfTrivial
    /// `[(r,s)]` -- exactly the `SymIdx<r,n>` / `AntisymIdx<r,n>` record.
    | OrbNfDepth1 of rank: int * isPlus: bool
    /// depth >= 2 -- the `SymWreath` record (see `mkWreathIndexRecord`).
    | OrbNfWreath of levels: (int * bool) list

let orbitNormalForm (levels: (int * bool) list) : OrbitNormalForm =
    match normalizeOrbitLevels levels with
    | [] -> OrbNfTrivial
    | [ (r, s) ] -> OrbNfDepth1 (r, s)
    | ls -> OrbNfWreath ls

/// Build the depth >= 2 `SymWreath` index record: Rank = RAW AXIS COUNT
/// (product of level ranks), level list in the Extent slot as an
/// `IROrbitClass` marker, `IxKOrbit` + "__orbidx" sentinel Tag (validator
/// enforces agreement). Shared by surface-type lowering and deduction so the
/// two cannot build differently-shaped records for the same class; `levels`
/// must already be normalized (a rank-1 level would miscount the Rank).
///
/// The axis fold SATURATES at a 65536 cap rather than running to completion
/// (Rank is a loop count/subscript arity all over the compiler; a
/// wrapped-negative Rank would be a nonsense type, not an error).
/// `baseTag`: the base axis's name; only a name the program wrote is kept.
let mkWreathIndexRecord (id: IRId) (levels: (int * bool) list) (baseExtent: IRExpr) (baseTag: string option) : IRIndexType =
    let axes64 = levels |> List.fold (fun a (r, _) -> if a > 65536L then a else a * int64 r) 1L
    if axes64 > 65536L then
        Blade.Failure.unsupported (sprintf "OrbIdx%s: the class acts on more than 65536 raw axes (the product of its level ranks), which is \
past what this compiler will build an index record for. An iterated-wreath class's cell count leaves int64 well before \
its rank does (docs/plan-orbit-index-types.md section 7.2), so a class this wide is not storable at any extent."
                                (ppOrbitLevels levels))
    { Id = id; Rank = int axes64; Extent = IROrbitClass (levels, baseExtent, baseTag |> Option.filter (fun t -> not (t.StartsWith "__")))
      Symmetry = SymWreath; Tag = Some "__orbidx"; IxKind = IxKOrbit
      Kind = SDimension; Dependencies = [] }

/// Build a `TreeIdx<s>` index record: ONE slot (the P0 decision -- a path lives
/// in one slot, the SparseIdx precedent), Rank = 1, Extent = the LEAF COUNT
/// (= cardinality: the value domain is COMPLETE paths, so leaves are the cells),
/// dense (SymNone), with the whole shape carried as IDENTITY in a parameterized
/// Tag. Tag and IxKind are stamped TOGETHER here so `IRValidate.checkKindAgreement`
/// cannot catch them disagreeing -- the one construction point, like
/// `mkWreathIndexRecord`.
///
/// `degrees` must already have passed `Blade.TreeRank.validateDegrees`; `leafCount`
/// must be `TreeRank.cardinality` of the same sequence. The sequence is NOT stored
/// anywhere but the Tag (plan trap T10: putting it in Extent would change index-type
/// IDENTITY, so two distinct shape bindings with equal values would start unifying).
let mkTreeIndexRecord (id: IRId) (aliasName: string option) (degrees: int list) (leafCount: int) : IRIndexType =
    { Id = id; Rank = 1
      Extent = IRLit (IRLitInt (int64 leafCount))
      Symmetry = SymNone; Tag = Some (mkTreeTag aliasName degrees)
      IxKind = IxKTree; Kind = SDimension; Dependencies = [] }

/// The bad-shape MARKER record (`TypeLower` has no error channel -- the
/// RaggedIdx/IrrepsIdx plant-a-placeholder idiom). The failure detail is
/// smuggled in the marker's IRParam extent and read back by
/// `irTypeBadTreeDetail` at the annotation consumers.
///
/// NEVER `failwith` here (the SparseIdx mistake, plan section 4 "Middle"): a
/// malformed shape is a user error with a source span, not a compiler crash.
let mkTreeErrorRecord (id: IRId) (detail: string) : IRIndexType =
    { Id = id; Rank = 1
      Extent = IRParam (detail, 0, IRTNat None)
      Symmetry = SymNone; Tag = Some "__error_tree_bad_shape"
      IxKind = IxKErrorTreeBadShape; Kind = SDimension; Dependencies = [] }

/// THE AXIS OF AN ABSTRACT ARRAY ANNOTATION. A `T<u>^k` (or concrete-element
/// `Float64^k`) annotation is a real array type whose axes are genuinely
/// UNKNOWN, spelled with `lowerExtentExpr`'s unknown-extent name `"?"`. That
/// name says nothing about WHICH axis it is, and a row kernel needs exactly
/// that: `lambda(row: R^1) -> scaled_u(row, ws)` with `scaled_u(v: T^1, w:
/// U<u>^1) = w <@> ...` returns a row as long as `ws`, and the only link from
/// the callee's returned axis back to its `w` parameter is that the two carry
/// the same extent -- the link a bare `U^1` parameter gets from its minted
/// `__..._inferred_n..` placeholder. Every axis TypeLower's TyAbstractArray arm
/// mints therefore carries a positive identity in the IRParam's index slot
/// (`IRParam ("?", k, _)`, k >= 1); the anonymous unknown (`lowerExtentExpr`'s
/// give-up) keeps 0. The NAME stays `"?"`, so every reading that goes by name
/// -- printing, shape specialization's bake test, the `"?"` guards -- is
/// unchanged; the identity is visible only to an Extent EQUALITY.
let mkAbstractAxisExtent (identity: int) : IRExpr =
    IRParam ("?", identity + 1, IRTNat None)

/// An abstract annotation axis's extent (see mkAbstractAxisExtent): an
/// unknown that names one axis, so the axis carrying the same extent is the
/// same axis.
let isAbstractAxisExtent (e: IRExpr) : bool =
    match e with
    | IRParam ("?", k, _) -> k > 0
    | _ -> false

/// Do two extents make the same SHAPE claim? Structural equality, except that
/// two unknowns always agree: an unknown is read from the operand at run time,
/// so two of them never disagree statically -- exactly as they compared before
/// abstract axes carried an identity. A shape comparison (co-iteration
/// agreement, HM extent merging, same-extent fast paths) asks THIS; only a
/// PROVENANCE question (which parameter axis did this returned axis come
/// from) compares the identity itself.
let extentsAgree (a: IRExpr) (b: IRExpr) : bool =
    match a, b with
    | IRParam ("?", _, _), IRParam ("?", _, _) -> true
    | _ -> a = b

/// The product frame a COMPACT record carries -- `SymIdx<r, <I1, ..., Id>>`,
/// the compound-symmetric output of a comm group over a multi-dimensional
/// array (docs/formalism.md 8.4; `Types.mkProductTag`) -- as rank-1 dense
/// records, one per factor: the factor's name as its Tag and its STATIC
/// extent when the tag recorded one (a symbolic placeholder otherwise; the
/// typecheck and zonk consumers refine a named factor's extent from its
/// declaration). None for every record that is not a rank >= 2 compact group
/// over a product tag. Ids are the group's own: these records are judged
/// and read, never stored.
let productFrameFactorsOf (ix: IRIndexType) : IRIndexType list option =
    match ix.Tag with
    | Some (ProductTag factors) when ix.Rank >= 2 && ix.Symmetry <> SymNone && factors.Length >= 2 ->
        factors
        |> List.map (fun (name, ext) ->
            { Id = ix.Id; Rank = 1
              Extent = (match ext with
                        | Some n -> IRLit (IRLitInt n)
                        | None -> IRParam ((defaultArg name "?"), 0, IRTNat None))
              Symmetry = SymNone; Tag = name; IxKind = ixKindOfTag name
              Kind = SDimension; Dependencies = [] })
        |> Some
    | _ -> None

/// Subscript arities of an index list. FLAT: one coordinate per component of
/// every record (k for a rank-k compact group). PER-DIMENSION: a
/// product-framed compact group of rank k over d factors takes k * d -- each
/// of its positions is a whole d-tuple (formalism 3.2). The two coincide
/// when no record is product-framed.
let flatSubscriptArity (ixs: IRIndexType list) : int =
    ixs |> List.sumBy (fun ix -> max 1 ix.Rank)

let perDimSubscriptArity (ixs: IRIndexType list) : int =
    ixs |> List.sumBy (fun ix ->
        match productFrameFactorsOf ix with
        | Some fs -> ix.Rank * fs.Length
        | None -> max 1 ix.Rank)

/// Level-1 placement classification of a full index type. Today this derives
/// purely from the symmetry class (placementClassOf); it is the seam where
/// tabulated detection (CompoundIdx / SparseIdx, from the index type's typedef)
/// will hook in. Derived, not stored (mirrors behaviorOf): there is no
/// PlacementClass field on IRIndexType to fall out of sync.
let placementOf (ix: IRIndexType) : PlacementClass =
    // Tabulated placement is detected from the Extent carrier (IRCompoundMask),
    // not the symmetry class -- a CompoundIdx has Symmetry = SymNone but is NOT
    // dense. Everything else derives from symmetry via placementClassOf.
    match ix.Extent with
    | IRCompoundMask _ -> PlaceTabulated
    | IRSparseKeys _ -> PlaceTabulated
    // A residual (partially-indexed) compound: Rank 1 means one free
    // coordinate at the pinned prefix -- a contiguous window [lo,hi),
    // iterated as an ordinary dense 1-D loop. Rank >= 2 is still a masked
    // product space needing the tabulated (materialized child index) path.
    | IRCompoundProject _ -> if ix.Rank <= 1 then placementClassOf ix.Symmetry else PlaceTabulated
    // A tree's CELLS are its leaves, stored flat in preorder with every cell
    // present and no compression -- so placement is DENSE. What is new is the
    // subscript (a path folds to a leaf offset through the degree tables), and a
    // subscript translation is not a placement class; this is the IxKIrreps
    // reading one family over. Stated EXPLICITLY rather than reached through the
    // fall-through below, which would have answered the same thing silently
    // (plan trap T6: placementOf is one of the two catch-alls that would
    // quietly classify a new kind as plain dense).
    | _ when ix.IxKind = IxKTree -> PlaceDense
    | _ -> placementClassOf ix.Symmetry

/// True when an integer literal's value fits Int32 -- the range in which a
/// bare literal adapts to an Int32 partner (typeOf's literal rule below).
let fitsInt32 (n: int64) : bool =
    n >= int64 System.Int32.MinValue && n <= int64 System.Int32.MaxValue

/// The same for a `Nat32` partner.
let fitsNat32 (n: int64) : bool = n >= 0L && n <= int64 System.UInt32.MaxValue

/// An integer literal, also one under the cast that gives it its width: lowering writes
/// the 5 of `x32 % 5` as `Int32(5)`. A cast that would change the number is no literal.
[<return: Struct>]
let (|SizedIntLit|_|) (e: IRExpr) : int64 voption =
    match e with
    | IRLit (IRLitInt n) -> ValueSome n
    | IRUnaryOp (IRCast (ETInt64, _), IRLit (IRLitInt n)) -> ValueSome n
    | IRUnaryOp (IRCast (ETInt32, _), IRLit (IRLitInt n)) when fitsInt32 n -> ValueSome n
    | IRUnaryOp (IRCast (ETNat32, _), IRLit (IRLitInt n)) when fitsNat32 n -> ValueSome n
    | IRUnaryOp (IRCast (ETNat64, _), IRLit (IRLitInt n)) when n >= 0L -> ValueSome n
    | _ -> ValueNone

/// Compute the promoted element type for two numeric types per section 3.4.2.
/// Returns None if the types are incompatible for promotion. Index nominal
/// tags are not represented at the ElemType level; their strict unification
/// happens at the IRType level via IRTIdxTagged in `unify`.
let promoteElemType (a: ElemType) (b: ElemType) : ElemType option =
    if a = b then Some a
    else
        match a, b with
        | ETInt32, ETInt64   | ETInt64, ETInt32   -> Some ETInt64
        // An unsigned integer beside a signed one reaches here only in code the
        // compiler writes (a subscript's bounds test): the 64 bits read as signed,
        // where a value past 2^63 is negative and fails the test as it should.
        | (ETNat32 | ETNat64), (ETInt32 | ETInt64) | (ETInt32 | ETInt64), (ETNat32 | ETNat64) -> Some ETInt64
        | ETNat32, ETNat64 | ETNat64, ETNat32 -> Some ETNat64
        | ETNat32, ETFloat32 | ETFloat32, ETNat32 -> Some ETFloat32
        | (ETNat32 | ETNat64), (ETFloat32 | ETFloat64) | (ETFloat32 | ETFloat64), (ETNat32 | ETNat64) -> Some ETFloat64
        | ETInt32, ETFloat32 | ETFloat32, ETInt32 -> Some ETFloat32
        | ETInt32, ETFloat64 | ETFloat64, ETInt32 -> Some ETFloat64
        | ETInt64, ETFloat32 | ETFloat32, ETInt64 -> Some ETFloat64
        | ETInt64, ETFloat64 | ETFloat64, ETInt64 -> Some ETFloat64
        | ETFloat32, ETFloat64 | ETFloat64, ETFloat32 -> Some ETFloat64
        // Complex mixed with a real (int/float) or a narrower complex widens to
        // the appropriate complex width. Complex64 mixed with Float64 or with
        // Complex128 widens to Complex128 (component precision follows the wider
        // operand). CodeGen inserts the explicit casts std::complex's same-type
        // operators require (see coerceComplexOperand).
        | ETComplex128, (ETFloat64 | ETFloat32 | ETInt64 | ETInt32 | ETNat32 | ETNat64 | ETComplex64 | ETComplex128)
        | (ETFloat64 | ETFloat32 | ETInt64 | ETInt32 | ETNat32 | ETNat64 | ETComplex64), ETComplex128 -> Some ETComplex128
        | ETComplex64, (ETFloat32 | ETInt64 | ETInt32 | ETNat32 | ETNat64 | ETComplex64)
        | (ETFloat32 | ETInt64 | ETInt32 | ETNat32 | ETNat64), ETComplex64 -> Some ETComplex64
        | ETComplex64, ETFloat64 | ETFloat64, ETComplex64 -> Some ETComplex128
        | _ -> None

/// Active pattern for assignment target (lvalue) classification
let (|LVVar|LVIndex|LVField|LVOther|) = function
    | IRVar (id, _)              -> LVVar id
    | IRIndex (arr, indices, _)  -> LVIndex (arr, indices)
    | IRFieldAccess (obj, field) -> LVField (obj, field)
    | e                          -> LVOther e

// Element-type active patterns.
//
// These patterns project an IRType into the role of "array element type."
// Each pattern represents one concern (primitives, inference variables,
// named types, function values); a site that only handles primitives uses
// `PrimElem` or `AnyPrimElem` and fails to match otherwise, so silent
// fallthroughs are caught at compile time rather than producing wrong-typed
// values.

/// Strict primitive element. Doesn't match through unit annotation.
[<return: Struct>]
let (|PrimElem|_|) (ty: IRType) =
    match ty with
    | IRTScalar et -> ValueSome et
    | _ -> ValueNone

/// Primitive element, optionally unit-annotated or index-tagged. Workhorse
/// for read sites that just want the primitive and don't care whether
/// wrappers are attached. Matches through both IRTUnitAnnotated (physical
/// units) and IRTIdxTagged (nominal index tags) -- both preserve their
/// inner type and erase at codegen.
[<return: Struct>]
let (|AnyPrimElem|_|) (ty: IRType) =
    match ty with
    | IRTScalar et -> ValueSome et
    | IRTUnitAnnotated (IRTScalar et, _) -> ValueSome et
    | IRTIdxTagged (IRTScalar et, _) -> ValueSome et
    | _ -> ValueNone

/// The literal `zero` denotes at a scalar type, read through a unit
/// annotation or index tag (both erase): `0` for an integer, `0.0f` / `0.0`
/// for a float of that width, `false` for Bool, the complex zero of that
/// width built from its own components (`std::complex<T>(0, 0)`), and the
/// empty string `""` for String. None for anything else -- an open variable,
/// an array, a struct, a tuple -- which the caller decides about (composites:
/// `zeroValueOf`). Shared by lowering (a concrete `zero`) and the post-
/// monomorphization resolution of a generic one, so the two cannot disagree.
let zeroLiteralOf (ty: IRTypeG<IRExpr>) : IRExpr option =
    match ty with
    | AnyPrimElem (ETInt32 | ETInt64 | ETNat32 | ETNat64) -> Some (IRLit (IRLitInt 0L))
    | AnyPrimElem ETFloat32 -> Some (IRLit (IRLitFloat32 0.0f))
    | AnyPrimElem ETFloat64 -> Some (IRLit (IRLitFloat 0.0))
    | AnyPrimElem ETBool -> Some (IRLit (IRLitBool false))
    | AnyPrimElem ETComplex64 -> Some (IRComplex (IRLit (IRLitFloat32 0.0f), IRLit (IRLitFloat32 0.0f)))
    | AnyPrimElem ETComplex128 -> Some (IRComplex (IRLit (IRLitFloat 0.0), IRLit (IRLitFloat 0.0)))
    | AnyPrimElem ETString -> Some (IRLit (IRLitString ""))
    | _ -> None

/// The EXACT `(+)` identity at a scalar type (gap G74): the seed a STRICT
/// route gives an UNSEEDED fold (Lowering.resolveUnseededSeedsModule),
/// so the seeded chain `id + c0 + ..` is the left fold of the cells bit for
/// bit (formalism 2.4): `-0.0` / `-0.0f` for a real float, `(-0.0, -0.0)` for
/// a complex one (componentwise), `0` for an integer. None otherwise.
let addIdentityLiteralOf (ty: IRTypeG<IRExpr>) : IRExpr option =
    match ty with
    | AnyPrimElem (ETInt32 | ETInt64 | ETNat32 | ETNat64) -> Some (IRLit (IRLitInt 0L))
    | AnyPrimElem ETFloat32 -> Some (IRLit (IRLitFloat32 -0.0f))
    | AnyPrimElem ETFloat64 -> Some (IRLit (IRLitFloat -0.0))
    | AnyPrimElem ETComplex64 -> Some (IRComplex (IRLit (IRLitFloat32 -0.0f), IRLit (IRLitFloat32 -0.0f)))
    | AnyPrimElem ETComplex128 -> Some (IRComplex (IRLit (IRLitFloat -0.0), IRLit (IRLitFloat -0.0)))
    | _ -> None

/// Unit-annotated primitive: returns both the elem type and the unit
/// signature. For unit-aware sites that need to track or propagate units.
[<return: Struct>]
let (|UnitPrimElem|_|) (ty: IRType) =
    match ty with
    | IRTUnitAnnotated (IRTScalar et, units) -> ValueSome (et, units)
    | _ -> ValueNone

/// Inference variable in element position: the natural representation for
/// "kernel param's elem type, deferred until <@> unifies it with the
/// source array's per-row type."
[<return: Struct>]
let (|InferElem|_|) (ty: IRType) =
    match ty with
    | IRTInfer id -> ValueSome id
    | _ -> ValueNone

/// Named (struct or sum) elem type: the dispatch site for eventual codegen
/// support of arrays of user-defined types.
[<return: Struct>]
let (|NamedElem|_|) (ty: IRType) =
    match ty with
    | IRTNamed name -> ValueSome name
    | _ -> ValueNone

/// Function-valued elem type: reflects the array-function duality
/// (Array<T like Idx<n>> is conceptually `Idx<n> -> T`). Matches `IRTArrow`
/// when every slot is `SVal` (pure function, no storage-backed slots),
/// returning the `(args, ret)` view. Matches the empty-slot case too
/// (`IRTArrow ([], ret, None)`, a nullary function) -- the symmetric
/// counterpart to ArrayElem's empty-slot rejection. `identity` is ignored:
/// functions don't carry array identity.
[<return: Struct>]
let (|FuncElem|_|) (ty: IRType) =
    match ty with
    | IRTArrow (slots, ret, _) when slots |> List.forall (function SVal _ -> true | _ -> false) ->
        let args = slots |> List.map (function SVal t -> t | _ -> Blade.Failure.unreachable "IR types" "FuncElem: a slot its guard excluded")
        ValueSome (args, ret)
    | _ -> ValueNone

/// Smart constructor: build an arrow-shaped type from a parameter type
/// list and return type. Produces an `IRTArrow` with all-`SVal` slots
/// and no identity -- the unified-IR function form.
let mkFuncArrow (args: IRType list) (ret: IRType) : IRType =
    IRTArrow (args |> List.map SVal, ret, None)

/// THE TYPE-VARIABLE CAST'S CARRIER (`T(x)` in a generic body, formalism 2.4): the target is the instance's element,
/// which only monomorphization knows, so the cast travels as an application of the ZERO of a function type whose
/// result is that (still open) element -- a typed leaf head every IR walk already treats as a value, and whose types
/// monomorphization substitutes like any other. IRMono.resolveTypeVarCastsModule turns each into an ordinary IRCast
/// once the result is a concrete element; none survives monomorphization.
let typeVarCastCarrier (arg: IRExpr) (argTy: IRType) (resultTy: IRType) (loc: SrcLoc) : IRExpr =
    IRAppAt (IRZero (mkFuncArrow [ argTy ] resultTy), [ arg ], resultTy, loc)

/// A type-variable cast's carrier: (operand, result type, location).
[<return: Struct>]
let (|TypeVarCast|_|) (e: IRExpr) =
    match e with
    | IRAppAt (IRZero (IRTArrow ([ SVal _ ], _, None)), [ arg ], resultTy, loc) -> ValueSome (arg, resultTy, loc)
    | _ -> ValueNone

/// Validate the shape constraints on an IRTArrow's slot list and result:
///   1. If any slot is SIdxVirt, all slots from that point on must be too
///      (no SIdx/SVal after the first SIdxVirt).
///   2. If any slot is SIdxVirt, the result must NOT be IRTArrow (virtual
///      arrays' elements must be simple values).
/// Returns [] if well-formed, else human-readable error strings.
let rec validateArrowShape (slots: IRArrowSlot list) (result: IRType) : string list =
    let errs = ResizeArray<string>()
    let firstVirt =
        slots |> List.tryFindIndex (function SIdxVirt _ -> true | _ -> false)
    match firstVirt with
    | None -> ()  // No virtual slots -- no constraint
    | Some k ->
        // Constraint 1: all slots at or after k must be SIdxVirt
        slots
        |> List.iteri (fun i slot ->
            if i > k then
                match slot with
                | SIdxVirt _ -> ()
                | SIdx _ ->
                    errs.Add $"Slot {i} is SIdx but appears after first SIdxVirt at {k} (stored cannot follow virtual)"
                | SVal _ ->
                    errs.Add $"Slot {i} is SVal but appears after first SIdxVirt at {k} (virtual arrays cannot contain functions)")
        // Constraint 2: result must not be an arrow
        match result with
        | IRTArrow _ ->
            errs.Add("Virtual arrow has IRTArrow result (virtual arrays cannot contain arrays/functions)")
        | _ -> ()
    errs |> List.ofSeq

/// Array-shaped type: matches `IRTArrow` when slots are uniformly all
/// `SIdx` (stored) or all `SIdxVirt` (virtual); mixed slots or any `SVal`
/// do NOT match. Returns an `IRArrayType` view (`.ElemType`, `.IndexTypes`,
/// `.IsVirtual`, `.Identity`) reconstructed fresh on each match --
/// `IRArrayType` is view-only, no DU constructor wraps it. Empty-slot
/// arrows do NOT match (nullary functions, per `mkFuncArrow []`); rank-0
/// arrays don't exist as a type form (`mkArrayLike` collapses them to
/// their element type at the producer side).
[<return: Struct>]
let (|ArrayElem|_|) (ty: IRType) =
    match ty with
    | IRTArrow ([], _, _) -> ValueNone  // nullary function, not an array -- see docstring
    | IRTArrow (slots, result, identity) ->
        let allStored = slots |> List.forall (function SIdx _ -> true | _ -> false)
        let allVirtual = slots |> List.forall (function SIdxVirt _ -> true | _ -> false)
        if allStored || allVirtual then
            let indexTypes =
                slots |> List.map (function
                    | SIdx i -> i
                    | SIdxVirt i -> i
                    | _ -> Blade.Failure.unreachable "IR types" "ArrayElem: a slot its guards excluded")
            ValueSome {
                ElemType = result
                IndexTypes = indexTypes
                IsVirtual = allVirtual
                Identity = identity
            }
        else
            ValueNone
    | _ -> ValueNone

/// A stored array whose cells turned out to be arrays is one array of both axes (`A(i, j)` is `A(i)(j)`):
/// `function f(x) = [x, x]` called with a row returns a matrix. Written nested, its cells were read as pointers.
let flattenArrayCells (at: IRArrayType) : IRArrayType =
    match at.ElemType with
    | ArrayElem cell when not at.IsVirtual -> { at with IndexTypes = at.IndexTypes @ cell.IndexTypes; ElemType = cell.ElemType }
    | _ -> at

/// flattenArrayCells of an arrow whose result a substitution just settled.
let flattenArrayArrow (ty: IRType) : IRType =
    match ty with
    | ArrayElem ({ ElemType = ArrayElem _; IsVirtual = false } as at) ->
        let at = flattenArrayCells at
        IRTArrow (at.IndexTypes |> List.map SIdx, at.ElemType, at.Identity)
    | _ -> ty

/// A stored array's type as an OPERAND of the next loop: an axis the kernel of the map
/// that built it contributed (`TDimension`) is an axis of the value like any other, and
/// the next loop walks it (TypeCheckSupport.reSDimOperand, on the lowered type).
let operandAxes (ty: IRType) : IRType =
    match ty with
    | IRTArrow (slots, elem, identity) when slots |> List.exists (function SIdx ix -> ix.Kind <> SDimension | _ -> false) ->
        IRTArrow (slots |> List.map (function SIdx ix -> SIdx { ix with Kind = SDimension } | s -> s), elem, identity)
    | _ -> ty

/// Largest number of cells `zeroValueOf` spells out for an array-typed
/// component (a struct field, a tuple component, an array element of a zero):
/// the zero is an explicit array literal, one IR node per cell, so a large
/// static shape is refused rather than ballooning the program.
let zeroArrayCellCap = 65536L

/// `zero` at ANY type that has one: `zeroLiteralOf` for a scalar (numeric,
/// Bool, complex, String), and for a composite the composite of its parts'
/// zeros -- a struct is the struct with every field `zero` (recursively: a
/// nested struct, a String field "", a Bool field false), a tuple is
/// componentwise, and an array component is the zero-filled array of its
/// declared shape (nested array literals, row-major) when every axis is a
/// plain rank-1 index with a STATIC extent and the cell count is within
/// `zeroArrayCellCap`. None when any part has no zero: a sum type (there is
/// no canonical zero VARIANT -- no rule picks one), an array with a runtime
/// or packed/compound shape, a function, an open variable. `structFields`
/// names a struct's declared fields (None for a non-struct name). Shared by
/// the post-monomorphization resolution (IRMono.resolveTypedZerosModule), so
/// both back ends receive the same explicit value and neither invents one.
let zeroValueOf (structFields: string -> (string * IRType) list option) (ty: IRType) : IRExpr option =
    let rec go (fuel: int) (t: IRType) : IRExpr option =
        if fuel <= 0 then None else
        match zeroLiteralOf t with
        | Some lit -> Some lit
        | None ->
            match t with
            | Tagged inner -> go (fuel - 1) inner
            | IRTNamed n ->
                structFields n |> Option.bind (fun fields ->
                    let zs = fields |> List.map (fun (f, fty) -> go (fuel - 1) fty |> Option.map (fun z -> (f, z)))
                    if zs |> List.forall Option.isSome then Some (IRStructLit (n, zs |> List.map Option.get))
                    else None)
            | IRTTuple ts ->
                let zs = ts |> List.map (go (fuel - 1))
                if zs |> List.forall Option.isSome then Some (IRTuple (zs |> List.map Option.get)) else None
            | ArrayElem a ->
                let staticExtent (ix: IRIndexType) =
                    match ix.Extent with
                    | IRLit (IRLitInt n) when ix.Rank = 1 && ix.IxKind = IxKPlain && ix.Symmetry = SymNone && n >= 0L -> Some n
                    | _ -> None
                let extents = a.IndexTypes |> List.map staticExtent
                if a.IndexTypes.IsEmpty || not (extents |> List.forall Option.isSome) then None else
                let ns = extents |> List.map Option.get
                if ns |> List.fold (fun acc n -> if acc > zeroArrayCellCap then acc else acc * n) 1L > zeroArrayCellCap then None else
                go (fuel - 1) a.ElemType |> Option.map (fun ez ->
                    let rec build (ixs: IRIndexType list) (ns: int64 list) =
                        match ixs, ns with
                        | [ ix ], [ n ] -> IRArrayLit (List.replicate (int n) ez, { a with IndexTypes = [ ix ] })
                        | ix :: rest, n :: nrest ->
                            IRArrayLit (List.replicate (int n) (build rest nrest), { a with IndexTypes = ix :: rest })
                        | _ -> Blade.Failure.internalError "IR" "zeroValueOf: index/extent lists out of step"
                    build a.IndexTypes ns)
            | _ -> None
    go 64 ty

/// The refusal BOTH lanes give a `zero` that still reaches them after
/// IRMono.resolveTypedZerosModule, i.e. at a type `zeroValueOf` has no value
/// for: a sum type, a struct or tuple with such a part, an array component
/// whose shape is not static (or is past `zeroArrayCellCap`). None for every
/// other type (the lanes keep their old untyped `0` there: an index-tagged or
/// still-open scalar). The text becomes a C++ sentinel identifier as well as
/// an `#error` line (CodeGenState.exprError), so it keeps to words, spaces,
/// commas, colons, parentheses and quotes -- a backtick reached g++ as a
/// stray character.
let zeroHasNoValueMessage (ty: IRTypeG<IRExpr>) : string option =
    let what =
        match ty with
        | IRTNamed n | IRTUnitAnnotated (IRTNamed n, _) -> Some $"the named type '{n}'"
        | IRTTuple _ -> Some "a tuple type"
        | ArrayElem _ -> Some "an array type"
        | _ -> None
    what |> Option.map (fun w ->
        $"zero at {w} has no value: a sum type has no zero variant, and a struct, tuple or array has one only when every part does (an array part needs a static shape of at most 65536 cells)")

/// Stored-array variant of ArrayElem. Matches IRTArrow with all-SIdx slots
/// (non-empty). Useful for codegen paths that need to allocate / read
/// storage and want to reject virtual sources at the type-match level.
[<return: Struct>]
let (|StoredArrayElem|_|) (ty: IRType) =
    match ty with
    | IRTArrow ([], _, _) -> ValueNone  // nullary function -- see ArrayElem
    | IRTArrow (slots, result, identity)
        when slots |> List.forall (function SIdx _ -> true | _ -> false) ->
        let indexTypes = slots |> List.map (function SIdx i -> i | _ -> Blade.Failure.unreachable "IR types" "StoredArrayElem: a slot its guard excluded")
        ValueSome {
            ElemType = result
            IndexTypes = indexTypes
            IsVirtual = false
            Identity = identity
        }
    | _ -> ValueNone

/// Virtual-array variant of ArrayElem. Matches IRTArrow with all-SIdxVirt
/// slots (non-empty). Useful for iteration codegen and range/reverse/blocked
/// dispatch.
[<return: Struct>]
let (|VirtualArrayElem|_|) (ty: IRType) =
    match ty with
    | IRTArrow ([], _, _) -> ValueNone  // nullary function -- see ArrayElem
    | IRTArrow (slots, result, _identity)
        when slots |> List.forall (function SIdxVirt _ -> true | _ -> false) ->
        let indexTypes = slots |> List.map (function SIdxVirt i -> i | _ -> Blade.Failure.unreachable "IR types" "VirtualArrayElem: a slot its guard excluded")
        ValueSome {
            ElemType = result
            IndexTypes = indexTypes
            IsVirtual = true
            Identity = None  // Virtual arrays don't carry identity
        }
    | _ -> ValueNone

/// Smart constructor for a stored array arrow. The slot list is the
/// array's index types each wrapped as `SIdx`, the result is the
/// element type, and identity is the caller-supplied handle.
let mkArrayArrow (indexTypes: IRIndexType list) (elemType: IRType) (identity: ArrayIdentity option) : IRType =
    IRTArrow (indexTypes |> List.map SIdx, elemType, identity)

/// Smart constructor for a virtual array arrow. Identity is forced to `None`
/// (virtual arrays don't materialize, so there's no handle to track).
///
/// Gate: invokes `validateArrowShape` and raises on any violation -- most
/// commonly an `IRTArrow` passed as `elemType` (virtual arrays must hold
/// simple values). This is a compiler-invariant check, not a user-facing
/// diagnostic; user-facing rejection (e.g. `reverse` of an array-of-arrays)
/// belongs earlier, in TypeCheck. A raise here means an invalid shape got
/// through upstream -- treat as a bug report on that path.
///
/// `mkArrayArrow`/`mkFuncArrow` don't gate: without any `SIdxVirt` neither
/// constraint can fire. If those ever admit mixed slots, move the gate here too.
let mkVirtualArrayArrow (indexTypes: IRIndexType list) (elemType: IRType) : IRType =
    let slots = indexTypes |> List.map SIdxVirt
    match validateArrowShape slots elemType with
    | [] -> IRTArrow (slots, elemType, None)
    | errs ->
        Blade.Failure.internalErrorWith "IR types"
            (sprintf "mkVirtualArrayArrow: invalid virtual-array shape:\n  %s\n  indexTypes count: %d"
                     (System.String.Join("\n  ", errs)) indexTypes.Length)
            "element type" (Blade.StableKey.text elemType)

/// Smart constructor that takes an `IRArrayType` view (as returned by
/// `ArrayElem`) and produces the appropriate `IRTArrow` form. Dispatches
/// on `IsVirtual` to choose between `mkArrayArrow` (stored, all-SIdx)
/// and `mkVirtualArrayArrow` (virtual, all-SIdxVirt).
///
/// Used at form-update producer sites: `ArrayElem arr -> mkArrayLike { arr with ... }`.
/// The virtual/stored character is preserved through the rebuild.
let mkArrayLike (arr: IRArrayType) : IRType =
    // Rank-0 collapse: a zero-rank array equals its element. Prevents the
    // empty-slot `IRTArrow ([], _, _)` form, which is reserved for nullary
    // functions per mkFuncArrow. Without this guard, `mkArrayLike` with
    // empty IndexTypes would produce a shape ambiguous with a nullary
    // function and consumers via ArrayElem would reject it.
    if arr.IndexTypes.IsEmpty then
        arr.ElemType
    elif arr.IsVirtual then
        mkVirtualArrayArrow arr.IndexTypes arr.ElemType
    else
        mkArrayArrow arr.IndexTypes arr.ElemType arr.Identity

/// The kappa_k component array type of a Dist<order, elem, axes> (typed dist
/// tower, ppl/NOTES.md). kappa_1 is the mean tensor over the variable axes
/// as-declared; kappa_k for k >= 2 is the order-k joint cumulant, symmetric-
/// packed over the FUSED variable-axis space: one SymIdx record of Rank k
/// whose Extent is the product of the axes' extents. Used by the checker to
/// type cumulant(d, k) projections and by Zonk to ERASE IRTDist into the
/// component tuple.
let distComponentType (k: int) (elem: IRType) (axes: IRIndexType list) : IRType =
    if k = 1 then
        mkArrayArrow axes elem None
    else
        let fusedExtent =
            match axes with
            | [] -> IRLit (IRLitInt 0L)
            | [one] -> one.Extent
            | first :: rest ->
                rest |> List.fold (fun acc a ->
                    match acc, a.Extent with
                    | IRLit (IRLitInt m), IRLit (IRLitInt n) -> IRLit (IRLitInt (m * n))
                    | l, r -> IRBinOp (IRElementwise, IRMul, l, r, SrcLoc.Nowhere)) first.Extent
        let symIdx = {
            Id = (axes |> List.tryHead |> Option.map _.Id |> Option.defaultValue 0)
            Rank = k
            Extent = fusedExtent
            Symmetry = SymSymmetric
            Tag = None; IxKind = IxKPlain
            Kind = SDimension
            Dependencies = []
        }
        mkArrayArrow [symIdx] elem None

/// All component types kappa_1 .. kappa_order of a Dist -- the tuple a Dist
/// value erases to after type checking.
let distComponentTypes (order: int) (elem: IRType) (axes: IRIndexType list) : IRType list =
    [ for k in 1 .. order -> distComponentType k elem axes ]

/// THE AXIS EACH COORDINATE OF AN INDEX RECORD BELONGS TO, by name, one per
/// coordinate (formalism 3.5, 3.10). A keyed record -- a compound, a sparse one --
/// is a set of tuples over other axes, and its own tag names its kind: a
/// coordinate of a compound belongs to the mask's axis, one of a sparse record to
/// the index type its keys are values of, one of a domain to its field's axis.
/// Every reader of a keyed slot asks here: what a range over it hands a kernel,
/// what a subscript into it is judged against and looked up in. Any other record
/// gives its own tag to each coordinate.
let coordinateTags (ix: IRIndexType) : string option list =
    let k = max 1 ix.Rank
    let named (axes: string option list) =
        if axes.Length <> k then List.replicate k None
        else axes |> List.map (Option.filter (fun t -> not (t.StartsWith "__")))
    match ix.Extent with
    | _ when ix.Tag |> Option.exists (fun t -> t.StartsWith haloWinTagPrefix) -> List.replicate k ix.Tag
    | IRSparseKeys (SkDomain p) -> p.Levels |> List.map (_.Axis)
    | IRSparseKeys (SkRuntime (IRVar (_, ArrayElem keys), _)) ->
        let axis t = match t with IRTIdxTagged (_, IRefNamed n) -> Some n | _ -> None
        named (match keys.ElemType with IRTTuple ts -> ts |> List.map axis | t -> [ axis t ])
    | IRSparseKeys _ -> List.replicate k None
    | IRCompoundMask (_, axes) -> named axes
    | IROrbitClass (_, _, baseTag) -> List.replicate k baseTag
    | IRCompoundProject (_, _, axes) when ix.IxKind <> IxKPlain -> named axes
    | _ -> List.replicate ix.Rank ix.Tag

/// What an IRFiltered node builds, with the type of the binding that builds it: a sparse array's keys
/// are read under the name its selector has now.
type FilteredBuild =
    | BuildsCompound of IRType
    | BuildsSparse of IRType
let filteredBuild (ty: IRType) (selector: IRExpr) : FilteredBuild =
    match ty with
    | ArrayElem ({ IndexTypes = head :: trailing } as at) when head.IxKind = IxKSparse ->
        let head =
            match head.Extent, selector with
            | IRSparseKeys (SkRuntime (_, arity)), IRVar _ -> { head with Extent = IRSparseKeys (SkRuntime (selector, arity)) }
            | _ -> head
        BuildsSparse (mkArrayLike { at with IndexTypes = head :: trailing })
    | _ -> BuildsCompound ty

/// Is this record a set of keys over other axes, looked up by them?
let isKeyedRecord (ix: IRIndexType) : bool = ix.IxKind = IxKCompound || ix.IxKind = IxKSparse

/// A sparse record whose keys are an array the program computes: its coordinates
/// are that array's cells, which prove nothing.
let isRuntimeKeyRecord (ix: IRIndexType) : bool =
    match ix.Extent with
    | IRSparseKeys (SkRuntime _) -> true
    | _ -> false

/// Is this a coordinate record of a key (coordinateRecords)? The table is asked for
/// the whole key and checks it, so the advice on an untagged subscript, that a tag
/// or a range saves its check, does not hold for one coordinate.
let isKeyCoordinate (ix: IRIndexType) : bool =
    match ix.Extent with
    | IRCompoundMask _ | IRSparseKeys _ -> true
    | IRCompoundProject _ -> ix.Rank = 1 && ix.Tag.IsSome
    | _ -> false

/// One record per coordinate of `ix`, named by the coordinate's own axis. A keyed
/// record's extent stays: the lookup, not a bound, says which keys exist.
let coordinateRecords (ix: IRIndexType) : IRIndexType list =
    coordinateTags ix |> List.map (fun tag -> { ix with Rank = 1; IxKind = IxKPlain; Symmetry = SymNone; Tag = tag })

/// The length of the axis and the number of stored cells of a group that a kept cell's block may hold
/// (decision G1095): a pair, symmetric or antisymmetric, of a length known when compiling.
let blockGroup (ix: IRIndexType) : (int64 * int64) option =
    match ix.IxKind, ix.Rank, ix.Symmetry, ix.Extent with
    | IxKPlain, 2, SymSymmetric, IRLit (IRLitInt n) when n >= 1L -> Some (n, n * (n + 1L) / 2L)
    | IxKPlain, 2, SymAntisymmetric, IRLit (IRLitInt n) when n >= 2L -> Some (n, n * (n - 1L) / 2L)
    | _ -> None

/// The block of a sparse array's cell is one run over PLAIN trailing axes, and a compound's holds a packed
/// pair besides (blockGroup, PackedBlocks). A packed symmetric group stores fewer cells than its extents say, so the
/// copy into the compact buffer took other cells (B(2, 1, 0) read 8.0, right 10.0).
let packedTrailingRefusal (builder: string) (packs: IRIndexType -> bool) (trailing: IRIndexType list) : string option =
    trailing |> List.tryFindIndex (fun ix -> ix.Symmetry <> SymNone && ix.Rank >= 2 && not (packs ix))
    |> Option.map (fun k ->
        let holds = if packs trailing[k] then "" elif builder.StartsWith "sparse" then "plain axes only" else "plain axes, and symmetric or antisymmetric pairs of a length known when compiling"
        $"{builder}: trailing axis {k + 1} of the array is a packed symmetric group, and a kept cell's block holds {holds}. Store the array with that group's axes dense first: `decompact(A, d)`")

/// The view transform behind `load_compound(var, mask)`: replace a
/// variable's dimensions with a single CompoundIdx whose presence mask is
/// `maskIR`. Pure type transform -- no data read; materialization happens
/// at `|> read`. The mask is an INPUT array, so no is_nan synthesis (Blade
/// core stays NaN-less).
///
/// The mask covers a LEADING PREFIX of the variable's dims, matched by
/// index-type Id; the masked prefix collapses into one CompoundIdx
/// (Rank = mask rank), the remainder stays regular trailing slots
/// (`Array<T like CompoundIdx<mask>, Idx<...>>`, formalism 4.5; all-dims
/// coverage gives scalar `Compound<T, RANK>`). The mask is ANY integer
/// array (NetCDF has no bool type; flag vars are NC_BYTE/NC_UBYTE/NC_INT, nonzero =
/// present) -- `load_compound` is itself the signal that triggers the int ->
/// std::vector<bool> conversion at materialization. Reordered/non-prefix/
/// non-integer masks and ragged trailing dims are rejected or deferred.
let compoundViewType (freshId: IRId) (varArr: IRArrayType) (maskArr: IRArrayType) (maskIR: IRExpr) : Result<IRType, string> =
    let isMaskElem =
        match maskArr.ElemType with
        | IRTScalar (ETInt64 | ETInt32 | ETNat32 | ETNat64 | ETBool) -> true
        | _ -> false
    if not isMaskElem then
        let got = match maskArr.ElemType with IRTScalar et -> castNameOf et | t -> Blade.StableKey.text t
        Error (sprintf "load_compound: the mask must be an integer presence array (NetCDF stores flag/mask variables as NC_BYTE, NC_UBYTE or NC_INT, read as Int64 or Nat32; nonzero = present); got element type %s" got)
    else
        let varIdxs = varArr.IndexTypes
        let maskIdxs = maskArr.IndexTypes
        let maskRank = List.length maskIdxs
        // The mask must cover a LEADING prefix, in order; remaining dims are
        // regular trailing slots (maskRank = total -> empty trailing, scalar
        // Compound). Two dims "correspond" via INDEX-SPACE IDENTITY, not
        // equal extents (mirrors IR.indexSpacesMatch, replicated inline since
        // this precedes it): same Id (provider shares one index-type
        // instance per file), OR same non-anonymous Tag (a NAMED index type
        // matches across fresh Ids), OR both anonymous sharing a named-
        // reference extent (IRVar id / IRParam name). Bare literal-extent
        // equality does NOT match (formalism 14.6) -- shared identity must
        // be established by NAMING the index types.
        let dimsMatch (d: IRIndexType) (m: IRIndexType) : bool =
            if d.Id = m.Id then true
            else
                match d.Tag, m.Tag with
                | Some tagD, Some tagM -> tagD = tagM
                | None, None ->
                    (match d.Extent, m.Extent with
                     | IRVar (idD, _), IRVar (idM, _) -> idD = idM
                     | IRParam (nD, _, _), IRParam (nM, _, _) -> nD = nM
                     | _ -> false)
                | _ -> false
        let isLeadingPrefix =
            maskRank <= List.length varIdxs
            && List.forall2 dimsMatch (varIdxs |> List.truncate maskRank) maskIdxs
        let symmetric (ix: IRIndexType) = ix.Symmetry <> SymNone && ix.Rank >= 2
        let coordinates = maskIdxs |> List.sumBy (fun ix -> max 1 ix.Rank)
        let coversGroup =
            List.exists symmetric maskIdxs
            || (varIdxs |> List.scan (fun at ix -> at + max 1 ix.Rank) 0 |> List.zip (varIdxs @ [ List.last varIdxs ])
                |> List.exists (fun (ix, at) -> symmetric ix && at < coordinates))
        if coversGroup then
            Error "compound(dense, mask): the mask covers the axes of a packed symmetric group. What it keeps can stay packed only where the mask is itself symmetric, and that is not built: store both dense first, `compound(decompact(A, d), decompact(mask, d))`, which also takes a mask that is not symmetric"
        elif not isLeadingPrefix then
            let varIds = varIdxs |> List.map _.Id
            let maskIds = maskIdxs |> List.map _.Id
            Error (sprintf "compound/load_compound: the mask must cover a leading prefix of the array's dimensions, sharing index-space identity (same named index type, or same provider dimension). Mask and dense leading dimensions do not correspond (mask dim Ids %s vs array dim Ids %s). Name the shared index types (e.g. `type LatIdx = Idx<n>`) so the mask and dense array refer to the same index space; reordered or non-prefix masks are not yet supported" (Blade.StableKey.text maskIds) (Blade.StableKey.text varIds))
        else
            let compoundIdx =
                { Id = freshId
                  Rank = maskRank
                  Extent = IRCompoundMask (maskIR, maskIdxs |> List.collect coordinateTags)
                  Symmetry = SymNone
                  Tag = Some "__compoundidx"; IxKind = IxKCompound
                  Kind = SDimension
                  Dependencies = [] }
            // Trailing regular dims: the variable's dimensions after the masked
            // prefix. Empty in the all-dims case (scalar Compound<T, RANK>).
            let trailing = varArr.IndexTypes |> List.skip maskRank
            match packedTrailingRefusal "compound(dense, mask)" (blockGroup >> Option.isSome) trailing with
            | Some refusal -> Error refusal
            | None -> Ok (mkArrayArrow (compoundIdx :: trailing) varArr.ElemType varArr.Identity)

// Type-pattern matching (concrete + abstract) -- shared by the type-structure
// test harness and the language server's "type of expression" queries.
//
// `matchesTypePattern pattern actual` decides whether `actual` is an
// INSTANCE of `pattern` (CONCRETE = strict structural equality on identity
// dimensions; ABSTRACT = holes matching any filling). Deliberately NOT
// `unify` (symmetric, treats SymNone as compatible with any symmetry --
// wrong for an assertion) and NOT raw `=` (too strict: compares extents/
// inference ids/synthetic tags, none of which are type identity).
//
// Holes in the PATTERN: `IRTInfer _` (whole-type hole), `IRTNat None`
// (abstract type-level nat), an abstract index Extent (always ignored --
// extents are runtime values, never type identity). Everything else in the
// pattern matches concretely.
let rec matchesTypePattern (pattern: IRType) (actual: IRType) : bool =
    match pattern, actual with
    // Whole-type hole in the pattern matches anything.
    | IRTInfer _, _ -> true
    | IRTScalar e1, IRTScalar e2 -> e1 = e2
    | IRTNamed n1, IRTNamed n2 -> n1 = n2
    | IRTUnit, IRTUnit -> true
    | IRTNat _, IRTNat _ -> true       // nat-vs-nat: value is not type identity
    | ArrayElem p, ArrayElem a ->
        // Rank and virtual character are identity.
        p.IndexTypes.Length = a.IndexTypes.Length
        && p.IsVirtual = a.IsVirtual
        && List.forall2 matchesIndexPattern p.IndexTypes a.IndexTypes
        && matchesTypePattern p.ElemType a.ElemType
    | IRTTuple ps, IRTTuple as_ ->
        ps.Length = as_.Length && List.forall2 matchesTypePattern ps as_
    | FuncElem (pa, pr), FuncElem (aa, ar) ->
        pa.Length = aa.Length
        && List.forall2 matchesTypePattern pa aa
        && matchesTypePattern pr ar
    | IRTComputation p, IRTComputation a -> matchesTypePattern p a
    | _ -> pattern = actual   // fallback: exact structural equality

/// Per-index pattern match. Rank and Symmetry are type identity and must match
/// exactly UNLESS the pattern leaves them abstract:
///   - Rank = 0 in the pattern is the "any rank" hole.
///   - A user-meaningful Tag in the pattern must match; a None tag or a
///     synthetic `__` tag in the pattern is treated as "don't care".
/// Extent and Dependencies are NEVER compared (runtime / iteration detail).
/// Kind (S/T dimension) IS compared (it's part of how the dimension behaves).
and matchesIndexPattern (p: IRIndexType) (a: IRIndexType) : bool =
    let rankOk = p.Rank = 0 || p.Rank = a.Rank
    let symOk = p.Symmetry = a.Symmetry
    let kindOk = p.Kind = a.Kind
    let tagOk =
        match p.Tag with
        | None -> true
        | Some t when t.StartsWith("__") -> true
        | Some t -> (a.Tag = Some t)
    rankOk && symOk && kindOk && tagOk


//
// The IR admits two definitionally-equivalent encodings of the same type
// (formalism section 5.2): Nested (IRTArrow ([SIdx I; SIdx J], IRTArrow
// ([SVal P], R, None), Some id)) vs Flat (IRTArrow ([SIdx I; SIdx J; SVal P],
// R, Some id)). Producers emit nested forms exclusively, so this normalizer
// is currently a no-op on producer output; its value is a canonical form for
// decidable type equivalence, future-proofing for any mixed-slot producer,
// and making the section 5.2 identity an algorithm rather than an external
// proof obligation. The canonical form is the NESTED one; there is no
// normalizer in the other direction.

/// Kind discriminator for arrow slots, used for grouping consecutive
/// slots of the same kind during normalization. The integer values are
/// arbitrary; only equality matters.
let private slotKind (s: IRArrowSlot) : int =
    match s with
    | SIdx _ -> 0
    | SIdxVirt _ -> 1
    | SVal _ -> 2

/// True if all slots have the same kind. Vacuously true for an empty
/// list (which represents a nullary function per mkFuncArrow []).
let private isUniformKind (slots: IRArrowSlot list) : bool =
    match slots with
    | [] -> true
    | first :: rest ->
        let k = slotKind first
        rest |> List.forall (fun s -> slotKind s = k)

/// Group consecutive slots of the same kind into sub-lists. Order is
/// preserved. For an empty input, returns empty. For uniform input,
/// returns a single-group list.
let private groupConsecutiveByKind (slots: IRArrowSlot list) : IRArrowSlot list list =
    let rec loop (current: IRArrowSlot list) (acc: IRArrowSlot list list) (remaining: IRArrowSlot list) =
        match remaining with
        | [] ->
            match current with
            | [] -> List.rev acc
            | _ -> List.rev (List.rev current :: acc)
        | x :: xs ->
            match current with
            | [] -> loop [x] acc xs
            | y :: _ when slotKind x = slotKind y -> loop (x :: current) acc xs
            | _ -> loop [x] (List.rev current :: acc) xs
    loop [] [] slots

/// Normalize an IRType to the canonical nested form; walks every IRType
/// subterm, splitting mixed-slot `IRTArrow`s at slot-kind boundaries into a
/// chain of nested uniform-kind arrows.
///
/// Identity propagation: the outermost split sub-arrow
/// inherits the original identity, inner sub-arrows get `None` -- identity
/// tracks a stored-array handle from program start, and inner sub-arrows are
/// either function residuals (no identity) or function-returned arrays
/// (identity unknown at type level).
let rec normalizeToNested (ty: IRType) : IRType =
    match ty with
    | IRTArrow (slots, result, idOpt) ->
        // Recurse first: normalize result, and any IRType inside SVal slots.
        // Index types (SIdx, SIdxVirt) carry IRIndexType, which doesn't
        // contain IRType members -- opaque under this walker.
        let normResult = normalizeToNested result
        let normSlots =
            slots |> List.map (fun s ->
                match s with
                | SVal t -> SVal (normalizeToNested t)
                | SIdx _ | SIdxVirt _ -> s)
        // Now decide whether to split this arrow.
        if isUniformKind normSlots then
            // Already uniform; rebuild with normalized sub-parts.
            IRTArrow (normSlots, normResult, idOpt)
        else
            // Mixed slots -- split at kind boundaries into nested arrows.
            let groups = groupConsecutiveByKind normSlots
            match groups with
            | [] ->
                // Unreachable: isUniformKind is true for empty lists, so
                // we never enter this branch with [] slots.
                IRTArrow (normSlots, normResult, idOpt)
            | firstGroup :: restGroups ->
                // Build inner arrows right-to-left with None identity.
                let inner =
                    List.foldBack
                        (fun grp acc -> IRTArrow (grp, acc, None))
                        restGroups
                        normResult
                // Outermost arrow inherits the original identity.
                IRTArrow (firstGroup, inner, idOpt)

    // Compound types: recurse into substructure.
    | IRTTuple ts ->
        IRTTuple (ts |> List.map normalizeToNested)
    | IRTLoop lt ->
        IRTLoop { lt with
                    ArrayTypes = lt.ArrayTypes |> List.map normalizeToNested
                    KernelType = lt.KernelType |> Option.map normalizeToNested }
    | IRTComputation inner ->
        IRTComputation (normalizeToNested inner)
    | IRTPoly (baseT, var) ->
        IRTPoly (normalizeToNested baseT, var)
    | IRTIdxTagged (inner, tag) ->
        IRTIdxTagged (normalizeToNested inner, tag)
    | IRTUnitAnnotated (inner, units) ->
        IRTUnitAnnotated (normalizeToNested inner, units)
    | IRTDist (order, elem, axes) ->
        // Axes are IRIndexTypes (no IRType members) -- opaque under this walker.
        IRTDist (order, normalizeToNested elem, axes)

    // Leaf types -- no IRType subterms.
    | IRTScalar _
    | IRTUnit
    | IRTNat _
    | IRTNamed _
    | IRTInfer _
    | IRTGroupKeys _ -> ty

/// Structural equivalence on IRTypes, modulo the canonical (B-nested)
/// normalization: `true` iff `t1` and `t2` normalize to the same form under
/// `normalizeToNested`.
///
/// Bridges section 5.3 mixed-slot identity (flat mixed-slot arrows and their
/// split nested forms, e.g. `IRTArrow ([SIdx I, SVal A], R, _)` ==
/// `IRTArrow ([SIdx I], IRTArrow ([SVal A], R, _), _)`), but NOT section 5.2
/// array identity: `Array<T like I, J>` and `Array<Array<T like J> like I>`
/// are NOT equivalent here (the normalizer only splits at slot-kind
/// boundaries; uniform-kind multi-slot is already canonical).
///
/// Does NOT alpha-rename IRTInfer ids -- those are globally unique
/// unification handles, not bound variables.
let irTypeEquiv (t1: IRType) (t2: IRType) : bool =
    normalizeToNested t1 = normalizeToNested t2

/// Tuple elem type. Arrays of tuples. Useful for structured records that
/// don't have a named type definition.
[<return: Struct>]
let (|TupleElem|_|) (ty: IRType) =
    match ty with
    | IRTTuple ts -> ValueSome ts
    | _ -> ValueNone

/// Pre-specialization parameter-pack type (`Poly<T^r>`): a base type + arity
/// variable that `specializeFunction` expands into `r` individual params at
/// compile time. Semantically a tuple of base types, not a container -- no
/// value-level representation outside the function-parameter position.
///
/// `Poly` in element position (`Array<Poly<T^k> like ...>`) has unclear
/// semantics (packs resolve at specialization time, array elements at
/// runtime); sites matching `PolyElem` should emit an explicit "not
/// implemented" error rather than silently doing the wrong thing.
[<return: Struct>]
let (|PolyElem|_|) (ty: IRType) =
    match ty with
    | IRTPoly (inner, var) -> ValueSome (inner, var)
    | _ -> ValueNone

/// Elem types that aren't valid as array elements. These represent
/// runtime structures or compile-time-only constructs that have no
/// value-level meaning:
///   - IRTLoop: a loop object, not a value
///   - IRTComputation: deferred-computation wrapper
///   - IRTGroupKeys: opaque runtime CSR structure
let (|InvalidElem|_|) (ty: IRType) =
    match ty with
    | IRTLoop _
    | IRTComputation _
    | IRTGroupKeys _ -> true
    | _ -> false


/// Strip unit annotation from a type, returning the bare type
let rec stripUnits (ty: IRType) : IRType =
    match ty with
    | IRTUnitAnnotated (inner, _) -> stripUnits inner
    | _ -> ty

/// The index lists whose `let b = a` copy is a plain row-by-row copy in every
/// lane (formalism 2.7): plain unsymmetric axes, and the ragged-family and
/// dependent inner axes of a ragged or dependent-index store. The write and
/// storage analyses read a second name of such an array as its own storage.
let isPlainOrRaggedCopyIndexList (ixs: IRIndexType list) : bool =
    ixs |> List.forall (fun ix ->
        (ix.IxKind = IxKPlain && ix.Symmetry = SymNone)
        || isRaggedFamilyKind ix.IxKind || ix.IxKind = IxKDepInner)

/// The seed of a GUARDED fold: an `IRNonEmptySeed`, or a join's seed tuple
/// with one among its legs (design-finding note 4). The fold it seeds fails
/// BL8003 when it folds no cell.
let isGuardedFoldSeed (seed: IRExpr) : bool =
    match seed with
    | IRNonEmptySeed _ -> true
    | IRTuple ss -> ss |> List.exists (function IRNonEmptySeed _ -> true | _ -> false)
    | _ -> false

/// Extract unit signature from a type, if present. An OPEN unit is no signature:
/// it answers None, and TypeCheckInferUnits.unitsStillOpen tells it from a bare value.
let getUnits (ty: IRType) : UnitSig option =
    match ty with
    | IRTUnitAnnotated (_, units) when not units.Open -> Some units
    | _ -> None

/// Put a unit on a type, where a unit can live. A unit measures a VALUE, so
/// on an ARRAY it belongs to the element: `Array<Float64<meters> like I>`,
/// never `IRTUnitAnnotated (Array<..>, meters)`. The wrapped form arises when
/// a unit-carrying type variable (`x: T<meters>`) is bound to an array --
/// unify drops the wrapper and binds `T` to the whole argument -- and it
/// matches no `ArrayElem` pattern anywhere downstream: codegen emitted the
/// parameter as the raw `promote<double, 1>::type` pointer (BL9002).
/// Substitution, resolution and zonk rebuild through here, so the array
/// reading is the only one that survives. An element that already carries a
/// unit keeps it (the call judgment compared the two). An OPEN unit
/// (UnitSig.Open) replaces whatever unit the type has.
let rec unitAnnotate (inner: IRType) (units: UnitSig) : IRType =
    match inner with
    | IRTUnitAnnotated (bare, _) when units.Open -> unitAnnotate bare units
    | IRTArrow (slots, result, identity)
        when not slots.IsEmpty
             && slots |> List.forall (function SIdx _ | SIdxVirt _ -> true | SVal _ -> false) ->
        let elem =
            match result with
            | IRTUnitAnnotated _ when not units.Open -> result
            | _ -> unitAnnotate result units
        IRTArrow (slots, elem, identity)
    | _ -> IRTUnitAnnotated (inner, units)

/// A type without its unit, an array's being its element's.
let dropElemUnits (ty: IRType) : IRType =
    match stripUnits ty with
    | IRTArrow (slots, result, identity)
        when not slots.IsEmpty
             && slots |> List.forall (function SIdx _ | SIdxVirt _ -> true | SVal _ -> false) ->
        IRTArrow (slots, stripUnits result, identity)
    | bare -> bare

/// A type that is still a variable, bare or under an OPEN unit (UnitSig.Open): `r` and `r * w` for a parameter `r`
/// that no use has given a shape. What `r * w` is asked to be, `r` is.
[<return: Struct>]
let (|OpenVar|_|) (ty: IRType) : int voption =
    match ty with
    | IRTInfer v -> ValueSome v
    | IRTUnitAnnotated (IRTInfer v, u) when u.Open -> ValueSome v
    | _ -> ValueNone

/// A type with every OPEN unit in it (UnitSig.Open) taken off.
let rec dropOpenUnits (ty: IRType) : IRType =
    match ty with
    | IRTUnitAnnotated (inner, u) when u.Open -> dropOpenUnits inner
    | IRTTuple parts -> IRTTuple (List.map dropOpenUnits parts)
    | IRTArrow (slots, result, identity) -> IRTArrow (slots, dropOpenUnits result, identity)
    | _ -> ty

/// Flatten nested tuple types: ((a, b), c) -> (a, b, c)
/// Makes left-folded tuples syntactically equivalent to flat tuples.
let rec flattenTupleType (ty: IRType) : IRType =
    match ty with
    | IRTTuple ts ->
        let flattened =
            ts |> List.collect (fun t ->
                match flattenTupleType t with
                | IRTTuple inner -> inner
                | other -> [other])
        IRTTuple flattened
    | _ -> ty

/// THE TYPE OF A JOIN (owner ruling 2026-12-20, ledger G544: "`j` should be
/// flat"): an infix `<&!>` / `<&>` chain is the FLAT tuple of its legs, as
/// the reduction-join forms are. Joining concatenates legs, so a leg whose
/// type is a tuple -- a join, named or not (`let j2 = a <&!> b; j2 <&!> c`)
/// -- contributes its components; any other leg (a map, a fold) is one
/// component. The checker (TypeCheckInfer's join arms) and every lane's value
/// (`typeOf`, the interpreter's forceTreeShaped, the emitters' flat
/// `make_tuple`) read this one rule.
let joinTupleType (l: IRType) (r: IRType) : IRType =
    let legs (t: IRType) = match t with IRTTuple ts -> ts | t -> [ t ]
    IRTTuple (legs l @ legs r)
/// Extract the flat leaf types from a potentially nested tuple.
/// ((a, b), c) -> [a; b; c]
let rec flattenTupleLeaves (ty: IRType) : IRType list =
    match ty with
    | IRTTuple ts -> ts |> List.collect flattenTupleLeaves
    | _ -> [ty]

// Loop Structure (For Code Generation)

// Index Space Matching (for Partial Product Symmetry)

/// Information about an index space (for partial symmetry detection)
type IndexSpaceInfo = {
    Tag: string option
    Extent: IRExpr
    Symmetry: SymmetryClass
    Kind: DimensionKind
    SourceRank: int
}


/// Check if two index spaces are "shared" (same logical index space).
/// DIAGNOSTIC-ONLY: nominal index-space identity is NOT a symmetry license --
/// distinct arrays over the same named index type get NO triangular grouping
/// (proofs.md shared_units_insufficient; grouping requires array identity,
/// see rawAxisGroups). Kept for alignment diagnostics and future
/// nominal-typing checks.
let indexSpacesMatch (a: IndexSpaceInfo) (b: IndexSpaceInfo) : bool =
    if a.Kind <> SDimension || b.Kind <> SDimension then false
    else
        match a.Tag, b.Tag with
        | Some tagA, Some tagB -> tagA = tagB
        | None, None ->
            // Only match on named references (variables or parameters),
            // not on anonymous literal extents. Two arrays that happen to
            // have the same length don't share an index space.
            // See section 14.6: "commutativity is the license, shared index spaces
            // are the payoff" -- shared means same named type, not same extent.
            match a.Extent, b.Extent with
            | IRVar (idA, _), IRVar (idB, _) -> idA = idB
            | IRParam (nA, _, _), IRParam (nB, _, _) -> nA = nB
            | _ -> false
        | _ -> false

// Loop Level Structure

/// Represents a single loop level in the nested loop structure
/// The KIND of an index type -- the classification iteration/addressing and
/// other kind-specific logic dispatch on. Derived from Symmetry + Tag
/// (mirrors behaviorOf). Symmetry-like classes are ONE grouped arm (shared
/// triangular/simplex storage); Compound, Dep, Ragged are siblings with
/// their own storage/iteration. SymNone is NOT a kind -- "no class
/// assigned", resolving to plain dense only when no tag claims it. New
/// kinds (Enum, CG, ...) add an arm here.
let (|IxSymmetryLike|IxCompound|IxDep|IxRagged|IxTree|IxDense|) (ix: IRIndexType) =
    match ix.Symmetry with
    // A wreath class groups with symmetry-like: compact storage over a
    // permutation group with a +-1 character needs canonicalization/compact
    // iteration. It is NOT a single simplex, so consumers reached through
    // this arm refuse it explicitly (orbitStorageUnsupported) instead of
    // falling into depth-1 triangular machinery -- IxDense would silently
    // miscompile (a dense walk over prod(ri) axes into a pool sized for the fold).
    | SymSymmetric | SymAntisymmetric | SymHermitian | SymWreath -> IxSymmetryLike
    | SymNone ->
        // Kind dispatch reads IxKind, never Tag strings (audit section 3.3) --
        // exhaustive, so a new IxKind case must decide its family here.
        (match ix.IxKind with
         // IxKSparse groups with compound: same tabulated storage/iteration
         // shape (materialized index, cardinality-bounded loop).
         | IxKCompound | IxKCompoundDynamic | IxKSparse -> IxCompound
         // IxKOrbit with Symmetry = SymNone is a MALFORMED record (the two
         // are stamped together by the one constructor; validateIR checks
         // Tag/IxKind agreement). Grouping it dense would give that record a
         // plausible dense reading, so it's refused via symmetry-like instead.
         | IxKOrbit -> IxSymmetryLike
         | IxKDep | IxKDepInner | IxKDepOuter -> IxDep
         | IxKRagged | IxKRaggedInline | IxKRaggedOpaque -> IxRagged
         // IxKTree gets its OWN family rather than grouping with dense, even
         // though a tree's cells are dense (see placementOf above). The
         // difference is the SUBSCRIPT: a tree slot is addressed by a PATH that
         // folds through the degree tables, not by an ordinal. Grouping it dense
         // would give every consumer reached through this pattern a plausible
         // dense reading of a record it has no addressing for -- the same
         // silent-miscompile shape the wreath arm above refuses. This is the ONE
         // FS0025-exhaustive dispatch point in the tree feature, so a future
         // consumer that forgets trees fails the BUILD rather than the runtime.
         | IxKTree -> IxTree
         | IxKPlain | IxKGroupOuter | IxKGroupMember | IxKSeq
         // IxKIrreps is dense BY DESIGN: every cell of the irreps space is
         // stored (extent = total_dim(spec), no compression); the block
         // structure is type identity, not a storage/iteration class.
         // IxKPgIrreps (the point-group member) is dense for exactly the same
         // reason -- extent = pg_total_dim(spec), every cell stored.
         | IxKIrreps | IxKPgIrreps
         | IxKErrorRaggedNoPrior | IxKErrorIrrepsBadSpec
         | IxKErrorPgIrrepsBadSpec | IxKErrorTreeBadShape -> IxDense)

/// G295: the PHYSICAL axis of RECORD r of a dense array whose records are
/// plain one-axis slots and compact groups (Symmetric / Antisymmetric /
/// Hermitian, rank k >= 2, which span k physical axes). `extents(A)` lowers to
/// one IRExtent per RECORD; a run-time read of the stored extents table
/// (`.extents[]` in the C++ lane, `Extents` in the interpreter) is by PHYSICAL
/// axis, so record r after a compact group reads axis r + (k - 1) per group
/// before it. Some p for such a layout, None for anything else (compound,
/// sparse, ragged, wreath, a record past the end): those keep the record
/// position, as before.
let recordPhysicalAxis (ixs: IRIndexType list) (r: int) : int option =
    let width (ix: IRIndexType) =
        match ix.Symmetry with
        | SymSymmetric | SymAntisymmetric | SymHermitian when ix.Rank >= 2 && ix.IxKind = IxKPlain -> Some ix.Rank
        | SymNone when ix.IxKind = IxKPlain && ix.Rank <= 1 -> Some 1
        | _ -> None
    if r < 0 || r >= ixs.Length then None
    else
        let before = ixs |> List.truncate r |> List.map width
        if before |> List.forall Option.isSome then Some (before |> List.sumBy Option.get)
        else None


// IR Declarations

type IRTypeDef =
    | IRTDAlias of name: string * ty: IRType
    // Struct where-constraints don't live on the type def: the checker
    // synthesizes IRConstraintCheck guards at every assignment site.
    | IRTDStruct of name: string * fields: (string * IRType) list
    | IRTDVariant of name: string * variants: (string * IRType option) list
    | IRTDIndexType of name: string * idx: IRIndexType
    | IRTDEnumIdx of name: string * idx: IRIndexType * values: EnumValue list
      // Named index type declaration, e.g. "type lat = Idx<180>"
      // Provides nominal identity: two arrays sharing module.lat
      // have the same index space.  Future: schemas can supply these
      // so that multiple files share the same nominal types.

/// Helpers for EnumValue lists. allInt/allString classify a values list;
/// underlyingElemType produces the corresponding ElemType for codegen
/// (used for both the `using <name> = ...;` alias and the reverse-lookup
/// comparison op).
module EnumValue =
    let allInt (vs: EnumValue list) =
        vs |> List.forall (function EVInt _ -> true | _ -> false)
    let allString (vs: EnumValue list) =
        vs |> List.forall (function EVString _ -> true | _ -> false)
    let underlyingElemType (vs: EnumValue list) : ElemType =
        if allString vs && not vs.IsEmpty then ETString
        else ETInt64  // empty or all-int both default to int64

/// Top-level binding
type IRBinding = {
    Id: IRId
    Name: string
    Type: IRType
    Value: IRExpr
    IsConst: bool
    IsMutable: bool
}

/// IR Module
/// Specification for a deferred provider data read, recovered at the read site
/// (`view |> alias.read`) and consumed at codegen to emit the provider's
/// reader. Keyed in IRModule.ProviderReads by the receiving binding's IRId. A
/// plain dense read leaves MaskName/MaskType = None; a load_compound read
/// carries both. Provider is the registry module name ("netcdf", "zarr") --
/// codegen dispatches the emitters through it.
type ProviderReadSpec = {
    Provider: string
    FilePath: string
    VarName: string
    VarType: IRArrayType
    MaskName: string option
    MaskType: IRArrayType option
    /// Sub-simplex window [lo, hi) for `alias.read_window(var, lo, hi)`
    /// over a packed variable; None for whole-variable reads. When set,
    /// VarType is the WINDOW type (leading packed extent = hi-lo).
    Window: (int64 * int64) option
    /// `alias.stream(var)`: not materialized at the binding -- consuming loop
    /// nests inline per-fiber reads at the S/T boundary. Only fiber-kernel
    /// method_for consumers are stream-eligible; other consumption is a
    /// loud codegen error steering to `.read` -- BL7004, raised wherever the
    /// binding would render as a value (CodeGenState, "STREAMED VALUES NEVER
    /// REACH C++"), never an undeclared name handed to g++.
    Streamed: bool
    /// The masked read's hidden RAW half (`alias.read_present` /
    /// `alias.present`, ProviderDesugar): the provider boundary rule
    /// (ProviderRegistry.MissingRule, BL8015) is NOT applied -- the masked
    /// read derives its presence mask from these cells instead. Never set by
    /// a spelling a program can write.
    AllowMissing: bool
}

/// Specification for a deferred provider data write (`alias.write("path", A)`),
/// keyed in IRModule.ProviderWrites by the write binding's IRId. The source
/// must be a named top-level array binding; codegen emits a flatten prologue
/// (nested -> `<cpp>_flat`, row-major) and then the provider's writer.
type ProviderWriteSpec = {
    Provider: string
    FilePath: string
    /// Variable name inside the store (the source binding's surface name).
    VarName: string
    /// The source array binding being written.
    SourceId: IRId
    SourceType: IRArrayType
    /// Dimension names for the store's metadata (named index types when
    /// known; synthesized dim<i> otherwise).
    DimNames: string list
}

/// Deferred array-fill constructor spec, keyed in RandomInits by the receiving
/// binding's IRId. `fill_random(mod)` records a FillModulus (rand() % mod, C
/// rand(), nondeterministic); `rand.<fam>(key, params..)` records a RandGen
/// (deterministic mt19937_64-based runtime, keyed by `key`). Both allocate the
/// binding's array type and fill its pool at codegen.
///
/// RandGen `pars` are the family's runtime Float64 scalar parameters in surface
/// order -- ordinary IRExprs evaluated ONCE at the binding's position (not per
/// draw), emitted as trailing `(double)` arguments after the key. Empty for
/// uniform/normal; one for exponential/poisson/bernoulli; two for gamma/beta.
///
/// `weights` is the array-valued parameter channel, `Some` only for
/// `categorical` (which has no scalar pars). It pairs the lowered rank-1
/// Float64 array expression with the STATIC extent the checker pinned: codegen
/// emits `pool_base(<expr>.data), (size_t)<len>` in the parameter position, so
/// the length travels with the pointer rather than being re-derived from the
/// expression's type at each consumer.
type RandomFillSpec =
    | FillModulus of IRExpr              // fill_random(mod)
    // rand.<kind>(key, pars..[, weights]); kind = uniform | normal | exponential
    // | gamma | poisson | bernoulli | beta | categorical
    // `address` is the `_at` families' (stream, offset) channel, `Some` only
    // for kinds ending in `_at`: two Int64 expressions evaluated once at the
    // binding, emitted right after the key.
    | RandGen of kind: string * key: IRExpr * pars: IRExpr list * weights: (IRExpr * int) option * address: (IRExpr * IRExpr) option

/// What a derived variable is of its source (Subst.DerivedVar).
type DerivedKind =
    /// the source's type with its element made real
    | RealCounterpart
    /// What `real` and `imag` give of each cell: a complex cell's component; a Float64 of an integer one.
    | ComplexPart
    /// What `arg` gives of each cell: an angle, a Float64 at every width and without the source's unit.
    | ComplexAngle
    /// the element of the array the source is
    | ElementOf
    /// The element of an array, or a scalar as it is: the cell a letter names (`T^0`) beside its rank-free `T`.
    | CellOf

/// The element a derived variable's cells have where the source's cells are `et` (the shape-keeping kinds).
let derivedElem (kind: DerivedKind) (et: ElemType) : ElemType =
    match kind, et with
    | ComplexAngle, _ -> ETFloat64
    | (RealCounterpart | ComplexPart), ETComplex64 -> ETFloat32
    | (RealCounterpart | ComplexPart), ETComplex128 -> ETFloat64
    | ComplexPart, (ETInt32 | ETInt64 | ETNat32 | ETNat64) -> ETFloat64
    | _ -> et

type IRModule = {
    Name: string
    Types: IRTypeDef list
    Functions: IRFuncDef list
    Bindings: IRBinding list
    /// Diagnostics: static function usage tracking (function name -> usage kind)
    /// "compile-time" | "runtime" | "both" | "unused"
    StaticFunctionUsage: Map<string, string>
    /// Deferred provider reads, keyed by the receiving binding's IRId.
    /// Populated during lowering, consumed at codegen for the provider reader.
    ProviderReads: Map<IRId, ProviderReadSpec>
    /// Deferred provider writes (`alias.write("path", A)`), keyed by the
    /// write binding's IRId; consumed at codegen for a flatten prologue + writer.
    ProviderWrites: Map<IRId, ProviderWriteSpec>
    /// Deferred random-fill array constructors, keyed by the receiving
    /// binding's IRId (`fill_random(mod)` or `rand.uniform/normal(key)`);
    /// consumed at codegen to emit allocate<> + a pool fill.
    RandomInits: Map<IRId, RandomFillSpec>
    /// Deferred compound-construction constructors (compound(dense, mask)),
    /// keyed by the receiving binding's IRId; consumed at codegen for P0
    /// index materialization + a dense->compact scatter. Value is (loweredDense, loweredMask).
    CompoundInits: Map<IRId, IRExpr * IRExpr>
    /// Deferred sparse-construction constructors (sparse(values, keys)),
    /// keyed by the receiving binding's IRId; consumed at codegen for index
    /// materialization + a straight pool copy (key order, no scatter). The
    /// keys source rides the binding TYPE's IRSparseKeys extent.
    SparseInits: Map<IRId, IRExpr>
    /// Block-level `let mut` bindings of ARRAY type, by binding IRId. IRLet
    /// erases the surface mutability flag, but a mut binding initialized from
    /// an existing array (`let mut a = Z`) must DEEP-COPY the storage --
    /// binding by value shares the data pointer, so mutation through `a`
    /// would silently corrupt `Z`. CodeGen/interpreter deep-copy at the
    /// binding site when the id is in this set.
    MutableArrayLets: Set<IRId>
    /// The binders declared `let mut` (module bindings and block / body lets
    /// of any type). `IsMutable` and MutableArrayLets say ASSIGNABLE, which a
    /// plain `let` is too; this is the declaration, read by the rule on who
    /// may write a captured binding (formalism 2.7; deep review D9).
    LetMutBinders: Set<IRId>
    /// EMISSION-ORDER PROXY for functions a compiler pass SYNTHESIZED from an
    /// existing one: `derived id -> origin id`. Codegen emits bindings and
    /// functions interleaved in IRId order (a lower id means "written earlier
    /// in the source"), which is load-bearing for every `computeMainLocalFuncIds`
    /// main-local function: those are `std::function` LOCALS inside `main()`
    /// with no forward declaration, so a use before definition is a hard C++
    /// error. A pass minting a copy with `builder.FreshId()` gets the LARGEST
    /// id and sorts after every call site it just rewrote -- exactly the
    /// failure mode that broke `ml-equiv`/`sgs`.
    ///
    /// Contract: the derived function is placed IMMEDIATELY AFTER its origin
    /// in `Functions`, and codegen keys order on the ORIGIN's id, so a copy
    /// is emitted at exactly its origin's program point -- no per-pass
    /// main-locality reasoning required. Empty for modules with no
    /// synthesized copies; populated by `shapeMonomorphizeModules`, which
    /// records a copy in the module that DEFINES its origin even when the call
    /// site that earned it lives in another module.
    /// (Also holds BINDING ids since round 4 wave 4: the sibling-fold pass keys a
    /// synthesized top-level binding on the original binding it precedes, as an
    /// emission-order key only -- a key is not necessarily in Functions.)
    DerivedFuncOrigins: Map<IRId, IRId>
    /// NAMES of top-level bindings removed because they only aliased a
    /// generic function (`let g = total`, IRMono.eliminateGenericAliases).
    /// Nothing executes them; the `--print` check reads them so that a
    /// selection naming one is refused as a FUNCTION, not as a name the
    /// program never bound. Empty until that pass runs.
    FunctionAliasNames: Set<string>
    /// The `let static` tuples, and arrays of tuples or text (a spec table, a tree's shape, a
    /// list of labels), that nothing reads when the program runs: only their own printed line
    /// needs them. A literal each, so a back end that cannot store one prints it as written
    /// (EmitLlvm.emitStaticTablePrint).
    StaticTables: Set<IRId>
}

/// IR Program
type IRProgram = {
    Modules: IRModule list
    /// The program's DECLARATION SPANS (name -> span, Lowering's table; gap
    /// G76): carried BY THE RECORD, so every `{ p with .. }` copy (module
    /// qualification, dead-polymorph elimination, the AD and elaborator
    /// passes) keeps it, and a consumer in ANOTHER execution flow (the
    /// interpreter differential) locates guards from the program it runs,
    /// never from another program's ambient table (`installDeclSpansOf`).
    DeclSpans: Map<string, Blade.Ast.Span>
}

/// Query: the fully-deduced IR type of a top-level binding by name, searched
/// across all modules of a lowered program. Shallow accessor intended for reuse
/// by the language server (hover / inline type) and the type-structure test
/// harness. Returns None if no binding with that name exists.
let bindingTypeByName (program: IRProgram) (name: string) : IRType option =
    program.Modules
    |> List.tryPick (fun m ->
        m.Bindings |> List.tryFind (fun b -> b.Name = name) |> Option.map _.Type)


// IR Construction Helpers

type IRBuilder() =
    let mutable nextId = 0
    let mutable nextInferId = 0
    
    member _.FreshId() =
        let id = nextId
        nextId <- nextId + 1
        id

    member _.CurrentId() = nextId
    /// The `__` names the program's AUTHOR wrote, in any module
    /// (Unfold.reservedNamesWritten over the program as parsed, set by
    /// TypeCheck.checkProgram). The compiler mints names under the same
    /// prefix, so a spelling alone never says whose a binding is (G409).
    member val WrittenReservedNames = System.Collections.Generic.HashSet<string>() with get
    /// The names of the lets a block or a function body binds, as the program
    /// wrote them (Lowering.lowerTypedBlock): IRLet keeps only the id. Read for
    /// messages; a binder a later pass renumbers has none.
    member val LetNames = System.Collections.Generic.Dictionary<IRId, string>() with get
    /// Is `name` a name the COMPILER minted: under the `__` prefix, and not
    /// written by the author? The test every rule that stands down on a
    /// compiler-made binding asks. A name both wrote answers false -- the
    /// binding is judged as the author's.
    member this.IsCompilerName(name: string) : bool =
        name.StartsWith "__" && not (this.WrittenReservedNames.Contains name)
    /// Raise the id floor so ids minted here can never collide with ids
    /// minted by an earlier builder (codegen builds a fresh IRBuilder and
    /// must not reuse typecheck/lowering-era ids -- a synthetic binding
    /// registered under a reused id hijacks the original variable's
    /// rendered name).
    member _.EnsureAtLeast(n: int) = if nextId < n then nextId <- n
    member _.Reset() = 
        nextId <- 0
        nextInferId <- 0
    member this.MkVar(ty) = IRVar (this.FreshId(), ty)
    
    member _.FreshInferType() = 
        let id = nextInferId
        nextInferId <- nextInferId + 1
        IRTInfer id
    
    member this.MkLet(value, bodyFn) =
        let id = this.FreshId()
        IRLet(id, value, bodyFn id)

/// Caller-supplied fields that distinguish a named source-level function
/// from an anonymous lambda when building an IRCallable. Everything else
/// (params, body, captures, commutativity, parallelism) is the same for
/// both and is passed positionally to `mkCallable`.
///
///   - NameOverride: Some name for a source function or a named let-bound
///     lambda; None synthesizes "__lambda_<id>" for a truly anonymous one.
///   - IdOverride: Some id when the callable's IRId was allocated up front
///     (a source function's FuncId, or a named lambda that must be bound in
///     scope before its body is lowered for self-reference); None allocates
///     a fresh id here.
///   - IsStatic / IsArityPoly / ArityParam: function-only metadata; the
///     anonymous-lambda default (`defaultLambdaOptions`) leaves them off.
type CallableOptions =
    { NameOverride : string option
      IdOverride   : IRId option
      IsStatic     : bool
      IsArityPoly  : bool
      ArityParam   : string option }

/// Options for an anonymous lambda: no name, fresh id, no function-only
/// metadata. The single construction point for every lambda-shaped callable
/// in Lowering.fs (real lambdas, operator sections, partial applications,
/// synthesized binop kernels).
let defaultLambdaOptions : CallableOptions =
    { NameOverride = None; IdOverride = None; IsStatic = false; IsArityPoly = false; ArityParam = None }

/// A fold kernel's CLAUSE licence to reorder (ledger G444): a `comm` clause
/// (or a deduced commutativity) AND a proof of associativity
/// (`FoldAssoc`). The one reading every fold admission shares beside its
/// builtin-operator test (CodeGenExprSupport.foldReorderLicensed and the
/// optimizer's licence checks).
let foldClauseLicensed (c: IRCallable) : bool =
    (c.IsCommutative || not (List.isEmpty c.CommGroups))
    && (match c.FoldAssoc with
        | FoldAssocProved _ -> true
        | FoldAssocUnjudged | FoldAssocNotProved _ -> false)
/// The single builder for an IRCallable -- the merged construction point for
/// source-level functions and lambdas. `opts` carries the fields that differ
/// between the two (name, id, static, arity-poly); captures, return type,
/// commutativity, and parallelism are caller-supplied per callable (omp/
/// cuda/mpi clauses from either a where-clause or a strategy list flow
/// through identically for both kinds).
let mkCallable
    (builder: IRBuilder)
    (opts: CallableOptions)
    (parms: IRParam list)
    (body: IRExpr)
    (retType: IRType)
    (captures: CaptureInfo list)
    (isCommutative: bool)
    (commGroups: int list list)
    (parallelism: (int * int) list)
    (isOmpParallel: bool)
    (isCudaKernel: bool)
    (cudaBlockSize: int)
    (isMpiParallel: bool)
    : IRCallable =
    let id = match opts.IdOverride with Some i -> i | None -> builder.FreshId()
    let name = match opts.NameOverride with Some n -> n | None -> $"__lambda_{id}"
    {
        Id = id
        Name = name
        // A source function's (an array instance's origin's) is grafted by
        // Lowering.lowerTypedFuncDecl, a lambda's by Lowering.lowerTypedLambda
        // (the binding it is bound to, else `lambda in <scope>`), an operator
        // function's by its construction site (anonymousCallableName). A
        // named callable prints as it is named; an anonymous one that no site
        // names prints as `lambda` -- never as its `__lambda_<id>`.
        SourceName = (match opts.NameOverride with Some n -> n | None -> "lambda")
        Params = parms
        RetType = retType
        Body = body
        IsStatic = opts.IsStatic
        IsCommutative = isCommutative
        CommGroups = commGroups
        // Declared antisymmetry is grafted on by the ONE construction site
        // that has it (Lowering.lowerTypedLambda, from the lambda's
        // where-clause); every other callable-building site is comm-only.
        AntisymGroups = []
        FoldAssoc = FoldAssocUnjudged
        Parallelism = parallelism
        IsOmpParallel = isOmpParallel
        IsCudaKernel = isCudaKernel
        CudaBlockSize = cudaBlockSize
        IsMpiParallel = isMpiParallel
        IsArityPoly = opts.IsArityPoly
        ArityParam = opts.ArityParam
        // Grafted by Lowering.lowerTypedFuncDecl (the one site with the
        // clause), like AntisymGroups below.
        IsRepro = false
        NativeBody = None
        Captures = captures
        // Like AntisymGroups: grafted on by the one construction site that has
        // it (Lowering.lowerTypedLambda, from the typechecked kernel's
        // summary); every other callable-building site carries none.
        SignParities = []
        // Grafted by Lowering.lowerTypedFuncDecl from the typed declaration;
        // unknown everywhere else (see the field's comment).
        Effects = Blade.Effects.unknown
        // Set by the one site that mints a hoist helper (see the field).
        HoistFrame = None
    }

/// Build a fresh IRCallable for an anonymous inline lambda: synthesized
/// "__lambda_<id>" name, fresh id, not static/arity-polymorphic. Thin
/// wrapper over `mkCallable` with `defaultLambdaOptions`.
let mkLambdaCallable
    (builder: IRBuilder)
    (parms: IRParam list)
    (body: IRExpr)
    (retType: IRType)
    (captures: CaptureInfo list)
    (isCommutative: bool)
    (commGroups: int list list)
    (parallelism: (int * int) list)
    (isOmpParallel: bool)
    (isCudaKernel: bool)
    (cudaBlockSize: int)
    (isMpiParallel: bool)
    : IRCallable =
    mkCallable builder defaultLambdaOptions parms body retType captures
               isCommutative commGroups parallelism isOmpParallel
               isCudaKernel cudaBlockSize isMpiParallel

/// A name the program did not write: a desugaring's binding (`__expr<n>` for
/// a bare top-level expression, `__mg_check<i>`, ...) or a synthesized
/// callable's emitted name. It never names anything a user sees.
let isSynthesizedName (n: string) : bool =
    System.String.IsNullOrEmpty n || n.StartsWith "__"

/// What a function the program did not NAME prints as (IRCallable.SourceName
/// -- a run-time panic's `at ...` frame in both lanes, `blade plan` subjects,
/// diagnostics): `what` -- `lambda`, or an operator function's own spelling
/// (`(/)`) -- followed by `in <scope>`, the name of the nearest enclosing
/// binding or function, when there is one the program wrote. A lambda bound
/// directly by a `let` is not anonymous: it prints as the binding's name.
let anonymousCallableName (scope: string option) (what: string) : string =
    match scope with
    | Some s when not (isSynthesizedName s) -> $"{what} in {s}"
    | _ -> what

/// Is this callable one the program did not NAME (the names above, exactly: a prefix
/// test would take the legal user name `lambda_guard`), or a kernel-invariant hoist's
/// helper? A runtime guard in it is located at its enclosing declaration; one in a named
/// callable at that name's own, and nowhere when it has none, a block-local function (G76).
let isAnonymousCallable (f: IRCallable) : bool =
    let n = f.SourceName
    f.HoistFrame.IsSome || System.String.IsNullOrEmpty n || n = "lambda" || n.StartsWith "(" || n.Contains " in "

/// An operator's function as the program spells it: the section `(/)`, or a
/// binary intrinsic's own name (`atan2`).
let operatorFunctionName (op: IRBinOp) : string =
    let section (tok: string) = $"({tok})"
    match op with
    | IRAdd -> section "+" | IRSub -> section "-" | IRMul -> section "*"
    | IRDiv -> section "/" | IRMod -> section "%" | IRCaret -> section "^"
    | IREq -> section "==" | IRNeq -> section "!=" | IRLt -> section "<"
    | IRLe -> section "<=" | IRGt -> section ">" | IRGe -> section ">="
    | IRAnd -> section "&&" | IROr -> section "||"
    | IRMath2 name -> name

/// A unary operator's function as the program spells it: `(-)`, `conj`,
/// `sqrt`, `Float32`.
let unaryFunctionName (op: IRUnaryOp) : string =
    match op with
    | IRNeg -> "(-)" | IRNot -> "(!)" | IRConj -> "conj"
    | IRReal -> "real" | IRImag -> "imag" | IRArg -> "arg"
    | IRMath name -> name
    | IRCast (et, _) -> castNameOf et
    | IRNanTest _ -> "a NaN test"
    | IRIsNan -> "isnan"

// The deduced WREATH TIE (docs/plan-orbit-index-types.md section 7 / section 9 step 4)
//
// section 1's motivating gap: `func(A, A)` with `A : SymIdx<2,n>` under
// `where comm` licenses `S_2 wr S_2` on the output's FOUR raw axes, with no
// prior way to say so. Juxtaposing `SymIdx<2,n>` x2 drops the tie (pool 36
// cells vs orbit count 21); widening to `SymIdx<4,n>` over-claims full S_4.
//
// The rule is APPEND A LEVEL: input class `L`, `k` repeated occurrences tied
// by a declared clause -> `L ++ [(k, s)]`, `s = '+'` for comm, `'-'` for
// anticomm. Depth-1 `SymIdx<r,n>` contributes `[(r,+)]`, `AntisymIdx<r,n>`
// contributes `[(r,-)]`, an already-wreath input contributes its own list --
// so depth 3 (`let P = f(A,A) in g(P,P)`, section 7.1) falls out of the same
// rule.


// Cross-procedural analysis context. All callable references in IR are
// IRVar(callable.Id, funcType); resolveCallable threads them back to
// the underlying IRCallable via the CallablesTable installed in the
// AsyncLocal context. Consumers (buildLoopNestCodeGen, validator's
// ApplyInfo check, mask-rewrite, exprAttrs IRApp arm) all share this
// resolution path.

type CallablesTable = Map<IRId, IRCallable>

type AnalysisContext = {
    Callables: CallablesTable
    Visited:   Set<IRId>
    /// Per-codegen-pass registry of transient synthetic callables, for
    /// transformations that need "callable with modified body" (e.g.
    /// applyFunctorWrappers' inline-wrap, IRIf guard wrap) without storing
    /// them in module.Functions. `resolveCallable` queries this registry
    /// alongside the module's CallablesTable. Mutable Dictionary for cheap
    /// in-place accumulation; a per-flow AsyncLocal field, so concurrent
    /// module compilations don't interfere.
    SyntheticCallables: System.Collections.Generic.Dictionary<IRId, IRCallable>
    /// The synthetic callables registered as the POST-SUM stages of a
    /// Reynolds kernel (registerReynoldsPost / splitReynoldsPost, R20).
    /// Reset with SyntheticCallables.
    ReynoldsPosts: System.Collections.Generic.HashSet<IRId>
}

let private analysisCtxStorage =
    System.Threading.AsyncLocal<AnalysisContext | null>()

let private emptyAnalysisCtx : AnalysisContext =
    { Callables = Map.empty
      Visited = Set.empty
      SyntheticCallables = System.Collections.Generic.Dictionary<IRId, IRCallable>()
      ReynoldsPosts = System.Collections.Generic.HashSet<IRId>() }

let internal currentAnalysisCtx () : AnalysisContext =
    match analysisCtxStorage.Value with
    | null -> emptyAnalysisCtx
    | v -> v

/// Install the callables table. Returns the previous context for
/// stack-style save/restore by the caller. The synthetic registry
/// is reset to a fresh empty Dictionary -- each module compilation
/// starts with no synthetic callables. Synthetic callables produced
/// during one module's codegen don't leak into another's.
let setCallablesContext (callables: CallablesTable) : AnalysisContext =
    let prev = currentAnalysisCtx ()
    analysisCtxStorage.Value <-
        { prev with
            Callables = callables
            SyntheticCallables = System.Collections.Generic.Dictionary<IRId, IRCallable>()
            ReynoldsPosts = System.Collections.Generic.HashSet<IRId>() }
    prev

/// Restore a previously-captured context.
let restoreAnalysisContext (ctx: AnalysisContext) : unit =
    analysisCtxStorage.Value <- ctx

/// Run `action`, and put back the context it found, whatever it installed. The table is a cell
/// of the flow and holds one program's functions under ids that every program starts anew, so
/// one that outlives its program answers for another's functions (gap G1383). Every entry point
/// that installs one ends it: the C++ generator with this, the LLVM lane, the interpreter and
/// the validator with a restore of their own.
let scopedAnalysisContext (action: unit -> 'T) : 'T =
    let found = currentAnalysisCtx ()
    try action () finally restoreAnalysisContext found

/// Run `action` with fId added to Visited, restoring on completion.
/// Used by the IRApp arm of exprAttrs to mark a function as being
/// walked, so mutual recursion short-circuits when the cycle closes.
let internal withVisited (fId: IRId) (action: unit -> 'T) : 'T =
    let prev = currentAnalysisCtx ()
    analysisCtxStorage.Value <- { prev with Visited = Set.add fId prev.Visited }
    try action()
    finally analysisCtxStorage.Value <- prev

/// Register a synthetic callable in the current AnalysisContext's
/// registry and return an IRVar reference to it. The caller must
/// supply a fresh IRId for the callable (typically via
/// IRBuilder.FreshId()) so it doesn't collide with module.Functions
/// ids or other synthetic ids. The returned IRVar can be consumed
/// like any other callable reference -- resolveCallable will find
/// the registered version via the SyntheticCallables registry.
let registerSyntheticCallable (callable: IRCallable) : IRExpr =
    let ctx = currentAnalysisCtx ()
    ctx.SyntheticCallables[callable.Id] <- callable
    let paramTypes = callable.Params |> List.map _.Type
    let funcType = mkFuncArrow paramTypes callable.RetType
    IRVar (callable.Id, funcType)

/// Resolve an expression at a "callable position" to the underlying
/// IRCallable: `IRVar(id, _)` resolving in the CallablesTable (module.
/// Functions + let-binding aliases) or the SyntheticCallables registry
/// (codegen-internal synthetics); anything else (or an unresolvable IRVar)
/// returns None.
let resolveCallable (expr: IRExpr) : IRCallable option =
    match expr with
    | IRVar (id, _) ->
        let ctx = currentAnalysisCtx ()
        match Map.tryFind id ctx.Callables with
        | Some c -> Some c
        | None ->
            // Fall through to synthetic registry. Dictionary lookup is
            // O(1); the registry is typically empty or single-digit
            // entries per module compilation.
            match ctx.SyntheticCallables.TryGetValue(id) with
            | true, c -> Some c
            | false, _ -> None
    | _ -> None

// Reynolds peel/resolve helpers
//
// The kernel slot of an ApplyInfo (and of functor-wrapper composition
// sites) may be either a bare callable reference (`IRVar(id, _)`) or
// that same reference wrapped in `IRReynolds(_, isAntisymmetric)`.
// Several passes need to look through the optional Reynolds wrapper to
// reach the underlying callable; these three helpers express the common
// pattern in one place rather than each site open-coding its own peel +
// resolveCallable dance.

/// Captures the flags carried by an `IRReynolds` wrapper. For
/// non-Reynolds kernels both flags are `false`. The invariant
/// `not HasReynolds => not IsAntisymmetric` is preserved by construction
/// in `peelReynolds` (the only constructor in normal use).
type ReynoldsDescriptor = {
    HasReynolds: bool
    IsAntisymmetric: bool
}

/// Peel an `IRReynolds` wrapper if present, returning the inner
/// expression and a descriptor of the wrapper's flags. For non-Reynolds
/// expressions the input is returned unchanged with a descriptor whose
/// flags are both `false`.
let peelReynolds (expr: IRExpr) : IRExpr * ReynoldsDescriptor =
    match expr with
    | IRReynolds (inner, isAnti) ->
        (inner, { HasReynolds = true; IsAntisymmetric = isAnti })
    | other ->
        (other, { HasReynolds = false; IsAntisymmetric = false })

/// Result of resolving a (possibly Reynolds-wrapped) kernel expression
/// to a callable through the CallablesTable + synthetic registry.
type ResolvedKernel = {
    Callable: IRCallable
    Reynolds: ReynoldsDescriptor
}

/// Peel any `IRReynolds` wrapper and resolve the inner expression to a
/// callable via `resolveCallable` (CallablesTable + synthetic registry).
/// Returns `None` if the inner doesn't resolve, regardless of whether a
/// Reynolds wrapper was present.
let resolveKernel (expr: IRExpr) : ResolvedKernel option =
    let (inner, desc) = peelReynolds expr
    resolveCallable inner
    |> Option.map (fun c -> { Callable = c; Reynolds = desc })

/// The captured array of a kernel whose axis has `extent` for its length, as the
/// read of that length (`v.extents[d]`): the source of a returned row's length no
/// operand carries (TypeCheckInferApply.nameOpenAxis; gap G670).
let capturedAxisCarrying (kernel: IRCallable) (extent: IRExpr) : IRExpr option =
    kernel.Captures |> List.tryPick (fun c ->
        match stripUnits c.Type with
        | ArrayElem at when at.IndexTypes |> List.forall (fun ix -> ix.Rank = 1 && ix.IxKind = IxKPlain) ->
            at.IndexTypes
            |> List.tryFindIndex (fun ix -> ix.Extent = extent)
            |> Option.map (fun d -> IRExtent (IRVar (c.Id, c.Type), d))
        | _ -> None)

/// Apply a transformation to the inner callable of a (possibly
/// Reynolds-wrapped) kernel expression. Preserves the Reynolds wrapper
/// (with its `isAntisymmetric` flag) if present. If the inner doesn't
/// resolve to a callable, returns the original expression unchanged.
let mapKernelInner (transform: IRCallable -> IRExpr) (expr: IRExpr) : IRExpr =
    let (inner, desc) = peelReynolds expr
    match resolveCallable inner with
    | Some c ->
        let transformed = transform c
        if desc.HasReynolds then IRReynolds (transformed, desc.IsAntisymmetric)
        else transformed
    | None -> expr

// Functor-wrapper composition (R20, review round 3)
//
// `f <$> c` applies f to each value c yields (formalism 10.1: f <$> c =
// c >>= pure . f), and `c1 @>> c2` applies c2's kernel to each value c1
// yields. Both emitters (genComputeBinding and the interpreter's
// materializeApply) compose such a stack into the map's KERNEL -- map fusion,
// one pass and no temporary: `f <$> (L <@> g)` is `L <@> (f . g)`.
//
// A REYNOLDS map yields the SYMMETRIZED value K(x) = sum over the
// permutations sigma of g(x_sigma) (formalism 5.3), so the stack applies to
// that sum: f(K(x)), never sum f(g(x_sigma)). Composing f into g's body put
// it INSIDE every term (a nonlinear f, an affine one, a Bool-valued one all
// computed something else -- `sq <$> reynolds map` printed sum sq(term)). The
// composed kernel therefore keeps its IRReynolds wrapper and g's parameters,
// and its body becomes the ENVELOPE
//     IRFunctorMap (IRVar post, term)
// where `term` is g's body (the per-permutation term the sum adds) and `post`
// a synthetic one-parameter callable whose parameter receives the sum and
// whose body is the stack applied to it, registered with
// registerReynoldsPost. Every renderer of a Reynolds sum
// (CodeGenLoopNest.genKernelExprWithReynolds, the interpreter's nest)
// splits the envelope with splitReynoldsPost, sums `term` and applies `post`
// once per cell, in the same single pass; any renderer that does not know
// the envelope meets an IRFunctorMap in value position, which every lane
// refuses (fail closed, never a per-term application).

/// Register `post` (a synthetic one-parameter callable) as the post-sum stage
/// of a Reynolds kernel envelope; returns its IRVar reference.
let registerReynoldsPost (post: IRCallable) : IRExpr =
    let ctx = currentAnalysisCtx ()
    ctx.ReynoldsPosts.Add post.Id |> ignore
    registerSyntheticCallable post

/// Split a Reynolds kernel body into (term, post stage). A body that is not
/// an envelope returns (body, None).
let splitReynoldsPost (body: IRExpr) : IRExpr * IRCallable option =
    match body with
    | IRFunctorMap ((IRVar (id, _) as p), term) when (currentAnalysisCtx ()).ReynoldsPosts.Contains id ->
        match resolveCallable p with
        | Some c when c.Params.Length = 1 -> (term, Some c)
        | _ -> (body, None)
    | _ -> (body, None)



// Canonical expression traversal -- ExprShape (audit section 3.2)
//
// THE one place that knows every IRExpr variant's immediate expression
// children. Every generic walker (mapIRExpr, collectVarRefsIR,
// collectTypesInExpr, exprAttrs) folds over this shape, so a new variant is
// added in exactly one place. Wildcard-free: a new variant fails to compile
// until declared here, an exhaustiveness guarantee a per-walker `| _ ->`
// fallback would silently destroy.
//
// Scope decisions (uniform across all walkers by construction): IRIndexType
// is OPAQUE to traversal (extent-marker expressions inside it are reached by
// dedicated extent paths, never generic traversal); boundary pads and range
// offsets ARE children (the BndPad expression in IRShift/IRAlign and
// IRRange's offset are real sub-expressions -- hand-maintained per-walker
// versions can disagree about this without the canonical shape).
//
// `rebuild` requires exactly the children it handed out (same count, same
// order); anything else is a hard failure, never a silent drop -- except the
// IRProdSum, IRSegments and IRSegmentsGrid rebuilds, which do not check the
// count (IRProdSum takes any list; the two segment forms ignore theirs).
//
// WHAT THE GENERIC TRAVERSAL VISITS, AND WHAT IT SKIPS (cleanup K10). Every
// walker built on ExprShape -- childrenOf, rebuildWith, mapIRExpr, iterIRExpr,
// existsIRExpr, visitTopDown, rewriteTopDown, collectVarRefsIR, exprAttrs --
// sees exactly this, so an analysis that needs anything in the SKIPS list must
// reach it itself; that list is where missed channels have been found.
//   VISITS every IRExpr a node holds by value, in field order: the operands,
//     lists, options and tuples of them; a BndPad pad (IRShift, IRAlign);
//     IRRange's offset; IROrbitClass's base extent; IRSparseKeys' runtime
//     keys; IRDisplayEmit's id; IRRandAt's weights; IRReleasePools' scope and
//     pools; IRUnseededSeed's base seed; an info record's Loop / Kernel /
//     Arrays (ApplyInfo), Arrays (MethodForInfo), Kernel (ObjectForInfo),
//     Composition / InputArrays (ComposeApplyInfo); a match's scrutinee, then
//     each case's guard (when present) and body.
//   SKIPS
//     * every TYPE, and so every extent a type carries: IRVar / IRParam /
//       IRApp / IRZero / IRUninit / IRUnseededSeed types, an info record's
//       ArrayTypes / SharedIndexTypes / KernelTDims / OutputType, the index
//       types of IRRange / IRVirtualReverse / IRUngroup / IRUngroupGrid /
//       IRUngroupRows (an extent is reached by the dedicated extent paths);
//     * CALLABLE BODIES: a kernel or callee is an IRVar naming a callable in
//       module.Functions, whose body is a separate root;
//     * the MODULE SIDE TABLES (CompoundInits, SparseInits, RandomInits,
//       ProviderReads, ProviderWrites), which are roots of their own;
//     * MATCH PATTERNS (they hold no expression) and the compile-time data of
//       IRSparseKeys SkStatic / SkDomain, IRSegments and IRSegmentsGrid.
// `blade test ir-traversal` (tests/IRTraversalTests.fs) checks the VISITS
// list against a reflection oracle over IRExpr's declaration.

/// Child-list mismatch in a rebuild -- always a walker bug, never recoverable.
let private badChildren (ctor: string) : 'a =
    Blade.Failure.internalError "IR traversal" $"ExprShape.rebuild: child list does not match {ctor}'s shape"

/// The buffer-name prefix by which the let-rec desugar (TypeCheckInfer) tells
/// Lowering that a recursive array's buffer needs NO zero fill: every cell is
/// provably written before it is read (formalism 7.5). Lowering then binds
/// the buffer to `IRUninit` instead of the checked zero former. Ordinary
/// buffers keep the `__rec_` prefix. Reserved: `__`-names are internal.
let recUninitBufferPrefix = "__recu_"

/// Total active pattern: an expression's immediate children, plus a function
/// rebuilding the same variant around replacement children.
let (|ExprShape|) (expr: IRExpr) : IRExpr list * (IRExpr list -> IRExpr) =
    match expr with
    // -- Leaves: no expression children ------------------------------------
    | IRLit _ | IRVar _ | IRParam _ | IRNth | IRZero _ | IRUninit _ | IROpaqueExtent
    | IRVirtualReverse _ | IRArity _ | IRBeginPoolScope _ ->
        [], (function [] -> expr | _ -> badChildren "leaf")
    // the unseeded-fold seed's base value is its one child (gap G74)
    | IRUnseededSeed (b, ty, r) -> [b], (function [b'] -> IRUnseededSeed (b', ty, r) | _ -> badChildren "IRUnseededSeed")
    // the guarded seed of an unseeded fold that may fold no cell (note 4)
    | IRNonEmptySeed s -> [s], (function [s'] -> IRNonEmptySeed s' | _ -> badChildren "IRNonEmptySeed")
    | IRRange (idxTys, offset) ->
        Option.toList offset,
        (function
         | [] when Option.isNone offset -> expr
         | [off'] when Option.isSome offset -> IRRange (idxTys, Some off')
         | _ -> badChildren "IRRange")

    // -- One child ----------------------------------------------------------
    | IRUnaryOp (op, e) -> [e], (function [e'] -> IRUnaryOp (op, e') | _ -> badChildren "IRUnaryOp")
    | IRTupleProj (e, i, flat) -> [e], (function [e'] -> IRTupleProj (e', i, flat) | _ -> badChildren "IRTupleProj")
    | IRTupleDecons e -> [e], (function [e'] -> IRTupleDecons e' | _ -> badChildren "IRTupleDecons")
    | IRFieldAccess (e, fld) -> [e], (function [e'] -> IRFieldAccess (e', fld) | _ -> badChildren "IRFieldAccess")
    | IRPure e -> [e], (function [e'] -> IRPure e' | _ -> badChildren "IRPure")
    | IRCompute e -> [e], (function [e'] -> IRCompute e' | _ -> badChildren "IRCompute")
    | IRReynolds (e, anti) -> [e], (function [e'] -> IRReynolds (e', anti) | _ -> badChildren "IRReynolds")
    | IRTranspose (e, d1, d2) -> [e], (function [e'] -> IRTranspose (e', d1, d2) | _ -> badChildren "IRTranspose")
    | IRSubset (e, d, lo, hi) -> [e; lo; hi], (function [e'; lo'; hi'] -> IRSubset (e', d, lo', hi') | _ -> badChildren "IRSubset")
    | IRDecompact (e, d) -> [e], (function [e'] -> IRDecompact (e', d) | _ -> badChildren "IRDecompact")
    | IREigh e -> [e], (function [e'] -> IREigh e' | _ -> badChildren "IREigh")
    | IRSolve (a, b) -> [a; b], (function [a'; b'] -> IRSolve (a', b') | _ -> badChildren "IRSolve")
    | IRLu a -> [a], (function [a'] -> IRLu a' | _ -> badChildren "IRLu")
    | IRLuSolve (l, p, b, t) -> [l; p; b], (function [l'; p'; b'] -> IRLuSolve (l', p', b', t) | _ -> badChildren "IRLuSolve")
    | IRHaloUnhash (w, o) -> [w], (function [w'] -> IRHaloUnhash (w', o) | _ -> badChildren "IRHaloUnhash")
    | IRArrayNegate e -> [e], (function [e'] -> IRArrayNegate e' | _ -> badChildren "IRArrayNegate")
    | IRArrayConjugate e -> [e], (function [e'] -> IRArrayConjugate e' | _ -> badChildren "IRArrayConjugate")
    | IRReverse (e, d) -> [e], (function [e'] -> IRReverse (e', d) | _ -> badChildren "IRReverse")
    | IRDiag e -> [e], (function [e'] -> IRDiag e' | _ -> badChildren "IRDiag")
    | IRRank e -> [e], (function [e'] -> IRRank e' | _ -> badChildren "IRRank")
    | IRExtent (e, d) -> [e], (function [e'] -> IRExtent (e', d) | _ -> badChildren "IRExtent")
    | IRRaggedLookup e -> [e], (function [e'] -> IRRaggedLookup e' | _ -> badChildren "IRRaggedLookup")
    | IRCompoundMask (e, axes) -> [e], (function [e'] -> IRCompoundMask (e', axes) | _ -> badChildren "IRCompoundMask")
    | IRCompoundProject (e, plen, axes) -> [e], (function [e'] -> IRCompoundProject (e', plen, axes) | _ -> badChildren "IRCompoundProject")
    | IRSparseKeys (SkRuntime (e, labels)) -> [e], (function [e'] -> IRSparseKeys (SkRuntime (e', labels)) | _ -> badChildren "IRSparseKeys")
    | IRSparseKeys (SkStatic _) -> [], (function [] -> expr | _ -> badChildren "IRSparseKeys")   // baked entries: no child exprs
    | IRSparseKeys (SkDomain _) -> [], (function [] -> expr | _ -> badChildren "IRSparseKeys")   // a plan: data, no child exprs
    // The level list is compile-time data, never an expression; the BASE extent
    // is an ordinary extent expression and is exposed as the one child, so
    // substitution / varref collection / folding reach it exactly as they reach
    // a plain Idx extent.
    | IROrbitClass (levels, n, baseTag) ->
        [n], (function [n'] -> IROrbitClass (levels, n', baseTag) | _ -> badChildren "IROrbitClass")
    | IRUnique e -> [e], (function [e'] -> IRUnique e' | _ -> badChildren "IRUnique")

    // -- Two children ---------------------------------------------------------
    | IRBinOp (mode, op, l, r, loc) -> [l; r], (function [l'; r'] -> IRBinOp (mode, op, l', r', loc) | _ -> badChildren "IRBinOp")
    | IRComplex (re, im) -> [re; im], (function [re'; im'] -> IRComplex (re', im') | _ -> badChildren "IRComplex")
    | IRTupleCons (h, t) -> [h; t], (function [h'; t'] -> IRTupleCons (h', t') | _ -> badChildren "IRTupleCons")
    | IRBind (c, k) -> [c; k], (function [c'; k'] -> IRBind (c', k') | _ -> badChildren "IRBind")
    | IRParallel (a, b, d) -> [a; b], (function [a'; b'] -> IRParallel (a', b', d) | _ -> badChildren "IRParallel")
    | IRFusion (a, b) -> [a; b], (function [a'; b'] -> IRFusion (a', b') | _ -> badChildren "IRFusion")
    | IRChoice (a, b) -> [a; b], (function [a'; b'] -> IRChoice (a', b') | _ -> badChildren "IRChoice")
    | IRFallback (a, b) -> [a; b], (function [a'; b'] -> IRFallback (a', b') | _ -> badChildren "IRFallback")
    | IRArrayProduct (a, b) -> [a; b], (function [a'; b'] -> IRArrayProduct (a', b') | _ -> badChildren "IRArrayProduct")
    | IRComposeObj (a, b) -> [a; b], (function [a'; b'] -> IRComposeObj (a', b') | _ -> badChildren "IRComposeObj")
    | IRComposeMeth (a, b) -> [a; b], (function [a'; b'] -> IRComposeMeth (a', b') | _ -> badChildren "IRComposeMeth")
    | IRCompose (a, b) -> [a; b], (function [a'; b'] -> IRCompose (a', b') | _ -> badChildren "IRCompose")
    | IRFunctorMap (fn, c) -> [fn; c], (function [fn'; c'] -> IRFunctorMap (fn', c') | _ -> badChildren "IRFunctorMap")
    | IRGuard (c, b) -> [c; b], (function [c'; b'] -> IRGuard (c', b') | _ -> badChildren "IRGuard")
    | IRReplicate (count, body) -> [count; body], (function [c'; b'] -> IRReplicate (c', b') | _ -> badChildren "IRReplicate")
    | IRMask (a, p) -> [a; p], (function [a'; p'] -> IRMask (a', p') | _ -> badChildren "IRMask")
    | IRFiltered (a, s, ty) -> [a; s], (function [a'; s'] -> IRFiltered (a', s', ty) | _ -> badChildren "IRFiltered")
    | IRIntersect (a, b) -> [a; b], (function [a'; b'] -> IRIntersect (a', b') | _ -> badChildren "IRIntersect")
    | IRUnion (a, b) -> [a; b], (function [a'; b'] -> IRUnion (a', b') | _ -> badChildren "IRUnion")
    | IRContains (a, v) -> [a; v], (function [a'; v'] -> IRContains (a', v') | _ -> badChildren "IRContains")
    // The id operand, when present, is a child like the payload: a walker that
    // skipped it would rewrite the payload and leave a stale id expression.
    | IRDisplayEmit (h, q, d, m, None) ->
        [d], (function [d'] -> IRDisplayEmit (h, q, d', m, None) | _ -> badChildren "IRDisplayEmit")
    | IRDisplayEmit (h, q, d, m, Some i) ->
        [d; i], (function [d'; i'] -> IRDisplayEmit (h, q, d', m, Some i') | _ -> badChildren "IRDisplayEmit")
    | IRDisplayJson (r, d, None) -> [d], (function [d'] -> IRDisplayJson (r, d', None) | _ -> badChildren "IRDisplayJson")
    | IRDisplayJson (r, d, Some m) -> [d; m], (function [d'; m'] -> IRDisplayJson (r, d', Some m') | _ -> badChildren "IRDisplayJson")
    | IRDisplayNum d -> [d], (function [d'] -> IRDisplayNum d' | _ -> badChildren "IRDisplayNum")
    | IRDisplayStr d -> [d], (function [d'] -> IRDisplayStr d' | _ -> badChildren "IRDisplayStr")
    | IRGroupBy (v, k) -> [v; k], (function [v'; k'] -> IRGroupBy (v', k') | _ -> badChildren "IRGroupBy")
    | IRGroupBucket gk -> [gk], (function [gk'] -> IRGroupBucket gk' | _ -> badChildren "IRGroupBucket")
    | IRSegments _ -> [], (fun _ -> expr)
    | IRSegmentsGrid _ -> [], (fun _ -> expr)
    | IRUngroupGrid (g, srcs, b) -> [g], (function [g'] -> IRUngroupGrid (g', srcs, b) | _ -> badChildren "IRUngroupGrid")
    | IRUngroup (g, src) -> [g], (function [g'] -> IRUngroup (g', src) | _ -> badChildren "IRUngroup")
    | IRUngroupRows (rows, offs, src) ->
        rows, (fun rows' -> if rows'.Length = rows.Length then IRUngroupRows (rows', offs, src) else badChildren "IRUngroupRows")
    | IRGroupSizes gk -> [gk], (function [gk'] -> IRGroupSizes gk' | _ -> badChildren "IRGroupSizes")
    | IRSort (a, k) -> [a; k], (function [a'; k'] -> IRSort (a', k') | _ -> badChildren "IRSort")
    | IRReduce (a, k, None) -> [a; k], (function [a'; k'] -> IRReduce (a', k', None) | _ -> badChildren "IRReduce")
    | IRReduce (a, k, Some i) -> [a; k; i], (function [a'; k'; i'] -> IRReduce (a', k', Some i') | _ -> badChildren "IRReduce")
    | IRReduceCompute (c, k, i) -> [c; k; i], (function [c'; k'; i'] -> IRReduceCompute (c', k', i') | _ -> badChildren "IRReduceCompute")
    | IRProdSum args -> args, (fun args' -> IRProdSum args')
    | IRPolyIndex (p, i) -> [p; i], (function [p'; i'] -> IRPolyIndex (p', i') | _ -> badChildren "IRPolyIndex")
    | IRPolyTail (p, drop) -> [p], (function [p'] -> IRPolyTail (p', drop) | _ -> badChildren "IRPolyTail")
    | IRAssignAt (t, v, loc) -> [t; v], (function [t'; v'] -> IRAssignAt (t', v', loc) | _ -> badChildren "IRAssign")
    | IRConstraintCheck (c, code, msg, sp) -> [c], (function [c'] -> IRConstraintCheck (c', code, msg, sp) | _ -> badChildren "IRConstraintCheck")
    | IRBreakIf c -> [c], (function [c'] -> IRBreakIf c' | _ -> badChildren "IRBreakIf")
    | IRReplayRow (t, r) -> [r], (function [r'] -> IRReplayRow (t, r') | _ -> badChildren "IRReplayRow")
    | IRCurry (arr, idx, r) -> [arr; idx], (function [arr'; idx'] -> IRCurry (arr', idx', r) | _ -> badChildren "IRCurry")
    | IRGram (l, r, same) -> [l; r], (function [l'; r'] -> IRGram (l', r', same) | _ -> badChildren "IRGram")
    | IRGramApply (l, r, x) -> [l; r; x], (function [l'; r'; x'] -> IRGramApply (l', r', x') | _ -> badChildren "IRGramApply")
    | IRMatmul (l, r) -> [l; r], (function [l'; r'] -> IRMatmul (l', r') | _ -> badChildren "IRMatmul")
    | IRReleasePools (scope, pools, call) ->
        scope :: pools, (function
            | scope' :: pools' when pools'.Length = pools.Length -> IRReleasePools (scope', pools', call)
            | _ -> badChildren "IRReleasePools")
    | IRLet (id, v, b) -> [v; b], (function [v'; b'] -> IRLet (id, v', b') | _ -> badChildren "IRLet")

    // -- Three children -------------------------------------------------------
    | IRIf (c, t, e) -> [c; t; e], (function [c'; t'; e'] -> IRIf (c', t', e') | _ -> badChildren "IRIf")
    | IRFma (a, b, c) -> [a; b; c], (function [a'; b'; c'] -> IRFma (a', b', c') | _ -> badChildren "IRFma")
    | IRRandAt (kind, args, weights) ->
        (args @ (weights |> Option.map fst |> Option.toList)),
        (fun cs ->
            match weights with
            | Some (_, n) -> IRRandAt (kind, List.take args.Length cs, Some (List.last cs, n))
            | None -> IRRandAt (kind, cs, None))
    | IRForRange (vid, lo, hi, body) -> [lo; hi; body], (function [lo'; hi'; b'] -> IRForRange (vid, lo', hi', b') | _ -> badChildren "IRForRange")
    | IRShift (arr, d, off, bnd) ->
        (match bnd with
         | BndPad p ->
             [arr; off; p],
             (function [arr'; off'; p'] -> IRShift (arr', d, off', BndPad p') | _ -> badChildren "IRShift")
         | BndShrink | BndPeriodic | BndReflect ->
             [arr; off],
             (function [arr'; off'] -> IRShift (arr', d, off', bnd) | _ -> badChildren "IRShift"))

    // -- Head + list ----------------------------------------------------------
    | IRIndex (arr, idxs, ident) ->
        arr :: idxs,
        (function
         | arr' :: idxs' when idxs'.Length = idxs.Length -> IRIndex (arr', idxs', ident)
         | _ -> badChildren "IRIndex")
    | IRAppAt (f, args, rt, loc) ->
        f :: args,
        (function
         | f' :: args' when args'.Length = args.Length -> IRAppAt (f', args', rt, loc)
         | _ -> badChildren "IRApp")

    // -- Lists ----------------------------------------------------------------
    | IRArrayLit (es, ty) -> es, (fun es' -> if es'.Length = es.Length then IRArrayLit (es', ty) else badChildren "IRArrayLit")
    | IRTuple es -> es, (fun es' -> if es'.Length = es.Length then IRTuple es' else badChildren "IRTuple")
    | IRSequence es -> es, (fun es' -> if es'.Length = es.Length then IRSequence es' else badChildren "IRSequence")
    | IRZip es -> es, (fun es' -> if es'.Length = es.Length then IRZip es' else badChildren "IRZip")
    | IRStack es -> es, (fun es' -> if es'.Length = es.Length then IRStack es' else badChildren "IRStack")
    | IRJoin (es, d) -> es, (fun es' -> if es'.Length = es.Length then IRJoin (es', d) else badChildren "IRJoin")
    | IRGroupKeys ks -> ks, (fun ks' -> if ks'.Length = ks.Length then IRGroupKeys ks' else badChildren "IRGroupKeys")
    | IRAlign (es, spec) ->
        (match spec.Boundary with
         | BndPad p ->
             es @ [p],
             (fun cs ->
                 if cs.Length <> es.Length + 1 then badChildren "IRAlign"
                 else
                     let es', rest = List.splitAt es.Length cs
                     IRAlign (es', { spec with Boundary = BndPad (List.exactlyOne rest) }))
         | BndShrink | BndPeriodic | BndReflect ->
             es, (fun es' -> if es'.Length = es.Length then IRAlign (es', spec) else badChildren "IRAlign"))
    | IRStructLit (tn, fields) ->
        List.map snd fields,
        (fun es' ->
            if es'.Length <> fields.Length then badChildren "IRStructLit"
            else IRStructLit (tn, List.map2 (fun (n, _) e' -> (n, e')) fields es'))

    // -- Match: flat child list is scrutinee, then per-case guard?/body ------
    | IRMatch (scrut, cases) ->
        let caseChildren = cases |> List.collect (fun c -> Option.toList c.Guard @ [c.Body])
        scrut :: caseChildren,
        (function
         | scrut' :: rest ->
             // Re-thread the flat list back through the (guard?, body) case
             // structure; leftovers or shortfalls are shape violations.
             // Accumulated reversed (cons, not `acc @ [x]`): this fold runs on
             // every IRMatch rebuild in every mapIRExpr pass.
             let casesRev, leftover =
                 cases |> List.fold (fun (acc, remaining) c ->
                     match c.Guard, remaining with
                     | Some _, g' :: b' :: tl -> ({ c with Guard = Some g'; Body = b' } :: acc, tl)
                     | None, b' :: tl -> ({ c with Body = b' } :: acc, tl)
                     | _ -> badChildren "IRMatch") ([], rest)
             if not (List.isEmpty leftover) then badChildren "IRMatch"
             else IRMatch (scrut', List.rev casesRev)
         | [] -> badChildren "IRMatch")

    // -- Info-record combinators ----------------------------------------------
    | IRMethodFor info ->
        info.Arrays,
        (fun arrs' ->
            if arrs'.Length = info.Arrays.Length then IRMethodFor { info with Arrays = arrs' }
            else badChildren "IRMethodFor")
    | IRObjectFor info ->
        [info.Kernel], (function [k'] -> IRObjectFor { info with Kernel = k' } | _ -> badChildren "IRObjectFor")
    | IRApplyCombinator info ->
        info.Loop :: info.Kernel :: info.Arrays,
        (function
         | l' :: k' :: arrs' when arrs'.Length = info.Arrays.Length ->
             IRApplyCombinator { info with Loop = l'; Kernel = k'; Arrays = arrs' }
         | _ -> badChildren "IRApplyCombinator")
    | IRComposeApply info ->
        info.Composition :: info.InputArrays,
        (function
         | c' :: arrs' when arrs'.Length = info.InputArrays.Length ->
             IRComposeApply { info with Composition = c'; InputArrays = arrs' }
         | _ -> badChildren "IRComposeApply")

/// Immediate expression children of a node, in canonical order.
let childrenOf (ExprShape (children, _)) : IRExpr list = children

/// Does `expr` or any expression under it satisfy `p`? PRE-order -- the node
/// first, then its children left to right -- stopping at the first hit: the
/// order of every hand-written `match e with <arm> -> true | _ -> childrenOf e
/// |> List.exists go` walker, whose special arms become `p`. A walker that
/// STOPS at a node with `false` (does not look under it) is not this shape.
let rec existsIRExpr (p: IRExpr -> bool) (expr: IRExpr) : bool =
    // TAILCALLS-OFF: grows with the depth of the IR expression; guarded by StackGuard (no span in IR: the driver reports the declaration).
    StackGuard.check "IR traversal" Blade.Ast.noSpan
    p expr || (childrenOf expr |> List.exists (existsIRExpr p))

/// Visit TOP-DOWN: `f` sees a node first, and its children are visited left
/// to right only when `f` answers true -- a collector that stops at the nodes
/// it takes (pre-order, like `existsIRExpr`).
let rec visitTopDown (f: IRExpr -> bool) (expr: IRExpr) : unit =
    // TAILCALLS-OFF: grows with the depth of the IR expression; guarded by StackGuard (no span in IR: the driver reports the declaration).
    StackGuard.check "IR traversal" Blade.Ast.noSpan
    if f expr then childrenOf expr |> List.iter (visitTopDown f)

/// Rewrite TOP-DOWN: where `f` answers ValueSome r the node becomes r and is
/// NOT looked under; elsewhere a leaf stays itself and any other node is
/// rebuilt around its children, rewritten left to right. `f` runs in
/// pre-order. The twin of the bottom-up `mapIRExpr` (below), for the
/// substitutions that must see a node before its children are changed.
let rec rewriteTopDown (f: IRExpr -> IRExpr voption) (expr: IRExpr) : IRExpr =
    // TAILCALLS-OFF: grows with the depth of the IR expression; guarded by StackGuard (no span in IR: the driver reports the declaration).
    StackGuard.check "IR traversal" Blade.Ast.noSpan
    match f expr with
    | ValueSome r -> r
    | ValueNone ->
        match expr with
        | ExprShape ([], _) -> expr
        | ExprShape (children, rebuild) -> rebuild (children |> List.map (rewriteTopDown f))

/// The value a wrapper stage hands back: a callable's return type, or for an
/// `@>>` stage's extracted kernel `IRCompose (k, f)` (f after k), f's.
// WALKER: spine -- follows an `@>>` IRCompose to its last stage; default resolveCallable w RetType = that stage's own return (None if unresolved), safe because callers (composeFunctorWrappers, CodeGenBinding.arrayOf, CodeGenBinding.zeroType) fall back to the kernel's type
let rec functorWrapperRetType (w: IRExpr) : IRType option =
    match w with
    | IRCompose (_, f) -> functorWrapperRetType f
    | _ -> resolveCallable w |> Option.map _.RetType

/// Is `t` the type of ONE CELL a stage may yield (G651): a number, a Bool, a
/// text, a tuple, a struct or sum value, under a unit or an index tag? An array
/// (a row per cell), a function and an open type answer false.
let rec isCellType (t: IRType) : bool =
    match t with
    | IRTScalar _ | IRTTuple _ | IRTNamed _ -> true
    | Tagged inner -> isCellType inner
    | _ -> false

/// isCellType of a type that is CLOSED: every member of a tuple is such a cell
/// too. A callable's declared return type may still hold the declaration's own
/// variables (a generic `swap(p) = (p[1], p[0])`) or an array member; the
/// consumers after type checking then keep the type the checker gave the stage.
let rec isClosedCellType (t: IRType) : bool =
    match t with
    | IRTScalar _ | IRTNamed _ -> true
    | IRTTuple ts -> ts |> List.forall isClosedCellType
    | Tagged inner -> isClosedCellType inner
    | _ -> false

/// Beta-reduce one wrapper over `body`: a one-parameter callable's body with
/// its parameter replaced by `body`; anything else (an unresolved reference,
/// an `IRCompose`) is applied as a call.
let betaReduceFunctorWrapper (wrapper: IRExpr) (body: IRExpr) : IRExpr =
    match resolveCallable wrapper with
    | Some c when c.Params.Length = 1 ->
        let paramId = c.Params[0].VarId
        // Every occurrence of the parameter, under ANY node (K10 finding F1: a
        // hand-written walker that stopped at a match, a fold, a sequence, ...
        // left the parameter unbound there -- BL9002 in the C++ lane).
        c.Body |> rewriteTopDown (function
            | IRVar (id, _) when id = paramId -> ValueSome body
            | _ -> ValueNone)
    | _ ->
        let retTy = functorWrapperRetType wrapper |> Option.defaultValue (IRTScalar ETFloat64)
        IRApp (wrapper, [body], retTy)

/// Compose a wrapper stack (innermost first) into a map's kernel and its
/// output type -- the ONE composition both lanes run (CodeGenBinding's and
/// the interpreter's applyFunctorWrappers). Each per-use-site composition is
/// a fresh synthetic callable (`freshId` mints its ids). Over a Reynolds
/// kernel of two or more parameters the stack becomes the post-sum stage of
/// an envelope (above); a unary Reynolds kernel is the kernel itself (one
/// permutation), so the stack composes into it as into any map.
let composeFunctorWrappers (freshId: unit -> IRId) (kernel: IRExpr) (outputType: IRType)
                           (wrappers: IRExpr list) : IRExpr * IRType =
    if List.isEmpty wrappers then (kernel, outputType)
    else
    let wrapBody (body: IRExpr) = wrappers |> List.fold (fun b w -> betaReduceFunctorWrapper w b) body
    let (_, desc) = peelReynolds kernel
    let composed =
        mapKernelInner (fun (c: IRCallable) ->
            if desc.HasReynolds && c.Params.Length >= 2 then
                let sumId = freshId ()
                let sumParam : IRParam = { Name = "__reynolds_sum"; Type = c.RetType; Index = 0; VarId = sumId; Stated = [] }
                let post =
                    { c with Id = freshId ()
                             Params = [ sumParam ]
                             Body = wrapBody (IRVar (sumId, c.RetType))
                             RetType = (List.last wrappers |> functorWrapperRetType |> Option.defaultValue c.RetType)
                             IsCommutative = false
                             CommGroups = []
                             AntisymGroups = [] }
                let postRef = registerReynoldsPost post
                registerSyntheticCallable { c with Id = freshId (); Body = IRFunctorMap (postRef, c.Body) }
            else
                registerSyntheticCallable { c with Id = freshId (); Body = wrapBody c.Body }) kernel
    // The cells are what the OUTERMOST stage returns (the wrappers are
    // innermost first). An array keeps its shape: a stage whose return type
    // is no cell's here (an open one) leaves the element type as typed.
    let cellTy = List.last wrappers |> functorWrapperRetType
    let outTy =
        match outputType, cellTy with
        | ArrayElem arr, Some t when isClosedCellType t -> mkArrayLike { arr with ElemType = t }
        | ArrayElem _, _ -> outputType
        | _, Some t -> t
        | _, None -> outputType
    (composed, outTy)

/// Does `e` subscript an array with two or more indices anywhere? The guard a
/// band fold's diagonal walk (Types.domainDiagonal) takes: along a diagonal a
/// rank-1 read `x(i)` / `x(j)` stays unit-stride, a matrix read `A(i, j)`
/// strides by a row, so a kernel that reads one keeps the row walk. Reads
/// inside a called function are not followed -- the walk is a cost choice,
/// never a correctness one.
let kernelSubscriptsRank2 (e: IRExpr) : bool =
    e |> existsIRExpr (fun n ->
        match n with
        | IRIndex (_, idxs, _) when idxs.Length >= 2 -> true
        | IRIndex (IRIndex _, _, _) -> true   // curried A(i)(j)
        | IRIndex (_, IRTuple (_ :: _ :: _) :: _, _) -> true   // a keyed read, stored row by row
        | _ -> false)

/// Rebuild a node around replacement children (same count/order as
/// childrenOf handed out).
let rebuildWith (expr: IRExpr) (children: IRExpr list) : IRExpr =
    let (ExprShape (_, rebuild)) = expr
    rebuild children

/// Expression-node count of a lowered program: every binding value plus every
/// function body, counted through `childrenOf`. Measurement support only
/// (docs/plan-compile-speed.md Stage 5 -- the "typeOf calls vs IR node count"
/// ratio), so it is called from the driver ONLY when PerfCounters are on and
/// costs nothing otherwise.
let countProgramNodes (program: IRProgram) : int64 =
    let rec count (e: IRExpr) : int64 =
        childrenOf e |> List.fold (fun acc c -> acc + count c) 1L
    program.Modules
    |> List.sumBy (fun m ->
        (m.Bindings |> List.sumBy (fun b -> count b.Value))
        + (m.Functions |> List.sumBy (fun f -> count f.Body)))

/// Pattern bindings: IRPatVar introduces an IRId visible in the case body
/// and (if present) the guard. Nested patterns (tuple, cons, variant
/// payload) accumulate all their child bindings.
let rec patternBoundIds (pat: IRPattern) : Set<IRId> =
    match pat with
    | IRPatWild | IRPatLit _ -> Set.empty
    | IRPatVar id -> Set.singleton id
    | IRPatTuple pats -> pats |> List.map patternBoundIds |> Set.unionMany
    | IRPatCons (h, t) -> Set.union (patternBoundIds h) (patternBoundIds t)
    | IRPatVariant (_, _, Some p, _) -> patternBoundIds p
    | IRPatVariant (_, _, None, _) -> Set.empty
    | IRPatStruct (_, flds) ->
        flds |> List.fold (fun acc (_, p) -> Set.union acc (patternBoundIds p)) Set.empty

/// The variants that introduce variable scopes, factored out for
/// binder-aware dispatchers (exprAttrs today; any future capture or escape
/// analysis). Returns the children NOT under a binder, plus one
/// (boundIds, scopedChildren) group per scope. Non-binding variants return
/// None and fall through to the generic ExprShape arm of whichever
/// dispatcher is asking -- so a new binding variant needs exactly one case
/// here to get correct scoping everywhere.
[<return: Struct>]
let (|BinderShape|_|) (expr: IRExpr) : (IRExpr list * (Set<IRId> * IRExpr list) list) voption =
    match expr with
    | IRLet (id, value, body) ->
        // `value` is deliberately OUTSIDE the scope: a reference to `id`
        // inside its own value is ill-formed IR, and leaving it unscoped
        // keeps such a bug visible as a free var at the outer level.
        ValueSome ([value], [(Set.singleton id, [body])])
    | IRForRange (vid, lo, hi, body) ->
        ValueSome ([lo; hi], [(Set.singleton vid, [body])])
    | IRMatch (scrut, cases) ->
        // Pattern bindings are visible in both the guard and the body.
        ValueSome ([scrut],
              cases |> List.map (fun c ->
                  (patternBoundIds c.Pattern, Option.toList c.Guard @ [c.Body])))
    | _ -> ValueNone

// Node classification predicates -- EXHAUSTIVE (no `| _ ->` arm)
//
// Each answers a question about ONE node's own behaviour (children are the
// caller's business, via ExprShape). A new IRExpr variant fails to compile
// here until someone decides its answer: the catch-all these replace
// silently answered for variants nobody had thought about.

/// May evaluating this node, by ITSELF, abort the program? (Children and
/// callees are the caller's to walk.) The IR twin of the MayFail arm of
/// TypeCheckSupport.effectsOfBody -- indexing (BL8006), reduction (BL8003),
/// solve/eigh/lu (BL8007), match (BL8002), constraint checks and guards
/// (BL8001), lgamma/digamma (BL8008) -- widened CONSERVATIVELY to every
/// array-level form whose emitter carries a runtime extent / bounds / domain
/// check, or whose check story nobody has audited: an array form answering
/// `true` only costs an optimization that needed it to be `false`.
/// Scalar arithmetic, literals, references, tuple/struct plumbing, and the
/// loop-object / combinator VALUES (building a loop object runs nothing)
/// answer `false`. Calls (IRApp) answer `false` here: the callee's summary
/// is the caller's to consult, since only the caller can resolve it.
let irNodeMayAbort (e: IRExpr) : bool =
    match e with
    // -- cannot abort on their own ------------------------------------------
    | IRLit _ | IRVar _ | IRParam _ | IRNth | IRZero _ | IRUnseededSeed _ | IRUninit _ | IROpaqueExtent
    | IRArity _ | IRRange _ | IRVirtualReverse _ -> false
    // the guarded seed evaluates its seed; the BL8003 is its fold's
    // (IRReduceCompute, a reduction, answers yes)
    | IRNonEmptySeed _ -> false
    // Integer `/` and `%` by zero abort (BL8013 in every lane, the arithmetic
    // contract of docs/formalism.md section 2.4). The node is judged without
    // its operand types, so a division / modulo answers yes unless its
    // divisor is a literal that cannot fault -- any float, or a nonzero
    // integer (MIN / -1 wraps) -- so the `x / 2.0` and `n / 2` idioms stay
    // fusible; a float one with a computed divisor only costs a fusion.
    | IRBinOp (_, (IRDiv | IRMod), _, IRLit (IRLitFloat _ | IRLitFloat32 _), _) -> false
    | IRBinOp (_, (IRDiv | IRMod), _, SizedIntLit n, _) -> n = 0L
    | IRBinOp (_, (IRDiv | IRMod), _, _, _) -> true
    // Integer `^` with a negative exponent aborts (BL8013). A literal
    // exponent that is a nonnegative integer or any float cannot, which
    // keeps the `x ^ 2` idiom fusible; anything else answers yes.
    | IRBinOp (_, IRCaret, _, (IRLit (IRLitFloat _ | IRLitFloat32 _)), _) -> false
    | IRBinOp (_, IRCaret, _, IRLit (IRLitInt n), _) -> n < 0L
    | IRBinOp (_, IRCaret, _, _, _) -> true
    // A cast to an integer type aborts on a NaN / out-of-range float
    // operand (BL8014). Judged without the operand type, like `/`.
    | IRUnaryOp (IRCast ((ETInt64 | ETInt32 | ETNat32 | ETNat64), _), _) -> true
    | IRBinOp _ | IRComplex _ | IRFma _ | IRRandAt _ -> false
    | IRUnaryOp (IRNanTest _, _) -> true
    | IRUnaryOp (IRMath ("lgamma" | "digamma"), _) -> true
    | IRUnaryOp _ -> false
    | IRTuple _ | IRTupleProj _ | IRTupleCons _ | IRTupleDecons _
    | IRFieldAccess _ | IRStructLit _ -> false
    | IRIf _ | IRLet _ | IRSequence _ -> false
    | IRAppAt _ -> false
    | IRMethodFor _ | IRObjectFor _ | IRBind _ | IRParallel _ | IRFusion _
    | IRComposeObj _ | IRComposeMeth _ | IRCompose _ | IRPure _ | IRReynolds _ -> false
    | IRRank _ | IRExtent _ -> false
    | IRRaggedLookup _ | IRCompoundMask _ | IRCompoundProject _ | IRSparseKeys _
    | IROrbitClass _ | IRSegments _ | IRSegmentsGrid _ -> false
    | IRDisplayEmit _ | IRDisplayJson _ | IRDisplayNum _ | IRDisplayStr _ -> false
    | IRAssignAt _ | IRForRange _ | IRBreakIf _ | IRReplayRow _ | IRBeginPoolScope _ | IRReleasePools _ -> false
    | IRArrayLit _ | IRArrayNegate _ | IRArrayConjugate _ | IRContains _ -> false
    // -- may abort (checked reads, folds, factorizations, refusals) ---------
    | IRIndex _ | IRCurry _ | IRPolyIndex _ | IRPolyTail _
    | IRHaloUnhash _ -> true
    | IRMatch _ | IRGuard _ | IRConstraintCheck _ -> true
    | IRReduce _ | IRReduceCompute _ | IRProdSum _ -> true
    | IRSolve _ | IREigh _ | IRLu _ | IRLuSolve _ -> true
    // -- array-level forms: runtime extent agreement / unaudited ------------
    | IRCompute _ | IRApplyCombinator _ | IRComposeApply _ -> true
    | IRZip _ | IRAlign _ | IRStack _ | IRJoin _ | IRSubset _ | IRShift _ | IRReverse _ | IRDiag _
    | IRTranspose _ | IRDecompact _ | IRGram _ | IRGramApply _ | IRMatmul _ -> true
    | IRMask _ | IRFiltered _ | IRIntersect _ | IRUnion _ | IRUnique _ | IRSort _ -> true
    | IRGroupBy _ | IRGroupKeys _ | IRGroupBucket _ | IRGroupSizes _
    | IRUngroup _ | IRUngroupGrid _ | IRUngroupRows _ -> true
    | IRChoice _ | IRFallback _ | IRArrayProduct _ | IRFunctorMap _ | IRReplicate _ -> true

/// THE SHARED SEED OF A FUSED FOLD (gap G277): `reduce(t1 <&!> t2, k, s)` has
/// ONE seed and k leaf accumulators, and the seed is evaluated ONCE, before the
/// legs, its value handed to every leaf (the interpreter's contract). A compiled
/// lane may still spell the seed once per accumulator when doing so cannot be
/// told apart from one evaluation: a literal, a name, a parameter, and unary /
/// binary scalar arithmetic over those (nothing writes, nothing draws, and a
/// failing operator fails at its first spelling exactly as at its only one).
/// Everything else -- a block, a call, a subscript, an `if`, a tuple -- is bound
/// once and the accumulators copy it. The two compiled lanes ask this one
/// predicate, so a pure atom emits as it always did in both.
// WALKER: whitelist -- admits literal/name/param and unary/binary scalar arithmetic over them; default false = "not repeatable", safe because CodeGenBinding.genReduceComputeFusedTree / EmitLlvm.emitReduceComputeBody then bind the seed once and copy it
let rec fusedSeedRepeatable (e: IRExpr) : bool =
    match e with
    | IRLit _ | IRVar _ | IRParam _ -> true
    | IRUnaryOp (_, x) -> fusedSeedRepeatable x
    | IRBinOp (_, _, a, b, _) -> fusedSeedRepeatable a && fusedSeedRepeatable b
    | _ -> false

/// THE SEED PACK OF A REDUCTION JOIN (gap G274): the per-leg seeds of the join
/// encoding (a tuple kernel beside a tuple seed), seen through the let chain
/// IRLift wraps around the pack when a leg seed is a block. None when the seed
/// is not a pack.
// WALKER: spine -- follows IRLift's let chain to the join's seed IRTuple; default None = "not a join pack", safe because CodeGenBinding.tryReduceJoinEncoding takes no join route (shared-fold core refuses a tuple kernel, BL7004) and CodeGenBinding.planReduceStreamedLeaf's staging needs a resolved 2-param kernel
let rec joinSeedsOf (e: IRExpr) : IRExpr list option =
    match e with
    | IRTuple ss -> Some ss
    | IRLet (_, _, b) -> joinSeedsOf b
    | _ -> None

/// A sparse map owns its key table: over its leading range the newly built
/// index is transferred to it, over a stored sparse value it takes a share
/// (share_sparse_index; the last holder frees the table).
/// Shared by freshness/escape proofs and the C++ registration of the producer.
let sparseMapOwnsIndex (info: ApplyInfo) : bool =
    let sparseSlot (ixs: IRIndexType list) = ixs |> List.exists (fun ix -> ix.IxKind = IxKSparse)
    match info.OutputType, info.Arrays with
    | ArrayElem at, IRRange ([ix], _) :: _ -> sparseSlot at.IndexTypes && ix.IxKind = IxKSparse
    | ArrayElem at, (head :: _) when not head.IsIRRange ->
        sparseSlot at.IndexTypes && (match info.ArrayTypes with h :: _ -> sparseSlot h.IndexTypes | [] -> false)
    | _ -> false

/// Does this value OWN a freshly allocated pool that nothing else can reach?
/// THE one definition, shared by codegen's escape analysis
/// (CodeGenLoopNest.isFreshPoolForm) and the optimizer's pool-reuse planner
/// (Optimize.planPoolReuse) -- pool-reuse soundness depends on the two
/// agreeing, and they used to be hand copies. `appFresh` answers for a CALL:
/// codegen consults its fresh-return facts, the planner (which cannot see
/// what a callee hands back) says no.
///
/// Deliberately NOT fresh, against a naive reading of "fresh-pool producer":
///   * IRChoice / IRFallback / IRGuard / IRSequence -- uncomputed forms. The C++ lane
///     computes one into a pool of its own under a table of its own and says so itself
///     (CodeGenExprSupport.forcedChoiceOwnsItsPool); the planner has no use for them.
///   * IRComposeMeth / IRReplicate -- not worth proving.
///   * IRParallel / IRFusion / IRFunctorMap / IRZip -- deferred forms whose
///     forcing shape depends on whether the leaf is a computation or a concrete
///     array; not worth proving.
///   * every view/projection form (IRVar, IRIndex, IRCurry, IRShift,
///     IRReverse, IRDiag, IRAlign, IRTuple, IRTupleProj, IRFieldAccess,
///     IRIf, IRMatch, IRApp on a callee `appFresh` rejects).
/// Exhaustive on purpose: "not fresh" is the safe answer for escape
/// propagation (a wrong fresh frees too early; a wrong not-fresh only leaks),
/// but a new variant must still be CLASSIFIED, not defaulted.
let rec isFreshPoolFormWith (appFresh: IRExpr -> bool) (e: IRExpr) : bool =
    match e with
    | IRCompute inner -> isFreshPoolFormWith appFresh inner
    | IRApplyCombinator info ->
        match info.OutputType with
        | ArrayElem at when at.IndexTypes |> List.exists (fun ix -> ix.IxKind = IxKSparse) ->
            sparseMapOwnsIndex info
        | _ -> true
    // A composed sparse map may still borrow an input index. Without a
    // producer certificate, keep propagation through the composition.
    | IRComposeApply info ->
        match info.OutputType with
        | ArrayElem at -> not (at.IndexTypes |> List.exists (fun ix -> ix.IxKind = IxKSparse))
        | _ -> true
    | IRArrayLit _ -> true
    // An unfilled fresh pool, registered for freeing exactly like a
    // materialized map (MatPool in the C++ lane, a tracked allocPool in LLVM).
    | IRUninit _ -> true
    // (A mask over a COMPOUND, `Compound<bool, R>`, holds a share of its source's index.)
    | IRFiltered _ -> true
    | IRMask _ | IRSort _ | IRUnique _ | IRIntersect _ | IRUnion _ -> true
    | IRTranspose _ | IRDecompact _ | IRStack _ | IRJoin _ | IRSubset _ | IRGram _ | IRGramApply _ | IRMatmul _ -> true
    // eigh / lu: BOTH pools each produces are fresh (`allocate<>` under derived
    // names) with their own extents tables; lu_solve / solve: x is a fresh pool
    // (b's values are COPIED in, not aliased). None borrows an operand.
    | IREigh _ | IRLu _ | IRLuSolve _ | IRSolve _ -> true
    | IRArrayNegate _ | IRArrayConjugate _ -> true
    | IRReduce _ | IRReduceCompute _ | IRProdSum _ -> true
    | IRAppAt (f, _, _, _) -> appFresh f
    // -- not fresh (see above) ----------------------------------------------
    | IRChoice _ | IRFallback _ | IRGuard _ | IRComposeMeth _ -> false
    | IRSequence _ | IRReplicate _ -> false
    | IRParallel _ | IRFusion _ | IRFunctorMap _ | IRZip _ -> false
    | IRVar _ | IRIndex _ | IRCurry _ | IRShift _ | IRReverse _
    | IRDiag _ | IRAlign _ | IRTuple _ | IRTupleProj _ | IRFieldAccess _ | IRIf _ | IRMatch _ -> false
    | IRLit _ | IRParam _ | IRNth | IRZero _ | IRUnseededSeed _ | IRNonEmptySeed _ | IROpaqueExtent | IRArity _ | IRRange _
    | IRVirtualReverse _ | IRBinOp _ | IRUnaryOp _ | IRComplex _ | IRFma _ | IRRandAt _
    | IRTupleCons _ | IRTupleDecons _ | IRStructLit _ | IRLet _
    | IRMethodFor _ | IRObjectFor _ | IRBind _ | IRComposeObj _ | IRCompose _ | IRPure _
    | IRReynolds _ | IRArrayProduct _ | IRContains _
    | IRDisplayEmit _ | IRDisplayJson _ | IRDisplayNum _ | IRDisplayStr _
    | IRGroupBy _ | IRGroupKeys _ | IRGroupBucket _ | IRSegments _ | IRSegmentsGrid _
    | IRUngroupGrid _ | IRUngroupRows _ | IRUngroup _ | IRGroupSizes _
    | IRPolyIndex _ | IRPolyTail _ | IRHaloUnhash _ | IRRank _ | IRExtent _
    | IRRaggedLookup _ | IRCompoundMask _ | IRCompoundProject _ | IRSparseKeys _ | IROrbitClass _
    | IRAssignAt _ | IRForRange _ | IRConstraintCheck _ | IRBreakIf _ | IRReplayRow _ | IRBeginPoolScope _ | IRReleasePools _ -> false

/// `e` with every NaN test in it seen through: what an audit reads that knows the
/// tests move with the code and asks about everything else.
let rec withoutNanTests (e: IRExpr) : IRExpr =
    StackGuard.check "seeing through NaN tests" Blade.Ast.noSpan
    match e with
    | NanTested (_, x) -> withoutNanTests x
    | ExprShape ([], _) -> e
    | ExprShape (children, rebuild) -> rebuild (children |> List.map withoutNanTests)

/// What `NanDecides` says of a sort's key.
let nanSortKey = "a sort key"


// Expression Mapping (bottom-up rewriter)

/// Apply f to every sub-expression bottom-up, then to the root.
/// f should return the expression unchanged for cases it doesn't handle.
/// Generic recursion is a fold over ExprShape -- variant-specific structure
/// lives entirely in the shape enumeration above.
let rec mapIRExpr (f: IRExpr -> IRExpr) (expr: IRExpr) : IRExpr =
    // TAILCALLS-OFF: grows with the depth of the IR expression; guarded by StackGuard (no span in IR: the driver reports the declaration).
    StackGuard.check "IR traversal" Blade.Ast.noSpan
    let mapped =
        match expr with
        | ExprShape ([], _) -> expr
        | ExprShape (children, rebuild) -> rebuild (children |> List.map (mapIRExpr f))
    f mapped

/// Visit every sub-expression, in EXACTLY the order `mapIRExpr` applies its
/// callback -- children left-to-right, then the node itself (post-order) --
/// without rebuilding a single node. The visitor twin of `mapIRExpr`: any
/// site that only wanted the traversal (and threw the rebuilt tree away with
/// `|> ignore`) uses this instead, so a whole IR copy is not allocated per
/// analysis pass. The post-order contract is load-bearing: accumulators that
/// prepend, or dictionaries where a later write wins, depend on it.
let rec iterIRExpr (f: IRExpr -> unit) (expr: IRExpr) : unit =
    // TAILCALLS-OFF: grows with the depth of the IR expression; guarded by StackGuard (no span in IR: the driver reports the declaration).
    StackGuard.check "IR traversal" Blade.Ast.noSpan
    (match expr with
     | ExprShape ([], _) -> ()
     | ExprShape (children, _) -> children |> List.iter (iterIRExpr f))
    f expr

/// PRINT REPLAY (rec-print-replay v1, round 4 wave 4 B1). The module binding
/// `__replay_<x>` the typechecker adds beside a module-level `let rec x`
/// holds x's ring sweep with one IRReplayRow per completed row. Only the C++
/// lane runs it (CodeGenBinding's replay arm: once at its slot, filling x's
/// snapshots, once at x's print); the interpreter and the LLVM lane SKIP the
/// binding and keep x's full buffer, so they run exactly the program as
/// written. Structural: a binding whose value holds an IRReplayRow.
let recReplayBindingPrefix = "__replay_"
/// The row marker let the typechecker places in the sweep (`__replay_row_<x>`).
let recReplayRowPrefix = "__replay_row_"
let containsReplayRow (expr: IRExpr) : bool =
    let mutable found = false
    iterIRExpr (function IRReplayRow _ -> found <- true | _ -> ()) expr
    found
let isRecReplayBinding (b: IRBinding) : bool =
    b.Name.StartsWith recReplayBindingPrefix && containsReplayRow b.Value

/// Collect every variable id referenced (IRVar) anywhere in an expression.
/// The one var-ref collector (audit section 3.2): capture computation and
/// match-case usage checks in CodeGen call this rather than keeping their
/// own duplicate. Recursion is the ExprShape fold, so no variant's subtree
/// can be silently skipped by a stray `| _ -> Set.empty` catchall.
///
/// Scoping contract: only IRForRange subtracts its binder -- its loop var is
/// synthesized and callers never mean it. IRLet ids and match-pattern ids
/// stay IN the result because the call sites subtract or query specific ids
/// themselves. For real free/bound analysis use exprAttrs, which scopes all
/// binders via BinderShape.
let rec collectVarRefsIR (expr: IRExpr) : Set<IRId> =
    match expr with
    | IRVar (id, _) -> Set.singleton id
    | IRForRange (vid, lo, hi, body) ->
        Set.unionMany [collectVarRefsIR lo; collectVarRefsIR hi; Set.remove vid (collectVarRefsIR body)]
    | ExprShape (children, _) ->
        children |> List.map collectVarRefsIR |> Set.unionMany

// HM Type Substitution
//
// Substitutes IRTInfer occurrences with concrete types throughout types and
// expressions. Pure structural substitution -- no rewrites, no expansion.
// This is the substrate shared between HM monomorphization and (eventually,
// in the unified architecture) Poly's type-substitution step.

/// Substitute IRTInfer occurrences in a type, recursing into compound types.
/// Bindings is a map from type-var ID to concrete type. Type vars not in
/// the map are left as IRTInfer.
let rec substTypeInIRType (bindings: Map<int, IRType>) (ty: IRType) : IRType =
    match ty with
    | IRTInfer n when bindings.ContainsKey n -> bindings[n]
    | IRTTuple ts -> IRTTuple (ts |> List.map (substTypeInIRType bindings))
    | IRTComputation t -> IRTComputation (substTypeInIRType bindings t)
    | IRTPoly (base', var) -> IRTPoly (substTypeInIRType bindings base', var)
    | IRTUnitAnnotated (inner, units) -> unitAnnotate (substTypeInIRType bindings inner) units
    | IRTIdxTagged (inner, idxRef) -> IRTIdxTagged (substTypeInIRType bindings inner, idxRef)
    | IRTDist (order, elem, axes) -> IRTDist (order, substTypeInIRType bindings elem, axes)
    | IRTArrow (slots, result, identity) ->
        let substSlot = function
            | SIdx idx -> SIdx idx
            | SIdxVirt idx -> SIdxVirt idx   // IRIndexType has no IRType members; opaque
            | SVal ty -> SVal (substTypeInIRType bindings ty)
        let settled = IRTArrow (slots |> List.map substSlot, substTypeInIRType bindings result, identity)
        if result.IsIRTArrow then settled else flattenArrayArrow settled
    | _ -> ty

/// Substitute IRVar references throughout an expression tree: each
/// IRVar(id, _) with an entry in `mapping` is replaced by the mapped
/// expression. Used when importing a called function's probes into a
/// caller's analysis, resolving the probe's formal-parameter references to
/// the actual argument expressions at the call site. Walks bottom-up via
/// mapIRExpr; only IRVar nodes in `mapping` are affected.
let substituteIRVars (mapping: Map<IRId, IRExpr>) (expr: IRExpr) : IRExpr =
    mapIRExpr (fun e ->
        match e with
        | IRVar (id, _) when Map.containsKey id mapping -> Map.find id mapping
        | _ -> e) expr

/// Substitute types at one node's own type-bearing positions (IRVar.ty,
/// IRApp.retType, etc.). The types in the extents a node carries are reached
/// by the walk that applies this one (IRMono.substTypes).
let substTypesAtNode (bindings: Map<int, IRType>) (e: IRExpr) : IRExpr =
    let st = substTypeInIRType bindings
    match e with
    | IRVar (id, ty) -> IRVar (id, st ty)
    | IRParam (n, i, ty) -> IRParam (n, i, st ty)
    | IRZero ty -> IRZero (st ty)
    | IRUnseededSeed (b, ty, r) -> IRUnseededSeed (b, st ty, r)
    | IRUninit ty -> IRUninit (st ty)
    | IRFiltered (a, s, ty) -> IRFiltered (a, s, st ty)
    | IRAppAt (fn, args, retType, loc) -> IRAppAt (fn, args, st retType, loc)
    | IRArrayLit (elems, aty) ->
        IRArrayLit (elems, flattenArrayCells { aty with ElemType = st aty.ElemType })
    | IRMethodFor info ->
        IRMethodFor { info with
                        ArrayTypes = info.ArrayTypes
                                     |> List.map (fun aty -> { aty with ElemType = st aty.ElemType }) }
    | IRApplyCombinator info ->
        // ArrayTypes (ElemType may be a type variable referencing the
        // surrounding function's T) and OutputType (the deduced
        // result-array type, often sharing that T) must be substituted
        // in lockstep with the rest of the tree; skipping them leaves
        // stale IRTInfer in spec bodies, which the IR validator flags.
        IRApplyCombinator { info with
                              ArrayTypes = info.ArrayTypes
                                           |> List.map (fun aty ->
                                                { aty with ElemType = st aty.ElemType })
                              OutputType = st info.OutputType }
    | IRComposeApply info ->
        // ComposeApplyInfo carries only OutputType as a type-bearing
        // field. The composition's leaves (IRObjectFor entries with
        // their own kernels) carry their own type metadata that the
        // generic walk reaches via the Composition / InputArrays
        // descent.
        IRComposeApply { info with OutputType = st info.OutputType }
    | _ -> e

/// `substTypesAtNode` over an expression tree (extents are left alone).
let substTypeInIRExpr (bindings: Map<int, IRType>) (expr: IRExpr) : IRExpr =
    mapIRExpr (substTypesAtNode bindings) expr

/// Types carried directly on a node -- no reconstruction, no environment.
/// The shared first tier of the canonical typing (audit section 2.2): the first
/// arm of typeOf, and the base case every arm of exprTypeIfKnown bottoms out in.
[<return: Struct>]
let (|CarriedType|_|) (expr: IRExpr) : IRType voption =
    match expr with
    | IRVar (_, ty) -> ValueSome ty
    | IRParam (_, _, ty) -> ValueSome ty
    | IRApp (_, _, retType) -> ValueSome retType
    | IRArrayLit (_, aty) -> ValueSome (mkArrayLike aty)
    | IRStructLit (typeName, _) -> ValueSome (IRTNamed typeName)
    | IRApplyCombinator info -> ValueSome info.OutputType
    | IRComposeApply info -> ValueSome info.OutputType
    | IRLit (IRLitInt _) -> ValueSome (IRTScalar ETInt64)
    | IRLit (IRLitFloat _) -> ValueSome (IRTScalar ETFloat64)
    | IRLit (IRLitFloat32 _) -> ValueSome (IRTScalar ETFloat32)
    | IRLit (IRLitBool _) -> ValueSome (IRTScalar ETBool)
    | IRLit (IRLitString _) -> ValueSome (IRTScalar ETString)
    | IRLit IRLitUnit -> ValueSome IRTUnit
    | IRZero ty -> ValueSome ty
    | IRUnseededSeed (_, ty, _) -> ValueSome ty
    | IRUninit ty -> ValueSome ty
    | IRFiltered (_, _, ty) -> ValueSome ty
    | _ -> ValueNone

/// Map from struct name to its fields, used by typeOf for IRFieldAccess
/// resolution. Built at liftInlineFormsModule entry, used throughout the
/// same lift-pass invocation.
///
/// Thread-safety: the test runner compiles tests in parallel
/// (`Array.Parallel.mapi`); a plain module-level mutable Dictionary would
/// let one test's `setStructFieldsCache` wipe another's cache state,
/// causing intermittent `IRTUnit` results (see the `Struct Array With
/// Array Field` regression). `AsyncLocal<T>` with a fresh Dictionary per
/// set call gives each task its own instance.
let private structFieldsCacheStorage =
    System.Threading.AsyncLocal<System.Collections.Generic.Dictionary<string, (string * IRType) list> | null>()

let private getStructFieldsCache () : System.Collections.Generic.Dictionary<string, (string * IRType) list> =
    match structFieldsCacheStorage.Value with
    | null ->
        let fresh = System.Collections.Generic.Dictionary<string, (string * IRType) list>()
        structFieldsCacheStorage.Value <- fresh
        fresh
    | v -> v

// typeOf memoization (docs/plan-compile-speed.md Stage 5)
//
// WHY: `typeOf` reconstructs a node's type from its children, so one call on
// the root of a deep un-let-bound expression costs O(depth) -- and every pass
// that asks each node in turn therefore pays O(n^2). Measured on the Stage 5
// chain probes (one expression, n `x * k` terms): typeOf calls come out at
// EXACTLY 2n^2 (n=200 -> 80,398 calls over 800 IR nodes = 100x the node
// count; n=2000 -> 8,003,998 over 8,000 nodes = 1000x). Real programs sit at
// 1.3-1.9x (lsdft, 01_weather_stations), so this is purely a cliff-remover.
//
// SOUNDNESS: every `typeOf` arm is a pure function of the node's structure
// with ONE exception -- `IRFieldAccess` consults `tryLookupFieldType`, i.e.
// the struct-fields cache, which is (re)populated per module at
// liftInlineFormsModule entry and again at codegen entry. A result computed
// before a population would otherwise be served after it. So the memo is
// dropped whenever that cache is set (below): entries can only outlive a
// generation in which nothing changed. Everything else typeOf touches
// (promoteElemType, mkArrayLike, flattenTupleLeaves, classifyCompound...,
// orbitBaseExtent) is pure, and IRExpr values are immutable -- a rebuilt node
// is a NEW reference and therefore a new key.
//
// Keyed by REFERENCE (ConditionalWeakTable), so there is no structural
// hashing cost and no lifetime extension: entries die with their nodes.
let mutable private typeOfMemo =
    System.Runtime.CompilerServices.ConditionalWeakTable<IRExpr, IRType>()

/// Drop every memoized `typeOf` result. See the note above: this is what keeps
/// the memo honest across struct-fields-cache generations.
let private invalidateTypeOfMemo () =
    typeOfMemo <- System.Runtime.CompilerServices.ConditionalWeakTable<IRExpr, IRType>()

/// The key a sum type's payloads stand under in the struct-fields cache: no
/// struct's name, so a field lookup never meets them.
let private payloadsKey (sumType: string) = sumType + "|payloads"

let setStructFieldsCache (types: IRTypeDef list) =
    // Create a fresh Dictionary for this async context -- do not reuse and
    // .Clear() a shared instance, since other tasks may hold the same
    // reference from earlier in the parallel test run.
    let cache = System.Collections.Generic.Dictionary<string, (string * IRType) list>()
    for td in types do
        match td with
        | IRTDStruct (name, fields) -> cache[name] <- fields
        | IRTDVariant (name, variants) ->
            cache[payloadsKey name] <- variants |> List.choose (fun (ctor, payload) -> payload |> Option.map (fun ty -> (ctor, ty)))
        | _ -> ()
    structFieldsCacheStorage.Value <- cache
    // A new struct-fields generation invalidates every reconstruction that
    // could have consulted the old one (typeOf's IRFieldAccess arm).
    invalidateTypeOfMemo ()

// Declaration spans, by top-level name.
//
// The IR carries NO source positions -- deliberately: it is the phase where
// surface syntax has been discharged. That is fine until a back-end phase has
// to REFUSE something, at which point "which line" is the only question the
// user has. Lowering does see the surface program, so it records the span of
// every top-level declaration here on the way past, and codegen refusals
// resolve their enclosing declaration's name through this table.
//
// Coarse ON PURPOSE: one span per declaration, not per node. It points the
// caret at the `let`/`function` the refused construct lives in, which is the
// granularity codegen can honestly support. AsyncLocal for the parallel test
// runner's per-task isolation, like every other cache in this file.
let private declSpansStorage = System.Threading.AsyncLocal<Map<string, Blade.Ast.Span> ref | null>()

let declSpansCell () : Map<string, Blade.Ast.Span> ref =
    match declSpansStorage.Value with
    | null ->
        let fresh = ref Map.empty
        declSpansStorage.Value <- fresh
        fresh
    | v -> v

/// Start a program's table: install a FRESH ref for this flow, never clear
/// the one found (#65). A child flow (Task.Run, a large-stack thread) copies
/// the parent's REFERENCE, so mutating it in place would wipe a sibling
/// pipeline's spans mid-codegen; CodeGenState.beginEmission does the same.
let resetDeclSpans () : unit =
    declSpansStorage.Value <- ref Map.empty

/// Record one declaration's span. Later declarations with the same name (a
/// shadowing `let`) win, matching what the emitted code refers to last.
let recordDeclSpan (name: string) (span: Blade.Ast.Span) : unit =
    if span.StartLine > 0 then
        let cell = declSpansCell ()
        cell.Value <- Map.add name span cell.Value

/// The recorded span for `name`, or `noSpan` when nothing was recorded
/// (a synthesized declaration, or a caller that never populated the table).
let declSpanOf (name: string) : Blade.Ast.Span =
    match Map.tryFind name (declSpansCell ()).Value with
    | Some s -> s
    | None -> Blade.Ast.noSpan

/// A GENERATED routine (`__math_1`) has no line of its own, and `declSpanOf` says so:
/// that is how a pass tells it from a function of the program. The line of the one
/// declaration that uses it is kept in the same table under a key no name can have
/// (Lowering.placeRoutines), for a guard that fails inside it.
let private routineKey (name: string) = " routine " + name
let recordRoutineSpan (name: string) (span: Blade.Ast.Span) : unit = recordDeclSpan (routineKey name) span

/// Where a guard inside function `name` is reported: its own declaration, else that of
/// its source `sourceName` (an array instance, a clone), else the declaration a
/// generated routine was made for. `noSpan` when none is known.
let guardSpanOf (name: string) (sourceName: string) : Blade.Ast.Span =
    [ name; sourceName; routineKey name ]
    |> List.tryPick (fun n -> let s = declSpanOf n in if s.StartLine > 0 then Some s else None)
    |> Option.defaultValue Blade.Ast.noSpan

/// The DEPTH of an expression, measured WITHOUT recursion (an explicit stack over `childrenOf`), so it can
/// run on a tree too deep for every recursive walker. TAILCALLS-OFF: what a whole-module stage uses to name
/// the declaration a span-less BL7006 most likely came from.
let iterativeDepth (e: IRExpr) : int =
    let stack = System.Collections.Generic.Stack<struct (IRExpr * int)>()
    stack.Push(struct (e, 1))
    let mutable best = 0
    while stack.Count > 0 do
        let struct (x, d) = stack.Pop()
        if d > best then best <- d
        for c in childrenOf x do stack.Push(struct (c, d + 1))
    best

/// The declaration span (`declSpanOf`) of the deepest binding value or function body among `modules`, or
/// noSpan: the location a whole-module stage gives a span-less BL7006 (StackGuard.atWith). The deepest is
/// the likeliest to have run a walker out of stack; the report says "this expression", at that declaration.
let deepestDeclarationSpan (modules: IRModule list) : Blade.Ast.Span =
    let candidates =
        [ for m in modules do
            for b in m.Bindings do yield (b.Name, iterativeDepth b.Value)
            for f in m.Functions do yield (f.Name, iterativeDepth f.Body) ]
    match candidates with
    | [] -> Blade.Ast.noSpan
    | _ ->
        candidates
        |> List.sortByDescending snd
        |> List.tryPick (fun (n, _) -> let s = declSpanOf n in if s.StartLine > 0 then Some s else None)
        |> Option.defaultValue Blade.Ast.noSpan

/// Resource sequencing is independent of language writes and FP licences.
/// Motion passes use this predicate rather than pretending cleanup mutates
/// source storage. The canonical children include scope/pool references.
let containsPoolLifetimeEvent (expr: IRExpr) : bool =
    let mutable found = false
    iterIRExpr (function IRBeginPoolScope _ | IRReleasePools _ -> found <- true | _ -> ()) expr
    found

/// The declaration-span table TRAVELS WITH THE PROGRAM (gap G76): lowering
/// stores the table it recorded in the IRProgram it returns
/// (`IRProgram.DeclSpans`, after module qualification), and a consumer running
/// in another execution flow (the interpreter differential runs the
/// interpreter in a Task beside the flow that lowered) installs it into its
/// own flow before it reads `declSpanOf` -- REPLACING whatever another program
/// left there: a program that carries no table installs an empty one, never a
/// stale one.
let installDeclSpansOf (program: IRProgram) : unit =
    declSpansStorage.Value <- ref program.DeclSpans

/// A named struct's fields in DECLARATION order, out of the same per-module
/// cache `tryLookupFieldType` reads. The order is what lets a name-erased
/// POSITIONAL struct pattern be decoded at all; a named one (`IRPatStruct`)
/// does not need to ask.
let tryLookupStructFieldsByName (structName: string) : (string * IRType) list option =
    let cache = getStructFieldsCache ()
    match cache.TryGetValue(structName) with
    | true, fields -> Some fields
    | false, _ -> None

/// The payload types of a sum type's constructors that carry one, by constructor.
let tryLookupPayloadsByName (sumType: string) : (string * IRType) list option =
    match getStructFieldsCache().TryGetValue(payloadsKey sumType) with
    | true, payloads -> Some payloads
    | false, _ -> None

/// The same lookup keyed by a scrutinee's type rather than a bare name.
let tryLookupStructFields (objType: IRType) : (string * IRType) list option =
    match objType with
    | IRTNamed structName -> tryLookupStructFieldsByName structName
    | _ -> None

/// What a `guard` over a String, a tuple or a struct is where its condition is false: the
/// zero of that type (formalism 10.4), a tuple's integers at their own widths. None for a
/// number or a Bool, which each lane spells itself. A type without a zero (a sum type) is
/// left as the typed `zero`, which every lane refuses (`zeroHasNoValueMessage`).
/// `structFields` names a struct's fields: the interpreter gives its program's own (InterpState.StructFields),
/// because the table behind `tryLookupStructFieldsByName` answers only in the flow that lowered the program.
let guardZeroWith (structFields: string -> (string * IRType) list option) (ty: IRType) : IRExpr option =
    let rec atWidth (t: IRType) (z: IRExpr) =
        match stripUnits t, z with
        | IRTTuple ts, IRTuple zs when ts.Length = zs.Length -> IRTuple (List.map2 atWidth ts zs)
        | AnyPrimElem (ETInt32 | ETNat32 | ETNat64 as et), _ -> IRUnaryOp (IRCast (et, SrcLoc.Nowhere), z)
        | _ -> z
    match stripUnits ty with
    | IRTScalar ETString | IRTTuple _ | IRTNamed _ ->
        Some (match zeroValueOf structFields ty with Some z -> atWidth ty z | None -> IRZero ty)
    | _ -> None

/// `guardZeroWith` in the flow that lowered the program (the code generators).
let guardZeroOf (ty: IRType) : IRExpr option = guardZeroWith tryLookupStructFieldsByName ty

let tryLookupFieldType (objType: IRType) (fieldName: string) : IRType option =
    match objType with
    | IRTNamed structName ->
        let cache = getStructFieldsCache ()
        match cache.TryGetValue(structName) with
        | true, fields ->
            fields |> List.tryFind (fun (n, _) -> n = fieldName) |> Option.map snd
        | false, _ -> None
    | _ -> None

// Canonical expression typing -- typeOf (audit section 2.2)
//
// THE one type-reconstruction over IR expressions. Until every IR node
// carries its type (the rewrite's design), passes that need a type must
// re-derive it -- multiple hand-maintained derivations invite silent
// divergence between them (a wrong-codegen bug class). The three roles:
//   - typeOf                -- the full reconstruction (this section)
//   - exprTypeIfKnown       -- CarriedType plus the view/wrapper forms that
//                             DELEGATE their rule here (defined after this
//                             section, which is why); HM call sites must not
//                             unify against a freely reconstructed type. See
//                             its doc comment.
//   - CodeGen.inferExprType -- thin alias of typeOf
//
// Dispatch is organized as active-pattern families feeding a top-level
// match, not one flat 74-arm wall:
//   CarriedType -- types carried directly on the node (defined earlier,
//                 shared with exprTypeIfKnown)
//   TypeVia     -- variants whose type IS one distinguished child's type
//   IntValued   -- index-arithmetic markers, always Int64
// Structural rules (indexing, group_by, gram, ...) follow, and the
// deliberately-untyped variants (loop objects, emission-internal markers)
// are enumerated WITHOUT a wildcard, so a new IRExpr variant demands an
// explicit typing decision here instead of silently becoming IRTUnit.

/// Variants whose type equals one distinguished child's type. The returned
/// expression is the child whose type to take -- not necessarily the first
/// child (e.g. `IRComposeMeth (_, right)` types as `right`).
[<return: Struct>]
let (|TypeVia|_|) (expr: IRExpr) : IRExpr voption =
    match expr with
    // Shape- and element-preserving array transforms.
    // (sort and the set operations answer an array of their own: `gatheredArrayType`)
    | IRArrayNegate a | IRArrayConjugate a
    // Computation wrappers erase at this level.
    | IRCompute a | IRPure a
    // Control flow: the type of the canonical branch/body.
    | IRLet (_, _, a) | IRIf (_, a, _) | IRGuard (_, a) | IRChoice (a, _)
    // <|:> result is the dense expansion; the RIGHT side already carries the
    // dense type (compound-left widens to it, dense-left unified with it).
    | IRFallback (_, a)
    // @>> composition: the right side's type.
    | IRComposeMeth (_, a) ->
        ValueSome a
    | IRMatch (_, c :: _) -> ValueSome c.Body
    | _ -> ValueNone

/// Index-space arithmetic markers: always Int64 scalars.
let (|IntValued|_|) (expr: IRExpr) : bool =
    match expr with
    | IRArity _ | IRNth | IRRank _ | IRExtent _ | IRRaggedLookup _
    | IRCompoundMask _ | IRCompoundProject _ | IRSparseKeys _ | IROrbitClass _
    | IROpaqueExtent | IRRange _ ->
        true
    | _ -> false

// Synthetic sentinel index IDs
//
// Some typeOf branches construct an IRIndexType in flight (e.g. recovering
// the rank-2 shape of a not-yet-let-bound IRGroupBy result) without access
// to an IRBuilder to allocate fresh IDs. Convention: synthetic sentinel IDs
// are NEGATIVE (IRBuilder.FreshId counts up from 0, so the negative range
// never collides); each synthesizing call site picks a distinct one below.
// IDs are not load-bearing for codegen -- consumers pattern-match on
// structure (ArrayElem, IRTScalar) and `Tag`, not `Id`.
let synthSlotIdOuter : IRId = -1
let synthSlotIdMember : IRId = -2
let synthSlotIdCompoundResidual : IRId = -3
/// The result axis of a sort, an intersect, a union or a unique written in place (gatheredArrayType).
let synthSlotIdSetResult : IRId = -4

/// What `sort`, `intersect`, `union` and `unique` return, by TypeCheck's rules (inferSortExpr,
/// inferSetOpExpr, ExprUnique): a NEW dense array of the operand's cells over one unnamed axis. A sort
/// keeps the length; a set operation finds its length as it runs, so the axis carries the same placeholder
/// the let-bound spelling's does. Never the operand's own axis: with it `reduce(unique(x), (+))` walked
/// x's length over the shorter result, `extents(unique(x))` answered x's (gap G1460), and a filtered
/// operand's result was read as a compound.
let private gatheredArrayType (form: IRExpr) (operand: IRArrayType) : IRType =
    let extent =
        match form, operand.IndexTypes with
        | IRSort _, ix :: _ -> ix.Extent
        | IRIntersect _, _ -> IRParam ("__isect", 0, IRTNat None)
        | IRUnion _, _ -> IRParam ("__union", 0, IRTNat None)
        | _ -> IRParam ("__unique", 0, IRTNat None)
    let axis =
        { Id = synthSlotIdSetResult; Rank = 1; Extent = extent
          Symmetry = SymNone; Tag = None; IxKind = IxKPlain
          Kind = SDimension; Dependencies = [] }
    mkArrayLike { ElemType = operand.ElemType; IndexTypes = [ axis ]; IsVirtual = false; Identity = None }

// Compound partial-index classification (formalism 4.5)
//
// Shared by typeOf's IRIndex arm, CodeGen's genScalarBinding wrapper
// decision, and exprToCppCore's compoundRead emission, so the three never
// disagree about WHICH indexing form a compound read is.
//
// A wildcard coordinate arrives as an `IRLit IRLitUnit` sentinel: TypeCheck's
// dispatchAppOrIndex rewrites each TExprWildcard hole to a unit literal
// (never a valid coordinate, so unambiguous). A short tuple (arity j < k, no
// sentinels) pins the LEADING j coordinates -- B((a,b)) and B((a,b,_)) on a
// rank-3 compound are the same read.

/// Classification of the FIRST index against a rank-k compound head slot.
type CompoundIndexForm =
    /// All k coordinates pinned: the compound axis is fully consumed.
    | CompoundFull
    /// Partial: `pinned` = (axis position, coordinate expr) for each pinned
    /// axis in increasing position order; `freePos` = the free axis positions.
    | CompoundPartial of pinned: (int * IRExpr) list * freePos: int list

let classifyCompoundIndexTuple (k: int) (coords: IRExpr list) : CompoundIndexForm =
    let isFreeSentinel = function IRLit IRLitUnit -> true | _ -> false
    if coords |> List.exists isFreeSentinel then
        // Full-arity wildcard tuple (TypeCheck enforces arity = k and >= 1 pin).
        let indexed = coords |> List.mapi (fun i c -> (i, c))
        let pinned = indexed |> List.filter (fun (_, c) -> not (isFreeSentinel c))
        let free = indexed |> List.filter (fun (_, c) -> isFreeSentinel c) |> List.map fst
        CompoundPartial (pinned, free)
    elif coords.Length < k then
        // Short tuple: leading-prefix pin, trailing axes free.
        CompoundPartial (coords |> List.mapi (fun i c -> (i, c)), [coords.Length .. k - 1])
    else
        CompoundFull

/// Coverage-arm backstop: a family active pattern above no longer covers a
/// constructor its coverage arm claims. Impossible unless a family pattern
/// was edited out of sync with typeOf's coverage tail -- fail loudly rather
/// than mistype silently.
let private unreachableTyping (family: string) (expr: IRExpr) : 'a =
    Blade.Failure.internalError "IR typing" $"typeOf: family pattern {family} no longer covers {(expr.GetType().Name)} -- coverage arm and family out of sync"

/// The bounds of a subset that are both known, lo and hi. (Bounds only the run knows make a run-time length,
/// and an empty range there makes an empty axis, as it does for `lo..hi` itself.)
let subsetRange (lo: IRExpr) (hi: IRExpr) : (int64 * int64) option =
    match lo, hi with
    | SizedIntLit a, SizedIntLit b -> Some (a, b)
    | _ -> None

/// The length of the axis a subset makes: the literal one, or the unknown one of a run-time range.
let subsetExtent (lo: IRExpr) (hi: IRExpr) : IRExpr =
    match subsetRange lo hi with
    | Some (a, b) -> IRLit (IRLitInt (max 0L (b - a)))
    | None -> IRParam ("?", 0, IRTNat None)

/// The type of `subset(A, d, lo..hi)`: A's, with axis `dim` an unnamed one of the given length (`subsetExtent`),
/// and an array of its own (TypeCheck's inferSubset adds a fresh id).
let subsetArrayType (at: IRArrayTypeG<IRExpr>) (dim: int) (length: IRExpr) : IRArrayTypeG<IRExpr> =
    { at with
        IndexTypes = at.IndexTypes |> List.mapi (fun d ix -> if d = dim then { ix with Extent = length; Tag = None } else ix)
        IsVirtual = false
        Identity = None }

/// The run-time refusal of a subset past the end of its axis, one text for every lane.
let subsetPastEnd (dim: int) (range: (int64 * int64) option) : string =
    match range with
    | Some (lo, hi) -> $"subset out of bounds: axis {dim} has no position {hi - 1L} for the range {lo}..{hi}"
    | None -> $"subset out of bounds: the range reaches a position that axis {dim} does not have"

/// The canonical expression type reconstruction. See the section comment
/// above for how this relates to exprTypeIfKnown and CodeGen.inferExprType.
let rec typeOf (expr: IRExpr) : IRType =
    // Stage 5 instrumentation (docs/plan-compile-speed.md): total invocations,
    // and how many of them the CarriedType fast path answers outright. The
    // difference is the reconstructing traffic the memo below pays for.
    if PerfCounters.enabled then PerfCounters.typeOfCall ()
    match expr with
    // Node-carried types answer without touching a child, so they stay AHEAD
    // of the memo: a table probe would cost more than the answer.
    | CarriedType ty ->
        if PerfCounters.enabled then PerfCounters.typeOfCarried ()
        ty
    | _ ->
        // Reconstructing arms only (see the memo note above setStructFieldsCache).
        match typeOfMemo.TryGetValue expr with
        | true, ty ->
            if PerfCounters.enabled then PerfCounters.typeOfMemoHit ()
            ty
        | _ ->
            // TAILCALLS-OFF: a reconstruction recurses into the children it cannot answer from the memo, as
            // deep as the expression; guarded by StackGuard on this (memo-miss) path only.
            StackGuard.check "IR traversal" Blade.Ast.noSpan
            let ty = typeOfReconstruct expr
            // AddOrUpdate, not Add: two threads reconstructing the same node
            // compute the same (deterministic) answer, so a race is benign --
            // but Add would throw on the duplicate key.
            typeOfMemo.AddOrUpdate(expr, ty)
            ty

/// `typeOf`'s reconstruction body. Call `typeOf`, never this: the memo and the
/// carried-type fast path both live in the wrapper above, and the recursive
/// calls inside here deliberately go back through it so every intermediate
/// result is memoized once.
and private typeOfReconstruct (expr: IRExpr) : IRType =
    match expr with
    // -- Node-carried types (shared with exprTypeIfKnown) --
    // Unreachable through `typeOf` (the wrapper answers these), but kept so
    // this match stays exhaustive the same way it always was -- the coverage
    // tail below attributes IRVar/IRParam/... to exactly this arm.
    | CarriedType ty -> ty

    // -- Pass-throughs: the type of one distinguished child --
    | TypeVia child -> typeOf child

    // -- New dense arrays of the operand's cells --
    | IRSort (a, _) | IRIntersect (a, _) | IRUnion (a, _) | IRUnique a ->
        (match typeOf a with
         | ArrayElem at -> gatheredArrayType expr at
         | t -> t)

    // -- Index-arithmetic markers --
    | IntValued -> IRTScalar ETInt64

    | IRBinOp (_, op, left, right, _) ->
        (match op with
         | IREq | IRNeq | IRLt | IRLe | IRGt | IRGe | IRAnd | IROr -> IRTScalar ETBool
         // atan2 / log_base are real-valued regardless of operand widths (the
         // C++ overload set promotes integer operands to double), so they do
         // NOT follow the promote-the-operands rule below -- `atan2(1, 1)` over
         // two Int64s is a double, not an int.
         // ... except over two Float32 operands (or a Float32 beside a float
         // literal, which Lowering already narrowed to IRLitFloat32): the
         // double function rounded once to float is a Float32 (formalism 2.4).
         // min and max keep the type of their operands, integers too: they fall to
         // the promotion rule below, as `+` does.
         | IRMath2 name when name <> "min" && name <> "max" ->
             (match stripUnits (typeOf left), stripUnits (typeOf right) with
              | IRTScalar ETFloat32, IRTScalar ETFloat32 -> IRTScalar ETFloat32
              | _ -> IRTScalar ETFloat64)
         | _ ->
             match typeOf left, typeOf right with
             // An INTEGER exponent keeps the base's type (formalism 2.4: the
             // exponent of `^` is polymorphic) -- `x32 ^ 2` is a Float32,
             // `i32 ^ 2` an Int32, never promoted by the exponent's width.
             | IRTScalar e1, IRTScalar (ETInt32 | ETInt64 | ETNat32 | ETNat64) when op = IRCaret
                                                              && (match e1 with
                                                                  | ETInt32 | ETInt64 | ETNat32 | ETNat64 | ETFloat32 | ETFloat64
                                                                  | ETComplex64 | ETComplex128 -> true
                                                                  | _ -> false) -> IRTScalar e1
             // A bare integer LITERAL that fits Int32 adapts to an Int32
             // partner (formalism 2.4: "`i32 + 1` is Int32"; the checker's
             // literal rule, stated once more here because IRLitInt carries
             // no width of its own). Every lane computes such a node in 32 bits.
             | IRTScalar ETNat64, IRTScalar ETInt64 when (match right with IRLit (IRLitInt _) -> true | _ -> false) -> IRTScalar ETNat64
             | IRTScalar ETInt64, IRTScalar ETNat64 when (match left with IRLit (IRLitInt _) -> true | _ -> false) -> IRTScalar ETNat64
             | IRTScalar ETNat32, IRTScalar ETInt64 when (match right with IRLit (IRLitInt n) -> fitsNat32 n | _ -> false) -> IRTScalar ETNat32
             | IRTScalar ETInt64, IRTScalar ETNat32 when (match left with IRLit (IRLitInt n) -> fitsNat32 n | _ -> false) -> IRTScalar ETNat32
             | IRTScalar ETInt32, IRTScalar ETInt64 when (match right with IRLit (IRLitInt n) -> fitsInt32 n | _ -> false) ->
                 IRTScalar ETInt32
             | IRTScalar ETInt64, IRTScalar ETInt32 when (match left with IRLit (IRLitInt n) -> fitsInt32 n | _ -> false) ->
                 IRTScalar ETInt32
             | IRTScalar e1, IRTScalar e2 ->
                 IRTScalar (promoteElemType e1 e2 |> Option.defaultValue e1)
             | lt, _ -> lt)
    | IRUnaryOp (op, operand) ->
        (match op with
         | IRNot -> IRTScalar ETBool
         | IRNeg -> typeOf operand
         | IRConj -> typeOf operand
         | IRNanTest _ -> typeOf operand
         | IRIsNan -> IRTScalar ETBool
         // real/imag project a complex to its component width (identity on a
         // real operand); arg is a real angle. Complex128 -> Float64,
         // Complex64 -> Float32.
         | IRReal | IRImag ->
             (match typeOf operand with
              | IRTScalar ETComplex64 -> IRTScalar ETFloat32
              | IRTScalar ETComplex128 -> IRTScalar ETFloat64
              | other -> other)
         | IRArg -> IRTScalar ETFloat64
         // abs always yields the real magnitude (Float64); other intrinsics on
         // a complex operand preserve the complex type (std::exp(complex)->
         // complex), and stay Float64 on a real operand.
         // A Float32 operand keeps Float32 (formalism 2.4: a transcendental
         // of a Float32 is the double function rounded once to float, and
         // sqrt / floor / ceil / abs are the float operations); the magnitude
         // of a Complex64 is its component width.
         // abs of an INTEGER (or of an index value, a position) keeps its
         // integer type, as TypeCheck types it (std::abs over int64_t): read
         // as Float64, `abs(n) ^ 2` rendered the float power into an Int64
         // (G473).
         | IRMath "abs" ->
             (match stripUnits (typeOf operand) with
              | IRTScalar (ETFloat32 | ETComplex64) -> IRTScalar ETFloat32
              | IRTScalar (ETInt32 | ETInt64 | ETNat32 | ETNat64)
              | IRTIdxTagged (IRTScalar (ETInt32 | ETInt64), _) -> typeOf operand
              | _ -> IRTScalar ETFloat64)
         | IRMath _ ->
             (match typeOf operand with
              | IRTScalar (ETComplex64 | ETComplex128) as ct -> ct
              | t when stripUnits t = IRTScalar ETFloat32 -> IRTScalar ETFloat32
              | _ -> IRTScalar ETFloat64)
         // A cast's type is its target, whatever the operand resolved to.
         | IRCast (et, _) -> IRTScalar et)
    | IRTuple exprs -> IRTTuple (exprs |> List.map typeOf)
    | IRNonEmptySeed s -> typeOf s
    | IRFma (a, b, c) ->
        (match stripUnits (typeOf a), stripUnits (typeOf b), stripUnits (typeOf c) with
         | IRTScalar ETFloat32, IRTScalar ETFloat32, IRTScalar ETFloat32 -> IRTScalar ETFloat32
         | _ -> IRTScalar ETFloat64)
    | IRRandAt (kind, _, _) ->
        if kind = "categorical_at" then IRTScalar ETInt64
        // A Float32 draw's kind carries the width suffix (Rand.Elaborate.float32Suffix).
        elif kind.EndsWith "_f32" then IRTScalar ETFloat32
        else IRTScalar ETFloat64
    | IRComplex (re, _) ->
        // Complex type derived from component width: Float32 -> Complex64,
        // Float64 -> Complex128. Reports as a scalar (NOT a tuple) -- that's
        // the whole point of having a separate IRComplex node.
        (match stripUnits (typeOf re) with
         | IRTScalar ETFloat32 -> IRTScalar ETComplex64
         | _ -> IRTScalar ETComplex128)
    | IRTupleProj (e, i, isFlat) ->
        let parentTy = typeOf e
        if isFlat then
            let leaves = flattenTupleLeaves parentTy
            if i < leaves.Length then leaves[i] else IRTUnit
        else
            (match parentTy with
             | IRTTuple ts when i < ts.Length -> ts[i]
             | _ -> IRTUnit)
    | IRMatch (_, []) -> IRTUnit
    | IRIndex (arr, indices, _) ->
        // Indexing peels dimensions; full indexing yields the element type.
        //
        // Compound-head partial indexing is the exception to positional
        // peeling: a rank-k compound is ONE slot filled by ONE tuple, and a
        // PARTIAL tuple (short prefix, or full-arity with wildcard sentinels)
        // REPLACES that slot with a residual fragment rather than consuming
        // it (mirroring TypeCheck's compoundResidualType). Without this
        // branch a partial read reports the element type, breaking chained/
        // inline consumers at codegen.
        (match typeOf arr with
         | ArrayElem arrTy ->
             let headTabulated =
                 match arrTy.IndexTypes with
                 | h :: _ when (h.IxKind = IxKCompound || h.IxKind = IxKSparse) -> Some h
                 | _ -> None
             (match headTabulated, indices with
              | Some h, (IRTuple coords) :: trailingIdxs ->
                  (match classifyCompoundIndexTuple h.Rank coords with
                   | CompoundPartial (pinned, freePos) ->
                       let rr = freePos.Length
                       // Residual keeps the PARENT's kind (a partially indexed
                       // sparse is a sparse), mirroring tabulatedResidualType.
                       let residualTag, residualKind =
                           match h.IxKind with
                           | IxKSparse -> Some "__sparseidx", IxKSparse
                           | _ -> Some "__compoundidx", IxKCompound
                       let axes = coordinateTags h
                       let freeAxes = freePos |> List.map (fun p -> List.tryItem p axes |> Option.flatten)
                       let residual =
                           if rr = 1 then
                               { Id = synthSlotIdCompoundResidual; Rank = 1
                                 Extent = IRCompoundProject (arr, pinned.Length, freeAxes)
                                 Symmetry = SymNone; Tag = None; IxKind = IxKPlain
                                 Kind = SDimension; Dependencies = [] }
                           else
                               { Id = synthSlotIdCompoundResidual; Rank = rr
                                 Extent = IRCompoundProject (arr, pinned.Length, freeAxes)
                                 Symmetry = SymNone; Tag = residualTag; IxKind = residualKind
                                 Kind = SDimension; Dependencies = [] }
                       let trailingSlots = List.tail arrTy.IndexTypes
                       let trailingRemaining =
                           if trailingIdxs.Length <= trailingSlots.Length
                           then trailingSlots |> List.skip trailingIdxs.Length
                           else []
                       mkArrayLike { arrTy with IndexTypes = residual :: trailingRemaining }
                   | CompoundFull ->
                       // Full tuple consumes the one compound slot; any further
                       // indices consume trailing slots positionally (the
                       // pre-existing rule below already counts them right).
                       if indices.Length >= arrTy.IndexTypes.Length then arrTy.ElemType
                       else mkArrayLike { arrTy with IndexTypes = arrTy.IndexTypes |> List.skip indices.Length })
              | _ ->
                  if indices.Length >= arrTy.IndexTypes.Length then arrTy.ElemType
                  else mkArrayLike { arrTy with IndexTypes = arrTy.IndexTypes |> List.skip indices.Length })
         | t -> t)
    | IRSequence exprs ->
        (match exprs with
         | [] -> IRTUnit
         | _ ->
             // Sequence produces array with Idx<N> over element type
             let elemType = typeOf (List.head exprs)
             (match elemType with
              | ArrayElem arr ->
                  // Array elements: prepend sequence dimension
                  let seqIdx = { Id = 0; Rank = 1; Extent = IRLit (IRLitInt (int64 exprs.Length)); Symmetry = SymNone; Tag = Some "__seq"; IxKind = IxKSeq; Kind = SDimension; Dependencies = [] }
                  mkArrayLike { arr with IndexTypes = seqIdx :: arr.IndexTypes }
              | _ ->
                  // Cells of any other type (a scalar, one with a unit, a label's ordinal)
                  let seqIdx = { Id = 0; Rank = 1; Extent = IRLit (IRLitInt (int64 exprs.Length)); Symmetry = SymNone; Tag = Some "__seq"; IxKind = IxKSeq; Kind = SDimension; Dependencies = [] }
                  mkArrayArrow [seqIdx] elemType None))
    | IRAssignAt _ -> IRTUnit
    | IRForRange _ -> IRTUnit
    | IRBeginPoolScope _ | IRReleasePools _ | IRConstraintCheck _ -> IRTUnit
    | IRBreakIf _ | IRReplayRow _ -> IRTUnit
    | IRFieldAccess (obj, field) ->
        // Resolved via the ONE struct-fields cache (structFieldsCacheStorage
        // above), populated both at liftInlineFormsModule entry and at
        // codegen module entry from the same module's Types -- collapsing the
        // duplicate codegen-side cache that audit section 2.4 flagged as a
        // valid-but-wrong-lookup hazard.
        (match tryLookupFieldType (typeOf obj) field with
         | Some ty -> ty
         | None -> IRTUnit)
    | IRFunctorMap (f, c) ->
        // f <$> c: return type is f's return type
        (match typeOf f with
         | FuncElem (_, retTy) -> retTy
         | _ -> typeOf c)  // fallback: preserve computation type
    | IRBind (_, cont) ->
        // >>= : result type is continuation's return type
        (match typeOf cont with
         | FuncElem (_, retTy) -> retTy
         | t -> t)
    | IRParallel (l, r, _) -> joinTupleType (typeOf l) (typeOf r)
    | IRFusion (l, r) -> joinTupleType (typeOf l) (typeOf r)
    | IRMask (arr, _) ->
        // Bool presence array over the source's own index space (verbatim
        // records -- index-space identity feeds compound()).
        (match typeOf arr with
         | ArrayElem a -> mkArrayLike { a with ElemType = IRTScalar ETBool }
         | t -> t)
    | IRContains _ -> IRTScalar ETBool  // Membership returns bool
    | IRDisplayEmit _ -> IRTScalar ETBool  // display.emit always answers true
    | IRDisplayJson _ | IRDisplayNum _ | IRDisplayStr _ -> IRTScalar ETString  // JSON text
    | IRGroupBy (v, gk) ->
        // TypeCheck's `ExprGroupBy` rule constructs a rank-2 array type with
        // `__group_outer` + `__group_member` tagged index slots. For
        // let-bound group_by results (the only currently-allowed usage;
        // inline group_by in method_for() is rejected at codegen entry) the
        // binding's Type field carries this form, and `IRVar` lookups return
        // it correctly. This branch fires when an IRGroupBy node is
        // consulted directly (lifted bindings, future inline support):
        // reconstruct the same rank-2 form so shape-matching consumers see
        // the correct structure (see `synthSlotId*` above).
        let valsTy = typeOf v
        let gkTy = typeOf gk
        (match gkTy, valsTy with
         | IRTGroupKeys (outerIdx, _, _), ArrayElem valsArr ->
             let outer = { outerIdx with Id = synthSlotIdOuter; Tag = Some "__group_outer"; IxKind = IxKGroupOuter }
             let memberIdx = {
                 Id = synthSlotIdMember
                 Rank = 1
                 Extent = IRParam ("__groupsz", 0, IRTNat None)
                 Symmetry = SymNone
                 Tag = Some "__group_member"; IxKind = IxKGroupMember
                 Kind = SDimension
                 Dependencies = []
             }
             mkArrayArrow [outer; memberIdx] valsArr.ElemType None
         | _ ->
             // Fallback: gk isn't IRTGroupKeys-typed yet or v isn't an
             // array. Returning vals's type preserves the prior placeholder
             // behavior -- same shape, same element type -- so any caller
             // that was previously satisfied stays satisfied.
             valsTy)
    | IRGroupKeys _ -> IRTUnit  // GroupKeys is an opaque structure, not a runtime value with a simple type
    | IRSegments _ -> IRTUnit   // the structural grouping: same opaque sentinel as group_keys
    | IRSegmentsGrid _ -> IRTUnit
    | IRUngroupGrid (g, srcs, _) ->
        (match typeOf g with
         | IRTArrow (slots, res, x) when slots.Length >= 2 -> IRTArrow ((srcs |> List.map SIdx) @ List.skip 2 slots, res, x)
         | other -> other)
    | IRUngroupRows (rows, _, src) ->
        // Each row is [file axis; rest...] over elem; the result is
        // [source; rest...] over elem.
        (match rows with
         | r :: _ ->
             (match typeOf r with
              | IRTArrow (slots, res, x) when not slots.IsEmpty -> IRTArrow (SIdx src :: List.tail slots, res, x)
              | other -> other)
         | [] -> IRTUnit)
    | IRUngroup (g, src) ->
        // The grouped operand is [outer; member; rest...] over elem; the
        // result is [source; rest...] over elem.
        (match typeOf g with
         | IRTArrow (slots, res, x) when slots.Length >= 2 -> IRTArrow (SIdx src :: List.skip 2 slots, res, x)
         | other -> other)
    | IRGroupBucket gk ->
        // Rank-1 Int64 over the grouping's SOURCE index space -- the same slot
        // the key array was indexed by, so `bucket` co-iterates with the values
        // it partitions. Reconstructed here for the same reason IRGroupBy is:
        // a lifted node consulted without its binding's Type field.
        (match typeOf gk with
         | IRTGroupKeys (_, sourceIdx, _) -> mkArrayArrow [sourceIdx] (IRTScalar ETInt64) None
         | _ -> IRTScalar ETInt64)
    | IRGroupSizes gk ->
        // Rank-1 Int64 over the GROUP axis -- the same slot group_by's outer
        // dimension carries, so sizes line up with any per-group aggregate.
        (match typeOf gk with
         | IRTGroupKeys (outerIdx, _, _) ->
             let outer = { outerIdx with Tag = Some "__group_outer"; IxKind = IxKGroupOuter }
             mkArrayArrow [outer] (IRTScalar ETInt64) None
         | _ -> IRTScalar ETInt64)
    | IRTranspose (arr, d1, d2) ->
        // Swap the two index slots. (TypeCheck has already verified both axes
        // are arity-1 SymNone, so dim index == slot index here.)
        (match typeOf arr with
         | ArrayElem a when d1 < a.IndexTypes.Length && d2 < a.IndexTypes.Length ->
            let swapped =
                a.IndexTypes
                |> List.mapi (fun i ix ->
                    if i = d1 then a.IndexTypes[d2]
                    elif i = d2 then a.IndexTypes[d1]
                    else ix)
            mkArrayLike { a with IndexTypes = swapped }
         | t -> t)
    | IRSubset (arr, dim, lo, hi) ->
        // (the rule of TypeCheck's inferSubset: axis `dim` becomes an unnamed one of the range's length)
        (match typeOf arr with
         | ArrayElem a when dim >= 0 && dim < a.IndexTypes.Length -> mkArrayLike (subsetArrayType a dim (subsetExtent lo hi))
         | _ -> IRTUnit)
    | IRDecompact (arr, d) ->
        // Split the compact slot containing dim d: left-remainder / extracted
        // Idx / right-remainder. Shape only (codegen reads arity/symmetry off
        // this); Ids reused -- authoritative nominal type is set by TypeCheck.
        (match typeOf arr with
         // FULL decompaction of a wreath class, ahead of the dimension walk:
         // `d` is the number of LEVELS TO KEEP (docs/plan-orbidx-decompaction.md
         // section 4.3), and TypeCheck's inferDecompact has already refused
         // every d except 0. The shape is the dense rank-prod(ri) tensor: one
         // plain Idx<n> axis per raw axis, extent the class's BASE extent
         // (reading `ix.Extent` directly would put the IROrbitClass marker
         // itself on a dense axis). Built from scratch, not `{ ix with ... }`:
         // IxKOrbit, the "__orbidx" Tag, and the IROrbitClass extent are all
         // wreath-specific and validator-enforced together.
         | ArrayElem a when (match a.IndexTypes with
                             | [ ix ] -> ix.Symmetry = SymWreath
                             | _ -> false) ->
            let ix = List.head a.IndexTypes
            let axes = max 1 ix.Rank
            let baseExtent = orbitBaseExtent ix
            let denseAxis =
                { Id = ix.Id; Rank = 1; Extent = baseExtent
                  Symmetry = SymNone; Tag = None; IxKind = IxKPlain
                  Kind = SDimension; Dependencies = [] }
            mkArrayLike { a with IndexTypes = List.replicate axes denseAxis }
         | ArrayElem a ->
            let rec walk slotIdx acc remaining =
                match remaining with
                | [] -> None
                | (ix: IRIndexType) :: rest ->
                    let ar = max 1 ix.Rank
                    if d < acc + ar then Some (slotIdx, ar, d - acc, ix)
                    else walk (slotIdx + 1) (acc + ar) rest
            (match walk 0 0 a.IndexTypes with
             // A wreath COMBINED with other slots is excluded rather than
             // refused: `typeOf` is a pure shape reconstruction with no error
             // channel, and TypeCheck's inferDecompact already refuses that
             // arrangement with the real diagnostic. Excluding it means that
             // if one somehow arrived here, this returns the array's shape
             // UNCHANGED instead of a `{ ix with Rank = ar }` whose Rank no
             // longer matches its level list (internally inconsistent but
             // looking well formed).
             | Some (slot, r, posInSlot, ix) when r >= 2 && ix.Symmetry <> SymNone
                                                  && ix.Symmetry <> SymWreath ->
                let mkRemainder (ar: int) : IRIndexType list =
                    if ar <= 0 then []
                    elif ar = 1 then [ { ix with Rank = 1; Symmetry = SymNone } ]
                    else [ { ix with Rank = ar } ]
                let extracted = { ix with Rank = 1; Symmetry = SymNone }
                let replacement = mkRemainder posInSlot @ [extracted] @ mkRemainder (r - 1 - posInSlot)
                let newIdx =
                    a.IndexTypes
                    |> List.mapi (fun i s -> (i, s))
                    |> List.collect (fun (i, s) -> if i = slot then replacement else [s])
                mkArrayLike { a with IndexTypes = newIdx }
             | _ -> mkArrayLike a)
         | t -> t)
    | IRGram (l, r, sameArray) ->
        // gram(A, B) = A * B^H. A : m x n, B : p x n -> m x p. Element type is
        // complex iff either operand is complex. Same-array -> square m x m,
        // compact group of arity 2 (Hermitian if complex, else symmetric);
        // distinct -> dense m x p (two plain axes).
        (match typeOf l, typeOf r with
         | ArrayElem la, ArrayElem ra when la.IndexTypes.Length >= 1 && ra.IndexTypes.Length >= 1 ->
            let isComplexElem (t: IRType) =
                match stripUnits t with IRTScalar (ETComplex64 | ETComplex128) -> true | _ -> false
            let outBare =
                if isComplexElem la.ElemType then stripUnits la.ElemType
                elif isComplexElem ra.ElemType then stripUnits ra.ElemType
                else stripUnits la.ElemType
            // Twin of inferGram's join: the contraction is multiplicative, so
            // units multiply (nominal dropped one-sided) and complex is
            // detected under the unit wrapper.
            let outElem =
                match getUnits la.ElemType, getUnits ra.ElemType with
                | Some lu, Some ru -> IRTUnitAnnotated (outBare, unitMul lu ru)
                | Some u, None | None, Some u -> IRTUnitAnnotated (outBare, { u with Nominal = None })
                | None, None -> outBare
            let mOuter = la.IndexTypes[0]
            let pOuter = ra.IndexTypes[0]
            if sameArray then
                let sym = if isComplexElem outBare then SymHermitian else SymSymmetric
                let grp = { mOuter with Rank = 2; Symmetry = sym }
                mkArrayLike { la with ElemType = outElem; IndexTypes = [grp] }
            else
                let s0 = { mOuter with Rank = 1; Symmetry = SymNone }
                let s1 = { pOuter with Rank = 1; Symmetry = SymNone }
                mkArrayLike { la with ElemType = outElem; IndexTypes = [s0; s1] }
         | t, _ -> t)
    | IRGramApply (l, r, x) ->
        // gram_apply(A, B, x) = A * (B^H * x). A : m x n, B : p x n, x : p ->
        // y : m, one plain axis with A's leading extent. Element type complex
        // iff any operand is; units multiply through both contractions (twin
        // of inferGramApply's join).
        (match typeOf l, typeOf r, typeOf x with
         | ArrayElem la, ArrayElem ra, ArrayElem xa when la.IndexTypes.Length >= 1 ->
            let isComplexElem (t: IRType) =
                match stripUnits t with IRTScalar (ETComplex64 | ETComplex128) -> true | _ -> false
            let outBare =
                [ la.ElemType; ra.ElemType; xa.ElemType ]
                |> List.tryFind isComplexElem
                |> Option.map stripUnits
                |> Option.defaultValue (stripUnits la.ElemType)
            let mulU a b =
                match a, b with
                | Some lu, Some ru -> Some (unitMul lu ru)
                | Some u, None | None, Some u -> Some { u with Nominal = None }
                | None, None -> None
            let outElem =
                match mulU (mulU (getUnits la.ElemType) (getUnits ra.ElemType)) (getUnits xa.ElemType) with
                | Some u -> IRTUnitAnnotated (outBare, u)
                | None -> outBare
            let s0 = { la.IndexTypes[0] with Rank = 1; Symmetry = SymNone }
            mkArrayLike { la with ElemType = outElem; IndexTypes = [s0] }
         | t, _, _ -> t)
    | IRMatmul (l, r) ->
        // matmul(A, B). A : m x k, B : k x n -> DENSE m x n (two plain axes,
        // SymNone). No conjugation and no symmetry claim: unlike gram, matmul
        // over the same array is not symmetric, so there is no same-array mode.
        // Element type is the left operand's (the checker requires both real
        // Float64 -- the shim's current domain).
        (match typeOf l, typeOf r with
         | ArrayElem la, ArrayElem ra when la.IndexTypes.Length >= 1 && ra.IndexTypes.Length >= 1 ->
            let mOuter = la.IndexTypes[0]
            let nOuter = List.last ra.IndexTypes
            let s0 = { mOuter with Rank = 1; Symmetry = SymNone }
            let s1 = { nOuter with Rank = 1; Symmetry = SymNone }
            mkArrayLike { la with IndexTypes = [s0; s1] }
         | t, _ -> t)
    | IREigh operand ->
        // eigh(S) -> (Q : n x n dense, LAM : n dense).
        //
        // THE MIXED-ELEMENT TUPLE: Q inherits the operand's element type, but
        // LAM does NOT (eigenvalues of a symmetric/Hermitian matrix are REAL,
        // so Complex128 yields `(Array<Complex128,2>, Array<Float64,1>)`) --
        // matching `blade_lapack`'s signatures (`std::complex<double>** V`
        // beside `double* lam`); getting it wrong would be a silent
        // storage-width error rather than a type error.
        //
        // The operand is rank-2 square in EITHER admissible spelling (ONE
        // compact slot of arity 2, or TWO plain dense axes); both give n from
        // the first slot's extent. Ids here are cosmetic -- the authoritative
        // result type is the one `inferEigh` built and lowering attached.
        (match typeOf operand with
         | ArrayElem sa when not sa.IndexTypes.IsEmpty ->
            let ix0 = sa.IndexTypes.Head
            let axis = { ix0 with Rank = 1; Symmetry = SymNone; IxKind = IxKPlain; Dependencies = [] }
            let lamElem =
                match sa.ElemType with
                | IRTScalar ETComplex128 -> IRTScalar ETFloat64
                | IRTScalar ETComplex64 -> IRTScalar ETFloat32
                | t -> t
            let qTy = mkArrayLike { sa with IndexTypes = [axis; axis] }
            let lamTy = mkArrayLike { sa with ElemType = lamElem; IndexTypes = [axis] }
            IRTTuple [qTy; lamTy]
         | t -> t)
    | IRSolve (matrix, _) ->
        // solve(A, b) -> x : DENSE rank-1 of A's leading extent, element type
        // A's. Taken from A rather than from b so the carried type names the
        // same `n` the emitted loops and the shim both iterate; `inferSolve`
        // has already required the two to agree wherever that is statically
        // decidable. The id is cosmetic -- the authoritative result type is the
        // one `inferSolve` built and lowering attached.
        (match typeOf matrix with
         | ArrayElem aa when not aa.IndexTypes.IsEmpty ->
            let axis = { aa.IndexTypes.Head with Rank = 1; Symmetry = SymNone; IxKind = IxKPlain; Dependencies = [] }
            mkArrayLike { aa with IndexTypes = [axis] }
         | t -> t)
    | IRLu matrix ->
        // lu(A) -> (LU : n x n dense Float64, piv : n dense Int64). Both
        // extents are A's leading one; ids cosmetic (`inferLu` built the
        // authoritative type).
        (match typeOf matrix with
         | ArrayElem aa when not aa.IndexTypes.IsEmpty ->
            let axis = { aa.IndexTypes.Head with Rank = 1; Symmetry = SymNone; IxKind = IxKPlain; Dependencies = [] }
            IRTTuple [ mkArrayLike { aa with IndexTypes = [axis; axis] }
                       mkArrayLike { aa with ElemType = IRTScalar ETInt64; IndexTypes = [axis] } ]
         | t -> t)
    | IRLuSolve (lu, _, _, _) ->
        // lu_solve(LU, piv, b) -> x : dense rank-1 of LU's leading extent,
        // Float64 (the solve twin's rule, from the factor).
        (match typeOf lu with
         | ArrayElem aa when not aa.IndexTypes.IsEmpty ->
            let axis = { aa.IndexTypes.Head with Rank = 1; Symmetry = SymNone; IxKind = IxKPlain; Dependencies = [] }
            mkArrayLike { aa with IndexTypes = [axis] }
         | t -> t)
    | IRHaloUnhash _ ->
        // A window neighbor read yields the inner index's coordinate: int64.
        IRTScalar ETInt64
    | IRReduce (arr, _, _) ->
        // Reduces innermost dim by 1. For rank-1 input, result is a scalar.
        (match typeOf arr with
         | ArrayElem a when a.IndexTypes.Length = 1 -> a.ElemType  // IRType already
         | ArrayElem a ->
             // Multi-rank reduction: drop innermost index. (Not yet supported by
             // codegen; TypeCheck rejects rank>1 today, but keep this consistent.)
             mkArrayLike { a with IndexTypes = a.IndexTypes |> List.take (a.IndexTypes.Length - 1) }
         | t -> t)
    | IRReduceCompute (comp, _, seed) ->
        // Fused reduction terminal: one scalar per fusion leaf. The seed
        // carries the accumulator type (checker-unified with every leaf's
        // element type); the result mirrors the tree's nested-pair shape.
        //
        // JOIN ENCODING: a reduction join seeds each leg separately, so `seed`
        // is an `IRTuple` of k seeds in leaf order and each leaf takes its OWN
        // one. A shared-fold terminal keeps one seed for every leaf.
        match seed with
        | IRTuple seeds when seeds.Length >= 2 ->
            // A JOIN answers a FLAT Tuple<k>, not the chain's nested pairs.
            // `<&!>` between two maps is a binary operator, so its result
            // nests; a join is k-ary by construction and its VALUE is one flat
            // `make_tuple` of k accumulators. Nesting the TYPE over a flat
            // value is what makes a nested `std::get` chain project the wrong
            // slot (and, in a kernel body, not compile at all) -- so the join
            // types flat, and every projection is `get<i>`.
            IRTTuple (seeds |> List.map typeOf)
        | _ ->
            // WALKER: evaluator -- counts a fused-fold terminal's IRFusion leaves (the flat k-tuple of accumulators); default 1 = "one leaf", correct because a non-join comp is a fusion tree or one leaf (a kept spine name is one leaf only, TypeCheckInferReduce.tryInferReduceComputeLeaves)
            let rec leaves e =
                match e with
                | IRFusion (l, r) -> leaves l + leaves r
                | _ -> 1
            // A fused fold of k leaves is the FLAT k-tuple of their
            // accumulators (joinTupleType's rule); one leaf is its accumulator.
            match leaves comp with
            | 1 -> typeOf seed
            | k -> IRTTuple (List.replicate k (typeOf seed))
    | IRProdSum args ->
        // Scalar: the fused fold of rank-1 operands (TypeCheck enforces rank 1).
        (match args with
         | first :: _ ->
             (match typeOf first with
              | ArrayElem a -> a.ElemType
              | t -> t)
         | [] -> IRTScalar ETFloat64)

    // -- Rank-changing assembly combinators (formalism 2.6) ---------------
    // `stack(A1..An)` adds a fresh LEADING axis of extent n over the operands'
    // (identical -- TypeCheck enforces it) shape; `join(A1..An, d)` keeps the
    // shape and SUMS the extents on axis d. Both used to sit in the untyped
    // list below, with each consumer that needed an element type reaching PAST
    // the node to its first operand instead (CodeGen's `inferElemTypeStrict`
    // has a two-line arm doing exactly that, and says so).
    //
    // That was survivable while every consumer reached past. It stopped being
    // survivable once `isStatementShapedArraysArg` -- the ONE predicate behind
    // the function-body, RETURN and loop-operand hoisting routes -- gated on
    // the node being ARRAY-TYPED. `stack(x, y) * 2.0` failed that test, so the
    // stack was left inline in the broadcast's operand slot and the emitted
    // nest read an `arr0` nothing had declared (module scope and function body
    // alike). Reaching past the node cannot fix that: the hoist needs a type
    // for the NAME it mints, which is the operand type plus a rank change.
    //
    // This mirrors `TypeCheck.inferStack` / `inferJoin` arithmetic-for-
    // arithmetic. It is not a second check: by the time IR exists those two
    // have already REFUSED non-array operands, rank disagreement and off-axis
    // extent clashes, so every shape reaching here is validated. The
    // synthesized axis carries Id 0 -- an IR-level axis has no source-level
    // identity to preserve, and its consumers read Extent / IxKind / Symmetry,
    // never the id. An operand `typeOf` cannot reconstruct leaves the node
    // untyped, exactly as before.
    | IRStack (first :: _ as es) ->
        (match typeOf first with
         | ArrayElem a ->
             let leadIdx =
                 { Id = 0; Rank = 1; Extent = IRLit (IRLitInt (int64 es.Length))
                   Symmetry = SymNone; Tag = None; IxKind = IxKPlain
                   Kind = SDimension; Dependencies = [] }
             mkArrayArrow (leadIdx :: a.IndexTypes) a.ElemType None
         | _ -> IRTUnit)
    | IRJoin ((first :: _ as es), dim) ->
        (match typeOf first with
         | ArrayElem a when dim >= 0 && dim < a.IndexTypes.Length ->
             let dimExtents =
                 es |> List.map (fun e ->
                     match typeOf e with
                     | ArrayElem at when dim < at.IndexTypes.Length -> Some (at.IndexTypes[dim].Extent)
                     | _ -> None)
             // The literal sum when every operand's axis extent is static (the
             // common case, and what pins depend on); the runtime addition
             // chain otherwise. Same two-branch rule as `inferJoin`.
             let joinedExtent =
                 match dimExtents |> List.map (function Some (IRLit (IRLitInt n)) -> Some n | _ -> None) with
                 | statics when statics |> List.forall Option.isSome ->
                     IRLit (IRLitInt (statics |> List.sumBy Option.get))
                 | _ ->
                     match dimExtents |> List.choose id with
                     | [] -> a.IndexTypes[dim].Extent
                     | xs -> xs |> List.reduce (fun l r -> IRBinOp (IRElementwise, IRAdd, l, r, SrcLoc.Nowhere))
             let joined = { a.IndexTypes[dim] with Extent = joinedExtent; Tag = None }
             mkArrayArrow
                 (a.IndexTypes |> List.mapi (fun d ix -> if d = dim then joined else ix))
                 a.ElemType None
         | _ -> IRTUnit)

    // -- Deliberately untyped (loop objects, combinator/emission-internal
    //    markers -- not runtime values with a simple type). Enumerated with
    //    no wildcard so a NEW variant demands a typing decision here.
    | IRMethodFor _ | IRObjectFor _ | IRReynolds _ | IRArrayProduct _
    | IRComposeObj _ | IRCompose _
    | IRCurry _ | IRShift _ | IRReverse _ | IRDiag _
    | IRZip _ | IRAlign _ | IRStack [] | IRJoin ([], _)
    | IRTupleCons _ | IRTupleDecons _ | IRPolyIndex _ | IRPolyTail _ | IRReplicate _
    | IRVirtualReverse _ ->
        IRTUnit

    // -- Coverage tail ---------------------------------------------------
    // Every constructor below is already handled by a family pattern above
    // (partial active patterns are invisible to the exhaustiveness checker).
    // Listing them keeps this match provably exhaustive WITHOUT a wildcard --
    // a brand-new IRExpr variant still fails to compile until it gets a
    // typing rule -- and if one of these arms ever fires, a family pattern
    // was edited out of sync: fail loudly, never mistype.
    | IRVar _ | IRParam _ | IRAppAt _ | IRArrayLit _ | IRStructLit _
    | IRApplyCombinator _ | IRComposeApply _ | IRLit _ | IRZero _ | IRUnseededSeed _ | IRUninit _ | IRFiltered _ ->
        unreachableTyping "CarriedType" expr
    | IRArrayNegate _ | IRArrayConjugate _ | IRCompute _ | IRPure _ | IRLet _ | IRIf _
    | IRGuard _ | IRChoice _ | IRFallback _ | IRComposeMeth _ | IRMatch _ ->
        unreachableTyping "TypeVia" expr
    | IRArity _ | IRNth | IRRank _ | IRExtent _ | IRRaggedLookup _
    | IRCompoundMask _ | IRCompoundProject _ | IRSparseKeys _ | IROrbitClass _
    | IROpaqueExtent | IRRange _ ->
        unreachableTyping "IntValued" expr

/// What one cell of a `<$>` stage `f` is: the result of its last stage, else the
/// result `f`'s own type names (a function the callable table does not hold yet).
// follows a composition to its last stage; default = that stage's own result type, None when its type is no function's
let rec stageCellType (f: IRExpr) : IRType option =
    match functorWrapperRetType f, f with
    | Some t, _ -> Some t
    | None, IRCompose (_, last) -> stageCellType last
    | None, _ -> (match typeOf f with FuncElem (_, r) -> Some r | _ -> None)

/// THE STORE OF A WHOLE ROW, `g(i) = v` with fewer subscripts than axes: the array, its type and the number of subscripts,
/// for a plain dense array. Every lane copies v's cells into g's row (gap G512); nothing is shared afterwards.
let rowStoreOf (target: IRExpr) : (IRExpr * IRArrayType * int) option =
    match target with
    | IRIndex (arr, idxs, _) ->
        (match typeOf arr with
         | ArrayElem at when idxs.Length < at.IndexTypes.Length && not at.IsVirtual
                             && at.IndexTypes |> List.forall (fun ix ->
                                 ix.IxKind = IxKPlain && ix.Rank = 1 && ix.Symmetry = SymNone && ix.Dependencies.IsEmpty) ->
             Some (arr, at, idxs.Length)
         | _ -> None)
    | _ -> None

/// Get the type of an IRExpr where the node itself determines it: the whole of
/// the `CarriedType` tier, plus the few VIEW and WRAPPER forms whose type is a
/// structural function of a child that is itself known this way. Used at HM
/// call sites to extract argument types for unification against parameter
/// types.
///
/// Deliberately NOT `typeOf`. A full reconstruction climbs through nodes whose
/// type can still be pre-substitution or environment-dependent, and a
/// confidently WRONG type here mints a wrong specialization -- worse than no
/// specialization. What every arm below has in common is that its LEAVES still
/// come from `CarriedType`: an arm answers None the moment a child does,
/// rather than inventing a partial type. Anything else returns None, and the
/// call site falls back to the callee's declared type-var positions.
///
/// Sits after `typeOf` purely so the view arms can DELEGATE their structural
/// rule to it instead of restating it -- a second hand-maintained peel rule is
/// exactly the silent-divergence hazard the canonical-typing section exists to
/// prevent.
// WALKER: whitelist -- answers only node-carried types and fixed functions of known children; default None = "type not carried", safe because IRMono HM sites then use the callee's declared vars, OptimizeHoist.valueType falls back to typeOf, Lowering.identityOf keeps the base, IRMono.adapt does not narrow
let rec exprTypeIfKnown (expr: IRExpr) : IRType option =
    match expr with
    | CarriedType ty -> Some ty
    // A TUPLE LITERAL carries no type of its own -- `IRTuple` is a bare
    // component list -- so an HM call site whose argument is written
    // `f((a, b))` learned NOTHING about the parameter's component type vars.
    // With `f(st: Tuple<T^1, U^1>)` that leaves T and U unbound, `paramVarsCovered`
    // false, no specialization generated, and the (dropped) HM original's call
    // site left dangling: `blade check` passes and IR validation then reports
    // BL6001 "unresolved type variable" plus a dangling VarId. Measured on
    // `functions/059`'s fully-abstract spelling, `sql-group-by/029`'s
    // `rowdotT`, and `examples/lswosa.blade`'s `hanning`/`wosa_lsdft`.
    //
    // Recursing COMPONENTWISE keeps the node-carried discipline this function
    // exists to enforce: every leaf type still comes from `CarriedType`, and a
    // tuple with even one unknown component still answers None rather than
    // inventing a partial type.
    | IRNonEmptySeed s -> exprTypeIfKnown s
    | IRTuple es ->
        let comps = es |> List.map exprTypeIfKnown
        if comps |> List.forall Option.isSome then
            Some (IRTTuple (comps |> List.map Option.get))
        else None
    // A STRUCTURAL PROJECTION of a tuple whose type is known: that component.
    // A pack named by a tuple-typed variable reaches its specialization as
    // the projections `p[0], p[1], ..` (IRMono.tupleVarPackElems), and each
    // must teach the callee its element type as a written component does.
    | IRTupleProj (e, i, false) ->
        (match exprTypeIfKnown e with
         | Some (IRTTuple ts) when i >= 0 && i < ts.Length -> Some (ts[i])
         | _ -> None)
    // COMPUTATION WRAPPERS erase at the type level (they are `TypeVia`
    // pass-throughs): `xs |> compute` materializes a deferred computation
    // without changing WHAT it computes. Written inline in an argument slot --
    // `plot.heatmap(x, y, (method_for(range<Y, X>) <@> k) |> compute)` -- the
    // wrapper hid an `IRApplyCombinator`, which carries its `OutputType`
    // perfectly well; the callee's element var went unlearned and every
    // generic helper BEHIND the call then failed to specialize, so the program
    // died in a BL6001 spray naming stdlib helpers it never mentions. Binding
    // the pipeline to a `let` first was the only spelling that worked, for the
    // uninteresting reason that a binding reference is an `IRVar`.
    | IRCompute inner | IRPure inner -> exprTypeIfKnown inner
    // A PARTIAL INDEX -- the row view `R(36)` on an `Array<T like Scan, Y, X>`
    // -- carries no type either; peeling the indexed dimensions off the head's
    // type is what gives it one, and that peel is `typeOf`'s rule, not a fresh
    // one (compound and sparse heads take a residual-slot rule rather than
    // positional peeling). Requiring the head to be a KNOWN ARRAY keeps the
    // discipline and keeps `typeOf` on its reconstructing path: it re-derives
    // the very head type this guard just accepted.
    //
    // The sibling view form IRCurry must NOT be routed here: `typeOf` leaves
    // it deliberately untyped (IRTUnit), which is precisely the
    // wrong-but-concrete answer this function exists to refuse.
    | IRIndex (arr, _, _) ->
        (match exprTypeIfKnown arr with
         | Some (ArrayElem _) -> Some (typeOf expr)
         | _ -> None)
    // A rank-one fold over a known array answers its element type. This
    // knowledge must survive specialization: a Float32/Complex64 fold beside
    // a literal keeps that component width, and an Int32 fold keeps wrapping
    // arithmetic at Int32. Use the canonical fold rule only after proving the
    // operand shape; unknown operands still answer None.
    | IRReduce (arr, _, _) ->
        (match exprTypeIfKnown arr with
         | Some (ArrayElem a) when a.IndexTypes.Length = 1 -> Some (typeOf expr)
         | _ -> None)
    // A field of a value whose struct is known, from the struct's declaration.
    | IRFieldAccess (obj, field) -> exprTypeIfKnown obj |> Option.bind (fun t -> tryLookupFieldType t field)
    // The fused fold `prodsum(x, y)` answers likewise, when every operand is a
    // known row of one element type.
    | IRProdSum (first :: rest) ->
        let elemOf e =
            match exprTypeIfKnown e with
            | Some (ArrayElem a) when a.IndexTypes.Length = 1 -> Some (stripUnits a.ElemType)
            | _ -> None
        (match elemOf first with
         | Some et when rest |> List.forall (fun e -> elemOf e = Some et) -> Some (typeOf expr)
         | _ -> None)
    // ---- Scalar-valued constructions over KNOWN operands ----------------
    // An argument WRITTEN INLINE -- `idg(complex(1.0, 2.0))`, `idg(Float32(x))`,
    // `idg(1.0 + 2.0)`, `idg(-2.5)`, `idg(sqrt(2.0))`, `idg(a < b)`,
    // `idg(if c then 1.0 else 2.0)` -- builds a node that carries no type, so
    // the call site taught its callee nothing and the program died in BL6001
    // after `blade check` passed; binding the same expression to a `let`
    // first worked, because a binding reference is an `IRVar`. Every arm
    // below keeps the discipline above: its operands must THEMSELVES be known
    // here (so every leaf still comes from `CarriedType`), and it answers
    // only where the result type is a fixed function of those operand types
    // -- a scalar (no extent to get wrong), or an operand's own type passed
    // through unchanged. The scalar rules are TypeCheck's (the source the
    // call site's types came from), read on the unit-STRIPPED element: a
    // unit annotation erases at codegen and `unifyParamWithArg` sees through
    // it, so the binding learned is the same element either way. Where
    // `typeOf`'s IR-level rule could disagree with TypeCheck the arm follows
    // TypeCheck, since the specialization must match the value the call site
    // actually passes.
    | IRUnaryOp (op, x) ->
        (match op, exprTypeIfKnown x with
         // Sign and conjugation preserve the operand's type exactly, array
         // or scalar, unit and all.
         | (IRNeg | IRConj | IRNanTest _), Some t -> Some t
         | IRIsNan, Some _ -> Some (IRTScalar ETBool)
         | IRCast (et, _), Some (AnyPrimElem _) -> Some (IRTScalar et)
         | IRNot, Some (AnyPrimElem ETBool) -> Some (IRTScalar ETBool)
         | (IRReal | IRImag), Some (AnyPrimElem ETComplex64) -> Some (IRTScalar ETFloat32)
         | (IRReal | IRImag), Some (AnyPrimElem ETComplex128) -> Some (IRTScalar ETFloat64)
         | IRArg, Some (AnyPrimElem (ETComplex64 | ETComplex128)) -> Some (IRTScalar ETFloat64)
         | IRMath "abs", Some (AnyPrimElem ETComplex64) -> Some (IRTScalar ETFloat32)
         | IRMath "abs", Some (AnyPrimElem ETComplex128) -> Some (IRTScalar ETFloat64)
         | IRMath "abs", Some (AnyPrimElem (ETInt32 | ETInt64 | ETNat32 | ETNat64 | ETFloat32 | ETFloat64 as et)) ->
             Some (IRTScalar et)
         | IRMath _, Some (AnyPrimElem (ETComplex64 | ETComplex128 as et)) -> Some (IRTScalar et)
         | IRMath _, Some (AnyPrimElem ETFloat32) -> Some (IRTScalar ETFloat32)
         | IRMath _, Some (AnyPrimElem (ETInt32 | ETInt64 | ETNat32 | ETNat64 | ETFloat64)) ->
             Some (IRTScalar ETFloat64)
         | _ -> None)
    | IRBinOp (_, op, l, r, _) ->
        (match exprTypeIfKnown l, exprTypeIfKnown r with
         | Some (AnyPrimElem e1), Some (AnyPrimElem e2) ->
             // (min and max keep their operands' type by the rule of `+`)
             (match (match op with IRMath2 ("min" | "max") -> IRAdd | _ -> op) with
              | IREq | IRNeq | IRLt | IRLe | IRGt | IRGe | IRAnd | IROr -> Some (IRTScalar ETBool)
              | IRMath2 _ ->
                  Some (IRTScalar (if e1 = ETFloat32 && e2 = ETFloat32 then ETFloat32 else ETFloat64))
              // `^` is left alone off the all-Float64 case: an integer power's
              // result class is not the plain promotion rule's to state.
              | IRCaret when e1 = ETFloat64 && e2 = ETFloat64 -> Some (IRTScalar ETFloat64)
              // An INTEGER exponent keeps the base's type (formalism 2.4:
              // the exponent of `^` is polymorphic), whatever the base.
              | IRCaret when (e2 = ETInt32 || e2 = ETInt64 || isUnsigned e2)
                             && (match e1 with
                                 | ETInt32 | ETInt64 | ETNat32 | ETNat64 | ETFloat32 | ETFloat64
                                 | ETComplex64 | ETComplex128 -> true
                                 | _ -> false) -> Some (IRTScalar e1)
              | IRCaret -> None
              // typeOf's literal rule: a bare fitting integer literal adapts
              // to an Int32 partner.
              | IRAdd | IRSub | IRMul | IRDiv | IRMod
                    when (e1 = ETNat64 && e2 = ETInt64 && (match r with IRLit (IRLitInt _) -> true | _ -> false))
                         || (e1 = ETInt64 && e2 = ETNat64 && (match l with IRLit (IRLitInt _) -> true | _ -> false)) ->
                  Some (IRTScalar ETNat64)
              | IRAdd | IRSub | IRMul | IRDiv | IRMod
                    when (e1 = ETNat32 && e2 = ETInt64 && (match r with IRLit (IRLitInt n) -> fitsNat32 n | _ -> false))
                         || (e1 = ETInt64 && e2 = ETNat32 && (match l with IRLit (IRLitInt n) -> fitsNat32 n | _ -> false)) ->
                  Some (IRTScalar ETNat32)
              | IRAdd | IRSub | IRMul | IRDiv | IRMod when e1 = ETInt32 && e2 = ETInt64
                                                       && (match r with IRLit (IRLitInt n) -> fitsInt32 n | _ -> false) ->
                  Some (IRTScalar ETInt32)
              | IRAdd | IRSub | IRMul | IRDiv | IRMod when e1 = ETInt64 && e2 = ETInt32
                                                       && (match l with IRLit (IRLitInt n) -> fitsInt32 n | _ -> false) ->
                  Some (IRTScalar ETInt32)
              | IRAdd | IRSub | IRMul | IRDiv | IRMod ->
                  promoteElemType e1 e2 |> Option.map IRTScalar)
         | _ -> None)
    | IRComplex (re, im) ->
        (match exprTypeIfKnown re, exprTypeIfKnown im with
         | Some (AnyPrimElem ETFloat32), Some (AnyPrimElem ETFloat32) -> Some (IRTScalar ETComplex64)
         | Some (AnyPrimElem _), Some (AnyPrimElem _) -> Some (IRTScalar ETComplex128)
         | _ -> None)
    | IRFma (a, b, c) ->
        (match exprTypeIfKnown a, exprTypeIfKnown b, exprTypeIfKnown c with
         | Some (AnyPrimElem ETFloat64), Some (AnyPrimElem ETFloat64), Some (AnyPrimElem ETFloat64) ->
             Some (IRTScalar ETFloat64)
         | Some (AnyPrimElem ETFloat32), Some (AnyPrimElem ETFloat32), Some (AnyPrimElem ETFloat32) ->
             Some (IRTScalar ETFloat32)
         | _ -> None)
    | IRRandAt _ -> Some (typeOf expr)
    // ---- Value-preserving wrappers --------------------------------------
    // A block's value IS its body's; sort, whole-array negate and conjugate
    // keep their operand's shape and element.
    | IRLet (_, _, body) -> exprTypeIfKnown body
    | IRArrayNegate a | IRArrayConjugate a -> exprTypeIfKnown a
    // A TRANSPOSE written inline -- `f(transpose(Q, [0, 1]))` -- carried no
    // type, so a generic callee whose array arguments were all transposes
    // learned nothing about its type variables and the program died in
    // BL6001 after `blade check` passed; binding the transpose to a `let`
    // first worked (a binding reference is an `IRVar`). The rule is
    // TypeCheck's (inferTranspose) and typeOf's: the two slots exchanged,
    // nothing else changed. Answered only over a KNOWN operand whose slots
    // are all plain arity-1 axes -- the one case TExprTranspose is built for
    // across slots, where a dimension number IS a slot number -- and with no
    // array identity, as the let-bound spelling's binding type has none. A
    // VIRTUAL operand (a range) stays unanswered: inferTranspose types its
    // transpose as a STORED array, and `{ at with .. }` would keep the
    // virtual flag (Codex review of the rule).
    | IRTranspose (a, d1, d2) ->
        (match exprTypeIfKnown a with
         | Some (ArrayElem at)
             when not at.IsVirtual
                  && d1 >= 0 && d2 >= 0 && d1 < at.IndexTypes.Length && d2 < at.IndexTypes.Length
                  && at.IndexTypes |> List.forall (fun ix -> ix.Rank <= 1 && ix.Symmetry = SymNone && ix.IxKind = IxKPlain) ->
             let swapped =
                 at.IndexTypes |> List.mapi (fun i ix ->
                     if i = d1 then at.IndexTypes[d2] elif i = d2 then at.IndexTypes[d1] else ix)
             Some (mkArrayLike { at with IndexTypes = swapped; Identity = None })
         | _ -> None)
    // a SUBSET written inline, `f(subset(v, 0, 1..3))`: the transpose's rule, for the same reason
    | IRSubset (a, dim, lo, hi) ->
        (match exprTypeIfKnown a with
         | Some (ArrayElem at)
             when not at.IsVirtual && dim >= 0 && dim < at.IndexTypes.Length
                  && at.IndexTypes |> List.forall (fun ix -> ix.Rank <= 1 && ix.Symmetry = SymNone && ix.IxKind = IxKPlain) ->
             Some (mkArrayLike (subsetArrayType at dim (subsetExtent lo hi)))
         | _ -> None)
    // SET OPERATIONS written inline -- `center(intersect(x, [2.0, 6.0]))` --
    // carry no type, so the call site taught its generic callee nothing and
    // the program died in BL6001 after `blade check` passed; binding the
    // result to a `let` first worked (a binding reference is an `IRVar`).
    // The rule is `gatheredArrayType`'s, which `typeOf` answers too: never the
    // operand's own axis, which would specialize the callee on a length the
    // result does not have.
    | IRSort (a, _) | IRIntersect (a, _) | IRUnion (a, _) | IRUnique a ->
        (match exprTypeIfKnown a with
         | Some (ArrayElem at) -> Some (gatheredArrayType expr at)
         | _ -> None)
    // A conditional answers only when EVERY branch is a known scalar of one
    // element type: an array-valued branch would hand shape monomorphization
    // one branch's extents for a value the other branch may produce.
    | IRIf (_, a, b) -> agreedScalarType [ a; b ]
    | IRMatch (_, cases) when not cases.IsEmpty -> agreedScalarType (cases |> List.map _.Body)
    // An anonymous or plain named RANGE (`idg(0..5)`, `idg(range<I>)`) is the
    // rank-k Int64 array over its own index records -- the spelling IRLift's
    // range hoist already uses. NOT `typeOf`, which answers the PEELED Int64
    // element (the range sits in its IntValued tier). Compound, sparse and
    // symmetric ranges enumerate something other than plain Int64 cells and
    // stay unanswered.
    | IRRange (ixs, _) when not ixs.IsEmpty
                            && ixs |> List.forall (fun ix -> ix.IxKind = IxKPlain && ix.Symmetry = SymNone) ->
        Some (mkArrayLike { ElemType = IRTScalar ETInt64; IndexTypes = ixs; IsVirtual = false; Identity = None })
    | _ -> None

/// The common type of several branch values when every one is a KNOWN scalar
/// of the same element type (read through unit annotations and index tags);
/// None otherwise. Used by `exprTypeIfKnown`'s conditional arms.
and private agreedScalarType (branches: IRExpr list) : IRType option =
    let elems =
        branches |> List.map (fun b ->
            match exprTypeIfKnown b with
            | Some (AnyPrimElem et) -> Some et
            | _ -> None)
    match elems with
    | Some e0 :: rest when rest |> List.forall (fun e -> e = Some e0) -> Some (IRTScalar e0)
    | _ -> None
