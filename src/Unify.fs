// Unification core: the error types, the mutable substitution, occursIn,
// unify, and type schemes' free-variable machinery.
module Blade.Unify

open Blade.Ast
open Blade.IR
open Blade.IRLoopStructure
open Blade.IRStorage
open Blade.IRLift
open Blade.IRMono
open Blade.IRPrint
open Blade.IRValidate
open Blade.Types

// Error Types (public -- consumed by Lowering.fs and Main.fs)

/// Why a type name answers nothing (UnknownTypeName, BL2012).
type UnknownTypeReason =
    /// `isGeneric`: written with type arguments. `candidates`: near spellings.
    | NoSuchType of isGeneric: bool * candidates: string list
    /// A single capital outside every signature.
    | VariableOutsideSignature
    | TypeDeclaredLater of line: int
    | TypeContainsItself

type TypeError =
    | UnboundVariable of string
    /// BL2009. A second top-level `function` declaration reusing a name its
    /// module scope already declared. Without this refusal the later
    /// declaration silently SHADOWED the earlier one, and a call matching the
    /// first signature died with a rank/type mismatch blaming the CALLER.
    /// Same-scope only: a nested `function` desugars to a block-scoped
    /// `let const name = lambda` and never reaches this check, so inner
    /// shadowing of an outer function name stays legal. `firstSite` is
    /// preformatted ("line L, column C"). When clause dispatch lands
    /// (plan-match-statements.md §5 R1), same-name declarations at
    /// compatible-but-distinct signatures become a clause set; everything
    /// else stays refused here.
    | DuplicateFunctionDecl of name: string * firstSite: string
    /// BL2009's other arms: a second top-level declaration of a name the
    /// same NAMESPACE already holds -- a `let`/`static` value (lets and
    /// functions share one namespace), a type (`type`/`struct`/sum type), or
    /// a `Unit` -- in the same module, or a type name another module of the
    /// program already declares. A top-level re-`let` used to pass the checker
    /// and then die in g++ as a redeclaration (the interpreter meanwhile
    /// SHADOWED it, so the two lanes disagreed on what the program meant); a
    /// duplicate `type`/`struct` silently let the last one win. `kind` names
    /// the namespace ("value", "type", "unit"); `firstSite` is preformatted.
    /// `crossModule` carries the module that declared the name first when the
    /// clash spans modules (no producer today: type identity is
    /// module-qualified, D11, so two modules may share a name).
    | DuplicateDecl of kind: string * name: string * firstSite: string * crossModule: string option
    /// An unqualified type / constructor name that two imported modules
    /// both declare (D11, BL2010): `kind` is "type" or "constructor",
    /// `candidates` the qualified spellings (`A.Red`, `B.Red`).
    | AmbiguousImport of kind: string * name: string * candidates: string list
    | TypeMismatch of expected: IRType * actual: IRType
    | ArityMismatch of expected: int * actual: int
    /// BL3002, kernel-apply seam. The WIDTH SCHEMA did not cover the pack
    /// (docs/plan-tuples-vs-arg-packs.md 6c, Design C): a parameter list is a
    /// schema over the pack's flat leaf sequence -- unannotated params consume
    /// one leaf, `Tuple<k>` consumes k -- and the totals must agree. Its own
    /// variant rather than `ArityMismatch` because "expected N args, got M" is
    /// the wrong sentence here: the number that has to move may be the number
    /// of PARAMS, the number of OPERANDS, or an annotation. Replaces the
    /// `else Ok ()` that promised the check was "handled elsewhere" and made
    /// under-arity a silent operand drop (3.4, M2). Payload = whole message.
    | KernelPackArity of message: string
    /// BL3002, subscript seam. More subscripts than the array has coordinates
    /// (`xs(0, 1)` on a rank-1 array), and its element takes no arguments.
    /// dispatchAppOrIndex's array arms each guard on a coordinate count, so
    /// this shape matched none of them and reached the fresh-var catch-all:
    /// `check` passed and g++ was handed `double[...]`. `coords` counts a
    /// rank-k compact group as k.
    | IndexOverApplied of arrayTy: string * coords: int * supplied: int
    /// BL3001, at the argument. A HALO WINDOW handed to a function (named or
    /// a lambda) whose body applies it (`d(w)` with `d(w) = A(w(1)) -
    /// A(w(-1))`, or `<@> d` for a named `d`). A window is neither an array
    /// nor a function (formalism 4.3: only those may reach an applied
    /// parameter); its read `w(o)` exists only in the halo kernel's own body,
    /// where Lowering turns it into a neighbour position and the reach check
    /// (BL4019) judges its offset. Passed on, the read was typed against
    /// nothing (BL6001) or emitted as a call of an integer (BL9002).
    | HaloWindowEscapes of unit
    /// Rank disagreement between a declared parameter and the argument
    /// supplied at a DIRECT application. Raised by dispatchAppOrIndex's
    /// FuncElem arm, which does not unify args against params (see the
    /// comment there); `pos` is 1-based.
    | ArgRankMismatch of pos: int * expected: int * actual: int * expectedTy: string * actualTy: string
    /// BL3001. The ELEMENT-CLASS twin of ArgRankMismatch, from the same
    /// (non-unifying) seam: at a DIRECT application the argument's type and
    /// the parameter's declared type are in different, mutually unreachable
    /// classes (text vs number, bool vs number, struct vs scalar, ...). Only
    /// raised when BOTH sides are already concrete -- an open inference var
    /// on either side declines to be classified, so HM instantiation of a
    /// `T^k` parameter is untouched. `func` names the callee for the message;
    /// `pos` is 1-based.
    | ArgTypeMismatch of pos: int * func: string * expected: string * actual: string
    /// BL3001 too: ArgTypeMismatch's special case for a CONCRETE-ELEMENT caret
    /// parameter (`Float64^2`, dense plain axes) handed a compact-storage
    /// array (SymIdx, AntisymIdx, HermitianIdx, OrbIdx, CompoundIdx, ...). A
    /// call never densifies; the message names the dense reading and `T^k`.
    | DenseCaretCompactArg of pos: int * func: string * expected: string * actual: string
    /// BL1004 (the parser's ill-formed-type-spelling code, which `Float64^r`
    /// gets): a caret on a DECLARED type that names no array -- the head is
    /// itself an array type, or the rank is not a literal. Decided at typecheck
    /// because only there are declarations visible.
    | CaretHeadSpelling of message: string
    | InvalidArrayCapture of varName: string
    | InvalidApplication of funcType: IRType
    | PatternTypeMismatch of pattern: string * expected: IRType
    /// BL3004 too: a constructor pattern naming no known variant (a typo
    /// like `| Sqaure(w)`), or a Capitalized bare binder in a match over a
    /// variant type -- which would silently bind a catch-all variable.
    /// `message` is the full rendered text (known variants, did-you-mean).
    | UnknownConstructorPattern of tag: string * message: string
    /// BL2007. A provider's NATIVE library (libnetcdf) failed to load while
    /// reading store metadata at a `let store = alias.load(path)` site.
    /// Distinct from a missing/unreadable STORE (those keep checkDecl's
    /// silent opaque fallback -- Lowering.tryInvokeProvider owns their
    /// diagnostics): with no library, no store this provider names can ever
    /// resolve in this process, and the fallback would surface as a baffling
    /// element-type mismatch (the defaulted Float64 vs the store's real
    /// element type) at some downstream ascription instead of the cause.
    | ProviderNativeLoadFailure of provider: string * path: string * detail: string
    /// BL2008. A provider REFUSED to resolve the store named at a
    /// `let store = alias.load(path)` site (which is also every
    /// `repo.checkout(...)`, after ProviderDesugar rewrites it into one): the
    /// repo is missing, the ref is typo'd/ambiguous/a deleted tag, the header
    /// is not spec 2, the status is Offline, or the snapshot carries
    /// something this reader refuses by name.
    ///
    /// Sibling of ProviderNativeLoadFailure, one condition over: there the
    /// LIBRARY is unusable, here the STORE is. Both park at the load site
    /// because with no metadata every dim/variable the store binds is
    /// untypeable and the opaque fallback dies far downstream as a baffling
    /// element-type mismatch -- but here the fallback was worse: the refusal
    /// set IS the feature, and `blade check` reported none of it.
    ///
    /// A provider that names its refusals raises
    /// `Types.ProviderResolutionError`; any other failure of the compile-time
    /// metadata read (a missing or unreadable zarr/netcdf/csv store) carries
    /// the provider's own message here too.
    | ProviderStoreUnresolvable of provider: string * path: string * detail: string
    // FIELDS = sprintf args; formatTypeError (TypeEnv.fs) renders each verbatim.
    // Index-type violations (BL4003)
    | IndexTagMismatchNamed of expected: string * actual: string
    | IndexTagMismatchAnon of expected: string
    /// `(e : I)` whose operand is an index value of a DIFFERENT named index
    /// type J: the cast is the door from INTEGERS into I (formalism 3.10), not
    /// a re-tagging of another index space's values.
    | IndexCastForeignTag of target: string * source: string
    /// A subscript whose value is not an index at all (Float, Bool, Complex,
    /// String): formalism 3.10, the subscript judgment's class rule.
    | SubscriptNotIntegral of actual: string
    /// An integer literal subscript (or `(lit : I)`) outside the static
    /// extent it indexes -- known at compile time, so refused there.
    | SubscriptOutOfRange of value: int64 * extent: int64 option * slot: string
    /// A TUPLE subscript into a positional slot (a SymIdx over a compound
    /// S-tuple, say): such slots index FLAT; tuples are SparseIdx keys.
    | SubscriptTupleForm of slot: string
    /// More subscripts than an array has coordinates, or a count that lands
    /// inside an index group: every array takes as many coordinates as its
    /// records span -- k for a rank-k compact group, k * d for a
    /// product-framed one read per dimension -- and an element that is not
    /// itself indexable takes none beyond. Used to fall through to the
    /// dispatch's catch-all, mint a fresh variable, and reach g++ (BL9002).
    | SubscriptArity of arrayTy: string * flat: int * perDim: int * got: int
    /// A per-dimension subscript of a product-framed compact group whose
    /// factor extents are not all static: the d-tuples cannot be folded to
    /// their compound positions.
    | ProductSubscriptNoStaticExtent of slot: string * factor: string
    /// `SymIdx<k, <I1, ..., Id>>` written with a factor that is not a rank-1
    /// dense index type.
    | SymProductFactorNotDense of factor: string
    | IndexTypeArithForbidden of name: string
    | IrrepsIdxArgMismatch of pos: int * expected: string * actual: string
    /// The family-level twin of the above: a direct-application mismatch
    /// where at least one side is the POINT-GROUP block-spec member. Covers
    /// pg-vs-pg and cross-member (irreps is never pg-irreps, any extent).
    | BlockSpecArgMismatch of pos: int * expected: string * actual: string
    // CompoundIdx flat-subscript errors: a compound axis takes k FLAT
    // positional subscripts like SymIdx (B(i,j,t)), not tuple form
    // B((i,j)) -- wildcard/partial forms live in SparseIdx.
    /// Tuple/wildcard form reached a compound axis; not accepted here.
    | CompoundTupleForm of rank: int
    /// Fewer than k subscripts supplied for the rank-k compound axis.
    | CompoundUnderSupplied of rank: int * got: int
    /// More subscripts than the compound axis + trailing dims can consume.
    | CompoundOverSupplied of rank: int * got: int
    // The SparseIdx application-form errors: the one-tuple-per-tabulated-axis
    // rules (validateTabulatedIndex) with wildcard currying (formalism 3.5).
    | SparseBareWildcard of rank: int
    | SparseWildcardArity of rank: int * tupleLen: int
    | SparseAllFree of rank: int
    | SparseOverSupplied of rank: int * got: int
    | SparseNeedsTuple of rank: int
    /// HARD REFUSAL at the OrbIdx storage boundary (docs/plan-orbit-index-types.md
    /// sec. 9, BL4003): a depth >= 2 iterated-wreath class type-checks, but no
    /// allocator/traversal/compact-read/printer/provider path emits it -- legal
    /// type, unavailable storage. `levels` = rendered level list; `where_` = the seam.
    | OrbitStorageUnsupported of levels: string * where_: string
    /// `range<R>` / `Array<T like R>` over a `static struct` whose solution
    /// set cannot be enumerated: the constraints are not closed-form AND the
    /// box is over the table cap (docs/plans/structural/06). BL4020.
    | ConstrainedDomainRefused of name: string * why: string
    /// A wreath subscript at the wrong arity. A depth >= 2 OrbIdx record is ONE
    /// index slot spanning prod(ri) RAW AXES, so `W(i,j,k,l)` presents 4 args
    /// against 1 slot; without this case `dispatchAppOrIndex`'s catch-all would
    /// mint a fresh var and return Ok instead of erroring. `got < axes` is also
    /// PARTIAL read, refused outright: a wreath pool's rows shrink per level,
    /// so no residual class describes a fibre of it.
    | OrbitSubscriptArity of levels: string * axes: int * got: int
    /// `decompact(W, d)` at a `d` other than 0 on a wreath class. Only FULL
    /// decompaction is implemented; the partial/peel lattice
    /// (docs/plan-orbidx-decompaction.md sec. 3) is not built.
    | OrbitDecompactPartial of levels: string * dim: int
    /// reduce()/prodsum() over a wreath pool. Separate from the generic storage
    /// refusal because the REMEDY differs: full decompaction now works, so this
    /// message names it rather than saying the class cannot be touched.
    | OrbitFoldUnsupported of levels: string * op: string
    | RaggedIdxNeedsPrior of func: string
    | IrrepsIdxSpec of detail: string
    | IrrepsIdxSpecFn of func: string * detail: string
    /// The pg-irreps twin of the two above: separate cases since the
    /// trailing "what a spec looks like" sentence differs per block-spec
    /// member, and is the actionable half of the diagnostic.
    | PgIrrepsIdxSpec of detail: string
    | PgIrrepsIdxSpecFn of func: string * detail: string
    /// A `TreeIdx<shape>` whose shape does not resolve to a well-formed
    /// preorder degree sequence -- non-static, non-integer, empty, or a
    /// sequence whose prefix walk does not close. ONE case for both mistakes
    /// (BL4018's RaggedLensMismatch/RaggedLensNotStatic precedent): the
    /// `detail` string, produced at lowering by StaticEval or
    /// `TreeRank.validateDegrees`, is what differentiates them.
    | TreeIdxShape of detail: string
    | TreeIdxShapeFn of func: string * detail: string
    /// A well-formed `TreeIdx<s>` in a position P2 cannot serve. Every USE
    /// refuses in this phase: storage, reads, iteration and folds land in P3-P5.
    /// `where_` names the site, `shape` renders the class -- the
    /// OrbitStorageUnsupported shape verbatim, and it joins BL4003 the same way.
    | TreeIdxUnsupported of shape: string * where_: string
    /// A STATIC tree path that is not a complete root-to-leaf path of its
    /// shape: an out-of-arity child, an over-long path, or one that stops at an
    /// internal node. `detail` is `TreeRank.treeForwardChecked`'s message,
    /// which names the failing STEP rather than reporting a bare bad offset.
    /// Joins BL4003 (the index type is well formed; this READ is out of domain)
    /// -- the OrbitSubscriptArity precedent, one family over.
    | TreeIdxPath of shape: string * detail: string
    /// `Base<_>` outside parameter position. `where` names the site.
    | TagWildcardNotParam of where_: string
    // Symmetry / compact-group violations (BL4004)
    /// Two index slots agree positionally but span a different index
    /// COMPONENT count: a rank-k compact group (SymIdx<k>/AntisymIdx<k>) is
    /// one slot but k dims of Array<T, k>; cell counts can coincide, so no
    /// extent check implies this. Not labelled expected/actual -- `unify`
    /// is symmetric, only `where_` situates the failure.
    | IndexRankMismatch of where_: string * left: string * leftRank: int * right: string * rightRank: int
    | DecompactDimRange of dim: int * totalDims: int
    | DecompactPlainAxis of dim: int
    | DecompactLastSlotOnly of slots: int * slot: int
    | TransposeAxisRange of axis: int * totalDims: int
    | TransposeAxesEqual of axisA: int * axisB: int
    | TransposeWithinGroup of rank: int
    // stack / join shape violations (BL4004)
    | StackNeedsArrays of pos: int * got: string
    | StackShapeMismatch of pos: int * detail: string
    | JoinNeedsArrays of pos: int * got: string
    | JoinDimRange of dim: int * totalDims: int
    | JoinShapeMismatch of pos: int * detail: string
    | StackJoinCompactSlot of op: string * slot: int
    | StackJoinVirtual of op: string * arg: int * reversed: bool
    /// A range with no stored form (several axes, reversed, a window) where a value is kept; `where` names the place (BL4004).
    | RangeKeptVirtual of where: string * range: string
    // subset / split (BL4004). A split is two subsets, so its refusals are theirs.
    /// The surface form is not one of the two spellings (SubsetForms); the message says which it is.
    | SubsetForm of message: string
    | SubsetDimRange of dim: int * totalDims: int
    | SubsetOutOfRange of lo: int64 * hi: int64 * dim: int * extent: int64 option
    | SubsetVirtual of got: string
    /// G67: a map whose KERNEL returns a compact (SymIdx / AntisymIdx /
    /// HermitianIdx) array -- a row map with a packed cell. No lane stores it
    /// (a grouped compact output is not built); refused by name. cell names
    /// the cell's compact slot.
    | RowMapCompactCell of cell: string
    // Unit mismatch (BL3006)
    | UnitMismatch of context: string * left: string * right: string
    // Quantity (nominal unit) violations
    /// BL3010: a function parameter declared with a QUANTITY (nominal unit)
    /// received an argument that does not carry that quantity — bare and
    /// structurally-dimensioned arguments are both rejected; the caller must
    /// ascribe (`x : speed`). `where` names the argument, and the member of a
    /// tuple argument (`argument 1, component 2 (`p[1]`)`); `got` describes
    /// the value's signature.
    | QuantityArgMismatch of where: string * quantity: string * got: string
    /// BL3016: a parameter's index slot and the argument's BOTH carry a
    /// compile-time-literal extent, and they differ. Codegen bakes a literal
    /// parameter extent into loop bounds and result allocations (a symbolic
    /// `Idx<n>` reads `.extents[d]` at runtime instead), so this is an
    /// out-of-bounds read, not a naming disagreement. `dim` is 1-based over
    /// the array's index slots. Raised at BOTH param-vs-arg seams: direct
    /// application (dispatchAppOrIndex) and kernel application
    /// (buildApplyInfo), which is why `pos` says "argument"/"parameter"
    /// rather than naming a call form.
    | ExtentArgMismatch of pos: int * dim: int * expected: int64 * actual: int64
    /// BL3016 (same family): the ASCRIPTION twin of ExtentArgMismatch -- a
    /// value whose literal extent disagrees with the literal extent of the
    /// type it is ascribed to (`let`, an annotated return, a match arm or
    /// block final checked against an expected type), or two `if`/`match`
    /// branches disagreeing with each other. `site` names which. The shared
    /// predicate is TypeCheckSupport.staticExtentClash.
    | ExtentAscribeMismatch of site: string * dim: int * expected: int64 * actual: int64
    /// BL2001. `from M import x` where module M exports no `x`. `exported`
    /// is a short list of names M does export, for the message.
    | ImportNameMissing of modul: string * name: string * exported: string
    /// BL4005 (the aliasing twin of MutArgNotPassable): one root binding is
    /// passed to a `mut` parameter AND to another parameter of the same call,
    /// so the callee's writes through one alias are visible through the other
    /// mid-call -- the Fortran no-alias rule.
    | MutArgAliased of func: string * mutPos: int * otherPos: int * name: string
    /// N16: the binding passed to a `mut` parameter is a module-level/captured
    /// binding the callee also reads or writes DIRECTLY (by name, not through
    /// a parameter) -- the other half of the no-alias rule.
    | MutArgAliasesCalleeGlobal of func: string * mutPos: int * name: string
    /// BL3016 (same family as ExtentArgMismatch, the halo twin): a kernel body
    /// reads an array through a halo window (`A(w(o))`), the halo's declared
    /// inner extent and the array's extent on that slot are BOTH compile-time
    /// literals, and they differ. The window walk is bounded by the DECLARED
    /// extent, so an oversized halo reads past the array's allocation and an
    /// undersized one silently emits fewer windows -- a wrong answer with no
    /// symptom. `dim` is 1-based over the indexed array's slots.
    | HaloExtentMismatch of declared: int64 * dim: int * targetName: string * actual: int64
    /// BL4019: a window read `A(w(o))` whose LITERAL offset `o` lies outside
    /// the halo's declared offset set (`halo<I, [-1, 0, 1]>` read at `w(2)`).
    /// The interior is shrunk for the DECLARED reach only, so such a read
    /// lands past the array's pool at the boundary -- silently in the
    /// compiled lane, as a BL8003 panic in the interpreter (a latent
    /// differential red; docs/plans/structural/02 section 1.5). A computed
    /// offset is not judged here (fail-open, as loops/080 relies on).
    | HaloOffsetOutsideSet of offset: int * declared: int list * targetName: string
    /// BL3016 (same family, the co-iteration twin): two operands of one
    /// elementwise zip -- `A + B`, `zip(A, B) <@> k`, `method_for(zip ..)` --
    /// carry DIFFERENT compile-time-literal extents on the shared axis. The
    /// shared iteration record comes from the FIRST operand, so the walk runs
    /// the first operand's extent over every operand's storage: the shorter
    /// one is read past its allocation, silently, with no broadcast anywhere
    /// in the language to justify it. `pos` is the offending operand, 1-based.
    | ZipExtentMismatch of pos: int * expected: int64 * actual: int64
    /// BL3016 (same family, the ABSTRACT-PARAMETER twin of ZipExtentMismatch):
    /// a callee's body co-iterates two of its parameters, and this call passes
    /// them arrays whose shared-axis extents are different compile-time
    /// literals.
    ///
    /// ZipExtentMismatch catches the disagreement AT the zip, but only when
    /// both extents are literals there. Through abstract `T^1` parameters they
    /// are not: the body sees two rank-1 arrays with no extents to compare, so
    /// nothing was checked, and the extents only become concrete here, at the
    /// call. That is the whole hole -- `addup(q6, p3)` on a body that zips its
    /// two parameters typechecked clean and walked q's 6 cells over p's 3-cell
    /// allocation, in both lanes. The obligation rides
    /// `SharedTables.FuncCoIterObligations`, derived from the callee's body.
    /// `posA`/`posB` are 1-based ARGUMENT positions in this call.
    | CoIterArgExtentMismatch of callee: string * posA: int * posB: int * extA: int64 * extB: int64
    /// BL3016 (the one-sided twin of CoIterArgExtentMismatch): a callee's body
    /// co-iterates one of its abstract parameters with an array whose extent is
    /// already CONCRETE there -- `wsum(a: T^1) = reduce(zip(a, weights3) ..)`.
    /// The zip has one literal and one abstract side, so `zipHeadClash`'s
    /// literal-vs-literal rule does not fire, and the walk (bounded by operand
    /// 1) ran the argument's extent over the concrete array's storage. The
    /// body's literal rides `FuncCoIterObligations` alongside the parameter
    /// positions; `pos` is the 1-based ARGUMENT position in this call.
    | CoIterBodyExtentMismatch of callee: string * pos: int * argExt: int64 * bodyExt: int64
    /// BL3016 (the KERNEL-APPLICATION twin of the two cases above): a kernel's
    /// body co-iterates its parameters and the operands this `<@>` hands them
    /// have different literal extents on the shared axis. `owner` is already
    /// quoted/described (`the kernel 'cov'`, `this kernel`); `posB = None` means the
    /// partner is an array the body fixes, of extent `extB`.
    | CoIterKernelExtentMismatch of owner: string * posA: int * posB: int option * extA: int64 * extB: int64
    /// BL3027 (the NOMINAL half of the co-iteration obligation, the call-site
    /// twin of `TypeLower.zipHeadClash`'s "DIFFERENT index types" refusal): a
    /// body co-iterates two of its parameters (or one with an array it fixes)
    /// and the call -- or the kernel application -- hands them fibers over two
    /// different NAMED index types of equal extent. The extent obligation
    /// cannot see it (the walk is in bounds), and the parameters' own records
    /// are unnamed, so nothing else compares the names. `what` names the two
    /// sides (`arguments 1 and 2 of 'cov'`), `owner` the body.
    | CoIterIndexMismatch of what: string * owner: string * tagA: string * tagB: string * extent: string
    /// BL3016 (same family, the provider-ascription twin): a `let` annotation
    /// or `:` ascription on a PROVIDER READ names a compile-time-literal
    /// extent on some index slot and the read's own type names a different
    /// one. Wherever two extents can come from DIFFERENT places, this compiler
    /// already has a check saying so -- param vs argument, operand vs operand,
    /// halo vs target, literal vs annotation. The provider read is the one
    /// such seam that had none. The store fixes the ALLOCATION (codegen bakes
    /// the file's real shape into the buffer and the reader loop) while the
    /// annotation fixes the TYPE every later index expression compiles
    /// against -- and the read arm passes the operand's type through
    /// unchanged, so nothing reconciled them. `dim` is 1-based over the
    /// array's index slots; `provider` is the registry name for the message.
    | ProviderReadExtentMismatch of provider: string * dim: int * annotated: int64 * actual: int64
    /// BL3011: a quantity name used inside unit algebra (`Unit x = speed * m`)
    /// or as the RHS of another quantity (`Unit q: speed`). Quantities are
    /// TERMINAL: the nominal layer is exactly one level deep.
    | QuantityTerminal of quantity: string * declName: string
    /// BL3015: a name on the RHS of a `Unit` declaration that resolves to
    /// neither a declared unit nor a built-in scale constant. `candidates`
    /// holds near-miss spellings already in scope, for the message.
    | UnknownUnitName of name: string * declName: string * candidates: string list
    /// BL2012: a type name (an alias's body, a field, a parameter, an
    /// annotation) that no declaration above it, import or type variable answers.
    | UnknownTypeName of name: string * why: UnknownTypeReason
    // Parameter defaults (BL3012)
    /// A required (default-less) parameter follows a defaulted one: defaults
    /// are TRAILING (classic rule), or omitted-argument calls would be
    /// ambiguous. `func` is "<lambda>" for anonymous lambdas.
    | DefaultParamOrder of func: string * requiredParam: string * defaultedParam: string
    /// A parameter's default expression references another DEFAULTED
    /// parameter. Defaults may reference the required parameters only —
    /// they evaluate left-to-right at call entry with just the required
    /// arguments bound.
    | DefaultParamScope of func: string * param: string * referenced: string
    /// BL3012, call site. A default is spliced into the call as surface
    /// syntax, and a free name it reads resolves THERE -- so when the caller
    /// has a parameter or local of the same spelling, the default silently
    /// read that instead of the declaration-site binding (`function f(x =
    /// k)` from `function g(k) = f()` returned g's argument). The splice
    /// compares binding identities (SharedTables.FuncDefaultCaptures) and refuses.
    | DefaultParamShadowed of func: string * param: string * name: string
    // Factory quantity slots
    /// BL3013 (declaration): two DEFAULTED params of one function carry the
    /// SAME quantity nominal. By-nominal argument routing needs each quantity
    /// to name exactly one slot, so this rejects at the declaration even if
    /// the function is never called.
    | FactoryDupQuantityDecl of func: string * quantity: string * param1: string * param2: string
    /// BL3014 (call site): one quantity slot received two arguments -- two
    /// tagged args with the same nominal, or a tagged arg targeting a slot
    /// already claimed by the positional prefix.
    | FactoryDupFill of callee: string * quantity: string * slot: string
    /// BL3014 (call site): a quantity-tagged trailing argument matches none
    /// of the callee's quantity slots. `candidates` names the slots it has.
    | FactoryUnknownTag of callee: string * quantity: string * candidates: string list
    /// BL3014 (call site): an untagged (positional) trailing argument appears
    /// AFTER a quantity-tagged one -- its slot would be a guess.
    | FactoryAmbiguousMix of callee: string * pos: int
    // Invalid builtin/intrinsic argument (BL3007)
    | IntrinsicBindArrayFailed of op: string
    | IntrinsicNeedsArray of op: string
    | IntrinsicNotComplex of name: string
    | IntrinsicNeedsNumeric of name: string
    | AbsNeedsNumericScalar of got: string
    | IntrinsicComplexScalarOnly of name: string
    | IntrinsicNeedsComplex of name: string * got: string
    | ComplexArity of got: int
    /// BL3019. An explicit numeric cast (`Float32(x)`, `Int64(floor(x))`)
    /// refused: complex source into a real/int target, a float->int cast
    /// without the rounding visible at the cast site, a non-numeric operand,
    /// an operand whose type is not yet known, or a wrong arity. Payload is
    /// the complete message.
    | InvalidCast of message: string
    /// BL3020. Ordinary arithmetic or a comparison mixes an integer with a
    /// float/complex (or two widths of one class, neither a literal), or an
    /// integer value meets a float position: formalism 2.4 converts nothing
    /// implicitly -- `1` is an Int64, `1.0` a Float64, and the conversion is
    /// spelled with the type in call position. Payload is the complete message.
    | ImplicitNumericMix of message: string
    /// BL3021. A `match` whose scrutinee is a SPECIALIZATION INDEX --
    /// `arity(p)` over a pack param, or `rank(p)` over an abstract/caret
    /// param -- selects its arm when the specialization is cloned, not at
    /// runtime, so every arm must be statically decidable: unguarded integer
    /// literals plus at most one catch-all. `scrutinee` is the intrinsic as
    /// written; `offender` is a clause naming the arm that cannot be decided.
    | SpecIndexMatchNotStatic of scrutinee: string * offender: string
    | ReduceEmptyArray of extent: int64
    | ProdsumExtentMismatch of a: int64 * b: int64
    | GramNeedsRank2 of leftRank: int * rightRank: int
    /// A gram operand whose two dimensions arrive as ONE compact rank-2
    /// group (SymIdx / AntisymIdx / HermitianIdx storage, e.g. a gram
    /// result): the dims SUM is 2 but there is no second slot to read the
    /// contracted extent from. `side` names the offender as a subject-verb
    /// clause ("the left operand carries", "both operands carry").
    | GramCompactOperand of side: string
    | ArrayLitLength of got: int * expected: int64 * axisTag: string option
    /// An array literal checked against a COMPACT index group (SymIdx /
    /// AntisymIdx / HermitianIdx, rank >= 2): ONE axis whose stored cells
    /// are a left-justified simplex (rows of length n, then n - i0 -
    /// strict, ...; `canon_left_justify`, the allocator's DFS order). `idx`
    /// = group, `shape` = expected skeleton, `where_` = disagreeing
    /// position, `detail` = what was found.
    | CompactLitShape of idx: string * shape: string * where_: string * detail: string
    /// A HermitianIdx literal whose DIAGONAL cell carries a non-zero
    /// imaginary part: A(i,i) = conj(A(i,i)) forces the diagonal real, and
    /// the stored cell is read unconjugated at (i,i). `where_` locates the cell.
    | HermitianLitDiagComplex of where_: string
    /// A ragged array LITERAL whose row lengths disagree with the lens its
    /// closed `RaggedIdx<lens>` annotation names. Nothing derives the shape
    /// from the lens -- construction bakes `_lens`/`_offsets` from the
    /// literal's own nesting -- so the annotation and the array it annotates
    /// would describe different shapes.
    | RaggedLensMismatch of lensName: string * declared: string * actual: string
    /// The same seam, one step earlier: the lens a closed `RaggedIdx<lens>`
    /// names is not a compile-time value, so there is nothing to check the
    /// literal against and nothing construction could honour.
    | RaggedLensNotStatic of lensName: string
    | ObjectForKernel of got: string
    | ChainOpNeedsMethodFor of leftDesc: string
    | ChainOpBadKernel of rightDesc: string
    | ChainOpUndecidable of leftDesc: string * rightDesc: string
    | CommContradictsBody of param1: string * param2: string
    // `where comm(p1, p2)` on a body the checker DISPROVES by a concrete
    // counterexample (Deduce.checkSwapLaw): the witness is rendered
    // "f(a, b) = u but f(b, a) = v". Same code as CommContradictsBody (BL4013).
    | CommContradictsWitness of param1: string * param2: string * witness: string
    // `where comm(p1, p2)` / `anticomm` over parameters that bind values of
    // unlike rank (a cell and a row): exchanging them is not a call the kernel
    // takes, so there is no law to hold. Same code (BL4013).
    | ClaimOverUnlikeRanks of clause: string * param1: string * rank1: int * param2: string * rank2: int
    // `where anticomm(p1, p2)` on a body disproved the same way: a point where
    // f(b, a) is not -f(a, b) (Deduce.checkSwapLaw, negate = true).
    // Same code (BL4013).
    | AnticommContradictsWitness of param1: string * param2: string * witness: string
    // `where anticomm(p1, p2)` on a body whose DIAGONAL is not 0: strict
    // `AntisymIdx` storage has no diagonal cell and answers every (i, i) read
    // with 0, so the clause asserts f(a, a) = 0 -- which the sign law alone
    // does not force (f(a, a) = -f(a, a) also holds at Int64.MinValue under
    // wrap), and a body can obey the law off the diagonal and lie on it.
    // Same code (BL4013).
    | AnticommDiagonalNonzero of param1: string * param2: string * witness: string
    | AntisymmContradictsBody of param1: string * param2: string
    // The Hermitian third of the pair-swap contradiction family: the body
    // provably CONJUGATES under the swap (f(y,x) = conj(f(x,y)), deduced
    // PConj) over complex elements, so both the identity mirror comm
    // licenses and the sign mirror anticomm licenses answer mirrored
    // reads wrong. Only minted when the pair's element type is provably
    // complex -- over reals conj is the identity and the same body is
    // genuinely symmetric.
    | CommContradictsConjBody of param1: string * param2: string
    | AntisymmContradictsConjBody of param1: string * param2: string
    | AntisymMapNotOdd of param: string * proved: string
    | HermitianMapNotReal of param: string
    // The wreath-tie analog of AntisymMapNotOdd (IRLoopStructure.deduceWreathTie
    // condition 6): a comm/anticomm tie over an input class with a '-'
    // INNER level needs the kernel provably sign-odd in every tied argument;
    // the deduction says `param` is `proved` instead. `levels` renders the class.
    | WreathTieKernelNotOdd of param: string * proved: string * levels: string
    // `where ... omp` on a FOLD kernel (reduce's 2nd arg) needs a reorder
    // licence: chunking hands different associations to different threads,
    // so the kernel needs commutative AND associative. `comm(a, b)` declares
    // the first (cross-checked by CommContradictsBody); a recognised builtin
    // body (`a+b`/`a*b`/`a&&b`/`a||b`) supplies both. Neither present =
    // refuse rather than silently emit a serial loop. `kernelDesc` names it.
    | FoldOmpNeedsLicense of kernelDesc: string
    | PlaceholderNeedsAllBound of got: int * total: int
    | GroupKeysRank1 of unit
    /// BL3017: a `group_keys` result reached a position other than its own
    /// `let` RHS or a `group_by` grouping slot. The value is NAME-KEYED, not
    /// a value: `genGroupKeysBinding` puts the whole CSR structure in C++
    /// locals suffixed off the BINDING name (`<n>__ngroups`, `<n>__offsets`,
    /// `<n>__perm`) and hands the binding itself a `void*` sentinel, so
    /// `genGroupByBinding` can only find the state under the exact name the
    /// keys were bound to. Any indirection -- an alias, a tuple, a parameter
    /// -- used to emit C++ referencing suffixed symbols that were never
    /// declared. `what` names the offending expression, `pos` the position.
    /// TypeCheck's same-gk co-iteration check already ASSUMES this invariant
    /// (it compares gk operands by binding NAME); this enforces it.
    | GroupKeysEscapes of what: string * pos: string
    /// BL3017's other half (deep review R7): a GROUPED value -- a `group_by`
    /// result, a per-group map of one, or one of its rows -- leaving its
    /// grouped type: a function's return value, a non-row-kernel lambda's,
    /// a plainly annotated binding or assignment, a struct field. Its row
    /// lengths live in the grouping's side state, which none of those carry
    /// (it died in g++, BL9002). `what` names the position.
    | GroupedValueEscapes of what: string
    /// Deep review R1 (D11 leftover): a provider load synthesizes C++ GLOBAL
    /// type names (`<b>__vars`, `<b>__dims`, `<b>_cols`, one alias per store
    /// axis) that are not module-qualified; a second origin of one name --
    /// another module's load, or a declaration emitted bare -- passed check
    /// and died in g++ (BL9002, a redefinition). BL2009's family.
    | ProviderTypeClash of name: string * kind: string * binding: string * site: string * other: string
    // The grouping ACCESSORS (`group_bucket`, `extents`) take a gk by NAME, for
    // the same reason BL3017 exists -- the state is reachable only through the
    // binding. These two are the accessor-side argument checks, raised during
    // inference (the accessor cannot even be TYPED without a resolved grouping);
    // BL3017's post-zonk sweep is what catches a gk escaping anywhere else.
    | GroupingNeedsName of intrinsic: string * got: string
    | GroupBucketNotGrouping of got: string
    /// `group_by`'s second argument is not a grouping (gap G573): the key
    /// ARRAY itself, a parameter, any other value. `keys` is its spelling when
    /// it is a name. Raised by the post-zonk sweep `collectNonGroupings`.
    | GroupByNotGrouping of keys: string option
    | CumulantOrderPositive of order: int
    | CumulantOrderExceeds of order: int * carried: int
    | CumulantNeedsDist of got: string
    | DistOrderDisagree of op: string * leftOrder: int * rightOrder: int
    | DistNotIndependent of op: string * source1: string * source2: string * steering: string
    | DistOpUndefined of left: string * right: string
    | EnumIdxMixedKinds of name: string * problem: string
    | EnumIdxUnknownLabel of enumName: string * label: string * available: string list
    | ImplMissingMethods of iface: string * typeName: string * methods: string
    // <|:> allocated-fallback operand violations (BL3007)
    | FallbackNeedsArrays of leftDesc: string * rightDesc: string
    | FallbackSymmetricLeft of unit
    | FallbackRightNotDense of what: string
    | FallbackRankMismatch of leftRank: int * rightRank: int
    // Struct construction (BL3008)
    | StructFieldDuplicate of structName: string * field: string
    | StructNoField of structName: string * field: string
    /// Field ACCESS (`v.w`, `v.w(i)`) naming a field the struct does not
    /// declare -- BL3018, not BL3008's constructor-side twin above. The two
    /// are separate codes because they fail at opposite ends: a constructor
    /// has the full field list in hand and always refused, while an ACCESS
    /// used to degrade to a fresh type variable, so the program typechecked
    /// and the mistake surfaced (if at all) as an unrelated codegen refusal
    /// against an array of unknown extent. `available` is the declared field
    /// list in declaration order; `steering` is optional extra guidance
    /// (empty when there is none) -- e.g. a provider `<mod>__vars` access
    /// whose name is really filed under the sibling `<mod>__dims`.
    | StructFieldUnknown of structName: string * field: string * available: string list * steering: string
    /// BL3018 too: a field read `v.f` whose object is a value of a type without
    /// fields (a number, an array, a tuple, a function, a sum type).
    /// `receiver` says what it is, `advice` what to write instead ("" for none).
    | FieldOfNonStruct of field: string * receiver: string * advice: string
    | StructSpreadBase of structName: string
    | StructSpreadNotStruct of structName: string * got: string
    | StructSpreadRedundant of structName: string
    | StructMissingField of structName: string * field: string
    | StructFieldType of structName: string * field: string * expected: string * actual: string
    | UnknownStructType of name: string
    | StructBoundScope of structName: string * field: string * bad: string
    /// `static struct S` declares that every field is statically evaluable;
    /// this field's type is not. `why` names the offending shape.
    | StaticStructField of structName: string * field: string * why: string
    /// A bounded primitive whose bounds cross: `min=` above `max=`, decided
    /// statically. `where_` locates it ("struct R, field 'm'", "let x", ...).
    | BoundsInverted of where_: string * lo: string * hi: string
    /// A `min=`/`max=` bound applied to an AGGREGATE. `TyBounded` is the
    /// bounded PRIMITIVE node; `boundedConjuncts`'s guards compare against
    /// the annotated value, which arrays/tuples/structs/arrows have no
    /// answer for. `where_` locates it, `noun`/`subject` describe what.
    | BoundsOnAggregate of where_: string * noun: string * subject: string
    // Rank deduction violation (BL3009)
    /// A value flowed into a position demanding rank >= k (stage-2 rank
    /// deduction LOWER BOUND, max-joined across the body's uses) but
    /// resolved shallower. Dedicated case (not `Other`/BL3999) so `needed`
    /// stays machine-readable; `got` is the rendered actual. Distinct from
    /// `IndexRankMismatch`/BL4004 (component-rank WITHIN a slot).
    | RankBoundViolation of needed: int * got: string
    /// BL3001. A generic parameter variable the BODY settled as a scalar
    /// (`function gt0(a: T, b: T) -> Bool = a > b`: the comparison is "T with
    /// element Bool", and the declared `-> Bool` makes that a scalar, so `T`
    /// is one) met an array. Accepting it truncated the elementwise result to
    /// one value (formalism 6.1: comparison is elementwise at every rank).
    | ScalarPinnedArray of got: string
    /// BL3001. A declaration's type variable WRITTEN `T^0` (a declared scalar,
    /// design-finding note 5, the owner's ruling of 2026-12-19) is returned an
    /// array: the refusal a concrete `-> Float64^0` draws. Carries the
    /// variable's name and the rendered actual.
    | DeclaredScalarArray of name: string * got: string
    /// BL4003. A RANGE used as a subscript (`A(1..3)`): a slice, which is
    /// planned but not built. Carries the slot's rendered index type.
    | SubscriptIsArray of slot: string
    /// BL4003. A value of an integer EnumIdx type is a KEY represented as its
    /// position (D2); a use that would compute on it and still call the
    /// result a value of the type (a kernel parameter typed before it met the
    /// type, a fold, an array cast, a display) has no faithful reading.
    /// Carries the whole sentence.
    | EnumKeyObserved of message: string
    /// BL4003. A literal integer KEY subscripting an integer-valued EnumIdx
    /// slot that is not one of the type's keys (the D2 ruling: an integer
    /// EnumIdx subscript is a key, mapped to its ordinal like a string label).
    | EnumIdxUnknownKey of enumName: string * key: int64 * available: string list
    // Constraint / where-clause violations (BL4001)
    | StructWhereNotBool of structName: string * got: string
    | StructWhereError of structName: string * inner: string
    | WherePredicateUnannotated of owner: string * func: string
    | PplConstraintNeedsImport of func: string * bare: string
    | UnknownWhereConstraint of func: string * name: string * vocab: string
    // Static-evaluation requirement (BL4002)
    | DistOrderCompileTime of func: string
    // Mutability violations (BL4005)
    | ImmutableStaticAssign of name: string
    | MutParamNotArray of func: string * param: string
    /// An assignment whose TARGET the callee may not write through. Carries its
    /// own reason because the two shapes it covers fail for different causes:
    /// rebinding a whole array (which names a new array instead of writing the
    /// old one's storage), and writing through an index/field into a binding
    /// that never granted write permission.
    | MutAssignRefused of target: string * reason: string
    /// A call-site argument handed to a `mut` parameter without the write
    /// permission that parameter implies (formalism 2.7: only `let mut`
    /// is mut-passable). `got` renders what was actually passed.
    | MutArgNotPassable of func: string * argIndex: int * got: string
    /// A closure that shares a REBOUND local binding with the scope defining
    /// it (by reference: copying it would split one variable into two) used
    /// where it could outlive that scope. `what` names the closure, `captured`
    /// the rebound binding, `pos` completes "... cannot be used <pos>".
    /// TypeCheckValidate.collectMutCaptureEscapes.
    | MutCaptureEscapes of what: string * captured: string * pos: string
    // Mutual-group binding / constraint violations (BL4006)
    | MutualBindJointly of typeName: string * describe: string * lowerNames: string
    | MutualDirectElementsOnly of describe: string
    | MutualMixedGroups of unit
    | MutualDuplicateMember of describe: string
    | MutualIncompleteAnnotation of describe: string
    | MutualJointAnnotationOnly of describe: string
    | MutualParamMemberType of func: string * param: string * memberName: string
    | MutualBindTuple of names: string
    | MutualReturnTupleElements of describe: string
    | StructFieldMutualType of structName: string * field: string * memberName: string
    | MutualMemberDupGroup of memberName: string
    | MutualMemberNotStruct of memberName: string * name: string
    | MutualMemberBadAlias of memberName: string * got: string
    | MutualUnknownField of memberName: string * field: string * structName: string
    | MutualScalarBare of memberName: string * field: string
    | MutualStructNeedsField of memberName: string
    | MutualUnknownIdent of name: string
    | MutualUnsupportedExpr of unit
    | MutualConstraintNotBool of groupId: string * got: string
    | MutualConstraintError of groupId: string * inner: string
    // Provider (import/read/write/stream) argument errors (BL3007 / BL2003)
    | ProviderStreamNeedsVar of alias: string
    | ProviderReadWindowBounds of alias: string * lo: int64 * hi: int64 * n: int64
    | ProviderReadWindowLiteralExtent of alias: string
    | ProviderReadWindowPacked of alias: string
    | ProviderReadWindowNeedsVar of alias: string
    | ProviderReadWindowArgs of alias: string
    | ProviderWriteNeedsArray of alias: string
    | ProviderWriteNamedBinding of alias: string
    | ProviderWriteArgs of alias: string
    /// `alias.write(...)` written anywhere but a module-level `let` binding.
    | ProviderWriteModuleScope of alias: string
    | ProviderImportByModule of suggestion: string * providers: string
    | ProviderNoSelectiveImport of pname: string
    // ---- The BL3999 split (deep review #49, 2026-10-26). Each family
    // below used to be an `Other` message under the catch-all BL3999; the
    // case now names its code. The payload is the finished message.
    /// BL3007: a builtin, intrinsic or provider verb was given an argument it cannot take.
    | BuiltinArgErr of string
    /// BL3002: the wrong number of arguments or subscripts.
    | ArgCountErr of string
    /// BL3001: a value of the wrong kind in a typed position.
    | TypeMismatchErr of string
    /// BL3003: an application the callee cannot take.
    | InvalidApplicationErr of string
    /// BL3004: a pattern that cannot match the value's shape.
    | PatternErr of string
    /// BL3006: same dimensions, different magnitudes, where no conversion is inserted.
    | UnitMagnitudeErr of string
    /// BL3016: two extents that must agree do not.
    | ExtentErr of string
    /// BL2002: a store axis path (`store.index.dim`) that names nothing.
    | UnknownAxisPathErr of string
    /// BL2002: `alias.name` where `alias` is an imported module without that member.
    | UnknownMemberErr of string
    /// BL2001: an unbound name whose place says what the user meant by it (a
    /// module that is not imported, a named argument).
    | UnboundNameErr of string
    /// BL4001: a declared constraint that is violated or cannot be enforced.
    | ConstraintErr of string
    /// BL4002: a `let static` that does not evaluate at compile time.
    | StaticEvalErr of string
    /// BL4003: an index-type declaration or use that breaks the index-type rules.
    | IndexTypeErr of string
    /// BL5100: an operation the dist (cumulant) algebra does not define.
    | DistAlgebraErr of string
    /// BL9001: a compiler invariant failed during type checking.
    | InternalErr of string
    /// BL3024: one generic type variable (or caret rank claim) bound two incompatible ways.
    | GenericVarErr of string
    /// BL3024 too: a call gives the spellings of one letter (`T`, `T^0`, `T^k`) two element types. It names what
    /// disagrees, so the call's judgment keeps it, where a caret's rank claim is an argument's plain mismatch.
    | LetterElementErr of string
    /// BL3025: a reduce / prodsum / reduction-join form the fold rules refuse.
    | ReductionFormErr of string
    /// BL3026: an operation that would read compact (SymIdx / AntisymIdx / HermitianIdx) storage wrongly.
    | CompactStorageErr of string
    /// BL3027: co-iterated or elementwise operands over different index spaces.
    | IndexSpaceErr of string
    /// BL3028: a value the type needs at compile time is only known at run time.
    | StaticValueErr of string
    /// BL3029: an ill-formed `Chunked<..>` / segments / files / ungroup declaration or use.
    | SegmentedDomainErr of string
    /// BL3030: an ill-formed `let rec` recursive array definition.
    | RecArrayFormErr of string
    /// BL3031: an ill-formed `halo<..>` window or window read.
    | HaloFormErr of string
    /// BL3032: a wildcard `_` where no wildcard is meaningful.
    | WildcardErr of string
    /// BL3033: a construct that is planned but not built yet.
    | NotYetSupportedErr of string
    /// BL3034: a `where` clause on a declaration it cannot apply to.
    | WhereClauseErr of string
    /// BL3035: an array read with `[]` (an array is subscripted with `()`).
    | ArrayBracketErr of string
    /// BL3036: a tuple or a pack read with `()` (its components are read with `[]`).
    | TupleParenErr of string
    /// BL3039: a dimension with no content written in the source (`0..0`, a
    /// reversed static range, an index extent that folds to 0, an empty
    /// literal `[]`; design-finding note 4, G615).
    /// `c1 @>> c2` whose sides are not two applications of one method loop; `why` says which (BL3045).
    | ComposeMethLoops of why: string
    | EmptyDimensionErr of string
    /// BL3040: the constraints of a static struct admit no cell of its box
    /// (G537, the owner's ruling of 2026-12-20).
    | EmptyStructDomainErr of string
    /// BL3041: a value whose scale nothing writes: an unannotated parameter met a quantity at another scale
    /// of its unit (decision G769, 2026-12-27). The two units, and the binding, as they are shown.
    | ResultUnitUnwritten of param: string * other: string * binding: string
    /// BL3041 too: a value of such a scale meets a bare number (`(x + h) > 3.0`), which no annotation further up can
    /// give a unit. The two units.
    | BareNumberUnscaled of param: string * other: string
    /// BL3041 too: such a value goes into a place that writes no unit (a struct's field, a cell), which would drop its
    /// scale. The two units, and the place.
    | UnitlessPlace of param: string * other: string * place: string
    /// BL3043: the `where` clause of a static struct reads an unsigned field or
    /// static whose values Int64 does not hold (decision G827).
    | UnsignedPastInt64Err of string
    | Other of string

/// A compile error with source location and context stack
type CompileError = {
    Error: TypeError
    Span: Span
    Context: string list  // e.g., ["in function 'foo'"; "in let binding 'x'"]
    /// BLxxxx diagnostic code when the raiser knows it (elaborators, index
    /// validation). None = derive from the TypeError variant at render time.
    Code: string option
}

type TypeResult<'T> = Result<'T, TypeError>

// 1. Unification Infrastructure

/// Two elements of one numeric class (int / float / complex), or equal.
let sameNumericClass (a: ElemType) (b: ElemType) : bool =
    let cls = function
        | ETInt32 | ETInt64 | ETNat32 | ETNat64 -> 0
        | ETFloat32 | ETFloat64 -> 1
        | ETComplex64 | ETComplex128 -> 2
        | _ -> -1
    a = b || (cls a >= 0 && cls a = cls b)

/// May a literal of natural element `lit` (Int64 for `1`, Float64 for
/// `1.0`) stand for a `target`? Within its class at any width, and a float
/// literal as a complex (the exact real embedding); an integer literal is
/// never a float or a complex (formalism 2.4 -- the decimal point is the type).
let literalMayMean (lit: ElemType) (target: ElemType) : bool =
    sameNumericClass lit target
    || ((lit = ETFloat32 || lit = ETFloat64) && (target = ETComplex64 || target = ETComplex128))

/// The type of `VType(e)` for an `e` of (resolved) type `t`: `t` with its
/// ELEMENT replaced by `target` -- shape, rank, index types (symmetry
/// included) and units kept (formalism 2.4: a cast converts the value type
/// only). A Nat / index-tagged scalar reads out as the plain integer. None
/// while `t`'s shape is still open (a variable), or for a non-numeric shape.
let rec elemCastResultType (t: IRType) (target: ElemType) : IRType option =
    match t with
    | IRTUnitAnnotated (inner, u) ->
        elemCastResultType inner target |> Option.map (fun r -> IR.unitAnnotate r u)
    | IRTScalar _ | IRTNat _ | IRTIdxTagged _ -> Some (IRTScalar target)
    | ArrayElem arr ->
        let elem =
            match IR.getUnits arr.ElemType with
            | Some u -> IRTUnitAnnotated (IRTScalar target, u)
            | None -> IRTScalar target
        Some (mkArrayLike { arr with ElemType = elem; Identity = None; IsVirtual = false })
    | _ -> None

/// Mutable substitution mapping inference variable IDs to resolved types.
type Subst() =
    let mutable map : Map<int, IRType> = Map.empty
    let mutable nextId = 10000  // High start avoids collision with IRBuilder IDs
    let mutable typeVarScope : Map<string, IRType * int> = Map.empty
    let mutable arityConstraints : Map<int, int> = Map.empty
    /// Inference vars minted for value-position literals (`1`, `2.0`,
    /// `true`). ElemType is the literal's *default* type when unpinned (so
    /// `let x = 1` stays Int64) and its *kind* for the no-narrowing bind
    /// guard in `unify`. Parallels `arityConstraints`.
    let mutable literalDefaults : Map<int, ElemType> = Map.empty
    let mutable wideDefaultVars : Set<int> = Set.empty
    let mutable knownTypeVarNames : Set<string> = Set.empty
    /// The declarations around the one in scope, innermost first: their type variables' names and what each spells.
    let mutable enclosingTypeVars : (Set<string> * Map<string, IRType * int>) list = []
    /// IDs of type variables HM-polymorphic at a function boundary:
    /// preserved by zonking (not defaulted to Float64) so IR-phase HM
    /// monomorphization can substitute at call sites. Populated lazily as
    /// LookupOrCreateTypeVar mints IDs for prescanTypeVarNames names.
    let mutable polymorphicIds : Set<int> = Set.empty
    /// Minimum-rank lower bounds on inference vars (stage-2 deduction): the
    /// var must resolve to rank >= k. Populated at direct-application seams
    /// from callee parameter ranks (max-joined), propagated on var->var
    /// binds, validated when the var meets a concrete type (unify).
    /// Parallels arityConstraints, the EXACT-rank pin `T^k` uses.
    let mutable rankLowerBounds : Map<int, int> = Map.empty
    /// Inference vars that appeared in SUBSCRIPT position (formalism 3.10):
    /// an index is an integer, so if nothing else pins such a var, zonk
    /// defaults it to Int64 instead of the generic Float64 default (which
    /// handed g++ a `double` subscript). A DEFAULT, not a binding: the var
    /// still unifies with a `Nat<I>` iteration type later, and the post-zonk
    /// subscript sweep judges whatever it finally became. Travels on
    /// var-to-var binds like the polymorphic mark.
    let mutable indexDefaults : Set<int> = Set.empty
    /// Axis record id of a lambda parameter -> what its uses hand that UNNAMED axis:
    /// the integer EnumIdx that names an operand's axis, or None for any other. A
    /// lambda is one body with no instance per use, so an axis that only ever meets
    /// one such type counts its labels (TypeCheckSupport.noteLabelAxes). Filled at
    /// module end, after inference.
    let labelAxes = System.Collections.Generic.Dictionary<int, Set<string option>>()
    /// Inference vars passed as an ARGUMENT to a parameter of a concrete
    /// scalar type (`f(k)` with `f(i: Int64)`, the residual `__pa` of a
    /// partial application reaching an array instance's `i: Int64`): if
    /// nothing else pins such a var, zonk defaults it to that parameter's type
    /// rather than Float64 (which handed g++ a `double` for an `int64_t`
    /// parameter). A DEFAULT, not a binding, for the indexDefaults reason: a
    /// kernel's row may still bind the var to `Nat<I>` later. The first
    /// parameter met wins; travels on var-to-var binds.
    let mutable paramDefaults : Map<int, ElemType> = Map.empty
    /// The array type a `T^k` parameter of a one-value lambda has when no use decides it: the type of the array it stands
    /// beside at one callee variable (`let k = lambda(b) -> pick(x, b)`, G1121). Read by zonk alone.
    let mutable rowDefaults : Map<int, IRType> = Map.empty
    /// ELEMENT CASTS of a generic value whose RANK is open (formalism 2.4):
    /// `Float64(x)` over `x: T` is "T with its element replaced by Float64",
    /// a type no constructor spells while `T` is a variable. The cast's
    /// result is a fresh variable `r` recorded here as `r -> (T, Float64)`;
    /// `Resolve` binds `r` the moment `T` resolves to something with a
    /// shape (a scalar, an array), so every instance -- a call's copy of the
    /// pair, see CopyElemCast -- types its cast at that instance's shape.
    let mutable elemCasts : Map<int, int * ElemType> = Map.empty
    /// The memo of `elemCasts`: one result variable per (source, target), so
    /// `Float64(x) - Float64(x)` meets ONE variable.
    let mutable elemCastMemo : Map<int * ElemType, int> = Map.empty
    /// ELEMENTWISE RESULTS of a comparison / logical op over an open generic
    /// operand (formalism 6.1, the D1 ruling): `a > b` over `a: T` is "T with
    /// element Bool", an `elemCasts` entry. Two DIFFERENT open operands
    /// (`a: T, b: U`) give the shape of whichever is an array -- the other
    /// broadcasts -- so the entry has a second source here; and a comparison
    /// drops the operand's unit (a cast keeps it).
    /// DERIVED VARIABLES: a type a rule states about a variable that is still open, recorded as `r -> (source, kind)`
    /// and bound when the source resolves (SettleDerived), as an element cast is; a call's copy of the pair follows
    /// (CopyDerived).
    ///   RealCounterpart (D4, 2026-12-15): `abs(x)` over `x: T` is "T with its element made real" -- the identity at a
    ///     real instance, the component width at a complex one (Complex64 -> Float32, Complex128 -> Float64), the
    ///     shape and unit kept.
    ///   ElementOf (G454): a generic callee whose parameter is already `Array<E, ..>`, called with a `T^k` the caller's
    ///     body has not shaped: the callee's `E` at that call is "the element of T". The caller's parameter keeps its
    ///     unshaped spelling (shaping it mid-body re-routes the expressions typed after it).
    ///   CellOf (G1092): `T^0` beside a bare `T`, whose value has any rank: an array's element, a scalar itself.
    let mutable derived : Map<int, int * DerivedKind> = Map.empty
    let mutable derivedMemo : Map<int * DerivedKind, int> = Map.empty
    /// The derived variables being settled right now (a reentrancy guard, not state).
    let mutable derivedSettling : Set<int> = Set.empty
    /// A var-to-var bind of two derived variables keeps one relation in `derived`; the other is kept here (survivor,
    /// source, kind) so the declaration still requires both sources to agree (D4, G465).
    let mutable derivedExtras : (int * int * DerivedKind) list = []
    let mutable elemCastPartner : Map<int, int> = Map.empty
    let mutable elemCastDropUnits : Set<int> = Set.empty
    let mutable elemBoolMemo : Map<int * int * ElemType, int> = Map.empty
    /// Variables PINNED TO RANK 0: a generic parameter variable whose
    /// elementwise result (`elemCasts`) the body settled as a SCALAR (an
    /// explicit `-> Bool` over `a > b`, an `if` condition). Refuses an array
    /// at unification (ScalarPinnedArray), travels on var-to-var binds and
    /// with a call's instantiated copy (CopyArityConstraint).
    let mutable scalarPins : Set<int> = Set.empty
    /// ELEMENT HINTS (gap G114, formalism 2.4's partner rule): the element a
    /// kernel parameter will receive, known from its map operand at the apply
    /// site while the parameter's RANK is still decided by its body (a cell or
    /// a row). Read ONLY by the literal partner rule (TypeCheckSupport
    /// adaptLiteralOperands): a literal beside the still-open parameter takes
    /// the hinted width instead of its class's wide width. Never a binding, so
    /// no shape decision changes; travels on var-to-var binds.
    let mutable elemHints : Map<int, ElemType> = Map.empty

    member _.Fresh() =
        let id = nextId
        nextId <- nextId + 1
        IRTInfer id

    /// The id the next `Fresh()` will mint. Ids are monotonic, so a pair of
    /// reads brackets exactly the variables minted in between -- which is how
    /// a `function` declaration's own signature variables are told apart from
    /// variables it shares with its environment (SharedTables.FuncSigVarRange).
    member _.NextId = nextId

    member this.Bind(id, ty) =
        // A derived variable's relation (`derived`) travels with a var-to-var bind on EVERY path that binds, not
        // only unify's (D4, G491: a fold's result bound through another path lost it, so a complex row's abs fold
        // came back complex).
        (match ty with
         | IRTInfer id2 when id2 <> id -> this.MoveDerived(id, id2)
         | _ -> ())
        // POLYMORPHIC MARK PROPAGATION (var-to-var only). The mark says "zonk
        // must keep this var open; IR-phase HM monomorphization substitutes
        // it per call site". When a marked var defers to ANOTHER var the mark
        // has to travel with it, or the survivor gets defaulted to Float64 by
        // zonk and the function collapses to one element type. Exactly the
        // `CopyLiteralDefault` situation, one bind arm up. Concrete binds are
        // untouched -- a mark on a resolved var means nothing.
        (match ty with
         | IRTInfer id2 when Set.contains id polymorphicIds ->
             polymorphicIds <- Set.add id2 polymorphicIds
         | _ -> ())
        (match ty with
         | IRTInfer id2 when Set.contains id indexDefaults ->
             indexDefaults <- Set.add id2 indexDefaults
         | _ -> ())
        (match ty, Map.tryFind id paramDefaults with
         | IRTInfer id2, Some et when not (Map.containsKey id2 paramDefaults) ->
             paramDefaults <- Map.add id2 et paramDefaults
         | _ -> ())
        (match ty, Map.tryFind id rowDefaults with
         | IRTInfer id2, Some row -> this.MarkRowDefault(id2, row)
         | _ -> ())
        (match ty, Map.tryFind id elemHints with
         | IRTInfer id2, Some et when not (Map.containsKey id2 elemHints) ->
             elemHints <- Map.add id2 et elemHints
         // G172 (a): a hinted kernel parameter that turns out to be a ROW
         // (bound to an array shape -- requireArrayArg's synthesized one,
         // `prodsum(r, r)`, `reduce(r, ..)`) hands its hint to the row's
         // open ELEMENT variable: the element is the operand's, so a fold of
         // the row is the operand width and its literal partner takes it.
         // Metadata only (no bind); a cast relation or a literal default on
         // the element wins.
         | ArrayElem at, Some et ->
             (match at.ElemType with
              | IRTInfer id2 when not (Map.containsKey id2 elemHints)
                                  && not (Map.containsKey id2 elemCasts)
                                  && not (Map.containsKey id2 literalDefaults) ->
                  elemHints <- Map.add id2 et elemHints
              | _ -> ())
         | _ -> ())
        // An element-cast variable deferring to another variable hands its
        // relation to the survivor (an unannotated return variable unified
        // with `Float64(x)`'s result), or the relation is lost behind the bind.
        (match ty, Map.tryFind id elemCasts with
         | IRTInfer id2, Some rel when id2 <> id && not (Map.containsKey id2 elemCasts) ->
             elemCasts <- Map.add id2 rel elemCasts
             (match Map.tryFind id elemCastPartner with
              | Some p ->
                  elemCastPartner <- Map.add id2 p elemCastPartner
                  elemBoolMemo <- Map.add (fst rel, p, snd rel) id2 elemBoolMemo
              | None when Set.contains id elemCastDropUnits ->
                  elemBoolMemo <- Map.add (fst rel, fst rel, snd rel) id2 elemBoolMemo
              | None -> elemCastMemo <- Map.add rel id2 elemCastMemo)
             if Set.contains id elemCastDropUnits then elemCastDropUnits <- Set.add id2 elemCastDropUnits
         | _ -> ())
        (match ty with
         | IRTInfer id2 when Set.contains id scalarPins -> scalarPins <- Set.add id2 scalarPins
         | _ -> ())
        map <- Map.add id ty map

    member _.NoteLabelAxis(axis: int, name: string option) =
        let known = match labelAxes.TryGetValue axis with | true, s -> s | _ -> Set.empty
        labelAxes[axis] <- Set.add name known

    /// What the uses of a lambda parameter's unnamed axis hand it (NoteLabelAxis).
    member _.LabelAxisUses(axis: int) : Set<string option> =
        match labelAxes.TryGetValue axis with | true, s -> s | _ -> Set.empty

    /// The integer EnumIdx whose labels an unnamed axis counts, if one does.
    member s.LabelAxisName(axis: int) : string option =
        match Set.toList (s.LabelAxisUses axis) with [ name ] -> name | _ -> None

    member _.MarkIndexDefault(id: int) =
        indexDefaults <- Set.add id indexDefaults

    member _.MarkParamDefault(id: int, et: ElemType) =
        if not (Map.containsKey id paramDefaults) then
            paramDefaults <- Map.add id et paramDefaults

    member _.MarkRowDefault(id: int, array: IRType) =
        if not (Map.containsKey id rowDefaults) then rowDefaults <- Map.add id array rowDefaults

    member _.GetRowDefault(id: int) : IRType option = Map.tryFind id rowDefaults

    member _.GetParamDefault(id: int) : ElemType option =
        Map.tryFind id paramDefaults

    member _.SetElemHint(id: int, et: ElemType) =
        elemHints <- Map.add id et elemHints

    member this.GetElemHint(id: int) : ElemType option =
        match Map.tryFind id elemHints, Map.tryFind id derived with
        | Some et, _ -> Some et
        | None, Some (_, ComplexAngle) -> Some ETFloat64
        // a projection of a hinted parameter: `real(c)` where the cells are known to be Complex64 is a Float32
        | None, Some (src, ((RealCounterpart | ComplexPart) as kind)) ->
            (match IR.stripUnits (this.Resolve (IRTInfer src)) with
             | IRTInfer leaf when leaf <> id -> this.GetElemHint leaf |> Option.map (derivedElem kind)
             | _ -> None)
        | _ -> None

    member _.IsIndexDefault(id: int) : bool =
        Set.contains id indexDefaults

    member _.TryFind(id) =
        Map.tryFind id map

    /// The variable a type-variable NAME is in the declaration in scope, by its spelling (formalism 5.1): `arity` k >= 1
    /// for `T^k`, 0 for `T^0`, bareLetter for a bare `T`, which has no rank of its own. ONE LETTER IS ONE ELEMENT TYPE:
    /// `T^0` is the element of a `T^k` and the cell of a bare `T` beside it (LinkLetter).
    member private this.LetterVar(name: string, arity: int) : IRType =
        let keyOf (k: int) = if k = Subst.BareLetter then name + "^*" else name + "^" + string k
        let key = keyOf arity
        match Map.tryFind key typeVarScope with
        | Some (tv, _) -> tv
        | None ->
            let tv = this.Fresh()
            if arity > 0 then
                match tv with
                | IRTInfer id -> arityConstraints <- Map.add id arity arityConstraints
                | _ -> ()
            let others =
                typeVarScope |> Map.toList
                |> List.choose (fun (k, v) -> if k.StartsWith (name + "^", System.StringComparison.Ordinal) then Some v else None)
            typeVarScope <- Map.add key (tv, arity) typeVarScope
            // Track HM-polymorphic names here too (see polymorphicIds doc).
            if Set.contains name knownTypeVarNames then
                match tv with
                | IRTInfer id -> polymorphicIds <- Set.add id polymorphicIds
                | _ -> ()
            if not others.IsEmpty then
                if arity = 0 then
                    // (a caret first: `T^k` has a cell whatever its argument is)
                    for (other, k) in others |> List.sortByDescending snd do this.LinkLetter(tv, other, k)
                else
                    match Map.tryFind (keyOf 0) typeVarScope with
                    | Some (cell, _) -> this.LinkLetter(cell, tv, arity)
                    | None -> this.LetterVar(name, 0) |> ignore
            tv

    /// The arity `TypeVarsNamed` and the scope record for a bare `T`.
    static member BareLetter : int = -1

    member this.LookupOrCreateTypeVar(name: string, arity: int, _builder: IRBuilder) : IRType = this.LetterVar(name, arity)

    member this.LookupOrCreateTypeVar(name: string) : IRType = this.LetterVar(name, Subst.BareLetter)

    /// `cell`, the variable `T^0` names, is the element of `other`, the letter's `T^k` variable, or the cell of its bare
    /// `T`: derived from it (`derived`), or, where it is another spelling's already, a second source (`derivedExtras`),
    /// which the declaration then requires to agree.
    member private this.LinkLetter(cell: IRType, other: IRType, arity: int) =
        let kind = if arity = Subst.BareLetter then CellOf else ElementOf
        match IR.stripUnits (this.Resolve cell), other with
        | IRTInfer s, IRTInfer source when s <> source ->
            match Map.tryFind s derived with
            | Some known -> if known <> (source, kind) then derivedExtras <- (s, source, kind) :: derivedExtras
            | None ->
                derived <- Map.add s (source, kind) derived
                derivedMemo <- Map.add (source, kind) s derivedMemo
        | _ -> ()

    /// The spellings of each letter the declaration in scope has used: (letter, arity as LetterVar's, variable).
    member _.LettersInScope : (string * int * IRType) list =
        [ for KeyValue (key, (tv, arity)) in typeVarScope do yield (key.Substring (0, key.LastIndexOf '^'), arity, tv) ]

    /// The `T^k` spelling of a type, when it IS the current signature's caret
    /// variable (`x: T^1` reads back as `T^1`, not as the array shape the
    /// body's use synthesized for it). Display only: diagnostics name the
    /// parameter's type as the program wrote it.
    member this.CaretSpellingOf(ty: IRType) : string option =
        let target = this.Resolve ty
        typeVarScope
        |> Map.toSeq
        |> Seq.tryPick (fun (key, (tv, arity)) ->
            if arity > 0 && this.Resolve tv = target then Some key else None)

    member _.IsPolymorphicId(id: int) : bool =
        Set.contains id polymorphicIds

    /// Mint the mark on a var that was NOT created from a signature type-var
    /// NAME. The only client is the array-shape synthesis in
    /// `requireArrayArgMinRank`: giving a `T^k` signature var its array shape
    /// replaces one polymorphic var with `Array<E, ..>`, and unless `E`
    /// inherits the mark the function stops being polymorphic in its element
    /// type at exactly the moment its shape becomes known.
    member _.MarkPolymorphic(id: int) =
        polymorphicIds <- Set.add id polymorphicIds

    /// Take the mark off a variable a type-variable NAME minted: the lambda that
    /// wrote it is one value, whose uses bind the variable (or zonk defaults
    /// it), and no declaration monomorphization specializes (G546).
    member _.ClearPolymorphic(id: int) =
        polymorphicIds <- Set.remove id polymorphicIds

    /// The result variable of `target(e)` over an `e` whose type is the open
    /// variable `src` (see `elemCasts`): one per (src, target), polymorphic
    /// exactly when `src` is, so zonk keeps it open beside its source and a
    /// call's instantiation copies the pair.
    member this.ElemCastVar(src: int, target: ElemType) : IRType =
        match Map.tryFind (src, target) elemCastMemo with
        | Some r when (this.TryFind r).IsNone -> IRTInfer r
        | _ ->
            match this.Fresh() with
            | IRTInfer r ->
                elemCasts <- Map.add r (src, target) elemCasts
                elemCastMemo <- Map.add (src, target) r elemCastMemo
                if Set.contains src polymorphicIds then polymorphicIds <- Set.add r polymorphicIds
                IRTInfer r
            | t -> t

    /// The result variable of an elementwise COMPARISON / LOGICAL op (D1)
    /// over the open variable `src` beside `partner` (the same variable, or a
    /// second open one): "the array operand's shape with element `target`",
    /// unit dropped. See `elemCastPartner`.
    member this.ElemBoolVar(src: int, partner: int, target: ElemType) : IRType =
        match Map.tryFind (src, partner, target) elemBoolMemo with
        | Some r when (this.TryFind r).IsNone -> IRTInfer r
        | _ ->
            match this.Fresh() with
            | IRTInfer r ->
                elemCasts <- Map.add r (src, target) elemCasts
                if partner <> src then elemCastPartner <- Map.add r partner elemCastPartner
                elemCastDropUnits <- Set.add r elemCastDropUnits
                elemBoolMemo <- Map.add (src, partner, target) r elemBoolMemo
                if Set.contains src polymorphicIds || Set.contains partner polymorphicIds then
                    polymorphicIds <- Set.add r polymorphicIds
                IRTInfer r
            | t -> t

    /// `Some (source, target)` when `id` is an element-cast result variable.
    member _.GetElemCast(id: int) : (int * ElemType) option =
        Map.tryFind id elemCasts

    /// Every source variable of an element-cast result (one, or two for a
    /// comparison over two open operands).
    member _.GetElemCastSources(id: int) : int list =
        match Map.tryFind id elemCasts with
        | Some (src, _) ->
            src :: (match Map.tryFind id elemCastPartner with Some p -> [p] | None -> [])
        | None -> []

    /// Instantiation: `toId` (the copy of `fromId`) is the element cast of
    /// `remap source` -- the call's copy of the source variable.
    member this.CopyElemCast(fromId: int, toId: int, remap: int -> int) =
        // (a source as it stands now, for CopyDerived's reason: `gt(z)` bound its copy of gt's parameter to z)
        let remap (src: int) = remap (match IR.stripUnits (this.Resolve (IRTInfer src)) with IRTInfer l -> l | _ -> src)
        match Map.tryFind fromId elemCasts with
        | Some (src, tgt) ->
            let src' = remap src
            elemCasts <- Map.add toId (src', tgt) elemCasts
            let drop = Set.contains fromId elemCastDropUnits
            if drop then elemCastDropUnits <- Set.add toId elemCastDropUnits
            match Map.tryFind fromId elemCastPartner with
            | Some p ->
                let p' = remap p
                elemCastPartner <- Map.add toId p' elemCastPartner
                if not (Map.containsKey (src', p', tgt) elemBoolMemo) then
                    elemBoolMemo <- Map.add (src', p', tgt) toId elemBoolMemo
            | None when drop ->
                if not (Map.containsKey (src', src', tgt) elemBoolMemo) then
                    elemBoolMemo <- Map.add (src', src', tgt) toId elemBoolMemo
            | None ->
                if not (Map.containsKey (src', tgt) elemCastMemo) then
                    elemCastMemo <- Map.add (src', tgt) toId elemCastMemo
        | None -> ()

    /// Pin `id` (through the substitution, to its leaf variable) to rank 0.
    member this.PinScalar(id: int) =
        match IR.stripUnits (this.Resolve (IRTInfer id)) with
        | IRTInfer leaf -> scalarPins <- Set.add leaf scalarPins
        | _ -> ()

    member _.IsScalarPinned(id: int) : bool = Set.contains id scalarPins

    /// An UNBOUND element-cast variable whose source now has a shape is bound
    /// here, lazily, to the source's type with the element replaced. With two
    /// sources (a comparison over two open operands) an ARRAY source settles
    /// it at once -- the other operand broadcasts or zips at that shape -- and
    /// two scalar sources settle it as the scalar.
    member private this.SettleElemCast(id: int) : IRType option =
        match Map.tryFind id elemCasts with
        | Some (src, tgt) ->
            let shapeOf (v: int) =
                match this.Resolve (IRTInfer v) with
                | IRTInfer _ -> None
                | IRTUnitAnnotated (IRTInfer _, _) -> None
                | t -> Some t
            let isArr (t: IRType) = match IR.stripUnits t with ArrayElem _ -> true | _ -> false
            let srcShape =
                match Map.tryFind id elemCastPartner with
                | None -> shapeOf src
                | Some p ->
                    let shapes = [shapeOf src; shapeOf p]
                    match shapes |> List.tryPick (function Some t when isArr t -> Some t | _ -> None) with
                    | Some a -> Some a
                    | None -> if List.forall Option.isSome shapes then shapes.Head else None
            match srcShape with
            | None -> None
            | Some srcTy ->
                let dropUnits (t: IRType) =
                    match t with
                    | IRTUnitAnnotated (inner, _) -> inner
                    | ArrayElem arr -> mkArrayLike { arr with ElemType = IR.stripUnits arr.ElemType }
                    | _ -> t
                match elemCastResultType srcTy tgt with
                | Some r ->
                    let r = if Set.contains id elemCastDropUnits then dropUnits r else r
                    map <- Map.add id r map
                    Some r
                // A comparison of a non-numeric, non-array value (a struct, a
                // variant, a tuple) is one Bool.
                | None when Set.contains id elemCastDropUnits ->
                    let r = IRTScalar tgt
                    map <- Map.add id r map
                    Some r
                | None -> None
        | None -> None

    member private this.DerivedVar(src: int, kind: DerivedKind) : IRType =
        match Map.tryFind (src, kind) derivedMemo with
        | Some r when (this.TryFind r).IsNone -> IRTInfer r
        | _ ->
            match this.Fresh() with
            | IRTInfer r ->
                derived <- Map.add r (src, kind) derived
                derivedMemo <- Map.add (src, kind) r derivedMemo
                if Set.contains src polymorphicIds then polymorphicIds <- Set.add r polymorphicIds
                IRTInfer r
            | t -> t

    /// The real counterpart of the open variable `src` (see `derived`): one per source, polymorphic when `src` is.
    member this.RealPartVar(src: int) : IRType = this.DerivedVar(src, RealCounterpart)

    /// What an elementwise projection makes of the open variable `src` (TypeCheckSupport.projectionKind).
    member this.ProjectionVar(src: int, kind: DerivedKind) : IRType = this.DerivedVar(src, kind)

    /// The variables whose shape the open variable `id` has, being a projection of them (`real(r)`, `abs(r)`) or an
    /// element cast: what `id` is asked to be, they are. A projection merged with another's (`real(a) * real(b)`) has
    /// both sources.
    member _.ShapeSources(id: int) : int list =
        let projections =
            [ match Map.tryFind id derived with Some (s, k) -> yield (s, k) | None -> ()
              for (r, s, k) in derivedExtras do if r = id then yield (s, k) ]
            |> List.choose (fun (s, k) -> match k with RealCounterpart | ComplexPart | ComplexAngle -> Some s | ElementOf | CellOf -> None)
        let cast =
            match Map.tryFind id elemCasts with
            | Some (s, _) when not (Map.containsKey id elemCastPartner) -> [ s ]
            | _ -> []
        List.distinct (projections @ cast) |> List.filter ((<>) id)

    /// The element of the array the open variable `src` is (see `derived`): one per source, polymorphic when `src` is.
    /// An element cast's element is its target, and a real counterpart's is the real counterpart of its source's.
    member this.ElementVar(src: int) : IRType =
        match Map.tryFind src elemCasts, Map.tryFind src derived with
        | Some (_, target), _ -> IRTScalar target
        | None, Some (s, ((RealCounterpart | ComplexPart | ComplexAngle) as kind)) ->
            (match this.Resolve (IRTInfer s) with
             | IRTInfer leaf when leaf <> src ->
                 (match this.ElementVar leaf with
                  | IRTInfer e -> this.DerivedVar(e, kind)
                  | IRTScalar et -> IRTScalar (derivedElem kind et)
                  | t -> t)
             | _ -> this.DerivedVar(src, ElementOf))
        | _ -> this.DerivedVar(src, ElementOf)

    /// Is the open variable one cell -- an array's element, or the cell of a letter's value
    /// (`T^0`) -- and so of rank 0 at every instance?
    member _.IsCellVariable(id: int) : bool =
        Set.contains id scalarPins
        || (match Map.tryFind id derived with Some (_, (ElementOf | CellOf)) -> true | _ -> false)

    /// The cell of the value the open variable `src` is (CellOf).
    member this.CellVar(src: int) : IRType = this.DerivedVar(src, CellOf)

    /// A var-to-var bind of 'fromId' to 'toId': the survivor inherits 'fromId''s relation, unless it has one, or IS
    /// the source (a real counterpart equal to its source is no relation: a real instance).
    member this.MoveDerived(fromId: int, toId: int) =
        // The survivor's own source is `fromId` (`mean(row) + abs(mean(row))`, a value beside its real counterpart): its
        // relation would lead to itself, so it takes `fromId`'s, the way on to the row.
        let leadsBack =
            match Map.tryFind toId derived with
            | Some (s, _) -> (match IR.stripUnits (this.Resolve (IRTInfer s)) with IRTInfer leaf -> leaf = fromId | _ -> false)
            | None -> false
        match Map.tryFind fromId derived with
        | Some (src, kind) when src <> toId && leadsBack ->
            derived <- Map.add toId (src, kind) derived
            derivedMemo <- Map.add (src, kind) toId derivedMemo
        | Some (src, kind) when src <> toId && not (Map.containsKey toId derived) ->
            derived <- Map.add toId (src, kind) derived
            derivedMemo <- Map.add (src, kind) toId derivedMemo
        | Some (src, kind) when src <> toId && Map.tryFind toId derived <> Some (src, kind) ->
            derivedExtras <- (toId, src, kind) :: derivedExtras
        | _ -> ()

    /// The relation of a derived variable (none for any other variable).
    member _.GetDerived(id: int) : (int * DerivedKind) option = Map.tryFind id derived
    member _.GetDerivedSources(id: int) : int list = match Map.tryFind id derived with Some (s, _) -> [ s ] | None -> []

    /// Every (variable, source, kind) relation whose variable was minted at or after `lo` (one declaration's), the
    /// merged ones included (`derivedExtras`).
    member _.DerivedPairs(lo: int) : (int * int * DerivedKind) list =
        [ for KeyValue (r, (s, k)) in derived do if r >= lo then yield (r, s, k)
          for (r, s, k) in derivedExtras do if r >= lo then yield (r, s, k) ]

    /// Every derived variable still open, by the open variable it is derived from: what a call that binds the source
    /// says of them (TypedProgram.DerivedTypeVars).
    member this.OpenDerivedVars : Map<int, (int * DerivedKind) list> =
        let leaf (id: int) = match this.Resolve (IRTInfer id) with IRTInfer v -> Some v | _ -> None
        [ for KeyValue (r, (s, k)) in derived do
            match leaf r, leaf s with
            | Some r, Some s when r <> s -> yield (s, (r, k))
            | _ -> () ]
        |> List.distinct |> List.groupBy fst |> List.map (fun (s, rs) -> (s, List.map snd rs)) |> Map.ofList

    /// Instantiation: `toId` (the copy of `fromId`) is derived from `remap source`.
    member this.CopyDerived(fromId: int, toId: int, remap: int -> int) =
        match Map.tryFind fromId derived with
        | Some (src, kind) ->
            // The source as it stands now (a variable it was bound to since), so the copy follows the CALL's copy of it.
            let leaf = match IR.stripUnits (this.Resolve (IRTInfer src)) with IRTInfer l -> l | _ -> src
            let src' = remap leaf
            derived <- Map.add toId (src', kind) derived
            if not (Map.containsKey (src', kind) derivedMemo) then derivedMemo <- Map.add (src', kind) toId derivedMemo
        | None -> ()

    /// An unbound derived variable whose source now has a shape is bound here: a real counterpart to that shape with its
    /// element made real (an array's still-open element becomes that element's own real counterpart), an element to
    /// the array's element (bare: units are the unit rules', as in the call judgment).
    member private this.SettleDerived(id: int) : IRType option =
        match Map.tryFind id derived with
        // Being settled already (the source was unified with its own real counterpart): nothing to bind yet.
        | Some _ when Set.contains id derivedSettling -> None
        | Some (src, kind) ->
          derivedSettling <- Set.add id derivedSettling
          try
            let rec projected (t: IRType) : IRType option =
                match t with
                | IRTInfer v -> Some (this.DerivedVar(v, kind))
                | IRTScalar et -> Some (IRTScalar (derivedElem kind et))
                | IRTUnitAnnotated (inner, _) when kind = ComplexAngle -> projected inner
                | IRTUnitAnnotated (inner, u) -> projected inner |> Option.map (fun r -> IRTUnitAnnotated (r, u))
                | ArrayElem arr -> projected (this.Resolve arr.ElemType) |> Option.map (fun e -> mkArrayLike { arr with ElemType = e })
                // an index value or a count: `abs` of it is a position of the same type, a part of it a Float64
                | IRTIdxTagged _ | IRTNat _ -> Some (if kind = RealCounterpart then t else IRTScalar ETFloat64)
                | _ -> None
            match this.Resolve (IRTInfer src) with
            // The source was bound to another variable (a call's copy linked to the caller's own): the relation is that
            // variable's, one per source, with its polymorphic mark.
            | IRTInfer leaf when leaf <> src ->
                (match (match kind with ElementOf -> this.ElementVar leaf | _ -> this.DerivedVar(leaf, kind)) with
                 | IRTInfer v when v = id || leaf = id -> None
                 | t ->
                     map <- Map.add id t map
                     Some t)
            | IRTInfer _ | IRTUnitAnnotated (IRTInfer _, _) -> None
            | srcTy ->
                let settled =
                    match kind with
                    | RealCounterpart | ComplexPart | ComplexAngle -> projected srcTy
                    | ElementOf ->
                        match IR.stripUnits srcTy with
                        | ArrayElem arr ->
                            (match IR.stripUnits (this.Resolve arr.ElemType) with
                             | IRTInfer v when v = id -> None
                             | e -> Some e)
                        | _ -> None
                    | CellOf ->
                        match IR.stripUnits srcTy with
                        | ArrayElem arr ->
                            (match IR.stripUnits (this.Resolve arr.ElemType) with
                             | IRTInfer v when v = id -> None
                             | e -> Some e)
                        | t -> Some t
                match settled with
                | Some r ->
                    map <- Map.add id r map
                    Some r
                | None -> None
          finally
            derivedSettling <- Set.remove id derivedSettling
        | None -> None

    member _.CopyPolymorphic(fromId: int, toId: int) =
        if Set.contains fromId polymorphicIds then
            polymorphicIds <- Set.add toId polymorphicIds


    member this.AddRankLowerBound(id: int, k: int) =
        if k > 0 then
            let cur = Map.tryFind id rankLowerBounds |> Option.defaultValue 0
            if k > cur then
                rankLowerBounds <- Map.add id k rankLowerBounds
                // (a projection has its source's rank: `tot(real(r))` says of the row what `tot(r)` does)
                for s in this.ShapeSources id do
                    match IR.stripUnits (this.Resolve (IRTInfer s)) with
                    | IRTInfer leaf -> this.AddRankLowerBound(leaf, k)
                    | _ -> ()

    member _.GetRankLowerBound(id: int) : int option =
        Map.tryFind id rankLowerBounds

    member _.GetArityConstraint(id: int) : int option =
        Map.tryFind id arityConstraints

    member _.CopyArityConstraint(fromId: int, toId: int) =
        match Map.tryFind fromId arityConstraints with
        | Some k -> arityConstraints <- Map.add toId k arityConstraints
        | None -> ()
        // The rank-0 pin (scalarPins) is the same kind of exact claim.
        if Set.contains fromId scalarPins then scalarPins <- Set.add toId scalarPins

    /// The open variable `id` is a `T^k` from here on, as a written caret makes it.
    member _.ConstrainArity(id: int, k: int) =
        arityConstraints <- Map.add id k arityConstraints

    /// The `rankLowerBounds` twin of CopyArityConstraint, for `instantiate`:
    /// a generalized value's fresh use-site var must inherit its scheme
    /// var's bound, else the deduction is lost each instantiation. Routed
    /// through AddRankLowerBound so an existing bound is MAX-JOINED, not
    /// overwritten (CopyArityConstraint overwrites -- an arity pin is exact).
    member this.CopyRankLowerBound(fromId: int, toId: int) =
        match Map.tryFind fromId rankLowerBounds with
        | Some k -> this.AddRankLowerBound(toId, k)
        | None -> ()

    /// Mint a fresh inference var seeded with a literal's value class (its
    /// default-when-unpinned type and its numeric/bool kind). See
    /// `literalDefaults`.
    member this.FreshLiteral(et: ElemType) : IRType =
        let tv = this.Fresh()
        match tv with
        | IRTInfer id -> literalDefaults <- Map.add id et literalDefaults
        | _ -> ()
        tv

    member _.GetLiteralDefault(id: int) : ElemType option =
        Map.tryFind id literalDefaults

    /// Round 6: a literal var of a COMPILER-SYNTHESIZED literal-only binding
    /// (a `__` binder an elaborator wrote): its uses fix its width, and if
    /// nothing does it defaults to its class's OLD wide width (Int64 /
    /// Float64 / Complex128), not the seed -- an isolated synthesized
    /// constant keeps today's value. Read by Zonk.
    member _.MarkWideDefault(id: int) = wideDefaultVars <- Set.add id wideDefaultVars
    member _.IsWideDefault(id: int) : bool = Set.contains id wideDefaultVars

    member _.SetLiteralDefault(id: int, et: ElemType) =
        literalDefaults <- Map.add id et literalDefaults

    member _.CopyLiteralDefault(fromId: int, toId: int) =
        match Map.tryFind fromId literalDefaults with
        | Some et ->
            // Only carry the seed forward if the target isn't already a
            // literal var (don't clobber an existing kind).
            if not (Map.containsKey toId literalDefaults) then
                literalDefaults <- Map.add toId et literalDefaults
        | None -> ()

    member _.RegisterTypeVarName(name: string) =
        knownTypeVarNames <- Set.add name knownTypeVarNames

    member _.IsTypeVar(name: string) : bool =
        Set.contains name knownTypeVarNames

    /// The variables the declaration in scope spells with this name: (variable, caret arity) per spelling met so far
    /// (`T^0` is arity 0, `T^1` arity 1, a bare `T` BareLetter). Read by the type-variable cast `T(x)`. A lambda or nested
    /// function whose own signature does not use the name reads the variable of the declaration around it.
    member _.TypeVarsNamed(name: string) : (IRType * int) list =
        let named (scope: Map<string, IRType * int>) =
            scope |> Map.toList |> List.choose (fun (key, v) ->
                match key.LastIndexOf '^' with
                | k when k > 0 && key.Substring (0, k) = name -> Some v
                | _ -> None)
        if Set.contains name knownTypeVarNames then named typeVarScope
        else enclosingTypeVars |> List.tryPick (fun (names, scope) -> if Set.contains name names then Some (named scope) else None)
             |> Option.defaultValue []

    member _.PushTypeVarScope() : Map<string, IRType * int> * Set<string> * (Set<string> * Map<string, IRType * int>) list =
        let saved = (typeVarScope, knownTypeVarNames, enclosingTypeVars)
        enclosingTypeVars <- (knownTypeVarNames, typeVarScope) :: enclosingTypeVars
        typeVarScope <- Map.empty
        knownTypeVarNames <- Set.empty
        saved

    member _.PopTypeVarScope(saved: Map<string, IRType * int> * Set<string> * (Set<string> * Map<string, IRType * int>) list) =
        let (scope, names, enclosing) = saved
        typeVarScope <- scope
        knownTypeVarNames <- names
        enclosingTypeVars <- enclosing

    /// The whole substitution state (every table is a persistent map or set,
    /// so this is a handful of references), for a SPECULATIVE check whose
    /// result may be discarded (TypeCheckInfer.checkUnderDeclaredLayout):
    /// `Restore` puts every binding and constraint back. The fresh-id counter
    /// is NOT rolled back -- ids minted by the discarded attempt stay unused,
    /// so nothing it built can collide with what is minted next.
    member _.Snapshot() : obj =
        Blade.Nullness.boxed (map, (typeVarScope, enclosingTypeVars), arityConstraints, literalDefaults, wideDefaultVars, knownTypeVarNames, polymorphicIds,
             rankLowerBounds, indexDefaults, (paramDefaults, rowDefaults),
             (elemCasts, elemCastMemo, elemCastPartner, elemCastDropUnits, elemBoolMemo, scalarPins), (elemHints, derived, derivedMemo, derivedExtras))

    member _.Restore(s: obj) =
        let (m, (tvs, etv), ac, ld, wd, kn, poly, rlb, idd, (pd, rd), (ec, ecm, ecp, ecd, ebm, sp), (eh, rp, rpm, rpx)) =
            unbox<Map<int, IRType> * (Map<string, IRType * int> * (Set<string> * Map<string, IRType * int>) list) * Map<int, int> * Map<int, ElemType> * Set<int> * Set<string>
                  * Set<int> * Map<int, int> * Set<int> * (Map<int, ElemType> * Map<int, IRType>)
                  * (Map<int, int * ElemType> * Map<int * ElemType, int> * Map<int, int> * Set<int>
                     * Map<int * int * ElemType, int> * Set<int>) * (Map<int, ElemType> * Map<int, int * DerivedKind> * Map<int * DerivedKind, int> * (int * int * DerivedKind) list)> s
        elemHints <- eh
        derived <- rp
        derivedMemo <- rpm
        derivedExtras <- rpx
        map <- m
        typeVarScope <- tvs
        enclosingTypeVars <- etv
        arityConstraints <- ac
        literalDefaults <- ld
        wideDefaultVars <- wd
        knownTypeVarNames <- kn
        polymorphicIds <- poly
        rankLowerBounds <- rlb
        indexDefaults <- idd
        paramDefaults <- pd
        rowDefaults <- rd
        elemCasts <- ec
        elemCastMemo <- ecm
        elemCastPartner <- ecp
        elemCastDropUnits <- ecd
        elemBoolMemo <- ebm
        scalarPins <- sp

    /// Instrumented twin of the `IRTInfer` hop below, used ONLY when
    /// `PerfCounters.enabled` (docs/plan-compile-speed.md Stage 5): the same
    /// walk -- follow each bound inference variable, stop at the first unbound
    /// id or non-infer type and resolve that structurally -- with the number of
    /// indirections recorded. A member rather than a local `let rec` so the
    /// measurement allocates no closure, and tail-recursive so it costs no more
    /// stack than the hop it mirrors.
    member private this.WalkInferChain(t: IRType, hops: int) : IRType =
        match t with
        | IRTInfer id ->
            match this.TryFind id with
            | Some next -> this.WalkInferChain(next, hops + 1)
            | None ->
                PerfCounters.resolveChain hops
                if elemCasts.IsEmpty && derived.IsEmpty then t
                else
                    match this.SettleElemCast id |> Option.orElseWith (fun () -> this.SettleDerived id) with
                    | Some r -> this.Resolve r
                    | None -> t
        | other ->
            PerfCounters.resolveChain hops
            this.Resolve other

    /// Recursively resolve a type through the substitution.
    /// Applies rank-0 collapse: Array<T, (no indices)> -> Scalar T.
    member this.Resolve(ty: IRType) : IRType =
        if PerfCounters.enabled then PerfCounters.resolveCall ()
        match ty with
        | IRTInfer id ->
            if PerfCounters.enabled then this.WalkInferChain(ty, 0) else
            match this.TryFind id with
            | Some ty' -> this.Resolve ty'
            | None ->
                if elemCasts.IsEmpty && derived.IsEmpty then ty
                else
                    match this.SettleElemCast id |> Option.orElseWith (fun () -> this.SettleDerived id) with
                    | Some r -> this.Resolve r
                    | None -> ty
        | IRTTuple ts -> IRTTuple (ts |> List.map this.Resolve)
        | IRTComputation t -> IRTComputation (this.Resolve t)
        | IRTLoop lt ->
            IRTLoop { lt with
                        ArrayTypes = lt.ArrayTypes |> List.map this.Resolve
                        KernelType = lt.KernelType |> Option.map this.Resolve }
        | IRTPoly (base', var) -> IRTPoly (this.Resolve base', var)
        | IRTUnitAnnotated (inner, units) -> IR.unitAnnotate (this.Resolve inner) units
        | IRTIdxTagged (inner, idxRef) -> IRTIdxTagged (this.Resolve inner, idxRef)
        | IRTDist (order, elem, axes) -> IRTDist (order, this.Resolve elem, axes)
        | IRTArrow (slots, result, identity) ->
            let resolveSlot = function
                | SIdx idx -> SIdx idx
                | SIdxVirt idx -> SIdxVirt idx
                | SVal ty -> SVal (this.Resolve ty)
            let settled = IRTArrow (slots |> List.map resolveSlot, this.Resolve result, identity)
            if result.IsIRTArrow then settled else IR.flattenArrayArrow settled
        | _ -> ty

    member this.ResolveIdx (idx: IRIndexType) = idx  // Index extents are IRExpr, not IRType

/// Occurs check: does inference variable `id` appear in `ty`?
let rec occursIn (id: int) (ty: IRType) : bool =
    match ty with
    | IRTInfer id2 -> id = id2
    | IRTTuple ts -> ts |> List.exists (occursIn id)
    | IRTComputation t -> occursIn id t
    | IRTPoly (base', _) -> occursIn id base'
    | IRTLoop lt ->
        (lt.ArrayTypes |> List.exists (occursIn id)) ||
        (lt.KernelType |> Option.map (occursIn id) |> Option.defaultValue false)
    | IRTUnitAnnotated (inner, _) -> occursIn id inner
    | IRTIdxTagged (inner, _) -> occursIn id inner
    | IRTDist (_, elem, _) -> occursIn id elem
    | IRTArrow (slots, ret, _) ->
        let slotHit =
            slots |> List.exists (function
                | SVal ty -> occursIn id ty
                | SIdx _ | SIdxVirt _ -> false)
        slotHit || occursIn id ret
    | _ -> false

/// Walk an inference variable chain to find the leaf variable bound to a
/// concrete scalar (or unbound).  Returns its id so we can rebind it to
/// the promoted type.  Returns None if the type is not an inference chain.
[<TailCall>]
let rec findLeafInferScalar (subst: Subst) (ty: IRType) : int option =
    match ty with
    | IRTInfer id ->
        match subst.TryFind id with
        | Some (IRTInfer _ as next) -> findLeafInferScalar subst next
        | Some (IRTScalar _) -> Some id   // bound to concrete scalar -- rebindable
        | None -> Some id                  // unbound -- bindable
        | _ -> None                        // bound to non-scalar -- leave alone
    | _ -> None

/// Strip one layer of tag/unit annotation. Used by the wildcard arm to reach
/// the value type underneath whatever the concrete side is carrying.
let stripTagAnnotation (ty: IRType) : IRType =
    match ty with
    | IRTIdxTagged (inner, _) -> inner
    | IRTUnitAnnotated (inner, _) -> inner
    | other -> other

/// Unify two types under the current substitution; mutates `subst` to bind
/// inference variables. Both sides pass through `normalizeToNested` first
/// (sec. 5.3 mixed-slot identity): concrete-equal pairs short-circuit via
/// `=`, flat-mixed-slot types unify against their split-nested equivalent,
/// genuine mismatches (slot kind, index identity, rank) still reject. NOT
/// bridged: sec. 5.2 uniform-kind array identity (irTypeEquiv says the same).

/// A BLOCK-SPEC tag, generalized over the family's two members: the O(3)
/// irreps tag `__irreps:<name>:<l,p,m|...>` and the point-group tag
/// `__pgirreps:<group>:<name>:<LABEL,mult|...>`. Yields (identity, alias
/// option); SAME SPACE iff identity matches -- within a member it's the
/// serialized spec payload (differs even at equal total_dim); across
/// members it can never collide, since the frozen member prefix is part of
/// it. Aliases are nominative (two named aliases differ; anon-vs-named is
/// compatible). Identity is built by re-serializing with the alias erased
/// via the canonical tag writer -- injective, no %A truncation hazard.
let (|BlockSpecTag|_|) (tag: string) : (string * string option) option =
    match tag with
    | IrrepsTag (nameOpt, triples) -> Some (mkIrrepsTag None triples, nameOpt)
    | PgIrrepsTag (group, nameOpt, entries) -> Some (mkPgIrrepsTag group None entries, nameOpt)
    | _ -> None

/// Rank disagreement between two positionally-matched index slots (index
/// COMPONENT count: 1 for Idx, k for SymIdx<k>/AntisymIdx<k>), deciding
/// `Array<T, N>`'s N -- one slot is NOT one dimension. Checked first since
/// no other rule implies it: Symmetry doesn't (SymIdx<2,4>/SymIdx<3,4>
/// both SymSymmetric, SymNone a wildcard); irreps doesn't (keys on spec
/// identity, returns early); ArrayElem slot-count doesn't (rank-k = ONE
/// entry, same as rank-1); extents can't (coincide where it matters --
/// SymIdx<2,3> = 6 cells = Idx<6>). Unchecked, reaches codegen as a g++
/// error (`could not convert Array<double,1> to Array<double,2>`). Rank 0
/// normalizes to 1, same `max 1` convention CodeGen uses for storage.
let indexRankDiffers (i1: IRIndexType) (i2: IRIndexType) : bool =
    max 1 i1.Rank <> max 1 i2.Rank

/// Per-index compatibility for POSITIONAL index-list matching (ArrayElem
/// index types, Dist axes). True = INCOMPATIBLE. One shared predicate (not
/// separate copies in ArrayElem/IRTDist) so the rules cannot drift:
///   - Component RANK must match first, unconditionally (other arms can
///     each mask a rank difference).
///   - Block-spec tags (checked before the synthetic-tag exemption):
///     identity is MEMBER + SPEC + optional alias name -- differs even at
///     equal total_dim; aliases nominative; anon-vs-named compatible;
///     irreps never pg-irreps. Tag = None on one side is COMPATIBLE.
///   - User-named tags are nominative (lat != lon even if both Idx<180>);
///     synthetic ("__") tags are structural, never gate -- EXCEPT the
///     provider provenance family (`isProviderAxisTag`), which is a name the
///     STORE wrote and gates like any other (see `gatesNominally`).
///   - Extents are NOT compared; Symmetry must be compatible (SymNone
///     wildcard); WREATH LEVEL LISTS ARE compared (see the arm below).
let indexPairIncompatible (i1: IRIndexType) (i2: IRIndexType) : bool =
    let isSyntheticTag (t: string) = t.StartsWith("__")
    /// Does this tag GATE -- i.e. is it an identity two records must share,
    /// rather than a structural sentinel every record of a kind carries?
    ///
    /// User-written names always gate. `__` tags normally do not, and that
    /// exemption LAUNDERED provider provenance: `__icaxis|`/`__icpool|` are
    /// `__`-prefixed only so the four seams that read a Tag as a user-facing
    /// name (`checkArrayIndexTags`, `elemTypeForIterationIndex`,
    /// `Ide.indexNamesOf`, and this predicate's own exemption) leave them
    /// alone -- but they are IDENTITIES, and this arm is the one place that
    /// distinction decides the answer. Before this, ascribing two DIVERGED
    /// checkouts' arrays to one `type L = ck1.index.lat` alias (or to any
    /// user-written `type L = Idx<5>`) passed here, so the arithmetic that
    /// followed saw a single tag and co-iterated happily -- the refusal the
    /// axis tag exists to produce, walked around by an annotation. It also
    /// closes the function BOUNDARY: a param typed through a checkout's own
    /// axis alias now refuses the other checkout's array.
    ///
    /// Provider-vs-untagged stays COMPATIBLE (this arm needs `Some` on both
    /// sides): an unnamed index is "some axis of this extent" and co-iterates
    /// with either -- the escape hatch BL3027's own message advertises, and
    /// the route by which a user can still assert two diverged axes are one.
    /// Provider-vs-other-`__` stays compatible too: those are kind sentinels,
    /// and gating them would refuse sound code.
    /// A PRODUCT FRAME gates too: `SymIdx<r, <XIdx, YIdx>>` is a space
    /// (the compound-symmetric output over XIdx x YIdx), not a sentinel, so
    /// it refuses a user-named `SymIdx<r, P>` of the same extent exactly as
    /// `XIdx` refuses `P`. Product-vs-product has its own arm below.
    let gatesNominally (t: string) = not (isSyntheticTag t) || isProviderAxisTag t || isProductTag t
    // The wreath arm, ahead of everything but the rank check. Rank +
    // Symmetry alone are NOT sufficient: OrbIdx<[(2,+),(2,+)], n> and
    // OrbIdx<[(2,-),(2,-)], n> are both Rank 4, SymWreath, share the
    // "__orbidx" tag (exempted below) -- every other test says
    // "compatible" while cell counts differ (55 vs 15 at n=4). It rides
    // the Extent slot for lack of a dedicated IRIndexTypeG field
    // (IRSparseKeys precedent); "extents never compared" means runtime
    // EXTENTS -- the BASE extent inside the marker is still not compared.
    let wreathLevels (ix: IRIndexType) =
        match ix.Extent with
        | IROrbitClass (levels, _, _) -> Some levels
        | _ -> None
    // Two classes over differently named axes are different spaces, as `SymIdx`
    // over them is.
    let wreathBaseMismatch =
        match orbitBaseTag i1, orbitBaseTag i2 with
        | Some a, Some b -> a <> b
        | _ -> false
    let wreathMismatch =
        match wreathLevels i1, wreathLevels i2 with
        | Some l1, Some l2 -> l1 <> l2
        // A wreath record against a non-wreath one: the Symmetry test below
        // already separates them unless the other side is SymNone (the
        // wildcard) -- a plain Idx flowing into a wreath slot is adoption,
        // so leave it to that arm rather than hard-refusing here.
        | _ -> false
    indexRankDiffers i1 i2 ||
    wreathMismatch ||
    wreathBaseMismatch ||
    match i1.Tag, i2.Tag with
    | Some (BlockSpecTag (s1, n1)), Some (BlockSpecTag (s2, n2)) ->
        s1 <> s2 || (match n1, n2 with
                     | Some a, Some b -> a <> b
                     | _ -> false)
    // TREE identity, checked BEFORE the synthetic-tag exemption below for the
    // same reason the block-spec arm is: `__tree:` starts with "__", so the
    // exemption would classify it synthetic and let two DIFFERENT shapes unify.
    // Identity is the degree SEQUENCE plus the optional nominative alias --
    // equal leaf count does not make two tree spaces interchangeable, exactly as
    // equal total_dim does not for irreps. Aliases nominative (two named aliases
    // differ); anon-vs-named compatible.
    | Some (TreeTag (n1, d1)), Some (TreeTag (n2, d2)) ->
        d1 <> d2 || (match n1, n2 with
                     | Some a, Some b -> a <> b
                     | _ -> false)
    // PRODUCT FRAMES (`SymIdx<r, <I1, ..., Id>>`, the compound-symmetric
    // output of a comm group over a multi-dimensional array): identity is
    // the factor list, nominative per factor -- `<XIdx, YIdx>` is neither
    // `<XIdx, ZIdx>` nor a bare `P = Idx<4>` (that pair takes the generic arm
    // below, where a product tag gates like a user name) -- while an
    // anonymous factor matches any factor at its position, the way an
    // untagged slot matches any slot, and extents are not compared, as
    // nowhere else here. Ahead of the generic arm because two DIFFERENT
    // product tags over the same names (one recording a factor's literal
    // extent, one not) are one space.
    | Some (ProductTag f1), Some (ProductTag f2) ->
        f1.Length <> f2.Length
        || List.exists2 (fun (n1: string option, _) (n2: string option, _) ->
               match n1, n2 with
               | Some a, Some b -> a <> b
               | _ -> false) f1 f2
        || (i1.Symmetry <> i2.Symmetry && i1.Symmetry <> SymNone && i2.Symmetry <> SymNone)
    | Some t1, Some t2 when t1 <> t2
                            && gatesNominally t1
                            && gatesNominally t2 -> true
    | _ ->
        i1.Symmetry <> i2.Symmetry && i1.Symmetry <> SymNone && i2.Symmetry <> SymNone

/// The context `unify` stamps on a unit mismatch it finds itself. Unify is a
/// pure type relation with no idea which seam called it (a call argument, an
/// `if`'s branches, a match arm, an annotation), so it names none: the
/// message reads "Unit mismatch: a vs b" unless the seam relabels it
/// (`withUnifyContext`). It used to say "in assignment" for every one of them.
let unifyUnitContext = ""

/// Relabel a unit mismatch `unify` found (see unifyUnitContext) with the
/// seam's own context; every other result passes through unchanged.
let withUnifyContext (context: string) (r: TypeResult<'a>) : TypeResult<'a> =
    match r with
    | Error (UnitMismatch (c, l, rr)) when c = unifyUnitContext -> Error (UnitMismatch (context, l, rr))
    | _ -> r

/// Swap the two sides of a mismatch `unify` reported: unify names its FIRST
/// argument as the expectation, so a seam that had to unify in the other
/// order (the new value first) flips the report back to expected / got.
let flipMismatch (r: TypeResult<'a>) : TypeResult<'a> =
    match r with
    | Error (TypeMismatch (a, b)) -> Error (TypeMismatch (b, a))
    | Error (UnitMismatch (c, l, rr)) -> Error (UnitMismatch (c, rr, l))
    | _ -> r

/// The variable at the end of an inference chain that holds an ARRAY, with
/// that array: what a second array met through the variable is compared with.
[<TailCall>]
let rec private findLeafInferArray (subst: Subst) (ty: IRType) : (int * IRArrayType) option =
    match ty with
    | IRTInfer id ->
        match subst.TryFind id with
        | Some (IRTInfer _ as next) -> findLeafInferArray subst next
        | Some (ArrayElem at) -> Some (id, at)
        | _ -> None
    | _ -> None

/// ONE VARIABLE, TWO LENGTHS (G534). A type variable standing for an array
/// may meet a second array of another length: `T^r` fixes element, rank and
/// symmetry, never an extent, so `shift(v: T^1, w: T^1)` takes a 3-array and a
/// 5-array. The variable then has NO static extent on that axis -- it types
/// both arrays, and whatever the callee returns at it. Keeping the first
/// array's literal typed the second one (a kernel's second row, a result that
/// is the second argument) at a length it does not have, and every walk and
/// compile-time subscript judgment downstream trusted it. The variable is
/// rebound with the unknown extent (`?`, read from the array at run time), as
/// the scalar arm above rebinds one to a promoted width.
///
/// `held` is the array the variable holds, `met` the one it met. A literal
/// against ANOTHER literal always disagrees. Against an extent that is no
/// literal it disagrees when `metIsValue`: the variable is the expectation
/// (unify's first side) and `met` is a value of unknown length. The other way
/// round the unknown belongs to a DECLARATION (`Idx<n>`, a `T^1` axis), which
/// claims nothing about the value. Dense plain records only: a compound or
/// orbit record's Extent is its class, not a length.
let private loosenHeldExtents (subst: Subst) (id: int) (held: IRArrayType) (met: IRArrayType) (metIsValue: bool) : unit =
    let plain (ix: IRIndexType) = ix.Rank = 1 && ix.Symmetry = SymNone && ix.IxKind = IxKPlain
    let disagrees (h: IRIndexType) (m: IRIndexType) =
        plain h && plain m
        && (match tryEvalIntIR h.Extent, tryEvalIntIR m.Extent with
            | Some a, Some b -> a <> b
            | Some _, None -> metIsValue
            | None, _ -> false)
    if List.exists2 disagrees held.IndexTypes met.IndexTypes then
        let ixs =
            List.map2 (fun h m -> if disagrees h m then { h with Extent = IRParam ("?", 0, IRTNat None) } else h)
                held.IndexTypes met.IndexTypes
        subst.Bind (id, mkArrayLike { held with IndexTypes = ixs })

/// The refusal of a type that would contain itself.
let infiniteType = "Infinite type detected"

let rec unify (subst: Subst) (t1: IRType) (t2: IRType) : TypeResult<unit> =
    let orig1 = t1
    let orig2 = t2
    let t1 = subst.Resolve t1 |> normalizeToNested
    let t2 = subst.Resolve t2 |> normalizeToNested
    // sec. 5.3 fast path: post-normalization, structural equality holds
    // iff the surface forms are equivalent under the mixed-slot identity --
    // catches concrete-on-both-sides cases without entering recursion.
    if t1 = t2 then Ok ()
    else
    match t1, t2 with
    | IRTInfer id1, IRTInfer id2 when id1 = id2 -> Ok ()
    // A var against a UNIT WRAPPER OF ITSELF. The unit-annotated arm below
    // unifies `IRTUnitAnnotated (inner, _)` with anything by dropping the
    // unit (units are judged by the unit rules, not by unify), so this pair
    // is `unify a a` -- trivially true. Reaching the occurs check instead
    // reported "Infinite type detected" for `row / reduce(row, (+))` in a
    // `T^1 -> T^1` function used as a kernel: the quotient's element is the
    // fold's element wrapped in the division's (dimensionless) unit, and the
    // eta wrapper's signature pin met the bare element var.
    | IRTInfer id, IRTUnitAnnotated (inner, _)
    | IRTUnitAnnotated (inner, _), IRTInfer id
        when (match subst.Resolve inner |> stripTagAnnotation with
              | IRTInfer id2 -> id2 = id
              | _ -> false) -> Ok ()
    // A value whose UNIT is open (UnitSig.Open) shares its number type with what it
    // meets, not its unit: `x * h` meeting a `Float64<area>`, or `x + h` beside `x`,
    // says `x` is a Float64 and leaves its unit to the cells.
    | IRTUnitAnnotated (inner, u), other when u.Open -> unify subst inner (IR.dropElemUnits other)
    | other, IRTUnitAnnotated (inner, u) when u.Open -> unify subst (IR.dropElemUnits other) inner
    | IRTInfer id, ty | ty, IRTInfer id ->
        let ty = IR.dropOpenUnits ty
        if occursIn id ty then Error (TypeMismatchErr infiniteType)
        else
            // A var-to-var bind must carry the HM-polymorphic flag to the
            // SURVIVING var. `polymorphicIds` is populated only at
            // LookupOrCreateTypeVar; every arm below ends in `Bind(id, ty)`,
            // so when `ty` is itself a var, `id`'s flag would otherwise die
            // with the bind and Zonk would default the survivor to Float64.
            // Seam that fires this: an UNANNOTATED return type -- unify of the
            // body's boundary `T` against the decl's fresh retType var demoted
            // `T` to a monomorphic Float64 function silently.
            (match ty with
             | IRTInfer id2 ->
                 subst.CopyPolymorphic(id, id2)
                 // ...and a derived variable's relation (abs(x) over x: T) to the survivor, or a call's
                 // instantiation would no longer copy it.
                 subst.MoveDerived(id, id2)
             | _ -> ())
            // Rank lower bound (stage-2 deduction): validate/propagate before
            // any bind. A too-low-rank array or a scalar violates the bound;
            // another inference var inherits it (max-join).
            let rankBoundViolation : TypeError option =
                match subst.GetRankLowerBound(id) with
                | Some k when k > 0 ->
                    (match ty with
                     | ArrayElem arr ->
                         if arr.IndexTypes.Length < k then
                             Some (RankBoundViolation (k, $"a rank-{arr.IndexTypes.Length} array"))
                         else None
                     | IRTInfer id2 ->
                         subst.AddRankLowerBound(id2, k)
                         None
                     | IRTScalar _ ->
                         Some (RankBoundViolation (k, "a scalar"))
                     | _ -> None)
                | _ -> None
            match rankBoundViolation with
            | Some e -> Error e
            | None ->
            // RANK-0 PIN (D1): a generic variable the body settled as a scalar
            // refuses an array; a var-to-var bind carries the pin (Bind).
            let scalarPinViolation =
                if subst.IsScalarPinned id then
                    match IR.stripUnits ty with
                    | ArrayElem _ -> Some (ScalarPinnedArray (ppIRType ty))
                    | _ -> None
                else None
            match scalarPinViolation with
            | Some e -> Error e
            | None ->
            // An ELEMENTWISE RESULT (`a > b` over `a: T`, "T with element
            // Bool") settled as a SCALAR says its open sources are scalars:
            // pin them, so an array instance is refused instead of the
            // elementwise result being truncated to one value (an explicit
            // `-> Bool`, an `if` condition).
            (match IR.stripUnits ty, subst.GetArityConstraint(id) with
             | IRTScalar _, (None | Some 0) ->
                 for s in subst.GetElemCastSources id do subst.PinScalar s
             | _ -> ())
            // Check arity invariant: T^k must unify with rank-k array
            match subst.GetArityConstraint(id) with
            | Some k when k > 0 ->
                match ty with
                | ArrayElem arr when arr.IndexTypes.Length = k ->
                    subst.Bind(id, ty); Ok ()
                | IRTInfer id2 ->
                    // Binding two inference vars: the invariant travels WITH
                    // the bind. `id` disappears behind `id2`, so unless `id2`
                    // inherits the pin every later `GetArityConstraint` reads
                    // None and the `T^k` annotation goes VACUOUS -- the same
                    // survivor problem `CopyPolymorphic` (above), the rank
                    // lower bound (one arm up) and `CopyLiteralDefault`
                    // (below) each already solve. There is nothing to defer
                    // to: no seam ever revisits a var-to-var bind.
                    //
                    // Seam that fires this is the one named in the polymorphic
                    // note above -- an UNANNOTATED return type, whose fresh
                    // retType var swallows the signature's `T^k` var. Measured:
                    // `function addrow(a: T^1, b: T^1) = a + b` used as a fold
                    // kernel (`reduce(g, addrow)`) had its params specialize to
                    // SCALARS and silently computed row sums, while the same
                    // function spelled `-> T^1` (retType = the same var, so no
                    // bind, so no loss) refused the scalar correctly.
                    (match subst.GetArityConstraint(id2) with
                     | Some k2 when k2 <> k ->
                        Error (GenericVarErr $"a `^{k}` type variable cannot unify with a `^{k2}` one: the caret pins an EXACT rank, so the two annotations describe different shapes")
                     | _ ->
                        subst.CopyArityConstraint(id, id2)
                        subst.Bind(id, ty); Ok ())
                | _ ->
                    // `ppIRType`, not `%A`: this arm's raw-union rendering
                    // ("got IRTScalar ETInt64") leaked F# constructor names
                    // into user-facing output, and the fold-kernel seam above
                    // now routes ordinary programs here.
                    Error (GenericVarErr ($"a `^{k}` type variable is a rank-{k} array, but this position supplies {(ppIRType ty)} -- the caret is a rank CLAIM, not a shorthand, so drop it (`T`) where the value is an element rather than an array. In fold-kernel position (`reduce(A, f)`) the parameters ARE the element type: a `T^1` kernel fits an array of rank-1 elements, not a rank-1 array of scalars."))
            | _ ->
                match subst.GetLiteralDefault(id) with
                | Some litE ->
                    // `id` is a literal var (numeric/bool kind): may WIDEN to a
                    // compatible scalar or DEFER to another var, but never binds
                    // to an array (routed through checkExpr's fill coercion) or a
                    // non-numeric type, and never narrows (TypeCheck.fs:6016).
                    match ty with
                    | IRTInfer id2 ->
                        match subst.GetLiteralDefault(id2) with
                        | Some litE2 ->
                            // Two literal vars: the survivor's kind is the wider
                            // -- within ONE numeric class (formalism 2.4: an
                            // integer literal never means a float).
                            match promoteElemType litE litE2 with
                            | Some p when sameNumericClass litE litE2 ->
                                subst.Bind(id, ty); subst.SetLiteralDefault(id2, p); Ok ()
                            | _ -> Error (TypeMismatch (t1, t2))
                        | None ->
                            // Defer to a plain var; carry the seed to the survivor.
                            subst.Bind(id, ty); subst.CopyLiteralDefault(id, id2); Ok ()
                    | IRTScalar targetE ->
                        match promoteElemType litE targetE with
                        // widen-only, and never across classes: an integer
                        // literal is no float (formalism 2.4); a float one
                        // embeds in a complex.
                        | Some p when p = targetE && literalMayMean litE targetE -> subst.Bind(id, ty); Ok ()
                        // an unsigned type too; the literal's own value is judged against
                        // it per instance (IRMono), as against Int32
                        | _ when isUnsigned targetE && (litE = ETInt32 || (litE = ETInt64 && targetE = ETNat64)) -> subst.Bind(id, ty); Ok ()
                        | _ -> Error (TypeMismatch (t1, t2))                    // narrow / incompatible
                    // An integer literal is a position where one is meant, as `checkPattern` and `checkExpr` have it for
                    // a target known at once: `match i % 2 with | 0 -> ..` met Nat<I> only when the loop gave i (G1361).
                    | IRTIdxTagged (IRTScalar (ETInt32 | ETInt64), _) | IRTNat _ when litE = ETInt32 || litE = ETInt64 ->
                        subst.Bind(id, ty); Ok ()
                    | _ ->
                        // arrays (-> fill coercion), tuples, funcs, strings...
                        Error (TypeMismatch (t1, t2))
                | None ->
                    subst.Bind(id, ty); Ok ()
    | IRTScalar e1, IRTScalar e2 when e1 = e2 -> Ok ()
    // Scalar unification: two concrete-and-different primitives are a real
    // type error, not promotable -- accepting via `promoteElemType` would
    // let an Int64-annotated param silently unify with Float64, truncating
    // values in C++. The rebind path stays alive only when at least one
    // side is an inference variable; with both concrete it would rewrite
    // types without binding anything -- silent acceptance.
    | IRTScalar e1, IRTScalar e2 ->
        match promoteElemType e1 e2 with
        | Some promoted ->
            let leaf1 = findLeafInferScalar subst orig1
            let leaf2 = findLeafInferScalar subst orig2
            match leaf1, leaf2 with
            | None, None ->
                // Both concrete: promoteElemType's "compatible wider type"
                // is a value-promotion fact (used by binop result-type
                // inference), not a type-equality fact. Refuse.
                Error (TypeMismatch (t1, t2))
            | _ ->
                let promotedTy = IRTScalar promoted
                leaf1 |> Option.iter (fun id -> subst.Bind(id, promotedTy))
                leaf2 |> Option.iter (fun id -> subst.Bind(id, promotedTy))
                Ok ()
        | None ->
            Error (TypeMismatch (t1, t2))
    | ArrayElem a1, ArrayElem a2 ->
        // ArrayElem matches IRTArrow with all-SIdx or all-SIdxVirt slots.
        // Rank must match, virtual/stored character must match.
        if a1.IndexTypes.Length <> a2.IndexTypes.Length || a1.IsVirtual <> a2.IsVirtual then
            Error (TypeMismatch (t1, t2))
        else
            // Per-index compatibility: shared indexPairIncompatible
            // predicate (see doc above unify) -- rank, tags, symmetry,
            // extents never compared.
            let indexMismatch =
                List.zip a1.IndexTypes a2.IndexTypes
                |> List.indexed
                |> List.tryFind (fun (_, (i1, i2)) -> indexPairIncompatible i1 i2)
            match indexMismatch with
            // A rank disagreement gets its own diagnostic: "expected X, got
            // Y" reads as a puzzle when the two slots hold the same cell
            // count and differ only in index-component span.
            | Some (slot, (i1, i2)) when indexRankDiffers i1 i2 ->
                Error (IndexRankMismatch ($"index slot {slot}",
                                          ppIndexType i1, max 1 i1.Rank,
                                          ppIndexType i2, max 1 i2.Rank))
            | Some _ -> Error (TypeMismatch (t1, t2))
            | None ->
                // ElemType is IRType, so this falls through to unify:
                // inference vars bind, primitives promote where compatible,
                // genuine mismatches error (same silent-narrowing hazard
                // scalar unification guards against).
                unify subst a1.ElemType a2.ElemType
                |> Result.map (fun () ->
                    findLeafInferArray subst orig1 |> Option.iter (fun (id, held) -> loosenHeldExtents subst id held a2 true)
                    findLeafInferArray subst orig2 |> Option.iter (fun (id, held) -> loosenHeldExtents subst id held a1 false))
    | IRTTuple ts1, IRTTuple ts2 when ts1.Length = ts2.Length ->
        List.zip ts1 ts2 |> List.fold (fun acc (a, b) ->
            acc |> Result.bind (fun () -> unify subst a b)) (Ok ())
    | FuncElem (a1, r1), FuncElem (a2, r2) when a1.Length = a2.Length ->
        // FuncElem matches IRTArrow with all-SVal slots (the unified function form).
        // Slot-by-slot arg unification followed by return-type unification.
        List.zip a1 a2 |> List.fold (fun acc (a, b) ->
            acc |> Result.bind (fun () -> unify subst a b)) (Ok ())
        |> Result.bind (fun () -> unify subst r1 r2)
    | IRTUnit, IRTUnit -> Ok ()
    | IRTNamed n1, IRTNamed n2 when n1 = n2 -> Ok ()
    | IRTLoop l1, IRTLoop l2 when l1.Kind = l2.Kind -> Ok ()
    | IRTComputation t1, IRTComputation t2 -> unify subst t1 t2
    // Two parameter packs unify by their base (element) type; the arity
    // variable NAME is diagnostics-only (each Poly occurrence mints a
    // fresh `r%d`) -- lets a recursive call on `tail` (`Poly<base, fresh>`)
    // flow into a parameter declared `Poly<base, r_orig>`.
    | IRTPoly (b1, _), IRTPoly (b2, _) -> unify subst b1 b2
    | IRTNat _, IRTNat _ -> Ok ()
    // The tag WILDCARD `Base<_>` (IRefAny), ahead of the strict
    // IRTIdxTagged and IRTUnitAnnotated arms so top-down match order makes
    // it permissive. Matches any tagged value, any unit-annotated value,
    // or a bare untagged scalar -- only the VALUE types unify; the
    // tag/unit is what the parameter declined to constrain. It does NOT
    // absorb the concrete tag it met: erases to its inner type at codegen,
    // carrying no more tag guarantee than an untagged int
    // (checkArrayIndexTags treats both the same). Propagating the tag
    // needs a rebindable inference variable behind the parameter.
    | IRTIdxTagged (wInner, IRefAny), other
    | other, IRTIdxTagged (wInner, IRefAny) ->
        unify subst wInner (stripTagAnnotation other)
    // IRTIdxTagged unification (parallel to IRTUnitAnnotated below): inner
    // types must unify (an int64 tag won't match float-tagged, even with
    // the same IdxRef); IdxRefs must be structurally equal (named needs
    // name match, anon needs nominalId match, extent ignored; mixed
    // named/anon never compatible). No asymmetric arms: strict, unlike
    // IRTUnitAnnotated -- a plain int can't flow to Nat<I> without a cast,
    // enforcing sec. 4.18.3's "untyped literal" rule.
    | IRTIdxTagged (inner1, r1), IRTIdxTagged (inner2, r2) ->
        let refMatch =
            match r1, r2 with
            | IRefNamed n1, IRefNamed n2 when n1 = n2 -> true
            | IRefAnon (id1, _), IRefAnon (id2, _) when id1 = id2 -> true
            | _ -> false
        if refMatch then unify subst inner1 inner2
        else Error (TypeMismatch (t1, t2))
    // IRTDist unification: strict, like IRTIdxTagged -- no asymmetric
    // arms, so a bare tuple of arrays never flows into a Dist (only the
    // dist intrinsic and dist-typed operators produce Dist values).
    // Carried orders must be EQUAL (different stochastic order is a type
    // error, not runtime); axes agree positionally under the same rule as
    // ArrayElem index types; element types unify recursively.
    | IRTDist (o1, e1, ax1), IRTDist (o2, e2, ax2) ->
        if o1 <> o2 || ax1.Length <> ax2.Length then
            Error (TypeMismatch (t1, t2))
        else
            let axisMismatch =
                List.zip ax1 ax2
                |> List.indexed
                |> List.tryFind (fun (_, (i1, i2)) -> indexPairIncompatible i1 i2)
            match axisMismatch with
            | Some (axis, (i1, i2)) when indexRankDiffers i1 i2 ->
                Error (IndexRankMismatch ($"Dist axis {axis}",
                                          ppIndexType i1, max 1 i1.Rank,
                                          ppIndexType i2, max 1 i2.Rank))
            | Some _ -> Error (TypeMismatch (t1, t2))
            | None -> unify subst e1 e2
    // IRTArrow: slot-by-slot unification. Slot kinds (SIdx/SIdxVirt/SVal)
    // must agree; SIdx/SIdxVirt need matching index identity (id, tag);
    // SVal recurses. Result types also unify; Identity field is metadata.
    | IRTArrow (s1, r1, _), IRTArrow (s2, r2, _) when s1.Length = s2.Length ->
        let unifySlot acc (sa, sb) =
            acc |> Result.bind (fun () ->
                match sa, sb with
                | SVal ta, SVal tb -> unify subst ta tb
                | SIdx ia, SIdx ib | SIdxVirt ia, SIdxVirt ib ->
                    if ia.Id = ib.Id && ia.Tag = ib.Tag then Ok ()
                    else Error (TypeMismatch (t1, t2))
                | _ -> Error (TypeMismatch (t1, t2)))
        List.zip s1 s2 |> List.fold unifySlot (Ok ())
        |> Result.bind (fun () -> unify subst r1 r2)
    // Unit-annotated types: when BOTH sides carry a unit signature they
    // must agree -- this is what makes bindings and function boundaries
    // unit-checked. The asymmetric arms stay permissive: bare values flow
    // freely into/out of annotated positions (how units are introduced).
    | IRTUnitAnnotated (inner1, u1), IRTUnitAnnotated (inner2, u2) ->
        // Inner types first, then the signature check. The order matters only
        // for diagnostics: a bare-quantity ascription (`t : speed`) carries a
        // FRESH inner var, and binding it before a signature rejection lets
        // the error render `Float64<speed>` rather than `T?n<speed>`.
        // (unitCompatible also demands NOMINAL agreement: same quantity, or
        // at least one side structural.)
        unify subst inner1 inner2 |> Result.bind (fun () ->
            if not (unitCompatible u1 u2) then
                Error (UnitMismatch (unifyUnitContext, ppUnitSig u1, ppUnitSig u2))
            // Same dims, different MAGNITUDE (`day` into a `second` slot).
            // Convertible, but unify is a pure type-level relation with no
            // expression in hand to multiply, so it cannot bridge the factor
            // here -- reject and name it rather than let the raw number
            // through. The scalar +/-/comparison seam is where a conversion
            // is actually inserted.
            elif not (unitSameScale u1 u2) then
                Error (UnitMagnitudeErr (sprintf
                        "these values relate %s and %s: same dimensions, but magnitudes differing by the factor %s. Scale the value explicitly, or annotate it as %s"
                        (ppUnitSig u1) (ppUnitSig u2)
                        (ppUnitScale (unitConversionFactor u2 u1)) (ppUnitSig u1)))
            else Ok ())
    | IRTUnitAnnotated (inner, _), other | other, IRTUnitAnnotated (inner, _) -> unify subst inner other
    | _ -> Error (TypeMismatch (t1, t2))

// 1b. Let-Generalization (Hindley-Milner Polymorphism)

/// A type scheme: a type with universally quantified inference variables.
/// E.g., `let id = lambda(x: T) -> x` gets scheme `forall {#10001}. #10001 -> #10001`.
type TypeScheme = {
    QuantifiedVars: int list   // Inference variable IDs that are universally quantified
    Body: IRType               // The type (resolved), with quantified vars still as IRTInfer
}


/// Collect free (unresolved) inference variable IDs in a type.
let rec freeInferVars (subst: Subst) (ty: IRType) : Set<int> =
    match subst.Resolve ty with
    | IRTInfer id -> Set.singleton id
    | IRTScalar _ | IRTUnit | IRTNamed _ | IRTNat _ -> Set.empty
    | IRTTuple ts -> ts |> List.map (freeInferVars subst) |> Set.unionMany
    | IRTComputation t -> freeInferVars subst t
    | IRTPoly (t, _) -> freeInferVars subst t
    | IRTLoop lt ->
        Set.union
            (lt.ArrayTypes |> List.map (freeInferVars subst) |> Set.unionMany)
            (lt.KernelType |> Option.map (freeInferVars subst) |> Option.defaultValue Set.empty)
    | IRTUnitAnnotated (inner, _) -> freeInferVars subst inner
    | IRTIdxTagged (inner, _) -> freeInferVars subst inner
    | IRTDist (_, elem, _) -> freeInferVars subst elem
    | IRTArrow (slots, ret, _) ->
        let slotVars =
            slots |> List.map (function
                | SVal ty -> freeInferVars subst ty
                | SIdx _ | SIdxVirt _ -> Set.empty)
            |> Set.unionMany
        Set.union slotVars (freeInferVars subst ret)
    | IRTGroupKeys _ -> Set.empty

