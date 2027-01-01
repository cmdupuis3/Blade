# Blade Features Catalog

Exhaustive list of Blade language features. This document is the census; semantics live
in [formalism.md](formalism.md) and the per-module feature docs.

**Status vocabulary.** *Core*: implemented and pinned by a corpus category or test block
(`blade test <key>`). *Partial* / *Partly Done*: implemented with stated gaps. *Experimental*:
implemented behind an opt-in knob. *Planned*: designed, not built — writing it is an error
today. *Speculative*: an idea without a design commitment. Rows were re-verified against the
compiler (`blade check` / the corpus) on 2026-09-27; when a row and the corpus disagree, the
corpus wins.

---

## 1. Scalar values and primitive types

| Feature | Usage | Status | Description / Notes |
|---------|-------|--------|---------------------|
| Scalar types | `Int32/Int64/Float32/Float64/`<br>`Complex64/Complex128`, `Nat32/Nat64`, `Bool`, `String`, `Char`, `Void` | Core | Only bit-sized names: the width-less `Int` / `Float` / `Double` are refused (BL1004, steered to `Int32`/`Int64` / `Float32`/`Float64`). A literal's width comes from its context and DEFAULTS small (§2.4): an integer literal is `Int32` (`Int64` past Int32's range), a float literal `Float32` (`Float64` outside Float32's finite range), `complex` of defaulted floats `Complex64`; index-like integers are `Int64`. `Nat32` and `Nat64` are the unsigned integers, `Nat` the short spelling of `Nat64`; `Nat<I>` (or `Nat64<I>`) over an index type is an index value, a signed position in 64 bits, and `Nat32<I>` one in 32 (§5a) |
| Explicit numeric casts | `Float32(x)`, `Float64(extents(a))`,<br>`Int64(floor(x))`, `Complex128(r)` | Core | Scalar type name in call position; shadowable plain-call intrinsic. Complex→real refuses (BL3019: project with `real`/`imag`/`abs`/`arg`); float→int only through a floor/ceil visible at the cast site. A literal must fit the cast's type (`Int32(5000000000)` is BL3020; cast a name to wrap on purpose). A cast converts the element only: arrays (and generic `T` / `T^k` operands) keep their shape, symmetry and units. Nothing converts implicitly: an int/float mix in arithmetic or a comparison, an integer into a float parameter or binding, two non-literal widths of one class -- all BL3020 (a literal adapts within its class only) |
| Fused multiply-add | `fma(a, b, c)` | Core | `a*b + c` rounded ONCE; Float64 scalars; shadowable plain-call intrinsic. Its own IR node, so it is bit-identical across the compiled, interpreted and LLVM lanes under any `BLADE_FP_CONTRACT` (unlike `a*b + c`). The building block of error-free transformations / double-double arithmetic. AD: partials b, a, 1 |
| Type variables | `A -> B -> ...` | Core | Same letter = same type in a signature |
| Complex conjugates | `conj(x)` | Core |  |
| Units of measure | `Unit meters`, `Float64<velocity>`,<br> unit arithmetic | Core | Annotations on primitive types only. A kernel, a lambda without annotations and a generic function are judged at the units they are applied to ([formalism.md](formalism.md) §2.4). Two scales of one unit convert (`Unit km = 1000 * meter`); where one of them is that of a parameter that writes no unit, the unit of the result has to be written, or it is BL3041. A module's unit may be written `Lib.meter` |
| Unit-carrying type variables | `T<time>^r`, `T<time>` | Core | The caret marks the head as a VARIABLE rather than a named type; `T<time>` has any rank and `T<time>^0` is one cell, of one element type, as `T` and `T^0` are (formalism 5.1). A misspelled unit is BL3015 in either spelling. A head naming a real type keeps its ordinary meaning |
| Concrete-element caret | `Float64^1`, `Int64^2`, `Bool^1`, `Speed^1` | Core | The left-hand side of `^` decides: a type gives an array type, a unit a unit power (`meters^2`), a value an arithmetic power (`Idx<N^2>`). A built-in scalar or a DECLARED type (alias, struct) under the caret is the array's ELEMENT, not a type variable: `Float64^1` is a dense rank-1 array of Float64 of any extent (an Int64 array is refused), `Speed^1` one of `Speed`, `Float64^0` is `Float64`; a declared head that is itself an array type is refused (BL1004). Same lowering as `Float64<day>^1`. DENSE only: a compact argument (`SymIdx`, `AntisymIdx`, ...) is refused at the call (BL3001), never densified, and by `T^2` too -- declare the concrete type (`Array<Float64 like SymIdx<2, 3>>`) to accept one. The rank must be an integer literal (BL1004); for any element write `T^1`. `Int32^1` takes an Int32 array, and a literal array adapts to it |
| Bounded primitives | `Float64<min=0, max=1>`, `Float64<psu, min=0.0>` | Core | Runtime-checked bounds (BL8001), composing with units; checked at a `let` or `let static` annotation, an expression ascription `e : Bounded`, a parameter (on entry) and return of a function or a lambda, a struct field and every later assignment, including through a type alias |
| Mutually constrained types | `type V1 ... and V2 ...`<br>`where <constraint>` | Core | Joint assignment required |
| Boolean Operators |  `&&`/`\|\|`/`!` | Core | the literals are `true` / `false` only (`True` / `False` are refused with a steer, BL1003) |

## 2. Bindings, mutability, staticness

| Feature | Usage | Status | Description / Notes |
|---------|-------|--------|---------------------|
| Let-binding | `let static`/`let`/`let mut` | Core | `static` denotes "statically evaluable" and is also the immutable tier — there is no separate `const` keyword |
| Parameter borrowing | `x: T` immutable, `x: mut Array<...>` mutable | Core | `mut` parameters are ARRAY-only; element writes alias the caller's array. A `mut` scalar parameter is BL4005 (return the value instead) |
| `static` literals | `let static a = 5` | Core |  |
| `static function` |  | Core | compile-time evaluable, also over a run-time argument of which its body reads only the `rank`, the static `extents` or the `arity` (formalism 5.4); reaches type positions through a `let static` (`let static m = triangle(n)`, then `Idx<m>`) or called there, `Idx<triangle(n)>` (`static/9330`). One that returns a wider tuple at each step only unfolds: usable in a `let static` or a static former, BL4002 at run time |
| `static` parameters | `f(N : static Nat)`  | Planned | usable in return types |
| Static type functions | `static type Vec<N> = ...` | Planned | type-returning vs value-returning split keeps the type system decidable |
| Fused assignment | `+=`/`-=`/`*=`/`/=` | Core | Mutable variables only |
| Whole rebinding beside a read of the array | `rd(arr, { arr = [7]; 0 })` | **Refused** (BL6002) | a name an assignment rebinds (an array rebound whole, a scalar or function-typed `let mut`) is read where it is written, in every position (an argument, a tuple member, the base of a read or of an element store, a fold operand); an operation that traverses an array name while it runs a callable (a map or composed kernel, a sort key, a mask predicate, `contains`) traverses the array the name held when it began; the shapes no lane can keep in order are refused: a block operand that rebinds the array beside an earlier operand reading it; a rebinding call held in place behind an earlier read of the array while a later operand computes over it; a fold whose kernel, seed or folded computation's kernel may rebind the array it traverses; and a traversal whose callable both rebinds the name and writes its elements (a call through a function-valued parameter is judged by what the program passes for it). Give the rebinding its own statement, or read a copy first (`let a0 = arr \|> compute`) (formalism 2.4; corpus `failure-contract/388`, `389`, `497`-`522`) |

## 3. Arrays and array types

| Feature | Usage | Status | Description / Notes |
|---------|-------|--------|---------------------|
| Arrays as functions | `A(i, j) ≡ A(i)(j)` | Core | `Array<T, I, J> ≅ I → J → T` |
| Three-phase type model | abstract `T^r(σ)` =><br> index-typed `T^(I₁,...)` =><br> concrete `Array<V like I₁,...>` | Core |  |
| Array literals | `[1, 2, 3]` | Core | nested for rank ≥ 2 |
| Ragged literals | `[[1, 2, 3], [4, 5]]` | Core | Array literal rows of uneven length build `RaggedIdx`-typed arrays |
| Dimensional currying | `let A: T^3 = ...;`<br>`let B: T^2 = A(i)` | Core | Partial indexing yields lower rank; cache-optimality by construction |
| Poly-indexing | `A(indices)` with tuple;<br> `all_indices(A)` iteration | Planned | Index multiple dimensions at once with a tuple of indices (`all_indices` is unbound today) |
| Computational (lambda) indices | `Dual`, `Symbolic`, thunks | Speculative | v10 §5.5; structural vs computational index separation |
| Arrays of functions | `models(lat, lon)(params)(t)` | Core | Free mixing of functions and indexing |
| Extent tuples | `extents(A)` | Core | Static-first evaluation; rejects ragged/grouped dims with guidance |
| Mutation of array elements | `A(i) = v`, `A(i,j) += v` | Core | Allowed for mutable arrays, but unidiomatic |

## 4. Array combinators (ArrayExpr layer)

| Feature | Usage | Status | Description / Notes |
|---------|-------|--------|---------------------|
| Array type lifting | `pure` | Core | Lifts an `Array` to an `ArrayExpr`. Usually implicit, but available explicitly. |
| Hard transpose | `transpose` | Core | Symmetric identity and antisym negation. |
| Zip | `zip(A, B, C)` (n-ary, tuple elements, symmetry intersection) | Core | Turns a tuple of arrays into an array of tuples. Checks symmetry intersection. A loop walks its members; used as a value it is the waiting map of the tuples: `z \|> compute`, `z(i)` (`loops/9310`, `9311`) |
| Outermost stack | `stack(A, B, C)` (new leftmost dimension, fresh symmetry class) | Core | Stack arrays along a new leftmost dimension. |
| Concatenation | `join(A, B, ..., d)` | Core | Concatenate arrays along dimension `d` |
| Segmentation | `subset(A, d, lo..hi)`, `let (l, r) = split(A, d, i)` | Core | The positions lo..hi of axis d, as a copy; a split is the two subsets 0..i and i to the end. The bounds and the axis's length may be known only at run time (C++ and the interpreter; LLVM falls back). Both words are reserved. All three lanes, `ad.grad` and `ad.jvp`; `A, B == split(join(A,B,d), d, i)`; [features/subset-split.md](features/subset-split.md) (`stack-join/016`-`038`, `ad-jvp-comb/223`-`228`) |
| Range and position subscripts | `v(1..3)`, `v(ix)`, `M(1..3, 0..2)` | Core | The read lifted over the positions, a copy; a store into one is BL4005 ([features/subset-split.md](features/subset-split.md), `stack-join/9320`, `9321`) |
| Array fallback | `<\|:>` (nullptr-safe sparse access) | Core | `A <\|:> B` reads `A` where allocated, else `B`; `corpus/fallback` |
| Dimension decoupling | `decompact(A, n: Nat)` | Core | Expand symmetric/antisymmetric compact storage to dense along an axis |
| Other array ops | `diag`, `reverse(A, d)` (array op), `shift` | Speculative | Unbound today; `reverse<I>` and `halo<I, ...>` virtual arrays cover the common cases |
| Stencil bundles | `align` / `stencil` (sugar) with `StencilSpec`, boundary modes | Speculative | Unbound today; neighbor access is `halo<I, [offsets]>` |


## 5. Index types

| Feature | Usage | Status | Description / Notes |
|---------|-------|--------|---------------------|
| Simple index type | `Idx<n: Nat>` | Core | Index type of length `n` |
| Enumerated index type | `EnumIdx<S: Enum>` | Core | enumerated categories; string/sparse key domains. Also drives `group_keys` case 2 |
| Bounded index type | `BoundedIdx<l: Nat, u: Nat>` | Core | Internal use only. Erases to runtime bounds |
| Symmetric index type | `SymIdx<r:Nat, n:Nat>`, `SymIdx<r, <I₁, …, I_d>>` | Core | `r` mutually symmetric dimensions of length `n`; over a product frame `<I₁, …, I_d>` (what a `comm` group over a d-dimensional array deduces, formalism §8.4) each position is a whole d-tuple: read with r·d per-dimension coordinates or r flat compound positions (formalism §3.2), nominative in its factors |
| Antisymmetric index type | `AntisymIdx<r, n>` | Core | `r` sign-tracked mutually antisymmetric dimensions |
| Hermitian index type | `HermitianIdx<n>` | Core | 2-D Hermitian index type. `A(i,j) = conj(A(j,i))` |
| Compound index type | `CompoundIdx<mask: bool^r>` | Core | `r`-dimensional sorted (lex-enumerated) semi-dense index type ideal for relatively dense grids; inherits dimensions from the `mask` array. An array over it is over a subset of the mask's axes, and prints as `subset of P`; with a `let static` mask over one `EnumIdx` it is over the `EnumIdx` of the kept values. A parameter of open length takes one. |
| Ragged index type | `RaggedIdx<lengths>` | Core |  |
| Dependent index type | `DepIdx<I, f: Nat -> Idx<N>>` | Partial | The semantic model (formalism §3.6): `RaggedIdx`, `SymIdx` currying remainders and `IrrepsIdx` are its built instances; an array may be declared over a written `DepIdx` (from a literal, mapped by row or by cell), an imported alias of one reads its own module's names; `range<DepIdx<..>>`, iteration without an array, is refused (BL4003): use a constrained domain |
| Equivariant index type | `EquivIdx<n, G, ρ>` | Planned? | group-representation-annotated indices |
| Enumerable constrained domain | `range<R>`, `Array<T like R>` over a `static struct R ... where ...` | Core (v1) | the struct's solution set as the iteration space, lex order, one positional kernel param per field; linear conjuncts (`i - j <= w`, `abs(..) <= w`, `l3 <= l1 + l2`, `m1 + m2 == m_out`) enumerate in CLOSED FORM (Fourier–Motzkin-projected difference constraints, affine level bounds; uncapped), anything else is tabled below the 100,000-cell box cap with a BL4010 advisory or refused BL4020 above it; `Int32` and `Nat` fields (`let static` bounds and half-widths in `Int32` fields are a checked compile-time conversion; past Int32 is BL4001, use `Int64<...>`); SparseIdx-shaped output. CONSUMERS of a closed-form domain, all three lanes: a fold over the map (`reduce(method_for(range<R>) <@> k, op)`, top level or a function body) STREAMS the affine nest -- no array, no key table (C++: nested `for`s with affine `max`/`min` bounds, a licensed fold kernel as `omp simd reduction` on the innermost field; LLVM: the same nest; interpreter: the same plan); a materialized map (`|> compute`) is FILLED by the nest and keeps a sparse key view of the same lex order for keyed reads `R((i, j))`; `blade plan` prints a `[domain-enum v1]` line per consumer. A TABLE-enumerated domain's map cannot be folded unforced (BL7004 by name; LLVM refuses its range by name); force it first. `where omp` on the fold kernel also opens one thread team in the C++ lane (formalism 3.5). Not yet: a closed form for congruences, symmetric storage over a domain, static elision of the `(i : I)` cast checks inside a domain kernel (g++ folds them from the loop bounds); [features/domains.md](features/domains.md); corpus `index-types/260-267`, `domains/` |
| Sparse index type | `SparseIdx<keys>` | Core | explicit valid-key enumeration (rank-1 array of Nat tuples; `static` list or runtime tuple-array) with hash-table lookup. Tuple indexing with wildcards for partial gathers. Built with  `sparse(values, keys)` |
| Orbit (iterated-wreath) index type | `OrbIdx<[(r₁,s₁), ..., (r_d,s_d)], n>` | Partial | flat list of `(rank, ±)` levels, OUTERMOST-LAST, over one extent; group `S_{r₁} ≀ ... ≀ S_{r_d}` on `∏rᵢ` raw axes, character the product of the level signs. **Depth ≤ 1 is fully supported and is not a new type**: `[]` normalizes to `Idx<n>`, `[(r,+)]` to `SymIdx<r,n>`, `[(r,-)]` to `AntisymIdx<r,n>` — the same records, so the same storage, iteration and printing. Rank-1 levels drop at either sign. **Depth ≥ 2 is DEDUCED-ONLY**: a `comm` tie over a repeated compact argument produces the class — gated for soundness when the inner class carries a `-` level, where the tie additionally requires the kernel provably sign-odd in each argument (`h(-p,q) = -h(p,q)`, e.g. `p * q`; refused with BL4015 otherwise, `p + q` included) — and such a value is allocated (closed-form iterated binomial), filled by the segment-peeled `orb_visit` nest, printed, subscripted at any raw tuple `W(i,j,k,l)` (flat coordinates; a mirrored tuple returns the signed cell, a zero-set tuple returns 0; each coordinate is a position or a label of the base axis, checked as a compact group's is, BL8006), fully decompacted with `decompact(W, 0)`, and round-tripped through a Zarr store (the spec_version 2 `"orbit"` head over the flat canonical pool — [providers/ZarrTriangularSpec.md](../src/providers/ZarrTriangularSpec.md); depth-1 classes keep their `sym`/`antisym` spelling on disk). Still refused with BL4003: WRITING the class down as an annotation (a Zarr store is now a producer, but the annotation also admits classes nothing produces), `reduce`/`prodsum` over the pool (decompact first), partial subscripts, partial (per-level) decompaction, `transpose`, provider I/O outside Zarr. Design history: `git log -- docs/plans` (the orbit-index-type and OrbIdx-decompaction plans were retired once built); proofs in [proofs.md](proofs.md) |
| Nested/mixed symmetry | `NestedSymIdx` (elasticity),<br> `RiemannIdx` (curvature) | Speculative | Cardinality formulas specified. `RiemannIdx` is shorthand for `OrbIdx<[(2,-), (2,+)], n>` |

### 5a. Index type features

| Feature | Usage | Status | Description / Notes |
|---------|-------|--------|---------------------|
| Named index types | `type LatIdx = Idx<360>` | Core | Named index types are required for comparison. Unnamed index types are always considered distinct. |
| Arithmetic on index values (positions) | `i + 1`, `(k * 8) / 4`, `abs(i - j)`, `range<I> + 1`, `reduce(range<I>, (+))` | Core | An index value is an Int64 (an Int32 where the program writes `Nat32<I>`) carrying its index type as a unit: arithmetic with integers and other index values is integer arithmetic whose result is a POSITION of the left operand's type, never proved in range (a subscript of it is checked, BL8006, in every lane; into a slot of another named type it is BL4003); beside a float it is BL3020 (`Float64(i)`); an annotation may drop the type (`let p: Int64 = i`). The same verdict and value whether the operand's type is written (`i: Nat<I>`, `(1 : I)`) or inferred (G289; formalism §3.10, corpus `index-types/737-743`) |
| Index type tags | `Idx<n: Nat, Tag: String\|Enum>` | Planned | A second type argument does not parse today; NAMED index types (above) give the same nominal distinction |
| Index type composition | `Sym<I,I>`, `Antisym<I,I>` | Planned |  |
| Index transforms | `flip`, `rename`, `align` | Speculative | All explicit, no implicit conversions; none is bound today (`subset` is, above) |


## 6. Virtual Arrays

| Feature | Usage | Status | Description / Notes |
|---------|-------|--------|---------------------|
| Range | `range<Idx<n>>` | Core | Emit raw index as an array argument |
| Reverse | `reverse<Idx<n>>` | Core | Emit indices in reverse order |
| Halo | `halo<Idx<n>, [-1, 0, 1]>` | Core | Apply a rolling window centered at `0` |

## 7. Functions and kernels

| Feature | Status | Notes / sources |
|---------|--------|-----------------|
| Functions | Core |  |
| Commutativity groups → commutativity vector | Core |  |
| Lambdas (`lambda(a, b) -> ...`) | Core | Anonymous functions |
| Callable bodies read a deferred map privately | Core | a named function, a lambda and a block-local function behave identically aside from naming, in a call and in a kernel slot (map or fold kernel, join leg, composition or `<$>` stage, `sort` / `group_by` key): a deferred module map, or a map local to a top-level block, that a callable uses is evaluated privately where a call or a traversal's cell executes the use -- never where the closure is formed or a traversal starts, and never printed because of it; an uncalled callable, an untaken arm and a kernel over zero cells force nothing; a callable returning the map whole returns its cells, but a binding of the call is a view of the map, so writing through it is BL4005 (`\|> compute` the call first; gap G390); an off-spine use of a map that may fail, which the compiler cannot place inside its branch, is refused (BL6002). All three lanes (formalism 10.2, "A callable body reads privately"; corpus `failure-contract`, lambda / named-function twins) |
| Sectioned operators `(+)`, `(*)`, ... as kernels; single-wildcard partial application `f(_, y)`; curried under-application `f(5)` | Core | Multiple wildcards rejected by design; a section with a bound operand (`(/) x`) does not parse — write a lambda |
| Reynolds operators — `reynolds(g)`, `reynolds(g, Antisymmetric)` (partial `positions=[...]`: Planned) | Core | The surface combinator is the VALUE-LEVEL wrapper (permutes kernel arguments; H = Sₙ by construction) — output symmetry still follows H ∩ Stab, so identity is required (dense output for distinct arrays, pinned by reynolds/013). The proof tower's per-dimension INDEX-LEVEL Reynolds (`reynolds_full_product_symmetry`, lossless canonical access) is a distinct prospective operator, not currently a surface construct |
| `gram` — Gram-matrix construction (dense / symmetric / Hermitian) | Core | `corpus/index-types` 066–069; differential oracle in `tests/Oracles.fs` (Gram-Hermitian was an oracle lesson); not in v10 |
| `hermitian` — adjoint operator | Core | `corpus/index-types` 070; not in v10 |
| `gram_apply(A, B, x)` — the action of `gram(A, B)` on a vector without forming the Gram matrix (two rank-1 temporaries; BLAS route = transposed gemv + gemv; reverse-mode adjoint action is itself a `gram_apply`) | Core | `corpus/math` 077–082, `corpus/ad-jvp-comb` 109, emission and policy pins in `tests/LinAlgTests.fs`; [features/streaming-reductions.md](features/streaming-reductions.md) |
| `zero` kernel (monadic zero: zeros shaped by the loop's S-dims) | Core | In a recursive kernel's `\| 0 ->` arm `zero` is the zero value, not the surrounding operation's identity — write the identity literal (`\| 0 -> 1` for a product; `corpus/arity/024`). Identity resolution and the implicit `f(())` base case are Planned (a recursive `Poly` kernel with NO `\| 0 ->` arm fails IR validation today, BL6001). The zero VALUE is defined at every type that has one (formalism §10.4): String `""`, a struct fieldwise (nested structs, String/Bool/complex fields, static-shape array fields zero-filled), a tuple componentwise; a sum type has none and is refused (BL7004); `corpus/zero-combinators` 010–014 |
| Arithmetic symmetry annotations (`(+)` Symmetric, `(-)` Antisymmetric, ...) driving comm inference | Core | v10 §7.1.2 |
| Elementwise vs bracketed operators: `+` vs `[+]` | Core | Elementwise ops (e.g. `+` or `(+)`) provide sugar for `A op B = method_for(zip(A, B)) <@> op`; the axes pair by position, a named one with the same name or with an unnamed one (formalism 7.3); as opposed to bracketed ops, which use Blade-native outer-product spaces: `A [op] B = method_for(A, B) <@> op`. |
| Geometric primitives (`norm`, `dot`, `cross`) with equivariance signatures | Planned | Unbound as core names today; use `reduce`, `prodsum`, `hypot`, `stats.mean`, `arrays.sum`, `m.matmul` |
| `min`, `max`, `round`, `trunc`, `sign`, `hypot`, `erf`, `log2`, `log1p`, `expm1`, `pi` | Core | `min` and `max` take two scalars or go cell by cell; the largest of an array is `reduce(xs, max)`. [features/math-functions.md](features/math-functions.md) |

## 8. Loop objects and iteration

| Feature | Usage | Status | Description / Notes |
|---------|-------|--------|---------------------|
| Loop combinators | `method_for(A₁...Aₙ)` <br> `object_for(f)` | Core | Builds a loop nest of deferred depth and type |
| Deferred maps: forcing, aliases, printing | `let g = L <@> k`; `let g2 = g` | Core | a pure deferred map is evaluated where a FORCING use executes (positional read, eager array op, call argument, `\|> compute`) and fused into a fold/map/join; a WRITE through it (element, reassignment, any view / alias / rebinding, a written `mut` parameter down any call chain, a callback) is refused, BL4005; a write to its INPUT while a use of it follows is refused too (the borrow: BL4005 at the write; `\|> compute` detaches; a callable's or kernel's use counts where it executes, so a map only callables and kernels read is free after its last such use, `deferred-borrow/059`-`063`), so every reading of it sees the same cells; a top-level alias is the SAME deferred value -- it evaluates nothing and a fold through it fuses; a deferred map and its top-level aliases print as one class, under every name, iff a MODULE-LEVEL forcing use (outside every callable body) forced any member -- a map only callables use is evaluated privately and never prints (section 7, "Callable bodies read a deferred map privately"); a block / function-body alias is a local copy; the lets of a top-level block are statements, each forcing its own reads after the block's earlier lets (formalism 10.2, "Aliases and printing of deferred maps"; corpus `loops/540`-`561`, `576`-`588`, `failure-contract/201`; the LLVM lane declines a few shapes and the program falls back to the C++ lane, `loops/544`'s run-time-extent return among them) |
| S-dimensions |  | Core | S-dimensions derived from rank gap at kernel call. Rank gap = arg rank - parameter rank |
| T-dimensions |  | Core | Derived from kernel output dimensions |
| Virtual arrays | `range<I>`, `reverse<I>`, etc. | Core | Index type maps to yield or reorder indices. Behaves as an array with no content. `range<SymIdx<r, N>>` / `range<AntisymIdx<r, N>>` hand the kernel each canonical cell's index tuple `i₁ ≤ … ≤ i_r` (strict for AntisymIdx), formalism §7.3 (loops/170-175) |
| Anonymous ranges | `m..n` | Core | Half-open, equivalent to `range<Idx<n-m>> + m`; a first-class rank-1 array value: lifts elementwise (`x0 + dx * Float64(0..n)`), folds (`reduce(0..n, (+))`), materializes when bound bare or `\|> compute`d |
| Multi-dimensional for-loops | `(for (A, B)) <@> f`, `(for f) <@> (A, B)` | Core | Shorthand for `method_for` / `object_for`; allows co-iterations with `in`. The five forms: formalism §7.4 (the poly `for args in SymIdx<...>` form is Planned) |
| Co-iteration | `for (A, B) in range<I> <@> ...` | Core | Iterate elementwise over a shared index space. |
| Zero-level application | `object_for(f) <@> x` with `f` taking `x` whole | Core | S = 0: the application IS the call `f(x)` -- one term, its value (signed zero included) and first failure the call's, in every lane (formalism §7.2). A scalar result is lowered to the call before the lanes split (index-types/543-544; LLVM compound operands fall back to C++, gap G64); a COMPACT result (a packed `SymIdx` / `AntisymIdx` / `HermitianIdx` array) is lowered to the call at typecheck (symmetry/174) |
| Compact kernel cell | a map whose kernel returns `SymIdx` / `AntisymIdx` / `HermitianIdx` data, with an outer iteration dimension | **Refused** (BL4004) | A grouped compact output (one packed pool per S-cell) is not built (gap G67, formalism §8.4 step 5); store a dense cell (`decompact(h, 0)`) or write the flat map; the zero-level application and a direct call return the packed array (symmetry/142-144, 174, 175) |


## 9. Polymorphism

| Feature | Usage | Status | Description / Notes |
|---------|-------|--------|---------------------|
| Rank polymorphism | `method_for(A) <@> mean` over any rank of `A` | Core | In KERNEL position every function is rank-polymorphic by S/T classification: `mean(row: T^1)` applied through a loop object consumes one axis and the loop supplies the rest. A DIRECT call does not broadcast or reduce rank (`mean(A)` on a rank-2 `A` is BL3001); a function over a bare `T` takes an array whole and its elementwise body co-iterates it, while a written `T^0` declares a scalar and refuses an array (BL3001, as `Float64^0` does) |
| Arity polymorphism | `function moment(A: Poly<T^k>)` | Core | Stricter than variadic functions, arity-polymorphism guarantees well-typed functions returning different types depending on arity |
| Rank | `rank(A: T^r)` | Core | Static function; integer rank of array, read off its type, so statically evaluable: `let static m = rank(xs)`. A call in the operand must be a statically evaluable one (BL3028: bind any other call first) |
| Arity | `arity(A: Poly<T^k>)` | Core | Static function; integer arity of poly-pack; statically evaluable (`let static n = f(xs, ys)` where `f` reads only `arity` of its pack) |
| Poly-pack destructuring | `let head :: tail = args` | Core | Nested tuples; identity groups (neighboring identical arrays only). The tuple-pattern spelling `let (head, tail) = args` is refused (BL3004) |
| Arg pack indexing | `args[k]` | Core | The `k`th element of poly-pack `args`. Also valid for general tuple arg packs. `args(k)` on a pack or `t(k)` on a tuple is refused (BL3036), and `a[i]` on an array too (BL3035): `[]` projects, `()` subscripts (design-finding note 7, `tuples/305`-`308`) |
| Recursion depth | `nth` | Planned | Refused today (BL3033; it used to evaluate to 0 at every depth); corpus `arity/056` |

## 10. Combinator algebra

Laws are stated in the formalism. The MonadPlus laws hold exactly as stated — left zero, both identities,
left distribution (plus right zero), and right distribution provably fails for
the computation monad.

| Combinator |  | Role |
|-----------|--|------|
| Apply | `<@>` | Apply kernel to loop / arrays to object-loop |
| Pipe | `\|>` | Apply the preceding arg as the last argument of the subsequent arg; `f(a) == a \|> f` |
| Monadic | `>>=`, `pure`, `<$>` | Monadic bind, pure, functor. Computation monad (bind = loop-nest flat_map at the value level). `<$>` is FUSED into the producing kernel before typecheck (see Compose-apply); `>>=` is not |
| Loop join |`<&>` | Parallel composition with automatic prefix fusion |
| Force join | `<&!>` | Mandatory fusion; same-MethodLoop restriction |
| Reduction join | `object_for(<&!>) <@> (r₁, …, r_k)`<br>`reduce([r₁, …, r_k], (<&!>))` | k REDUCTIONS (`prodsum`, `reduce`) in one traversal → `Tuple<k>`; per-leg fold and seed, so the legs may differ in both. Legs naming the same **deferred** map (`let ct = cos <@> ph`, no `compute`) evaluate it once per cell — sharing declared by the NAME. 1 leg = identity, 0 refused. THREADED (C++ lane, bench gap G7, `BLADE_JOIN_THREADS`): an explicit `where omp` on the join's (or a leg's) fold kernel, with EVERY leg's own reorder licence and a pure, rectangular, one-operator sweep, opens ONE Path B team over the shared traversal (identity-seeded private accumulators, one simd clause per chunk, ascending-chunk combine onto each seed); otherwise the census line names the first failed condition. [features/streaming-reductions.md](features/streaming-reductions.md) |
| Product | `<*>` | Array product = MethodLoop concatenation; identity `method_for()` |
| Compose-apply | `>>@` | ObjectLoop (kernel) composition. **Pipelines are FUSED** — `>>@`, `@>>` and `<$>` collapse into one map over the composed kernel before typecheck (`Grad.fuseProgram`), which is the proved duality below, so chains of any length, multi-operand first stages, and all three spellings inside a function body all emit. A fused kernel carries the first stage's `where` clause with its parameter references renamed, so `comm`-licensed triangular storage and `omp` licences survive. Stages fusion cannot prove (`reynolds(...)`, block bodies, unresolvable operands, a second-stage `where`) fall through to the staged compose path unchanged; in DIFFERENTIATED code the same declines become refusals |
| Apply-compose | `@>>` | Within-MethodLoop sequential composition <br>Compose-apply duality `(o_f >>@ o_g) <@> A ≡ (m <@> f) @>> (m <@> g)`. Both sides apply one method loop; anything else is BL3045, and `k <$> c` is the way to say it (`loops/9340`-`9342`) |
| Guard | `guard(p, c)` | Conditional computation; false → zeros of c's shape (a tuple, struct or String cell: the zero of its type), without running c where that shape is static |
| Choice | `<\|>` | Choice; MonadPlus with `zero` |
| Collections | `sequence`, `replicate` |  |
| Compute | `\|> compute` | Materialization |

### 10a. Combinator Idioms

Some higher-order combinators are particularly useful for applying complex function iteratively.

| Idiom |  | Description |
|-----------|--|------|
| List compose | `object_for(>>)` | Compose each function sequentially — **Planned**: refused today ("Unknown operator in object_for") |
| List apply | `object_for(<@>)` | Apply an array of functions to an array of arguments — Speculative (the former parses; list application is not built) |
| Join all | `object_for(<&>)` | Loop-join an array of computations as much as possible — Speculative, as above |
| First choice | `object_for(<\|>)` | Select the first `true` computation — Speculative, as above |

## 11. Relational (SQL-like) operations

Full semantics in [features/sql.md](features/sql.md). All implemented and tested
(`corpus/sql-*`, 142 tests across 13 categories; `blade test sql`).

| Operation | SQL analogue | One-liner |
|-----------|--------------|-----------|
| `mask(A, pred)` | WHERE predicate | Bool presence array over A's own index space; combine with `&&`/`\|\|`; rank 1, or rank k over a plain dense array (the whole index space; `compound(A, m)` compacts every dimension -- tests/corpus/sql-masks/013_rank2_mask_compound.blade) |
| `compound(A, m)` | WHERE materialization | Compact CompoundIdx view; made at top level or in a function, which may return it; a packed symmetric pair behind the masked axes stays packed (reads and cell-by-cell maps); coordinate-based reads; cardinality = pass count; prints its present cells in storage order (one flat run, nested rows with exactly one trailing dim -- G22; the interpreter twins it). REPRESENTATION (`blade plan`'s `[compound v1]` line, bench gap G9): a rank-1 mask is the COMPACTION -- a count pass, a branchless kept-position fill and a gather by position, no hash node per kept cell; a keyed read `S(k)` binary-searches the kept positions and a key that was not kept aborts BL8006 (corpus `index-types/511-514`). Both compiled lanes build it (the LLVM lane takes a rank-1, trailing-free compound and refuses every other); a rank-k mask is indexed by its own bits, a kept-cell count per 64-cell word (a keyed read is two loads and a popcount, no hash table). COMPACTION FUSION (`[compaction-fusion v1]`, gate `BLADE_COMPACTION_FUSION`, both lanes): a let-bound rank-1 `keep = mask(x, p)` with a pure, total predicate is counted in its own pass, the position fill and the gather become one branchless pass (same table, same BL8006 keyed reads), and `reduce(y * y, (+))` folds `y`'s compact buffer with no `y * y` pool -- the K-lane self-dot licensed, the unseeded serial chain (fed inside the compaction pass) under `BLADE_FP_REPRO=1`, BL8003 at the fold's line on an empty `y`; the LLVM lane emits the self-product with no fast-math flag in every form, so it never contracts into the add (the stored product's rounding); the fold motion and the in-pass feed each decline across any write between their two ends -- a mutating call, a write through an alias (corpus `index-types/515-521`). v2 (round 3, the default; `b4` = the round-2 form): the kept-position table is ELIDED when a fail-safe demand census certifies that every use reads only the compact buffer or the cardinality -- a keyed read, `<|:>`, an argument, an alias, a capture, a side-table operand (a random key, another compound's operand), another module's reference keeps it; `BLADE_COMPACTION_FUSION=gather` adds the opt-in mask-site gather (one sweep of x: per 256-cell block the predicate, then the gather; n + 1 private cells under `BLADE_TILE_TUNE` `sel_cap`; admitted by a five-party write check over each intervening binding's whole payload, a writing party keeping the round-2 pass) (corpus `index-types/522-531`, `multifile/037-040`) |
| `intersect(A, B)` | INTERSECT | Value-based, dedups, first-occurrence order from A |
| `union(A, B)` | UNION | Dedups both sides, A's occurrences first |
| `unique(A)` | DISTINCT | First-occurrence dedup |
| `contains(A, x)` | IN / EXISTS | Membership; linear scan; safe on empty compounds |
| `compound(A, mask(A, lambda(x) -> contains(B, x)))` | Semijoin | Idiom, multiplicity-preserving; hash fusion planned, not implemented |
| `... !contains(B, x)` | Antijoin | Idiom |
| `group_keys(k₁, k₂, ...)` | GROUP BY keys | CSR grouping structure; static (Idx / EnumIdx) and dynamic dispatch; the LLVM lane's DYNAMIC discovery over a STORED key pool runs through the C core's key -> group map (`blade_member.h`, round 3 W3-1, gap G71: first-occurrence numbering preserved, values identical, the emission changed for every dynamic grouping over a stored key pool in that lane, its O(n * G) linear scan of the distinct keys retired there; an allocation failure aborts BL8005); a key producer evaluated once per pass keeps the scan |
| `group_by(values, gk)` | GROUP BY | Rank-2 ragged result; per-group kernels/reduces; elementwise map rejected by design |
| `Chunked<I, K>` / `Chunked<s.index.d, store>` / `Chunked<s1.index.d, [[s1, store], [s2, 2]]>` | segmented axis | The alias IS the axis; a regular grid, a store-inherited grid (zarr), or stores tiling the dimension with their own grids. Coordinates never consulted. [features/chunked-data.md](features/chunked-data.md), sql.md 7c |
| `segments(A)` / `files(A)` / `segments(C0, C1)` / `segments(a)` | structural GROUP BY | Groupings with no key array and no permutation; `files` is the labelled file level of a tiled axis; the two-alias form is the tile grouping of a rank-2 array in slot order; over a value, the tiling its annotation declared. Statically evaluable for literal grids |
| `.stream` on `Chunked` axes (rank 1 and 2) | out-of-core consumers | `reduce` folds block by block in storage order (bitwise the flat fold), `group_by` under a structural grouping reads one run (rank 2: one tile window) per group, elementwise maps/binops/zips run one block or band of rows at a time, a halo map runs one segment at a time with its ghost cells; each recorded for `blade plan` (`segment-streaming`). Zarr today; NetCDF at rank 2: elementwise consumers and fiber kernels |
| `ungroup(G[, A])` / `ungroup([r1, ..], A)` | inverse of a structural grouping | Rows written back over the axis; the row form names a multi-store variable over a tiled axis. `join` untouched |
| `sort(A, keyFn)` | ORDER BY | Stable, key-extractor (not comparator); dense result |
| `reduce(A[, kernel[, init]][, axes = n])` | Aggregates | Default `(+)`; a LEFT fold in ascending storage order (`reduce([1, 2, 3, 4], lambda(a, b) -> a - b)` is `-8`), the innermost `n` axes with `n = 1` by default (rank k in, rank k−n out; `axes = rank(A)` is the full fold to a scalar — named slot, since the 3rd positional argument is the seed; `n` must be an integer literal, 1 ≤ n ≤ rank). Over symmetric, antisymmetric and Hermitian storage it folds the logical cells, as over the decompacted array. 3-arg init form seeds EACH folded group and defines the empty result (landed, arc 4). Without init a fold over no cells fails BL8003, stored or deferred; a dimension with no content written in the source (`0..0`, `Idx<0>`, `[]`) is refused, BL3039 (design-finding note 4) |
| `extents(A)` | COUNT(*) | Cardinality on compound = post-WHERE count |
| Foreign keys | FK joins | Integer / EnumIdx arrays as references; capture-and-index idiom |


## 12. Symmetry system

| Feature | Status | Notes / sources |
|---------|--------|-----------------|
| Symmetric output deduction: `comm` kernel + the SAME array in the commuting positions → `SymIdx` storage and triangular iteration (joint over the compound S-space; distinct groups multiply) | Core | formalism §8.4, §11.2 (the H ∩ Stab law, machine-checked); `corpus/symmetry`, `corpus/arity` |
| `anticomm` → `AntisymIdx` (strict, sign-tracked, no stored diagonal) | Core | `corpus/symmetry`, `corpus/index-types` |
| `comm` claims checked: a body refuted by a sign law or a concrete counterexample is refused (§2.4 arithmetic, captured scalars sampled; `anticomm` also needs f(a, a) = 0 on the diagonal), as is one over a row and a cell | Core | BL4013; formalism §5.2 |
| A `comm` / `anticomm` claim the checker cannot settle (UNEVALUATED: neither proved nor evaluated) is accepted with the warning BL4023 (only a claim that provably contradicts the code is refused); writes are followed in order (a read after a write sees it, both orders from one state, scratch arrays included) and `match` on literals, guards and tuples of scalars is evaluated and proved by cases; literal-directed samples | Core | BL4023; formalism §4; `symmetry/240`-`259` |
| The claim checker reads folds over index ranges, halo windows and whole outer products, rows of an open element type, sorts, folds with a user kernel, functions that call a parameter, and `match` on sum types; conditions are split by value (a difference, a magnitude, a threshold), and quotients compared over one denominator | Core | G496-G499; formalism §4; `symmetry/270`-`283` |
| A fold kernel's `comm` / `anticomm` claim gets a verdict (BL4013, or the warning BL4023); a `comm` licence reassociates a fold only for a kernel proved associative (ring normal form, or by cases for a maximum / minimum), else the serial chain in every lane, recorded by `blade plan` | Core | G444; formalism §2.4 *Fold association*; `symmetry/260`-`263` |
| A claim whose value reads state earlier calls left (a captured mutable read before an unconditional write) is BL4013 when two calls in a row differ, else the warning BL4023; a binding the program reassigns has no body for any prover or evaluator; tuple values are evaluated and judged member by member (claims and fold associativity) | Core | G447, G448, G449; formalism §4; `symmetry/264`-`269` |
| Deduced-commutativity suggestions (`where comm(a, b)` pin proposals; storage stays dense until pinned) | Core | BL4010 warnings; `--strict-pins` makes them errors |
| Reynolds symmetrization (`reynolds(g[, Antisymmetric])`) | Core | §7 above; `corpus/reynolds` |
| Iterated-wreath (`OrbIdx`) deduction for repeated compact arguments | Partial | §5 above; BL4015 |
| Primitive symmetry annotations driving deduction (`(+)` symmetric, `(-)` antisymmetric) | Core | formalism §6.2 |
| Elementwise ops over compact operands: the sign-character rule (`*`/`/` multiply the characters, so `A * A` is symmetric and `A * S` antisymmetric; `A ± A` antisymmetric; `A ± S` and sign-blind ops dense; `S / A` dense for its x/0 diagonal); a class change gathers over the result's own range, a written zip over antisymmetric operands is certified by the kernel's JOINT sign parity | Core | formalism §8.5; G16 (`R * R` used to keep the antisymmetric class and negate every mirrored read); BL4015; `corpus/symmetry` 096–101 |

## 13. Data model

| Feature | Status | Notes / sources |
|---------|--------|-----------------|
| Tuples: literals, exact + wildcard destructuring, `head :: tail`, unit `()`, positional access `t[0]` | Core | singleton collapse `(a) = a`; bare commas on BOTH sides of a `let` (`let a, b = c, d`), parens optional; a pattern matches the value's structure at every depth (`let (a, b), (c, d) = ((1, 2), (3, 4))` binds four Int32 leaves; four flat names there, or a sub-pattern of the wrong width, are BL3004) and every leaf has its component's type; an infix `<&!>` / `<&>` chain is the FLAT tuple of its legs, prints flat and is matched by width (owner ruling 2026-12-20; design-finding note 7, `tuples/300`-`304`, `316`, `317`) |
| Tuple values hold values: a deferred member is evaluated at construction | Core | a tuple ALL of whose members are deferred computations stays a deferred tuple (in a function body too, `tuples/068`); any other tuple evaluates EVERY member at its construction -- a bare deferred map `(g, 1.0)` as `g \|> compute` (a copy; `g` is not forced), a named deferred tuple member by member, an `if` value's taken arm only (refused, BL6002, inside a function / lambda / loop body, or when an arm reads a deferred computation other than as a copy member) -- so a failing member fails that statement even if never projected; members that write run left to right, and which of two failing members is reported is unspecified (formalism 10.2, "Deferred members of a tuple value"; gaps G58, G59, G61, G62; corpus `tuples/041`, `044`-`079`). A call evaluates every argument at the call, an explicit `\|> compute` argument as `\|> compute` would (G57; the LLVM lane forces a BARE deferred array argument at its position when the call is a statement's whole value, `tuples/063`-`065`, `080`-`082`, and refuses such a call nested in an expression, OPEN); arguments that write run left to right, and which of two failing arguments is reported is unspecified |
| Conditional positions in top-level code | Core | an `if` arm, a `match` case or case guard, the right operand of a scalar `&&` / `\|\|`, a scalar guard's body, a scalar choice's right operand, a let-rec step after its `while` guard or in a sweep that may take no step, and an `if` arm inside a step: forcing a deferred map there is refused (BL6002) unless the map is forced on every completing evaluation -- by an earlier statement or let, the enclosing condition, or an unconditional position of the same region (a statement; each let of a top-level block and the block's value; each member of a member-ordered tuple, left to right); every branch reading it counts when the condition and case guards cannot fail; a kernel or callable the position runs is no force (it reads its captures privately where a cell or call executes the read, `failure-contract/293`-`299`). Callable bodies follow section 7's "Callable bodies read a deferred map privately" instead (formalism 10.2, "Conditional positions in top-level code"; corpus `failure-contract/180`-`206`, `loops/562`-`568`, `575`, `functions/852`-`853`, `857`) |
| Tuple annotations: `Tuple<N>` (width only, elements inferred) and `Tuple<T1, ..., Tk>` (components written) | Core | a lone integer literal is the width, any other list is a component list of width k >= 2; the two may not be mixed. `Tuple<A, B>` is the SAME type as the written `(A, B)`. Only written components are checked at the call (`argument i, component j`). The width-only form is a partial type: each call handing a declaration's `Tuple<N>` parameter a tuple is the call of its instance at that tuple's type, so arrays, nested tuples and mixtures pass, and two calls at different component types do not interfere (design-finding note 7, `tuples/309`). A tuple parameter takes one tuple argument or operand, never k plain ones, at a direct call (owner ruling 2026-12-20) and at `<@>` alike (BL3002, `tuples/310`, `311`, `314`, `315`) |
| Structs (named fields, no methods); functional update `{ x = 3.0, ..p }` | Core |  |
| Dependent records (later fields' bounds depend on earlier fields) | Core | CGPath example |
| Constrained records (`where` clause on struct) | Core | checked where a value is made, in any expression, and at a field write (BL8001) |
| Mutually constrained records (`type P1 = ... and P2 = ... where ...`) | Core |  |
| Sum types / variants with payloads | Core | `type Shape = Circle : Float64 \| Nothing`; the payload is one concrete type (a scalar, an array, a tuple, a struct) |
| Generic declared types (`type Option<T> = Some : T \| None`, `struct Pair<T>`) | Not built | a type parameter on a `type` or `struct` declaration is refused at the `<T>` (BL1004). Declare one type per payload. `Option` and `Result` are not built in (BL2001) |
| Pattern matching (`match ... with`, guards, tuple patterns, sum-type payloads and tuple payloads `Pt((u, v))`); `if/then/else` as sugar | Core | [features/match.md](features/match.md) |
| Interfaces + `impl` | Partly Done | `impl I for S` gives the struct its methods (`v.area()`), checks each against the signature (BL3001) and that none is missing (BL3007). Not built: composition (`interface P : A, B` is a parse error), an interface as a parameter type (`function g(t: I)` cannot call its methods, BL3024), and an `impl` of an undeclared interface is accepted |
| Struct FK fields | Core | `corpus/sql-foreign-keys` 006; [features/sql.md](features/sql.md) §12 |
| Type providers | Core | `load` for identifier; lazy `read` with eager `write` for granular streaming I/O |

## 14. Program structure and syntax

| Feature | Status | Notes / sources |
|---------|--------|-----------------|
| Newline statement separation, delimiter-aware; optional `;`; inline vs block bodies | Core |  |
| Failure contract: which failure a failing statement reports | Core | a statement that fails under the interpreter's reading fails in every lane and build and no later statement runs; a completing run prints the same bindings with the same values; WHICH of a failing statement's failures is reported (two operands, call arguments, tuple members, cells of one traversal, join legs, a deferred map against the rest of the statement) is unspecified, but never one no admissible evaluation reaches (an untaken arm, a short-circuited operand, a map nothing forces); writes keep their order, an element assignment evaluating the value, then the subscripts, then the store (formalism 2.4, "Which failure a failing statement reports"; corpus `failure-contract`; an `(aborts)` pin may list alternatives, `// ABORT: BL8006 \|\| BL8013`) |
| The NaN rule (`BLADE_NAN_POISON=on`) | Core, off by default | a NaN may be computed and carried; the program stops (BL8018) where one would be stored, shown or used to decide something; `inf` is a value. A scalar `let` in a function is no store, so `let r = x / y` followed by `if y == 0.0 then 0.0 else r` runs. `trace` also names the operation that made the NaN. Not built: a device form (such a kernel runs on the host), the proofs that would drop most tests, a repeat of the statement in written order where fusing `a * b + c` made the NaN; the default stays off until the cost is measured (formalism 2.4; `docs/plans/plan-nan-poison.md`; tests in `tests/nan-poison`) |
| Modules (`module` declarations) | Core |  |
| Imports (`import` / `from` / `as` keywords) | Core | dotted names resolve to files: `import units.SI` -> `units/SI.blade`, searched under the stdlib roots (`$BLADE_STDLIB`, then `stdlib/` beside the binary and upwards) then the importing file's directory; transitive, cycle- and duplicate-checked (`src/ModuleResolve.fs`, `blade test module-resolve`) |
| Standard library (`stdlib/`) | Partly Done | `units.SI` (the 7 SI base units + the coherent derived units; no prefixed/offset units — the unit algebra carries dimensions, not scale factors), `stats` (over a row, at its width: `mean`, `variance`, `stddev`, `median`; of two rows: `covariance`, `correlation`, both symmetric, so `method_for(X, X) <@> covariance` computes each pair once; all divide by n; tests functions/9506, 9508, units/9507), `arrays` (over a row: `any` / `all` of a mask, `argmax` / `argmin` -- the first of equal cells, the first NaN if there is one -- the total `sum` and the running total `cumsum`, at the cells' own type; no `reshape`: a function cannot be given the index types of its result, so write the map, `method_for(range<R, C>) <@> lambda(i, j) -> xs(..)`; tests functions/1899-1902, 9524), `plot` (`line`, `scatter`, `heatmap`, `contour`, `contourf`, `stream` display frames), `lie` (generator-stack algebra: `bracket`, `structure_constants`, `killing`, `casimir`, `closure_defect`, the order-2 derivation action, the U-statistic kernel MMDs (independent and paired samples), the polynomial V form and the kernel Hessian pair terms — corpus `lie/`; the nullspace/eigen steps are spelled per program, `plans/plan-latent-symmetry-learning.md`) |
| Domain modules' operand shapes (`import math` / `spectra` / `sgs` / `ppl`; `ml` produces) | Core (#62, 2026-11) | The domain ops elaborate before type inference and specialize to their operands' extents; ONE shape oracle (`src/ElabShapes.fs`) answers for all of them: a declaration (let, parameter, return type, ascription), an array literal / numeric cast / static range / computed range map, the result of an elaborated call -- each domain registers its ops' result shapes, so `m.matmul(S, Q)` with `(Q, lam) = m.eigh(S)`, `sp.ifft(sp.fft(x))`, a math call inside a spectra or sgs call (and the reverse) need no annotated intermediate -- or an alias, destructured component, projection, block value or imported module binding of those. An inline float-literal argument of a synthesized op takes the op's width (a marker op -- matmul, solve, lu, the LAPACK eigh -- refuses an inline literal operand: bind it); a let-bound literal keeps its Float32 default and a math op takes it at Float32 (`ElabShapes.elemWidth`, the one answer to "the element width of this operand"); an operand whose element this pass INFERRED must be Float32 or Float64 for math and Float64 for sgs (a user-declared element is judged as before, by the checker and the marker gates), and a local binder named like a domain alias shadows it. Refused with the annotation as the fix: a generic `T^r` parameter, a call of a function with no annotated return, a ppl former's result read before ppl elaborates (sgs), cells of computed expressions (a ppl output) whose element type only the checker infers. Corpus math/110-119, spectra/070-076, sgs/020-022, ppl/150-153, ml-ops/030, multifile/070, diagnostics/140-143 |
| Domain-elaborated routine forms (P3-24, 2026-11) | Partly Done | The routines the domain elaborators generate are written in the surface's own forms where that costs nothing -- no slower at run time or in `blade check`, no larger peak, and the strict build's bits unchanged: a loop whose iterations each write their own cell is a map (`method_for(range<..>) <@> lambda .. |> compute`), a per-cell accumulation from +0.0 is a seeded builtin `(+)` fold (licensed: the default build may take its lane form; `BLADE_FP_REPRO=1` keeps the loop's ascending chain bit for bit). DECLARATIVE: `sgs.grad`, `sp.power`, `sp.polyspec`, and in `ppl` `chain_mean`, `chain_var` (one reduction join), `rhat`'s segment moments and the conjugate sufficient sum. STAY INTERNAL LOOPS, each for a measured reason: in-place sequential mutation (`m.svd` / `m.eigh` / `m.eig` rotations, Householder and QR sweeps, their final ordering -- a STABLE descending sort (R26, 2026-11: an insertion sort of an index array, then one gather per output; equal singular values / eigenvalues / moduli keep their extraction order, so `m.eig` returns a conjugate pair +im first; under `BLADE_BLAS` the `m.eigh` LAPACK route keeps LAPACK's own order of a repeated eigenvalue's vectors, reversed with its ascending values); the FFT butterflies; the ML scatter-adds of `tensor_product` / `derive_*_tp` / `derive_poly` coupling / the perm nests) -- equal cost would need an in-place update of a dying recursive-array row or a two-output pair map; the ragged-block ML layers (`linear`, `gated`, `derive_linear`, `derive_pg_linear`) -- one map over the flat irreps axis needs a per-cell block decode or O(cells) text; `ml.sym_lift` and `ml.norms` -- their map forms made `blade check` slower (under `ad.grad` above all); the `ml` bridges -- the default build would move the last bit of their oracle mirror; `m.mode_product` / the hosvd helpers -- the licensed fold over a strided fiber measured slower in the default build; `sgs.box_filter` / `sgs.stress` / the mode gram -- a rank-k fold of a deferred map allocates a temporary per output cell; `ppl.autocorr` / `ess` -- their runtime-length folds made `blade check` slower; `ppl.loglik` (reverse-mode AD does not differentiate a reduction join), the HMC leapfrog (state with an `ad.grad` per step). Reverse-mode AD's own `NFor` model stays: AD lowers maps, `let rec`, packs and folds into it itself. |
| Pseudo-native mathematics (rank-0 collapse foundation; `A + B` needs no constructor commitment) | Core |  |
| Named infix operators `a :name: b` (uniform lowest precedence) | Core | `a :add: b` parses as `add(a, b)`: a direct call of a function, a lambda value or a section value (`let op = (+)`, the lambda it abbreviates); bracketed/018 |
| `print` / expression output | Core | EXPECT-comment test convention |

### 14a. Module operations at their operands' width (D4, 2026-12)

The rule (formalism 2.4): a module operation computes at the width of its float operands and returns that width;
two widths in one call are BL3020; nothing is computed in the other width. Census of every public operation over
Float32 operands (Float64 is unchanged throughout):

| Module | Operations | Float32 operands today | Before D4 |
|---|---|---|---|
| `math` | `matmul`, `solve`, `lu`, `lu_solve`, `lu_solve_t` | Works: the native kernels in float (the packed register tile above its crossover, the i-t-j loop below), `blade_matmul_s` / `blade_solve_s` / `blade_lu_s` / `blade_lu_solve_s` (+ the column-major companion `blade_lu_cm_s`) on the BLAS / LAPACK route; the interpreter twin rounds every operation to float32. Accuracy against Float64 on the same input (9 x 9, well conditioned): 0.5 to 1.5 eps32 | Refused, BL3007 |
| `math` | `det`, `inv`, `cholesky`, `qr` | Works: the generated routine is the Float32 instance of its generator (`inv` factors with the `lu` kernel above). Exact-fraction and LAPACK references at Float64: math/320-326 | New |
| `math` | `svd`, `eigh`, `eig`, `unfold`, `mode_product`, `hosvd` | Works: the generated routine is the Float32 instance of its generator, with the width's own tolerances (`MathDecls.prec32`); the LAPACK `eigh` route takes `ssyev` as before. Accuracy: singular values 4 eps32, eig 6 eps32, Jacobi `eigh` values 12 eps32 (`ssyev` 2), vectors 13 to 50 eps32 (they carry 1/gap) | Refused, BL3001 (LAPACK `eigh` worked) |
| `math` | an unannotated literal operand (`let A = [[4.0, 2.0], [2.0, 2.0]]`) | Works at Float32 (review row L5) | Refused, BL5200 |
| `math` | two widths in one call | Refused, BL3020 | BL3007 / BL3001 |
| `stats` (stdlib) | `mean`, `variance`, `stddev`, `median`, `covariance`, `correlation` | Works at the row's width (Float32 sums by the Float32 fold, the compiler's policy); a complex row has a complex mean and a REAL variance at its component width, and no median; `covariance` and `correlation` are for real rows (they take no conjugate); an integer row is refused at the call, BL3019 (`mean(Float64(xs))`). Built on the type-variable cast `T(extents(row))` (formalism 2.4) | Float64 always (a Float32 row summed in Float32, divided in double; integer rows accepted; complex refused) |
| `spectra` | `fft`, `ifft`, `fft2`, `ifft2`, `power`, `polyspec` | Works: a Float32 signal has a Complex64 spectrum; the generated transform is the Float32 instance of its generator (baked tables rounded once to Float32, butterflies in float). Accuracy against Float64 on the same input, relative to the largest magnitude: fft (n = 64) 0.2 ulp, Bluestein (n = 60) 0.9 ulp, ifft 1.6 ulp, power 0.1 ulp of Float32. An unannotated literal signal is a Float32 one. Two widths in `polyspec`: BL3020 | Refused, BL5400 (a let-bound literal too) |
| `sgs` | `grad`, `box_filter`, `stress` | Works at the field's width: the generated routine is the Float32 instance of its builder (zeros, tile divisors, the `2 dx` constant at Float32; sums in float); an unannotated literal field is a Float32 one; `dx` at the other width: BL3020. Float64 unchanged | Refused, BL3020 at the generated routine |
| `rand` | every family and its `_at` twin (`categorical` draws Int64 subscripts) | Works: a draw takes its context's width (an annotation, a parameter or return type) or its float parameter's; a cast converts the Float64 draw, rounded to nearest (G469); unannotated stays Float64 (no draw changed). The Float32 draw of an address is defined from the Float64 draw (uniform: its top 24 bits; others: rounded once, never onto an excluded end). A Float64 context over a Float32 parameter: BL3020. The LLVM lane declines a fill (as for Float64) | Float64 only; a Float32 parameter refused, BL3001 |
| `ppl` | `moments`, `comoments`, `cumulants`, `mixed_cumulants`, `free_cumulants`, `mstate`, `comoments_merge`, `dist` and the tower algebra | Works at the data's width. These already computed at Float32 before D4 (the pool sums, shifts and normalizers are literals that take the data's width; emission unchanged); measured against Float64 on the same Float32-representable data (3 x 1001, mean 100), relative to the largest cell: `moments` 2.4 eps32, `comoments` 0.9, order-3 `cumulants` 11, order-4 104 (the fourth cumulant's cancellation). An independent pair's zero block takes the width; two widths: BL3020 | Ran (the same); a zero block was Float64 |
| `ppl` | `dist_expect`, `dist_reweight`, `dist_mix`, `dist_condition`, `dist_negativity`, `dist_pdf_approx`, `dist_quantile_approx`, `dist_sample_approx` | Works at the dist's width (coefficients, weights, evaluation points, PPND16 / Cornish-Fisher constants, the uniform fill); a scalar the compiler reads at the other width: BL3020 | Refused, BL3020 (a Float64 cast beside a Float32 tower) |
| `ppl` | the families (`gaussian`, ..., `beta`), `logpdf`, `loglik`, `bayes`, `sample` | Works at the width of the data and of the parameters the compiler can read (an annotated binding, a cast, a float-literal binding, a declared return; a model function's parameters); with nothing to read, Float64 as before. Constants, guards, accumulators at that width; `lgamma` / `digamma` at Float32 are the Float64 series rounded once; a Float32 log-likelihood is an ordinary Float32 fold (no wider accumulator). Agreement with the Float64 path on the same inputs: to the sixth digit (corpus `ppl/154`, `155`). Two widths: BL3020 | `loglik` over Float32 data refused (BL3020); families converted every parameter to Float64; `lgamma` of a Float32 ended in BL9002 |
| `ppl` | `mh`, `hmc`, `chain_mean`, `chain_var`, `autocorr`, `ess`, `rhat`, `dist(chain, r)` | Works at the log-posterior latent's width (`lp(x: Float32)`): Float32 proposals and accept draws, step and accept test; the diagnostics at the chain's width. A Float32 chain followed the Float64 chain of the same key accept for accept over the probe's 400 steps (`chain_mean` 1.21598 vs 1.21597998). `x0` / `scale` / `eps` read at the other width: BL3020 | Refused (BL3001 / BL3020) |
| `ad`, `ml` | (other lanes: D4 for `ad`, D11 for `ml`) | Works at the function's / operands' width (the rows above, `ad.grad` and ML ops at their operands' width); `ml`'s `y_to` and its operand-free binding forms stay Float64 (G485, G486) | `ad.grad` refused a Float32 function, BL5500 |

Witnesses: math/018, 116, 129-134; `blade test lapack` (the `_s` routes); functions/158, 159, 1325-1331 (stats, the type-variable cast, generic abs); spectra/017, 074, 075, 077, 078; rand/037, 038; ppl/142, 143, 154-162; sgs/023, 024.

## 15. Providers and I/O

| Format | Status | Notes / sources |
|---------|--------|-----------------|
| NetCDF | Core |  |
| Zarr | Core |  |
| Missing values at the read boundary | Core | A default read refuses a variable holding cells its store marks missing (BL8015, every lane, the static fold included): NaN/±Inf in any floating variable, NetCDF `_FillValue` / `missing_value` / valid range / default fill; finite Zarr/Icechunk fills are values; provider writes refuse NaN/Inf too. Opt-in: the masked read `alias.read_present` (present cells as a compound array) / `alias.present` (the mask) — docs/features/sql.md §2a |
| Triangular Zarr file format | Partly Done | Provides Zarr storage spec for natively triangular or wreath-shaped tensors |
| Icechunk | Partly Done | Versioned Zarr: `repo.checkout` by branch, tag or snapshot, fixed at compile time, and arithmetic across versions only where the axes agree. Reading only; no `read_window`, blocked layout, `.stream` or `load_compound` (each refused by name) -- [features/icechunk.md](features/icechunk.md) |

## 16. Backends and performance

| Feature | Status | Notes / sources |
|---------|--------|-----------------|
| C++ codegen (via g++, `-std=c++17`) | Core |  |
| Shared libraries: `blade build-lib` | Core (v1) | one C entry per function with concrete parameter types, and a JSON manifest of their types; arguments are checked at the entry and a failure is a status, not a process exit, also from a parallel loop. Dense arrays, packed symmetric / antisymmetric / Hermitian arrays (their pools, no copy), scalars and tuples of them; the manifest gives each unit; module values are computed once, before the first call, and a function that may write one is refused (BL7001). No MPI, CUDA or memcheck |
| Calling Blade from Python | Core (v1) | the package in `python/` ([README](../python/README.md)): `blade.load`, `@module.function`; NumPy arrays, packed classes (`blade.SymmetricArray`, ...), xarray arrays with named dimensions, coordinates and opt-in units; `blade test python`; [plans/plan-python-interop.md](plans/plan-python-interop.md) |
| Direct LLVM back end (`BLADE_LLVM=1`) | Experimental | whole-program or nothing (falls back to C++); `blade test llvm`; [features/llvm-backend.md](features/llvm-backend.md) |
| OpenMP parallelism via `omp(arg: depth)` clause | Core | depth counts S-dim levels per argument, outermost first, and the levels are the EXTERNAL ones the argument contributes to a nest built around the function (a caller's co-iteration) — a loop the body itself generates is licensed on that loop's own kernel; BL4001 warns on the confusion. A `Tuple<k>` parameter is one node: `omp(p: n)` licenses its first n rows (`comm`/`anticomm` on a tuple parameter stay refused) |
| CUDA backend via `cuda` clause | Core | requires x64 Native Tools environment |
| Lazy computation | Core | `compute` and `read` |
| OpenBLAS lowering for `gram()` (`cblas_?syrk`/`cblas_?herk` same-array / `cblas_?gemm` distinct) | Experimental | All four precisions `s`/`d`/`c`/`z` (complex same-array is a Hermitian `herk` rank-k update; distinct is `gemm` with `ConjTrans`); operands must agree in precision — mixed or unit-annotated element types keep the scalar loops; opt-in via `BLADE_BLAS=1` (or `OPENBLAS_DIR` set; `BLADE_BLAS=0` forces off). Output layout unchanged (packed symmetric / dense) — BLAS fills an unfilled staging buffer (beta = 0 overwrites), a per-row repack (threaded under an `omp` licence) lands Blade storage. A real same-array gram at a shape Blade's packed syrk tile takes (literal extents above its crossover) goes to the TILE instead under the default `BLADE_BLAS_PREFER` (`auto`/`native`; it beat OpenBLAS `dsyrk` at the bench's gram shape); `BLADE_BLAS_PREFER=library` (env or `blade.toolchain.json`, and `auto` with `BLADE_BLAS_FLAVOR=mkl`) keeps the library, and `blade plan` names the preference and its source. Emitted `#include <cblas.h>` keys Build.fs's `-I`/link resolution (`OPENBLAS_DIR`, netcdf-style). Measured: gram p=1024×n=16384, 8.6 s loops → 0.55 s 1-thread / 0.15 s 16-thread; values agree to ~1e-14 rel |
| Blade's packed-triangle tiles: same-array `comm` row contraction and `gram(A, A)` (`BLADE_SYRK_TILE`), the antisym pair (`BLADE_ANTISYM_TILE`), the rank-3 simplex (`BLADE_SIMPLEX_TILE`) | Core | One C arithmetic core (`src/cpp/blade_tiles.h`) under two drivers (`blade_packed_gemm.hpp` threaded, `blade_llvm_tiles.c` serial); each cell one ascending chain, bitwise the serial per-cell form under `BLADE_FP_CONTRACT=off` and the one-fma-per-step chain under `=fast` (`blade test syrk-tile`, `row-tile`, `llvm tiles`). Speed-only `BLADE_TILE_TUNE` keys, no bit moves: `syrk_g` (syrk row groups, default 4); `anti_kc` (antisym sample blocks); `anti_g` (antisym row groups: default per regime since round 3 -- 1, the previous order, for a serial tile (threads suppressed, no `omp` licence, a driver static work cap `(p * p * n) >> 20` below 2, or the LLVM lane), the cache budget for a tile ELIGIBLE for the driver's thread team (licence + thread emission + cap >= 2; the runtime team can still be one thread), both measured; `1..8` / `0` force; `0` = compile-time cache budget, G = 4 at n <= 512 for the 6x8, 2 up to 819, else 1; bytes pinned equal for G in {1, 2, 3, 4, 8}; corpus `symmetry/173`, its grouped twin in `blade test cli`); `tri_edge` (syrk / simplex edge tiles run only the accumulators with a real lane, default 1). `blade plan` names each in the fold form |
| Comm-licensed parallel reductions: bare `omp` on a fold kernel | Core | See below; `tests/OmpTests.fs` (`blade test omp-reduce`, `omp-pragma`, `omp-coverage`), corpus `loops/110–111`, `diagnostics/049` |
| Serial-emission build knob `BLADE_OMP_THREADS` | Core | See 16.0; `CodeGen.ompThreadEmissionEnabled` |
| Length cutoff for licensed loops: `BLADE_OMP_MIN_LENGTH`, `--omp-min-length n` | Core (2026-12-16) | See 16.0; `src/LoopLength.fs`, `blade test omp-pragma` |
| `exp`, `log`, `sin`, `cos` and `^` with a floating exponent are Blade's own functions; `BLADE_MATH=libm` or `where repro` takes the platform's | Core (2026-12-26) | One definition for the C++ lane, the LLVM lane and the interpreter, the same bits on every system, vectors in a loop on x86-64 Linux; at most 0.85 units in the last place off, measured. [math-functions.md](features/math-functions.md); `src/cpp/blade_math.h`, `src/BladeMath.fs`, `blade test vector-math`, `intrinsics/7501` |
| Licensed folds fast by default; `BLADE_FP_REPRO=1` opts into serial association | Core (2026-10-17) | A fold with a reorder licence (builtin `+`/`*`, `prodsum`, a `comm` or `where omp` kernel proved associative) is vectorized by default in both back ends, also over deferred maps and `<&!>` joins; `where omp` implies simd. A kernel that may fail keeps the serial chain in every build. `blade plan` names each fold's form (rule `fold-form`). [features/fast-folds.md](features/fast-folds.md) |
| Private memo (`BLADE_PRIVATE_MEMO`, default on) | Core (v1) | one evaluation of a deferred module map serves all its private uses (calls and kernel cells): a map whose whole fill cannot fail is filled EAGERLY, once at its binding, and read with no flag test (so it is evaluated once even if no use executes, `private-memo/140`); a map that may fail is filled at the first executed use; held to the end of main, never printed because of the memo; admitted where the borrow judgment keeps the map's inputs unchanged and the storage gate holds (no memo at all while the program writes array storage and some callable may return array storage it does not allocate, or some `<operand> \|> compute` -- an `if`, `match` or block value, a call not proved fresh -- is not proved to allocate its result: `private-memo/077`-`079`); fill modes eager, lazy, and locked for a may-fail map under `omp` (a `cuda` use declines); a value that leaves the slot whole is a copy (`private-memo/142`, `144`). The C++ lane builds dense and compact slots, the LLVM lane a slot for every kind it allocates, the interpreter its own slot reused only at the write count it was filled at. Unobservable by construction: `blade test opt-diff` compares off vs on (`blade plan` rules `private-memo v1`, `private-memo-emit v1`; corpus `private-memo`; docs/reference/knob-notes.md) |
| One cell of a total map (`BLADE_ONE_CELL_READ`, default on) | Core (C++ lane) | a private read of ONE cell of a deferred map that cannot fail evaluates the map's kernel at that cell instead of building the map (dense maps and rank-2 compact groups, a compact cell canonicalized as a stored read is), only where the read runs a bounded number of times and every private read of the map is such a read -- otherwise the map's eager slot is read (`private-memo/143`); `blade plan` rule `one-cell-read v1`; the LLVM lane reads one cell of a producer on its own; witnesses `private-memo/080`-`084`, `110`-`113`, `143` |
| Threaded `let rec` step: `where omp(v: 1)` on the inductive arm's FINAL map runs the whole time loop on one persistent team (`BLADE_REC_STEP_OMP`) | Experimental (wave 3, E-G5) | The request names the x axis of the step; slice-write fusion keeps it and admits the step only with the proof that every trajectory read is the cell being written, of a row this worker wrote earlier (`prefix(n - c)`, literal `1 <= c <= lo`) or a seed row written before the loop, over a fresh rank-2 trajectory, with no write outside it (the shared `scheduleMayWrite` predicate) and no `where repro` callee spliced. C++ lane: ONE team, contiguous x ownership fixed for every step (`blade_fold::chunk_lo`), no per-step synchronization; a fused `prodsum(row, row)` row fold rides the team in a licensed build (per-worker chunk partials, the self-dot's K-lane form, combined ascending per row; no bit contract across team sizes) and is otherwise a strict post-pass of COMPLETE rows (rows in parallel only under the OUTER fold kernel's own `where omp`, else serially; the time chain in order; bitwise the serial program for every team size -- `blade test rec-step`). A request the fused loop cannot honour leaves the slice unfused (the map keeps its own per-step team); `BLADE_OMP_THREADS=1` prints the census line at the time loop; the LLVM lane and the interpreter run the sequential loop. Corpus `recursive-arrays/031-032`, `mutability-errors/080`; `blade plan` rule `rec-step-parallel v1` |
| Cell epilogues: a scalar consumer fold runs inside its producer's cell loop (`BLADE_CELL_EPILOGUE`) | Experimental (round 2) | Every named output stays stored; the fold stops re-reading it. B1, a dense rank-1 `\|> compute` producer whose cells a later `reduce(method_for(P) <@> lambda(w) -> w * w` (or `w`)`, F, seed)` folds: serial licensed = the `blade_fold` lane state fed behind each `epi_blk`-cell producer block (`feed_sq` / `finish_sq`: the same lane tree as `sq<T, 8>` over the same stored values), threads on with both kernels licensed = the producer runs in the fold's Path B team (one team instead of two, same `chunk_lo` chunks and thread-order combine), serial repro / unlicensed = the ordered chain advanced per cell behind its store (literal seed, builtin combine); the LLVM lane fuses the producer and the fold into one loop. B2r, a `prodsum(row, row)` row fold of a hot-row producer (stencil shape) or of a row-fold-fusion recursion (recur shape), in a build that keeps the serial association: the row's chain advances on each cell behind its store, both lanes. NUMERICS: the CONTRACT is bit identity with the two-pass form under `BLADE_FP_REPRO=1 BLADE_FP_CONTRACT=off` (the differential gates' regime). The C++ licensed forms reproduce the two-pass bits only GIVEN identical producer values (P1 fixes the squares' rounding, not the producer's: strip-mining can change contraction under `-ffp-contract=fast`) and the same ACTUAL team; `blade test cell-epilogue` checks exactly that by raw bits (scalars, producer pools, the observed team, T = 3 / 8 and a thread-limited team, both contraction modes) without making it a language guarantee. The LLVM licensed form folds in the vectorizer's own tree (the lanes' 1e-9 tolerance), and repro with fast contraction is held to a tested 1e-12 bound, not bits. Seeds and failures stay at the consumer's site (corpus `loops/483`); the hot-row planner never moves a row kernel ahead of a binding it reads or (unless it is the non-failing `prodsum(row, row)`) ahead of any binding between producer and fold (`loops/484`, `485`). `lanes` is RESERVED: today it is `on` plus a recorded B2l decline. `blade plan` rule `cell-epilogue v1` names the form or the refusal. Corpus `loops/480-485`, `recursive-arrays/030`; `BLADE_TILE_TUNE` keys `epi_blk` / `epi_blk_r` |
| Sibling-fold traversal sharing: sibling scalar folds over one dense literal-extent axis in one function body or binding block (`(kernel(a, b), reduce(a, (+)) + reduce(b, (+)))`, a pure-total scalar callee inlined one level, an existing `<&!>` join extended) become ONE let-bound reduction join -- one traversal, every leg its own seed, operand order and licence | Core (v1, `BLADE_SIBLING_FOLDS`, default on) | `Optimize.shareSiblingFoldsModule`, rule `sibling-folds` in `blade plan`. Pure-total legs only (a closed typed whitelist: typed float `/` admitted; integer `/` `%`, float->int casts, subscripts, lgamma, output, unknown or recursive callees decline), nothing that may write between them; unseeded builtin `(+)`/`(*)` legs seeded with their exact identity (`-0.0` / `1.0` / `0` / `1`, literal extent >= 1; formalism §2.4 on NaN state); declines when a leg requests threads and the threaded join (G7) would not take the group -- some leg unlicensed, the legs not all one builtin `+`/`*`, a leg's map outside the threaded join's own purity/totality whitelist (the SAME predicate the emitter applies, `Blade.IRTotality`; e.g. a negative integer power), or `BLADE_JOIN_THREADS=0` -- so a requesting fold never loses its own team to a join that would then run serial; when every condition holds the synthesized join keeps the leg's own request and threads, on a licence or operator disagreement in a reordering build, for a call whose statement may write (not inlined), a shared tree read by a structural projection, and a streamed provider operand, and leaves the exact rank-1 producer-epilogue shape (a let-bound `w` / `w * w` cell-map fold of a fresh map) to that epilogue. The joined result equals the separate folds' under serial/repro evaluation; a licensed build may reassociate, and its C++ join's simd lanes start at `+0.0` (the sign of an exactly-zero licensed sum is not kept, gap G40). `corpus/sibling-folds` 001–018; needles in `tests/OptimizeTests.fs` |
| Producer-input legs: a sibling join whose legs fold exactly the INPUT operands of a rank-1 `\|> compute` producer with a B1 cell epilogue (saxpy's `reduce(x, (+)) + reduce(y, (+))` beside `y2 = method_for(zip(x, y)) <@> k \|> compute`) rides the producer's loop instead of its own pass (`BLADE_EPILOGUE_LEGS`) | Experimental (round 3 A7c, gap G69; the kept one-level inline is OPT-IN, `BLADE_EPILOGUE_LEGS=1`, its lifetime audit known incomplete) | `Optimize.producerEpilogueLegAdmission` (side table `EpilogueLegTable`, the join stays in the IR), rule `epilogue-legs v1` in `blade plan` with its five-party matrix (producer kernel / leg kernels / outer combine / seeds / intervening bindings, all through `scheduleMayWriteIn`, the producer's omp body also through `callbackTable`; captures and seed inputs judged transitively through every callee). Licences: strict under repro; builtin-licensed otherwise (a builtin `(+)` / `(*)` leg carries its own licence; a leg with none, `a - b`, stays strict). A strict leg is its own ascending chain from its own seed, fed by the operand value the producer loop loads: bitwise the joined pass's chain (raw bits, both lanes); a licensed leg is its own lane state in the C++ lane (`blade_fold::sum`'s tree -- a licensed association change against the joined pass's `omp simd reduction`, agreement at 1e-12 TESTED on the fixtures only) and its own fold flags in the LLVM lane. Results are bound at the join's own statement, so a failure in an intervening binding still comes first (`sibling-folds/026`). A callee holding the producer (saxpy's `kernel(x, y)`): the KEPT ONE-LEVEL INLINE is OPT-IN: only an EXPLICIT `BLADE_EPILOGUE_LEGS=1` (`1` / `on`) retains it (W2-4 round 8: the user's decision after the seventh of seven Codex diff looks, `reviews/wave2-codex-reviews.md#codex-diff-w2-4-7`). Unset, such a plan declines `the kept one-level inline is opt-in (BLADE_EPILOGUE_LEGS=1): its lifetime audit is INCOMPLETE (G69: a fold kernel named by a non-owned unit is not audited); the legs stay in their joined pass and the call stays` and emits byte-identically to `0` in both lanes (`epilogue_legs_default_build_declines_kept_inline`): saxpy's DEFAULT emission is the joined pass again, its legs ride only under the explicit arm (the wave-3 A/B carries a `BLADE_EPILOGUE_LEGS=1` arm for it), while a plan whose producer is already in the region (019's second region, the top-level spelling) applies by default, unchanged. WHY opt-in: the known unaudited case -- a non-owned callee unit `let h = reduce(aux, step, 0.0)` whose fold KERNEL `step` calls a helper in tuple position (`let t = (extra(aux, q), 1.0)`, `extra` renaming its array: `let spare = a`) passes the ownership walk, which never resolves a named kernel's body, and the LLVM lane expands `extra` inside the kernel (applyKernel / emitTupleParts) with no pool scope, so the rename's copy is a pool the return-boundary event does not list -- NOT BUILT. With no kept inline the default build has no A7c region; the older join-driven (W1-D) inlines and A05's early releases carry the same lifetime regions (round 4 A01) and never warn. `optimizerGateMirrors` registers `BLADE_EPILOGUE_LEGS=1`, so `blade test opt-diff` compares the opt-in arm against the default; every test that asserts an ADMITTED inline builds under the explicit arm. Every RETAINED kept inline raises the coded WARNING `warning[BL7005]: experimental: the kept one-level inline (BLADE_EPILOGUE_LEGS=1) of <call> has an INCOMPLETE lifetime audit (G69: allocations made by the kernels it names may survive its return); the default build declines it` on stderr (W2-4 round 9, the user's decision), spanned at the call, ONCE per retained inline per lane, from each lane's own retention point -- the C++ `releaseInlinePools` and the LLVM `emitExpr` arms of the region's IRReleasePools statement, so also when that lane's fused form declined the legs and the planned inline stays -- through `Diagnostics.EmitterWarnings`, printed by the CLI after the lane that produced the artifact (a refused LLVM program's warnings are discarded; the C++ fallback raises its own) and joined to the corpus runner's captured warnings, so `// WARN: BL7005` pins read it; never in the default build, where nothing is retained (`epilogue_legs_kept_inline_warns_bl7005_both_lanes`, `epilogue_legs_default_build_declines_kept_inline`). The planned closure is the scope model A (`reviews/wave3-codex-reviews.md#codex-g69-design`: real lifetime scopes) -- a later item, not wave 4. Under that arm it is inlined one level only for an admitted plan that the planner's partial mirror of the lanes' preconditions accepts (an emitter can still decline and record it); its pools are released once per inlined call by a first-class IR LIFETIME REGION (round 4 A01, merged 2026-10-26): a unit let binds `IR.IRBeginPoolScope` before the inlined spine and `IR.IRReleasePools (scope, pools, call)` closes it after join reconstruction and the evaluated scalar return (also behind a deleted final join), the scope and the pools ordinary IRVar children so freshening and substitution keep them; one region per retained call, also for the older join-driven inline. CSE and scratch reuse conservatively exclude an event-bearing function, downstream motion passes read an explicit resource barrier (`scheduleHasLifetimeBarrierIn`, never a source write), `IRValidate` checks nested scope pairing, exact pool ownership and type, missing / duplicate releases and every later read (through storage / deferred aliases, callable captures and carried / embedded extents), the C++ lane releases each named dense pool through its tracking frame (or main's dense free) on the module, function and loop statement paths (functions used as values / kernels and OpenMP coverage mode decline the retained inline with a capability reason; an event reaching an expression renderer is refused), the LLVM lane opens a nested pool-tracking scope at the begin and pops it at the release (no enclosing scope owns those allocations, so nothing is freed twice), the interpreter runs both as no-ops; tested on `030`-`035` and round 4's `064_lifetime_*`-`072_lifetime_*` (a join inside the callee, two plans in one call, a dropped final join, a CSE-equal caller map, a function caller failing after the return, scratch reuse inside the callee). SCOPE (round 5, fail closed): owned = the forced rank-1 dense maps of a SINGLE inlinable call per statement whose inlined spine is otherwise allocation-free in its EVALUATION (rounds 6-7: every let, nested let, if / match arm, tuple, projection and compute it evaluates has an allocation-free value type -- numeric / Bool / complex scalars, unit, an index label judged by its INNER type, and tuples of those; no String, its C++ value owns heap storage, and no bare Nat --, it reads no String-typed value, evaluates no String literal, and calls NO user function DIRECTLY in any position: a call's expansion may allocate outside the owned pools, and callee bodies -- and the bodies of the fold / map kernels it names, the known unaudited case above -- are not audited; builtin operators -- arithmetic, libm, casts, extents, folds and maps -- are not calls); a callee with anything else (an array alias / rename even inside a scalar branch -- which the LLVM lane would copy into an unlisted pool -- a loop object, a deferred map, an array tuple or projection, a String let or literal, `042` / `048`, a user call in a tuple position, a failing caller or a scalar let, `044` / `045` / `046`), or a statement holding a second inlinable call, is not retained for A7c (`callee let <name> ... not an owned allocation form` / `callee let <name> calls <f>` / `the statement holding <call> holds another inlinable call`; independent sibling-fold inlining is unchanged, so the sibling pass may still inline it for a join of its own, `043`, whose retained inline -- with the LLVM lane's alias copy for it -- is PRE-EXISTING W1-D behaviour, byte-identical with the gate off). A callee reading a String-valued EnumIdx label never reaches the kept inline today: the sibling pass's totality whitelist keeps that call a call (`047`). BL7005 marks the region by its first owned pool's binder (never a join member, so the rebuild never drops it). Unproved: that no BUILTIN operator's lowering allocates outside the owned pools (the builtin set is trusted, not audited, in either lane). A callee that may fail is never inlined and keeps its frame (`029`). Operands must be fresh storage (an alias or named view declines, `028`). Declines: a threaded producer (strict legs never split per thread), a leg kernel requesting omp in a threads build, a leg over the producer's OUTPUT (B1 owns it), a leg capture or seed bound after the producer, an intervening write, no lane able to carry the legs (a non-literal B1 seed, BLADE_FOLD_LANES=off under a licence), a non-total or writing leg. Corpus `sibling-folds/019-048`; needles in `tests/OptimizeTests.fs`; raw bits, fault texts and ASan release census in `blade test cell-epilogue` |
| Print selection (`blade run --print a,b` / `BLADE_PRINT`) | Core | the compiled program prints only the named top-level bindings instead of every one, in both lanes (the llvm lane honours it too, handing a selection it would not print to the C++ lane for the BL7004 text -- G12); an unknown name refuses (BL7004). What a program prints is its own cost at scale: a 4000 x 4000 map printed 231 MB and took 31 s, of which 28 s was the printing. For benchmarking, large arrays, and pipelines whose inputs are not the answer. `CodeGenState.printSelection`, `CodeGen.genPrintStatements`, `Interp/Run`; pins in `blade test cli` |
| Print forms (`--print-form test\|display` / `BLADE_PRINT_FORM`) | Core | two spellings of a program's prints: the TEST form every pin, doc fence, harness and the REPL read (15 / 6 significant digits, no units, `__exprN = ` labels, sum types unprinted), and the DISPLAY form `blade run` / `compile` / `emit` / `plan` default to (shortest round-trip floats, units after the value, bare expressions unlabelled, sum types and the structs holding them as their literals), identical in the C++ lane, the LLVM lane and the interpreter (formalism 3.9; deep review P3-26). `blade test` pins the test form and refuses `--print-form`; `blade plan` names the form and its source. `Blade.PrintForm`, `blade_shortest.h`, `CodeGen.genPrintStatements`; pins in `blade test print-form` |
| Revision reuse: tile cache across Icechunk snapshots (`BLADE_TILE_CACHE=<dir>`; a pure elementwise map / co-iteration over whole-variable dense icechunk reads runs one leading-axis tile at a time, each tile keyed by the task text, the output geometry and the content identities of exactly the chunks it reads; a warm run skips the recompute and, with the probe hoisted before the read, the chunk reads of every unchanged tile; cold = warm = interpreter stdout; an input nothing observes but the tiled nest -- with `--print` selecting away the array itself -- never fetches the chunks its hit tiles would have needed, which is where the saving becomes real: 2.5x warm over untiled on a 4000 x 4000 field with a transcendental kernel) | Core (v1, opt-in) | `src/CodeGenTiles.fs`, `src/cpp/blade_tilecache.hpp`, `ZarrProvider.genAssembleFlatPhased`; [features/chunked-data.md](features/chunked-data.md); `tests/IcechunkTests.fs` §22; `BLADE_TILE_CACHE_VERBOSE=1` prints the `[tiles]`/`[chunks]` census |
| Input manifests + run records (`blade plan` lists every provider read and compile-time fold with element type, axes, storage and identity policy -- `content` hash for folds, `version` size+mtime for runtime reads; `BLADE_RUN_RECORD=<path>` / `blade run --run-record` makes the executable write a JSON record at exit: status incl. BLxxxx aborts, observed inputs, executable + toolchain identity, march/fp policy and linked routes via `-DBLADE_RR_*`, RNG generator) | Core | `src/RunRecord.fs`, `src/cpp/blade_run_record.hpp`; [features/input-records.md](features/input-records.md); `tests/RunRecordTests.fs` (`blade test run-record`) |

### 16.0 `BLADE_OMP_THREADS` — spending the licence per deployment

`omp` / `omp(a: n)` in source is a **licence**: a statement about the kernel
(which dimensions are safe to thread, which folds are safe to reassociate). It
is part of the program. Whether a given **build** spends that licence is a
property of the machine the binary will run on, and that is what this
environment variable decides. One source, per-deployment builds.

| `BLADE_OMP_THREADS` | Emission |
|---|---|
| unset, or `2`, `8`, … , or anything unparseable | **Default.** Thread pragmas are emitted wherever the source licensed them; the degree of parallelism remains the runtime's `OMP_NUM_THREADS` |
| `1`, `0`, `off` | **Serial emission.** Every thread-level construct is suppressed — `parallel for`, `collapse`, `schedule(dynamic)`, the reductions' explicit teams, and the native `gram`/`matmul` threading macros |

**Why it is not the same as `OMP_NUM_THREADS=1` at runtime.** GCC outlines a
`parallel for` body into a separate function called through the OpenMP runtime;
that is a *compile-time* decision whose cost is paid even when the team turns
out to hold one thread. Measured on a licensed row map:

| | |
|---|---|
| pragma emitted, `OMP_NUM_THREADS=1` | 488 µs |
| **no pragma emitted** | **263 µs** (1.86× faster) |
| pragma emitted, multi-threaded | 187 µs (parity with hand-written C++) |

**A short loop opens no team** (2026-12-16). Opening a team cost 30 to 75 µs on
the machine it was measured on, so a short licensed loop ran several times
slower than the same loop without the clause. `BLADE_OMP_MIN_LENGTH`, or
`--omp-min-length n` on one command, is the shortest loop worth a team, in cells
of simple arithmetic; the default is 500,000. A division counts as one cell
more and any other math function (`exp`, `sin`, `^`) as 32 more, because the
measured break-even was about 400,000 cells of `x * a + b`, 200,000 of
`1 / (1 + x * x)` and 13,000 of `exp(x)`. `0` threads every licensed loop. A
loop under the cutoff is emitted exactly as `BLADE_OMP_THREADS=1` emits it, and
the census line and `blade plan` say how long it is. What is counted:

- the cells of every loop inside the licensed one, so seven rows of a
  million-cell fold are long;
- one pass at a time when the licence is on an inner level, which opens a team
  on every pass of the loops outside it;
- steps times cells for a `let rec` whose whole time loop runs on one team.

When only the run knows the length (an array read from a file, a filtered
array, a generic function), the program tests it there and holds both forms.
A kernel that folds the rows it receives counts their cells, and a licence on
an inner level is tested by the length of one pass. `gram`, `matmul` and
`gram_apply` without a library open a team without a licence, because their rows are
independent; they follow the same cutoff, with 1.25 cells for each multiply-add.
These loops keep the threads they ask for, whatever their length: rows grouped or ragged at run time, a
triangular nest or a `<&!>` join over a run-time extent, and a kernel the estimate
cannot price (a recursive call, a sort, a `let rec`, a range of run-time length
inside the kernel).

**When a short threaded program is now and then slow**, try `OMP_WAIT_POLICY=passive`
in the environment you run it in. It helps a program that runs for some milliseconds
with as many threads as the machine has cores, on a machine that is also busy with
something else: two threads can land on one core while the others spin, and a run
loses 10 to 60 ms. With `passive` the waiting threads sleep. Measured on Linux with 4
threads on 4 cores, that left 2 slow runs of 1,170 where there were 22, and the median
run took up to 13% longer. A program with many short parallel regions was not
measured, and sleeping threads cost it most. Blade does not set the variable: a
compiled program keeps libgomp's default.

**`omp simd` is never suppressed.** A `simd` construct creates no team and is
not outlined, so it costs nothing at one thread. Sites that emitted
`parallel for simd` therefore drop to `omp simd`, and the Path A reduction below
drops to `omp simd reduction(<op>:acc)` — the thread half goes, the vector half
stays.

**Guarantees.** Serial emission changes *what is emitted*, never *which programs
compile*, and never the values of a MAP: a suppressed map nest is byte-identical
to the same program with the clause deleted. A licensed FOLD keeps spending its
reorder licence in the vector half (`where omp` implies simd: Path A drops to
`omp simd reduction`, a Path B fold over a one-level deferred computation takes
the `omp simd reduction` / K-lane form, a dot-class one the explicit K-lane
vector tree of `blade_fold_lanes.hpp`), so its last bits may differ from the
threaded build's -- both are the serial fold up to the licensed reassociation
(and since 2026-10-19 the threaded build runs the same fast form INSIDE each
chunk: the vector tree per chunk for a dot-class body, `omp simd reduction` per
chunk for any other builtin `+`/`*` body, `BLADE_FOLD_LANES`);
`BLADE_FP_REPRO=1` is the build that keeps the serial association. Each decline
leaves a
`// [omp] requested but emitted serial: BLADE_OMP_THREADS=…` line in the
generated C++, so a dropped clause is never silent. A numeric value ≥ 2 does
**not** bake `num_threads(n)` into the binary — v1 leaves the degree to the
runtime deliberately, since Path B's determinism contract is stated in terms of
the team size it actually gets. `-fopenmp` stays on the compile line in both
modes (`omp simd` needs it). MPI is out of scope: under `where mpi, omp(...)`
only the `omp` half is gated.

### 16.1 Parallel reductions (`reduce(xs, k)` with `omp` on `k`)

`reduce` is serial by default, like every other loop in Blade. It parallelizes
when the **fold kernel** carries `omp` in its where-clause:

```blade
let xs = [1.0, 2.0, 3.0, 4.0]
let s1 = reduce(xs, lambda(a, b) where omp -> a + b)                         // builtin body
let s2 = reduce(xs, lambda(a, b) where comm(a, b), omp -> a + b + a * b)     // declared comm
function myAdd(a: Float32, b: Float32) where comm(a, b), omp -> Float32 = a + b
let s3 = reduce(xs, myAdd)                                                   // named, same rule
// EXPECT: s1 = 10.0
// EXPECT: s3 = 10.0
```

`omp` here is the **bare** form (no parentheses): a fold walks one axis, so
there is no per-argument depth to name — the only question is whether the axis
may be reordered. The parenthesised `omp(a: n)` form is unchanged and still
means "up to n dimensions of argument `a` may carry threads" for map kernels.

**The licence.** Chunking a fold hands different associations and different
orders to different threads, so the kernel must be commutative *and*
associative. Two things grant it:

- **`comm(a, b)` declared on the kernel** — the same word `<@>` uses to opt into
  symmetric storage, and already cross-checked against the body's deduced parity
  (a provably antisymmetric body is `BL4013`, not a licence).
- **A recognised builtin body** — exactly `a + b`, `a * b`, `a && b`, `a || b`
  over the two parameters. These carry both properties outright and need nothing
  declared.

`omp` on a fold kernel with **neither** is `BL4016`, a hard error, not a silent
serial fallback: "asked and got serial" and "never asked" emit byte-identical
C++, so a dropped clause would be invisible.

**Two emission paths.**

| | When | Emitted shape |
|---|---|---|
| **A** | builtin `+`/`*` body over a real arithmetic element type, flat 1-D sweep (dense rank-1, or a CompoundIdx/SparseIdx `.data` walk) | one `#pragma omp parallel for simd reduction(<op>:acc)`; the accumulator is seeded exactly as the serial fold seeds it and the original value participates in the combine |
| **B** | every other licensed kernel, and every reduce over a deferred computation | an explicit team with contiguous per-thread chunks, each seeded from its own first value, combined in thread order through the fold wrapper. Needs no identity element, so any user kernel works |

Path B over a deferred computation chunks the **outermost** loop level only:
each thread runs the whole inner nest serially over the outer indices it owns,
so an inner triangular level is correct without any special handling. It also
materializes no intermediate array.

**Caveat: the reorder is real.** `comm` is checked; **associativity is not** —
no deduction establishes it, so `omp` on a fold kernel is your explicit reorder
licence, the same trust model as `comm`'s escape hatch. In floating point,
addition is not associative, so a parallel fold can differ from the serial one
in the last ULPs. Path B is deterministic for a fixed `OMP_NUM_THREADS` (chunk
boundaries and combine order are fixed functions of the team size); Path A hands
the combine to the OpenMP runtime, whose order the standard leaves unspecified.
Integer-valued data is exact under every association and reproduces bit-for-bit
either way.

**Not parallelized (deliberately):** the expression form of `reduce` (an IIFE
inside a kernel body or arithmetic — it routinely already sits inside a parallel
region; hoist it to its own `let`), multi-leaf `<&!>` fused fold trees, and
a PARTIAL reduce over compact symmetric/antisymmetric/Hermitian storage (each
result cell folds its logical row, mirrored cells included:
[symmetric-arrays](features/symmetric-arrays.md)).

**The orbit-class fold (logical sums over compact storage).** The FULL fold
`reduce(S, (+), axes = r)` over a SymIdx/AntisymIdx group of rank r is the
full-domain sum over the logical (mirrored) cells (it is rewritten into the
logical walk `reduce(method_for(range<I>) <@> lambda(i) -> .. f(S(i, j, ..)) ..,
(+))`, which programs also write directly). The loops range over `S`'s own index
type, so the axis needs no declared name: `1..n`, `Idx<n>` and array literals of
static length take the same fold. Under the reorder licence (every
level a builtin `+`; not `BLADE_FP_REPRO=1`) both back ends fold that walk in
ONE pass over the packed pool: one accumulator per orbit class (weights 1/2 at
rank 2, 1/3/6 at rank 3, `r!/prod(m!)` in general; a strict group's mirrors
evaluate `f(-x)` and its repeated-coordinate cells `f(+0)`), the class sums
combined by additions only (`(S + S) + S`, never `3.0 * S`, which a
contracting compiler could fuse into an fma that is no association of the
logical terms). `blade plan` names it `fold form: orbit-class fold (rank r, k
classes)`, or the reason it was not taken; `BLADE_ORBIT_FOLD=0` keeps the
logical walk. The pool must be STORED: over a deferred map a kernel reads, the
walk reads it privately and is kept, with the decline in `blade plan` ("the
compact array is a deferred computation (no pool to walk)"); `|> compute` the
map first to get this form (and the ordered orbit scatter below). Corpus
`symmetry/112`-`115`; proof in `src/OrbitFold.fs`.
COMPACT ROW CLASSES (`[compact-row-classes v1]`, gate `BLADE_COMPACT_ROW_CLASSES`,
both lanes): when the compact pool is a rank-2 map produced by the plain compact
nest right before the walk (nothing reading it or writing in between, the cell
body unable to abort), each packed row's class partials -- diagonal and
off-diagonal; strict: the orbit class and, for a kernel of unknown parity, its
mirror -- are computed from zero right after the row is stored (inside the
producer's `omp` team), and the fold sums them in ascending row order before
the same addition-only combine: no second pass over the pool. Licensed only
(repro keeps the ordered walk), and it CHANGES licensed bits relative to the old
orbit pass (a different regrouping of the same terms); within one lane and build
the result no longer depends on the team size. The LLVM lane is serial and sums
each row with its vectorizer's own tree, not the C++ lane's fixed
`blade_fold::sq`/`sum<8>` tree, so the lanes agree to tolerance, not bits.
Declines when the cell body reads a value bound after the producer, when the
fold itself (its seed or walk) may write, or when anything between producer and
fold reads or writes. (The bench expert folds packed COLUMNS: this shares its
locality and one-team principle, not its schedule.) Corpus `symmetry/129`-`131`.

**Threaded complete rows under `BLADE_FP_REPRO=1` (C++ lane).** The repro
build keeps every fold's serial association, so Path B's per-thread partials
are off; what a `where omp` request can still buy is concurrent evaluation of
INDEPENDENT COMPLETE ROWS. When a fold's one outer level's value is one
complete scalar fold per index (the logical-walk checksum above, with the
licence on the outer fold kernel), each row's fold runs whole on one thread
into a slot and the outer chain runs serially, ascending from its seed: the
serial walk's value, bitwise under `BLADE_FP_CONTRACT=off`. Admitted only for
row bodies AND outer fold kernels on a closed total/pure whitelist (no integer
`/` `%`, no float -> int cast, proven subscripts, no writes, ...: a panic in a
team would be a race, and a kernel write would be reordered past rows) above a
static work gate (`BLADE_TILE_TUNE rowslots_min`, provisional). `blade plan`
names it `fold form: threaded complete rows (repro)`. Where the ordered orbit
scatter below ALSO admits the walk, the DEFAULT takes the scatter (round 3:
measured faster under mt8 repro, pairkernel 0.841 / comoment3 0.843 of the row
slots' time; the row-slot record says `admitted but yielded`; the bits are
pinned equal across the forms by `blade test omp-reduce`'s raw-bit battery),
`BLADE_FOLD_ROW_SLOTS=prefer` takes the row slots (the round-2 order), and
`BLADE_FOLD_ROW_SLOTS=0` (or `off` / `false`) disables the row slots only --
the walk is then the scatter where it admits it, else the serial walk. The
LLVM lane runs the serial walk -- or,
where the ordered orbit scatter below admits the walk, that scatter. Corpus
`symmetry/128`; `blade test omp-pragma` / `omp-reduce`.

**The ordered orbit scatter (strict logical sums over symmetric storage; both
lanes).** The same logical walk over a packed SymIdx<2, n> or SymIdx<3, n> pool, in a
build where EVERY level's fold is strict (`BLADE_FP_REPRO=1`, or no level
carries a reorder licence -- a `where repro` kernel), is ONE pass over the
pool that feeds every chain of the source exactly its source operand
sequence: a canonical cell's term `f(x)` goes to row chain R[i] and, off the
diagonal, to R[j], in an order (G-row groups: the diagonal block, then per
column the G row chains and the column chain in row order) under which every
chain receives its logical row in column order, from its own seed, through its
own kernel applied accumulator-first; the outer chain runs serially over the
completed rows. Rank 3 keeps ONE leaf chain per unordered pair (the same
operation tree for (i, j) and (j, i)): per first coordinate, the slice
scatter feeds H row i and the third event H[j, k] <- i from the same term,
then the middle and outer folds run over H. Nothing is reassociated, so no
licence is consumed and any pure TOTAL kernel (`b - a * 0.5`, an `if`-max)
and any coordinate-free seed (`-0.0`, `0.75`) qualify; the result is bitwise
the walk under `BLADE_FP_REPRO=1 BLADE_FP_CONTRACT=off` (`blade test
orbit-scatter`; under contraction the two forms may fuse differently). Taken
only where the licensed orbit-class fold declines; it takes precedence over
an admitted threaded complete-row form (round 3; `BLADE_FOLD_ROW_SLOTS=prefer`
gives the row slots the walk instead); declined (with the reason in `blade plan`) for
AntisymIdx pools, rank >= 4, a mixed licensed/strict nest, a body / kernel /
seed outside the closed total whitelist, a seed that mentions a coordinate.
`blade plan` names it `fold form: ordered orbit scatter (rank r, extent n, row
groups of G)`; `BLADE_ORBIT_SCATTER=0` keeps the walk (`BLADE_ORBIT_FOLD=0`
does not: it disables only the licensed regrouping). Corpus
`symmetry/132`-`135`.

**The row-owned pull (rank 3, threaded strict builds; C++ lane).** When the
rank-3 walk's OUTER level carries a thread request (the outer fold's `where
omp`, or a map `omp(i: 1)`) in a threaded strict build, the C++ lane runs the
scatter's LEAF chains on the team, partitioned by H row: the owner of row a
seeds every H[a, b] once, pulls T(c, a, b) for c < a in ascending c, then runs
slice a's group scatter with no third event -- every pair chain's source
sequence, on one thread -- and after a team-completion barrier the middle and
outer chains run serially from their seeds. Under `BLADE_FP_REPRO=1
BLADE_FP_CONTRACT=off` it is bitwise the serial scatter and the walk at every
team size -- the raw result bits are compared across the pull at T = 1 / 3 / 8,
a restricted team, the pull off, the serial scatter, the walk and the LLVM lane
(`blade test orbit-scatter`, through `BLADE_PRINT_BITS`), with one NaN payload
(a NaN meeting a NaN of another payload is outside the contract: the compiler
may commute an IEEE add, which keeps the value, not the payload); a
contraction-fast build is not verified bitwise (the forms may contract
differently, as the walk does per context). A requested or ACTUAL team of one
runs the serial slice form's leaf stage instead (`serial-leaf3`), and the run
record's `forms` census names each site's executed form with the requested and
actual team. The cell function is evaluated once per read (the serial form's
same-term reuse across rows is not kept). Its admission audits all five parties
(pool producer, walk, outer kernel, seed, intervening bindings) with the shared
write analysis. `blade plan` names it `..., row-owned pull on a thread team`;
`BLADE_ORBIT_PULL=0` keeps the other strict forms; the LLVM lane keeps the
serial scatter. Corpus `symmetry/138`-`139`.

**The row orbit action (rank 2, one channel, a stored SymIdx pool; C++ and
LLVM lanes, with a lane split on thread requests and types).** A ROW ACTION -- `u = method_for(range<I>) <@> lambda(i) ->
reduce(method_for(range<I>) <@> lambda(j) -> g(S(i, j), V(i), V(j), ..), k, s)
|> compute` at top level, over a STORED SymIdx<2, n> pool S, with g a pure total
scalar function of the cell value, of rank-1 dense weights read at the row's
own coordinate i or at the partner j, and of invariant scalars -- is ONE pass
over S's canonical cells filling `u`'s own pool. The ROLE-TERM RULE: an
off-diagonal cell (a, b) is read once and its term evaluated TWICE, row chain a
with own = V(a), partner = V(b) and row chain b with own = V(b), partner = V(a)
-- never one weighted term at both endpoints (S01 = 2, V = [3, 5]: S(i, j) *
V(i) is 6 at (0, 1) and 10 at (1, 0)); the diagonal once. Each row chain gets
its terms in ascending j from its own seed through its own kernel (the rank-2
scatter's order), so the result is the row walk's: tested as RAW BITS for
Float64 under `BLADE_FP_REPRO=1 BLADE_FP_CONTRACT=off`, in both lanes
(`blade test orbit-scatter`). An explicit seed is preserved (an explicit -0.0
seed over all -0.0 terms stays -0.0, raw bits), and on a STRICT route
(`BLADE_FP_REPRO=1`, or a `where repro` body) a SEEDLESS `(+)` row is the
left fold of its cells: its synthesized seed is there the exact identity
-0.0 (gap G74), so an all -0.0 seedless row is -0.0 -- it was +0.0 -- in the
action, the knob-off walk and the interpreter alike, and a NaN first cell's
payload is the row's (raw bits, both lanes); a licensed build keeps the base
+0.0 seed. Taken in licensed builds too (the serial chain is an
admissible association; recorded); `BLADE_ORBIT_ACTIONS=strict` restricts it
to strict builds, `0` keeps the row walk. LANE SPLIT on a thread request: in
the C++ lane, with threads enabled and any request on the map, the inner map
or the fold, the action is declined and the old emitter runs (the row walk
keeps the request); the LLVM lane has no thread runtime and takes the serial
action whenever its own admission succeeds (otherwise its own fallback, the
row walk). TYPE SPLIT: the C++ lane admits Float64 / Float32 / Int64 / Int32
pools, weights and accumulators, the LLVM lane Float64 / Int64 only (anything
else declines there and runs that lane's walk). Declined with the first failed
condition for AntisymIdx / Hermitian / wreath pools, two contracted axes in one
stage, the pool read at both coordinate orders or a second compact array, a
weight read at another subscript or not rank-1 dense over S's index, a
deferred pool or weight, a per-row seed, a term / kernel / seed outside the
closed total whitelist, a block-local or function-body action (v1's storage
proof covers top-level bindings), the C++ lane's threaded-request case above,
and a writing party (the five-party audit: producers, consumer, fold kernel,
seed, intervening bindings) -- a finite set of tested refusals, not an
exhaustive list; a walk FOLDING weighted rows is declined too (a mixed licence
nest first). Multi-channel is NOT RECOGNIZED: a tuple kernel or seed returns
`ActionNotAction` (`OrbitFold.recogniseAction`), with no refusal record.
`blade plan` names it `fold form: orbit action (rank 2, extent n, 1 channel,
row groups of G)`. Corpus `symmetry/140`-`141`; bench kernel `pairaction`.

**`where repro` — the reproducibility demand (named functions only).** The
inverse of the reorder licence: the function's emitted body must keep the
interpreter's operation sequence. Discharged as (a) `BLADE_REPRO_FN` on the
emitted definition — `noinline` + `-ffp-contract=off` on GCC, so the body
neither contracts to FMA nor gets re-inlined into a contraction-licensed
caller; (b) call form everywhere a named function already has it (direct
calls, kernel positions via the eta wrapper — loops call the function rather
than inlining its arithmetic); (c) a veto inside `foldReorderLicensed`, which
covers the OpenMP fold paths, every K-lane / `omp simd reduction` fold form, and the LLVM
lane's fast-math flags at once — `where comm(a, b), omp, repro` on a fold
kernel emits serial with a `// [omp] requested but emitted serial: fold
kernel is `where repro`` marker; and (d) BLAS/LAPACK/cuBLAS routing declined
while the body emits (BLAS differs in the last ULP; an eigenbasis is not even
unique). The demand covers every fold the body PERFORMS (gap G80): the
lambdas and sections lifted from the body inherit it, and a `reduce` there
whose kernel is a function declared ELSEWHERE (`reduce(xs, add)`, `add`
carrying `comm` / `omp`; local or imported, capturing or not, directly or
through `let k = add` aliases) runs, for that use only, `add`'s REPRO TWIN:
an exact copy (same parameter ids, body, captures, clauses and name in
panic frames and locations) marked repro, placed beside its origin -- the
fold keeps the ascending chain, the request its census line, and `add`'s
other uses their licence (`blade test orbit-scatter`, corpus
functions/550-553, multifile/041). A function-typed PARAMETER kernel has no
callable to point at; both compiled lanes refuse such a fold (BL7004
deferred, a pre-existing BL9002 stored). Refusals: on a lambda (the annotation cannot travel into textual
inlining — name the kernel), on a `static function` (compile-time evaluation
has no emitted body), and combined with `cuda` (device contraction/rounding
cannot discharge the demand). A main-local emission (function forced into
`main()` as a `std::function`) keeps the routing veto but cannot carry the
attribute; the emitted text says so rather than staying silent.

## 17. Equivariance and ML (shipped module)

Module doc: [features/equivariant-nn.md](features/equivariant-nn.md), canonical.
Part II (the equivariant ML library) is landed; Part I's original core-language
hook — a value-level `with equiv(G, ρ)` annotation checked per-expression by the
unifier, with `EquivIdx<n, G, ρ>` carrying the rep data — was **superseded on
2026-07-28** and is archival only (module doc status note + §1–4). The adopted
factoring splits it in two: rep DATA lives in index types and unifies like any
other type (`IrrepsIdx<spec>`, `PgIrrepsIdx<G, spec>`), while the rep CLAIM is a
deduced-then-pinned *signature* attribute (`where ml.equiv(G)`), the same
lattice-plus-pins shape `comm`/`anticomm` use. `ml-spec §N` citations below point
into the retired ml-spec plan; its surviving material is in the module doc.

The whole surface is import-gated — `import ml as ml`, then `ml.<name>(...)`;
bare names are unbound and `from ml import ...` is rejected. Checking is
compile-time only, zero runtime cost.

| Feature | Status | Notes / sources |
|---------|--------|-----------------|
| Representations and irreps (parity, multiplicity) | Partly Done | shipped spelling is a `let static` list of `(l, parity, mult)` triples plus the spec-computing statics, not the `2*L1o + 3*L2e` sugar of ml-spec §2 |
| ML ops at the width of their operands (`ml.linear`, `gated`, `tensor_product`, the `derive_*` layers, `sym_lift`, `scalars`, `norms`, the Cartesian bridges) | Core | An op over Float32 operands elaborates to a Float32 routine (buffers, result, coefficient tables computed once in the compiler at Float64 and rounded on emission); two widths are BL3020; the width is read by the shared shape oracle (ElabShapes), and an ml op result is a shape witness for what reads it. Float64 programs unchanged. Open: `y_to` (scalar operands) and the operand-free binding forms stay Float64, an operand whose width the oracle cannot read defaults to Float64 (G484-G487; corpus `ml-ops/031-032`, `ml-e2e/003`) |
| `IrrepsIdx<spec>` (block-structured primitive index type; flat-dense, spec-keyed nominal identity + nominative aliases; block-navigation statics `irreps_len/l/parity/mult/dim/offset`) | Core (v7) | ml-spec §3; module doc §6/§11b (the DepIdx equation is the semantic reading — DepIdx iteration codegen is NOT landed); corpus `index-types/111–119`, `ml-ops/005–008` |
| Clebsch-Gordan machinery: real-basis coupling tables, path validation, CG lookup | Partly Done | tables are compiler-native (`WignerTables.fs`, pinned against the `ml/` oracle) and baked into elaborated ops; the ml-spec §4 user-facing `CGPath`/`CGIdx` dependent records are not built (module doc §11b F1 resolution) |
| Equivariant ops: `tensor_product` (paths, weights, block indices) / `y_to` / `linear` / `gated` / `linear_rows` / `gated_rows` / `scalars` / `norms` (compile-time elaboration, static specs, real-basis CG tables) | Core (v7) | module doc §11b; corpus `ml-ops/` (24 files) + `ml-e2e/002`; elaborated ops stamp `IrrepsIdx` on their signatures and `grad()` differentiates through them |
| Spherical harmonics (`ml.y_to`) | Partly Done | real solid harmonics, lmax ≤ 2 (explicit polynomials); ml-spec §6's recurrence for lmax > 2 pending |
| Certificate disciplines: `where ml.equiv(G)` (O(3), SO(3), and the point groups), `where ml.galilean(u, …)`, `where ml.perm_equiv` | Core | signature attributes, not expression annotations; checked by `MLEquiv.fs` / `MLGalilean.fs` at the `MLElaborate` pass-1/pass-2 seam, with a typecheck-resident second opinion in `DeduceRep.fs`. A pin is a *polymorphism license*, the equivariance analogue of `comm`. Generator-based (Lie-algebra) discharge accepts hand-written bodies that composition-only checking rejected. Corpus `ml-equiv/` (106 files) |
| Certificate deduction: speculative `where ml.equiv` / `ml.galilean` suggestions | Core | BL4011 / BL4014 warning channels plus structured `deduced[]` entries (`kind` "equiv" \| "galilean") in `ide check --json`; propose-don't-export — always warnings, and deliberately no `--strict-pins` arm, since a certificate owns no storage decision |
| Diagnostics | Core | BL4007 no equivariant map exists (Schur-zero hom-space, and tensor-product outputs no CG path reaches); BL4008 / BL4009 / BL4012 equivariance / galilean / permutation-equivariance discipline violations; BL4011 / BL4014 certificate suggestions; BL9004 internal deduction disagreement (typed walker contradicts the seam checker — an ICE that stops the build, never the user's fault) |
| Synthesis, O(3): `ml.derive_linear` (degree 1), `ml.derive_tp` (uncompacted bilinear, output spec = full CG decomposition), `ml.derive_sym_tp` / `ml.derive_alt_tp` (S₂-compacted self-products), `ml.derive_poly` (degree K ≤ 4 homogeneous, K = 1 degenerating to `derive_linear` bit for bit) | Core | each emits the COMPLETE Schur basis of the admissible hypothesis space as ordinary Blade source — the parameter count is a theorem, and the certificate holds by construction, so a pin needs no proof search. This is the primary user surface, in place of hand-derivation. Corpus `ml-equiv/` |
| `ml.sym_lift` (degree-K monomial lift) and the conversions `tensor_to_irreps` / `sym_to_irreps` / `irreps_to_sym` | Core | rep-INTRODUCTION and rep-ESCAPE forms; deliberately left uncertified (a stamp would be a false axiom) — `sym_lift`'s output is a plain `Idx<cells>` monomial space whose O(3) action is `ml.sym_spec(SPEC, K)`, not an irreps space |
| Synthesis, Sₙ index-action: `ml.derive_perm_linear` (complete basis of Hom_Sₙ(ℝ^{N^K}, ℝ^{N^L}) = orbit indicators = partitions of the K+L axis positions into ≤ N blocks), `ml.derive_perm_bias` (K = 0, the invariant-constant space), `ml.perm_matmul` | Core | the `ml.perm_equiv` discipline; flat row-major node-power buffers, L = 0 the invariant readout. `perm_matmul` is PPGN's engine — the one bilinear shipped by name rather than by synthesis, since the Sₙ bilinears at that arity have no orbit-indicator basis (`derive_perm_tp` deferred). Corpus `ml-equiv/` |
| Synthesis, point groups: `ml.derive_pg_linear` + `PgIrrepsIdx<GROUP, spec>` (`C4`, `D4` shipped) | Core | the complete ℝ-Schur basis over a frozen character table, Frobenius–Schur aware (real irreps degenerate to `derive_linear`'s loop nest verbatim, for ulp agreement). Certificates do not transfer between groups. `ml.restrict` (O(3) ↓ point group) is deferred; corpus `ml-equiv/045–052`, `094`, `104` |
| Static sizing builtins | Core | `sh_spec`, `total_dim`, `tp_spec`, `hom_dim`, `sym_spec`, `alt_spec`, `tp_weight_dim`, `tp_full_weight_dim`, `linear_weight_dim`, `sym_tp_weight_dim`, `alt_tp_weight_dim`, `poly_weight_dim`, `perm_weight_dim`, `perm_bias_dim`, `irreps_*`, and the point-group set `pg_total_dim` / `pg_hom_dim` / `pg_irreps_len` / `pg_irreps_dim` / `pg_irreps_mult` / `pg_irreps_fs` / `pg_irreps_offset` / `pg_restrict` (returns a spec, not an int). Value position only (`let static SOUT = ml.tp_spec(S1, S2)`); the annotation then names the static |
| Norm activation | Near-term | ml-spec §8.2; `ml.norms` (invariant norm readout) is shipped and is a different op |
| Message passing: `scatter` / `gather` | Near-term | ml-spec §9 (expressible today as loops — `ml-e2e/00*` do; dedicated ops pending) |
| Reynolds applications: symmetric message passing, higher-order interactions, antisymmetric applications | Near-term | ml-spec §14; the CG exchange-symmetry compaction shipped as `derive_sym_tp` / `derive_alt_tp` (measured 30–42%, not the 2–4× originally claimed — module doc §9) |
| Automatic differentiation (`ad.grad` reverse mode, v1 subset incl. `if` / `match` (the adjoint of the arm that ran; corpus `ad/9900-9935`) and any first-order recursive-array recurrence `prefix :: g(prefix(n-1), ..)` through the direct loop run backwards, O(n) -- [features/automatic-differentiation.md](features/automatic-differentiation.md); `ad.jvp` forward mode, strict superset incl. overwrites/recurrences/product folds/if-else/units/combinators through C7 pipelines; array-valued `ad.jvp` = `(y, J v)` and the seeded `ad.vjp` = `Jᵀ w` into grad's buffers -- a matrix-free linearization, incl. the LU derivative actions through `m.lu_solve[_t]`, [features/automatic-differentiation.md](features/automatic-differentiation.md), corpus `ad-jvp-comb/110-114`) | Core | AST-level source transforms, one pass; the feature page has the calls and what each mode accepts; composition `ad.jvp(ad.grad(f))` = HVP, `ad.jvp(ad.jvp(f))` = second-order; corpus `ad/` + `ad-jvp/` + `ad-jvp-comb/` + `ml-e2e/`; at the width of the function's own signature -- a Float32 function differentiates at Float32 (cotangents, tangents, seeds, buffers), a cast inside the body differentiates as the cast back, a mixed-width signature or a local at the other width is BL5500 / BL5501 (G480, G481; formalism 2.4; corpus `ad/185-190`, `ad-jvp/023-024`, `ad-jvp-comb/116-117`); remaining work at the end of the feature page |

## 18. Graphs and trees

What is built: [features/trees.md](features/trees.md). The design for graphs and the rest of trees:
[features/graphs-trees.md](features/graphs-trees.md).

| Feature | Status |
|---------|--------|
| `TreeIdx<shape>` (a `let static` shape value): construction from a flat preorder literal, static whole-path reads `T((c0, c1))` and their composition, `extents`, printing, `reduce`, function-signature door with shape identity; `LeafIdx<S>` / `NodeIdx<S>` dense axes and `leaves(T)` | Core — `corpus/trees`, `blade test trees` |
| `method_for` / `object_for` over a tree slot, non-literal or wildcard paths, partial (internal-node) paths | Planned — refused with a stated reason (module doc) |
| Graphs as adjacency data + `where acyclic(g)`; `let rec` traversal (no `Trace`/`DAGIdx` types — deleted by the design) | Planned (P7) |
| Symmetric trees (commutative children) | Speculative |

