# Blade: Language Formalism (v11)

**Status**: canonical semantics for the Blade rewrite. Supersedes
`blade_formalism_v10.md` for language semantics. This document deliberately
contains *only* semantics: proofs live in [proofs.md](proofs.md) (mirroring the
machine-checked Coq tower), the feature census in [features.md](features.md),
feature modules under [features/](features/), related work in
`blade_literature_survey.md`.

**Corrections from v10** (details in proofs.md and the doc-set
[README](README.md)): product symmetry is *joint* per identity group, not
per-dimension (v10 §14.5/§14.6/§10.9.5 corrected); shared index spaces without
array identity license no symmetry; the H ∩ Stab lowering law is an exactness;
compound-index application is the single joint-tuple form; MonadPlus right distribution is
not a law.

**Implemented vs specified.** This document specifies the language; a few
constructs it names are designed but not built. Those are marked
**(planned)** where they appear (tables carry a Status column), and the
implementation status of everything else is pinned by `tests/corpus/`.
Code blocks tagged `blade` are checked by `blade test docs`; blocks written
in the formalism's own notation (metavariables such as `T₁^r₁`, `A*`, `...`)
are marked `sketch` and are not programs.

---

## 1. The S/T model

Blade is **structure-first (S/T)**: iteration structure is primary and
explicit; element operations are applied to it. Traditional array programming
is **collection-first (T/S)**: operations over collections, iteration implicit.

```
T/S:  Collection × Operation → Result     (iteration derived)
S/T:  Structure × Kernel → Result          (structure is a value)
```

The two fundamental array operations — iteration (enumerating positions) and
indexing (accessing positions) — are fused in Blade into a single concept, the
**loop object**, which can be constructed from either side:

```blade sketch
method_for(A, B)   // from structure: arrays determine iteration+indexing
object_for(f)      // from operation: kernel arity determines iteration+indexing
<@>                // application connects them, producing a Computation
```

The fusion rests on the isomorphism `Array<T, I, J> ≅ I → J → T`: arrays are
curried functions from indices to values (§4.3). Because the loop object owns
both iteration and indexing, kernels receive values anonymously — no index
naming — which is what lets one kernel serve every arity.

S/T and T/S compose rather than compete: S/T governs outer structure
(iteration, parallelism, symmetry); T/S combinators govern reduction strategy
inside kernels (`reduce` today; `scan` and `tree_reduce` are **(planned)**).

Why S/T is *required* (not merely chosen) for symmetric-tensor speedups is a
theorem package, not doctrine: iteration-object impossibility in T/S,
fixed-text impossibility for variable-arity triangular nests, runtime
reification necessity, zero-cost requiring compile-time symmetry tracking, and
the two-generators-plus-closure structure of the Trinity (loop reification,
dimensional currying, arity polymorphism). Statements, proofs, and their
checked Coq artifacts: proofs.md §2 and §9.

## 2. Preliminaries

### 2.1 Notation

| Symbol | Meaning |
|--------|---------|
| ℕ | Natural numbers |
| T | Base types (float, int, complex, ...) |
| r, n ∈ ℕ | Ranks |
| σ, τ ∈ ℕ* | Symmetry vectors |
| ε, δ ∈ ℕ* | Extent vectors |
| c ∈ ℕ* | Commutativity vectors |
| A* | Sequences of arrays |

### 2.2 Arrays

An array is a tuple A = (T, r, σ, ε): element type, rank, symmetry vector
(|σ| = r), extent vector (|ε| = r). σᵢ = σⱼ means dimensions i and j are
interchangeable; values are local to each array.

- Dense matrix: σ = ⟨1, 2⟩ · Symmetric matrix: σ = ⟨1, 1⟩ ·
  Partial: σ = ⟨1, 1, 2⟩ (dims 0,1 symmetric, dim 2 independent).

### 2.3 Extents

Extents are runtime values intrinsic to arrays — inferred from data sources,
declared in construction, or computed for T-dimensions. Extent-passing is
opaque to the user; extents flow from bound arrays. T-dimension extents may be
expressions over input extents:

```
tdim_extent ::= literal | input.extent(dim) | tdim_extent op tdim_extent
                where op ∈ {+, -, *, /}
```

**A dimension written in the source has content** (design-finding note 4,
ruled 2026-12-19). A dimension with no content WRITTEN IN THE SOURCE is
refused where it is written, BL3039: a range whose static bounds satisfy
lo >= hi (`0..0`, `3..1`; a bound is static when it is a literal or folds over
`let static` names), an index type whose extent is statically zero (`Idx<0>`,
`SymIdx<r, 0>`, `AntisymIdx<r, 0>`, `HermitianIdx<0>`, or a product with such a
factor, `<Idx<3>, Idx<0>>`; `range<I>` over such an `I` is refused at `I`), and
an empty array literal `[]` written as a value. An
extent is statically zero when it folds to 0 at compile time. It is written
over literals and names with `+ - * / ^`, and a `let static` it names counts
whatever its initializer is: `4 % 4`, a static function call, an `if` whose
condition is static (the arm taken decides), another module's static (`from Lib
import n`, or `Lib.n` in the initializer), read in the module that defines it.
A `let static` that integer overflow makes 0 is 0 here as everywhere.
A length that does not fold is not judged: a run-time or generic one, whatever
it turns out to be, or one read from a provider's store.
The boundary is the SOURCE: an empty ROW of a literal is content of the
enclosing array (the last row of a strict triangle, `[[1, 2], [3], []]`, a
ragged literal's empty row), an extent the compiler deduces is not judged (a
strict triangle over one element has an empty pool). A static-struct domain
whose constraints admit no cell is refused too, by its own code (BL3040, §3.5):
its emptiness is derived from its conjuncts rather than written. A dimension
that turns out empty at RUN TIME -- a range with a run-time bound, a mask that
keeps nothing, an argument of length zero -- is legal. `Idx<0>` names no
dimension a program holds; it is the question a base case answers, and where
the empty case is needed it is `zero`: a fold's starting value (§6.4) or a
recursive array's `| zero -> zero` arm (§7.5).

**A static extent fits its width** (gap G619). An extent is an Int64. One written
over literals alone is computed there; one over `let static` names must fit the
width the same expression has as a value (§2.4), so over Int32 statics it is at
most 2147483647, and a power has the width of its base. One past its width is
refused at the extent, BL4003, and never wrapped around to another length:

```blade rejects
let static a = 65536
type Big = Idx<a * a>          // 4294967296: declare `let static a: Int64 = 65536`
// ERROR: BL4003
```

The bounds of a static range `lo..hi` follow the same rule. An extent that folds below
zero is BL4003 too.

### 2.4 Value types, casts, and promotion

Base types: `Int32/Int64/Nat32/Nat64/Float32/Float64/Complex64/Complex128`.
`Nat32` and `Nat64` are the UNSIGNED integers: 0 .. 2³² - 1 and 0 .. 2⁶⁴ - 1. `Nat`
is `Nat64` under a shorter name wherever a type may stand (`Nat^1` is `Nat64^1`);
messages print `Nat64`. Apart from
the sign they follow every rule for the integer types below, units included
(`Nat32<meters>`). Over an index type the same names are index values, which are
signed (§3.10): `Nat<I>`, or `Nat64<I>`, in 64 bits and `Nat32<I>` in 32. Conversions
are EXPLICIT: a scalar type name in call position is a numeric cast —
`Float32(x)`, `Float64(extents(a))`, `Complex128(r)` — a plain-call
intrinsic, shadowable like `abs`/`complex`. Only bit-sized names exist in
type and cast position: the width-less `Int`, `Float` and `Double` are
refused with a steer (BL1004), as `True` / `False` are (BL1003). Legal
conversions: int↔int, int→float, int→complex, float↔float, float→complex,
complex↔complex, bool→any numeric (1 / 0), and the identity; units ride through unchanged. Refused
(BL3019): a complex source into a real/int target — which real is meant is
exactly what the cast cannot say; project with `real`/`imag`/`abs`/`arg` —
and a float source into an int target unless the rounding is visible at the
cast site, `Int64(floor(x))`, or with `ceil`, `round` or `trunc`, so truncation is always
spelled (a rounded value bound to a name and cast later refuses on
purpose). A cast converts the VALUE TYPE only: `VType(e)` is `e`'s type with
its element replaced by `VType` -- shape, rank, index types (symmetry
included) and units are kept, so array operands lift elementwise like
`cos(A)` (`Float64(S)` over a `SymIdx` array is a `SymIdx` array of Float64),
and `Int64(floor(A))` fuses the rounding and the cast into one kernel. This
holds where the operand's rank is not known yet: in a generic body,
`Float64(x)` over `x: T` is "`T` with element Float64" -- a scalar at a
scalar instance, a matrix at a matrix instance -- and `Float64(row)` over
`row: T^1` is a rank-1 Float64 array of `row`'s shape. A cast of a value whose type
is a function's own type variable (`Float64(reduce(row, (+)))` over
`row: T^1`) is a GENERIC cast: its legality depends on the instance, so it is
judged at every call against the type the call gives `T` (and again after
monomorphization) -- `stats.mean` casts this way, so an Int64 row averages in
Float64 and a complex row is refused at the call. Likewise a generic body that
returns `sqrt(x)` (or another complex-preserving math intrinsic) AS `x`'s own
type is refused at an integer instance, where the Float64 result would be
truncated. Arithmetic between a bare parameter variable and a scalar
(`function addone(x: T) = x + 1.0`) is typed `T`: `T` may be an array, which
the scalar broadcasts against, so `addone([1.0, 2.0])` is `[2.0, 3.0]` and
`addone(3.0)` is `4.0`. Each instance is judged by the mixing rule below, at
its call (BL3019): an instance whose element the scalar does not meet exactly
(an integer element beside `1.0`, a Float64 element beside the integer
literal `1`, Float32 beside a Float64 value) is refused, and the conversion is
the caller's to spell, with the type in call position (`addone(Float64(n))`,
`addone(Float64(xs))`). (`x: T^0` is the same variable declared a scalar,
§5.1: `addone` written over `T^0` refuses the array.) The same
judgment covers a variable that is only ever a scalar -- an array's element,
the `reduce(row, (+))` of a `row: T^1` -- so an Int64 row's sum plus `0.5` is
refused at the call; a body that means Float64 arithmetic converts first,
`Float64(reduce(row, (+))) + 0.5`.

**Arithmetic is defined on numbers only** (user ruling 2026-11-14). A Bool
is not a number, and neither is a String, a struct, a sum-type value, a
tuple, a function or the unit value: `+ - * / % ^`, the outer forms `[+]`
`[*]`, negation, compound assignment (`s += b`), a builtin arithmetic fold
(`reduce(m, (+))`), `prodsum` and the math intrinsics refuse such an operand
-- or an array of them, a mask included -- in every position, and so does a
comparison of one with a number (`true == 1`, `"a" < 2`); BL3001 (BL3007 for
an intrinsic). The one arithmetic operator a non-number takes is `+` between
two Strings, which joins them; two Bools, two Strings or two tuples still
compare with each other. An index value IS a number: an integer that carries
its index type the way a quantity carries its unit, so arithmetic on it is
integer arithmetic and its result a *position* (§3.10, "Positions and
casts"), annotated or not; beside a float it is refused as any integer is
(BL3020, `Float64(i)` converts it). A Bool is not a number; convert it explicitly with a
numeric cast: `Int64(b)` / `Float64(b)` is 1 / 0 (1.0 / 0.0, and `(1.0, 0.0)`
for a complex target), element by element over a mask (`Float64(m)`), so
`reduce(Int64(m), (+))` counts a mask's true cells. The logical
operators mirror the rule: `!`, `&&` and `||` take Bools only (`!1` and
`1 && 2` are BL3001, as `if 1 then ..` already was), and over arrays of Bools
they apply cell by cell (`!m` is the mask of the cells `m` leaves out). A generic body is judged
per instance: `function inc(x) = x + 1` refuses `inc(true)` at the call (a
nested generic function or a block lambda used at several types too), and an
instance with no element class (a struct, a tuple, a function) is judged on
its full type. No argument is ever converted through a parameter left open: a
lambda's parameter its body does not decide takes its call's argument type, a
Bool, a String, a struct, a sum-type value or an index value included
(`{ let idl = lambda(x) -> x; idl(true) }` is `true`), so the body's arithmetic
is judged on it; a tuple or a function argument there is refused at the
argument (annotate the parameter). An argument still open at the call (a
kernel's cell) decides the parameter the same way once it is decided a
non-number; a NUMERIC argument decided only later leaves the parameter to its
default width (an open finding of R10: a deferred constraint would give it the
argument's width).

**Derivatives keep the width** (the owner's decision D4, G480). `ad.grad`,
`ad.vjp` and `ad.jvp` -- and their compositions, `ad.jvp(ad.grad(f))`,
`ad.jvp(ad.jvp(f))` -- compute at the width of the differentiated
function's own signature: a Float32 function has Float32 cotangents,
tangents, accumulators, seeds and zero buffers, and returns Float32
derivatives; a Float64 one is unchanged. A signature naming both widths
(`f(x: Float32) -> Float64`) is refused (BL5500 / BL5501): convert at the
call site or inside the body. Inside the body a conversion between widths
differentiates as the conversion back -- the reverse sweep hands
`Float32(Float64(x) * Float64(x))`'s operand the cotangent `Float64(c)` and x
`Float32(...)` (G481), the forward sweep casts the tangent forward -- and a
LOCAL bound at the other width is refused with that reason (keep the
conversion inline). Complex parameters are not differentiable at either
width.

**The derivative of a choice** (decision D2.3 AD). The derivative of an `if` or
a `match` is the derivative of the arm the value was taken from. The condition,
the guards and the patterns are not differentiated, also where they read a
differentiated value. So on the boundary between two arms the derivative is that
of the arm the condition picks there, and a jump between arms contributes
nothing. Only that arm is differentiated: a partial derivative of another arm is
never evaluated (`if x > 0.0 then sqrt(x) else 0.0` has derivative 0 at 0). The
reverse sweep takes the arm the value took. A condition with floating-point
arithmetic in a loop or a recurrence is therefore decided once and stored, not
computed a second time, because a second computation may round differently. A
pattern variable that names a differentiated number, alone or in a tuple written
in place, is that number. The payload of a constructor is not differentiated.
`guard(c, x)` follows the same rule with one exception: its condition is not
stored, and the reverse sweep computes it again. Where the condition does
floating-point arithmetic and its value lies within rounding of the threshold,
the default build may skip x in the value and not in the derivative, or the
reverse; under `where repro` it may not. An `if` has no such exception.

The domain operations follow the same rule: an `ml` op works at the width of
its array operands and returns it -- Float32 weights and features select a
Float32 routine, whose coefficient tables are computed once in the compiler at
Float64 and rounded to Float32 where they are emitted -- and two widths in one
call are BL3020 (G484). The equivariance certificates are exact (rational and
radical arithmetic over the program's coefficients), so they hold or fail the
same way at either width.
**Arithmetic semantics — one contract, every lane.** The compiled program
(g++), the interpreter (`src/Interp/Numerics.fs`), the LLVM lane
(`src/EmitLlvm.fs` + `src/cpp/blade_llvm_shim.c`) and compile-time static
evaluation compute the same value, or fail with the same code (a `let static`
fold refuses at compile time instead) -- with one stated exception: a
default build is FAST, and the floating-point ROUNDING of a compiled program
may differ from the other lanes where the C++ compiler fuses `a * b + c`
(see "Fast by default" below):

| Operation | Result |
|---|---|
| Int `+` `-` `*` | two's complement modulo 2³² / 2⁶⁴ — WRAPS (interpreter: unchecked .NET integers; C++: `-fwrapv`; LLVM: no `nsw`). `x + 1 > x` is `false` at the maximum, and a wrapped sum still carries the true value modulo 2⁶⁴ (`proofs/BladeNumericContract.v`, `int64_observation_exact`) |
| Nat32 `+` `-` `*`, unary `-` | modulo 2³², UNSIGNED: `n - 7` over `n = 5` is 4294967294 |
| Nat64 `+` `-` `*`, unary `-` | modulo 2⁶⁴, UNSIGNED: `n - 7` over `n = 5` is 18446744073709551614 |
| Nat32 / Nat64 `/` `%`, comparisons, `^` | on the unsigned values (`n - 7 > n` above is `true`); a zero divisor PANICS **BL8013**, and so does a negative exponent of an `Int` type |
| Int `/` `%` | truncate toward zero. A zero divisor PANICS **BL8013** (`integer division by zero` / `integer modulo by zero`). `MIN / -1` wraps to `MIN` and `MIN % -1` is `0` (C++ UB, an x86 trap, a .NET exception — defined here) |
| Float `%` (two floats of one width) | C's `fmod`: the remainder of the division truncated toward zero, so it has the sign of the LEFT operand (a zero one too: `-4.0 % 2.0` is `-0.0`), as Int `%` has. EXACT, never rounded, at any size of the quotient -- not `a - trunc(a / b) * b`, which rounds twice. A zero divisor or an infinite left operand gives NaN, with no panic; an infinite divisor gives the left operand. Float32 uses the float operation. An integer beside a float is refused (BL3020), and a complex operand has no remainder (BL3001) |
| Int `^` Int | EXACT, wrapping like `*` (square-and-multiply modulo 2ʷ, `w` the width of the BASE whatever the exponent's is; a literal base has the width of its context, so `Int64(46341 ^ e)` wraps at 32 bits); `0 ^ 0 = 1`; a negative exponent PANICS **BL8013** (`integer power with a negative exponent`) — convert to Float64 first for a real power |
| Real or complex `^` Int | the exponent is NOT converted: the power is the BASE's type, computed by repeated squaring over a 64-bit exponent in one fixed order (libgcc's `__powidf2`, libstdc++'s `pow(complex, int)`: start at `x` for an odd exponent, else 1; each later set bit multiplies in the running square). A negative exponent is the reciprocal of the positive power, `1 / x^|n|` -- no panic (`2.0 ^ -2` is `0.25`; `2.0 ^ -1074` is `1 / ∞ = 0.0`). Float32 / Complex64 evaluate in double / Complex128 and round once. Never libm `pow`, so the value is exact-order IEEE arithmetic every lane (and a compile-time fold) reproduces bit for bit |
| Real `^` Real | `x * x` when the exponent is exactly 2.0, otherwise `pow` in double, Blade's own or the platform libm's by the rule for `exp` below; a Float32 result is rounded once from the double. An integer base beside a floating exponent is refused (BL3020), whether literal or variable; write a float base or convert it explicitly |
| float → int cast (`Int64(floor(x))`) | truncation of a value the target can hold; NaN, ±∞, or anything outside `[-2ʷ⁻¹, 2ʷ⁻¹)` PANICS **BL8014** — never a saturated value or a platform sentinel |
| Int64 → Int32 cast | wraps (two's complement) |
| any integer → Nat32 cast (`Nat32(k)`) | wraps modulo 2³²: `Nat32(k)` with `k` = -1 is 4294967295 (a literal must fit: `Nat32(-1)` is BL3020) |
| any integer → Nat64 cast (`Nat64(k)`, `Nat(k)`) | wraps modulo 2⁶⁴: `Nat64(k)` with `k` = -1 is 2⁶⁴ - 1 |
| Nat32 / Nat64 → signed cast (`Int64(n)`, `Int32(n)`) | wraps: every Nat32 fits Int64, `Int64(n)` of a Nat64 from 2⁶³ up is negative, `Int32(n)` of a value from 2³¹ up wraps |
| float → Nat32 / Nat64 cast (`Nat32(floor(x))`) | truncation of a value in `[0, 2³²)` / `[0, 2⁶⁴)`; NaN, ±∞ and anything outside PANICS **BL8014** |
| `exp` `log` `sin` `cos` and `pow` (a real `^` with a floating exponent), real operands | BLADE'S OWN functions: one sequence of IEEE operations each (`src/cpp/blade_math.h`, `src/BladeMath.fs`), so the same bits in every lane, on every system, at every place in an array, and in a constant the compiler folds. Off from the correctly rounded value by at most 0.65 (`exp`), 0.8 (`log`), 0.85 (`sin`, `cos`) and 0.7 (`pow`) units in the last place, and 0.85 for a subnormal result; these are bounds on measurement, not proofs (below). Exact: `exp(0)`, `log(1)`, `sin(±0)`, `cos(0)`, `x ^ 0.0`, `x ^ 1.0`; `sin` is odd and `cos` even. Under `where repro`, `BLADE_FP_REPRO=1` and `BLADE_MATH=libm`: the PLATFORM libm's value, as the next row. Float32 and integer operands as there |
| the other transcendental intrinsics (`log10 log2 log1p expm1 erf hypot tan sinh cosh tanh asin acos atan atan2`) | the PLATFORM libm's value, computed AT RUN TIME — never folded at compile time, so a literal argument and the same value read from an array agree. A Float32 operand is evaluated by the double function and rounded once to Float32; an integer operand widens to double |
| complex transcendental intrinsics (`exp log sqrt sin cos tan sinh cosh tanh asin acos atan` on a complex operand) and complex `^` | the PLATFORM C library's complex functions (`cexp clog csqrt csin ccos ctan csinh ccosh ctanh casin cacos catan cpow` — libmingwex's on Windows), computed AT RUN TIME under the same barrier, so a constant operand and a run-time one agree bit for bit. Complex `^` a floating or complex exponent (an integer one squares, above) is libstdc++'s algorithm over those functions: complex ^ complex is `cpow`; complex ^ real is `pow(re, y)` for a positive real base, else `polar(exp(y · log(z).re), y · log(z).im)`; real ^ complex is `polar(pow(x, w.re), w.im · log(x))` for `x > 0`, else `cpow`. A Complex64 operand is evaluated by the Complex128 function and each component rounded once to Float32 |
| `round` `trunc` `sign` (real operand) | exact. `round` takes a half to the even neighbour; the result is a float, as for `floor`. `sign` is -1.0 or 1.0, a zero is itself, a NaN is NaN |
| `min` `max` | typed as `+` (integers stay integers, units must agree, no conversion). IEEE 754-2019 `minimum` and `maximum`: a NaN on either side is the answer, and -0.0 is below 0.0 |
| `pi` | the literal `3.141592653589793` by name, typed as that literal at each place; a module that binds or imports `pi` keeps its own |
| `sqrt` `floor` `ceil` `abs` `fma` (real operand) | IEEE correctly rounded (so a compile-time fold is the run-time value); Float32 operands use the float operation |
| Float32 `+` `-` `*` `/` (and every Float32 operation above) | ONE float32 rounding per operation in every lane -- the C++ lane's `float`, the LLVM lane's `f32`, the interpreter's float32, a `let static` fold -- never a double intermediate (`fma` of three Float32s is `fmaf`, one rounding of the exact `a * b + c`) |
| Complex `*` `/` | Complex128: libgcc's `__muldc3` / `__divdc3` (the naive product with Annex-G NaN recovery, Smith's scaled division). Complex64: Blade's OWN float algorithms, each operation one float32 rounding -- `(ac - bd) + (ad + bc)i`, and Smith's division (no NaN recovery); a real divided by a Complex64 is the division of `(s, 0)`, while `+` `-` and a real times a complex are componentwise. (A builtin `(*)` fold over Complex64 cells is emitted as C++'s own `complex<float>` product, the same four products and two sums, which keeps libstdc++'s Annex-G recovery when both parts come out NaN -- the one recorded difference; every `/` goes through Blade's division.) `abs` / `arg` of a Complex64 evaluate over the Complex128 widening (the magnitude rounded once to Float32) |
| integer literals | exact, including array-literal leaves (never routed through a double) |

NaN payloads and signalling state are outside the contract. Every lane prints
every NaN as `nan`; the provider boundary refuses a NaN in both directions
(BL8015); no Blade operation or intrinsic distinguishes a signalling NaN from a
quiet one, and none can construct one. A compiler rewrite may therefore insert
an identity operation on a fold's chain (`-0.0 + x`, `1.0 * x`), which is
bit-exact for every finite, infinite, signed-zero and quiet-NaN value and would
only quiet a signalling NaN.

**The NaN rule** (decision G848). A NaN is not a value a Blade program holds. A
float operation may produce or carry one, but a NaN that would be stored, shown,
or used to decide anything stops the program (BL8018). `inf` is a value: it may be
stored, printed and compared. A complex number counts as a NaN when either part is.
The rule is checked under `BLADE_NAN_POISON=on`, which is OFF by default; without it
a NaN is stored, printed and compared like any number, as every version did before.
The tests are written into the program once, ahead of the optimizer
(`src/NanPoison.fs`), so the interpreter, the C++ lane and the LLVM lane agree on where
they stand. What is not built is in [plan-nan-poison](plans/plan-nan-poison.md)
section 11.

- STORED means: the value of a module-level `let`, its tuple members and struct fields
  included; a cell that `|> compute` fills, at module level or in a function; a cell of
  an uncomputed map where a forcing use runs it (§10.2); an array literal's cell; a
  recursive array's cell; `a(i) = v` and `a(i) += v`; an assignment to a module-level
  `let mut`. SHOWN means an expression on its own line, and a number written as JSON.
- NOT a store: a scalar `let`, a scalar argument and a scalar result inside a function,
  a kernel or a block; a fold's result as such; the operand a map or a fold reads in
  place, written there or named (§10.2: it forces nothing). Such a NaN may be thrown
  away: `let r = x / y`, then `if y == 0.0 then 0.0 else r`, runs.
- So every stored array holds no NaN, and a comparison of its cells never stops.
- DECIDES: `==` `!=` `<` `<=` `>` `>=`, and through them every `if`, guard, `while`,
  struct constraint and mask predicate, when the comparison runs (an untaken arm does
  not); a sort key; the value `contains` looks for. So do the operations whose result
  can lose a NaN: `x ^ y` unless `y` is a literal other than zero (`nan ^ 0.0` and
  `1.0 ^ nan` are 1), `hypot` (`hypot(inf, nan)` is `inf`), and a complex `*`, `/`, `^`
  and complex intrinsic. The operand is tested, whatever the other one is.
- An operation with a code of its own keeps it: a cast to an integer (BL8014), `lgamma`
  and `digamma` (BL8008). A `let static` that is a NaN, or compares one, is BL4002.
- There is no way to accept a NaN, by design: test the operands, or use a mask.

A panic is an ordinary runtime failure (`error[BL8013]: ...`, exit 1) that
names the faulting operator's source position (`  --> file:line`) and the
call stack; nothing in the table is undefined behavior in any lane. The
stack's frames (`  at <name>`, innermost first) say only names the program
wrote: a function its declaration's name; a lambda bound directly by a `let`
that binding's name; any other lambda `lambda in <s>`, where `<s>` is the
nearest enclosing binding or function (`lambda in mk` for a closure `mk`
returns, `lambda in r` for a kernel passed in `let r = ...`), or plain
`lambda` where there is none; an operator section `(/) in <s>`. The
position is a compile-time constant read only on the panic path, so the
guard's hot path is unchanged by it. The
fast paths are kept by construction: a nonzero literal divisor other than
`-1` compiles to a plain `/`, a literal nonnegative exponent to a multiply
chain (`x ^ 2` is one multiply in both the integer and the real case), and
the libm functions are declared `const` under a non-builtin name
(`blade_libm::`, `src/cpp/blade_runtime.hpp`), so a loop-invariant call is
still hoisted — only the fold is gone. A vectorized loop may compute `exp`,
`log`, `log10`, `sin`, `cos`, `sinh`, `cosh`, `tanh`, `atan`, `atan2` and a real `^` several cells at a time, by bodies that give
the scalar function's bits: Blade's own functions by their definition, the
platform's by `src/cpp/blade_vecmath.h` (the program checks this when it
starts, and calls the scalar functions where the platform's libm has other
bits).

**The error of Blade's own functions** is measured by `blade test vector-math`
against libquadmath (113 bits) over 4 million random arguments in each of five
ranges per function, any bit pattern at all among them; the worst cases of 60
million a range are in `docs/features/math-functions.md`. Nothing here depends
on whether the processor has a fused multiply-add: every fused operation is
written out, and a build without the instruction computes it with integers,
to the same bits.

**Which failure a failing statement reports.** The interpreter's reading of a
statement is the REFERENCE: operands left to right; an `if` / `match` arm, the
right operand of `&&` / `||`, a guard's body (a scalar one, or an array whose shape
is static, §10.4) and a scalar choice's right operand only when taken; an uncomputed map evaluated where a forcing use of it
executes (§10.2); the cells of a traversal in ascending order. An evaluation of
a statement is ADMISSIBLE when it respects data and control dependence: an
operation after its operands, and an arm, a short-circuited operand, a guarded
body or a loop step only after the condition that selects it has a value and
selects it. The reference reading is one admissible evaluation; a lane or a
build may take another. Every lane and build keeps: (a) a program that
completes under the reference reading completes, with the same values (a
licensed fold up to its reassociation, below) and the same set of printed
bindings; (b) a program whose statement S fails under the reference reading
fails at S, and no later statement runs; (c) an operand's failure precedes the
operation that consumes it (`a(k / z)`: the division); (d) statements run in
order, and the lets of a block are statements, so a failure in an earlier
statement precedes any in a later one; (e) a serial write is an ordered side
effect against every read and write of its storage, so no value and no write
depends on the lane: call arguments and tuple members that write run left to
right, and so do the fields of a struct literal, in the order they are WRITTEN
(`T { b = f(1), a = f(2) }` runs `f(1)` first, wherever `T` declares `b`; the
fields `..base` fills are read last), and an element assignment `a(i, ..) = v` evaluates the value, then the
target's subscripts in written order, then stores; a compound one,
`a(i, ..) += v`, evaluates the subscripts first, ONCE, then reads the cell, then
evaluates `v`, then stores into the cell it read (of the array `a` named before
any of it ran, if `v` or a subscript assigns the name). What is NOT kept: when S
fails, WHICH of its failures is reported -- code, message, location, frames --
may be the first failure of ANY admissible evaluation of S. That covers the two
operands of an operator, the arguments of a call at any depth, the members of a
tuple, the positions of a multi-index read, an index and the map it indexes
(`d(1 / z)` with `d` failing), an uncomputed map's own evaluation and anything
else S evaluates, two cells of one traversal, and two legs of a join. And no
lane ever reports a failure that no admissible evaluation reaches (from an
untaken arm, a short-circuited operand, a map nothing in S forces, a cell the
reference reading does not run, or a statement after S), completes where the
reference reading fails, fails in another statement, or prints a different set
of bindings on a run that completes. In `let r = a((k : Row)) + 10 / z` with
`k` outside `Row` and `z = 0`, a lane may report the cast (BL8006) or the
division (BL8013); in `let r = (if z > 0 then a((k : Row)) else 0) + 10 / z`
only the division. A refusal whose only reason would be to keep one failure of
a statement ahead of another is not part of the language.

Two sentences for a NaN (BL8018, above). The statement that fails is the one whose
store, or whose decision, would have used the NaN; the operation that made the NaN may
stand in an earlier one. And a licence covers the NaN too: where a build may
reassociate a fold or fuse `a * b + c`, it may meet a NaN that the written order does
not, or miss one that the written order does. `sqrt(x * x - y * y)` with `x == y` is
the root of 0 as written, and can be the root of a tiny negative number when fused.
Where a build computes the cells of two statements that stand next to each other in one
loop, and the second reads the first, a stop for a NaN may name either, or both.

An array name that a whole assignment rebinds (`arr = [7]`) is read where it is
written -- so is a scalar or function-typed `let mut` -- in every position: an
argument, a tuple member, the base of a read or of an element store, a fold
operand. `rd3(arr3, swap3(1), arr3(0))` passes the array from before `swap3`
rebinds it and reads the new one's cell; `arr(swp(1)) = 5` stores into the array
`arr` named before `swp` ran. An element write is not a rebinding: through a
`mut` parameter it reaches the storage an earlier argument named. These shapes
in which no lane can keep that order are refused (BL6002, at lowering, every
lane): an operand whose own statements rebind the array -- a block operand --
beside an EARLIER operand of the same expression that reads it (`rd(arr, { arr =
[7]; 0 })`); a call that rebinds it, held in place behind an earlier operand
that reads it, while a LATER operand holds a computation over it (`rd3(arr3,
swap3(), method_for(arr3) <@> k |> compute)`); a compound assignment whose value
rebinds the struct field holding the array one of whose cells it updates
(`s.v(0) += swp(1)`: the cell read would not be the cell stored; over an array
named by a variable the store goes to the array the statement named); and a fold whose kernel or seed
-- or a kernel of the computation it folds -- may rebind the array it traverses
(`reduce(arr, lambda(a, b) -> a + b + swp(0))`). A call through a
function-valued parameter is judged by what the program passes for it, so a
fold whose callbacks are all pure is a value. Any other operation that traverses
an array name while running a callable -- a map, a sort key, a mask predicate,
a membership test's value -- traverses the array the name held when the
operation began, whatever the callable rebinds (`sort(arr, lambda(v) -> { arr =
[9, 9, 9]; 0 - v })` sorts the old `arr`); one whose callable may both rebind
the name and write its elements is refused (BL6002). The remedies: give the
rebinding its own statement, or read a copy first (`let a0 = arr |> compute`,
then `rd(a0, ...)`).

```blade rejects
type One = Idx<1>
function rd(a: Array<Int64 like One>, k: Int64) -> Int64 = a(0) * 10 + k
let mut arr: Array<Int64 like One> = [3]
let r = rd(arr, { arr = [7]
                  Int64(0) })
// ERROR: BL6002
// ERROR-CONTAINS: `arr` is rebound by a whole assignment
```

**Allocation failure is an environment outcome (rule R0, user decision 2026-11-08; gap G194).** The failure contract (above) is judged over environments in which every form of a program obtains every allocation it requests. An allocation the machine cannot satisfy (`std::bad_alloc`, reported as **BL8005** with no source position) is an outcome of the environment, like a full disk or a killed process, not of the program and its inputs: whether it happens depends on the memory available, the allocator's retained capacity and what else runs, none of which the program states. So an optimizer form may add, remove, resize or reorder allocations relative to the as-written evaluation -- a streamed read may move after an output allocation, a chunk cache may be allocated before the first read, a stored temporary may disappear -- and a BL8005 may then occur, not occur, or occur before a different failure than in the as-written form. Every PROGRAM-determined failure is kept by every form as the contract above keeps it -- in its statement, never lost, never invented: the panics of the table above (BL8013, BL8014), checked reads (BL8006), the provider boundary and provider read failures (BL8015, a short or missing chunk), the private spool's own refusals (BL8016), and every other code a program and its inputs decide. The default routes that already change the allocation trace -- compute elision, the streamed provider sink, the stream mask replay, the halo chunk cache, runtime pool retention -- are consistent with this rule, and it is the rule they rely on. An array whose cell count does not fit 64 bits fits no machine: where its lengths are literals and it is stored by a module binding, a parameter or a result, it is refused (BL4003); elsewhere it ends in BL8005 when it is allocated (gap G736).

**Stack depth is an environment outcome too (the decisions round of 2026-11-30, K23).** A program's own recursion that runs out of stack -- a function that calls itself without end, or deeper than the stack holds -- is **BL8017**: the interpreter raises it as a panic before its own stack runs out (located at the recursive function's declaration, with the call stack), and a compiled program dies with the operating system's stack-overflow status, which it reports itself first (one `error[BL8017]` line naming the innermost function its shadow stack recorded, from a handler installed at start that adds nothing per call) and which `blade run` reports under the same code in every case, adding the place of that function's declaration when the program named one. Like an allocation failure, WHERE it happens depends on the stack the lane runs on, not on the program, so its site is not part of the failure contract; a back end may also turn a recursion into a loop and not fail at all. The compiler has the matching limit for the program's SHAPE: it walks a program by recursion on a 256 MB stack, and a program nested too deeply for that (an expression thousands of levels deep, a long chain of nested blocks, calls or lambdas) is refused with **BL7006** at the innermost span the refusing phase knows, never by a dead process. That limit is the implementation's, not the language's: binding an inner part to a name removes it.

"The platform libm" is a per-platform claim: the interpreter P/Invokes the
same library the compiled program links (ucrtbase on Windows), so the
differential gates are byte-exact on one machine; two operating systems may
legitimately differ in a transcendental's last ulp. The same holds for the
complex functions (`cexp`, `csin`, `cpow` and the rest) on Linux and macOS,
where the interpreter calls the system's own. On Windows the compiled program
takes them from libmingwex, which cannot be called from outside, so the
interpreter ports that library's code (with libgcc's `__muldc3`/`__divdc3`)
over the same P/Invoked real functions. Outside the
contract, documented rather than hidden: CUDA device bodies (device libm,
`thrust::` complex, plain integer `/` and `%`, an unchecked float → int
cast, and a real `^` through the device `pow` -- none of them can raise a
panic on the device; integer `^` stays exact and wrapping there for a
literal nonnegative exponent, and a variable integer exponent is refused in
a device body, since its negative-exponent BL8013 has no device form), a host
compiler without asm labels (MSVC, the nvcc host pass on Windows:
`blade_libm::` forwards to `std::` there, and MSVC has no `-fwrapv`, so
integer overflow in host code it compiles is not guaranteed to wrap -- every
g++ host line, the Linux nvcc host pass included, carries `-fwrapv`), and
`lgamma`/`digamma`, which are Blade's own
series on both sides (BL8008 outside `x > 0`).

**Fast by default; floating-point reproducibility is the opt-in.** The table
fixes WHICH operations a program performs. How a compiled program ROUNDS a
chain of them is fast by default and outside the cross-lane contract: user
builds contract (`-ffp-contract=fast` in the g++ lane, a per-instruction
`contract` flag in the LLVM lane), so `a * b + c` may become one FMA with a
single rounding where the interpreter rounds twice, and a BLAS/LAPACK route
may differ in the last ulp.

*Fold association.* A fold is a left fold in ascending storage order (the
`reduce` rule); that is its meaning, and the interpreter evaluates exactly that
chain. A fold whose source carries a REORDER LICENCE -- a recognised builtin
`+`/`*` body, a declared `comm` on a kernel PROVED ASSOCIATIVE, `where omp` on
the kernel (which requires one of the two, BL4016), and `prodsum` /
reduction-join legs over builtin folds -- is EMITTED in its fastest licensed form by default (since 2026-10-17): an
`omp simd reduction`, a K-lane multi-accumulator sweep, or -- for a DOT-CLASS
fold (`prodsum`, and a `(+)` fold whose body is a product of the level's
rank-1 peels) -- the explicit K-lane VECTOR tree of `blade_fold_lanes.hpp`
(K = 8 independent 32-byte accumulators in a fixed documented association,
each product rounded before its add in every build mode; 2026-10-19,
`BLADE_FOLD_LANES`); and, where `omp` asks and the build opens teams,
per-thread partials that each take the same fast form inside their chunk;
`reassoc nsz` on the accumulator in the LLVM lane. `where omp` therefore implies simd: a build that
opens no team (`BLADE_OMP_THREADS=1`) still vectorizes the licensed fold, and
so does a fold shorter than the length a team pays for (`BLADE_OMP_MIN_LENGTH`,
`--omp-min-length`: a licence says threads are allowed, never that they run). The
result is the serial fold up to reassociation -- deterministic for a fixed
binary (the lane form for a fixed K; the simd form for the vectorizer's
width), not bit-reproducible across compilers or flags. A fold with no licence
is the serial chain in every build. A `comm` licence needs ASSOCIATIVITY too
(ledger G444): f(f(a, b), c) = f(a, f(b, c)) over the integers / reals
(rounding is not a counterexample), proved by the ring normal form or by cases
on the order of a, b and c (a maximum, a minimum); a commutative kernel not
proved associative (`(a + b) / 2.0`) keeps the serial chain in every lane and
build, `blade plan` saying `fold-form ... declined -- serial (associativity not
proved ...)` (`symmetry/261`, `262`). The `comm` claim itself gets its verdict
as any claim's (§4). A licence reorders VALUES, never failures:
a reassociated form applies the kernel to operand pairs the serial chain never
forms, so it is taken only when the fold KERNEL is proved unable to fail (the
compiler's totality analysis, which fails closed: a panic of the table above, a
checked read, or a call or form it cannot prove keeps the chain). A licensed
fold whose kernel may fail keeps the serial chain in every build, and
`blade plan` says why (`fold form: serial (the fold kernel may fail ...)`).
The SEED expression is evaluated exactly once, before the sweep, in every form,
so a failing seed is the same failure of the same statement whatever form the
fold takes. The thread licence may sit on the fold kernel or on the MAP the
fold consumes: `omp(i: 1)` covering the outermost level
of a reorder-licensed fold's nest threads that level (per-thread partials).
The LLVM lane has no thread runtime, so it spends only the reordering half and
reports the threading half with the census line. *Fold placement:* the thread form belongs to a
fold that is the WHOLE value of its own `let`, at top level and in a function body alike: a
function-body `let s = reduce(x, lambda(p, q) where omp -> p + q, s0)` opens the same team as the
top-level spelling, and it fails where the top-level spelling fails (the seed evaluated once,
before the sweep; an empty unseeded fold BL8003; corpus functions/535, `blade test omp-reduce`
`g55_*`). `blade plan` names such a fold by one subject in every outcome: `<function>.<let>`
(`fsum.s`) when its kernel is an anonymous lambda written in the let, else
`<function>.<fold k>`, the k-th scalar fold let of the body in source order -- a spelling no let
name can take, so it never collides with a real `<function>.<let>` (a named kernel carries no let
name through lowering; gap G55). A fold that is an OPERAND of arithmetic, or a kernel's bare return, opens no team
(the census says so) and keeps the single-thread licensed form. `blade plan` names each fold's form
(`fold form: simd-reduction | K-lanes(k) | simd K-lanes(k) dot|self-dot|dot3|sum
| threaded(...) | serial (repro) | serial (<why>)`; a `threaded(Path B chunks,
...)` form names what runs inside each chunk).

Integer arithmetic (exact under any association), the faults (BL8013,
BL8014), the run-time libm and `fma(a, b, c)` (its own node: one rounding in
every lane, under any setting) are unaffected. Reproducibility -- the
interpreter's operation sequence, bit for bit -- is asked for, never assumed:

- per function, `where repro`: the emitted body is compiled without
  contraction, never re-inlined into a contracting caller, and declines
  reordered folds and library routes (features.md, `where repro`). The
  demand belongs to each fold the body PERFORMS, whatever its kernel: a
  `reduce(xs, add)` in the body whose `add` is declared elsewhere (with
  `comm`, even `omp`) keeps the ascending chain there, while `add`'s other
  uses keep their licence (gap G80). The one kernel this cannot reach is a
  function-typed PARAMETER (the kernel is whatever the caller passes): both
  compiled lanes refuse such a fold (BL7004 deferred; BL9002 stored, a
  pre-existing defect), so no reordered form of it exists. It is not
  transitive: a function the body CALLS is repro only if it says so itself;
- per build, `BLADE_FP_REPRO=1` (spelled `BLADE_FP_REASSOC=0` too): every fold
  keeps the serial association, the threaded fold forms included (each prints
  the `[omp] requested but emitted serial` census line); add
  `BLADE_FP_CONTRACT=off` (contraction is its own knob) and BLAS routing off
  (its default without `OPENBLAS_DIR`) for the interpreter's bits;
- in the test gates: the interpreter, oracle and optimizer differentials pin
  `BLADE_FP_REPRO=1 BLADE_FP_CONTRACT=off` for their own compiles, which is
  what makes them byte-exact, while the default suite runs (and pins values
  against, at 1e-9 relative) the fast default; `blade test` clears every
  reorder, contraction and BLAS knob from the ambient environment.

The interpreter and compile-time evaluation never contract and never
reassociate.

**Numeric literals: the spelling is the class, the context the width.** `1`
is an integer and `1.0` a float -- the decimal point is the class, as in F#.
Where nothing fixes its width, a literal takes the SMALLER default: an integer
literal is an Int32 when its value fits Int32 (the test reads a negated
literal's value, so `-2147483648` is an Int32) and an Int64 otherwise (one past
Int64's range that 64 unsigned bits hold is a Nat64; a larger one is refused); a float
literal is a Float32 unless its value lies outside Float32's finite range at
either end -- a magnitude above FLT_MAX, or a nonzero value whose Float32
rounding is zero or subnormal -- and then a Float64 (one that Float64 cannot
hold either fits no width and is refused, below); `complex(re, im)` of two
defaulted float literals is a Complex64. A Float32 literal's value is the
float32 nearest the double nearest the source text (the lexer reads a double,
and every lane and the compile-time evaluator derive from it). A literal
ADAPTS within its class to whatever fixes its width, widening or narrowing: an
operator partner (`x64 * 0.1` multiplies by the double 0.1, `a32 * 1.0` stays
Float32, `i32 + 1` is Int32), a declared type (a `let`, a struct field, a
return, a parameter), a cast target, a generic type variable that a
NON-literal argument fixed (below), the other branch of an `if` / the other
arms of a `match`, the other elements of an array literal, an index position.
The elements of a NESTED array literal are its cells at every depth, in any
order: `[[1, 2], [x, y]]` over Int64 names stores four Int64 cells, and rows of
two fixed widths are refused as `[x32, x64]` is. The tuples of one literal
share their widths component by component, and so do an array literal or a tuple
literal in one arm of an `if` or a `match` and the value in another. An array
literal passed as an argument takes its parameter's, in the components of its
tuples too, and one written as an element of a pack (§8.2) the width the pack's
other arguments fixed.
It adapts only when its VALUE fits the width it is given: an integer literal
past Int32's range where an Int32 is fixed (`g(5000000000)` over `i: Int32`,
`let x: Int32 = 5000000000`), or a float literal that does not round to a
finite, normal Float32 (its round-to-nearest Float32 is an infinity, a
subnormal or zero: `1e40`, `3.4028236e38`, `1e-40`; `3.4028235e38` rounds to
FLT_MAX and fits) where a Float32 or Complex64 is fixed, is refused at
compile time (BL3020, at the literal; at a generic instance, at the call) --
never wrapped, nor rounded to an infinity, a subnormal or zero. A negated
literal is judged whole (`-2147483648` fits Int32, and `-9223372036854775808`
is an Int64), and a literal-only
expression leaf by leaf: `2147483647 + 1` at Int32 has two fitting literals and
wraps by the integer contract, while `5000000000 - 4000000000` at Int32 is
refused for its first leaf. Under a `Nat32` or a `Nat64` the expression's exact VALUE
is judged as well, because two small literals reach a value the type does not have:
`-5`, `0 - 5` and, at Nat32, `4294967295 + 1` are refused (BL3020), beside an operator
partner (`n + (0 - 5)`) too, and `3 - 5 + 4` is 2. A float literal is judged by what its SPELLING
denotes, not by the double the lexer read: `1e400` (whose double is an
infinity) and a nonzero `1e-400` (whose double is 0.0) fit NO width -- not
Float32, and not Float64, whose double would be exactly that infinity or
zero -- so they are refused (BL3020, at the literal) in every context: an
annotation at any width, an unannotated binding, an operator partner, an
array cell, a seed, a default, a field, a `let static`, a generic instance.
A subnormal spelling that Float64 holds (`5e-324`) is a Float64 value (and,
as above, fits no Float32). A CAST is such a context too: a literal under a
cast takes the cast's width and must fit it (owner's ruling, 2026-12-27), so
`Int32(5000000000)`, `Nat32(-1)`, `Float32(1e40)`, `Float32(1e-46)` and
`Float64(1e400)` are refused (BL3020), in a `let static` as well. A cast to
another class converts: `Float32(5000000000)` is 5e9. A wrap or a rounding on
purpose is the cast of a name: with `let big: Int64 = 5000000000`, `Int32(big)`
is 705032704, and with `let d: Float64 = 1e40`, `Float32(d)` is an infinity.
A value computed past the range is not a
literal: `1e308 * 10.0` is an infinity by the arithmetic contract.
An expression made ONLY of literals (literals, unary minus, `+ - * / % ^`, the
math intrinsics, `complex`) adapts as a whole: `let c: Float64 = 1.0 / 3.0`
divides in Float64, and the same expression unannotated is a Float32. A
literal, or such an expression, under a width cast takes the CAST's width --
`Float64(0.1)` is the double nearest 0.1, never the Float32 0.1 widened
(0.100000001490116), and `Float64([0.1, 0.2])` the same for every element; a
same-class cast of a literal is no conversion at all. An ASCRIPTION fixes the
width for good (user ruling 2026-12-22, G567): it is the literal's nearest
context, so `Float64((0.1 : Float32))` converts the Float32 value and is
0.100000001490116, as `Float64(Float32(0.1))` is, while `(0.1 : Float32) + x64`
and `let y: Float64 = (0.1 : Float32)` mix two widths and are refused. The same
holds for every literal cell of an ascribed array literal and for an ascribed
integer static name. A literal never changes
CLASS: an integer literal is never a float. Index-like integers -- extents,
counts, subscripts, range elements and loop coordinates -- are Int64, and a
literal in those positions is an Int64. A NAMED integer is the width its
binding gave it: `let k = 2` is an Int32 variable (the default, beside Float32
and Complex64), so `extents(a) * k` is refused (BL3020, the message names the
binding and offers `let k: Int64 = 2` or `Int64(k)`), while `extents(a) * 2`,
`0..k` and `a(k)` are accepted -- a literal partner adapts, and a range bound
and a subscript take the Int32 as they are. A `let static` value follows the same
rules (a Float32 static folds in Float32, rounding after every operation, so it
agrees bit for bit with the same expression at run time); an INTEGER static
name adapts its width like a literal (an Int32 value widens exactly), a FLOAT
static name does not -- it is a constant of its own width: a value that does
not fit a declared width (an Int64 static past Int32 under `let static n:
Int32`, a Float64 static under a Float32 one, an Int32 struct field) is
refused, BL3020, at the value. A `static function`'s parameters and return have
their declared widths, as at run time: an argument adapts to its parameter by
the same rules (a literal or an integer static when it fits; a Float64 value
never into a Float32) and the body computes at those widths, so `f(2147483647)`
over `i: Int32` with body `i + 1` wraps to -2147483648 in both. (One place an
integer literal still meets a float: an array literal that mixes them, `[1,
2.5]`, is a float array -- a known inconsistency, kept for now.)

**The mixing rule: nothing converts implicitly.** An arithmetic operator
(`+ - * / %`) or a comparison (`== != < <= > >=`) whose operands' elements
(scalars, or array elements: the rule is elementwise) are an integer and a
float or complex is a type error (BL3020), whether either operand is a
literal or a variable: `2.5 + 1`, `x * 2` over a Float64 `x`, `n * 0.5` over
an Int64 `n` and `A * 2` over a Float64 array are all refused at the integer
operand -- write `2.0`, or convert with the type in call position,
`Float64(n)` / `Float64(xs)`. Within one class, two widths (Float32 and
Float64, Int32 and Int64, Nat32 and Nat64, Complex64 and Complex128), and an
unsigned integer beside a signed one, are refused too unless one side is a LITERAL (or made only of literals), which adapts to its partner's width (`a32 * 1.0` is
Float32, `i32 + 1` is Int32: the literal says the class, its partner the
width). A partner whose type is still open there -- a lambda's own parameter, a
kernel's, a cell of a generic array -- gives a float literal the width it gets
later: `method_for(x) <@> lambda(v) -> v * 1.5` over a generic `x: T^1` is a
Float32 map at a Float32 call and a Float64 map at a Float64 one. The same
holds where a float literal must be of ONE type with an open value: an arm of an
`if` or a `match`, a cell of an array literal, the seed of a fold. `function
relu(x: T) = if x > 0.0 then x else 0.0` is Float32 at a Float32 call and
Float64 at a Float64 one, and `reduce(a, (+), 0.0)` over `a: T^1` folds in the
element of each call. A call that makes `T` an integer, a Bool, a String or a
complex number is refused (BL3019), and so is one that makes it an array or a
struct (BL3001): the literal is one real number. A real beside a complex is the exact embedding when the real is the
complex's component width (`w * z` over Float64 and Complex128, Float32 with
Complex64) or a float literal (`2.0 * z`); any other width is refused, and an
integer beside a complex is refused like an integer beside a float. The
exponent of `^` is the one polymorphic position (`x ^ 2` over a Float64 `x`
uses the integer-exponent algorithm). The same rule holds where a value meets
a declared type: an integer -- literal or variable -- is no argument for a
`Float64` parameter and no value for a `Float64`-annotated binding (`let x:
Float64 = 1` is refused; `1.0` is the float spelling), as a float is none for
an integer one (BL3019's cast-site rounding is the only way down). A fixed
non-literal argument must match the parameter without conversion: Float32
into Float64, Int64 into Int32, and real into complex parameters all require
an explicit cast. The one exemption is an Int64 STATICALLY PROVEN to fit Int32:
a `let rec` step ordinal (bounded by its axis's static extent), a `let` alias
of a proven value, or `+` / `-` of one and an integer literal, passes to an
Int32 parameter as it is; any other Int64 argument there is BL3020 at the call
(`Int32(x)` at the call, or declare the parameter Int64). A literal adapts only
within its own class.

A `let static` of an unsigned type holds every value of the type, and arithmetic on
it wraps as at run time: `n - 5` over `let static n: Nat32 = 4` is 4294967295, as an
Int32 static past its maximum wraps. An unsigned static beside an integer static of
another type takes one type with it, there and at run time: a Nat32 one widens to
Nat64, and a signed one takes the unsigned type when its value fits and is refused
(BL3020) when it does not. The `where` clause of a `static
struct` reads its fields as coordinates, signed, also where a field is unsigned: as a
domain, in a compile-time fold and in the check of a value built at run time. One clause
is one predicate (decision G827): with `where a - b <= 1` over `Nat` fields,
`Band { a = 1, b = 2 }` is accepted, because `range<Band>` has that cell. The unsigned
statics and variables that the clause names are read so too, and so is a field bound that
names another field. What the clause names must fit Int64: a static or a declared bound
past it is refused at the declaration (BL3043), and a value past it in a field or variable
without a bound of its own fails the clause (BL8001). A field handed as it is to a function
that takes the field's own type keeps that type; any other argument is an Int64, and
nothing converts by itself: `low(a + b)` with `low(x: Nat)`, and `a <= cap(n)` with an
unsigned `cap`, are refused at the declaration (BL4001); write `Int64(cap(n))`. Fields
declared `Int32` keep their width in the check of a value.

**A module operation works at its operands' width.** A domain module's
operation (`import math`: `matmul`, `solve`, `lu`, `lu_solve`, `lu_solve_t`,
`det`, `inv`, `cholesky`, `qr`, `svd`, `eigh`, `eig`, `unfold`, `mode_product`, `hosvd`; `import spectra`: `fft`, `ifft`, `fft2`, `ifft2`, `power`, `polyspec`; the stdlib's `stats`) computes at the width
of its float operands and returns that width: Float32 operands give a Float32
result computed in float (one float32 rounding per operation, every lane;
LAPACK's single-precision routine where that route is taken), Float64 operands
a Float64 one, and the routine's tolerances and iteration thresholds are that
width's own. An unannotated float literal operand is a Float32 one (its
default); an inline literal argument takes the width of the other operands, as
a literal takes its partner's. Two widths in one call (`m.solve` of a Float32
matrix and a Float64 vector) are refused, BL3020, like any mixing -- nothing
is computed in the other width. Complex follows its component width
(Complex64 with Float32, Complex128 with Float64): `eigh` of a Complex64
Hermitian matrix has Float32 eigenvalues.

**The type-variable cast.** In a generic body a type variable in cast
position converts a scalar to the instance's element type: `T(n)` names the
declaration's variable `T` (a scalar `x: T`, or the element of a caret `row:
T^1`), so `function mean(row: T^1) = reduce(row, (+)) / T(extents(row))`
divides at the row's own width. The conversion is defined for floating-point
instances only -- Float32, Float64, Complex64, Complex128 -- and the
restriction is the cast's: an instance at an integer, Bool or String element
is refused at the call (BL3019, naming the function and the conversion the
caller writes, `mean(Float64(xs))`). An integer LITERAL is the exception (owner's
ruling, 2026-12-27): it is the instance's number at an integer instance too, so
`T(0)` and `T(1)` are the zero and the one of every numeric `T`, and a generic
fold writes its start once. A number computed of integer literals alone is one too
(`T(-1)`, `T(abs(0 - 2))`, `T(7 % 4)`). Of a bare `T` it is one cell, the letter's `T^0` (§5.1): with `function one(x: T) = x + T(1)`,
`one([1.0, 2.0])` adds one to each cell. It must fit the instance's type (`T(-1)` at a Nat32
instance is BL3020); `T(extents(row))` at an integer instance stays BL3019, so
`mean` of an integer row is refused and never an integer division. An integer or a float of another width
converts as the written cast of that type would, into a complex as `(value,
0)`; a complex operand is refused (project it first). Like every cast it
carries its operand's unit, so a count converted at a `Float64<meters>`
instance is a plain number. A lambda in the body whose own signature does not
use the letter converts to the function's variable. `abs(x)` over a generic `x: T` is typed as T's
REAL counterpart -- T itself at a real instance, the component width at a
complex one, an array of T's shape where T is an array -- and so is `abs(r)`
over an unannotated kernel parameter `r`. `real(x)` and `imag(x)` of a value
whose type is still open are typed the same way, and `arg(x)` as T's shape with
Float64 cells and no unit, so `reduce(real(r), (+))` folds an unannotated row
`r`. `conj` of a real value is the value, so `abs(reduce(c *
conj(c), (+)))` spells |c|^2 once for real and complex rows (the stdlib's
`variance`).

**A rand draw takes its context's width.** `import rand`'s draws have no float
operand to read a width from (`uniform`, `normal`), so, like a literal, a draw
takes the width its context fixes: a binding's annotation, a parameter or a
return type -- each names the draw's own type. A cast is NOT a context: it
converts, so `Float32(r.uniform_at(k, s, o, n))` is the Float64 draw rounded to
nearest, exactly as `let d = r.uniform_at(k, s, o, n)` then `Float32(d)` (naming a
sub-expression never changes a value). A family with a
float parameter takes that parameter's width (a parameter named by a Float32
binding); a context at another width is refused (BL3020). With nothing fixing
it a draw is Float64 -- every existing draw is unchanged. The Float32 draw of
an address is DEFINED from the Float64 draw of the same address (the same key,
stream and sample index, the parameters widened exactly): a uniform keeps the
top 24 of its 53 bits (truncation, so it stays in [0, 1)); every other family
is the Float64 draw rounded once to nearest, except that rounding never moves
a draw onto an end it does not take -- a positive draw does not round to 0 (it
takes the smallest positive Float32), a beta draw below 1 does not round to 1
(it takes 1 - 2^-24), a finite draw does not round to an infinity (it takes
the largest finite Float32). A Float64 draw that already IS such an end (a
beta draw whose gamma ratio underflowed to exactly 1.0) stays it.

**`ppl` and `sgs` formers take their data's width.** Every `import ppl`
former computes at ONE width: its data's (a moment, comoment, cumulant,
`mstate` or `dist(A, r)` source array, `loglik`'s and `bayes`'s sample
vector, a chain), a sampler's log-posterior latent (`mh` / `hmc` over
`lp(x: Float32)` run a Float32 chain: proposals, accept draws, step and
accept test at Float32), a tower's (`dist_expect`, `dist_mix`,
`dist_condition`, the approximation bridge read the dist's width), or what the
compiler can read of its scalar parameters (a parameter named by an annotated
binding, a cast, a float-literal binding -- a Float32 variable --, a function's
declared return); with nothing to read, Float64, as before. Its constants,
accumulators, zero blocks, draws and log-density normalizers are that width's;
two widths in one former are refused (BL3020); a parameter whose width the compiler
cannot read (a call result) is converted at a Float64 former, as before, and must
already be Float32 at a Float32 one (a Float64 value there is refused, never
narrowed). A float-literal binding that does not fit Float32 (`1e100`, `1e-50`)
is a Float64 one, as its default is. A Float32
log-likelihood or chain sum is an ordinary Float32 fold under the default
fold policy (no wider accumulator): over a long sample its rounding grows as
any Float32 sum's does. `lgamma` and `digamma` at Float32 are the Float64
series rounded once. `import sgs`'s formers (`grad`, `box_filter`, `stress`)
take the field's width the same way, their generated routine typed at it.
Type variables (single capitals, or numbered ones: `T`, `T1`) are universally quantified within a
signature; the same letter denotes one ELEMENT type, at the rank each spelling
gives it (a bare `T` any rank, `T^0` one cell, `T^k` rank k: §5.1). Any other type name is a
built-in type, a type (or index type, unit or interface) this module declares
above its use, or an imported one; a name that is none of these is refused
where it is written (BL2012), and so is a bare single capital outside a
signature and the body under it. There is no promotion TYPE
in signatures: where two type variables would mix, the caller converts one
with the target type in call position, so the signature names one variable
(arithmetic between two bare variables -- `x + y` over `x: T, y: U` -- makes
them that one variable, §5.1, rather than typing the result as the left one).
Arguments sharing a variable agree EXACTLY: neither order converts a
VARIABLE. A LITERAL argument adapts in WIDTH to the variable a non-literal
argument fixed -- `scale(data, 2.0)` over a Float64 `data` is a Float64
instance whose literal is the double 2.0; literal arguments alone take the
widest of their defaults -- but never in class (`add(2.5, 1)` is refused like
`add(1, 2.5)`), and the same holds for two caret
variables whose ELEMENTS meet through arithmetic (`a + b` over `a: T^1, b:
U^1` refuses an Int64 and a Float64 array at the call). `^` is the exception:
its EXPONENT is polymorphic and never shares the base's variable. `x ^ n` over
`x: T, n: U` is typed `T`, and each call is judged: any integer exponent keeps
the base's type (Float ^ Int is Float by squaring, Int ^ Int is Int, Complex ^
Int is Complex), a floating or complex exponent is accepted where the base
already has its class (Float ^ Float, Complex ^ Float), and an exponent that
would promote the base away -- Int ^ Float, Float32 ^ Float64, Float ^ Complex
-- is refused at the base argument (BL3019), where the caller converts it
(`pw(Float64(k), 0.5)`). A concrete base beside a generic exponent (`2.0 ^ n`)
is judged the same way at the exponent. The caller converts
with the type in call position:

```blade sketch
function add(a: A^0, b: A^0) -> A^0
function scale(s: B^0, v: B^1) -> B^1      // scale(Float64(k), v) for an Int64 k
```

Complex values support literals and `conj(x)`; `conj` is the identity on real
types and distributes elementwise over arrays. They have no order and no
remainder: `<` `<=` `>` `>=` and `%` on them are refused (BL3001), `==` and `!=`
are not.

**Units of measure** are annotations on primitives, not types: `Unit meters`,
`Unit velocity = meters / seconds`, `Float64<velocity>`. Unit arithmetic checks
addition (same unit) and composes under `*`/`/` -- elementwise, outer
(`a [*] b` is meters·seconds), in `prodsum`, and across the elements of an
array literal (one element type, one unit). Two scales of one unit
(`Unit km = 1000 * meter`) meet in a scalar `+`, `-` or comparison: the right
operand is converted into the left one's scale, inside a function or a lambda
too. Where one of them is a parameter that writes no unit, the unit of the result
has to be written as well (the rule for callables, below). `fma(a, b, c)` has the units of `a * b + c`,
and the two parts of `complex(re, im)` share one unit. An annotated `let`
converts its value into the written unit; of an `if`, a `match` or a block, it
converts each value the expression may take. `intersect` and `union` take two
arrays of one element type and one unit, scale included. Through a GENERIC
function the
body's demands are recorded once per declaration and judged at every call:
`function add(x: T^0, y: T^0) = x + y` requires its two arguments to share a
unit (as do comparisons, branch results, and a transcendental's argument
being dimensionless), so `add(meters, seconds)` is BL3006 at the call.
The unit of the RESULT follows the arguments in the same way: with a captured
`h` in meters, `lambda(x) -> x * h` gives meters·seconds for a call at a value in
seconds, and so does a declaration, a lambda bound in a block and one applied
where it stands. A bare argument is a plain number there (`2.0` gives meters),
and a declared return unit is judged at every call. A parameter that meets a
captured unit in `+`, `-` or a branch has the unit of the argument. A bare argument
that meets a quantity in `+`, `-`, a comparison or a branch adopts its unit, as it
does outside a function: `add(2.0, q)` is in meters where `q` is. The same holds
for a lambda a function returns, for one named in a kernel's block and for an
operator passed as `(+)`: what their bodies add to an argument must be in its
magnitude. A kernel is judged at the units of its cells in every
form it holds -- a nested map and its fold, `prodsum`, a tuple member, a struct
field, a `match` arm, an assignment, a call, the kernel of a fold, a sort key or
a mask predicate, a leg of `<&!>` -- and a clash there is BL3006.

A call through a function VALUE has the unit the same call by name has: through
a member of a tuple, an element of an array literal, a choice, a composition, or
a parameter the function was passed for (`ap(sq, q)` over meters is meters²).
The members of a returned tuple have their units in the same way: with `function
two(x) = (x, x * x)`, `two(q)[1]` is in meters², also over the cells of a map and in
an array of such tuples. Two tuples compare member by member, and each pair must
share a unit and a magnitude (BL3006).
Where the call may reach several functions, their results must have one unit
(BL3006), and a function given where an arrow writes its units must have those.
A function that calls itself must return the same unit however often it does,
also where one of its branches is a bare number: `if n <= 0 then 1.0 else x *
pow(x, n - 1)` takes no `x` with a unit. A name the program assigns again may
hold any function it was given: a call through it needs them to agree. In a
function's body, which may run after a later assignment, such a name takes a
quantity only where its parameter's type writes the unit.

A unit's scale is its **magnitude**. `%` is an additive operation like `-`: its
operands share a unit, the right one is converted to the left one's magnitude,
and the remainder is in the left one's unit. Where an enclosing annotation names a
unit, both operands of `+`, `-`, `%` and a comparison are converted to that
magnitude. Everywhere this section names no conversion (array operators,
arguments, returns, the branches of an `if` with no annotation) two values must
share a magnitude already, or the program is refused (BL3006). A `let static`
computes with units as the same `let` does.

`exp`, `sin`, `floor`, `round` and the other intrinsics except `abs`, `sqrt`, `atan2`,
`hypot`, `min`, `max` (the operands share a unit) and `sign` (which drops it),
the exponent of `^`, and its base under an exponent that is not a literal
integer, read a **pure number**. A dimensionless value that carries a magnitude
(`km / meter`, `Unit percent = 1 / 100`, `Unit degree = pi / 180`) is converted
to magnitude 1 first, so `sin` of 90 degrees is 1. A plain number still adopts
the unit beside it: with `p` a percentage, `1.0 - p` is `1` percent minus `p`,
and `d / l > 0.5` compares with 0.5 km per meter. To compute with the pure number
itself, bind it under a unit of magnitude 1: `Unit one = 1`,
`let r: Float64<one> = d / l`.
**Two scales in a callable** (decision G769). A parameter that writes no unit has
the unit and the scale of what each call or map gives it. Where it meets a value
at another scale of its unit in `+`, `-`, `%` or a branch, the scale of the result
is open, and it has to be written: by the callable's return type, or by an
annotation the result flows into -- a `let`, a parameter, a struct's field. The
body converts then; where nothing fixes the scale, the program is refused
(BL3041). One rule for a `function`, for a lambda with a name and for a lambda
written in place. With `d` of 2 km and `h` of 500 meters:

```blade sketch
function f(x) -> Float64<meter> = x + h      // f(d) is 2500 m
function g(x) = x + h
let r: Float64<km> = g(d)                    // 2.5 km
let s = g(d)                                 // BL3041: kilometers or meters?
let v: Array<Float64<meter> like I> = method_for(xs) <@> lambda(x) -> x + h |> compute
```

A value whose scale is open is **refused by default** (BL3041). It is open where two scales
of one unit meet, on either side of the operator, and one of them is written by nobody. A
scale is *written* where the program spells a concrete unit, and in what is made of such
values alone: `mean(xs) + h` over kilometers and meters takes the left scale, as `d + h`
does. A type letter writes none, whatever it is bound to, in a signature or in a body
(`x: T`, `let y: T = ..`, `(e : T)`); `T<km>` does. A unit that was inferred is not written.

An open value is accepted, and its scale fixed, only
- in a place whose unit is spelled: a return type, a binding's annotation, a parameter, a
  struct's field or a variant's payload, an ascription. A tuple is taken member by member;
- in a place that spells a plain number, if the value has no dimension: `let r: Float64 =
  f(d) / d`. (Claude's addition, for the owner's word.) One of another magnitude, `f(d) / h`,
  needs a unit there (`Float64<one>`);
- compared with another quantity. The right side is converted to the left one's scale.
  (Claude's addition, for the owner's word.) A comparison of floats that are equal up to
  rounding can depend on that scale: `0.1 km + 200 m == 0.3 km`;
- in a function of a pure number (`exp(q / w)`), for its sign, and as the key of a sort.
  (Claude's additions, for the owner's word.);
- as what the kernel of a fold gives back over cells whose scale is written: it is one of
  those cells. (Claude's addition, for the owner's word.) In a function over `row: T^1`
  nothing writes it, and the result asks.

It is handed on, still open, by a form that maps one physical quantity to one: to convert
the result is then to convert the operand. These are negation, `abs`, `sqrt`, a constant
power, `*` and `/`, a sum with a quantity, a fold by `+ - min max`, a cast between float
widths. So do the forms that only name or pick a value: `|> compute`, a block's last
expression, the arms of `if` and `match`, a cell, a member, a literal, `compound`, `subset`, a
name, the result of a call and the cells of a map. A parameter that writes no unit is such a
name: `let r: Float64<km> = g2(g(d))` reads the body of `g2` with it open, by this same rule.
A variable that writes no unit keeps its own scale, so `s = s + h` is right and `s = h + s` is
refused; it is open from the store on, whatever it held first, and so is an array one of
whose cells is stored to. Where another name may share the array's storage (`let row =
g(0)`), the store is refused. Only a unit spelled on the variable, the array or the field
accepts the store. A function that is only called in its block may read an open value; one that leaves
the block may not. Where a body cannot be read, or calls itself with an open value, the
argument is refused.

Everything else is refused, a form added to the language later too. Among it is a bare
number other than zero beside an open value: `(x + h) > 3.0`, `x + h + 1.0`, `if c then x + h
else 1.0`. Under a written result as well: name the value first, `{ let y: Float64<meter> = x
+ h; y + 1.0 }`. To make an index of a ratio, write a unit first and take the ratio then:
`{ let y: Float64<meter> = g(d); Int64(floor(y / h)) }`; `floor` of an open value is refused.
A place that writes no unit is refused where the value enters it: a field
`v: Float64`, a cell of an `Array<Float64 like I>`, a seed, `join`, a statement's value.

A body in which the compiler loses track of a parameter's unit is checked again at the units
of each call, so a clash there is BL3006 at the call.

The members of a tuple parameter follow the same rules one by one. With `function
t(p: (T, Int64)) = p[0] + h`, `t((d, 1))` asks for the unit of its result, and a member in
seconds is BL3006. A member that spells its unit fixes its own scale: `(T, Float64<km>)`
writes one for the second. A count beside an open member is a plain number.

A body that is **handed a function** converts nothing that function gives (decision G849).
With `function plus(g, x) = g(x) + h`, `plus(same, d)` is refused (BL3006). The body is one
for every such call, and the units of `g(x)` are each call's. This is less than the rule
above asks: the result of such a call may be written, and it should convert then. Write the
parameter's arrow with units, `g: Float64<km> -> Float64<km>`, and the body converts.

In such a body a value that carries a unit goes only into a form that is followed at each
call. Every other form refuses it, one added to the language later too. Followed are
- a name, a block, `|> compute`, `pure`, the arms of `if` and `match`: the value as it was,
  and the arms in one unit;
- a sum, a comparison, `min`, `max`, `fma`, `complex`, a stored value, an array literal,
  `join`, `stack`, `union`, `intersect`, a choice of two maps (`<|>`, `<|:>`): all in one
  scale, shown at this call;
- a product, a quotient, a constant power, a root, `gram`, `prodsum`: the units multiply;
- a cast, a negation, a sign; a function of a pure number, at magnitude 1 only;
- a tuple, also that of a join of maps, member by member, taken apart by a name, a pattern or a
  callee; a struct's field, a parameter, a written type: in the unit written there, for it would
  only rename another. A number written without a unit drops the unit (`let y: Float64 = g(x)`);
- a call: the callee's body is read at these units, by this same rule;
- the cells of a map, a mask, a sort, a fold, whose kernel is read at them, and a fold's
  gives back the cells' unit. Over `range<I, J>` the kernel's parameters are indices, one for
  each axis, and have no unit. A lambda that cannot be read at its cells is refused;
- a cell read, `subset`, `compound`, `transpose`, `decompact`, `unique`, `guard`: cells as
  they were. `extents` and `rank` read none.
A unit that cannot be said is not known, not absent: it meets no quantity and does not leave
the body.

A **type written without a unit** is to refuse a quantity, and the language is to get an explicit
way to take a unit off (the owner's ruling of 29 December). Built so far is one part of it. Such
a type still drops the unit: `let y: Float64 = d` is 2.0, and so are a result, a field and a
function's parameter written that way. A lambda's parameter does so where the lambda is called at
the top of a module: with `let k = lambda(w: Float64) -> w + 1.0`, `k(d)` is 3.0. Inside a
function or a kernel the unit comes through such a lambda, and a lambda applied in place in a
kernel converts. What is refused (BL3006) is a parameter whose dropped unit would meet a value in
another scale of it, if the call does not convert it: a function's or a lambda's, a tuple's
member, that of a fold's kernel, of a predicate or of a sort key. The sum would have the number
of one scale and the unit of the other. (A call converts for a comparison with a parameter that
writes no type: `pm(w: Float64, z) = w > z` is true for 2 km and 500 meters, and `w + z` is
refused.) A `let`, a result and a field do not ask yet: `y + h` is 502.0 meters. Beside another
dimension the plain number is taken as it is, `7.0` seconds; a function may refuse that too.

In **every other body** too, what a form makes of a value with a unit is not known unless a rule
here says it (gap G1325). A function whose parameters write no unit is then checked at the
units of each call, as if they were written. A kernel or a lambda refuses the form (BL3006).
A join of maps gives a tuple of what each gives, `reduce(p <&!> q, (+))` too, and each member
has its own unit.

Not converted, and refused (BL3006) where two scales meet: a lambda that is one
value (`let mut k`, a name assigned again), a function reached through a
composition or a tuple's member, one applied in part, one a kernel passes on, and a named
lambda in a kernel's block that is also handed a plain number (`a + h * t`).
Nor is a whole array beside a captured quantity (`fa(xs)` with `fa(a) = a + h`): array
operators convert nothing. An integer converts by a whole number only, and the
annotation a call's result flows into does not reach the integers in the body: write
the smaller unit as the function's return type. A tuple a function or a map gives back
is not converted member by member (BL3001); the literal `(f(d), f(d))` is. Nor is a cell of an
array whose parameter writes no type, in a tuple handed to a function that adds its members:
`sm((a(0), c))`.

**Bounded primitives** (`Float64<min=0, max=1>`) carry runtime-checked bounds
and compose with units; the bound is checked wherever the annotation stands
-- a `let` or a `let static`, an expression ascription `e : T`, a parameter (on
entry) and a return of a function, a nested function or a lambda, a struct field
-- including through a type alias (`type Sal = Float64<psu, min=0.0>`). A tuple
annotation `(Sal, Sal)` is checked member by member, and an array's element bound
cell by cell. A name declared with a bound keeps it: a later assignment to the
name, `+=` included, or to a cell of its array, is checked after the store.
**Mutually constrained types** (`type V1 ... and V2 ... where <expr>`) require
joint assignment and assert (not solve) the constraint at runtime.

### 2.5 Array expressions

`ArrayExpr<T, r, σ>` is an unevaluated array transformation. `pure` (implicit)
lifts arrays; `|> compute` materializes with cache-optimal layout; round trip
`pure A |> compute ≡ A`. `method_for` accepts both `Array` and `ArrayExpr`,
materializing the latter before loop construction so iteration always runs
over optimal layout.

### 2.6 Array combinators

Over `ArrayExpr` (results are `ArrayExpr`):

| Combinator | Signature sketch | Semantics | Status |
|-----------|------------------|-----------|--------|
| `zip(A₁..Aₙ)` | → Tuple elements over the operands' ONE shared index space | `zip(A,B)(i..) = Tuple(A(i..), B(i..))`; operands of different ranks -- plain dense, packed symmetric or compound records alike -- share no index space and are refused (BL3027, gaps G99 and G113: pair a row with a cell by iterating the leading axis, `method_for(range<I>) <@> lambda(i) -> A(i) + t(i)`); output symmetry = intersection where all inputs agree; kernel receives one flat parameter per array by default (`lambda(a,b)`), or the whole `n`-tuple as one value if its parameter is written `Tuple<n>` (§2.8). Used as a VALUE, a zip is the waiting map of its tuples, `method_for(zip(A,B)) <@> lambda(x, y) -> (x, y)`: `z \|> compute` stores them, `z(i)` is `(A(i), B(i))`, and it borrows A and B until its last use, a loop over it included (§10.2). The cell of a member `range<I, J>` is the tuple of its coordinates | Implemented |
| `align(A₁..Aₙ, spec)` | → `AlignedExpr` | zip + stencil metadata (dims, offsets, boundary ∈ Shrink/Pad/Periodic/Reflect); kernel receives N separate arguments | **(planned)** |
| `stencil(A, {d: offsets}, boundary)` | sugar | desugars to `align` of `shift`s | **(planned)** — neighbor access today is `halo<I, [offsets]>` (§7.3) |
| `stack(A₁..Aₙ)` | → rank+1, fresh leading symmetry class | `stack(A,B,C)(k)` selects array k | Implemented |
| `transpose(A, p)` | permutation p | hard transpose (data movement on materialize); `transpose(transpose(A,p),q) ≡ transpose(A, q∘p)`; on symmetric arrays with the identity-under-σ permutation it is the identity, on antisymmetric it negates per parity | Implemented |
| `diag(A, (d₁,d₂))` | rank−1 | collapse two dims to their diagonal | **(planned)** |
| `join(A₁..Aₙ, d)` | extents add on axis d | concatenate along d; every other axis agrees; a one-axis range (`0..n`, `range<I>`) is an operand of `join` and `stack` like any rank-1 array, any other range is BL4004 | Implemented |
| `subset(A, d, lo..hi)` | axis d of extent hi − lo | the positions lo ≤ i < hi of axis d, `subset(A,d,lo..hi)(.., i, ..) = A(.., i + lo, ..)`; a copy. d is a literal; 0 ≤ lo < hi ≤ the extent. What folds is judged by the compiler (BL4004; an empty range is BL3039), and a bound or an extent only the run knows is checked then (BL8006): axis d then has a run-time length, and an empty range reads nothing. Every other axis is A's; axis d becomes an unnamed one. Dense axes only ([features/subset-split.md](features/subset-split.md)) | Implemented |
| `let (l, r) = split(A, d, i)` | | exactly `l = subset(A, d, 0..i)`, `r` = the positions from i to the end, whatever the axis's length; written only so (BL4004 elsewhere); a call in i runs once; `join(l, r, d) ≡ A` | Implemented |
| `reverse(A, d)` / `shift(A, d, k, boundary)` | | index reversal (involution) / offset with boundary handling | **(planned)** — the `reverse<I>` virtual array (§7.3) is Implemented |
| `A <\|:> B` | fallback | `A(i)` if allocated else `B(i)`, checked per curry level; A's layout dominates iteration order; symmetric A requires symmetric allocation | Implemented |
| `decompact(A, axis)` | compact → dense | expand a symmetric/antisymmetric compact axis to dense storage; sign-correct for antisymmetric sources; chainable to full dense; error on non-compact axes | Implemented |

### 2.7 Binding forms

| Syntax | Mutable in scope | Passable to `mut` param |
|--------|------------------|-------------------------|
| `let static x = e` | no | no |
| `let x = e` | yes | no |
| `let mut x = e` | yes | yes |

All parameters pass by reference; `mut` on a parameter permits callee mutation.

**Whose storage a value is.** An array is a value: binding or assigning one
gives the new name cells of its own, except where the table says it shares.

| Written | The new name |
|---|---|
| `let w = a`, `w = a`, `let w = a \|> compute` | a copy of `a` |
| `let w = f(a)`, `w = f(a)`, `f` a function or a lambda | its own storage, also when `f` returns its parameter, a view of it, or a module array |
| `let w = if c then a else b`, a `match`, a block | a copy of the array selected |
| an array in a tuple or struct that a function returns | its own storage, two members of one result included |
| `G(0) = b`, a whole row stored | `b`'s cells, copied into the row `G` already has: a view of that row sees them |
| `s.v = f(a)`, a closure keeping `f(a)` | its own storage, for as long as the field or the closure lives |
| `let w = bump(a)`, `bump` returning its `mut` parameter | **shares** `a`: the caller lent it for writing |
| `let w = G(0)`, `let w = s.v`, `let w = t[0]`, and the same assigned (`w = G(0)`, `s.v = a`) | **shares**: a partial index, a field and a projection are views, and a field holds the array stored in it |
| `let t = (a, 1.0)`, `S { v = a }` written in place | **shares**: the tuple or struct holds the array named |

**A struct is a value**, and so is a tuple: `let c = b`, `c = b`, a struct read
from an array's cell, a field or a tuple, returned by a function or selected by an
`if`, is a copy. A field store (`c.k = 7`) changes the struct that name holds and
no other, so `let mut w = p; w.k = 1` is allowed for a parameter `p`. The copy is
of the fields: a field that holds an ARRAY holds the same array in both (the table's
last rows), so `c.v(0) = 7.0` reaches `b.v`, and `c.v = u` does not.

```blade
struct P { k: Int64, j: Int64 }
let mut b = P { k = 1, j = 2 }
let mut c = b
c.k = 7
let bk = b.k
function moved(p: P, d: Int64) -> P = { let mut w = p; w.k = w.k + d; w }
let e = moved(b, 10)
let after = b.k + e.k
// EXPECT: bk = 1
// EXPECT: after = 12
```

`|> compute` on a value that shares (`bump(a) |> compute`, `G(0) |> compute`,
`t.v |> compute`) is a copy, also as the value of a function: `bump` ending in
`x |> compute` returns a copy of the array lent to it. A call's result read in place is the caller's own as
well: in `h() + h()`, or in `h(f(a))` where `h` writes `a`, the operand keeps the
cells it had when it was evaluated. (An UNCOMPUTED map of that result borrows
it like any array: `reduce(method_for(f(a)) <@> k, g)` with a `g` that writes `a`
is refused, §10.2.) A copy nobody can tell from sharing -- no
write that can run while the value is still read reaches it or its source -- is
not made, so a getter called in a loop costs nothing for a write made before the
loop. A REPL or notebook session, where a later cell may write, makes the copy of
a top-level value. NOT COVERED: an array held by a sum value's payload, or by the
structs of an array, is shared with the array the callee put there.

**A struct is a value too.** Every way it gets a second name copies it: `let c = b`,
an assignment, a cell read or stored, a member of a tuple or struct, an
argument, a result, an `if`. So `c.k = 7` leaves `b.k` as it was. A parameter is
read-only, but `let mut w = z` is a copy of it, and `w.x = v` writes the copy. The
copy is of the fields: an array field still names the array stored in it (the
table above), so `w.a(0) = v` writes the array `z.a` names, and is refused
(BL4005) where `z` is a parameter.

```blade
type I = Idx<3>
let mut arr: Array<Float64 like I> = [1.0, 2.0, 3.0]
function whole() = arr
function bump(x: mut Array<Float64 like I>) -> Array<Float64 like I> = { x(1) = 50.0; x }
let mut own = whole()
own(0) = 100.0
let mut lent = bump(arr)
lent(2) = 300.0
// EXPECT: arr = [1.0, 50.0, 300.0]
// EXPECT: own = [100.0, 2.0, 3.0]
```

**Who may write a binding.** "In scope" is the CALLABLE that defines the
binding -- a function body, a lambda or kernel body, or the module's top
level -- ordinary nested blocks included (a `{ ... }` block enters no scope).
There, a `let` of either spelling may be assigned, whole or through an index
or field. A callable that merely CAPTURES a binding -- a nested function, a
lambda, a kernel, or a top-level function naming a module binding -- may write
it only when it was declared `let mut`: the declaration then says the state is
shared. A write to a captured plain `let` is refused (BL4005, "declare it
`let mut`, or return the new value"); a PARALLEL body may not write a captured
binding of either spelling (§5.2). A `let` binding a body makes itself is its
own, whatever outer name it shadows. A PARAMETER is read-only unless declared
`mut` (array parameters only; a lambda declares none), in its own callable and
in every callable that captures it: writing it, directly or through anything
that shares its storage, would change the array the caller passed.

The rule is about STORAGE, not spelling, so it is judged in two places. The
type checker refuses the direct store, whose target's root is the captured
binding or the parameter (`x = ..`, `A(i) = ..`, `p.f = ..`, `g[0](i) = ..`).
A store that REACHES a captured plain `let` or a non-`mut` parameter --
through a local view (`let t = G(0)`; a partial index is a view, not a copy),
a tuple or struct member holding one, a rebinding to one, a callee that hands
back its `mut` parameter, a `mut` parameter the local is lent to, or a lambda
that captures it -- is refused at lowering by the storage-provenance
walk that also guards deferred maps (§10.2), with the same code. The walk
fails closed (a target whose storage cannot be traced is refused) and reads
the NAME BEING WRITTEN by the definitions that may reach the store: a whole `v
= e` of the callable's own local rebinds the name and writes nothing, and
after it `v` holds only `e` on that path (`let t = G(0); t = [0.0, 0.0]; t(0)
= 1.0` writes the fresh array); the arms of an `if` or `match` join (a
rebinding on one arm only keeps what `v` held before), and inside any other
form -- a loop body, an operand -- every rebinding reaches every store.
Every OTHER name the target reaches is judged by everything it ever held: a
tuple holding `v` bound before the rebinding (`let w = (v, 1.0)`) still holds
the old storage. A local that another callable rebinds (a lambda over a
captured `let mut`), or that is rebound inside an expression a type carries (a
range bound), is judged by everything it ever held; a store inside such an
expression is judged like any other. An assignable copy (`let mut c = G`, of a
dense or a compact array) is its own storage. A map or a composition applying
a kernel judges each operand by ITS parameter: only the operands in written
positions are written.
A call through a FUNCTION VALUE is judged against the callables that can
reach it: for a function-valued PARAMETER, the arguments its callable
receives in that position at every direct call (through callers that forward
a parameter of their own); otherwise -- the callable itself used as a value,
a partial application, an argument that is any other function value (a
closure held by a binding, an aggregate element, a call result, a name that
is rebound) -- every callable the program uses as a value. The call may write
the arrays it is handed when one of them writes a parameter; its result is the
caller's own storage, as any call's is.
NOT COVERED (deep review R12, staged; the walk accepts these, for a captured
plain `let` and a non-`mut` parameter alike): a view INSTALLED into a field, a
tuple member or an array cell after the carrier was built (`b.r = G(0); let v
= b.r; v(1) = ..`), a view held by an element of an array literal (`[Box { r =
G(0) }]`), a direct call through a REBOUND function-valued local (`let h =
fresh; h = ident; h(G(0))` is read as `fresh`), and a call through a closure
returned by a call or held in a struct field, whose captured storage is not
followed.

A `let` (either spelling: both are assignable in their scope) whose value is
an existing array holds a private DEEP COPY of it, with the source's storage
class -- an element write through the new name never reaches the source --
in every scope and lane, a kernel body included (gap G46: the C++ lane's
kernel-body let used to alias the source's pool). The rule holds for every
storage class: a dense or compact pool, a compound or keyed array (its cells
copied, its immutable key table shared; G505, G507), and a ragged,
dependent-index or grouped array (its rows copied into a fresh pool, its
immutable row-length tables shared; design-finding note 2). The copy is made
only where a write that runs while the value is read could tell: the
read-only alias plan removes it where neither name is ever written. Two
things share by design: a `mut` parameter handed back (`let w = bump(arr)`
is `arr`) and a partial index bound directly (`let t = G(0)` is a view). A
function may do both: of `if k > 0 then x else (x(k) |> compute)` the first arm
is the caller's array and the second a copy.

### 2.8 Tuples and argument packs

An operand list — a loop former's arguments, a kernel's call-site pack — is
matched against a kernel's parameter list on its **top-level spine**: each
written group or tuple-typed value (alias-invariant by its static type, not
by how many `let`s named it) is one *node*, and nesting **inside** a node is
preserved, not flattened. `f(a, (b, c))` and `f(a, b, c)` are therefore
different packs in general — two nodes vs. three — and become the *same*
program only when the parameter schema licenses it (below); written
parenthesization is otherwise meaningful. Alias depth is unobservable the
same way: given `let P = (A, B); let Q = P`, the pack `K <@> Q` equals
`K <@> (A, B)` — naming a pack does not change what it means.

`Tuple<N>` (`N` an integer literal, `N >= 2`) is the width-only tuple
annotation. It fixes only how many *top-level* slots a value or parameter
occupies — nesting inside the annotated value is not counted, so a
`Tuple<4>` cannot re-count across two nested `Tuple<2>`s (`((a,b),(c,d))` is
two nodes, not four; write the flat spelling `(a,b,c,d)` instead — the one
thing this ruling gives up). It is a PARTIAL type: `N` components of
whatever type the value has, each decided per use the way an unannotated
parameter's type is. A declaration's `Tuple<N>` parameter handed a tuple of
width `N` is, at that call, the declaration checked with the parameter typed
as that tuple (an instance, like the array instance of §4.3), so its
components may be scalars, arrays, nested tuples or a mixture, and two calls
at different component types are two instances: neither decides the other.
**`Tuple<T1, ..., Tk>`** is the same annotation with the component types
*written*: the argument list disambiguates (a lone integer literal is a
width, anything else is a component list of width `k >= 2`; the two may not
be mixed), and it denotes exactly the type the parenthesized
`(T1, ..., Tk)` denotes — one node, not two that agree. Prefer it whenever a
component is anything but a plain scalar, because written components are the
only ones that are actually *checked* (a wrong unit or rank inside a
component, at any depth, is reported at the call as `argument i, component j`,
with the component's spelling, `p[j]`) and the only ones that survive to
codegen. A written component's unit is held to the rule of a plain parameter in
the same place: a unit accepts a bare value and is accepted by one, two units
that disagree are `BL3006`, and a quantity takes only that quantity (`BL3010`).
The parameters of a kernel are held to it too: a map's, a `<$>` stage's, a fold's,
a sort key's and a mask predicate's, written in place or given by name.
A bare comma **constructs** a tuple at any binding site — `let t = b, c` has
type `Tuple<2>` — matching the parenthesized literal `(b, c)` byte-for-byte
from the checker down, and it **destructures** on the pattern side the same
way: `let a, b = t` binds what `let (a, b) = t` binds. The two halves compose
without a disambiguating rule — `let a, b = c, d` destructures the pair built
from `c` and `d` — because the pattern list is bounded by the `:` or `=` that
must follow it and the value list only begins after that `=`. A pattern
matches the value's structure at EVERY depth: it names each top-level
component once, and a nested sub-pattern matches its component's own width —
over `((1, 2), (3, 4))`, `let p, q = ...` binds the two pairs and
`let (a, b), (c, d) = ...` the four leaves, while `let a, b, c, d = ...` is an
error (`BL3004`), as is a sub-pattern whose component is not a tuple of its
width. Each name, at any depth, has exactly the type of the component it
names (`a` above is an Int32). A join is no exception: an infix join chain
`m₁ <&!> m₂ <&!> m₃` (or `<&>`), folded or not, is the FLAT tuple of its legs,
`(σ₁, σ₂, σ₃)` (§10.2), so `let (s, ss, n) = reduce(... <&!> ... <&!> ...,
(+))` matches it by width like any 3-tuple and `let (a, b), c = ...` over it
is `BL3004`. A literal
`(a, b)` written directly as an argument is a tuple value the same way — it
needn't be let-bound first.

**Kernel and function parameter lists are width schemas**, matched
**greedily, left to right**, against the pack's top-level spine, with no
backtracking. At each schema position: an unannotated parameter takes one
plain node; if that node is instead a tuple, it is a hard error (`BL3002`,
"tuple-ness is never inferred") demanding either an annotation or a flat
rewrite. A `Tuple<k>` parameter takes **(1) direct bind** — one tuple node
whose own top-level width is exactly `k` binds as a single value, preserving
whatever is nested inside it; and a schema of plain parameters takes **(2)
splice** — if the schema wants `k` separate plain parameters there and the
pack instead offers one tuple node of width `k`, it unpacks once into its `k`
components (this is `f((a,b)) == f(a,b)` and the `K <@> P` alias case). At the
operand/kernel seam nothing else fills a `Tuple<k>` parameter: `k` plain
operands are never gathered into one (owner ruling 2026-12-19, "keep the
splice, retire the regroup"), so `K2 <@> (A, B, C)` against
`lambda(x, p: Tuple<2>)` is an arity error (`BL3002`) and the grouping is
written, `K2 <@> (A, (B, C))`. A direct call is no different (owner ruling
2026-12-20): `f(p: Tuple<2>)` takes ONE tuple argument, `f((1.0, 2.0))` or
`f(t)`, and `f(1.0, 2.0)` is `BL3002` naming the grouping to write; likewise
`g(x, p: Tuple<2>)` takes `g(1.0, (2.0, 3.0))`, not `g(1.0, 2.0, 3.0)`. A
leftover node or parameter after the scan is
an arity error. Because matching never backtracks, it is fully determined by
what was written, and the reading you don't get is available by writing the
other grouping explicitly — parentheses disambiguate precisely because
structure survives. Components read with `t[k]` projection, chainable into
nested structure (`t[0][1]`; `t.0` does not exist; tuple *patterns* like
`lambda((a, b))` still don't parse). The brackets are not interchangeable:
`[]` projects a tuple's component or a `Poly` pack's element and `()`
subscripts an array (or calls a function), and the wrong one is refused at
the read — an array read with `a[i]` is `BL3035`, a tuple or a pack read with
`t(k)` is `BL3036` (a `T^k` parameter, an array in every instance, is judged
at its declaration). This makes
the pack/tuple distinction **always a written one** — never inferred from a
kernel body — because a kernel's parameters are matched against the pack only
*after* its body has already been type-checked against fresh variables; an
inferred reading would make that matching order-dependent and unsound.

Nested tuples are real data under direct binding — a `Tuple<2>` parameter
facing one 2-wide tuple node receives the whole node, not its splice, so a
fully written nested type such as `((Float64,Float64),(Float64,Float64))`
carries a pair of pairs through to the body and `r[0][1]` chains correctly.
The width-only `Tuple<2>` carries it too: the call is the call of the
declaration's instance at the pair-of-pairs type, so `r[0][1]` reads a known
component, and a tuple of *arrays* passes the same way; writing the
components (`Tuple<Tuple<Float64,Float64>,Tuple<Float64,Float64>>`, the same
type as the parenthesized spelling above) is the way to CHECK them at the
call. Symmetrically, **a direct call never splices**: at
`two(x: Float64, y: Float64)`, one tuple argument (`two(pair)`) is read as
the whole first parameter under currying's existing partial-application
rule, never as two scalars for `x` and `y` — so it lands as an ordinary type
mismatch against `x`'s declared type rather than a splice. The paren-dropping
splice (`f((a,b)) == f(a,b)`) is a property of the operand/kernel seam
(`K <@> P`, loop formers) only; a direct call passes a tuple parameter its
tuple, and plain parameters their plain values.

The same annotation reads one level down inside a loop former: a zip is ONE
operand whose cell is a tuple, so given `zip(B, C)`,
`method_for(zip(B, C)) <@> lambda(p: Tuple<2>) -> ...` binds `p` to the
co-iterated pair per iteration (direct bind), and `lambda(a, b) -> ...` over
the same zip receives the pair spliced; both read the same cells. Any other
schema over a zip would regroup inside the pair and is an arity error
(`BL3002`).

An array whose cells ARE tuples is one plain operand too, and it hands the
kernel one tuple per cell. A tuple type written on the parameter facing it
names that cell's type and changes nothing else: with `ts` an
`Array<(Int64, Float64) like I>`, the parameter of
`method_for(ts) <@> lambda(p: (Int64, Float64)) -> ...` (or `p: Tuple<2>`, or
an alias of the tuple) is the one `lambda(p)` has, so it is ONE parameter for
arity, for `comm` / `anticomm` positions and for symmetry deduction. The
annotation is checked against the cell member by member and nothing converts:
`(Int32, Float64)` over these cells is `BL3001`, a tuple of another width
is `BL3002`, and a member's unit has the verdict of a plain kernel parameter's.
Over an operand whose cell type is a type variable the annotation DECIDES it, as
`lambda(x: Float64)` does (owner's ruling, 2026-12-27): in `function firsts(ts:
T^1) = method_for(ts) <@> lambda(p: (Int64, Float64)) -> p[0]`, `T` is
`(Int64, Float64)` for the whole declaration, and a call with other cells is
BL3001. `p: Tuple<2>` says a pair and not of what: each call decides its members.
Plain operands are still never gathered: `method_for(A, B)` over
arrays of numbers does not fill a `Tuple<2>` parameter.

Two shapes are refused rather than guessed at:

- A `where` clause (`comm`, `omp`, ...) together with a `Tuple<N>` kernel
  parameter is refused (`BL3034`): `comm`/`anticomm` address parameters by
  position and the parallel strategies by name, and realizing a `Tuple<N>`
  parameter as its `k` row parameters renumbers both. Write the parameters
  flat to use a `where` clause. (A tuple parameter that names a tuple CELL has
  no row parameters and is not refused.)
- `zip(...)` cannot appear beside another array in one operand pack —
  `(A, zip(B, C))` is refused (`BL3033`), both loop orientations. Co-iterating
  a zip nested inside an outer loop is a real feature, just not implemented
  yet; hoist the zip to its own `<@>`, or pass its arrays as separate
  operands.

## 3. Index Types

### 3.1 Design principles

1. Bounds are values, not type parameters (runtime shapes, static safety).
2. Index types compose (products, nesting, symmetry combinators).
3. Constraints live in the index type itself, not side metadata.
4. Erasure to simple C++ (dependent structure → runtime bounds, no template
   explosion).
5. Currying is preserved uniformly; partial indexing yields dependent types.

Dimensions (coordinate arrays: latitudes, timestamps) are ordinary 1-D arrays;
index types determine iteration and storage. The association between them is
user convention.

### 3.2 The index-type contract

Every index type of arity r is a curried signature `N → N → ... → N` (r
positions) defining:

- **Domain**: the valid r-tuples;
- **Cardinality**: |domain|;
- **Storage bijection**: valid tuples ↔ offsets [0, cardinality);
- **Enumeration**: iteration in offset order — which is guaranteed to be
  **lexicographic** order on tuples for every index type in this section
  (proved once at the arrow level; proofs.md §Lex).

| Index type | Arity | Domain | Bijection |
|------------|-------|--------|-----------|
| `Idx<N>` | 1 | 0 ≤ i < N | i ↦ i |
| `SymIdx<2,N>` | 2 | i ≤ j < N | triangular |
| `SymIdx<3,N>` | 3 | i ≤ j ≤ k < N | tetrahedral |
| `<Idx<N>, Idx<M>>` | 2 | i < N, j < M | i·M + j |
| `CompoundIdx<mask>` | rank(mask) | mask-true tuples | hash of valid tuples |

Indexing is function application with `()`; `A(i, j, k) ≡ A(i)(j)(k)`; `[]` is
reserved for poly-tuple structural access. A COMPOUND axis indexes FLAT and
full-arity like SymIdx: a rank-k compound consumes k positional subscripts
(`B(lat, lon)`), with trailing regular dims appended. A SPARSE axis is one
slot whose domain is k-tuples, applied with ONE tuple value: `S((lat, lon))`,
wildcards inside the tuple (`S((lat, _))`), short tuples pinning a leading
prefix; a rank-1 sparse takes a bare scalar (1-tuples collapse in the
parser). On a compound, the tuple spelling and every wildcard form are type
errors steering to SparseIdx — partial reads over an irregular valid set are
the hash-based sparse type's regime. (Supersedes the earlier tuple-form
compound convention: with full-arity-only reads, the two-slots ambiguity that
motivated it is gone.)

A COMPACT group over a product frame, `SymIdx<k, <I₁, ..., I_d>>` (the output
of a `comm` group over a d-dimensional array, §8.4), takes either spelling:
k·d **per-dimension** coordinates, one whole d-tuple per position
(`G3(x₁, y₁, x₂, y₂, x₃, y₃)`), each judged against its own factor (class,
literal range, nominal tag; a computed coordinate is guarded
`0 ≤ c < extent(I_j)` at run time, BL8006) and folded to its row-major
compound position before the k positions canonicalize; or k **flat** compound
positions (`G3(p₁, p₂, p₃)`, p = x·|I₂| + y), which name the same cell. Any
other count is refused at type checking, as is a read that leaves records free after
a compact group: a compact read yields the canonical cell's value, not a row
(`decompact` first). The frame is nominative in its factors: the deduced type
displays and parses as `SymIdx<k, <I₁, ..., I_d>>`, and an unrelated
`SymIdx<k, P>` of the same extent does not unify with it.

**Unrestricted products.** `type Grid = <Row, Col>` groups the factors
into one leading key for induction. In arrays and ranges it erases to
consecutive dense factors in declaration order, flattening nested products
from left to right and preserving each factor's
nominal identity and ordinary flat subscripts. A kernel over `range<Grid>`
takes the same arguments as one over `range<Row, Col>`. The grouping
distinguishes an inductive step over a cell of Grid from a step over a
whole row of `Array<T like Row, Col>`.

### 3.3 Base index types

| Type | Signature | Description | Hashable |
|------|-----------|-------------|----------|
| `Idx<n>` | `N` | contiguous 0..n−1 | trivially (extent) |
| `EnumIdx<S>` | `N` | enumerated categories (incl. string domains) | from S |
| `RaggedIdx<lengths>` | `N` | variable inner extent | from lengths |
| `CompoundIdx<mask>` | `N → N → ...` | sparse combinations from a k-dim mask | whole-mask hash |

Float indices are forbidden (not safely hashable); coordinates are data.

**Structural matching (duck typing)**: index types are equal iff extent, tag,
and hash agree — this is what lets two files with the same grid interoperate.

**Named index types** (`type LatIdx = Idx<360>`) add nominal identity and unit
identity (§3.10); anonymous occurrences each get fresh identity. **Tagged
index types** `Idx<n, Tag>` (**(planned)**; named index types give the same
nominal distinction today) distinguish same-extent spaces
(staggered/Arakawa grids).

### 3.4 Symmetric index types

| Type | Constraint | Cardinality | Use |
|------|------------|-------------|-----|
| `SymIdx<r, n>` | i₁ ≤ ... ≤ iᵣ | C(n+r−1, r) | comoments, covariance |
| `AntisymIdx<r, n>` | i₁ < ... < iᵣ | C(n, r) | forms, determinants |
| `HermitianIdx<n>` | A(i,j) = conj(A(j,i)) | n² stored | complex Hermitian |

The `SymIdx` cardinality closed form C(n+r−1, r) is proved (hockey-stick;
proofs.md §Binomial).

- `make_sym` sorts; `component(idx, k)` projects in nondecreasing order.
- `make_antisym` sorts and returns the permutation sign; access through
  non-canonical coordinates applies the sign (`transform`); diagonals are
  implicit zeros (not stored). The zero is a CARRIER CONDITION, not a
  consequence of the sign law: f(a, a) = −f(a, a) forces f(a, a) = 0 only on
  a carrier without 2-torsion, and wrapping Int64 (§2.4) has one
  (−MIN = MIN). So a kernel `where anticomm(...)` that fills an `AntisymIdx`
  output asserts BOTH the sign law and a zero diagonal, and the checker
  refuses (BL4013) a body whose diagonal it can show is not 0 — a nonzero
  value (`(x - y) + MIN`, `if x > y then 1.0 else -1.0`) or a panic
  (`6 / (x - y)`) — §5.2. The one stored-zero exception is a NON-FINITE float
  diagonal (`inf - inf`, `0.0 / 0.0` = NaN): a structurally antisymmetric
  float body has f(a, a) = g(a, a) − g(a, a) = 0 exactly for every finite
  g(a, a), and the stored 0 stands in for the NaN. It is the one place where a
  NaN is replaced by a number, and the NaN rule (§2.4) does not stop there.
- Element writes mirror reads: `A(t) = v` through non-canonical coordinates
  stores `transform(v)` (negated / conjugated on odd parity) at the canonical
  cell, so `A(t)` reads back `v`; a write to an implicit zero (an antisymmetric
  diagonal) has no stored effect — the cell is not a degree of freedom. This is
  the rule that makes the reverse-mode scatter `__g_A(t) += δ` of a compact
  parameter the exact adjoint of the signed read (both lanes; corpus
  `index-types/486`, `ad/041`–`042`).
- `HermitianIdx` stores the full matrix with conjugation semantics
  (`canonical` returns a needs-conj flag); a rectangular variant exists for
  factor storage.
- Currying: `S : SymIdx<3,n>` gives `S(i) : SymIdx<2, n−i>`-like remainders
  and finally `BoundedIdx` (§3.6); the isomorphism
  `SymIdx<2,n> ≅ DepIdx<Idx<n>, λi. BoundedIdx<i,n>>` holds but r > 2 is not
  expressible as nested DepIdx (scope of recursive bounds) — SymIdx is
  primitive.
- Partial reads as implemented: subscripts count COORDINATES (a rank-k group
  takes k). Subscripting only through plain records BEFORE a group
  (`T(r)` of `Idx<m>, SymIdx<2, n>`) leaves every group whole and is a view
  of the same packed storage, an `Array<T like SymIdx<2, n>>` that reads,
  maps, decompacts, folds and passes to functions like a stored one. A count that stops inside a group, or
  completes a group with records after it left unread, has no residual class
  and is refused (BL3026); `decompact(A, d)` first. The `S(i)` remainder above
  is the spec-level reading, not a value today.
- A FOLD OF COMPACT STORAGE FOLDS THE LOGICAL CELLS (decision L11), whether it takes all of the axes or some:
  `reduce(S, op)` is `reduce(decompact(S, 0), op)`. A cell that is not stored is read through its mirror (§8.3): the
  stored one, negated for `AntisymIdx`, conjugated for `HermitianIdx`. So `reduce(S, (+))` over a
  `SymIdx<2, n>` array is the row sums of the full matrix. Two or more axes left of the group keep its symmetry
  where the fold commutes with the mirror: every kernel for `SymIdx`; `(+)` and `(-)` without a start for
  `AntisymIdx`. Any other result is stored dense.

#### Orbit cardinality

An index type determines how many logical coordinates address each stored
cell. This number is independent of the value type. It is distinct from
the extent and from the number of stored cells. For a key $I$ with
multiplicities $m_x$, the laws on independent factors are

| Factor | $w(I)$ |
| --- | --- |
| Plain axis | $1$ |
| Symmetric or Hermitian group of rank $r$ | $r!/\prod_x m_x!$ |
| Antisymmetric group of rank $r$ | $r!$ for distinct coordinates, otherwise $0$ |
| Product | Product of the factor counts |

A strict collision has no stored cell and reads as zero. Counts are
unsigned. Mirroring still determines the sign or conjugation of a read.
If an expression maps zero to a nonzero value, the reduction must include
its value on the missing cells.

`orbit_count(A, i, ...)` returns the count as an `Int64`. The coordinates may
be in any order within each group. `orbit_count_at(A, a, i, ...)` restricts
the first slot to $a$. Its first factor is $w(I)m_a/r$, with all subsequent
factors unchanged. This also works for an ordinary first axis, where the
factor is the indicator of equality. Both forms require a named array, all
logical coordinates, independent static non-enum axes of the kinds above,
and a product of factorial bounds that fits `Int64` (rank at most 20 per
group). Coordinates obey the usual tag and bounds checks. Neither operation
reads a cell of `A`.

A partial fold fixes its surviving prefix. Within a group cut by the fold
only the **remaining** coordinates permute. For example, fixing the first
coordinate of `112` to `1` leaves `12` with weight two. Fixing it to `2`
leaves `11` with weight one. Different groups never exchange positions.
[The reduction planner](features/symmetric-arrays.md#how-blade-represents-counts)
can exploit these laws without changing the array layout.

**Rounding.** For licensed floating-point sums a product consumed directly
by the sum may contract into its accumulator. Multiplicity normally means
repeated addition. Explicit `BLADE_FP_REASSOC=1` also permits converting
a multiplicity to an exactly representable weight and fusing its product
with a sum. This extra rounding permission applies only with contraction
enabled, outside reproducible folds. It covers the class sum and the
fixed-prefix suffix column. See [automatic fused multiply-add](features/symmetric-arrays.md#automatic-fused-multiply-add).

#### Nested and coupled symmetries (planned)

Independent products already allow distinct symmetry laws on separate
factors. The following proposed types would also exchange whole factors.
Examples include `NestedSymIdx<n>` (symmetric pairs of
symmetric pairs; S = n(n+1)/2, cardinality S(S+1)/2; elasticity tensors),
`RiemannIdx<n>` (antisym pairs, symmetric between them; n=4 → 21). Users
compose via `Sym<I,I>`, `Antisym<I,I>`, products; the `unsafe indextype`
escape hatch supplies custom `canonical : indices → Option<canonical>` (None =
implicit zero) and `transform` (value adjustment on non-canonical access).

### 3.5 Compound and sparse index types

**`CompoundIdx<mask>`** — for mutually-dependent sparsity (ocean points, not a
product of valid lats × valid lons). Identity = whole-mask hash (O(1) type
equality); storage is contiguous over mask-true tuples in lex order — the
rectilinear mask makes the valid-tuple table **sorted by construction**, which
is what buys contiguous layout and device-friendly slices; per-element hash
gives O(1) coordinate lookup. Enumeration = exactly the in-bounds mask-true
tuples, each once, in lex order (proofs.md §Compound).

Representation, by rank of the mask (the compiler's choice, reported by
`blade plan` as a `[compound v1]` line; the semantics above do not change):
a **rank-1 mask** over one dense axis is a *compaction* — the valid set is a
sorted list of kept positions, built by a count pass and one branchless fill
(`pos[q] = i; q += keep[i]`), the compact buffer a gather by position; a keyed
read `S(k)` binary-searches the kept positions and a position the mask
rejected is the out-of-key-set read, BL8006. No hash node is built per kept
cell (bench gap G9: that node was ~85% of a filter-and-sum's time). Both
compiled lanes and the interpreter build this; the LLVM lane takes exactly
these compounds (rank 1, no trailing dims) and hands every other to the C++
lane. A **rank-k mask (k ≥ 2)** is indexed by its own bits: the rank of a kept
cell is the number of kept cells before it, a stored count per 64-cell word plus
a popcount. The table of kept tuples is built only when something reads it.
The kept order is the source order in every lane and at every thread count;
compaction is sequential by construction (a parallel prefix would be a
different algorithm).

Two construction routes:

```blade sketch
type OceanIdx = CompoundIdx<ocean_mask>    // static type route
let view = compound(dense, mask)           // runtime builder route (§15, sql.md)
```

**Indexing is flat and full-arity, like SymIdx.** A rank-k compound axis
consumes k positional subscripts — `B(lat, lon)`, with trailing regular dims
appended (`B(lat, lon, t)`; omitting the trailing index yields the contiguous
trailing row, a view as every partial index is, §2.7). With SEVERAL trailing
dims a store takes a subscript for each (`B(lat, lon, t, z)`), and a read may
leave any number of the last ones free: `B(lat, lon)` is then an array over
`t, z`, again a view of the same cells. A symmetric or antisymmetric pair behind
the masked dims stays packed: see below. Reading an absent (mask-false) tuple is a runtime
error; the storage-keyed fallback is `<|:>`. The historical tuple spelling
`B((lat, lon))` and every wildcard/partial form (short prefixes, interior
holes, residual reads) are **type errors steering to SparseIdx** — partial
indexing over an irregular valid set is the hash-based sparse type's regime,
where every wildcard position costs the same gather. The residual currying
table below lives on SparseIdx.

**Packed blocks** (decision G1095). A mask over the plain axes in front of a packed pair keeps the blocks of
the kept cells as they are stored:

```blade
type I = Idx<3>
type J = Idx<2>
let keep: Array<Bool like I> = [true, false, true]
let q: Array<Float64 like I, SymIdx<2, J>> = [[[0.0, 1.0], [2.0]], [[4.0, 5.0], [6.0]], [[8.0, 9.0], [10.0]]]
let B = compound(q, keep)
let z = (B(2, 0, 1), B(2, 1, 0))
// EXPECT: B = [[0.0, 1.0, 2.0], [8.0, 9.0, 10.0]]
// EXPECT: z = (9.0, 9.0)
```

A read takes every coordinate, in either order, with the sign of an `AntisymIdx` pair. A map of one such array,
cell by cell, keeps the blocks packed, and a function may take and return one. Any other use is refused
(BL6002, or the code the same use of a packed array has): `compound(decompact(q, d), keep)` stores the blocks
dense. The pair's length must be known when compiling. A mask over the axes of the pair itself is refused
(BL3007), symmetric or not: `compound(decompact(S, d), decompact(mask, d))`. So is `sparse(values, keys)` over an
array with a packed group (BL3007). With a `let static` mask over an `EnumIdx`, the result is an array over
the kept values and the group, with every operation such an array has.

**A filtered array as an argument** (decision G1053). A parameter of open length (`Float64^1`, `T^1`,
`T`, or no type) takes a compound or a sparse array. The function is checked again at that array's own
type, as for a ragged one (§3.6): a fold or a map walks the kept cells, and a subscript in the body is a
key lookup. The caret counts subscripts, so a mask over two axes is a `T^2`. A result declared as a caret
(`-> Float64^1`, `-> T^1`) may be the filtered array the body makes, or another function's that it hands on;
`T` is then the element the body computes, as under a dense result. A parameter of a written length refuses a
filtered array (BL3001), and so does one letter for a filtered array and a dense one. A named lambda and a
nested function take one as a declared function does. Not built (BL3001): a parameter pack, a call through
a function value and a nested function that calls itself, which have one body for every call.

**The index of a compound is a subset of the mask's axes** (decision G1008). It prints as that:
`Array<Int64 like subset of P>`. Two masks keep two subsets, and neither is the whole axis, so the checker
refuses a compound where the whole axis is declared, or where another mask is named (BL3001), an `if` or a
`match` or `<|>` that chooses between them (BL3001), and a co-iteration of a compound with a dense array over
a named axis (BL3016), which would pair unrelated cells. A dense array over an axis with no name pairs with
the kept cells by position (§3.10): the filtered array stands first, `c * w`, and lengths that differ stop
the program (BL8011). A key the mask dropped stops the program (BL8006).

**Filtered arrays walk together over one index.** `c * w` or a zip of two compounds takes two arrays over one
mask, and of two sparse arrays two over one key list, whatever the number of coordinates in a key. A map of
such an array is over the same index. Two masks or two key lists are refused (BL3016), also when they keep as
many cells: a cell's position says nothing about its key. Where only the run can tell, because a list or a
mask was changed between the two arrays, the keys are compared before the walk (BL8011).

Over one `EnumIdx` axis, a mask that is a `let static` gives an array over the `EnumIdx` of the kept values,
and a dropped value is refused when compiling:

```blade rejects
type P = EnumIdx<["a", "b", "c"]>
let static keep: Array<Bool like P> = [true, false, true]
let w: Array<Int64 like P> = [10, -20, 40]
let C = compound(w, keep)      // Array<Int64 like EnumIdx<["a", "c"]>>
let x = C("b")
// ERROR: BL3007
```

`CompoundIdx<keep>` names that `EnumIdx`, in an array's type and in `range<CompoundIdx<keep>>`; it is its
only spelling, since an `EnumIdx<["a", "c"]>` that the program writes is a type of its own (BL3001). A
kept value reads an array over `P` too, and a computed value of `P` is looked up among the kept ones
(BL8006). A mask that keeps every value gives an array over `P` itself, one that keeps none is refused
(BL3039). A mask over two or more axes keeps a set of tuples and stays a compound index.

A `compound` or `sparse` array is made anywhere an array is (decision D2.5): at the top of the program, in a
function, which may return it, or in the middle of an expression.

```blade
function above(a: Float64^1, limit: Float64) = compound(a, mask(a, lambda(q) -> q > limit))
let kept = above([1.0, 5.0, 3.0], 2.0)
let total = reduce(above([4.0, 1.0], 2.0), (+))
// EXPECT: kept = [5.0, 3.0]
// EXPECT: total = 4.0
```

The result holds its cells and its index, and does not depend on the arrays it was made from. Each `mask(..)`
that a call makes is a mask of its own. The C++ back end refuses one made in a block that stands inside an
expression, such as the body of a lambda kernel or an arm of an `if` (BL7004): make it in a declared function
and call that function there.

**`SparseIdx<keys>`** — explicit enumeration of valid tuples (CG triples,
edge lists). `keys` is a rank-1 array of Nat tuples: a `let static` tuple list
(entries baked at compile time — desync-proof) or a runtime tuple-array
variable (index built at runtime, mirroring the compound mask). A runtime list
may hold the labels of a text `EnumIdx`, `Array<(Nat<P>, Nat<P>) like Idx<n>>`:
the table keeps each label's position, and a text that is none of the labels
stops the program there (BL8006). Rank is
implicit from the tuple arity; there is no rank parameter and no per-axis
extents — lookup hashes the tuple directly. Keys keep their **given order**
(never sorted): iteration visits |keys| entries in key order, and the compact
buffer is laid out in that order. Duplicate keys are a construction error.

**A `static struct` name as an index type** (enumerable constrained domains,
[features/domains.md](features/domains.md)) — `range<R>` and `Array<T like R>` accept the name of
a `static struct R { f₁: Int32<min=a, max=b>, ... } where p₁, p₂, ...` whose
fields are `Int32` or `Nat` with static bounds: the iteration space is the
struct's SOLUTION SET, in lex order of the fields (first field outermost), and
the kernel takes one positional parameter per field. When every conjunct is a
linear inequality on the fields (`i - j <= w`, `abs(i - j) <= w`,
`l3 <= l1 + l2`, `m1 + m2 == m_out`; `<`, `>`, `>=`, `==`, `&&` accepted) the
solutions are enumerated in CLOSED FORM — nested loops whose bounds are affine
in the earlier fields, difference constraints Fourier–Motzkin-projected so no
prefix is dead — exactly the solutions are visited and the box is never scanned
nor capped. Otherwise the solutions are enumerated once at compile time by the
counting layer (`idx_card`'s certified routes, box ≤ 100,000 cells) and baked
as a key table, with a BL4010 advisory; a non-linear domain over the cap is
refused (BL4020). Either way the slot is SparseIdx-shaped: the output is a
sparse array over the solution set (full-key reads `R((i, j))`, flat folds in
lex order), a domain slot is the whole iteration space (`range<R, J>` is
refused).

An EMPTY domain is refused at its declaration, BL3040 (gap G537, ruled
2026-12-20): a `static struct` whose field bounds and conjuncts admit no cell
of its box is an error whether or not it is iterated or counted. The proof is
a contradiction between linear conjuncts and bounds, found without counting, or
the counting layer over a box within the cap; a struct neither decides is not judged:
one over a larger box whose linear conjuncts have a solution in fractions only may pass. A
conjunct over one field that no value of that field's declared bounds
satisfies (`x: Int64<min=0, max=2>` with `where x < 0`: the type already
bounds `x`, and the two cannot both hold) is reported at that conjunct with
the field and its declared range; otherwise the message says the constraints
together admit no cell. A conjunct that only NARROWS a field (`where x < 2` on
the same field) is legal.

```blade rejects
static struct Empty { x: Int64<min=0, max=2> } where x < 0
// ERROR: BL3040
```

An unbounded field spelled `p: Nat<Pass>` in a static struct inherits
the box [0, extent(Pass)) from a named plain static index. The closed-form
domain retains that factor's tag when supplying a kernel or inductive
coordinate. A tuple key must respect those tags, written out or held by a name;
one of untagged integers cannot, and draws a warning (§3.10). Membership
additionally requires the joint predicate. In a linear inequality with a nonunit
coefficient on the last field, an upper bound rounds down and a lower
bound rounds up, including for negative numerators.

What is closed-form TODAY, consumer by consumer (bench gap G4; corpus
`domains/`): a closed-form domain is never lowered to a key table to be
ITERATED. A fold written over its map — `reduce(method_for(range<R>) <@> k,
op[, init])`, at top level or inside a function body (a body-local map that
only its fold reads is spliced into the fold and never built) — streams the
affine nest with a scalar accumulator in lex order, in every lane (C++: the
`r` nested `for`s, with a licensed fold kernel spent as `omp simd reduction`
on the innermost field; LLVM: the same nest with compare-and-select bounds;
the interpreter walks the same plan). A map that is MATERIALIZED (`|>
compute`) is filled by the same nest — the cell counter is the storage offset
— and keeps a sparse key view of the same lex order for keyed reads (C++: the
`sparse_index_t`; LLVM: a per-prefix table of the outer fields, one entry per
row, never per cell). Any number of fields is supported (every level gets its
own affine interval; an unprojected general bound costs an empty inner loop
at a dead prefix). A TABLE-enumerated domain has no nest: a fold written over
its map is refused at codegen (BL7004, naming the linear spellings that
stream), the LLVM lane refuses its range by name, and `|> compute` then
`reduce` is the working spelling. `blade plan` reports each consumer as a
`[domain-enum v1]` line (the bounds in the struct's field names, the cell
count, and whether the consumer streams or fills). Fields may be `Int32`
(Int32) with `let static` bounds and half-widths: a static integer in a
conjunct is typed as the literal it folds to, a CHECKED conversion — a value
outside Int32 refuses the declaration (BL4001) with the fix, `Int64<...>`
fields.

Diagonal order of a licensed band fold (bench gaps G33/G31). The lex order
above is the order of the SOLUTION SET; a fold may visit it in another order
only where its kernel licenses reordering. A two-field domain whose inner field
is held to the outer from both sides with unit slope — `abs(i - j) <= w`,
`abs(j - i) <= w`, `lo <= i - j <= hi`, any pair of difference conjuncts, which
project to `j in [max(b, i - hi), min(B, i - lo)]` — is a BAND: its cells are
the union of the diagonals k = i - j, each a contiguous run of i. A fold over
its map whose kernel is the builtin `+` or `*` (the reorder licence of
§2.4), outside `BLADE_FP_REPRO=1` and `where repro`, walks it k-outermost with
i inner and contiguous (j = i - k): the same cells, each cell's arithmetic
spelled and evaluated exactly as the source writes it, only the summation order
moved — the expert's `do k = -w, w; do i`. A kernel term that depends on the
cell only through i - j is then invariant in the inner run and the back end
computes it once per diagonal; the emitter never tabulates it. Every other fold
over the domain (an unlicensed or `where repro` kernel, a repro build, a fused
join of several folds, a non-unit slope such as `abs(2 * i - j) <= c`, a map
kernel that subscripts a matrix — a diagonal would stride it by a row — and a
map kernel that may assign a capture or emit output, whose cells' side effects
are ordered: the licence covers the combine, not the map) keeps
the lex nest, and the interpreter keeps the lex walk for every fold, as it does
for every licensed fold. `blade plan`'s `[domain-enum v1]` line ends with the
fold's order and its reason (`order: diagonal (k = i - j outer, ...)` or
`order: lexicographic (<why>)`); both compiled lanes read the same decision.
`BLADE_DOMAIN_DIAGONAL=0` keeps the lex nest, for A/B. With `where omp` on the
fold kernel, in a build that emits teams, the C++ lane runs the walk on ONE
team: the outermost enumerated variable (k, or the first field of a lex nest,
whose bounds are constants) is cut into contiguous per-thread blocks — each
innermost run is cut instead when the team outnumbers the outer trips — and
the per-thread partials combine in thread order, so for a given team size the
value is a fixed function of the data. `BLADE_OMP_THREADS=1`,
`BLADE_FP_REPRO=1` and a map kernel with side effects keep the serial pass
with an `[omp] requested but emitted serial` census line; the LLVM lane has no
thread-level form.

Tuple indexing with wildcards: a full key is an O(1) hash lookup (a missing
key is a runtime error); a wildcard/short-prefix partial returns the matching
entries **by gather** — with no sorted table there is no contiguous-window
family, so every partial (prefix or scattered alike) is one pass over the
entry list in key order. Residuals follow the compound currying table: one
free axis → dense `Idx`, ≥ 2 → a **residual SparseIdx** (the residual of a
key set is a key set). Construction routes: `range<SparseIdx<keys>>`
(iterate the key set) and `sparse(values, keys)` (bundle rank-1 values, in
key order — no scatter). Prefer `CompoundIdx` when validity derives from a
mask over a rectilinear grid: its lex-sorted table is what buys contiguous
prefix windows and device-friendly layout.

### 3.6 Bounded and dependent index types

`BoundedIdx<l, u>` (l ≤ v < u; `Idx<n> ≡ BoundedIdx<0, n>`) is not user-declared;
it arises from currying symmetric indices — `S(i) : Array<... BoundedIdx<i, n>>`.
The dependence erases to runtime bounds in C++.

`DepIdx<I, f>` generalizes: inner index type depends on the outer index value;
extent = Σᵢ |f(i)|; iteration yields (i, j : f(i)); the storage bijection is
the general left-justified one (proofs.md §DMWF). Instances:

```blade sketch
type RaggedIdx = DepIdx<Idx<n>, lambda(i) -> Idx<lengths(i)>>   // ragged
type TriIdx<n> = DepIdx<Idx<n>, lambda(i) -> Idx<n - i>>        // triangular
type IrrepsIdx<spec> = DepIdx<...>                              // ML blocks
```

(`DepIdx` is the semantic model, not a surface type: the instances are
written with their own names, and ragged arrays come from literals and
`group_by`. An array may be declared over a written `DepIdx`; `range<DepIdx<..>>`,
an iteration without an array, is refused (BL4003): a constrained domain, §3.5,
gives the same pairs.) `RaggedIdx` exists in closed form (lengths visible) and opaque form (lengths
abstract at function boundaries); both support reduce/extents/indexing, and
ragged literals construct them directly. Handed to a generic parameter of its
rank (`r: T^2`, `r: T`, an unannotated one) a ragged array keeps its rows: the
call is that of the declaration checked at the array's own type, and what that
body cannot do over such rows (`extents(r)`) is refused as in the written one.

### 3.7 Index transforms

`subset(A, dim, lo..hi)` (new extent + hash) is §2.6's. The others are
**(planned)**: none is built; `rename` has no surface spelling yet,
and `align` shares the §2.6 status. `flip(A, dim)` (reverses ordering, changes hash), `rename(A, old -> new)` (tag
change), `align(A, B, dim)` (join
on common indices). All explicit; no implicit conversions; mismatches are type
errors.

### 3.8 Files as type providers

```blade sketch
import netcdf as nc
let era5 = nc.load("era5.nc")        // metadata read at COMPILE time
let t2m = era5.vars.t2m |> nc.read   // era5.index.lat : Idx<721>, ...; t2m typed from the file
```

Compile-time metadata inspection instantiates index types (`era5.index.<dim>`)
and typed variables (`era5.vars.<name>`); runtime reads values. Valid because
file *structure* is quasi-static and structure (not values) determines types.
In NetCDF, Zarr and Icechunk a signed integer variable is an `Int64` at every
stored width, and an unsigned one a `Nat32` (8, 16 and 32 bits) or a `Nat64`
(64 bits); a fill value or valid range of an unsigned variable is compared
unsigned. NetCDF, Zarr, CSV and Icechunk providers are implemented (`blade test
netcdf|zarr|csv|icechunk`); HDF5 is planned. (The earlier spelling
`type ERA5 = NetCDFProvider<"era5.nc">` is gone.)

A read is a value boundary too: **a missing value never crosses it disguised
as a number.** A cell the store marks missing -- NaN or ±Inf in a floating
variable; for NetCDF also `_FillValue`, `missing_value`, a cell outside the
valid range, the default fill of a never-written floating cell -- makes every
default read refuse (BL8015) in every lane; a finite Zarr/Icechunk
`fill_value` is a value. The opt-in is the masked read,
`era5.vars.t2m |> nc.read_present`: the present cells as a compound array
(§4.5), built as `compound(raw, mask(raw, present))` over one raw read that
the program never sees, and `nc.present` is that mask
([features/sql.md §2a](features/sql.md)). A compile-time fold of such a variable
(`let static ... |> read`) refuses too, at compile time, under BL4002 (the code of
every `let static` fold failure) with the same sentence.

### 3.9 Symmetry lives in the index type

`Array<Float64 like SymIdx<2, 1000>>` — not a dense array plus an annotation.
The index type fixes storage (triangular), iteration (triangular), and access
(canonicalizing): `cov(3, 1)` and `cov(1, 3)` are the same location. The
symmetry system (§11) *infers* symmetric index types for outputs from kernel
commutativity and array identity.

A **literal** for such an array is written in the storage's own shape: one
bracket level per dimension of the group, each row starting where its parent
left off. A rank-`r` group over extent `n` has an outer level of `n` rows, and
a row seeded at coordinate `p` holds `n - p` cells (`n - p - 1` for the strict
antisymmetric group, whose diagonal is not stored).

```blade
let A: Array<Int64 like SymIdx<2, 3>>    = [[1, 2, 3], [4, 5], [6]]  // 6 cells
let K: Array<Int64 like AntisymIdx<2, 3>> = [[1, 2], [3], []]        // 3 cells
```

`A(1, 0)` is `A(0, 1)` is `2`; `K(1, 0)` is `-K(0, 1)`; `K(1, 1)` is `0`. The
flat pool is deliberately NOT a second spelling — the nesting is what says
which cell is which — and neither is the rectangular nest, which names cells
(`(1, 3)` above) the axis does not have. A HermitianIdx literal takes the
inclusive triangle with a real leading cell per row: the diagonal is read
unconjugated, so `A(i,i) = conj(A(i,i))` forces it real.

**The triangular shape is symmetric by default.** An unannotated nest whose
rows are `n, n-1, ..., 1` infers `SymIdx<2, n>` — that profile IS the class's
storage, so the literal that spells a symmetric matrix out reads back as one
(`R(1, 0)` folds to `(0, 1)`). The shape is genuinely shared with ragged data,
and this rule hands it to the compact class, so ragged data of exactly this
profile takes its annotation: `Array<T like Idx<n>, RaggedIdx<lens>>`. Any
other row profile — equal lengths, or lengths that don't step down by one to a
final 1 — is untouched and still infers rectangular or inline-ragged. Rows of
unequal lengths are stored in a literal of two levels only: a deeper nest with
unequal rows that is no triangle is refused (BL3033).

**A ragged literal's shape is the literal's.** `RaggedIdx<lens>` over a literal
does not size anything: the row lengths and offsets are built from the nesting
itself, and the annotation's `lens` is checked against them rather than read.
So a `lens` that disagrees is refused (BL4018), as is one the compiler cannot
hold — a lens computed at run time can be neither honoured nor compared, and
sizing a ragged array from one is not yet a thing the language does. When the
lengths are meant to come from the data, write the nest with no annotation at
all and let it infer.

The rule is matched at any rank — `[[[1,2,3],[4,5],[6]], [[7,8],[9]], [[10]]]`
is `SymIdx<3, 3>` — but it is INCLUSIVE only: the strict profile
(`n-1, ..., 1, 0`) is `AntisymIdx`'s storage, and antisymmetry is a claim about
SIGNS, which no shape on its own justifies inferring.

Printing agrees with the literal. Every RANK-2 array — compact, ragged or
dense — prints its rows bracketed, so `A` above echoes as it was written;
rank 1 is already one level of brackets and ranks ≥ 3 stay flat. The REPL
additionally shows only the first five entries per level and elides the rest
as `...`; that cap is the echo's alone, and `blade run` prints every cell.
A tuple or a struct prints spelled like its literal too -- `t = (1, 2.0)`,
`p = P { a = 1.0, b = 2.0 }` -- and so does each element of an array of
them, whatever its rank and store (dense, compact, ragged, grouped, compound),
at top level or inside a tuple or a struct:

```blade
let ts = [(1, 2.5), (3, 4.5)]
let nest = [[(1, true)], [(2, false)]]
let both = (ts, "end")
// EXPECT: ts = [(1, 2.5), (3, 4.5)]
```

prints `nest = [[(1, true)], [(2, false)]]` and `both = ([(1, 2.5), (3, 4.5)], end)`.
(A string inside one prints raw, as a string binding does.) What has no literal
to be spelled like prints nothing, alone or as an array's element: a function,
unit, a sparse array and, in the test form below, a sum-type value; `--print`
refuses a selected binding of such a type by name (BL7004). A compact, ragged
or compound array INSIDE a tuple or a struct prints the placeholder
`<rank-2 array>`.

Printing also agrees with the literal's TYPE. As in source, the decimal point
is what tells a float from an integer: a `Float64`/`Float32` value, and each
component of a `Complex128`/`Complex64`, prints with one — `2.0`, `-0.0`,
`[2.0, 3.0]`, `(1.0,-2.0)` — while an `Int64` prints bare, so `[2, 3]` is only
ever an integer array. Otherwise a value prints with the significant digits
its width carries: a `Float64` (and each `Complex128` component) with 15
(DBL_DIG, C's `%.15g`), a `Float32` (and each `Complex64` component) with 6
(FLT_DIG, `%.6g`) -- so `0.1` stored as a Float32 prints `0.1`, not its
widened double `0.100000001490116`, and a Float32 switches to the exponent
form at 1e6 (`1.23457e+06`) where a Float64 does at 1e15. Digits are rounded
from the exact binary value, ties to even (`123456.5` as a Float32 prints
`123456.0`). The exponent forms (`1e+20`, `1e-07`) read back as float literals
already and print unmarked, as do `nan`, `inf` and `-inf`. Every lane prints
the same bytes (the compiled program, the interpreter, the LLVM back end, and
the REPL/notebook echo, which shows the program's own output); under the
`BLADE_PRINT_BITS` test instrument each float also carries its raw IEEE bits,
16 hex digits for a Float64 and 8 for a Float32.

**Two print forms.** Everything above is the TEST form: the spelling every
`// EXPECT:` pin, doc fence, differential gate and harness reads, and what
`blade test`, the REPL, notebooks and the editor print. The human-facing verbs
(`blade run`, `compile`, `emit`, `plan`) default to the DISPLAY form instead
(`--print-form test|display`, `BLADE_PRINT_FORM`; the default lives in one
place, `Blade.PrintForm.cliDefault`). It differs in four ways and nowhere else
(the labels, the rank regime and the selection are the test form's):

- a float prints at its SHORTEST decimal that reads back to the same bits at
  its own width -- a Float64 `1/3` is `0.3333333333333333`, `0.1 + 0.2` is
  `0.30000000000000004`, a Float32 `1/3` is `0.33333334` -- laid out fixed for a
  decimal exponent in [-4, 17) and as `d.ddde±dd` otherwise (`1e+20`, `1e-05`),
  always visibly a float (`1.0`, `100.0`, `-0.0`); a complex value prints its
  parts so; `BLADE_PRINT_BITS` appends nothing;
- a unit-carrying value is followed by one space and its unit, an array's once
  after its closing bracket (`dist = 10.0 meters`, `lens = [1.0, 2.5] meters`):
  a quantity's own name, else the unit checker's spelling of the dims
  (`meters / seconds`); a dimensionless value prints none;
- a bare top-level expression prints its value with no `__exprN = ` label;
- a sum-type value prints its constructor and its payload (`Circle(1.5)`,
  `Empty`), and a tuple or struct holding one prints like its literal
  (`Tagged { name = 7, shape = Square(2.0) }`) -- in the test form such a
  binding prints nothing.

All three lanes print the display form identically (one shortest-digit C
text, `blade_shortest.h`, in both compiled lanes; the interpreter's twin,
`CppFormat.displayDigits`, follows that search step for step -- the shortest
digit count whose correctly rounded decimal, or its neighbour, reads back --
and is deliberately not .NET's `"R"`, which answers 17 digits at some powers
of two where 16 read back; `blade test print-form`).

### 3.10 Index values and nominal typing

Iteration emits values tagged with their source index type as a **unit**:
`method_for(range<LatIdx>) <@> lambda(i) -> ...` gives `i : Nat<LatIdx>`.

- Array indexing requires unit match: `A : Array<T, LatIdx>` accepts
  `Nat<LatIdx>`, rejects `Nat<LonIdx>` even at equal extent. Lambda captures
  and named-function kernels are checked the same way once their parameters
  meet the iteration (a function `g(i) = A(i)` whose unannotated `i` is used
  only as a subscript into `LatIdx` IS a `Nat<LatIdx>` parameter).

**The subscript judgment.** Every subscript `A(e)` into a slot of index type
`I` is judged by three rules, eagerly and again once inference is complete:

1. *Class.* `e` is an integer or an index value. `Float32`, `Float64`, `Bool`, `Complex64`, `Complex128`
   and `String` subscripts are refused (BL4003); an otherwise unconstrained
   variable in subscript position defaults to `Int64`, not `Float64`.
   A subscript of an `EnumIdx` axis is of its values' type instead: text into an
   axis of text labels, an integer into one of integers, and any other is refused
   (BL4003; below). Sparse keys follow the axis of each coordinate, and halo window
   offsets stand down.
2. *Nominal.* An index value of a DIFFERENT index type is refused (BL4003 at
   a subscript, BL3001 at a call).
3. *Range.* A literal position — a subscript `3` / `-1`, a cast `(3 : I)`,
   or a literal argument to a `Nat<I>` parameter — is checked at compile time
   against the static extent (BL4003); a negative literal subscript is
   refused on every plain slot. An irreps axis (`IrrepsIdx`, `PgIrrepsIdx`) and a
   `sequence` / `replicate` axis are dense coordinates too: every rule of this
   section holds there as on an anonymous plain slot. A literal SUBSCRIPT into a plain slot with no
   static extent -- a `T^k` or `Idx<n>` parameter, a pack element, a set
   operation's result -- is checked at run time against the array's own
   extent instead (BL8006), named slot or anonymous alike. A literal index-typed VALUE -- a `Nat<I>`
   `let`, a cell of an index-typed foreign-key column -- is range-checked the
   same way, with one exception: `-1`, group_by's "excluded" key. An
   `EnumIdx` literal must be one of the type's written values (labels),
   BL4003; a negative written value the type lists, `-1` included, is that
   member (below).

**Positions and casts.** An index value is an integer (an `Int64`) that
carries its index type as a unit. Arithmetic on it -- `+ - * / % ^`,
negation, `abs`, with an integer literal, an integer variable or another
index value, elementwise over an array of index values (`range<I> + 1`, a
key column) and in a fold (`reduce(range<I>, (+))`) -- is integer
arithmetic, and yields a *position*: never a PROVEN index value (`i + 1` is
not proved to lie in `I`). A position has its LEFT operand's type: `i + 1`,
`(k * 8) / 4`, `-i`, `abs(i - 2)` and `i - j` are positions of `i`'s (or
`k`'s) index type, `1 - i` and `n + i` (`n: Int64`) plain integers. A position is
SIGNED, so `i - 1` at the first index is -1: that is what neighbours and earlier
steps are written with. The unsigned integers are `Nat32` and `Nat64`, the bare `Nat`
(§2.4), whose arithmetic wraps at zero: they are not index values, they meet one only
through a conversion (`Int64(n)`, `Nat64(i)`; BL3020), and as a subscript they are
checked like any other integer. A `Nat<_>` parameter takes them and reads them as an
`Int64`. An index value has 64 bits, `Nat<I>` or `Nat64<I>`, unless the program writes
`Nat32<I>`: a position in 32 bits, as signed, for tables of positions that should be
small. A loop, a range (over a `static struct` with such fields too) and a cast
`(n : I)` give 64 bits. Over an integer `EnumIdx` the keys must fit 32 bits. The two widths mix as `Int32`
and `Int64` do, not without a conversion (BL3020, BL3001): `(Int32(j) : Nat32<I>)`. An
axis of more than 2³¹ positions has no `Nat32<I>` (BL4003). The
verdict and the value are the same whether the operand's type is written
(`lambda(i: Nat<I>) -> i + 1`, `(1 : I) + 1`, `let p: Nat<I> = 2`, a
`Nat<I>` function parameter) or inferred (`lambda(i) -> i + 1` over
`range<I>`) (G289). An integer annotation drops the index type as an
annotation drops a unit -- `let p: Int64 = i + 1`, `-> Int64 = i` -- and
the value is then a plain integer (an integer enters `I` only through the
cast below; a value of an integer `EnumIdx` gives its written value, and an
array of them under an integer element type is refused: write `Int64(xs)`).
Comparisons (`i < j`, `i == j`) are Bools. Beside a
float, a Bool or another non-integer the index value is refused exactly as
an integer is (BL3020 for a float; `Float64(i)` is the conversion). A
position keeps its type for the nominal rule: into a slot of that same type
it is checked at run time (BL8006), and into a slot of a DIFFERENT named
index type it is refused (BL4003) exactly as the bare index is -- two named
tags that disagree are a type error, whether or not arithmetic intervened.
`lambda(k) -> a((k * 8) / 4)` over `range<Half>`, with `a` over `Src`, is
refused; the conversion is spelled, `a(((k * 8) / 4 : Src))`. A plain
integer position (`1 - i`) into a named slot is checked and draws the
untagged-integer advice (a BL4003 warning). An `EnumIdx` value computes on
its KEY (below).
`(e : I)` is the one door from integers into `I`: a literal is range-checked
at compile time, a computed integer is a CHECKED conversion (run-time guard
`0 <= e < extent(I)`, BL8006; it needs `I`'s static extent). A plain integer
passed to a `Nat<I>` parameter goes through the same door. The cast
constrains its RESULT, never its operand: an unannotated kernel parameter
keeps the type its feed gives it, so `lambda(k) -> s((k : State))` over
`range<Idx<91>>` or `0..91` converts `k`, and `(W1 + k : State)` converts a
position, whatever index type its operand carried. A bare index value of a
DIFFERENT named index type is not an integer and the cast refuses it too
(BL4003, nominal); a deliberate re-tagging says so,
`(Int64(j) : I)`, and is checked like any other integer.

**What is guaranteed.** A read or write of a slot whose index type is NAMED
is bounds-safe (and so is one whose slot is anonymous, below): its subscript is either PROVEN or CHECKED at run time
(BL8006, in both lanes; against the static extent, or the array's own
`extents` when the extent is only known at run time). Proven is a closed
list that trusts no type: a compile-time-checked literal, a bare variable of
exactly that index type that is not bound to an unproven value (an iteration
index -- a lambda parameter a `range<I>` / `0..n` operand feeds -- a named
function's parameter, whose callers pass through the same checks, or a
`let` of a proven value), an emitted cast or guard, and a halo window read.
Proof belongs to a BINDER the closed list gives it to; every other binder is unproven by default (G475): a `match` arm binds a proven value only when it binds a proven variable whole (`match i with | k -> u(k)`), and a pattern binder over a computed scrutinee (`match i + 1 with | k -> ..`, a tuple, struct or variant leaf, a guard reading one) holds a position. Any other lambda parameter of an index type (a kernel over a key column, a
`mask` predicate, a `sort` key, a `>>@` stage) receives data, as does each
leaf of a destructured `let`.
Everything else -- a position, a plain `Int64`, a `Nat<_>` wildcard, a
branch, a call, an element read out of an index-typed array (foreign-key
DATA, including a kernel parameter the loop feeds from such an array) -- is
checked. Spelling proves nothing: the compiler mints its own names under the
prefix `__`, but a name so spelled that the program WRITES -- an array, a
binding, a kernel or `mut` parameter, a function -- is the author's and is
judged by every rule of this section, of §2.7 and of a call like any other
name (G409), and an axis of an index type so named (`type __L = Idx<3>`) is
an anonymous slot. **`EnumIdx` subscripts are WRITTEN VALUES.** An `EnumIdx` type `R`
and an array over it are two tables chained: R maps a HIDDEN ORDINAL (0, 1, 2,
... in declaration order) to a WRITTEN VALUE (`100`, `200`, `300` in
`EnumIdx<[100, 200, 300]>`), and an `Array<T like R>` maps a written value to
a cell. (The words "key" and "position" elsewhere in this section are the
written value and the hidden ordinal.) Every value of type `R` is one of R's
written values -- an integer one too: `range<R>` iterates 100, 200, 300, and
a cell of an `Array<R like ...>` holds a written value. A literal of type `R`
names a written value, a negative one included (`EnumIdx<[-1, 0, 1]>`:
`let k: Nat<R> = -1` and a `-1` cell are the member `-1`). An integer written
value is represented as its hidden ORDINAL, so a value of type `R` subscripts
an array over `R` directly, proven and unguarded, and the written value is
produced where the value is observed: printing (in every storage: dense,
compound, grouped, ragged, a tuple member or struct field), arithmetic (`r + 1`
is a written value plus one, a plain `Int64`), comparison, a numeric cast, an
integer parameter, a subscript into an axis of another type. EVERY observation
produces the written value, however the value arrives: negation; a fold of an
arithmetic section and `prodsum` over an array of R values
(`reduce(codes, (+))` adds the written values); a literal match pattern (it
names a written value, as a literal of type `R` does); a lambda value or a
named function used as the kernel of a map over R values (it meets written
values); a numeric parameter slot, at the top of an argument or as a component
of a tuple argument. A parameter annotated as an integer that names no index
type (`n: Int64`, `n: Nat<_>`) is such a slot in a kernel too, whatever hands
it the value -- a range, an array of R values, a `zip`, a `>>@` stage, a mask
predicate, a sort key: `method_for(range<R>) <@> lambda(n: Int64) -> n * 2`
doubles the written values. A parameter declared an ARRAY of such integers
(`Array<Int64 like ..>`, `Array<Nat<_> like ..>`) is handed the array's written
values, `Int64(xs)`; the call is refused, BL4003, for a `mut` parameter, a
callee with a `comm` / `anticomm` clause, or an array that is not dense. A
`Nat<_>` value is therefore a plain integer: where it subscripts an axis over R
or is named R (a `let` or an assignment of that type, a `Nat<R>` parameter) it
is a written value, looked up (BL8006 if it is none of R's), and where it is
named any other index type it is checked like an `Int64`: a `Nat<_>` parameter
is never proven. Beside a value of R in one place (two branches of an `if`, two
cells of a literal) it is refused, BL4003, and so are the two pairings that
have no single value to observe: a fold kernel whose elements are declared
such integers, over values of R (BL3001 for one declared `Int64`), and a
function that takes or answers such an integer where one over R is expected,
or the reverse.
The written value of a String label is TEXT, so a use
that wants a number refuses the label, as it refuses any String: a numeric
cast (`Int64(p)`, `Float64(range<P>)`) is BL3019; an integer parameter or
annotation, a comparison with a number, a negation and `prodsum` are BL3001;
a subscript into an unnamed axis, or an axis of another type, is BL4003. The
position behind the label is never the answer: compare the label with text,
subscript an array over its type by it, or iterate a plain `Idx<n>` where a
position is wanted. A GENERIC callee whose body observes its parameter's
values -- arithmetic, a comparison, a cast, an intrinsic, a fold, prodsum, a
sort key -- is handed a SCALAR of R as its written value, `Int64(r)`; handed an
ARRAY of R values, the call is the call of the callee's ARRAY INSTANCE (§4.3):
the declaration checked again with that parameter typed as the argument's
array type. Each observation in the body then produces the written value where
it stands, and a value that only travels keeps its type: with
`function pick(v) = if reduce(v, (+)) > 5 then v else v`, `pick(xs)` returns
the array of R, written values intact, exactly as the annotated
`pick_t(v: Array<R like Idx<4>>)` does, so `group_keys` groups it in R's
declared order and an `Array<R like ..>` annotation accepts it; a body that
computes on the values returns what it computes (`twice(v) = v + v` is an
`Int64` array). No copy is made, so a `mut` parameter writes the caller's
array and a `comm` clause reads the arguments' own identity. (A callee with no
array instance -- a lambda value, a static function -- is handed the array's
written values, `Int64(xs)`, and refuses a `mut` parameter or a `comm` /
`anticomm` clause, BL4003, since the copy would change what it sees; a GROUPED
array is never a parameter, and an observing call of one is refused, BL4003.)
Where the written value cannot be produced the value is refused, BL4003,
naming the spelling that states it (`Int64(c)`): a computation on a value
whose R type arrived only after the
computing body was typed (an unannotated lambda bound in a block), a fold whose
LAMBDA kernel computes on the values of R (unseeded, its accumulator starts as
a value of R; seeded with an integer, the accumulator and the elements
disagree, BL3001 -- fold the written values, `reduce(Int64(xs), ..)`, or use
the section), a literal pattern that is none of R's written values, a
whole-array observation of R values in a storage it is not built over
(prodsum or negation over any but a dense array, in the caller or in an array
instance's body; an intrinsic over a sparse or ragged one; a section fold over
a sparse one -- a compound, ragged or grouped section fold folds the stored
written values, `reduce(Int64(xs), ..)`), and -- the backstop -- any use of a
value of R inside a body specialized at R (a generic callee handed, e.g., a
tuple or struct holding a value of R) other than travel: binding, passing,
returning, a member or component, an `if` branch, a loop operand, a selection,
a subscript of an axis of R itself, and `==` / `!=` against a value of the
same R (hidden ordinals and written values are in bijection, so equal
ordinals are equal written values). A literal of type `R` must be one of its
written values (BL4003). A plain integer subscripting an axis over an integer
`EnumIdx`, or a string one over text labels, is a written value looked up among
R's at run time, one that is none of them stopping with BL8006. A compound or
sparse array over such an axis is read and written by written values too, on
every coordinate that is over an `EnumIdx`: `B(100)` for a mask over R, `B("b")`
for one over an `EnumIdx` of text, `S((100, 200))` for keys declared
`(Nat<R>, Nat<R>)`, what a partial read leaves free included;
`range<CompoundIdx<m>>` and `range<SparseIdx<keys>>` hand the kernel values of R.
(A key list may hold text where its type names the `EnumIdx`; a `let static` list names
none, so text in one is refused, BL3007.) The checks
are what the BL4003 untagged-integer advice points at: iterating with `range<I>` (or `halo<I, ...>` for neighbors)
removes them. The guarantee follows a named array into a generic parameter:
an array parameter whose UNNAMED axis (`m: T^1`, `Float64^1`, an anonymous
`Idx<n>`) the body reads at a computed position -- or hands to a parameter
that does -- is checked again for each call passing a NAMED axis there, as
an ARRAY INSTANCE (§4.3) with the parameter typed as the argument, so the
read is judged, proven or guarded against the name; a parameter pack's
element (`P[0](k)`) is checked against its own extent for every caller.

**A subscript is a label in every spelling.** Over an axis of an integer `EnumIdx` a subscript names a
written value, whoever writes it: `w(0)`, `x(i)` with `i: Int64`, and a literal in a generic body,
`function first(x: T^1) -> T^0 = x(0)`. Over `R = EnumIdx<[2, 0, 1]>` and `w = [10, 20, 40]`, `w(0)`,
`first(w)` and `x(i)` at `i = 0` are all 20; over an axis with no labels `first` reads the first cell.
The call of `first` with `w` is the call of its instance, so a literal that is no label of the instance's
axis is refused (BL4003), and a computed one stops the program (BL8006). A lambda is one body: an unnamed
axis of its parameter counts labels when every use hands it an array over the same `EnumIdx`, and a
lambda that subscripts an axis which is labels at one use and positions at another is refused (BL4003):
write it as a `function`. A parameter pack whose elements the body subscripts, and a `static function` that
subscripts a parameter, take no array over an `EnumIdx` (BL4003).

**A subscript is of the labels' type.** All values of an `EnumIdx` are of one type, integer literals or
text literals, written out in its list: `EnumIdx<[1, "a"]>` and `EnumIdx<[1, 2.5]>` are refused where the
type is declared (BL3007; BL4003 for a list written in an array's type). A subscript of an axis over it
is of that type, or a value of the type itself. Over `P = EnumIdx<["a", "b"]>`, `w("a")` and `w(p)` with
`p` from `range<P>` read a cell; `w(0)` and `w(k)` with `k: Int64` are refused (BL4003), and so are text
and floats into an axis of integer labels. The position behind a label is never a subscript. The rule is
one for a read and a write, for dense, packed, compound and sparse arrays, and for a generic body, which
the call judges: `first(w)` is refused over `P`, and so is `pick(w, 0)` with `pick(x: T^1, i: S) = x(i)`.

**A key is made of coordinates of other axes.** Each coordinate of a compound array belongs to the axis
of the mask it was made from, and each coordinate of a sparse key to the index type its key list
declares (`Array<(Nat<R>, Nat<R>) like Idx<3>>`). The rules of this section hold for each: a coordinate
over an `EnumIdx` axis is a written value, looked up (a literal that is none of them BL4003, a computed
one BL8006); a value of another named index type is refused (BL4003); a value of an `EnumIdx` into an axis
of plain integers is its written value. `range<CompoundIdx<m>>` and `range<SparseIdx<keys>>` hand their
kernel values of those axes, and a partial key leaves the axes it does not name. A key the table does not
hold stops the program (BL8006), a coordinate outside the mask's axis included. A key is checked as a
whole, so a single untagged integer in it draws no advice. Two or more computed untagged integers for
different named axes draw one warning (BL4003): a swapped key may be another key of the table, and only
tags tell, as in `t(((a : Pass), (b : Position)))`, whose swap is refused.

**Anonymous slots.** The guarantee holds for a slot with NO named index type
too (an array literal `let v = [1.0, 2.0, 3.0]`, an `Array<T like Idx<3>>`, a
`T^1` parameter, an anonymous range, a view `a(i)` of any of them): a
computed subscript into it is PROVEN or CHECKED at run time (BL8006,
`index out of bounds: a position outside the array`, in every lane), against
its static extent or, when that is only known at run time, the array's own
`extents` (read off the variable a view starts from; an array expression
with no variable -- a call result, an `if` of arrays -- is evaluated once and
read through that value). An anonymous slot has no nominal tag, so its
proven list is shorter: a literal INSIDE the slot's static extent (a literal
outside it is refused at compile time where rule 3 sees the extent, as for an
array literal's `Idx<3>`, and is otherwise checked at run time, BL8006: after
`let a = 0..2`, `a(5)` fails when it runs), a lambda
parameter a range feeds whose static bounds lie inside the slot's static
extent (`method_for(0..3) <@> lambda(i) -> v(i)`, `range<Idx<3>>`), and a
proven value of a NAMED index type whose static extent fits; an
anonymous-tagged value is never proof, a symbolic extent never matches, and
everything else is checked -- with the three leftovers gap row G208 records (a write
through a variable-less array expression of runtime extent, a runtime-extent plain slot
beside a compact or sparse slot, and the anonymous ascription `(5 : Idx<3>)` itself,
whose READS are checked but not the ascription). A subscript whose type a call decides
(`x(i)` with `i: S`, a cell of an `ix: S^1`, a bare `Nat`, what an open function answers in
`x(c(0))`) is checked where it is written, as the integer every subscript is; over an `EnumIdx`
axis it is a written value. Where the call decides more than an integer -- an index of a named axis,
a label, a Bool, a float -- the subscript is judged at that call, as it would be written there: an
index of the array's axis is proven and not checked again, one of another axis is refused (BL4003), a
text over an axis of text labels is looked up (BL8006 when it is none of them), and anything else is
refused (BL4003, rule 1). Each coordinate of a COMPACT group is proven or
checked against the group's extent, static or the one the array carries, and each coordinate of a
wreath class (`OrbIdx`) against its base axis's, labels included. A plain slot beside a structured one (a compact
group read by its flat coordinates, a compound or sparse tuple key) is judged
the same way against its static extent. The axis of a PER-GROUP RESULT --
`let s = method_for(gv) <@> lambda(r) -> reduce(r, (+)) |> compute` over a
`group_by`, a partial fold of the grouped value, `extents(gk)` -- is an anonymous
slot too, counted by position: 0 .. the number of groups - 1. A value of an
`EnumIdx` type, integer or text, does not index it (BL4003): the value is a key,
as it is in `gv(p)`, and the axis has no keys. State the key type,
`let s: Array<Float64 like R> = ...`, and `s(p)` reads p's group; a position is a
plain integer. A coordinate inside a RAGGED or dependent row is checked against
that row's own length (BL8006), however the row is reached: a name, a call's
result, an `if` or a `match` of rows, a window's cell. An element assignment there is refused
(BL4003) when its check would have to evaluate the target twice -- the array is a
call's result, or a called coordinate stands beside one that a call decides or may
change: bind the coordinate first -- and so is a read of a row an expression
computes in place, `(u(1) * 2.0)(j)`: compute with the cell, `u(1, j) * 2.0`. Compact, compound, sparse and ragged
slots keep their own disciplines (a compact group's LITERAL coordinates are range-checked at
compile time, each against the group's extent, and so are a wreath class's); compiler-synthesized buffers and indices (`let rec`
prefixes, which read zero past the prefix by design, reduce desugars, AD
sweeps) own their walks. (The rank-2 offset arithmetic behind the proven
case is verified against a failure model; proofs.md §Safety.)

This is the index-level mirror of physical units (§2.4): same mechanism, same
error class.

## 4. Array Types

### 4.1 Three levels

| Level | Form | Known | Use |
|-------|------|-------|-----|
| Fully abstract | `T^r(σ)` | rank, symmetry class | arity-polymorphic signatures, typing rules |
| Index-typed | `T^(I₁, I₂, ...)` | index structure | kernel bodies, combinators |
| Fully concrete | `Array<V like I₁, ...>` | value type, indices, extents | data declarations |

`T^r ≡ T^r(1, 2, ..., r)` (dense).

**What `^` builds is decided by its left-hand side.** A TYPE gives an array
type; a UNIT gives a unit power (`Unit area = meters^2`, `Float64<meters^2>`,
`seconds^-1`); a VALUE -- a literal or a static, including inside an extent
such as `Idx<N^2>` -- gives an arithmetic power. Among types, a single
capital that names no declared type is a type VARIABLE (`T^1`, any element);
a type that IS declared or built in fixes the element instead (§13.2's
Array-Intro with T a base type): `Float64^1` is a dense rank-1 array of
`Float64`, any extent, `Speed^1` (after `type Speed = Float64<mps>`) one of
`Speed`, a declared struct's name the same, and `Float64^0` is `Float64`.
The rank must be an integer literal, and a head that is itself an array type
(`type Row = Array<...>`, then `Row^1`) is refused rather than nested (both
BL1004). The concrete caret is DENSE only, like `Float64<day>^2`: there is no
abstract-level symmetry spelling, so a compact argument (`SymIdx`,
`AntisymIdx`, ...) is refused at the call (BL3001) rather than densified --
declare the parameter with the concrete type (`Array<Float64 like SymIdx<2, 3>>`)
to accept one. `T^2` refuses it too: a generic body has one instance per element
type, compiled for dense storage (an instance per symmetry class is not built).
Transitions: symmetry inference (§11) takes
abstract → index-typed; value instantiation takes index-typed → concrete.
Lowering table for inferred σ:

| Abstract σ | Concrete index types |
|------------|----------------------|
| (1, 1) | `SymIdx<2, n>` |
| (1, 2) | `Idx<n>, Idx<m>` |
| (1, 1, 1) | `SymIdx<3, n>` |
| (1, 1, 2, 2) | `SymIdx<2, n>, SymIdx<2, m>` |

Extents are values: the type system tracks structure; extents flow at the
value level.

### 4.2 Type identity

```blade sketch
Array<T like I₁, I₂, ..., Iₙ> ≡ Array<Array<T like I₁, ..., Iₙ₋₁> like Iₙ>
```

Currying is projection; rank is nesting depth; storage is flattened nesting.
Symmetric indices are NOT nested-equivalent:
`Array<T like SymIdx<2,n>> ≢ Array<Array<T like Idx<n>> like Idx<n>>` —
currying them yields dependent `BoundedIdx` remainders.

### 4.3 Arrays are functions

`A : Array<T like I₁, ..., Iₙ>` is semantically `I₁ → ... → Iₙ → T`. Any
expression producing a valid index is a valid index (literals, arithmetic,
function results, conditionals). Indexing and function application intermix
freely because they are the same thing:

```blade sketch
let models: Array<(Params → TimeSeries) like LatIdx, LonIdx>
models(lat, lon)(params)(t) : Float64
```

**A subscript by an array of positions is the read lifted over it** (decision
L2). A range is a rank-1 array, so `v(1..3)` is the array of `v(i)` over the
range, what `method_for(1..3) <@> lambda(i) -> v(i) |> compute` stores, and
`v(ix)` gathers the cells an array `ix` names. Several such subscripts make one
axis each, in order: `M(1..3, 0..2)` is a block of M, and `M(ix, iy)` pairs
every position of `ix` with every one of `iy`. Axes after the last subscript
stay whole. The result is a COPY, also of one row; `let t = G(0)`, one index,
stays a view (§2.7). So a store into one (`v(1..3) = w`) is refused (BL4005).
The positions are checked as any subscript's are: known bounds against a known
length by the compiler (BL4004), the rest when the program runs (BL8006); plain
integers from `ix` into a named axis are BL4003, as with `v(i)`.

```blade
let v = [1.0, 2.0, 3.0, 4.0]
let m = [[1, 2, 3], [4, 5, 6]]
let middle = v(1..3)
let picked = v([3, 0])
let corner = m(0..2, 1..3)
// EXPECT: middle = [2.0, 3.0]
// EXPECT: picked = [4.0, 1.0]
// EXPECT: corner = [[2, 3], [5, 6]]
```

**Applied unannotated parameters.** Applying a parameter the program never
annotated (`c(0)`) says only that it is an ARROW; whether it is an array or a
function is decided by what is passed to it. An application to integer-valued
arguments admits both readings -- an array whose rank is the argument count,
read element-wise, or a function of integers -- and an application to any
other argument (`f(2.0)`) only the function. A `function` declaration's such
parameter is generic: each call decides. A call passing a function calls the
declaration, whose application is a call; a call passing an array calls an
ARRAY INSTANCE of it -- the declaration checked with the parameter typed as
that array -- whose application is an ordinary subscript, checked like any
other (section 3.10): an unproven position into a named axis is guarded
(BL8006), a literal is judged against a known extent, and an unannotated
parameter used as the subscript is pinned to the axis's index type. An array
instance is not a second declaration: whatever names it -- a run-time panic's
frames in either lane, a diagnostic, `blade plan`, the editor's bindings and
references, the REPL -- names the declaration as written, so the arrow reading
surfaces only as the call's implicit equivalence of the parameter with the
array it is given (a generic declaration's per-type specializations are named
the same way). A generic parameter whose values the body observes, handed an
array of `EnumIdx` values, gets an array instance the same way (§3.10).
A LAMBDA BOUND TO A NAME is the declaration it abbreviates
(the owner's ruling of 2026-12-19: lambdas behave as functions do, aside
from the anonymity): `let NAME = lambda(params) -> body`, at top level or in a
block, is typed, generalized and instantiated exactly as `function NAME(params)
= body` in the same place -- same annotations, defaults and `where` clause --
so each use takes its own instance: a direct call, an alias's call (`let s =
h; s(1.5); s(2)`), a map's kernel (`... <@> h`), and every use as a VALUE, each
at the type it is used at -- an argument, a declared slot, a tuple or array
member, a block's value, and the kernel slot of a fold, `reynolds`, `mask`,
`sort` or `object_for`. A `function` is used in the same places in the same way.
A generic one named as an argument is decided by the call that takes it, together
with that call's own instance, in any argument order (`ap(tot, y)` over
`ap(f: (T^1) -> T^0, x: T^1)` is `tot` at `y`'s type).
What the body asks of its parameters' types (numbers only, one width, a cast
that rounds) is judged at each such use, as at a call.

**A value of function type is one value.** An instance held somewhere has one
type: a tuple member, a block's value, a function that a function returns. Its
first use decides what its own use left open, and a later use at another type
is refused (BL3020): with `let t = (h, 1)`, `t[0](2.5)` and then `t[0](2)`. A
tuple type with a generic function in it cannot be written, so nothing else can
be said there; name the declaration at each use instead. The same rule, the
value restriction, keeps these BINDINGS one value: `let mut`, a type ascription
on the binding, an assignment to the name, a lambda whose parameters are all
annotated with concrete types (one type either way; a parameter written `v: T`
or `r: T^1` is as open as an unannotated one), and a lambda that is not the whole value of
its `let` (a block that returns it, a tuple member, an argument, a returned
closure). Such a lambda is no declaration, so a `T` or `T^1` its parameters write
is as open as an unannotated parameter. So its first use decides for every later one -- a direct call by the
name it is bound to, or a kernel slot whose cells it meets; a call THROUGH a
value use is monomorphic at the lambda's binding and decides nothing: its
argument meets the width the parameter already has, or its default, and converts
nothing (BL3020; `let h = { lambda(v) -> v + 1.0 }; h(a32)` is refused, and so is
`let t = (lambda(x) -> x / 2, 1); t[0](3.0)`, whose integer literal meets the default Float64). A lambda or an
instance held INSIDE a generic function is one value of each of that function's instances, and may take its type
variable; one held outside cannot, since each call has another type: a generic function's call of it decides
nothing, and tying the two in one signature (`ap(t[0], x)`) is refused (BL3024); an array
makes its application a subscript, checked the same way. For now three more
lambdas stay one value: one with a `cuda` clause, one with a `where` clause
whose only use is `reynolds(..)`, and one that reads a field or tuple component
of an unannotated parameter and is used anywhere but in a direct call. Called,
such a lambda is the declaration, so it is refused exactly as `function getx(p)
= p.x` is (BL3024: name the struct or tuple type it reads), in a block as at top
level; an inline kernel and a directly applied lambda are typed by their operand
instead. A `where` clause (`comm`, `anticomm`, `omp`) is carried to each kernel
instance, as a declaration's is.

A function with a parameter pack (`xs: Poly<T>`) is no value: each call gives its
arity. `let g = pk` is another name for it, and it may be a map's kernel; in a tuple,
an argument, a branch or a name assigned again it is refused (BL3033). Write a
lambda that calls it, `lambda(x) -> pk(x)`.

A name the program assigns again (`let mut g = dbl; g = sq`, from lambdas or
declared functions) is a variable that holds a function. A call and a kernel
slot (`reduce(xs, g)`, `method_for(xs) <@> g`) use the function it holds when
they run, not the one it was bound to.

Either way the body reads ONE value from the application: a higher-rank array
(a partial read) or a function returning an array is refused at the argument, as
is a scalar, or a function whose parameter is not an integer where the body
passes one. An application nothing ever reaches is read as a function.
A function declared in a block takes its array instances there too. One that
calls itself has none: handing it an array it applies is refused (BL3001;
declare it at the top level).
A lambda or `function` of a block may name another one of the block: a use of
the outer one at a new type is a use of the inner one at the type it hands on
(`{ let n = lambda(z) -> z + 1; let m = lambda(z) -> n(z); (m([1, 2]), m(3)) }`
is `([2, 3], 4)`). An instance of either is judged at its call by the mixing
rule, as a top-level declaration's is (section 2.4, BL3019): `{ let h =
lambda(c) -> c * k; h(2.0) }` over a Float64 `k` is refused, `2.0` being a
Float32; write `h(Float64(2.0))`, or `c: Float64`.
A program means the same however it is split into modules: a use of the name in
ANOTHER module (`Lib.op`, `from Lib import op`, a re-export) counts as a later
use of it in every rule of this paragraph -- a use of a declaration there is its
own instance, and one value takes its type from the first use over the modules
in import order. A type nothing in the whole program decides takes its default.
What a type of a module reads it reads there: the bound of an imported alias
(`type Pos = Float64<min=lo>`), the constraint of an imported struct and the
body of an imported index alias (`type Tri = DepIdx<I, lambda(i) -> Idx<n - i>>`,
`type Grid = <I, J>`, `type S = SymIdx<2, n>`) use the declaring module's names,
whatever the importer calls by them, and so does an alias of such an alias. An
imported `static struct` is an index type in the importer, and an imported
`Chunked` axis keeps its grid (`segments(Lib.A)`). A type or a unit of a module imported whole may be written with
the module's name: `Lib.Pos`, `Float64<Lib.meter / Lib.second>`.

```blade
function half(v) = v / 2.0
let t = (half, half)
let ra = t[0](Float64(5.0))
let rb = t[1](3.0)
let ks = sort([3.0, 1.0, 2.0], half)
// EXPECT: ra = 2.5
// EXPECT: rb = 1.5
// EXPECT: ks = [1.0, 2.0, 3.0]
```

```blade
function first(c) = c(0) + 1.0
let a = first([1.0, 2.0, 3.0])
let b = first(lambda(i) -> 10.0 * Float64(i))
// EXPECT: a = 2.0
// EXPECT: b = 1.0
```

```blade
let u = lambda(c) -> c(0) + 1.0
let ua = u([1.0, 2.0, 3.0])
let ub = u(lambda(i) -> 10.0 * Float64(i))
// EXPECT: ua = 2.0
// EXPECT: ub = 1.0
```

```blade
let h = lambda(v) -> v
let s = h
let r1 = s(1.5)
let r2 = s(2)
function f() -> Float32 = {
    let sq = lambda(v) -> v * v
    let ys = method_for([1.0, 2.0]) <@> sq |> compute
    reduce(ys, (+)) + Float32(sq(3))
}
let r3 = f()
// EXPECT: r1 = 1.5
// EXPECT: r2 = 2
// EXPECT: r3 = 14.0
```

An application of such an application's result (`c(i)(j)`) continues the same
arrow: dimensional currying makes it the read `c(i, j)` of an array of rank 2
(each application reads a view, the last one value), or two calls of a function
returning a function. A call judges the whole chain at once, so a vector, a
rank-3 array, a function returning a value and a function of two parameters
(the body calls it with one) are refused at the argument.

```blade
function cc(c) = c(0)(1)
function f0(j: Int64) = Float64(j)
function f1(j: Int64) = 10.0 + Float64(j)
function pick(i: Int64) = if i == 0 then f0 else f1
let a = cc([[1.0, 2.0], [3.0, 4.0]])
let b = cc(pick)
// EXPECT: a = 2.0
// EXPECT: b = 1.0
```

**Lambda arguments.** A lambda literal passed where the callee DECLARES a
function type is checked against that type: its unannotated parameters take
the declared parameter types before its body is typed (for a generic
declaration, this call's instance of them, which the call's other arguments
teach first). An annotated parameter keeps its annotation, and a conflict, or a
parameter count other than the slot's, is refused at the lambda. A lambda
bound to a name is a declaration, and the slot takes its instance at the
declared type: `ap(g, xs)` with `g(v) = v * 2.0` and an array slot is the
instance over arrays, refused only if what it returns is not what the slot
returns. One that stays one value (above) was typed at its binding: a parameter
its body left open is bound by the first declared slot or arrow parameter it
reaches, if the body only applied it.

A function type's parenthesized list is its PARAMETER list: `(A, B) -> C` takes
two arguments -- the type a two-parameter function or lambda has as a value --
and `A -> B -> C` is the curried function returning a function. A function of
ONE tuple writes the tuple as its one parameter: `((A, B)) -> C`, or
`Tuple<A, B> -> C` (section 2.8).

```blade
function ap2(f: (Float64^1, Float64) -> Float64, x: Float64^1, s: Float64) = f(x, s)
let t = ap2(lambda(v, k) -> reduce(v, (+)) * k, [1.0, 2.0], 3.0)
// EXPECT: t = 9.0
```

```blade
function ap(f: (Float64^1) -> Float64, x: Float64^1) = f(x)
let r = ap(lambda(v) -> reduce(v * 2.0, (+)), [1.0, 2.0])
let g = lambda(v) -> v(0) + v(1)
let s = ap(g, [3.0, 4.0])
// EXPECT: r = 6.0
// EXPECT: s = 7.0
```

**Poly-indexing** **(planned)**: `A(indices)` with a tuple of length rank(A);
`all_indices(A)` iterates all valid tuples respecting structure. Use for rank-polymorphic
operations (trace, sum-all); for standard arrays prefer curried/loop access to
preserve cache order.

**Computational indices**: the structural index type defines the address
domain; what you pass may be richer (`Dual(i, di)` for AD, `Symbolic`,
thunks) so long as it resolves to a valid address. Fast access requires the
structural bijection (forward: position → offset; backward: offset →
position).

## 5. Functions

### 5.1 Signatures and metadata

```
f : (T₁^r₁, ..., Tₙ^rₙ) → T_out^r_out
```

with commutativity vector c (cᵢ = cⱼ iff arguments i, j share a `comm` group;
non-listed arguments are singletons), parallelism spec (`omp(x: depth)` —
licenses UP TO `depth` S-dim levels of argument x, outermost first, to carry
threads; a cap on the structural strategy, not a demand, so the emitted pragma
is the structural choice restricted to licensed levels, and the pragma sits on
the outermost licensed level even when that is not level 0; the licensed levels
are the EXTERNAL ones — those x contributes to a nest built AROUND f, i.e. a
caller's co-iteration when f is used in kernel position — never a loop f's own
body generates over x, which is licensed by a clause on that loop's kernel;
a `Tuple<k>` parameter is one schema node whose levels are its k rows in order,
so `omp(p: n)` licenses its first n rows; `cuda` and
other backends substitute), and T-dimension spec (`tdim({extent, symm, name})`
records) when output dims don't derive from inputs.

```blade sketch
function name(x₁: T₁^r₁, ..., xₙ: Tₙ^rₙ)
where comm(xᵢ, xⱼ), omp(x₁: 2), tdim({ extent: e, symm: k, name: "freq" })
-> T_out^r_out
= body
```

Return type follows `where` because it may depend on constraints (`comm` can
produce `SymIdx` outputs). Nested `function` declarations desugar to
immutable lambda bindings (internally the same marker `let static` uses).

**Rank at a direct call.** A call never broadcasts and never reduces rank:
each argument is taken at the rank its parameter declares, or refused at that
argument (BL3001). A parameter declared with a bare variable `T` takes any
value WHOLE, a scalar or an array of any rank, and the instance's result rank
is whatever the body computes at that instance (an elementwise body over array
arguments answers an array of their rank; a body that folds answers a scalar).
So does a value a kernel of the body captures: with
`function k(x: T^1, y: U) = method_for(x) <@> lambda(a) -> a * y`, a scalar `y`
gives a cell per cell of `x` and an array `y` a whole row, as the kernel written
over that array gives.
Two bare parameters handed a scalar and an array take each whole too, one letter
or two: the scalar meets the array where the body computes with both, once, so
`function tagged(a: T, y: U) = { let q = a * y; (q, 1) }` called with 2.0 and a
row is ONE tuple, of a row and 1. One letter then gives the two one element type
and each its own rank, and a result declared `T` the rank the body computes.
A caret counts dimensions, so every written caret is exact: `T^0` is one
cell of `T`, a scalar, wherever it is written -- a parameter
or return, a tuple component, a pack's element, a function type's parameter or
result, in a `function`, a nested `function` or a lambda -- and an array passed
there, or returned there, is refused (BL3001) exactly as at a concrete `Float64^0`.
**One letter, one element type** (owner's ruling, 2026-12-25; it supersedes the one of
2026-12-19, which read a bare `T` beside `T^0` as a scalar too and was written before it
was clear that the two would need to be distinguished). `T`, `T^0` and `T^k` in
one signature differ in rank alone. A bare `T` beside them keeps any rank, and its
element type is theirs: `function g(x: T^1, y: T) = y` takes a scalar, a row or a
matrix as `y`, `g(xs, 1)` over a Float64 `xs` is refused (BL3024), and a literal there
takes the width of the letter's cells (`g(xs, 0.1)` is a Float64). In a declaration's
body a cell and a bare `T` meet as a scalar and an array do: `x(0) + y` has the shape
of `y`. In a comparison, or where the body returns the bare `T` as `T^0`, they are one
variable, so such a function takes a scalar only. A bare `T` that a body alone
writes (`let s: T = 0.5` under `x: T^1`) has the type of its value, a cell for a literal.
A parameter declared `T^k` with k ≥ 1 takes exactly a rank-k array: a scalar,
or an array of another rank, is refused rather than lifted or folded at the
call site. Parameters that share one variable take
one type, so two arrays of different rank cannot both be passed as `T`; a
scalar meeting a `T^r` operand INSIDE the body broadcasts there, as any
scalar-array arithmetic does, without the call expanding it. Arrays
passed at one variable may differ in LENGTH: `T^k` fixes the element type, the rank and the symmetry, so each
parameter has the length of its own argument, static or known only at run
time, and no call requires two arguments to agree. A result returned at the
variable has the length of the array the body returns.
The NAMES of the axes are no part of the letter either (owner's ruling, 2026-12-26):
two arrays over differently named axes may meet at one `T^k`. With
`function pick(a: T^1, b: T^1) -> T^1 = b`, `pick(xl, yl)` over `LI` and `LJ` is
`yl`; the result has no name for an axis on which the arguments differ. What
needs one axis is walking the two TOGETHER, and the refusal is that operation's:
where the body computes `a * b`, a zip, `prodsum(a, b)`, `gram(a, b)` or `gram_apply(a, b, x)` (the
axes these contract: owner's ruling, 2026-12-26), or a call of a function that does, the call is
refused as `xl * yl` is, with BL3027 for two names and BL3016 for two literal lengths,
and so is a map whose kernel does it (`lambda(b: T^1) -> mul(xl, b)` over rows of
`LJ`). An array of one name twice passes. Two cases keep BL3001 at the call: an
axis of labels (an `EnumIdx`: without its name it would be read by position), and a
body in which what is done with the two cannot be read, as where it hands both to a
function parameter. A LITERAL length a
parameter's written type states (`v: Array<Float64 like Idx<3>>`) is a claim: an
argument of another literal length is BL3016 at compile time, and one whose
length only the run knows is compared at the call, or at a kernel's row, and
stops the program with BL8011 when it differs. The claim holds wherever such a
type meets a value: a component of a tuple parameter, a parameter of a function
value, a `let` and an assignment to it, a struct field, a constructor's payload,
an ascription, a declared result, and a later arm of an `if` or a `match` against the first
arm's length. A map that waits is compared when it is computed; the comparison
never forces it. An assignment is compared with the length the binding of
its target fixed, by a written type or by a first value of
literal length (`functions/1663`), as BL3016 compares two literal lengths. A length
known only at run time is not part of what an assignment must match: a
`let mut` that starts with one may take another (owner's ruling, 2026-12-24,
`functions/1665`). The fix the rank
refusal suggests is the caller's or the declaration's: pass a value of the
declared rank, or declare the parameter `T`.

**Rank in a kernel.** A loop object hands its kernel cells or rows according to
the parameter's rank, and a lambda reads that rank as a declaration does: two
unannotated parameters that meet in arithmetic have ONE rank, so in
`method_for(Q, Q) <@> lambda(a, b) -> reduce(a * b, (+))` the fold makes both of
them rows (`symmetry/296`). A lambda shares the rank only: its parameters keep
their own units and element types, so a mass row meets a length row and a complex
cell a real one (`symmetry/299`). To fold a row against a cell, say so with an
annotation: `lambda(r: Float64^1, s) -> reduce(r * s, (+))`.

**Unannotated parameters.** A parameter written without a type is an
anonymous type variable -- `function inc(x) = x + 1` is `function inc(x: T) =
x + 1` -- so each call's argument decides its type (one monomorphized body per
instance), never a default. A literal argument nothing else fixes takes its
default (`6` is an Int32), so `inc(6)` is the Int32 7 and `inc(6) / 4` is the
integer quotient 1, while `inc(2.5)` is refused at the argument (BL3019: the
body's `1` meets a float instance -- `x + 1.0` is the float increment, and
`x + x` needs no literal at all). Inside the body a literal beside `x` takes
the instance's width (`x * 0.5` computes in Float32 at a Float32 instance and
in Float64 at a Float64 one); a literal bound to a local with nothing fixing it
(`let c = 0.1`) is a Float32 VARIABLE, so `x * c` at a Float64 instance is a
width mismatch. Everything §2.4 says of `x: T` holds:
beside a float (`x + 1.0`) an Int64 argument is refused at that argument
(BL3019; the caller writes `3.0` or `Float64(n)`). Two generic variables mixed
by arithmetic are ONE variable -- there is no promotion type -- so `function
add(x, y) = x + y` takes one type per call, and its arguments must agree
EXACTLY: no argument converts implicitly, in either order, so `add(2.5, 1)`
and `add(1, 2.5)` are both refused at the second (BL3024), as is an Int64 and
a Float64 variable -- the caller writes `add(2.5, 1.0)` or `add(2.5,
Float64(n))` (a float LITERAL beside a Float64 variable adapts its width:
`add(x64, 1.0)` is a Float64 instance). The one exception is `^`, whose
exponent is polymorphic (§2.4): `function pw(x, n) = x ^ n` keeps two
variables and is typed as its base, so `pw(2.0, 3)` is the squared-out 8.0,
`pw(2.0, 0.5)` a floating pow and `pw(2, 3)` the Int64 8, while `pw(2, 0.5)`
is refused at the base (BL3019: a Float64 power of an Int64 base). A
parameter the body uses as a subscript is pinned to that index (§3.10), one it
applies is an arrow (§4.3), one a loop former iterates (`method_for(v)`,
`for (a, b) in range<I>`) is a rank-1 array with a generic element -- it reads
`v: T^1`, so the kernels the loop applies are instantiated per call, and a
higher rank is written `v: T^k`; a lambda bound to a name is the declaration
it abbreviates, at top level and in a block, and generic in the same way
(§4.3); a lambda the value restriction keeps one value (`let mut`, an
ascription, a reassigned name, a lambda inside a block's value or a tuple) is
one body whose first direct call decides its open parameters (a call through
the value decides nothing, §4.3), and a literal beside such a parameter takes
the width that call decides.

**Sharing at a direct call.** The argument TYPES do not say whether two
arguments are one array, and the identity groups of §8.3 do: so a declaration
whose body applies a `comm` / `anticomm` kernel (or `gram`, or a `reynolds`
kernel) over two or more of its array parameters -- directly, or by handing
them to such positions of a resolved callee -- is instantiated per call on the
SHARING PARTITION of those arguments as well as on their types (§8.3
"Sharing-partition instances"). `f(A, A)` and `f(A, B)` are then two instances
with two return types, packed and dense. A DECLARED type fixes the layout and
the elaboration at its boundary instead: a declared array return type, or a
`let` ascription of the call's value, keeps the declaration's generic,
all-distinct elaboration (§8.3).

```blade
function inc(x) = x + 1
let a = inc(6) / 4
function incf(x) = x + 1.0
let b = incf(2.5)
function add(x, y) = x + y
let c = add(2.5, Float64(1))
function pw(x, n) = x ^ n
let d = pw(2.0, 3)
let e = pw(2, 3)
// EXPECT: a = 1
// EXPECT: b = 3.5
// EXPECT: c = 3.5
// EXPECT: d = 8.0
// EXPECT: e = 8
```

### 5.2 Lambdas

`lambda(a, b) -> expr`, optional type/rank annotations, `where` clauses
(`comm`, return type) as on functions, block bodies in braces. Lambdas are
values that may capture; they are NOT required to be pure. Array captures are
unit-checked (§3.10). Parameter types infer from context. An unannotated
parameter is a CELL until the body asks for a row -- a fold, a loop,
arithmetic with a parameter that is a row. Handing it to a bare parameter of a
function beside an array asks for nothing (§5.1): with `function mul(a, b) =
a * b`, `lambda(z) -> mul(ys, z)` reads `z` as `lambda(z) -> ys * z` does, so
`method_for(m) <@> lambda(z) -> mul(ys, z)` has a row for every cell of `m`,
whatever the rank of `m`. A cast asks for nothing either and has the shape of
what it casts: `lambda(r) -> reduce(Float64(r), (+))` folds rows. A row the body
hands on whole is written, `lambda(r: T^1)`.

The one purity rule the checker enforces is about races: a PARALLEL kernel body
(`where omp(...)` / `cuda`, and anything nested in one) may not write a
binding captured from outside it -- its cells run concurrently, so the store
would be a data race (BL4005). A serial body's write to a captured `let mut`
(or a named function's write to a module-level one) is still accepted as an
ordered side effect; the optimizer treats such calls as barriers (CSE never
merges across them), and no licence reorders it: a fold whose kernel or map
body writes keeps its serial chain in every build -- `comm`, a map's `omp`,
or a fold's `omp` chunks or lanes only a fold whose evaluations are free of
writes. A JOIN is the one serial context that refuses a write, by a deliberate
restriction (gap G43, an acceptance-policy change -- not a consequence of the
race rule): a leg of a `<&!>` / `<&>` tree or of a reduction join (§10.2)
whose map kernel, fold kernel (a fused tree's shared one included), or a named
deferred computation it reads writes storage observable outside it is refused
(BL4005), because the join defines no order for those writes (the lanes had
three). A write to storage the leg makes itself (a local scalar, a fresh
scratch array, a let-rec buffer) is not observable and stays legal. Force the
writing map first (`|> compute`) or fold the legs separately.

A lambda is a value that may outlive the scope that made it: returned from a
function (`function mk(i) = lambda(j) -> i * 10 + j`), stored in a tuple, array
or struct, passed on. Its captures therefore have VALUE semantics -- the
closure holds the captured bindings' values, so `mk(2)(3)` is 23 after `mk`
has returned (a captured DEFERRED map is not evaluated when the closure is
formed: the body evaluates it where a call executes the use, as a named
function's body does, §10.2) -- with one exception: a captured binding that is REASSIGNED (by
the lambda or by its scope; an element store into an array is not a
reassignment) is SHARED between the lambda and its scope, so each sees the
other's writes. A lambda sharing a binding lives only as long as the scope
that defines the binding: it may be called, used as a kernel, or named by a
`let` used that way, but any use through which it could leave the scope --
a function's result, a tuple/array/struct element, an argument to a call whose
result can hold a function, an assigned value, a capture of another such
lambda -- is refused (BL4005). Module scope lives as long as the program:
sharing a module-level binding never limits a lambda, and a module-level
`let`'s own value (`let c = { let mut n = 0; lambda(k) -> ... }`) is not an
escape.

A `where comm(x, y)` (or `anticomm`) clause gets ONE VERDICT, and `blade plan`
prints it (a `claims:` section; `--json` `claims`; the `ide check` payload's
`claims`), one line per declared group with its reason:

- PROVED -- deduction, and the reason says which kind: MIRROR-EXACT (the
  parity tables: body(y, x) is the same floating-point computation as
  body(x, y), operand for operand) or EQUAL AS POLYNOMIALS (the ring normal
  form below: exact for wrapping integers; for floats the two orders may
  differ in the last place, because it reassociates), EQUAL BY CASES ON THE
  ORDER OF THE PARAMETERS (below), EQUAL AS RATIONAL FUNCTIONS (over one
  common denominator, below), or the TRANSPOSED law proved from the
  kernel; every claimed pair is proved, adjacent or not. A body that does
  not MENTION the pair at all (a syntactic fact, never inferred from how many
  samples ran) is PROVED too. Under `anticomm` a proof covers the sign law
  only: the claim is PROVED once the evaluator has also run the diagonal, and
  UNEVALUATED (the reason says so) when it could not -- except where the law
  itself decides the diagonal. A body that is a POLYNOMIAL in what it reads
  (`+ - *`, negation, conj / real / imag, a literal power, a division by a
  float constant; no other division, no intrinsic, no call) is finite where
  the pair is equal, and there the proved law makes it its own negation, so
  it is zero: `imag(x * conj(y))` over complex elements, which the evaluator
  does not run, is PROVED (`symmetry/045`);
- REFUTED -- a proved contrary sign law (an antisymmetric body under `comm`),
  or a concrete counterexample: the body evaluated at sample points and their
  swaps (`x / y` is 2 at (2, 1) and 0.5 at (1, 2)). A claim over parameters
  that bind values of unlike rank (a row and a cell) is refused with it: the
  exchanged call does not exist (`symmetry/297`, `298`). A refuted claim is an
  error, BL4013, never a plan line;
- CONSISTENT -- the counterexample evaluator ran, AT LEAST ONE sample
  completed in both orders, no counterexample was found, and deduction did
  not prove it (evidence, not a proof);
- UNEVALUATED -- the evaluator stopped at a construct it does not run, a
  sample past its budget, or no sample completed at all (every evaluation
  was non-finite or panicked); the reason names which. Such a claim is
  accepted with the WARNING BL4023 (below);
- LICENCE -- under `reynolds(...)` the clause is an iteration licence, not a
  claim about the bare kernel, and is never checked (§5.3).

ONLY A CLAIM THAT PROVABLY CONTRADICTS THE CODE IS REFUSED (the owner's ruling
of 2026-12-16, which softens decision 2 of deep review 2). An UNEVALUATED claim
is accepted with the warning BL4023, which names the kernel or function, the
clause, and the construct the evaluator stopped at, with the ways to do
without trust -- rewrite the construct into one the checker reads, drop
the clause (dense storage is always right), or `reynolds(...)`, which
symmetrizes the kernel and makes the clause a licence. It applies to kernel,
function and pack claims alike, in `check`, `run`, the editor and a
session. A CONSISTENT claim is accepted without one; its line in `blade plan`
says so. Both are TRUSTED: the storage is what the claim declares, so a false
one returns wrong values (`TypeCheckIde.ClaimVerdicts.warns` is the one line
that decides). The checker settles by
PROOF what it can at the declared shape (proofs do not depend on the
extent), so a claim past the sampling budget warns only when no prover
reads it. A `comm` on a FOLD kernel (`reduce(a, lambda(x, y) where comm(x, y)
-> ..)`) gets its verdict the same way (`a - b` is BL4013, `symmetry/260`);
the licence to reassociate the fold needs associativity besides (§2.4, *Fold
association*).

THE VALUE, APART FROM ITS WRITES. A kernel that counts its own calls -- `{
calls = calls + 1; x * y }` -- makes a claim about the value it returns, and
that value is a function of its arguments exactly when it reads nothing the
body writes. Then the claim is judged (proved, or refuted, `symmetry/187`) on
the body without those top-level assignments, and the verdict ends "judged on
the value, which does not read what the body writes (`calls`)". The claim
still changes how often the write runs: once per stored cell. The value is
taken to read a written binding when a statement or the result mentions it,
when a pure function it calls does, or when it calls any other function
(which may read anything); a write below the top level of the body is not
set aside.

READ AFTER WRITE. A value that DOES read what its body writes is judged by
following the writes, as a type provider's store is judged by what is read
from it: in program order, a read after a write sees the written value. Both
orders of the claim start from ONE state -- a captured `let mut` holds one
sampled value for both, a local `let mut` its initial value -- and the claim
is about the value. The evaluator runs a block's statements in order: a
`let`, a whole assignment to a local or a captured `let mut`, a cell write
into a SCRATCH array (a rank-1 array literal the body binds and then writes
cell by cell, every other use of its name being a one-subscript read, a
`reduce` / `extents` operand or a loop operand, so no second name or view
reaches it), an `if` or block run for its effect; `&&` / `||` evaluate their
right operand only when the left does not decide. The provers read a body
that is one block of plain `let`s and whole assignments with no call, lambda
or loop in it as its final value with each read replaced by the value
current at that point: `{ G = 0; G = G + a; G + b }` is `a + b`, PROVED; `{ let mut s = 0; s = s + x; s = s - y; s }` under `anticomm` is
`x - y`, PROVED (`symmetry/240` to `245`). What the writes LEAVE BEHIND --
`G` after the call, which may depend on the order of the arguments -- is not
judged, exactly as for a write set aside: compact storage already changes
how often the kernel runs (once per stored cell), so no claim can be about
that state; the verdict names the writes ("the body's writes (`G`) are
followed in order, both orders starting from one state, and the state they
leave is not judged"). A write into an array the body does not make (a
captured array, a parameter, a view), a kernel of a loop or fold in the body
that writes, or a call whose argument writes is not evaluated.

A VALUE THAT DEPENDS ON EARLIER CALLS IS NOT JUDGED (ledger G447). "Both
orders start from one state" is true of one call, but a binding the body does
not bind itself -- a captured `let mut`, a captured array's cell -- holds
what EARLIER calls left there, and compact storage changes which calls happen
and in what order: `{ G = G + 1; G * 100 + x + y }` stores K(1, 0) = 203
where the dense K(1, 0) is 503. So such a binding the body writes must be
written whole, at the top level of the body, on every path, before anything
reads it -- a read before that write, a read under a conditional write, a
cell write, or a call of a function or lambda while one is unwritten (a
callee may read it) means the value MAY depend on earlier calls, and it is not
judged from one state. It is put to the evaluator as dense storage runs it over
a two-cell array -- f(a, a), f(a, b), f(b, a), each from the state the one
before left -- and a difference between the last two refuses the claim, BL4013
(`symmetry/264`, `265`); otherwise it is UNEVALUATED, "the value may depend on
earlier calls" (`symmetry/253`; `{ G = 0; ... }`
first is judged, `symmetry/242`). The same holds for a fold kernel's claim
and a pack claim; a fold kernel that writes is never a reorder licence.

A BODY IS READ ONLY FOR A NAME NEVER REASSIGNED (ledger G448). A prover or
the evaluator reads through a call only into a body that is the one every
call reaches: a binding whose name the program assigns anywhere (`h =
lambda(..) -> ..` after `let h = lambda(..) -> ..`) has no body for any of
them (one test, `Unfold.assignedNamesOf`, by name), so a claim or an
associativity proof that needs it is not judged (`symmetry/266`, `267`).

TUPLES (ledger G449). The evaluator holds a tuple value -- a tuple parameter of
Int / Float members is sampled member by member, `(e1, e2)` and `t[k]` are
evaluated -- and the provers judge a tuple-valued body member by member: a
claim holds when every member obeys the law under the swap, a fold kernel is
associative when every member of f(f(a, b), c) equals that of f(a, f(b, c))
(`reduce(P, lambda(p, q) where comm(p, q) -> (p[0] + q[0], p[1] + q[1]))`,
`symmetry/268`; a false member is BL4013, `269`). The ring normal form
also reads `sqrt(p) * sqrt(p)` and `exp(log(p))` as `p` where they are defined, so a
hypot or a log-sum-exp fold is proved associative.

A MATCH AS AN `if`. The claim provers read a `match` as the `if` chain of its
arms: each arm's test is the conjunction of its pattern's tests -- a literal
is `scrutinee == literal` (`true` / `false` the scrutinee or its negation), a
tuple pattern over a tuple scrutinee tests each member -- then its guards,
its binders replaced by what they bind; the last arm must test nothing, or be
the Bool literal the other arm leaves. So the case split below reaches a
guard on the pair (`match x + y with | s if x > y -> x - y | _ -> -(y - x)`,
`symmetry/034`) and a literal arm: under each claimed swap the scrutinee
selects an arm on both sides, the same arm when the scrutinee is unchanged
by the swap (`match x + y with | 0 -> 0 | _ -> x * y`), and cases when the
swap permutes it (`match (x, y) with | (0, _) -> y | (_, 0) -> x | _ -> x +
y`); each case's arms must obey the law (`symmetry/246` to `252`, `255`, `259`). The
evaluator runs a match on a scalar, on a tuple of scalars written in place or
on a SUM TYPE, with literal, wildcard, binder, tuple, constructor and guarded
patterns. A constructor pattern tests the value's tag (a condition both orders
share; two tags exclude each other) and binds its payload, and the last arm
of a match that names every constructor tests nothing (`symmetry/282`); a
sum-type parameter is sampled at every pair of constructors (`283`). The parity tables
that fuel suggestions keep the match.

The counterexample evaluator runs §2.4 arithmetic: an integer kernel is
evaluated at ITS OWN WIDTH (an Int32 body wraps at 32 bits in every step,
negation and the diagonal test included; an Int64 body at 64: wrapping `+ - *`,
truncating `/ %`, the BL8013 and BL8014 panics), so it neither refutes a law
that holds under wrap nor prints float approximations of integer values. A
float body is compared at 1e-9 relative (absolute below magnitude 1); every
sample is a small integer or a dyadic fraction, so only the rounding of two
evaluation orders is absorbed. Scalars are sampled at two scales -- small
values around 0 and a second set past 10 (`(12, 15)`, `(-13, -11)`) -- so a
body defined only away from the origin (`sqrt(a - 10.0) + b`) is still
evaluated. A sample that completes in one order and is non-finite or panics in
the other is a counterexample; one that fails in BOTH orders is no evidence
either way. A body that compares its inputs with constants (`match x + y
with | 1 -> x`) differs from its swap only near them, so every pair of
distinct values among the body's literals (the first four), their
neighbours and -1, 0, 1 is sampled too, and each on the diagonal: that
`match` is refused at (0, 1).
A `where anticomm(x, y)` is checked
for the sign law AND, at sampled diagonal points, for f(a, a) = 0 — the
claim strict-triangular storage relies on (§3.4) — even when deduction
proved the sign law.

ROWS. A parameter of rank k >= 1 -- a row kernel's parameter -- is sampled as
a small dense array with small distinct integers and then dyadic fractions as
cells. An axis with an open extent has length 1, 2 and then 3; an axis with a
declared static extent is sampled AT THAT EXTENT only, whatever its size
(unequal axes included), never at one its type excludes, as long as a sample
stays within the sampling budget (4096 cells) -- past it the claim is
UNEVALUATED with the extent named. The two swapped parameters are always sampled at the
SAME shape (the swap exchanges whole rows: a claim about co-iterated rows is a
claim about rows of one length); two of different declared shapes leave the
claim UNEVALUATED. The budget is checked BEFORE a sample or an outer product
is built (an outer product past 100000 cells abstains), so a high-rank
parameter costs nothing: the evaluator abstains and a deductive proof
stands.
A COMPACT parameter -- `Array<T like SymIdx<r, N>>` or `AntisymIdx<r, N>` -- is
sampled as the dense logical array its type denotes, the group's law built
into the sample: equal under every permutation of the group's r subscripts,
or signed by the permutation with a zero where two repeat. Whole-group
operations on it are exact (a full read, elementwise arithmetic, a loop that
iterates whole groups); a part of a group -- a partial read, a loop that
stops inside one, a fold of its innermost axis -- is the storage's business
and is not evaluated. A false claim on two such parameters is refused with
two symmetric arrays as the counterexample (`symmetry/186`).
Elementwise arithmetic, comparisons, casts and the math intrinsics lift over
the cells (a scalar `fma` is one rounding, as written); `reduce` with a builtin operator or an evaluable two-parameter
lambda folds the innermost axis as a left fold in ascending order, seeded or
not; `prodsum` folds the cellwise products; `extents` answers a rank-1
sample's length; a positional read `a(i)` reads the sample (out of range: not
evaluated); `sort` sorts the cells by the key's values, ascending and stable; a
range, `range<I>` or `range<I, J>`, is its integers, and a halo window's centre
and offsets are read as the loop reads them (`symmetry/270` to `272`); `reduce(..,
axes = k)` folds every cell in row-major order. A function that calls one of
its own parameters is read with the argument in its place (`280`, `281`). A loop-object apply in the body -- written, or synthesized by
implicit lifting (`a - mean(a)` over a row is a map, `x * y` over two rows a
co-iteration) -- runs on the samples with an evaluable kernel (a lambda, an
operator section or a pure user function): each operand iterated down to the
kernel's input rank, co-iterated (`zip`, or one operand) or as an outer
product, a range `lo..hi` sampled as its integers. A row kernel that compact
storage would serve wrongly is refused:

```blade rejects
type R = Idx<3>
type C = Idx<4>
let Y: Array<Float64 like R, C> = [[0.5, -1.0, 2.0, 0.25], [1.5, 0.75, -0.5, 1.0], [-2.0, 0.5, 1.25, -0.75]]
let k = method_for(Y, Y) <@> lambda(a, b) where comm(a, b) -> reduce(a * a * b, (+))
// ERROR: BL4013
```

(at a = [2], b = [1] the body is 4, exchanged it is 2; before rows were
evaluated this claim was trusted, stored as a triangle, and answered k(1, 0)
with k(0, 1)'s value.) The evaluator never refutes by approximation: a
construct it does not model exactly leaves the claim UNEVALUATED.

THE TRANSPOSED READING. When a body's RESULT is an outer product whose axes
are produced by iterating the swapped parameters themselves (`function f(x:
T^1, y: T^1) where comm(x, y) = method_for(x, y) <@> k`), the law checked is
the one the sharing partition below relies on: f(y, x) is f(x, y) with those
two axis groups exchanged -- which is what makes f(A, A) symmetric and
packable. The reason says so ("as the transposed law: the result's axes follow
the swapped parameters"); with `a - b` as kernel it is refused
(`symmetry/183`). Under `anticomm` the diagonal law is f(a, a) = -(f(a, a)
transposed). When the swapped parameters are each exactly one operand, at one
depth, and neither the kernel nor any other operand reads them, the law is
PROVED from the kernel: f(y, x)[i, j] = k(y_i, x_j) and the exchanged f(x,
y)[i, j] = k(x_j, y_i), so the transposed law holds exactly when the kernel is
commutative (anticommutative) in its two parameters at those positions --
proved by the tables or the ring normal form, the reason names which.

CASES ON THE ORDER OF THE PARAMETERS. A body whose `if` conditions compare two
of its own scalar parameters (`<`, `<=`, `>`, `>=`, `==`, `!=`) is piecewise
polynomial. In each weak ordering of the parameters the conditions mention (2
give 3 orderings, 3 give 13, 4 give 75; more, or a condition of another form,
abstains) every condition is a constant for body(.., a, b, ..) and for the
swapped body, equal parameters are one value, and the two resolved bodies must
agree in the ring normal form (be opposite for `anticomm`, which makes the
case a = b zero). All orderings agreeing is PROVED, "equal by cases on the
order of the parameters": exact for integers; for floats up to the sign of a
zero (`if a < b then b - a else a - b`, `symmetry/136`, `182`). A comparison of
two differences or multiples that says the same exactly is that comparison: over
floats `a - b > 0.0` is `a > b` (gradual underflow), `-a > -b` is `b > a` (a common
factor is not dropped: two products may overflow alike). A NaN is not
a value a Blade program holds: missing data is an index type's business.
Every OTHER condition is a FREE CONDITION, named by its structure with each
variable read as the input it reads on that side (after the swap and the
ordering), the operands of `+ * == !=` sorted and `>` / `>=` written as `<`
/ `<=` -- only exchanges IEEE arithmetic makes exactly, so two conditions with
one name take one truth value at every input, floats included. In each
ordering every assignment of true / false to the free conditions the two
sides ask for is tried (at most 6 of them, else no proof), one assignment
serving both sides: a condition the swap leaves unchanged selects the same
arm on both (`x + y == 0`), one it permutes is split into cases (`x == 0`
against `y == 0`). A COMPARISON is split by VALUE: `l op r` places one number T
-- `l` itself against a literal `r`, else `l - r`, taken up to sign -- below, at
or above a constant, so `abs(a) > abs(b)` and its swap, or `a - b > 1.0` and
`b - a > 1.0`, are one T; places no one number takes are no case, and a tie
between two exact values (integers, inputs, one function's value at each) is an
equation that the two sides are compared under (`symmetry/275`,
`276`); a tie of two rounded sums is not. A condition `v == c` taken true PINS `v` to `c` in
that case (an integer, or a non-zero float: a float zero has two signs); an
integer comparison of two constants is decided -- after the pins, and after
`extents(a)` of a rank-1 array whose type declares its extent is read as that
extent, so a claim on an array past the sampling budget is proved at its
declared shape when the body branches on it. In an ordering that makes two
FLOAT parameters one value, a free condition or a division abstains: +0 and
-0 are equal and differ under `1 / x`.

A claim deduction proves is still put to the evaluator, in the same pass that
reports errors, and a concrete counterexample OUTRANKS the proof: the claim is
refused, BL4013, and the message adds that deduction had claimed a proof
(naming its kind) -- a defect to report, which must never fire (`blade test
ring-prover` checks every prover against exact evaluation on random bodies).

A POLY PACK claim (`function comoment(a: Poly<T^1>) where comm(a)`) is a law
about EVERY arity. Two deductions prove that, and are PROVED: the all-arity
fold template (`g(head) op f(tail)`, `op` associative and commutative, over a
base arm that is `| 1 -> g(head)` with the same `g`, or `| 0 -> c` with `c`
free of the pack), and the WRAPPER over one -- a body whose every use of the
pack is a whole-pack call to a function itself deduced symmetric at every
arity (`mean(comoment_prod(a))`; deduced, never merely declared). In the
template `op` is `+ * && ||`, or a SELECTION BY ONE COMPARISON: `if g(head) >
f(tail) then g(head) else f(tail)`, in any spelling (either comparison,
either order of its operands or of its arms), returns the larger of the two
every time or the smaller every time -- a maximum or a minimum fold
(`arity/472`). The base's `g` and the step's are the same when they agree
node for node or in the ring normal form, which reads a term written inline
(`h - reduce(h, (+)) / Float64(extents(h))`). A wrapper may also name the
head (`let h :: t = a`) to read its SHAPE, `extents(h)`, and nothing else of
it: the members a claim exchanges have one shape, so that is the same
whichever member is the head (`ad-jvp-comb/079`). A body that
does not mention its pack is PROVED as well. The evaluator still runs on a
proved pack claim at arities 2, 3 and 4, and a counterexample there outranks
the proof, as for a pair. Otherwise the body is checked unrolled
at arities 2, 3 and 4, through the pack functions it calls with its pack
(`mean(comoment_prod(a))`) -- the program's applied arities are not known when
the declaration is checked -- and the verdict is at most CONSISTENT, the
reason naming the arities checked and saying that other arities are not: a
ring-normal-form proof at each unrolled arity, or the evaluator finding no
counterexample there. A body that branches on `arity(xs)` can be true at 2, 3
and 4 and false at 5.

A body that reads a CAPTURED Int/Float scalar
evaluates with that capture bound to a sampled value: the clause is a law
about the body as written, so it must hold for every value of the capture,
and a claim true only for the capture's actual value is refused
(conservatively) rather than trusted. A read of a CAPTURED array at integer
coordinates evaluates the same way, per cell: each cell is sampled once and
read consistently across the swap, and the samples honour the array's
declared storage class (a `SymIdx` group answers every permutation of its
coordinates from one cell, an `AntisymIdx` group negates by the permutation's
sign and reads 0 on a repeated coordinate), so a claim the TYPE guarantees
is never refuted. Cells are keyed by the read's SEMANTIC OPERAND KEY and
canonical coordinate: the identity-transparent aliases of one array (§8.3 -- a
top-level pure deferred alias class, a never-written stored alias `let v = w`,
or names for the same certified structural view)
are ONE key and share samples, so a claim true because the two names hold the
same cells is a law about one array and is accepted (`v(i) * w(j)` under
`comm(i, j)`, `symmetry/157`). Distinct or unproved keys are sampled
independently, exactly as two captured scalars are: an alias some declaration
may write is no identity-transparent alias (a write mints a new version and
invalidates every equality the shared samples would rely on), so the same
claim over it is refused (`symmetry/158`). The key is §8.3's identity and is
applied where it is -- a kernel checked at module level; a declared
function's or pack kernel's body keeps binder keys. The kernel's FORMAL
arguments stay independently sampled whatever arrays the operands are (the
operands' identity licenses storage, not a law about the kernel,
`symmetry/159`). LANGUAGE CHANGE (`docs/plans/plan-identity-transpose-compute.md`
§2.5); before it every binder was sampled independently and a claim true only
because two names alias was refused. A call of a
pure (no writes, output or external reads),
non-recursive user function -- declared, or a module-level `let` of a
lambda -- evaluates through the function's body with the arguments
substituted, array arguments included; a block of plain `let`s (a `let` of a
lambda included, applied where it is called) evaluates in order. Everything
else stays unevaluable and the claim, unless a prover settles it, is
UNEVALUATED (the warning BL4023): a captured function, Bool or whole array, a
structured array read or parameter (compound, sparse, ragged, orbit,
Hermitian), a part of a compact group, a recursive
or effectful callee, a composed loop object, a range over an EnumIdx or with a
run-time extent, a `match` on an array, a `let rec` in the body, a write into an array the body does not make, a kernel of a loop
in the body that writes, a body too deep to walk. A row parameter whose
every axis has one static extent of at most 8 is sampled at that extent only.

**Symmetry deduction is exact-ring algebra.** The parity tables prove
`x * y * z` commutative in every pair node by node, and the RING NORMAL FORM
completes them on the ring fragment: a pair the tables leave unproved is
decided by expanding body(x, y) and body(y, x) as polynomials with exact
rational coefficients (literals, the parameters and every other free name as
symbols, `+ - *`, negation, `^` with a small non-negative literal exponent)
and comparing -- equal is commutative, opposite is anticommutative. Within
that fragment the test is complete, so `a * b + a + b`, which the tables
cannot see (its top-level operands are not mirrors), is proved. Outside it, a
pure operation is an uninterpreted symbol of its arguments' normal forms:
`reduce(p, (+))` (the sum of the cellwise polynomial), a call of a pure user
function (inlined first), a lambda applied in place, a map or co-iteration
whose kernel takes cells -- implicit lifting -- read as its kernel's body over
the operands, a math intrinsic or a cast (`abs` is even, so
`abs(a - b)` is symmetric; the odd intrinsics carry the sign out; `conj` and
`real` of a value typed real are the value), a read of an array (its identity
the alias root the evaluator samples by; a SymIdx slot's subscripts sorted, an
AntisymIdx slot's sorted with the permutation's sign and zero on a repeat), a float
division (`p * inv(q)`), `extents` (the two swapped rows have one shape). A
fold over an index range is a symbol of its ranges and its cell's normal form
over the index variables (the least form over the exchanges of axes with one
range, when every axis is folded); a typed zero is 0, and a fold seeded with its
own identity is unseeded. A
comparison, an `if`, a `match`, a sort, a fold with a user kernel or a discontinuous float operation (`floor`,
`ceil`, a float-to-integer cast) is outside it: such an expression is a
symbol named by its EXACT structure (the operands of `+ * == !=` in either order,
which IEEE arithmetic makes exactly), equal only to the same computation on the
same inputs, so `sort(a, k)` and `sort(b, k)` trade places under the swap and
`if a < b then b - a
else a - b` is left to the case split. EQUAL AS RATIONAL FUNCTIONS: a pair the
normal form leaves unproved is compared once more over one common denominator,
with `sqrt(p)^2 = p` and `|p|^2 = p^2` -- `a / (a + b) - 0.5` is `(a - b) / (2 (a +
b))`, anticommutative wherever it is finite (`symmetry/277`). That form proves a
claim only, never a fold's associativity: a reordered fold could meet a zero
denominator the written order does not. An integer body is proved exactly
(Z / 2^64 is a ring); a float body is proved over the reals, and a declared
`comm`/`anticomm` stands on exactly that. A ring proof changes nothing that is
emitted: storage follows the declaration, and an undeclared kernel it proves
only gains the BL4010 pin suggestion. THE CAP: a normal form of more than 512
terms, or a product of more than 20,000 term pairs, abstains (no proof) --
`(a + b + c) ^ 8` inside a product would otherwise expand without bound.
`blade test ring-prover` checks the normal form against exact evaluation on
random bodies and re-checks every counterexample the evaluator prints.
Compact storage then evaluates the body ONCE per canonical (sorted) index
tuple and serves every permutation of it from that one value, so over floats
a permuted read can differ from evaluating the body in the permuted order —
in the last bits, or by more under cancellation (`[1.0, 1e16, -1e16]`: the
cell (0, 1, 2) computes 0.0 and answers the read at (1, 2, 0), where the
body evaluated in that order gives 1.0; corpus `symmetry/086`). Without a
`where` clause nothing is stored compactly, so this is a licence the
declaration grants — the same kind of licence a builtin or `comm` fold body
grants a reassociated fold (§2.4, fold association) — not a deviation from the dense meaning the compiler
takes on its own.

Sections and partial application: operator sections `(+)`, `(*)`, ... as
kernels; an operator section bound to a NAME (`let op = (+)`, outside a kernel slot)
IS the lambda it abbreviates, `lambda(x, y) -> x + y`, so section 4.3 applies to it
unchanged (a direct call by its name -- `op(a, b)`, `a :op: b` -- decides its types; a
call through an alias, a tuple member or an argument decides nothing), while a section
in a kernel slot -- written there (`reduce(A, (+))`, `method_for(A, B) <@> (*)`), or a
name bound once to it and passed directly as a fold's kernel (`let op = (+); reduce(A, op)`)
-- is that slot's operator, as before (in an apply slot, `<@> op` is the lambda); operand sections `(s +)` and `(* s)`, which ARE the lambdas
`lambda(x) -> s + x` and `lambda(x) -> x * s` (the operand captured as that
lambda captures it, the escape rule above included; `(- s)` stays negation); and
single-wildcard `f(_, y, z)` (multiple wildcards rejected — use a lambda). A function applied to fewer arguments than it declares is curried
(`f(5)` of a 4-parameter `f` awaits the other three).

### 5.3 Reynolds operators

`reynolds(g)` is the VALUE-LEVEL symmetrizing wrapper: it builds the kernel
`K(x₁..xₙ) = Σ_σ g(x_σ(1)..x_σ(n))` (with `Antisymmetric`, the sign-weighted
sum), permuting the kernel's value arguments. (Restricting to a subset of
positions, `positions=[...]`, is **(planned)**; the wrapped kernel must be a
lambda over scalar values.) `reynolds(g)` is also a function like any other:
`let s = reynolds(g)` binds the lambda that computes K, with g's `comm` or
`anticomm` clause, and it can be called, passed, stored in a tuple and folded
with. There g needs a fixed number of parameters, at most 6 (BL3003). K is commutative by construction — reynolds manufactures H = Sₙ. What
that buys still follows the H ∩ Stab law (§11.2):

- **Identical arrays**: full transfer — symmetric (or strict antisymmetric)
  output storage and triangular iteration over canonical tuples (joint over
  the compound axis for multi-dim arrays, §12.4). Each canonical cell sums the
  n! permutation terms, deduplicated when structurally equal (multiplicity ×
  representative), so a commutative g costs one term. The license is
  DECLARED: the wrapped kernel carries `comm(...)` (`anticomm(...)` under
  `Antisymmetric`) — an interchangeable-for-iteration declaration, not a truth
  claim about g (`blade plan` gives it the verdict LICENCE; a comm-declared g
  may be Reynolds-antisymmetrized to nonzero). Without the clause `reynolds`
  yields dense symmetrized values: corpus reynolds/022 packs and its
  clause-free twin reynolds/041 stays dense, and reynolds/023 and 042 are the
  antisymmetric pair. `reynolds` does not SELF-license, although K = Σ g∘σ
  has H = Sₙ by construction: packing changes what a program prints, which
  cells it evaluates and which stages it accepts, so, as for a deduced `comm`
  (BL4010), the written clause grants the storage (design-finding note 9,
  ruled 2026-12-19). A clause-free `reynolds` with the same array in
  adjacent positions draws the BL4010 advice naming the clause for that run
  of positions (a pin suggestion: `--strict-pins` refuses it unpinned); an
  antisymmetric one draws it only when no `<$>` / `@>>` stage reads a map of
  that kernel, since the packed map would admit only a sign-odd stage
  (BL4015). Antisymmetric Reynolds zeroes diagonals and negates on
  transposes by storage construction.
- **Distinct arrays**: K is commutative but Stab = {id} — the output is DENSE
  and not index-symmetric (`Out(i,j) = g(A(i),B(j)) + g(B(j),A(i))`, which is
  not `Out(j,i)`; pinned by corpus reynolds/013). Reynolds does not substitute
  for identity.

A stage over a reynolds map -- `f <$> (M <@> reynolds(g))`, `(M <@>
reynolds(g)) @>> c`, through guards, choices and named deferred stages --
applies to the map's VALUES, i.e. to the symmetrized K(x), never to the
summed terms: `f(K(x))`, not `Σ_σ f(g(x_σ))` (§10.1, `f <$> c ≡ c >>= pure ∘
f`). The emitters fuse it into the same single pass, applying f once per
cell after the sum, and the cells are what the LAST stage returns -- a Bool
stage gives a Bool array; only the wrapped kernel g, whose values ARE
summed, must return a number (BL3001, `functions/933`). Storage follows
§10.5's map rule: a symmetric output stays packed (f(K) is symmetric), a
strict antisymmetric one admits only a sign-odd f (BL4015, a Bool stage
included). Before review round 3 (R20) every lane composed the stage into
each term, and round 2 refused a non-number last stage for that reason
(corpus reynolds/032-040, functions/935-970).

Distinguish this from the INDEX-LEVEL (per-dimension) Reynolds of the proof
tower — `R(i₁,i₂,j₁,j₂) = Σ over index swaps` — which genuinely has
per-dimension product symmetry with lossless canonical access (proofs.md
§Core, `reynolds_full_product_symmetry`). That is a different, stronger
operator (it reads every array at every permuted index, n!^d terms) and is
not currently a surface construct.

### 5.4 Static functions and type-level computation

**Statically evaluable** is one notion, asked by every position that needs a
value at compile time: a `let static`, a `replicate` count, the order of a
`cumulant` or a `Dist`, a halo's offsets, a call under `rank`. An expression is
statically evaluable when it is built of literals and the operators over them,
`let static` values, the intrinsics the compiler folds, a member `t[k]` of such a tuple, a cell or a row `a(i)` of
such an array, a call of a `static
function` whose arguments are, and THE READS OF A TYPE: `rank(e)`, `extents(e)` when
every length it asks for is static in the type (`extents(e)[k]` asks for one) and `e`
itself has nothing to run, and `arity(p)`. So a `static function` may be applied to a
value only the run has when its body reads no more of it than that:

```blade
static function cells(x: T^2) -> Int64 = rank(x) * 100 + extents(x)[1]
let xs: Array<Float64 like Idx<2>, Idx<3>> = [[1.0, 2.0, 3.0], [4.0, 5.0, 6.0]]
let static m = rank(xs)
let static n = cells(xs)
type Axis = Idx<m>
let row: Array<Float64 like Axis> = [0.5, 1.5]
let ones = replicate(rank(xs), 1.0) |> compute
// EXPECT: n = 203
// EXPECT: ones = [1.0, 1.0]
```

Not statically evaluable, and refused: a call that needs a run-time VALUE
(`next(k)`), a call of a function that is not `static` (`pure(2)`), a length
only the run knows, an `extents` whose operand could write or fail (a call, a row
at a run-time position), a rank or length that each instance of a generic function
decides (`rank(x)` over `x: T^k`; over `x: T^2` it is 2). A static that reads a type
has its value from its own declaration on, unlike the others, which may be used ahead of
it: a type or another static that names it earlier is refused. (The operations of the domain
modules, `sp.fft(z)`, are expanded before any type is known. An axis `Idx<m>`
over such a static is static to them all the same: where the shape of what it reads is not
written, the declarations up to the static are checked first.)

A static array is an array: the literal of its cells, with the type the same `let`
has. A nest of unequal depth (`[leaf, [leaf, leaf]]`, a tree's shape) has no array
type and is a tuple. A static tuple, array or text prints as the same `let` without
`static` does: a top-level binding with a printed form prints. A tuple of functions has none.

```blade
let static offsets = [10, 20, 30]
let static second = offsets(1)
let r = rank(offsets)
let total = reduce(offsets, (+))
// EXPECT: second = 20
// EXPECT: r = 1
// EXPECT: total = 60
```

A static is in scope in its whole module. Code that runs may name it above its
declaration, in a binding or inside a function: it is a constant, made before the
first binding that reads it.

`static function` may capture only `let static`/static values and is callable
at compile time; `let static` values close over statically evaluable expressions. Static functions reach type positions through a
`let static` (`let static m = triangle(n)` then `Idx<m>`), or are called there:
an index type's argument is a static expression, so `Idx<triangle(n)>`,
`Idx<rank(xs)>`, `Idx<extents(xs)[1]>` and `Idx<arity(p)>` are written directly.
A bare comparison is not read inside `Idx<..>`, where `>` closes the type; in
parentheses, a call's among them, comparisons and `if c then a else b` stand
too (`Idx<n > 2>` ends the type at `n`, and what follows is BL1001). A call there that does not fold is refused, BL3028, with the evaluator's
reason. An imported
static function folds in its importer (`from Lib import f`, or `Lib.f(3)`), its
body over the statics of the module that declares it. An imported static is
read in every place a static is: an extent, a `replicate` count, the parts of a
`static method_for(...)`, a size or option of an `ml`, `ppl`, `math`, `rand` or
`sgs` operation. That holds for a tuple of functions or arrays too, which lives only
inside static formers (`from Lib import kernels`, then `static method_for(A) <@>
kernels[1]`): what it holds may read the statics of `Lib`, not its run-time values. A static the module declares itself is the one its name means in
the whole module, whatever is imported under that name. A static function whose
value grows at each step (`static function rep(x, k) = if k <= 1 then x else (x,
rep(x, k - 1))`) only UNFOLDS: its result would have an infinite type, so it has
no run-time form. Declaring one is legal, used or not, in the program or in a
module it imports; it is used in a `let static` whose value is known at compile
time and inside a static former (`static method_for`, `static object_for`), and named anywhere else it is refused, BL4002.
No totality proofs (vs Idris/Agda); explicit marking
(vs C++ constexpr's syntactic restrictions). `static type` functions
(`Vec<N>`, **(planned)**; not parsed today) are compile-time-only: not storable, not passable, not returnable
at runtime — keeping type-level computation decidable.

## 6. Core Operations

### 6.1 Elementwise and outer operator pairs

| Elementwise | Outer | Op |
|-------------|-------|----|
| `+` `-` `*` `/` `%` `^` | `[+]` `[-]` `[*]` `[/]` `[%]` `[^]` | arithmetic |
| `==` `!=` `<` `<=` `>` `>=` | `[==]` ... `[>=]` | comparison |
| `&&` `\|\|` | `[&&]` `[\|\|]` | logical |

```blade sketch
A + B    =  method_for(zip(A, B)) <@> lambda((a, b)) -> a + b   // co-iteration
A [+] B  =  method_for(A, B) <@> (+)                             // cross-iteration
```

`(+)` remains the scalar kernel for combinator use; all three coincide at
rank 0. Bracketed ops inherit primitive symmetry: `A [*] A` iterates
triangularly automatically. Over two COMPACT operands the elementwise result's
storage class follows the sign-character rule (§8.5): `A * A` of antisymmetric
operands is symmetric, `A + S` dense.

### 6.2 Primitive symmetry annotations

`(+)`/`(*)` Symmetric, `(-)` Antisymmetric, `(/)` Asymmetric — the compiler
infers `comm`/`anticomm` for kernels built from them (`a + b` ⇒ comm(a, b)).

### 6.3 Geometric primitives and reductions

**(planned)** as core names: `norm` (equivariant → invariant), `dot`
(symmetric; invariant result), `cross` (antisymmetric; representation per
domain library), `sum`/`mean` (rank-reducing, equivariance-preserving). What
exists today: `reduce` (§6.4), `min`/`max` of two scalars, cell by cell over
arrays (§2.4; `reduce(xs, max)` is the largest cell),
`prodsum(a, b)` (the fused dot product), `gram`/`gram_apply` -- two
differently named axes that one of these three contracts are BL3027, as in
`a * b` (§7.3) --, the standard
library's `stats.mean`/`variance`/`stddev`/`median`/`covariance`/`correlation`
and `arrays.any`/`all`/`argmax`/`argmin`/`cumsum`/`sum`, and `import math as m` for `m.matmul`, `m.solve`,
`m.lu`/`m.lu_solve`, `m.det`, `m.inv`, `m.cholesky`, `m.qr`, `m.svd`, `m.eigh`, `m.eig`,
`m.hosvd`, `m.expm` (scaling-and-squaring Taylor-18, synthesized as plain Blade;
corpus `math/217`–`219`). Equivariance signatures live in the ML module
([features/equivariant-nn.md](features/equivariant-nn.md)); the core carries
the annotation hook only.

**Order and sign of a decomposition.** `let (U, S, V) = m.svd(A)` and
`let (Q, LAM) = m.eigh(S)` return their singular / eigen values in descending
order (equal values keep the order the iteration produced them in), with the
vectors in COLUMNS. A vector is defined only up to its sign (a unit phase,
over the complex numbers), so the sign is fixed by rule: call the LEADING
component of a vector the first one whose magnitude is at least 1/e of the
vector's largest; it is positive (real and positive when complex). For `svd`
the column of `V` decides, and the columns of `U` and `V` flip together, so
`U diag(S) Vᵀ` is unchanged; `hosvd`'s factors are `eigh` vectors. The rule
does not read what rounding decides: components of equal magnitude, as in
`(1, 1, -1)/√3`, have no determinate largest, while no matrix of
floating-point numbers has an eigenvector with an exact component ratio of
1/e (such ratios are algebraic). Every route follows it: the generated Jacobi
routine in each lane, LAPACK's `?syev` / `?spev` / `?heev` / `?hpev`, the
interpreter. What no rule can fix is the BASIS a repeated value's vectors
form: any rotation of them is as good an answer, and routes may differ there.

`let (RE, IM) = m.eig(A)` returns the eigenvalues by descending modulus. Different
eigenvalues can have one modulus (0.7 and -0.7, or a conjugate pair), and rounding
must not order them, so moduli that agree within a tolerance are a TIE: inside a tie
the larger real part comes first, then the larger imaginary part. So two eigenvalues
whose moduli differ by less than the tolerance are ordered by real part, not by
modulus. The tolerance is
`4 n ε` times the largest modulus of the n x n matrix, with ε = 1e-12 at Float64 and
1e-6 at Float32 (the size at which the iteration drops a subdiagonal cell, which is
what decides the last digits of a modulus). Being a tie is not transitive, so the
rule is about RUNS: the moduli in descending order are cut wherever one lies more
than the tolerance below the one before it, and each piece is one tie. The rule moves
the cliff and does not remove it: two moduli that differ by about the tolerance, and
the eigenvalues of an ill-conditioned matrix, whose error is larger, are still ordered
by rounding.

```blade
import math as m
let S: Array<Float64 like Idx<3>, Idx<3>> = [[2.0, -1.0, 0.0], [-1.0, 2.0, -1.0], [0.0, -1.0, 2.0]]
let (Q, lam) = m.eigh(S)      // columns (1, -sqrt 2, 1)/2, (1, 0, -1)/sqrt 2, (1, sqrt 2, 1)/2
let first_row_positive = Q(0, 0) > 0.0 && Q(0, 1) > 0.0 && Q(0, 2) > 0.0
// EXPECT: first_row_positive = true
```

### 6.4 Additional value operators (v7-established)

- `gram(...)` — Gram matrix construction over dense, symmetric, or Hermitian
  structure (value-checked against independent oracles).
- `gram_apply(A, B, x)` — the ACTION of `gram(A, B)` on a vector, `A·(Bᴴ·x)`,
  without forming the Gram matrix: A is m × n, B is p × n, x has p cells,
  the result m; two rank-1 temporaries and never an m × p pool. The factors
  obey `gram`'s rules (rank 2, plain axes, one element type, contracted
  extents agree), x must have B's leading extent (static: refused; dynamic:
  BL8011), units multiply through both contractions, and complex factors
  conjugate B exactly as `gram` does. Its reverse-mode adjoint action is
  itself a `gram_apply` (`x̄ += gram_apply(B, A, ȳ)`); the factor cotangents
  are outer products of the cotangent with the two n-cell intermediates.
- `hermitian(A)` — adjoint.
- `conj(x)` — componentwise conjugation (identity on reals).
- `reduce(A[, kernel[, init]][, axes = n])` — a LEFT fold, in ascending
  storage order, of the innermost `n` dimensions
  (`reduce([1, 2, 3, 4], lambda(a, b) -> a - b)` is `((1 - 2) - 3) - 4 = -8`), `n = 1` by default (rank k in, rank k−n out;
  `n = rank(A)` is the full fold to a scalar); default kernel `(+)`; see
  [features/sql.md](features/sql.md) §10 for typing details, the axis-count
  rules and the empty-input rule. Without `init` the fold's value is the left
  fold of the CELLS, `c0 ⊕ c1 ⊕ ...`, which has no value over no cells: a
  fold WITHOUT a starting value over no cells panics BL8003 at the fold,
  over a STORED array and over a DEFERRED computation alike, in every lane;
  a fold WITH one (`reduce(xs, (+), 0.0)`) over no cells is that starting
  value, stored or deferred (design-finding note 4, ruled 2026-12-19). An
  operand empty in the SOURCE never reaches a fold: a dimension with no
  content written in the source (`0..0`, `Idx<0>`, `[]`) is refused where it
  is written (BL3039, §15.2); one empty at run time (a run-time range bound,
  a mask that keeps nothing) is legal. The same rule holds for every fold
  form: a partial fold (`axes = k`) folds each kept cell's run, and a run of
  no cells fails without a seed; each leg of a join of folds (`<&!>`, a
  reduction join) is a fold of its own, and an unseeded leg over no cells
  fails; `prodsum(a, b)` is the sum FROM ZERO, a seeded fold, so over no
  cells it is `0`. A fused fold over a DEFERRED
  computation (a `(+)` / `(*)` section; `<&!>` join legs, the rank-k full
  fold) is seeded by the implementation, and the seed depends on the ROUTE
  (gap G74): on a strict route -- one on which no lane may reorder the fold:
  `BLADE_FP_REPRO=1`; inside a `where repro` function; a fold whose deferred
  map body may WRITE (its evaluations are ordered side effects, §5.2, so
  even the default build keeps the serial chain); the rank-k full fold over
  a stored array of literal lengths, whose accumulator loop is serial in every
  build (over run-time lengths it is folded as a deferred map is) -- the `(+)`
  seed is the EXACT identity, `-0.0` (`(-0.0, -0.0)` complex, `0` integer),
  §2.4's identity insertion, so the chain is the left fold of the cells bit
  for bit (an all-`-0.0` row folds to `-0.0`); on a licensed route it is
  `+0.0`, and the sign of a zero result is the licence's (§2.4, "Fast by
  default") -- also where a lane happens to emit a LICENSED fold serially for
  want of a vector form (a join over a streamed source, a multi-level or
  mixed-operator join): the route is the licence's, not the emitted shape's
  (gap G74 records these). That seed is never the value of an empty fold:
  where the computation is not proved to have a cell (an axis without a
  literal extent of at least one), the fold tests its cell count and fails
  BL8003 over none, as the stored fold does. Under the default `n = 1`, an anonymous
  deferred outer product `reduce(method_for(A, B) <@> lambda(a, b) -> f(a, b),
  op[, init])` (named rank-1 sources, no `where` clause on the map kernel, a
  `(+)`/`(*)` section or a seeded fold) is evaluated row by row -- an outer
  apply over `A` whose row kernel is the fused fold over `B` -- and the
  |A| × |B| product is never materialized; the values are those of the
  materialized route (the same left fold per row).
- `rank(e)` — the number of axes of `e`, an Int64 known at COMPILE TIME: it is read
  off the operand's type, and the operand is never run. `e` is a name, a field, a
  row, an uncomputed map or another expression over them, or a call of a `static
  function` that is statically evaluable (§5.4), which the compiler evaluates. Any
  other call in it is refused (BL3028), since its writes and its failure would
  not happen: bind it first, `let t = f(x)`, then `rank(t)`. So is a call in a
  subscript (`rank(G(f(x)))`), in an operand of an operator, or in an operand of a map that `|>
  compute` forces; an uncomputed map runs nothing (§10.2) and is not searched.
- `extents(A)` — rank-1: scalar; dense rank-k: tuple, outermost first; `A` is
  evaluated once like any operand (a call runs), an uncomputed map not at all (10.2);
  compound: cardinality. Where every length asked for is static in the type it is
  statically evaluable (§5.4). Rejected where a per-dimension scalar doesn't exist
  (ragged/grouped) — use `extents(row)`.

### 6.5 Relational operations

`mask`, `compound`, `intersect`, `union`, `unique`, `contains`, `group_keys`,
`group_by`, `sort` are specified in [features/sql.md](features/sql.md). They
are ordinary array-level operations riding the index-type system: masks are
Bool arrays over the source's own index space, `compound` materializes
CompoundIdx views, grouping produces ragged rank-2 arrays consumed by loop
objects.

## 7. Loop Objects

### 7.1 The two constructors

```blade sketch
method_for : A* → MethodLoop        // arrays bound, kernel awaited
object_for : Function → ObjectLoop  // kernel bound, arrays awaited
```

Both produce the same kind of value — a reified iteration pattern. The
distinction is construction order only. Completion produces a `Computation`:

```
MethodLoop × Function → Computation
ObjectLoop × A*       → Computation
```

That exactly these two curryings exist is forced: identity detection needs all
arrays; commutativity detection needs the kernel; the sources are disjoint;
any other partial specification is redundant or detection-incomplete
(two-maximal-curryings theorem, proofs.md §Currying). `nested_for` (fully
specified) achieves the speedup but cannot compose; composition requires this
decomposition.

### 7.2 S-dimensions and T-dimensions

- **S-dimensions**: from iterating input arrays; count =
  Σᵢ (rank(Aᵢ) − irank(f, i)), where `irank(f, i)` is the rank the kernel
  declares for argument i (the slice rank it receives).
- **T-dimensions**: introduced by kernel output (FFT: time → frequency);
  count = f.ORank; trailing in the output.
- Output rank = S + T. T-dimensions are *relational* — they depend on kernel
  and array signatures jointly, which is exactly why T/S systems cannot form
  iteration objects (proofs.md §2).

Kernels live in T-world: they see slices, never S-dims; `comm` is metadata for
the loop object, not the kernel body. S-dims are deduced at application sites.

*Zero S-dimensions.* When every operand is consumed whole (S = 0: an `object_for` application
whose kernel parameter ranks equal the operands' known ranks) and the kernel returns a
scalar, the application has no loop: `object_for(f) <@> (A1, .., An)` IS the call
`f(A1, .., An)` -- each operand bound whole (dense or compound), the one term evaluated exactly
once, its value (signed zero included) and its first failure the call's. It is lowered to that
call before any lane (Lowering `isZeroLevelWholeArrayApply`; corpus index-types/543-544). The
same holds when the kernel returns a COMPACT array (a packed `SymIdx` / `AntisymIdx` /
`HermitianIdx` result): the application is the call -- a named kernel called by name, so its
value, its first failure and its frames are the direct call's (a user-written lambda kernel is
called as that lambda, its own frame kept), the operands forced as the call
forces them -- lowered at typecheck before the §8.4 step 5 refusal, which needs an outer
iteration dimension (corpus symmetry/174, 176-177).

### 7.3 Virtual arrays

Type-level iteration sources with `Void` element type; they erase completely:

```blade sketch
range<I>       // enumerate I in storage (= lex) order:  λi:I. i
reverse<I>     // reversed
```

(`blocked<I, K>` was a spec-level placeholder for block iteration; it never had a
parser arm and is gone. Block structure is a property of the AXIS: `Chunked<I, K>`
and `segments(A)`, [features/chunked-data.md](features/chunked-data.md).)

`range<CompoundIdx<...>>` emits mask-true tuples. Virtual and real arrays
compose in one loop:
`method_for(range<I>, A, B) <@> lambda(i.., a, b) -> ...` — this is how
kernels receive indices without breaking index anonymity.

**Anonymous ranges.** `m..n` (half-open, Int64 elements) is a virtual array
equivalent to `range<Idx<n-m>> + m`: `0..5` enumerates `0,1,2,3,4`. Static
bounds (literals, `let static` names, static calls) give a static extent:
`0..N` with `let static N = 5` is an `Idx<5>`, and static bounds with lo >= hi
(`0..0`, `3..1`) write a dimension with no content, refused (BL3039, §2.3). A
bound known only at run time (a parameter, a plain `let`) leaves the extent
unknown in the type; it is read from the bounds when the range runs, and a
range that turns out empty there is legal (a fold of it without a starting
value fails BL8003, §6.4). The index type is anonymous, so
its elements index any plain-`Idx` slot without a tag cast — which makes it
the natural spelling for index generation feeding *arithmetic*, where
`range<I>` would tag the result and demand `(k : I)` casts downstream.

A plain dense range — `m..n` or single-slot `range<I>` — is an ordinary
rank-1 array value: it lifts elementwise (`(0..5) + 10`,
`x0 + dx * Float64(0..n)` — the coordinate-axis idiom), folds
(`reduce(0..n, (+))`), and materializes when bound bare or forced
(`let xs = 0..n`, `|> compute`), and wherever a value is kept: an arm of an
`if` or a `match`, a side of `<|>` beside a stored array, a member of a tuple, a
struct or an array literal, an assignment, a declared array type (`let r:
Array<Int64 like Idx<3>> = 0..3`). There it is the array of its positions.
Inside a loop nest it never materializes — the nest peels it as induction values. Compound/sparse/halo ranges and
multi-slot `range<I, J>` enumerate coordinate *sets*, not element values, and
exist only as nest inputs: as an arm or against a declared array type such a
range is BL4004.

**Which axes pair.** An elementwise operator and a zip walk their operands
together, and pair their axes BY POSITION, at every rank (owner's ruling,
2026-12-27). On each position two names must be the same name (BL3027
otherwise, also where the lengths agree); a name beside no name pairs, and the
result's axis has the name; no name beside no name pairs. The lengths must
agree: two literal ones that differ are BL3016, and a length only the run knows
is compared before the walk starts (BL8011). A range, a map over a range, and
what `sort` and `unique` return have no name on their axes. Nothing is
reordered to make names meet: `t + u` with `t` over `Lat, Lon` and `u` over
`Lon, Lat` is refused, and `t + transpose(u, [0, 1])` is the sum meant. An
unnamed square operand that is transposed by mistake is caught by nothing: it
makes no claim. (Packed symmetric records pair with records of the same class
only, and shapes that mix dense and packed axes are refused, BL3027.)

```blade
type Lat = Idx<2>
type Lon = Idx<3>
let t: Array<Float64 like Lat, Lon> = [[1.0, 2.0, 3.0], [4.0, 5.0, 6.0]]
let w = method_for(0..2, 0..3) <@> lambda(i, j) -> Float64(10 * i + j) |> compute
let s = w + t                       // over Lat, Lon
let r = method_for(range<Lon, Lat>) <@> lambda(j, i) -> s(i, j) |> compute
// EXPECT: s = [[1.0, 3.0, 5.0], [14.0, 16.0, 18.0]]
// EXPECT: r = [[1.0, 14.0], [3.0, 16.0], [5.0, 18.0]]
```

**`range<SymIdx<r,N>>` / `range<AntisymIdx<r,N>>` hand the kernel the cell's
CANONICAL INDEX TUPLE.** A multi-rank slot contributes one param per rank
component (§7.2's rank rule), and the params of a cell are its canonical indices
`i₀ ≤ … ≤ i_{r-1}` (strict `i₀ < … < i_{r-1}` for `AntisymIdx`), each a position
of the base index space. The cells run in canonical (storage) order, and only
the canonical cells run. So the symmetric outer product is the natural kernel:

```blade
let A: Array<Float64 like Idx<3>> = [1.0, 2.0, 4.0]
let G = method_for(range<SymIdx<2, 3>>) <@> lambda(i, j) -> A(i) * A(j) |> compute
// EXPECT: G = [[1.0, 2.0, 4.0], [4.0, 8.0], [16.0]]
```

The same holds for every slot that embeds such a group (`range<Idx<2>,
SymIdx<2, 3>>` hands `(r, i, j)` with `i ≤ j`), in every lane, and for the
loops the compiler builds itself over a symmetric range (the AD tangent of a
`comm` map, a sign-ruled elementwise operator). Pinned at r = 2 and r = 3, both
classes, in `tests/corpus/loops/170`–`175` and `index-types/239`. (Until
2026-12-19 the params were the cell's left-justified packed storage coordinates,
whose running sum is the canonical tuple; design-finding note 1 records the
ruling that replaced them.)

Two further defects sat at the same seam. Both are now fixed; the mechanism and
the residual limits are recorded here because the fix trades one property away.

- ~~The component params carry the *group's* tag, not the component space's.~~
  FIXED. An index record has ONE `Tag` field for the whole group
  (`IRIndexTypeG.Tag`, "name (index space matching)") and
  `elemTypeForIterationIndex` hands it to EVERY component param, so overwriting
  it with the group's name typed both params of `type S2 = SymIdx<2, I3>` as
  `Nat<S2>` — a type no component index of S2 can inhabit — making a hard
  BL4003 out of indexing the `I3`-tagged array they range over, while the same
  group spelled inline had `Tag = None`, untagged `Int64` params, and merely
  warned. Whether the group happens to be *named* is not a semantic
  distinction.

  The minimal fix named here is the one taken: a multi-rank record's `Tag` now
  names the COMPONENT space, which is what "index space matching" means for the
  values the slot actually produces, and both spellings check with no warning.
  It is the fourth carve-out from the nominative-alias rule, beside the irreps,
  bad-spec and wreath ones, each there for the same reason — on those records
  `Tag` is carrying something the alias name would destroy.

  THE TRADE: like the wreath carve-out, a multi-rank alias now names the class
  for readability but mints no distinct nominal identity, so
  `Array<F like S2>` and `Array<F like SymIdx<2, I3>>` are the SAME type
  (pinned in `175`). Giving a group alias its own identity *and* keeping the
  component tag needs a second tag field on every index record — a type-system
  change, not a fix. Pinned as `tests/corpus/loops/174` (anonymous group, still
  warns: it has no component tag to inherit) and `175` (named group, silent).
- Naming only the component — `range<SymIdx<2, I3>>` — is the spelling that
  works, and it is the bullet above's "minimal fix" already realized for this
  one form. The base slot resolves to `I3`'s record and inherits its `Tag`, so
  both component params type as `Nat<I3>` — the space they actually range over
  — and the program checks with NO warning, then runs to 174's values. Pinned
  as `tests/corpus/index-types/239`.

  Until that resolution existed the same text typechecked and then failed
  codegen outright, emitting `S_extents[0] = __range0.extents[0];` against an
  `__range0` that is never declared: `Parser.parseSymIdxBase` admits only the
  `Idx`/`IrrepsIdx` KEYWORDS as an index-type base, so the bare name `I3` was
  read as an extent EXPRESSION, and a name that resolves to no value fell
  through to a symbolic extent that a VIRTUAL range has no runtime object to
  read. A bare name that resolves to neither a value nor an index type still
  has no reading, and is now refused at the range seam rather than left to g++
  (`tests/corpus/index-types/240`).

  Component-naming and group-naming were fixed separately and by different
  means — this bullet by resolving the base slot to `I3`'s record, the bullet
  above by stopping the alias name from overwriting a multi-rank tag — but they
  now agree: `range<SymIdx<2, I3>>`, `range<S2>` and the inline anonymous form
  all iterate the same space, and the two that have a component tag to inherit
  both check silently.

### 7.4 For-loop syntax

`for` is surface syntax over the constructors — it builds iteration objects,
not imperative control flow. One side carries arrays/indices, the other the
kernel; `in` accepts virtual arrays only:

```blade
let static N = 3
type I = Idx<N>
let A: Array<Float64 like I> = [1.0, 2.0, 3.0]
let B: Array<Float64 like I> = [4.0, 5.0, 6.0]

let r1 = for (A, B) in range<I> <@> lambda(a, b, i) -> a * b + Float64(i) |> compute  // method_for style: cells, then indices
let r2 = (for lambda(a, b) -> a * b) <@> (A, B) |> compute                            // object_for style
let loop = for (A, A) in range<SymIdx<2, N>>                    // let-bound, awaits kernel
let op   = for lambda(a, b) where comm(a, b) -> a * b          // let-bound, awaits arrays
let r3 = op <@> (A, A) |> compute                              // SymIdx<2, N> storage
```

A `for <kernel>` former's inline lambda body extends through the apply level
(§15.1), so the object_for style parenthesizes the former before `<@>`. A
poly former over a symmetric pack (`for args in SymIdx<arity(args), N> ...`)
is **(planned)**; arity-polymorphic kernels are applied with `object_for`.

A co-iteration kernel over `for (A, B) in range<I, J>` takes the operands'
CELLS first -- `a` is `A(i, j)`, already indexed -- and then one parameter per
range slot, the loop indices (`lambda(a, b, i, j)`; the indices may be
omitted). The in-clause range is a trailing virtual operand, which is why its
parameters come last (tests/corpus/loops/094). Applying a cell or an index
value to arguments (`a(i, j)`) is refused (BL3003).

### 7.5 Recursive arrays

Arrays are functions (§4.3) and functions recurse, so arrays recurse. A
sequential recurrence — time-stepping, training epochs, an RNG stream — is a
**self-referential array definition by structural induction on the extent**,
not imperative control flow:

```blade sketch
type Times = Idx<1600>
let rec qh: Array<Complex128 like Times, Y, X> =
    match qh with
    | zero        -> zero                            // extent 0: the empty array
    | zero :: s   -> zero :: initial_field(...)      // extent 1: the seed slice
    | prefix :: n -> prefix :: step(n, prefix)       // extent n+1 from extent n
```

Semantics: the binding denotes a family `(n : ℕ) → Array<T like Idx<n>, ...>`
— arrays-as-functions lifted one level, to functions of the extent. The match
destructures the family: `prefix` binds the same array at extent n, `n` the
new step ordinal. Reading the binding at its declared extent (or any smaller
one) instantiates the family; interior reads `qh(k)` and final-segment reads
compose with every combinator. When the recursion axis is a NAMED index type
the ordinal is that axis's index value, `n : Nat<Times>`, exactly the
iteration index a `range<Times>` kernel receives: it reads any array over the
same axis unchecked, and arithmetic on it (`n - 1`, `(n + 1) % 5`) is a
position, checked at run time (§3.10). To index an array over a DIFFERENT
named axis with it, convert explicitly, `Int64(n)` (a cast to the other axis
refuses a foreign index value).

Rules, all checked syntactically:

- **The number of steps is static, the length of a step need not be.** The
  recursion axis has an extent known at compile time (BL3030); a slice axis may
  be `Idx<n>` with a length only the run knows, a field whose size comes from a
  file. The whole trajectory is kept then: a ring is sized at compile time. Each
  row must have that length: one that differs stops the program (BL8011).
- **Recursion axis = the leading axis, always.** Match destructuring is
  co-currying: application `A(i)` peels the first dimension going down, the
  pattern `prefix :: slice` peels it going up. No axis annotation exists.
  Multi-dimensional recurrences nest: the slice expression may itself be a
  `let rec` over *its* leading axis, capturing `prefix` (DP tables).
- **Productivity**: the inductive arm must literally have the shape
  `prefix :: e` with `e` one rank-reduced slice — exactly one new slice per
  step, the inverse of the pattern. `::` is array snoc along the leading
  axis and exists only inside these arms; `join` (§2.6) remains the general
  concatenation.
- **Termination by construction**: the recursive occurrence sits at a
  strictly smaller extent, and extents are finite — the definition walks
  down to the base case. There is no lag arithmetic to verify and no
  halting question to answer; ill-founded definitions are unwritable, not
  detected.
- **Base cases**: `| zero -> zero` is required (the empty array is the §10.4
  monadic zero along the recursion axis); one `| zero :: s -> zero :: seed`
  arm may follow. A definition without a seed arm must handle the empty
  prefix inside the slice expression.
- **Implicit zero history.** A prefix read that falls outside the prefix
  built so far denotes the element type's **zero** — `prefix(n - k)` at
  `n < k` is a zero slice, and so is a read at or beyond the current step
  (`prefix(n)`, `prefix(n + 1)`), where nothing has been written yet. This
  extends the base case rather than adding a rule: the empty-array boundary
  yields zero slices, so §10.4's monadic zero governs not just the whole
  axis but every read that runs off its start. It is the array-side twin of
  §8.2's identity base case for recursive kernels (`f(())` returns f's
  identity element; today that arm is written explicitly, §8.2).

  The consequence is that a multi-lag scheme states its startup transient in
  its *weights* instead of defending it at the call site. An AB3 integrator
  writes `prefix(n - 3)` unconditionally — the zero-weight bootstrap
  annihilates the term — where a hand-guarded
  `if n >= 3 then prefix(n - 3) else ZERO` says the same thing twice.

  The zero belongs to the recursion axis alone (for a product key, to the
  whole key). Every later subscript of a prefix read is an ordinary one
  (§3.10): proven, or checked at run time, so `prefix(n - 1, j - 1)` at
  `j = 0` is BL8006 in every lane. A read that already answers zero
  evaluates no check. Corpus `recursive-arrays/212` to `215`.

  A prefix read runs where it is written, as any other read: a kernel of the
  step may read a whole earlier row at its own index (`lambda(k) ->
  reduce(prefix(k), (+))`), the index is evaluated once, and a branch not
  taken evaluates neither. The step and the prefix are ordinary names, so a
  binder inside the step may reuse them. Corpus `recursive-arrays/1059` to
  `1061`.

  This is a guarantee about the language, not about the current storage: it
  compiles to a bounds test on the recursion ordinal, and it holds
  independently of the storage policy below. The rolling window in
  particular must preserve it — under a K+1-slot buffer an out-of-range lag
  must still read zero, not a recycled slot.
- **Zero-fill elision** (storage policy; no value changes). The buffer is
  allocated *without* its up-front zero fill when no read can observe a cell
  before the recursion writes it, which the desugar decides syntactically:
  (i) the inductive arm has no `while` guard (§7.5.1: a guard that fails at
  the first step freezes a row nothing wrote), and (ii) every occurrence of
  `prefix` in the inductive arm is the head of a non-empty application — a
  row or cell read. Each such read is either provably inside the built
  prefix `[0, n)` (a row the seed or an earlier step wrote) or guarded,
  answering the implicit zero above without selecting the buffer's value;
  the seed writes row 0 and the inductive arm row `n` for every remaining
  step, so after the recursion every row has been written. A WHOLE-array use
  of `prefix` (`reduce(prefix, (+))`, an alias `let h = prefix`, passing
  `prefix` itself) sees the unbuilt rows, which must read zero, so it keeps
  the fill; so does a mention of the array's own name. The elision applies
  to dense, statically shaped buffers (IR `IRUninit`); the interpreter still
  allocates zeros, which no admitted read can tell apart. Corpus
  `recursive-arrays/009` (lags amplified by 1e300) and `024` pin both sides.
- **Rolling window** (storage policy; no value changes; `BLADE_REC_WINDOW`).
  A recursion bound in a block or function body is stored as a K+1-slot
  ring -- slice `i` in slot `i mod (K+1)` -- when every prefix read in its
  inductive arm is `prefix(n - c)` for a constant `c` (K the largest; `n`
  and `n + c` read zero and need no slot) and every later use of the name is
  a fixed-row read `NAME(p, ...)`, `p` a compile-time integer (a literal, or
  an expression over `let static` values such as `(len - 1 : Pos)`, when no
  name in it is bound again in the code that follows). Each such row `p` gets its own snapshot,
  copied when row `p` is written, and the name itself is no longer bound:
  its later reads are the snapshots'. With lags at most K a slot written at
  step `i` is next overwritten at step `i + K + 1`, after every read of it,
  and the write slot never collides with a read slot, so no value changes;
  out-of-range lags still read zero (the guard above never selects a slot).
  The window applies only when it is smaller (K + 1 + snapshots below the
  extent and at most max(8, N/4)); a `while` guard, a whole-prefix use, a
  fixed or computed ordinal inside the recursion, any later whole use of
  the array, and module scope keep the full buffer. Corpus
  `recursive-arrays/033`-`045` and `078` pin both sides.
- **Sequentiality is derived, not commanded.** The prefix dependence forces
  serial enumeration of the recursion axis; the compiler schedules the
  scheme as one serial sweep. Storage is policy, not semantics: consumers
  that read only a trailing segment get a rolling window; materializing
  consumers (delay embedding, `|> compute`) get the full trajectory.
- **Compilation is tail-call elimination, totally.** The productivity rule
  makes every definition tail-recursive *modulo the snoc* (TRMC): the
  inductive arm is a tail call wrapped in one constructor whose result
  position is known. The scheme therefore compiles to a constant-stack
  sweep writing each slice into its contiguous block of one pre-allocated
  buffer — no recursion frames, no prefix copies — and this is guaranteed
  for every well-formed definition, not best-effort. The rolling window is
  the same elimination applied to storage: when the prefix's consumption
  is bounded at depth K, the buffer itself shrinks to K+1 reused slots.
- **v1 bounds** (the decidability fence): the declared extent is static;
  the annotation is mandatory (a self-referential definition cannot infer
  its own type — recursive functions declare return types for the same
  reason).

Running diagnostics ride the same sweep: a `reduce` over the recursive
array (a CFL max, a loss trace) folds in enumeration order without a second
pass. State continuation is a second definition seeded from the first's
final slice.

**Induction over a product key.** For a leading product or closed-form
constrained domain D, `prefix :: (i, j)` destructures one key in D. Its
components follow declaration order. At key x, a full history read at y
returns the stored value exactly when y belongs to D and y precedes x
lexicographically. Otherwise it returns the element zero. The trailing
slice coordinates are ordinary subscripts. A completed array keeps
ordinary key lookup, including the absent-key error. A cell condition
can provide boundary values. This form requires a nonempty static domain,
a repeatable step and complete history reads. The seed and guard arms
remain specific to ordinary one-axis recursion.

The inductive measure is the number of preceding keys. A nonconstant
gather therefore requires no termination proof. If every actual dependency
strictly decreases an affine function of the key, independent keys with
equal function value can be evaluated as one front. The enumeration
observable through the finished array and unlicensed folds remains the
canonical one.

A `where omp` after the tuple binder (`| prefix :: (i, j) where omp -> ...`)
licenses threads over independent parts of that schedule. It changes no
value: every cell is computed once, from the same cells.

#### 7.5.1 The `while` guard: iterate to convergence

The inductive arm may carry a **convergence guard**, which turns the declared
extent from a trip count into a **budget**:

```blade sketch
type It = Idx<200>                       // a BUDGET, not a trip count
let rec u: Array<Float64 like It, Y, X> =
    match u with
    | zero -> zero
    | zero :: s -> zero :: u0
    | prefix :: n while residual(prefix(n - 1)) > tol -> prefix :: sweep(prefix(n - 1))
```

Semantics, in three parts:

- **Defined** up to the first `n` at which the guard is false. The guard is
  a predicate (it unifies with `Bool`) and reads the prefix under exactly the
  rules the slice does — same legal index shapes, same implicit zero history,
  so a guard reading `prefix(n - 1)` at `n = 0` reads zero rather than
  garbage.
- **Frozen** afterwards: the last written slice repeats to the end of the
  extent. The family therefore stays total at its declared type — every
  consumer, fold, and interior read sees a full trajectory, and the
  hand-written idempotent-freeze idiom this replaces agrees with it bitwise.
- **Aborts** (BL8010, naming the array and the budget) if the guard is still
  true when the budget is exhausted. This is the point of the construct: a
  solve that did not converge cannot silently pretend it did, which is
  precisely what a fixed-trip-count loop offers no way to distinguish.

The guard can only stop the sweep EARLY, so the extent stays static and the
decidability fence above is untouched. What it buys is cost (the emitted
sweep exits instead of running the full budget) and diagnosis, not
expressiveness. A `while`-guarded array is not differentiable in v1: the
stopping ordinal is data-dependent, so `grad` refuses it rather than
linearizing a trip count that depends on primal values.

## 8. Arity Polymorphism

### 8.1 The concept

Rank polymorphism varies the shape of one input (`sum : T^r → T^0`). Arity
polymorphism varies the NUMBER of inputs, and the arity determines output
rank, loop depth, and symmetry:

```blade sketch
let moment = object_for(comoment)   // comoment(a: Poly<T^1>) where comm(a) -> T^0
moment <@> (data, data)             // covariance   (rank 2)
moment <@> (data, data, data)       // coskewness   (rank 3)
```

(docs/quickstart-1.md §10 has the complete, compiled program.)

Variadic functions cannot express this: their output type is fixed regardless
of argument count. Arity-dependent output typing requires type-level arity —
which Blade provides through the loop-object judgment (§13), not through
general dependent types.

### 8.2 Kernel syntax

```blade sketch
function kernel(a: Poly<T^k>) -> T^m
where comm(a)
```

`Poly<T^k>`: a pack of rank-k slices. In the body: destructuring
`let head :: tail = args` (left-associative), indexing `args[k]` (`[]` =
structural access), `arity(args)` (pack size), and iteration over the pack via
the poly former `method_for(range<Idx<arity(p)>>)`. A recursive kernel
matches `arity(args)` and writes its `| 0 ->` arm with the kernel's identity
element as a literal (`1` for a product; `zero` there is the zero VALUE, not
the identity — resolving it to the surrounding operation's identity is
**(planned)**). (The spec's base-case-free
recursion, the tuple-pattern spelling `let (head, tail) = args`, and an `nth`
recursion-depth variable are **(planned)**: today each is refused with a
diagnostic naming the built form -- the missing base arm (BL7004), the cons
pattern (BL3004), an explicit depth parameter (BL3033).) Nested tuples preserve structure (`arity` counts
top level; `comm` does not penetrate sub-tuples; no deep indexing —
destructure instead): `object_for(f) <@> (A, (B, C))` is arity **2**, not 3 —
`(B, C)` is one tuple-typed argument, distinct from
`object_for(f) <@> (A, B, C)`'s arity 3 (§2.8). A tuple-typed operand at a
`Poly` position is one argument, not iterable components, so passing an
actual tuple *of arrays* there is refused (`BL3002`): pass the components as
separate operands, or use a kernel whose parameter there is annotated
`Tuple<k>` instead of folded into the `Poly` pack.

A DIRECT call of a function with a pack parameter reads the pack off the
argument list: a lone pack takes every argument as one element (`f(a, b, c)`),
so over a pack of arrays `f((a, b))` is refused (`BL3002`); one pack beside
fixed parameters takes either the argument in its place -- a parenthesized group
`pk((a, b), k)` or a lone element `pk(a, k)` (a one-element pack) -- or, when
there are more arguments than parameters, the surplus written flat in its place
(`pk(a, b, k)`); several packs take one argument each, a group or a lone
element. A tuple-typed VARIABLE in a pack's place is the group it names
(§2.8: naming a pack does not change it) -- `let t = (a, b); pk(t, k)` is
`pk((a, b), k)`. Anything else is refused at the call (`BL3002`): a group among
flat elements, too few arguments, a flat list against two packs, and any other
tuple-typed value in a pack's place (a call's tuple result) -- bind it to a
variable, or write the group out at the call.

### 8.3 Identity groups

At a call site, **neighboring identical arguments** form identity groups
(syntactic identity by name; `(A, B, A)` is three singleton groups). `comm`
licenses symmetry only *within* an identity group.

Two arguments are IDENTICAL when they name the same array, OR when they name
two members of one top-level IDENTITY-TRANSPARENT ALIAS CLASS, OR when they are
STRUCTURAL VIEWS of one stable array with the same summary (below). Two
arguments that are not identical still form one group when a PROVED law of the
kernel relates them (RELATIVE VIEWS, below). There are
two kinds of alias class (`docs/plans/plan-identity-transpose-compute.md` §2.1):

- A TOP-LEVEL PURE DEFERRED ALIAS CLASS (§10.2): a module-level `let g2 = g`
  (chains `let g3 = g2` included) over a pure deferred map binds the same
  deferred value, no member can be written (BL4005), so the members are one
  array, and `method_for(g, g2) <@> lambda(a, b) where comm(a, b) -> ...` is
  packed and triangular exactly as `method_for(g, g)` is (`blade plan` names the
  operands as written: `operands: g, g2`). It fails closed to distinct arrays
  for a root whose evaluation is not repeatable (it writes -- then it is stored
  at its definition and its alias is a copy -- prints, reads external data, or
  calls an unknown callee), and for a root that reads, directly or through a
  callable it names, a deferred value that is not itself such a root (a writing
  named map runs where it is read, so the reader is stored at its definition
  too: `symmetry/152`, `153`). Corpus `symmetry/146`-`148`.
- A TOP-LEVEL NEVER-WRITTEN STORED ALIAS: a module-level plain `let B = A`
  (chains included) whose root is STORED at its own site -- an array literal, a
  `|> compute` of a computed value, or a call of a function the module declares
  -- in a plain or compact array type, when NOTHING in the program can ever
  write `A`, `B` or a value that may share their storage. `let B = A`
  deep-copies (an assignable array binding, `loops/081`), but with no write possible the two names
  hold the same cells for their whole lifetime, so they are one array:
  `method_for(A, B) <@> comm-kernel` is packed as `method_for(A, A)` is, and
  `gram(M, N)` with `let N = M` is the same-array gram (`symmetry/154`, `156`).
  The never-written proof is syntactic, module-wide and fail-closed, decided
  before the program is typed, so a write LATER in the source counts. It fails
  when any top-level declaration that names a member -- the root, the alias,
  the alias's source, or any binding or function whose declaration names a
  member (a view, alias, tuple, map or call result derived from one may share
  its storage) -- holds an assignment of any kind (a write to local storage
  counts) or a call through a parameter (an application of a parameter
  annotated as an array is a read, `symmetry/505`), or names a definition that may write
  (one that does any of that, transitively; every expression counts, a lambda
  parameter's default included, `symmetry/160`). A name of another module
  counts as its declaration there does, and what that names in turn, through
  further imports too: `stats.mean` writes nothing, so a kernel that calls it
  keeps the alias (`symmetry/371`, `372`, `multifile/392`, `393`), and an import
  that writes a `mut` parameter, its own module's state, or calls a function
  passed to it makes `B` a copy (`multifile/394`, `395`). Across an import the
  proof is stricter: every call and kernel must name its callee (a declared
  function, a lambda written there or bound to a name nothing reassigns, an
  operator; `multifile/539`, `540`), any other value of another module
  must be plain data (numbers, or an array of them), a parameter pack counts as
  a write, and so does code that is no Blade source of the program (a provider,
  a built-in module). A root that may share what it names -- a call, or a
  `|> compute` of anything but a map -- adds its whole reach (the arguments, the
  callee and everything they name), which must be never written too
  (`symmetry/155`: `id1(X)` hands back `X`'s cells, with or without
  `|> compute`). The reach is followed into other modules through their
  functions, and everything there that names one of those functions must write
  nothing either (`multifile/537`, `538`); a reach that reads an array of
  another module is refused, since what writes that array is judged there. The proof also fails when another
  module of the program imports this one. `blade plan` records every judged
  alias, `[alias-identity v1] B: applied [...]` or `declined -- <first failed
  condition>`. Identity is a language fact: `BLADE_TRANSPOSE_ELIDE`, which
  decides whether `B` also SHARES `A`'s storage (the read-only alias plan, whose
  own never-written proof this one is stricter than), never changes it -- every
  lane reads each operand by position, so a packed product over two equal
  copies is the same value. Because the proof is module-wide, the output TYPE of
  `method_for(A, B)` can change when an unrelated declaration naming `A` gains a
  write (plan §2.6: accepted, fail-closed, recorded).

Everything else keeps its own identity: an alias that is `let mut`, ascribed,
or of another module's binding, an alias bound inside a block or a function
body (a forcing copy, §10.2), a use inside a lambda or function body, a stored
alias some declaration may write (`symmetry/150`, `155`), and the parameters of
a helper (`f(A, A)` over `f(x, y)` stays dense). LANGUAGE CHANGE, P1 of
`docs/plans/plan-identity-transpose-compute.md` (§2.1, the deferred class first,
the stored alias second); before it an alias of a deferred map was a different
array here (dense), contradicting §10.2, and so was a never-written stored
alias. Corpus `symmetry/149`-`153` and `155` are the cases this does not
change and the fail-closed edges (`149`'s helper is now packed by the
sharing-partition rule below).

**Sharing-partition instances** (`docs/plans/plan-identity-transpose-compute.md`
§2.2, LANGUAGE CHANGE, no knob). Inside a function body the parameters are the
arrays a CALL passes, so the identity groups of the body depend on the call. A
declaration is IDENTITY-SENSITIVE when its body holds an application whose
kernel declares `comm` / `anticomm` groups (or is a `reynolds` kernel, or a
named kernel), a `gram`, or a call of an identity-sensitive declaration at its
relevant positions, with two or more distinct array PARAMETERS as bare
operands there; those parameters are its RELEVANT ones. A call of it is
specialized on the normalized SHARING PARTITION of its relevant arguments --
classes numbered in first-occurrence order, two arguments in one class when
they are identical in the sense above (the same array, members of one alias
class, or structural views with one summary; an argument that is neither a
bare variable nor such a view is its own class) -- in addition to its
ordinary type instance. The all-distinct
partition is the declaration itself; any other partition is an INSTANCE of it,
checked with each relevant parameter carrying its class's identity, so
`function f(x: T^1, y: T^1) where comm(x, y) = method_for(x, y) <@> lambda(a,
b) where comm(a, b) -> a * b |> compute` called `f(A, A)` is the instance over
`[0,0]`, packed `SymIdx<2, I>` and triangular, while `f(A, B)` is dense (the
argument types are identical; the result types are not). Only the partitions a
program encounters are made (at most Bell(k) for k relevant parameters), keyed
by the partition, never by a root or a caller's name; an identity-insensitive
declaration keeps its one instance. Transitively, `g(x, y) = f(x, y)` called
`g(A, A)` is g's `[0,0]` instance, inside which `f(x, y)` is f's. Positions
are preserved: `[0,1,0]` licenses no regrouping, so `(A, B, A)` keeps the
adjacent-only rule above (dense in operand order). FAIL CLOSED to the
all-distinct elaboration, recorded by `blade plan` as `[sharing-partition v1]
<f>: declined -- <first failed condition>`: a call through a callable
parameter, a lambda value, a `let` alias of the declaration (reassignable in
its scope) or any unresolved head (no partition is decided); a
recursive declaration; a `static`, `mpi` or `cuda` callable; a parameter pack;
a declaration with array instances (§4.3 arrow parameters, computed reads of
an unnamed axis, a symbolic rank); a relevant parameter that is `mut` or
assigned in the body; a compiler-synthesized declaration -- in particular the
bodies `ad.grad`, `ad.jvp` and `ad.vjp` differentiate, which keep INDEPENDENT
argument slots even at `(A, A)` (§2.4 of the plan: distinct per-slot
cotangents; tied differentiation is written `h(a) = floss(a, a)`); and an
instance that does not check under the shared identities. An applied record
reads `[sharing-partition v1] f: applied [partition [0,0] of (x, y); instance
f__share1: ...]`. Corpus `symmetry/149`, `161`-`167`, `ad-jvp-comb/115`, `multifile/043`.

**Structural views** (`docs/plans/plan-identity-transpose-compute.md`, "What
to implement in Blade" step 1; LANGUAGE CHANGE, no knob; the model is change A
of `proofs/BladeStructuralAB.v`). An operand written as a CHAIN of `transpose`,
whole-array negation and `conj` over a bare variable reads one array through a
coordinate permutation and a payload action. Its identity is the chain's
SUMMARY -- the root, the composed permutation, and whether the cells are
negated, and conjugated, an odd number of times -- never its spelling:

- A NEUTRAL chain is its root. `transpose(transpose(Q, [0, 1]), [0, 1])` and
  `-(-Q)` are `Q` in every identity group, in `gram`'s same-array test and in
  a call's sharing partition, so `f(Q, transpose(transpose(Q, [0, 1]), [0,
  1]))` is the `[0,0]` instance, packed, as `f(Q, Q)` is.
- Two chains with the same summary over one root are one array:
  `f(transpose(Q, [0, 1]), transpose(Q, [0, 1]))`, and three swaps that
  compose to the exchange of axes 0 and 2 beside `transpose(A, [0, 2])`.
- Any other two views are two arrays, as before: `Q` beside
  `transpose(Q, [0, 1])` (the same root under two coordinate maps is not
  exchangeable), `Q` beside `-Q`.
- A module-level plain `let C = transpose(Q, [0, 1])` (no ascription, never
  written) NAMES its view: a chain operand with C's summary over `Q` is `C`,
  so `f(C, transpose(Q, [0, 1]))` shares, and a chain written over `C` is a
  chain over `Q`, so `transpose(C, [0, 1])` is `Q`. The BARE name is keyed
  exactly as a chain over it is, so a neutral chain over a name is that name
  whatever the name holds: the first binding of a view names it, a later
  binding of the same view is that first name (`let D = -v` then
  `let E = -v`: `E` is `D`, and `method_for(E, -(-E))`, `method_for(E, E)` and
  `method_for(D, E)` are one pair space), and a name bound to a neutral chain
  is its root (`let C = -(-v)`: `C` is `v`).
- A plain module-level `let B = C` naming a certified structural view adds
  no operation. It inherits the root, permutation and payload action of
  `C` after its own write check. This composes through any number of
  qualifying aliases. For example, after `let C = transpose(Q, [0, 1])`
  and `let B = C`, the call `f(B, C)` shares, `f(Q, B)` keeps two classes
  for a general matrix, and `f(Q, transpose(B, [0, 1]))` shares again.
  A mutable declaration, explicit type on the copy, or possible write
  prevents this inference. The same orientation determines the samples
  for captured cells in a kernel law (§4), even under a dense result
  ascription. The ascription controls the output layout.

The summary uses what the index type certifies: an antisymmetric group's
transpose is its negation and a Hermitian group's its conjugation, so two of
either cancel. A conjugation over a real element type is no action.
A structural function that the checker erases by returning its operand
unchanged contributes no step. This includes a symmetric group's transpose
and `replicate(n, x)` when the static count evaluates to one. Any nesting
of these around a variable preserves its identity in a loop. A named copy
still needs the same alias checks as a direct copy. Retyping the operand
or producing an array of the same shape supplies no such evidence.
The boundary travels with the typed operand through tuple expansion and
function specialization. Two occurrences of `leaves(T)` have independent
identities, even when passed as a tuple or through a generic call. After
`let P = leaves(T)`, reading `P` twice reads one named value. A checked
identity around either spelling preserves that distinction.
The rule speaks of ONE version of the root, so the root must be STABLE: a
member of a pure deferred alias class, or a stored array of the forms a stored
alias's root has for which the module's never-written proof above holds. A
chain is evaluated where the operand is -- a snapshot -- and a write to the root
between that and the consumer's reads would separate the two, so over any other
root (a written array, a parameter or local of a callable body, another
module's binding) and under a dense ascription the chain keeps an identity of
its own: fail closed, the meaning it always had. The decision is made at
typecheck and no optimizer gate changes it: with `BLADE_TRANSPOSE_ELIDE=0` both
copies of a double transpose are still made and the packed result reads two
equal operands by position. `blade plan` records each judged chain,
`[structural-identity v1] <chain>: applied [...]` or `declined -- <first failed
condition>`, and each module-level binding of a chain under its own name.
Corpus `structural-identity/001`-`021`, `052`, `055`-`060`.

```blade
type I = Idx<2>
let Q: Array<Float64 like I, I> = [[1.0, 2.0], [3.0, 4.0]]
function f(x: T^2, y: T^2) where comm(x, y) =
    method_for(x, y) <@> lambda(a, b) where comm(a, b) -> prodsum(a, b) |> compute
let PDD = f(Q, transpose(transpose(Q, [0, 1]), [0, 1]))
let PTT = f(transpose(Q, [0, 1]), transpose(Q, [0, 1]))
let PQT = f(Q, transpose(Q, [0, 1]))
// EXPECT: PDD = [[5.0, 11.0], [25.0]]
// EXPECT: PTT = [[10.0, 14.0], [20.0]]
// EXPECT: PQT = [[7.0, 10.0], [15.0, 22.0]]
```

**Relative views** (the same plan, step 2, first slice; LANGUAGE CHANGE, no
knob; `proofs/BladeRelativeAction.v`). Two views of one stable array that are
NOT equal can still make a symmetric pair space, when a law of the kernel says
so. `method_for(Q, -Q) <@> k` computes R(i, j) = k(q_i, -q_j). When `k`
declares `comm(a, b)`, is written in the CLOSED KERNEL LANGUAGE below, and the
checker PROVES, bit for bit, that it is commutative (k(x, y) and k(y, x) are
one machine computation) and jointly sign-even (k(-x, -y) = k(x, y), every
sign flip carried exactly by the operations on the way), then k(q_j, -q_i) =
k(-q_i, q_j) = k(q_i, -q_j): R is symmetric cell for cell and bit for bit, so
the two positions are ONE identity group for output storage and iteration and
the result is the packed `SymIdx<2, I>`. `a * b`, `prodsum(a, b)` (read as
the fold of the elementwise product), `2.0 * (a * b) + 1.0` and
`k * (a * b) + abs(a) * abs(b)` with a scalar `k` are such kernels.

The closed kernel language is integer and float literals, the two
parameters, a `let` and its name, a captured SCALAR number, elementwise
`+ - * /`, unary minus, `abs`, and a two-operand `prodsum`. Nothing in it can
fail, force a deferred value or diverge, which matters because half the pairs
are never evaluated: a call, a captured array, an `if`, an index, a fold with
a kernel, an outer `[op]` and a block statement are all outside it, and so is
anything the effect summary says may fail (an integer `/`).

Inside it the two laws are judged more strictly than a claimed `comm` is
(§4), by rules that hold with or without FMA contraction:

- COMMUTATIVE: a product of two operands that are EXACT MIRRORS of each
  other is one multiplication in either order (and one FMA step when a parent
  sum contracts it); a SUM of two exact mirrors is exact over integers only;
  otherwise every operand must be invariant itself. Two operands are exact
  mirrors when one is the other with the parameters exchanged, and, over
  floats, neither holds a sum or difference at any depth: the two are
  different sites of the kernel's code, and a float sum beside a product may
  be contracted at one site and not the other, or round a different product
  (`a * a + b * b` as `fma(a, a, b * b)`). Over integers nothing is rounded.
- JOINTLY SIGN-EVEN: a sign flip passes exactly through an integer or float
  product, a float quotient, a unary minus and `abs`, and through a sum only
  of unchanged terms. A float sum of two sign-flipped terms that cancels is
  +0 under either sign, so `(a + b) * (a + b)` is admitted over integers (a
  wrapping ring) and not over floats; an integer quotient is not sign-odd at
  the minimum integer; a complex product is a sum of products and carries no
  sign law.

The two operands stay two arrays. Every lane evaluates each by position, and
nothing that asks whether two operands hold the same cells is told they do:
`gram(Q, -Q)` is not the same-array gram, and a call `f(Q, -Q)` keeps two
classes in its sharing partition. The rule is the first slice and fails closed
to the dense result everywhere else, with the first failed condition on
`blade plan` (`[relative-action v1] Q, -Q: applied [...]` or `declined -- ...`):

- exactly two operands of a map application, both views of one STABLE root
  (the condition of structural views) under one coordinate map, differing by a
  negation only (a conjugation declines), over plain axes, with the kernel
  consuming the same part of each;
- a declared `comm(a, b)`: structure is declared, and the law is then proved,
  never trusted -- a claim that is only CONSISTENT, or proved only as a
  polynomial identity, is not evidence here, because half the pairs are never
  evaluated;
- a jointly sign-ODD kernel (`a + b`, the pairwise difference q_i - q_j)
  gives an antisymmetric pair space, R(j, i) = -R(i, j). It is stored as the
  strict triangle `AntisymIdx<2, I>` when the whole read contract of that
  type holds, for a kernel of two cells:
  over `Int32` / `Int64` cells the odd law and the negated read are exact,
  and the diagonal k(x, -x) is proved the ZERO POLYNOMIAL in a fragment where
  a polynomial identity is an identity of the machine (integer literals,
  variables, `+`, `-`, `*`, unary minus) -- oddness alone gives a diagonal
  that is its own negation, which the minimum integer is too;
  over `Float32` / `Float64` cells the law is read off the kernel's TREE
  (`+`, `-`, `*`, unary minus, `abs`, `/` by a non-zero literal): its two
  orders differ only in the order of the operands of `+` and `*`, it is
  jointly sign-odd (a sum of two odd terms is odd), its diagonal is an odd
  term plus its exchange, or has such a factor, and BELOW A SUM stand only
  the two cells, literals, and sums, negations and `abs` of them: no product
  or quotient, no capture, no recognized doubling (`x + x`, `a - (-a)`,
  `(a + b) + (b + a)`), over a STORED array (`c * (a + b)`
  and `(a + b) * abs(a * b)` are admitted; `a * a * a + b * b * b` is not).
  For this float rule only, a block may name the final quotient's divisor.
  Every statement must be a simple `let` of a floating literal or an earlier
  such name, optionally negated. The final expression must be a quotient
  by one of those names (possibly negated) in the closed language above.
  For example, `let d: Float64 = 2.0` followed by `(a+b)/d` is judged like
  `(a+b)/2.0`. A name can occur in both the numerator and divisor.
  Resolving signed literals by binder preserves every unary minus and
  gives the same decision as writing the literal at each use, independently
  of the general inlining budget. The nonzero test still applies. Captures,
  computed divisors, mutable declarations and other statements do not
  qualify. The effect check sees the whole original block.
  A deduced antisymmetric result over floats is not required to reproduce
  the dense form at the ulp level, but no bound on a rounding error is a
  guarantee where a kernel cancels: next to the diagonal two evaluations
  that differ by an ulp of their terms can differ by more than either
  result. So the rule admits only what needs no error analysis. No
  association is moved and nothing is cancelled (`((a + 1e308) + b) - 1e308`
  is x + y over the reals and overflows on the diagonal; `(1 + 1e16) - 1e16`
  is not `1 + (1e16 - 1e16)`); no divisor reads a parameter or can be zero,
  where the sign of a zero would become the sign of an infinity; and the
  kernel as written holds no product that feeds a sum. What is PROVED
  (`proofs/BladeFloatMirror.v`, an abstract model whose IEEE hypotheses are
  assumed: `plain_antisymmetric_cell`, `plain_diagonal`): evaluated as
  written, the kernel's value at (q_j, -q_i) is the negation of its value at
  (q_i, -q_j), up to the sign of a zero (a cancelled sum is +0 under either
  sign), at every input; and its diagonal value is a zero, or not a number
  where an intermediate overflows (`0 * inf`, `inf - inf`: no Blade value;
  the triangle reads 0). What is NOT proved is what a build does: inside
  the kernel, a compiler that finds a doubling may fuse it, which differs
  from the kernel as written only where the doubling overflows; and at the
  kernel's edges, a product that stands above the kernel's sums can be fused
  into an addition of the consumer, and a product computed outside can reach
  the kernel's sum if a build forwards it through a stored cell. One of the
  packed and dense forms may then fuse where the other does not: rounding
  differences at one or more contraction sites, which arithmetic after them
  can magnify,
  exactly as between two builds of the dense program itself (reflection only
  negates a stored value). A sum of products
  stays dense until such a kernel can be evaluated with contraction off. The
  symmetric (even) law above keeps its exact judgment. Otherwise the result
  is dense;
- a kernel in the closed language that the effect summary also finds unable
  to fail, with no `cuda` or `mpi` strategy;
- no dense ascription at the boundary (which keeps the generic elaboration).

A deferred map with an inline operand (`let A = method_for(v, -v) <@> k`, no
`|> compute`) computes that operand at the map's binding; every reader of the
map, a kernel nested in a kernel included, reads that one value. Corpus
`structural-identity/022`-`039`, `050`, `051`.

```blade
type I = Idx<3>
type J = Idx<2>
let Q: Array<Float64 like I, J> = [[1.0, 2.0], [3.0, 4.0], [5.0, 6.0]]
let R = method_for(Q, -Q) <@> lambda(a, b) where comm(a, b) -> prodsum(a, b) |> compute
let D: Array<Float64 like I, I> = method_for(Q, -Q) <@> lambda(a, b) where comm(a, b) -> prodsum(a, b) |> compute
let G = gram(Q, -Q)
let v: Array<Int64 like I> = [1, 2, 5]
let A = method_for(v, -v) <@> lambda(a, b) where comm(a, b) -> a + b |> compute
let f: Array<Float64 like I> = [1.0, 2.5, 4.0]
let F = method_for(f, -f) <@> lambda(a, b) where comm(a, b) -> a + b |> compute
// EXPECT: R = [[-5.0, -11.0, -17.0], [-25.0, -39.0], [-61.0]]
// EXPECT: D = [[-5.0, -11.0, -17.0], [-11.0, -25.0, -39.0], [-17.0, -39.0, -61.0]]
// EXPECT: G = [[-5.0, -11.0, -17.0], [-11.0, -25.0, -39.0], [-17.0, -39.0, -61.0]]
// EXPECT: A = [[-1, -4], [-3], []]
// EXPECT: F = [[-1.5, -3.0], [-1.5], []]
```

**Private mirrors** (the same plan, steps 3 to 5; NOT a language change: no
type, diagnostic or interpreter result depends on it; gate
`BLADE_PRIVATE_MIRROR`; `proofs/BladeStructuralAB.v` `b_forward`, `b_exact`,
`b_context`). A declared dense layout fixes the layout and the elaboration
(next paragraph): every pair of `let G: Array<Float64 like I, I> =
method_for(Q, Q) <@> k |> compute` is evaluated. Where which pairs are
evaluated is not observable, the compiled lanes evaluate the inclusive
triangle and reconstruct the declared layout. Three judgments, each on its
own:

- THE LAW (the values). The two operands are one array, equal views of one
  stable root, or a stable array beside its negation (written inline, or
  through a name that holds it: `let N = -Q`), and the pair space is
  symmetric bit for bit by the proofs of relative views: a declared
  `comm(a, b)`, the closed kernel language, a kernel that cannot fail or
  write, exact commutativity, and for the negated pair exact joint
  sign-evenness. A law that is only claimed certifies nothing: the claim
  licenses the canonical evaluation of a packed result, and the declared
  dense layout declined it.
- THE TRAVERSAL (the schedule). The kernel returns a scalar and takes one row
  of each operand; the operands are matrices read in storage order (a
  transposed view declines), so each row is one contiguous run; the kernel
  reads its rows only as whole operands of a `prodsum`; and the row length is
  a compile-time constant with enough kernel arithmetic per pair: 32 cells
  for one array twice, 128 for an array beside its negation. The triangle is
  produced in forward streams. The dense layout comes from the existing
  compact-to-dense conversion (`decompact`), a mirror fill: the stored half
  of each dense row is copied forward from its packed row, and the mirrored
  half is copied out of the dense upper triangle in tiles -- the one stream
  that is not forward, admitted as the language's own conversion and paid for
  by the work threshold. Each threshold is where its case was measured to
  win in both compiled lanes, never where the algebra first allows it
  (`knob-notes.md` has the tables).
- THE OBSERVATIONS. The application is COMPUTED (an uncomputed dense map has
  no storage and borrows its operands; a triangle would be a snapshot) and is
  the whole value of a top-level binding or the whole return of a declared
  function (its triangle is freed before the return). The typed tree keeps the dense
  application, and the interpreter evaluates every pair wherever the
  mirrored node is still the one the selection made (a later pass that
  rewrites it further hands the interpreter that pass's form: the same
  value, without this independent comparison), so `blade test interp`
  compares every pair against the triangle and `blade test opt-diff`
  compares the two compiled forms. In the reproducible build the two are
  identical bit for bit; in the default build each cell is a licensed fold in
  either form, as it is between the packed and dense spellings of one pair
  space.

`blade plan` records `[private-mirror v1] Q, Q: applied [Result ...; Storage
...; Partner ...; Read ...; Production ...; Conversion ...; Work ...]` or
`declined -- <first failed condition>`. Corpus `structural-identity/040`-`049`,
`053`, `054`.

```blade
type I = Idx<3>
type J = Idx<128>
let Q: Array<Float64 like I, J> = method_for(range<I>, range<J>) <@> lambda(i, j) -> Float64(i) + 1.0 + Float64(j % 2) |> compute
let G: Array<Float64 like I, I> = method_for(Q, Q) <@> lambda(a, b) where comm(a, b) -> prodsum(a, b) |> compute
let g21 = G(2, 1)
// EXPECT: G = [[320.0, 512.0, 704.0], [512.0, 832.0, 1152.0], [704.0, 1152.0, 1600.0]]
// EXPECT: g21 = 1152.0
```

**Declared signatures and ascriptions** (plan §2.3, LANGUAGE CHANGE). An
explicit annotation fixes the externally visible layout AND the elaboration at
that boundary. A declaration with a declared ARRAY return type (a concrete
array, a `T^k` caret with k ≥ 1, or a tuple holding one; a declared scalar or
element variable such as `-> Float64` or `-> T` fixes no layout) is not
specialized on its sharing partition: `function make_g(a, b)
-> Array<Float64 like I, I> = gram(a, b)` called `make_g(A, A)` stays dense
with the generic declaration's cells and bits (`declined -- the declared
return type fixes the layout ...`), and its BODY is elaborated to the declared
layout by the ascription rule below (a body `f(x, x)` under a declared dense
return keeps f's generic call); an UNANNOTATED helper infers its layout per
instance. A `let` with a DENSE array ascription whose value the ordinary
elaboration does not meet -- `let P: Array<Float64 like I, I> = method_for(A,
A) <@> comm-kernel |> compute`, `gram(A, A)`, a call the partition would
specialize -- is elaborated with every operand at the value's own level a
distinct array (kernel bodies are not that boundary), so it is accepted and
dense (it was BL3001); a `SymIdx` ascription stays accepted and packed, and a
value the ordinary check accepts is untouched. Corpus `symmetry/164`, `165`,
`167`.

```blade
type I = Idx<3>
let A: Array<Float64 like I> = [1.0, 2.0, 3.0]
let B: Array<Float64 like I> = [4.0, 5.0, 6.0]
function f(x: T^1, y: T^1) where comm(x, y) =
    method_for(x, y) <@> lambda(a, b) where comm(a, b) -> a * b |> compute
let PAA = f(A, A)
let PAB = f(A, B)
let D: Array<Float64 like I, I> = f(A, A)
// EXPECT: PAA = [[1.0, 2.0, 3.0], [4.0, 6.0], [9.0]]
// EXPECT: PAB = [[4.0, 5.0, 6.0], [8.0, 10.0, 12.0], [12.0, 15.0, 18.0]]
// EXPECT: D = [[1.0, 2.0, 3.0], [2.0, 4.0, 6.0], [3.0, 6.0, 9.0]]
```

This rule is proved SOUND and proved NOT OPTIMAL for non-adjacent repeats
(proofs.md §Attain: `surface_comm_optimal`, `aba_beats_surface_rule`,
`aba_orbit_count_forced`): the licence group H ∩ Stab of §11.2 is defined by
array identity alone, so `(A, B, A)` under a kernel commutative in its first
and third positions has orbit count n·C(n+1, 2), which a program that
reorders the positions attains, where this rule stores n³. The rule is optimal
exactly when the identity groups have pairwise distinct names. The compiler
implements this rule (decision D9 of `docs/plans/plan-paper-1-comoment.md`,
2026-10-12): a non-adjacent repeat is stored dense in operand order and earns a
BL4010 advisory naming the adjacent spelling (`tests/corpus/symmetry/077`–
`079`). Until then it took the by-name quotient silently and typed the output
with the group axes concatenated, (A, A, B), so source-order subscripts read
the wrong cells (`docs/research/orbit-work-measurements.md` §4). Presenting
the by-name quotient in source axis order — the optimal count without the
reorder — needs a position-permuted storage layout and is the open
optimization, not a semantics question.

### 8.4 Output type deduction

Given `object_for(kernel) <@> (A₁, ..., Aₙ)` with `kernel(a: Poly<T^k>) -> T^m`:

1. **T-dims**: last k indices of each input; must be compatible across inputs.
2. **Identity groups**: partition inputs by neighboring syntactic identity.
3. **S-dim contribution per group of arity g** over per-array S-dim index
   types (I₁, ..., I_s):
   - no `comm` or g = 1 → the group's S-dim types repeated g times (dense);
   - `comm` and g > 1 → **`SymIdx<g, I₁ × ... × I_s>` over the compound
     S-tuple**: the g whole index *tuples* are interchangeable. When s = 1
     this is the familiar `SymIdx<g, I₁>`. The record carries its factors:
     the type prints and parses as written here, can be ascribed back
     (`let H: Array<Float64 like SymIdx<3, <Idx<M>, Idx<N>>>> = ...`), is
     nominative in them (an unrelated `SymIdx<3, P>` of the same extent is
     refused), and is read per dimension or by flat compound position (§3.2).
4. **Concatenate** group contributions in order (concatenation, not
   broadcasting).
5. **T-dims of output**: from the kernel's `T^m` (and `tdim` spec). Their
   lengths are those of the row the kernel's body returns: a row it is handed,
   an array it captures, or a map over one of them, static or known only at run
   time. A row that can have one of two lengths, or whose length the body does
   not show, is refused (BL7004).
   A kernel whose RETURN carries a compact group (`SymIdx` / `AntisymIdx` / `HermitianIdx`
   T-dimensions) is refused in an application WITH AN OUTER ITERATION DIMENSION, BL4004
   (S >= 1, or a co-iteration -- a `method_for` row map, an `object_for` whose kernel takes
   only a trailing block of its operand): every S-cell would hold its own packed pool -- a
   grouped compact output, which is not built (gap G67). A ZERO-LEVEL application (§7.2
   "Zero S-dimensions": an `object_for` whose kernel takes every operand whole) has no outer
   cell: `object_for(group_h) <@> jg` IS the call `group_h(jg)` and returns its packed array --
   lowered to that call at typecheck, before the refusal and before any lane. The same function
   called directly (`let h = group_h(jg)`) returns its packed array as usual. The supported
   spellings for the refused shape store a dense cell (the callee ends in `decompact(h, 0)`) or
   write the flat map over every axis (`method_for(range<G, P, P>) <@> lambda(g, a, b) ->
   prodsum(x(g, a), x(g, b))`). Corpus symmetry/142 and 175 (the refusal and its span: a row
   map, an `object_for` with one outer level), 143 (both spellings), 144 (the direct call), 174
   (the zero-level application, the direct call's value in every lane), 176-177 (its first failure).

**Correction vs v10 §10.9.** v10 step 3 emitted `SymIdx<g, extent>` *per
S-dimension* (e.g. `(A, A)` over `Array<M, N, T>` → `SymIdx<2,M>, SymIdx<2,N>`,
"(g!)² speedup"). That is unsound: with one identity group, only the
**diagonal** action — permuting whole argument tuples (mᵢ, nᵢ) — leaves the
output invariant; permuting one dimension's indices independently does not
(refuted constructively; and no per-dimension product layout can losslessly
store the joint-symmetric output at all: strict counting inequality
∏ⱼ C(nⱼ+r−1, r) < C(∏ⱼ nⱼ + r − 1, r)). See §12.5 and proofs.md
§Core/§Counting.

Correct examples (the input arrays and kernel results in these sketches
have element type `Float64`; the examples illustrate index structure):

```blade sketch
// Self-covariance, 1 S-dim: unchanged
object_for(cov) <@> (A, A)      // A : Array<Float64 like Idx<N>, Idx<Time>>
// Output: Array<Float64 like SymIdx<2, N>>

// Multi-dim S-space: JOINT symmetry over compound tuples
object_for(comoment) <@> (A, A, A)   // A : Array<Float64 like Idx<M>, Idx<N>>
// Output: Array<Float64 like SymIdx<3, <Idx<M>, Idx<N>>>>
// Speedup: 3! = 6× (joint), NOT (3!)² = 36×

// Distinct groups multiply
object_for(k) <@> (A, A, B, B)  // A over Idx<M>; B over Idx<K>; comm within groups
// Output: Array<Float64 like SymIdx<2, M>, SymIdx<2, K>>
// Speedup: 2! × 2! = 4× — product across GROUPS, never across one group's dims
```

At r = 2, per-dimension product-*structured* storage is recoverable via the
Cauchy split (§12.5); it does not change cardinality or this typing rule.

### 8.5 Elementwise operators over compact operands: the sign-character rule

A compact class stores one simplex and reconstructs the rest through a mirror
involution on the VALUE: identity for `SymIdx` (character +1), negation for
`AntisymIdx` (character −1). An elementwise operator `L op R` over two compact
operands on ONE index space (same rank, same base) therefore has a result
class fixed by the characters, not by the operands' class names:

| op | operand characters | result |
|----|--------------------|--------|
| `*` | multiply | `A * A`, `S * S` symmetric and `A * S`, `S * A` antisymmetric |
| `/` | equal characters | `A / A`, `S / S` symmetric, including the evaluated diagonal |
| `/` | mixed characters | `S / A` dense. `A / S` antisymmetric only for known floating or complex elements, otherwise dense |
| `+`, `-` | equal characters keep theirs | `A ± A` antisymmetric, `S ± S` symmetric |
| `+`, `-` | mixed | `A ± S` has no mirror law: DENSE |
| `%`, `^`, comparisons, logicals | respect no sign law | DENSE |

`S / A` is sign-odd, but its diagonal
is `s / 0` (inf/NaN, BL8013 for integers), which a strict class would store as
0 — it is DENSE, so the diagonal is computed.

Integer `A / S` also needs every cell. At the minimum signed integer, negating
before division by two and negating afterwards give opposite answers. For
unsigned integers the negation wraps before division. And a zero divisor
on the diagonal must still raise BL8013. An unresolved element type takes
the dense route because it may later be instantiated with an integer.

Only `A ± A` and `S ∘ S` keep the operands' record, so only they co-iterate
the stored cells (§6.1's zip). Every class CHANGE is a gather over the
result's own range — `range<SymIdx<r, I>>`, `range<AntisymIdx<r, I>>` or the
dense `range<I, ..., I>` — reading each operand by logical subscript, so each
read applies its own mirror and the antisymmetric zero diagonal. `R * R` is
therefore a `SymIdx` array whose diagonal is stored (0 · 0 = 0):

```blade
let A = [1.0, 2.0, 4.0]
let R = method_for(A, A) <@> lambda(x, y) where anticomm(x, y) -> x - y |> compute
let S = R * R
let s10 = S(1, 0)
let total = reduce(reduce(decompact(S, 0), (+)), (+))
// EXPECT: s10 = 1.0
// EXPECT: total = 28.0
```

Before this rule `R * R` zipped the strict cells and kept the antisymmetric
class, so every mirrored read came back negated (`s10 = -1.0`, `total = 0.0`)
in all three lanes alike; `A ± A` was refused (BL4015) and `A ∘ S` refused
(BL3999). A WRITTEN co-iteration over antisymmetric operands,
`method_for(zip(R, Q)) <@> k`, keeps the strict record, so it is certified by
the kernel's JOINT sign parity — every operand reads the same mirrored cell, so
they flip together: `a + b` is jointly odd (accepted), `a * b` jointly even
(refused BL4015; the result is symmetric). The unary forms (`R + 1.0`,
`abs(R)`, `R ^ 2.0`) keep their BL4015 refusal: a map's iteration is the
input's strict simplex, which has no diagonal to write (decompact first).
Corpus symmetry/096–101 pin each row.

## 9. Dimensional Currying

Arrays are functions; indexing is partial application; each application peels
exactly one dimension at the type level (`promote<T, r> → promote<T, r−1>`).

- **Cache optimality by construction**: with outermost-slowest layout, curried
  access at each loop depth touches contiguous memory; a cache-pessimal
  traversal is not expressible — it is a type error (cf. dimension-alignment
  diagnostics, §11.4).
- **Vs slicing**: `A(i)` is a contiguous pointer with a reduced-rank type, not
  a strided view of the same type.
- **Fusion enabler**: `(loop <@> f) <&!> (loop <@> g)` hands both kernels the
  same curried arrays at each depth — fusion at iteration level, no
  materialized intermediates, because partially-curried arrays of equal depth
  share types.
- **Symmetry composability**: currying (type-level rank reduction) is
  orthogonal to canonicalization (coordinate transform, §12.2); symmetric
  arrays curry to dependent-bound remainders.
- **Sparsity**: Blade is not a sparse-tensor system; `<|:>` plus partial-depth
  allocation provides user-managed sparsity without sparse formats.

## 10. Combinator Algebra

### 10.1 Core

```
(<@>)  : MethodLoop × Function → Computation | ObjectLoop × A* → Computation
(>>=)  : Computation α × (α → Computation β) → Computation β     // monad laws hold
pure   : α → Computation α
(<$>)  : (α → β) × Computation α → Computation β                  // f <$> c ≡ c >>= pure ∘ f
(|> compute) : Computation α → α                                  // trigger evaluation
```

**When a kernel's parameter is bound.** A parameter holds the value its cell
has when the kernel's own loop level reaches it, and keeps it while the body runs:
a write inside the body does not change a scalar parameter. In a map over several
arrays, `method_for(A, B) <@> lambda(a, b) -> ...`, an outer parameter is bound
once per cell of ITS OWN level, not once per cell of the result: `a` is read once
for each cell of `A`, before the cells of `B` are walked, and what the kernel
writes into `A` meanwhile shows only when the next cell of `A` is read. Operands
walked together (`zip`) are bound together.

A generic function (a `T^0` or unannotated parameter, a `Tuple<N>`) named as
the `f` of `f <$> c` is an instance at c's cell type, as it is as the kernel of
`method_for(c) <@> f`: two stages may use one declaration at two types. Each
generic part of a composition `f >> g` is an instance too.

The cells of `f <$> c` are what f returns, as for that map: a number with the
unit f's body computes from the cell's, a tuple, a struct. An f that returns an
array for a cell makes the row map `method_for(c) <@> f`: the array's axes come
after c's.

A `<$>` stage over an UNCOMPUTED guard or choice is accepted only where the laws
of 10.4 and the stage over the computed value give the same cells: §10.4, "A
stage over an uncomputed guard or choice" (BL4022).

#### Scoped algebra (experimental)

`p |> algebra` (also `algebra(p)`) requests local polynomial analysis of
a deferred numeric map. A user binding named `algebra` shadows the builtin.
Place the marker before materialization or consumption. Scalar answers,
stored arrays and composed-object applications are outside this first
surface. For body-local or effectful maps, put the marker at the original
definition to avoid duplicating a forced binding. The request has no runtime
value of its own.

```blade
let v: Array<Int64 like Idx<3>> = [3, 7, 11]
let p = method_for(v) <@> lambda(x) -> (x + 7) - 7 |> algebra
let total = reduce(p, (+))
// EXPECT: total = 21
```

The marker preserves the inferred axes, units, layout, borrowing and forcing
rules of the original map. Typechecking and source iteration diagnostics
precede optimization. One region treats another map's output as an input
cell. Repeating the marker on the same map is idempotent. Work is bounded
per kernel. See `BLADE_ALGEBRA` in [the knob notes](reference/knob-notes.md).
Automatic work may decline on exhaustion. An explicit request reports a
limit at the source even if automatic optimization is off.

The marker is a request for work, as `|> compute` is, and never a change of
meaning for integers. The proof fragment is addition, subtraction,
multiplication and negation over parameters and numeric literals. Other
operations remain opaque. Normalization establishes identities. Emission
keeps the source when a cheaper permitted expression is unavailable.

Integer rewrites give the bits of the written program (integers wrap), in
every build, the reproducible one included:

- Under a full additive reduction over a complete strict pair orbit,
  mirrored odd terms cancel and the diagonal still contributes the kernel at
  zero. This needs no marker. A row alone has no such permission.
- An identity inside one cell is rewritten on request only. Without the
  marker it is analysed and left to the compiled lanes, which fold it.

Separable products can produce advice but never change the requested
traversal.

**Floats are provisional.** No floating-point rule of this section is part
of the arithmetic contract of §2.4 yet. The experimental build rewrites a
float cell only under the marker, only over integral-valued inputs with a
bound read from literal arrays, and only to an existing input or to the even
terms of a complete antisymmetric pair fold (the marker on the inner map).
Reproducible evaluation vetoes it. The rules that are to replace it, and how
compensated arithmetic is kept, are in
[the plan](plans/plan-indexed-algebra.md#rulings-and-direction-2026-12-25).
`blade plan` reports every decision independently of the backend schedule.
This gives no promise of global optimality or correctly rounded sums.

### 10.2 Parallel and product

```
(<&>)  : Computation α × Computation β → Computation (α × β)
(<&!>) : same-MethodLoop computations → fused Computation
(<*>)  : MethodLoop × MethodLoop → MethodLoop
```

- `<&>` fuses isomorphic loop *prefixes* automatically (fusion depth §14.3),
  then splits.
- `<&!>` demands full fusion; restricted to computations from the same
  MethodLoop (ObjectLoop fixes S-dims only at application, so structural
  identity can't be verified).
- A chain is FLAT (owner ruling 2026-12-20): joining concatenates legs, so
  `c₁ <&> c₂ <&> c₃` is `Computation (α × β × γ)`, the 3-tuple of its legs, not
  the pair `((α × β) × γ)` the binary operator would build. A leg whose type is
  a tuple, a join named and joined again (`let j2 = a <&!> b; j2 <&!> c`),
  contributes its components; any other leg is one component. So a bound
  join prints `(σ₁, σ₂, σ₃)`, `j[k]` is leg k, and a pattern matches it by its
  width (§2.8).

**Reduction join.** `<&!>` also joins REDUCTIONS, not only maps:

```
object_for(<&!>) <@> (r₁, …, r_k)   :  Reduction σ₁ × … × Reduction σ_k → σ₁ × … × σ_k
reduce([r₁, …, r_k], (<&!>))        :  the same, as an associative join chain
```

where each `rᵢ` is `prodsum(x₁ .. x_m)` or `reduce(c, op[, init])`. Each leg
normalizes to its `(traversal, fold, seed)` triple, the traversals fuse into one
nest, and the legs accumulate side by side — so a join is the shared-fold
terminal generalized to a fold PER leg. Unlike the map form, the legs need not
come from the same MethodLoop: they must only agree on the joint index space
(equal rank, and equal extents where statically known), because a reduction
writes no cells and so has no output shape to reconcile. FAILURE: the reference
reading visits the joint cells in ascending order and, within a cell, first
evaluates the SHARED named producers (a deferred map several legs spell,
and every leg's deferred operand) in first-use order, then runs the legs in
leg order. When a leg or a shared producer can fail, the join fails at its
statement; which failing cell, producer or leg is reported is not specified
(§2.4).

Legs referring to the same **named deferred** computation evaluate it once per
joint cell; the name is the declaration, whether it stands in an operand slot
(`prodsum(e, v)`) or is a leg's own traversal (`reduce(e, (+))`) -- the leg
folds the shared cell, not a second evaluation. A shared map that itself reads
ANOTHER deferred map is joined the same way: the inner map is evaluated
privately at the join's statement, and neither map prints because the join
read it. (The once-per-cell count is the
join's VALUE semantics. It was never stated for effects, and since gap G43 the
language refuses a leg that writes observable storage (§5.2) rather than
specify an order for its writes -- a new restriction, not restored semantics;
a NAMED writing map is not such a leg when it has another reader, see the next
paragraph.) One leg is the identity (a scalar, not
a 1-tuple); zero legs has no index space and is refused. Both spellings are
pinned in `tests/corpus/`; note that `object_for(<&!>) <@> (c₁, …, c_k)`
over deferred MAPS keeps its existing reading (n-ary map fusion answering k
arrays) — the legs, not the operator, say which join is meant.

**What a join evaluates before its cells (decision G601).** The legs are taken left to right. For each leg its
range bounds are evaluated, the start before the end, and then its seed. A range that several legs share, under the
name of the map over it, is read once, at the first of them. The traversal comes after all bounds and all seeds.
A bound or a seed may write, and its writes keep that order; a leg whose kernel writes stays refused. The one seed
of a fold over a fused tree, `reduce(p <&!> q, op, s)`, is an argument after the tree and follows all bounds; there
the seed may write and a bound may not (BL4005). A map that only joins read, bound in a function or lambda body, or
one at module level whose bounds write, waits for the join only where that cannot be seen. Where a bound, a seed or a
statement before the join writes what the map reads, the map is evaluated at its binding, as it is when anything else
reads it. A map of module level that writes nothing waits by the borrow rule below, so such a write is refused (BL4005).
Lengths only the run knows are compared before the first cell (BL8011).

```blade
let mut order: Int64 = 0
function note(v: Int64) -> Int64 = { order = order * 10 + v; v }
function sums() -> (Int64, Int64) =
    object_for(<&!>) <@> (reduce(method_for(0..note(3)) <@> lambda(k) -> k, (+), note(1)),
                          reduce(method_for(0..note(3)) <@> lambda(k) -> k * k, (+), note(2)))
let s = sums()
let seen = order
// EXPECT: s = (4, 7)
// EXPECT: seen = 3132
```

**Effectful named computations (gap G45).** A `let` bound to a map
(`L <@> k`, an `object_for` application) whose evaluation WRITES observable
storage (§5.2: its kernel, a callee, or a named deferred producer it reads
assigns outside itself) is evaluated ONCE, COMPLETELY, at its definition, in
ascending storage order -- exactly as `|> compute` would evaluate it -- in
every scope: module level, a top-level block, a function body, a lambda body.
Every later read (each of several folds, a view, a print, a join leg through
an alias) reads the stored cells, so the number and order of the writes do not
depend on where the program puts the `let` (extracting a block into a function
changes nothing), on how many consumers read it, or on which lane runs it. A
map whose evaluation writes nothing keeps the deferred reading (it runs where
it is read, fused into its consumer): its evaluation count is unobservable.
The one exception is the join's sharing declaration above: a writing map whose
ONLY readers are the operand slots of reduction joins stays deferred, and the
join refuses it (BL4005) -- write `|> compute` to share the stored cells. A
value-keyed WRAPPER over arrays -- a `<|>` choice or a `<|:>` fallback --
obeys the same rule (gap G50): bound by a `let` and writing, it is evaluated
once, completely, at its definition, in every scope, and its folds read the
stored cells; a pure one stays deferred at module level and in a top-level
block (it is stored where a fold or another eager consumer first reads it)
and is stored at its let in a function or lambda body, where a map is too. A
join whose only reads of a writing wrapper are its operand slots is refused
the same way. The computation wrappers `guard` and `sequence` keep the
deferred protocol. Pinned by `loops/494`, `497`, `518`-`527` in every lane
(`526`, a fallback, in the C++ lane and the interpreter: the LLVM lane has no
`<|:>`).

**Aliases and printing of deferred maps (gaps G60, G75).** A pure deferred
map (one that writes nothing, so it keeps the deferred reading above) is
evaluated where a FORCING USE of it executes: a positional read, an eager
array operation (`sort`, the set operations, `group_by`, an array or struct
literal that holds it whole, `[g, a]` or `P { v = g }`, ...), a call
argument, or `|> compute`. An EXTENT or RANK read (`extents(g)`, `rank(g)`, a range bound
`0..extents(g)`) is not a forcing use: it reads the static shape the map's
type carries and evaluates nothing (gap G218; a cell-for-cell map whose extent
is known only at run time -- a map over a compound, a co-iteration, a chain of
such maps -- reads it from its first operand, gap G234; any other
run-time-shaped map, a range with a run-time bound among them, is still forced
there). A fold, a map or a join over it FUSES instead and forces nothing (a
full fold `reduce(g, k, s, axes = n)` of a deferred scalar-cell map included,
named, `loops/880`, or written in place, `loops/1510`), and a member of a tuple value evaluates a COPY (below).
Its evaluation count is unobservable, so a program observes exactly two
things: the STATEMENT its failure belongs to -- the one that executes its first
forcing use -- and WHETHER it prints.

A CALLABLE BODY READS PRIVATELY. A named function, a lambda and a block-local
function behave identically aside from naming, in a call and in a kernel slot
(a map or fold kernel, a join leg, a composition or `<$>` stage, a `sort` or
`group_by` key): `let h = lambda(q) -> e` and `function h(q) = e` give the
same values, print set and failing statement, and so do `<@> f` and
`<@> lambda(x) -> f(x)`. A deferred module map, or a map local to a top-level
block, that a callable body uses is evaluated PRIVATELY where a call, or a
traversal's cell, EXECUTES the use. Nothing is forced where a closure is
formed or at a traversal's start, and the use never makes the map print. So an
uncalled callable forces nothing; a use in an untaken arm of a called one, or
in a kernel over zero cells, does not fail; a use that executes and fails
fails the statement that executed it (the call, or the traversal whose cell
ran the kernel). A use OFF the body's spine -- an arm, a `match` case, a
short-circuited operand, a guarded step -- is evaluated inside its branch; one
the compiler cannot place there is refused (BL6002) rather than forced outside
it. A callable that returns such a map whole returns its cells, evaluated
privately, but the borrow walk follows the result back to the map: a binding of
the call is a view of `g`, so writing through it (with `function fr(q: Int64)
-> Array<Int64 like I> = g`: `let mut a = fr(1)`, then `a(0) = 100`) is refused
as a write through a deferred map (BL4005, "a write through `g`"), while
`let mut a = fr(1) |> compute` is a writable copy and the write leaves `g`
unchanged (gap G390). A tuple member holding such a map is evaluated at the
tuple's construction (below). A map bound INSIDE a function or lambda body is not
deferred: it is evaluated at its binding. THE PRIVATE MEMO: an implementation
may keep ONE evaluation of a map for all its private uses where the borrow
rule (below) already guarantees that nothing the map reads changes between its
binding and its last use. A map whose whole evaluation cannot fail (and reads
only stored arrays and other such maps) is kept EAGERLY: evaluated once at its own binding, every
use then a read of stored cells; a map that may fail is evaluated at its first
executed use, so it fails only where a use executes. A map that walks arrays
together compares their lengths first (BL8011), so it can fail unless they are
proved equal: by literal extents, or because one array, or one range, gives all
of them their length. The memo is never
observable -- no value, print set or failing statement changes with it -- and
its one cost is that an eager map is evaluated once even when no use of it
executes (an uncalled function, an untaken arm); `blade plan` records where it
applies and in which fill mode (rule `private-memo v1`, `fill mode eager` /
`lazy` / `locked`) and `BLADE_PRIVATE_MEMO=0` turns it off. A fold form
that walks a STORED pool (the orbit-class fold and the ordered orbit scatter
over compact storage, features.md 16.1) is not taken over a deferred map a
kernel reads -- the walk reads it privately, cell by cell, and `blade plan`
records the decline ("the compact array is a deferred computation (no pool to
walk)"); write `let s = g |> compute` and walk `s` to get the form.

```blade
type I = Idx<2>
let x: Array<Int64 like I> = [3, 4]
let z: Array<Int64 like I> = [0, 0]
let g = method_for(x) <@> lambda(v) -> v * 10
let bad = method_for(z) <@> lambda(v) -> 1 / v
let h = lambda(q: Int64) -> if q > 0 then bad(0) else q + g(1)
function f(q: Int64) -> Int64 = if q > 0 then bad(0) else q + g(1)
let s = method_for(x) <@> lambda(v) -> v + g(0) |> compute
let a = h(0)
let b = f(0)
// EXPECT: s = [33, 34]
// EXPECT: a = 40
// EXPECT: b = 40
```

Here `g` and `bad` print nothing: only callable bodies use them, and the arm
that would evaluate `bad` is never taken.

A deferred map has NO STORAGE OF ITS OWN, so a
WRITE through it -- an element write, a whole reassignment, a write through
any `let` view, alias or rebinding of it (in any scope), passing it to a
`mut` parameter some call chain writes, or handing it to a callee the
compiler cannot resolve (a callback) -- is REFUSED (BL4005, at lowering, so
in every lane; materialize it first: `let c = g |> compute`). The judgment
is a program-wide fixpoint by binder identity that stops only at a PROVED copy
(an assignable `let a = Z` of a dense array) or fresh storage, and refuses
what it cannot trace. It follows AGGREGATE carriers too: a tuple (nested, or
selected by an `if` or a `match` value) or a struct holding a view of a deferred map
carries that view, a projection reaches it along its path, and a `match`
pattern variable reaches the part of its scrutinee the pattern binds, so `let pair =
(m(0), m(1)); let row = pair[0]; row(1) = 9.0` is a write through `m` (gap
G60(a), `tuples/069`-`071`, `073`, `077`, `loops/570`-`573`; a tuple wrapper is no copy; `pure(x)` is the
identity and is followed too, `loops/572`, `tuples/077`; `x |> compute` is a copy; a
`|> compute` of any computing form -- a map, a guard, a transpose -- and a transpose, stack, join or
group_by result are FRESH cells, and writing them is accepted, `tuples/068`, `073`, and a failure is the computation's statement's, `loops/569`; a `sequence`
result is fresh in the C++ lane, while the interpreter's concrete-array sequence SHARES its
members' stores -- a recorded divergence, OPEN under G60; a bare `guard` / `<|>` / `<|:>` / bind
is a deferred VALUE whose provenance the walk follows conservatively, not a storage identity). Every IR form is classified as followed or as fresh storage; a
form added later is not silently fresh (the classification is exhaustive). An
`if`, `match` or block value and a call result, bound or assigned, are copies
wherever a write could tell (§2.7; one rewrite ahead of this judgment,
`Lowering.detachReturnedStorage`), so a write through one is accepted and reaches
nothing a deferred map reads. The ALIAS rule: a TOP-LEVEL `let g2 = g` over a
deferred map binds `g2` to the SAME deferred value -- substitution holds. The
alias evaluates nothing (so nothing can fail there), and a use through `g2` is
that use of `g` (`reduce(g2, (+))` fuses exactly as `reduce(g, (+))` does, and
is refused where that is). A TOP-LEVEL projection of a wholly-deferred tuple
whose member is a named deferred map (`let p = (d1, d2); let v = p[0]`) is
such an alias of the member, by the same substitution (gap G111,
`tuples/084`-`086`; the class includes sibling projections). A deferred map and its top-level aliases form ONE
ALIAS CLASS (siblings and chains included), whose members are ONE array for
the identity groups of §8.3 (`method_for(g, g2)` under a comm kernel is
packed). The PRINT rule: a class prints,
under EVERY name in it, iff a forcing use at MODULE LEVEL (a top-level
statement or block, outside every callable body) has forced any member by the
end of the program; every name prints the same cells (no member
can be written), and no input of it can be written while a use of it follows
(the borrow, below), so every reading of it -- the cells a name prints, the
cells a fold over it reads -- sees the same inputs. A map that only callable
bodies use (functions, lambdas, block-local functions, kernels) is evaluated
privately where each use executes and never prints; a class nothing forces
prints nothing. An alias bound inside a block or a function body (`let mut b = g`)
is a local assignable COPY instead -- binding it is a forcing use of `g` --
and is ordinary storage; it is forced AT its binding, after the block's
earlier statements, in every lane (`577`, `585`). A map read exactly once
is evaluated whole at that read, so an unread failing cell fails there
(`loops/580`), and `let v = g |> compute` is a copy that does not make `g`
print (`581`). The lets of a top-level block are statements (§2.4): a let's
deferred reads are forced at that let, after the block's earlier lets, in
every lane, so an earlier let's failure comes first (`failure-contract/201`).
(A print after a write past a printing map's last
use -- where the LLVM lane redid the producer over the written input -- can no
longer happen: printing is a use, below.) Each lane's force points, its
fold-fusion certificate and its lane refusals are mechanics, recorded in
gap rows G60 and G75. Pinned by `loops/540`-`561` and `576`-`588`.

**The borrow.** Binding an UNCOMPUTED array value -- a map, a co-iteration,
a guard or choice, a bound application `L <@> x`, a tuple all of whose members are uncomputed, a top-level alias
of one (its alias class), or an uncomputed value built over another (it borrows what that one borrows) --
BORROWS every storage it reads: its operands, its kernels' captures (a callee's module reads included), the
names it reads by name (a scalar too: a whole rebinding changes what a by-name reading reads). From the binding
to the value's LAST USE that storage is read-only: a WRITE to it -- an element write or compound cell assignment,
a write through any view, alias, tuple or struct carrier of it, a call whose callee chain writes it (a captured
`let mut`, a `mut` parameter bound to it), handing it to a callback or an unresolved callee, or a whole
reassignment `x = e` -- while some use of the value MAY still execute is REFUSED (BL4005, at the write, at
lowering, so in every lane). A use is any member of the alias class or any uncomputed value derived from it,
named or reached through a callable or kernel that reads it, and a callable's or kernel's use is a use WHERE IT
EXECUTES: at each call of a function or lambda that reads the value, at each application of a loop object or
traversal whose kernel reads it. Uses are ordered by evaluation order (statements, then the order inside a
statement given in this section), and where that order cannot be decided the rule fails closed: either arm of
a branch counts, a loop body follows itself, a callable that reads the value is a use at every call that may
follow the write (a call through another name included: `let k = f`, then `k(1.0)`; and a closure stored in a
value tuple keeps the value used at every later read of that tuple) and one that writes is a write at every
call. Inside ONE traversal, a
kernel, seed or join leg that writes storage the traversal's own uncomputed operand (or an uncomputed map it
captures) reads is a write under a used borrow; a traversal directly over STORED cells its kernel writes is
in-place code and no borrow. NOT borrowers: a function, a lambda, an unapplied loop object (callables read
their captures when called), a computed array, a stored view; and a named map whose kernel writes is evaluated
once at its definition (above), a computed value. An extent or rank read that evaluates nothing (a static
extent, a cell-for-cell map's run-time extent read from its stored operand) is no use. PRINTING IS A USE: a
top-level uncomputed value that prints (the PRINT rule above: a top-level statement reads it by position or
passes it whole, outside every callable body; a fused fold and a `|> compute` copy are none, but materializing a
value -- a forcing use or a copy -- forces the named uncomputed values it reads as OPERANDS, to any depth, and
those print, while a value its kernel reads is read privately and does not) is used at the END of the program,
so no write to what it reads may follow its binding at all. One that never prints (only folded, or used only
by callables and kernels) is used until its last EXECUTED use -- the last traversal whose kernel reads it, the
last call of a callable that reads it -- and a write after that is accepted. The two remedies: RE-APPLY the loop object
after the write (`let f = object_for(k)`, then `f <@> x` at each use: no extra memory, it reads the current
cells), or SNAPSHOT before it (`let c = g |> compute`: a full copy, fresh storage that borrows nothing). The
property it buys: in every accepted program an uncomputed value reads the same cells whether it is evaluated at
its binding, at each use, or once at its first use, so no accepted program's values depend on where a lane
places the evaluation (`deferred-borrow/001`-`063`). Over a STORED array the same `x |> compute` is the
array's copy too: a binding of it takes the decision `let b = x` takes (an assignable dense or compact array
deep-copies), so a write through either name never reaches the other, and the compiler may share the storage
while nothing writes either name (the read-only alias plan, `loops/957`, `loops/955`).

```blade rejects
let mut x: Array<Float64 like Idx<3>> = [1.0, 2.0, 3.0]
let g = method_for(x) <@> lambda(v) -> v * 2.0
let a = g(0)
x(0) = 5.0      // refused: g is used again below
let b = g(0)
// ERROR: BL4005
```

A map only a kernel reads is free after the last traversal that reads it:

```blade
type I = Idx<3>
let mut y: Array<Float64 like I> = [2.0, 0.0, 1.0]
let g2 = method_for(y) <@> lambda(v) -> v + 1.0
let zs: Array<Float64 like I> = [0.0, 1.0, 2.0]
let c = method_for(zs) <@> lambda(z) -> z + g2(0) |> compute
y(2) = 9.0      // accepted: nothing reads g2 after c
// EXPECT: c = [3.0, 4.0, 5.0]
// EXPECT: y = [2.0, 0.0, 9.0]
```

**In a session** (the REPL and notebooks; the owner, 2026-11-30 and 2026-12-24). A session is judged as ONE
program, the file its kept cells assemble into in session order: a rebind in place, a reassignment kept, and a
bare expression kept iff its evaluation WRITES to a variable of the session (it is a statement then, however
it is spelled: `poke()`, `bump(a)` with a `mut` parameter, a block), while one that only computes is run and
not kept. A kept write is there for every later cell, over any storage, and outlives a new definition of an
earlier cell as a reassignment does; running the cell again writes again. So the borrow reads exactly as above and accepts exactly the same programs: an uncomputed
value is a deferred computation, not stored numbers, and a cell's display does not compute it. A value is
used at the session's end iff a KEPT cell has a module-level forcing use of it (a cell that only shows it or
folds it keeps none); a session never ends, so such a value stays in use until that cell is rebound or the
session is reset, and a write a cell made while nothing used the value leaves it unreadable after (a later
read is refused, at that earlier write). When the write, the binding and the use lie in different cells,
the refusal (still BL4005) is reported at the part in the cell being run -- the write, else the use, else
the binding -- names the other cells (by the label the front end gave, with the line, or by the line's text),
and offers the remedies that hold in a session: compute the value where it is bound (`|> compute` in its
cell, run that cell again: the rebind replaces it in place, before the write), or re-apply the loop object.
A snapshot taken after the fact (`let c = g |> compute`) does not release `g` while `g` itself is still
used. `ide serve` carries the other cells' places as data (an eval diagnostic's `related`).

**Deferred members of a tuple value (gaps G58, G59, G61, G62).** A tuple ALL
of whose members are deferred computations is itself a deferred tuple: binding
it evaluates nothing, and a projection reads one member (a `<|>` is such a
computation, `tuples/1369`). Any other tuple is a
VALUE, and EVERY member is evaluated AT ITS CONSTRUCTION, so a failing member
fails the constructing statement even when nothing projects it: a deferred
array member `(g, 1.0)` exactly as `g |> compute` evaluates it (a copy -- `g`
itself is not forced, and prints only if a forcing use forces it), and a named
deferred tuple member `(p, 1.0)` member by member. Members that WRITE run left
to right, each at its own position; which of two failing members is reported
is not specified (§2.4). An `if` value whose arm is such a tuple (or an
explicit `|> compute`, or an array `guard` or `<|>`) evaluates its condition, then ONLY the taken arm's
members; the untaken arm evaluates nothing. A deferred ARRAY that is a whole
arm, `if n > 2 then g else x` (gap G1058), is read so too: taken, it is
`g |> compute`, a copy, and `g` itself is not forced. A deferred module array is
read so in a function body, a kernel and a loop step as well, and as a `match`
case (`private-memo/219`-`221`). An arm or a case that COMPUTES an array where it
stands (`if k > 2 then a * 2.0 else a`, `| 3 -> guard(p, m)`) is evaluated when
it is taken, in a function body, a kernel and a loop step as at top level: the
compiler makes it a function of its own, whose result has an owner
(`private-memo/222`, `231`, `232`). So is the arm of an `if` or a `match` that is an operand of a top-level statement
(`reduce(if c then a * 2.0 else b, (+))`, `private-memo/9700`). Such an arm that also assigns a variable of the
enclosing scope is refused (BL6002). Two shapes of an `if` with computed members are
REFUSED (BL6002, at lowering, every lane): one that selects between TUPLES of
computed arrays inside a function body, a lambda or a loop body (the compiled
lanes have no owner for the taken arm's storage after the branch), and one in
top-level code whose arm READS a deferred computation other than as such
a copy member -- by position, through a kernel, inside a computed member's own
computation, or in a nested condition -- because that force would happen only
on the taken arm, which no lane's static print list follows (force it before
the `if`). The shared predicate follows a tuple-alias chain
to its END, so every lane judges a long chain alike (gap G59: it stopped after
16 links, and a longer chain met a backend refusal, BL7004, instead of BL6002;
`tuples/074`-`076`, `073`), and judges a BLOCK-valued initializer (`let p0 = { let n =
..; (m, m) }`) by its result (`loops/574`, `functions/854`); a chain that revisits a binder is refused. A tuple ALL of
whose members are deferred is deferred in a FUNCTION body too: binding it
evaluates nothing (gap G58, `tuples/068`; the C++ lane named the module map in
a value tuple, BL9002). A RETURNED tuple is a value: the callee computes each
waiting member, or the waiting tuple it returns whole, into storage of its own
(`tuples/1454`), and `t |> compute` does the same in place (`tuples/1451`). The consequence is deliberate: a failing member fails
at the construction even when the program never projects it -- `let held =
(g, 1.0)` with `g` dividing by zero fails at `held`, before a later failing
statement (`tuples/041`). Pinned by `tuples/041`, `044`-`079`.

A call evaluates EVERY argument at the call, array-valued ones included, an
explicit `|> compute` argument as `|> compute` evaluates it (gap G57), so a
failing argument fails the call's statement even when the callee never reads
it. Arguments that WRITE run left to right (§2.4). When two arguments can fail,
which failure is reported is not specified (§2.4): the order in which a lane
evaluates arguments that do not write -- left to right on the ordered path some
sites take (gap G79: the whole value of a module-level, top-level-block or
function-body `let`, and a function's returned value; `tuples/078`-`079`,
`functions/855`-`856`), the C++ compiler's unspecified operand order elsewhere
-- is the lane's. In the LLVM lane a BARE deferred array argument of such a call is forced AT its position, under its own name, on the out-of-line and the inlined (capturing) call alike, when the call is a top-level binding's root value or a function-body statement's whole value (`tuples/063`-`065`, `080`-`082`); nested in an expression the LLVM lane refuses such a call (fail closed) and the C++ lane runs it.

**Conditional positions in top-level code (gap G77).** Only the taken branch
of a conditional is evaluated, and whether a deferred map is forced at module
level decides whether it prints. So in TOP-LEVEL code (module statements and
their blocks) a CONDITIONAL position that forces a deferred computation is
REFUSED (BL6002, at lowering, every lane) unless every completing evaluation
forces that binder anyway. The conditional positions: an `if` arm; a `match`
case or case guard; the right operand of a scalar `&&` / `||`; a scalar
`guard`'s body; a scalar choice's right operand; a let-rec step after its
`while` guard, a step of a recursion whose sweep may take no step, and an `if`
arm inside any step. The forcing uses: a positional, extent or membership read,
a whole-array call argument, a prodsum operand, and a block alias `let b = g`
(`if c then g(0) else 0`). A kernel or a callable the position runs is NOT a
forcing use of the maps it captures: it reads them privately where a cell or a
call executes the read ("A callable body reads privately"), so
`if c > 0 then reduce(x, lambda(a, b) -> a + b + g(0)) else 0` over a stored
`x` is admitted and, with `c` false, evaluates nothing of `g`. The
binder is ADMITTED when it is DEFINITELY forced -- on every completing
evaluation -- by an EARLIER top-level statement, an earlier let of the same
block, the enclosing `if`'s condition / `match`'s scrutinee / loop bounds, or
an UNCONDITIONAL position of the same region, before or after the conditional
one (`(if c then g(0) else 0) + g(1)`, `g(0) > 5 && g(0) < 50`). Unconditional
are: the spine; the left operand of `&&` / `||`; a scalar guard's condition and
a scalar choice's left operand; an unguarded let-rec step whose sweep runs at
least once (both bounds literal, the lower below the upper), up to its first
`while` break, the guard included; and an inner `if` / `match` when EVERY
branch forces the binder and its condition, scrutinee and case guards are
proved unable to fail (otherwise the force would come only after a failure that
may stop the statement first). The read must be a read OF THE BINDER (`g(0)`):
a copy (`g |> compute`) evaluates g's computation without forcing it or making
it print, and a fold or a map over a deferred map fuses and forces nothing, so
in an arm it is admitted. REGIONS: a top-level statement is one region; each
let of a top-level block, and the block's final value, is a region of its own,
so a later let does not admit an arm of an earlier one; the range check the
compiler puts before a read belongs to that read, not to a region of its own (the check of `m(1, 2)` over uneven rows
reads the length of the row `m(1)`); a binding's tuple value
whose members are evaluated one by one is one region per member, left to right
(an earlier member admits a later member's arm, not the reverse); and a user
block nested in an expression or in a block's let contributes no unconditional
force. An admitted binder is forced on every completing run in every lane, so
the print sets agree, and a failing force is a failure of its statement,
whichever admissible evaluation reports it (§2.4). Force anything else before
the conditional (`let v = g |> compute`, or a statement that reads it) and read
the value in the arm (`loops/562`-`568`, `575`, `functions/852`-`853`, `857`,
`tuples/068`, `072`, `073`, `failure-contract/180`-`206`).

```blade rejects
type Row = Idx<1>
let z: Array<Int64 like Row> = [0]
let c: Int64 = 0
let g = method_for(z) <@> lambda(v) -> 10 / (v + 1)
let r = if c > 0 then g(0) else 0
// ERROR: BL6002
```

```blade
type Row = Idx<1>
let z: Array<Int64 like Row> = [0]
let c: Int64 = 0
let g = method_for(z) <@> lambda(v) -> 10 / (v + 1)
let gv = g |> compute
let r = if c > 0 then gv(0) else 0
let r2 = (if c > 0 then g(0) else 0) + g(0)
// EXPECT: gv = [10]
// EXPECT: r = 0
// EXPECT: r2 = 10
```

Inside a callable body the rule is the one above ("A callable body reads
privately"): a use off the body's spine of a map that may fail is evaluated
inside its branch, or refused (BL6002, naming the callable: "an `if` arm in the
body of 'f' forces the deferred computation `g` ..."), never forced outside it;
a map that cannot fail is read privately where its statement reads it, since no
value, print or failure can show where.
- `<*>` concatenates array lists: `method_for(A) <*> method_for(B) ≡
  method_for(A, B)`; identity `method_for()`; commutative up to index
  reordering; associative. It is proved to be exactly shape concatenation with
  multiplicative cardinality (proofs.md §Trinity). `<*>` is purely structural
  — commutativity comes from the kernel later; the same MethodLoop under
  different kernels yields triangular or rectangular iteration accordingly.
  Concatenation and multiplicative cardinality are facts about the MethodLoop,
  its dense iteration space; the OUTPUT structure of `(M₁ <*> M₂) <@> f` is
  the factors' identity groups glued at the seam, so under a `comm` kernel a
  group that straddles the seam merges — `(method_for(A) <*> method_for(A))
  <@> f` is `SymIdx<2, N>`, C(N+1, 2) cells, not N² — and the output's orbit
  count is at most the product of the factors' counts, equal when no group
  straddles the seam; for the same reason reordering the factors can change
  the output structure (proofs.md §Transport: `out_shape_app`,
  `shapeCard_product_seam`).
- Runtime-arity loops: `fold(<*>, map(method_for, arrays))`; for object loops
  the fold is implicit in `object_for(f) <@> arrays`. Every n-ary loop is
  generated by unary loops under the product — arity polymorphism is the
  forced closure of {loop reification, currying} under `<*>`, which is the
  corrected reading of the "Trinity" (two generators + closure; proofs.md
  §TrinityAsym).

### 10.3 Composition

```
(>>@) : ObjectLoop × ObjectLoop → ObjectLoop          // compose kernels, then apply
(@>>) : Computation × Computation → Computation        // apply, then compose (same MethodLoop)
```

Both associative, with `object_for(id)` / `M <@> id` as identities.

`c₁ @>> c₂` takes two applications of ONE method loop: the same operands walked
the same way, under one name or written twice, each side with any `<$>` stages.
Anything else -- a guard, a choice or a computed value on either side, or two
different loops -- is refused, BL3045: to apply k to each cell of a computation
c, write `k <$> c`.
**Compose-Apply duality** (proved; the mechanized proof is literally map
fusion):

```blade sketch
(object_for(f) >>@ object_for(g)) <@> A  ≡  (method_for(A) <@> f) @>> (method_for(A) <@> g)
```

**Rank-0 convergence** (proved): for rank-0 kernels,
`object_for(f) <@> (A, B) ≡ method_for(A, B) <@> f`; wrapping is idempotent.
This is the license for pseudo-native syntax (§15.6): `A + B` commits to
neither constructor. Compose-Apply is the inductive case; rank-0 convergence
the base case; together they characterize when the two entry points coincide.

### 10.4 Choice, zero, guard (MonadPlus)

- `()` / `method_for()` — the empty loop, identity for `<*>`, base case for
  arity recursion (the `| 0 ->` arm of a recursive `Poly` kernel is the
  kernel applied to `()`). A literal arm (`| 0 -> 1.0`) is that literal at
  its uses, so it takes the instance's width like any literal beside a
  generic operand (Float32 rows: a Float32 1.0); an arm that computes a
  Float64 beside a Float32 instance is refused (BL3020).
- `zero` — the zero kernel: S-dims from arrays, no T-dims. (Resolving `zero`
  to the operation-appropriate identity — 1 under `*`, 0 under `+` — in arity
  recursion base cases is **(planned)**: today it is the zero value, so a
  product base case is written `| 0 -> 1`.)
- The zero VALUE `zero` denotes at a type (in value position, at an
  annotation such as `let p: P = zero`, or as a generic `zero` once
  monomorphization fixes its type) is defined structurally:
  - numeric scalars: `0` at their own width (`0.0f` for Float32, the complex
    zero for a complex type); Bool: `false`; String: the empty string `""`;
  - a struct: the struct with EVERY field `zero`, recursively (a nested
    struct, a String field `""`, a Bool field `false`, a complex field the
    complex zero);
  - a tuple: componentwise;
  - an array: the zero-filled array of its declared shape -- at an array
    annotation, and for an array-typed struct field or tuple component. A
    field or component needs a STATIC shape (every axis a plain rank-1 index
    with a literal extent, at most 65536 cells), and so does an array
    annotation whose element is a struct, String or tuple; an array
    annotation of a numeric element takes any nominal or static plain axes.
  - A sum type has no zero: no rule picks a canonical zero variant, so
    `zero` at a sum type -- or at a composite with such a part, or with an
    array part whose shape is not static -- is refused (BL7004 in code
    generation, the same refusal in the interpreter).
- `guard(p, c)` — `c` if p, else zeros of c's shape, each the zero VALUE of the cell's type above: a
  String `""`, a tuple or struct member by member, and a sum type, which has none, is refused. `p` is one `Bool`, as the
  condition of an `if` is: a number, a String, a tuple, a function or an array (a
  mask included) is BL3001. `p` is read once, before `c`, whatever `c`'s
  kernel writes. `c` runs only where `p` holds: where it does not, no cell of a
  map runs, and a call, a choice or a view is not evaluated, so nothing it would
  write or fail at happens. That needs the shape of the zeros without running
  `c`, which a dense or packed array of numbers or Bools with literal extents gives.
  A `c` of any other shape (a run-time extent, a ragged or masked array)
  that is not one map is evaluated either way, and its cells are then dropped. An
  uncomputed map that `c` names as an OPERAND (`dd` in
  `guard(p, method_for(dd) <@> k)`, `guard(p, f(dd))`) is computed either way,
  since the list of printed bindings does not follow `p`. `guard(p, guard(q, c)) ≡
  guard(p && q, c)`; exhaustive guards compose to plain choice.
- `c₁ <|> c₂` — first non-zero; associative, idempotent, `M <@> zero` is the
  identity. Over arrays each side that computes runs WHOLE, `c₁` before `c₂`, and
  then the cells are chosen: every cell of `c₂` runs, also where `c₁` is
  non-zero, so a write of `c₁`'s kernel is complete before `c₂` starts, and a cell
  of `c₂` that fails is a failure of the choice. A side that is a stored array is
  read when the cells are chosen. A SCALAR choice evaluates `c₂` only when `c₁`
  is zero.

**Laws (the checked set — proofs.md §Monad):**

```
mzero >>= k               ≡ mzero            // left zero      ✓ (also right zero holds)
mzero <|> m ≡ m ≡ m <|> mzero                // identities     ✓
(a <|> b) >>= k ≡ (a >>= k) <|> (b >>= k)    // LEFT distribution ✓
m >>= (λx. k x <|> h x)   ≢ (m >>= k) <|> (m >>= h)   // RIGHT distribution FAILS
```

Right distribution fails for this monad (interleaving); v10 never claimed it,
and the rewrite must not assume it.

Zero-function laws: `(M <@> zero) >>= k ≡ M <@> zero`; `zero` absorbs `>>@`
composition both sides; `shape(M <@> zero) = S-dims(M)`; `σ(M <@> zero) = σ(M)`.

**A stage over an uncomputed guard or choice** (gap G335; the owner's decision
of 2026-11-24). The laws hold as stated, and over an UNCOMPUTED guard or choice
they give `f <$> c` its value: where `guard(p, c)`'s condition is false the cell
is the zero of f's RESULT (left zero), and over `a <|> b` the stage runs on each
side and "first non-zero" is tested on the STAGED cells (left distribution).
Over the computed value, `f <$> (c |> compute)`, the stage maps the cells. The
two differ whenever f moves a zero -- `inc <$> guard(false, c)` would be zeros
where `inc <$> (guard(false, c) |> compute)` is ones -- and that would be the one
place where `|> compute` changes a value with no write involved. So such a
program is accepted only where the two readings provably agree, decided at
compile time before the lane split (BL4022, at the stage application; nothing
is checked at run time):

- over a GUARD, f must map the exact zero of its input element type to the
  exact zero of its result type (`0.0` -- not `-0.0` --, the complex zero with
  both parts `+0.0`, `0`, `false`), which the compiler evaluates: f is a pure
  scalar function whose captures are compile-time constants. A run-time
  capture, a failure at the zero (`10 / z`) or a form the evaluation does not
  know is refused. `-z` maps `0.0` to `-0.0`, which prints differently: refused;
- over a CHOICE, f must keep zero cells zero and non-zero cells non-zero, which
  no single point shows. The stages that cannot change which cells are zero
  are exactly: the parameter itself; a Float or complex product by a finite
  literal c with |c| ≥ 1 (either side); a Float or complex quotient by a
  literal with 0 < |c| ≤ 1; an integer product by an ODD literal (a bijection
  modulo 2ⁿ, so wrapping never reaches 0); an integer quotient by `1` or `-1`;
  unary minus; `conj`; the casts Int32 → Int64, an integer → a float or complex
  type, Float32 → Float64 or complex, Float64 → Complex128, Complex64 →
  Complex128, Bool → a number (`false` → 0, `true` → 1), and a same-type cast;
  and compositions of these (a named function, a let-bound lambda, `f >> g`, a
  stack of stages). Every other stage is refused: `z * 0.5` and `z / 2.0` can
  underflow to zero, an integer `z / 2` truncates and `z * 2` wraps to zero,
  `z > 0.0` maps `-2.0` to `false`, `z + 1.0` maps `0.0` to `1.0`;
- a NEST -- a guard of a choice, a choice of guards, a guard of a guard -- takes
  every requirement of what it contains.

The operand is followed through names, top-level and block-local aliases,
tuple members, `if` / `match` arms, a bind's continuation and a stack of stages.
A stage over a map application composes into its kernel, a stage over a
computed value maps its cells, and a stage written inside a guard or a choice
is a stage over its body: none of them is restricted. A `<$>` over an
uncomputed `<|:>` fallback is not supported in any lane, and `f <$>` a
`sequence` maps the stacked cells. Both intents keep an exact spelling: the
laws' cells by writing the stage INSIDE, `guard(p, f <$> c)` and
`(f <$> a) <|> (f <$> b)`; the cells' reading by staging the computed value,
`f <$> (c |> compute)`.

```blade rejects
let cf: Array<Float64 like Idx<3>> = [1.5, 0.0, -2.0]
let inc = lambda(z: Float64) -> z + 1.0
let r = inc <$> guard(false, cf) |> compute
// ERROR: BL4022
// ERROR-CONTAINS: maps the zero 0.0 to 1.0
```

```blade
let cf: Array<Float64 like Idx<3>> = [1.5, 0.0, -2.0]
let cf2: Array<Float64 like Idx<3>> = [9.0, 4.0, 3.0]
let inc = lambda(z: Float64) -> z + 1.0
let dbl = lambda(z: Float64) -> z * 2.0
let laws = (inc <$> cf) <|> (inc <$> cf2) |> compute
let mapped = inc <$> (cf <|> cf2 |> compute) |> compute
let both = dbl <$> (cf <|> cf2) |> compute
// EXPECT: laws = [2.5, 1.0, -1.0]
// EXPECT: mapped = [2.5, 5.0, -1.0]
// EXPECT: both = [3.0, 8.0, -4.0]
```

### 10.5 Other laws

Functor identity/composition for `<$>`; applicative homomorphism/interchange/
identity; symmetry preservation:
`σ(C₁ <&> C₂) = σ(C₁) × σ(C₂)`, `σ(M <@> f) = OutputSymmetry(M.arrays, f)`.
`sequence : [Computation α] → Computation [α]` and `replicate : ℕ ×
Computation α → Computation [α]` (bootstrap/Monte Carlo) round out the
collection layer; `α` keeps its unit, and is an array or a cell
(`replicate/010`, `011`). Parallel associativity is exact in the flattened semantics;
parallel commutativity holds as a permutation; application does not commute.

## 11. Symmetry System

### 11.1 States

Per (array, dimension) position in a loop:

```
SymcomState = Neither | Symmetric | Commutative | Both
```

```
state(i, j) =
    sym = (j > 0) ∧ (σᵢ[j] = σᵢ[j−1])                       // within-array symmetry
    com = (i > 0) ∧ (cᵢ = cᵢ₋₁) ∧ (Aᵢ = Aᵢ₋₁)               // kernel comm + ARRAY IDENTITY
```

Commutativity yields triangular iteration only when the SAME array occupies
the commutative positions. **Array identity is required, full stop**: shared
index spaces (same named index types) with distinct arrays license nothing —
checked (`shared_units_insufficient`, proofs.md §Lowering). v10 §14.6's
"shared index spaces are the payoff" example is withdrawn.

### 11.2 The lowering law (exact)

Function commutativity (Level 2 symmetry) lowers to output array symmetry
(Level 1) via

```
lower₂₁(H) = H ∩ Stab(A₁, ..., Aₙ),   Stab = {σ ∈ Sₙ : ∀j. A_σ(j) = Aⱼ}
```

- Identical arrays: Stab = Sₙ → full transfer.
- Distinct arrays: Stab = {id} → no transfer.
- This is an **exactness**, not just soundness: the largest grant sound for
  every H-kernel and all data is exactly H ∩ Stab (a maximally symmetric
  kernel detects every stabilizer violation; a non-invariant kernel is
  distinguished by free data). A degenerate specific kernel may be
  accidentally more symmetric — remark, not hedge. (proofs.md §Completeness.)
- Sign-tracked variant: kernel anti-invariance ⇒ output antisymmetry
  (Hermitian = same statement with neg := conjugation). (proofs.md §Lowering.)
  Strict storage (`AntisymIdx`, no diagonal cell) additionally needs a ZERO
  DIAGONAL, which anti-invariance yields only on a carrier without 2-torsion;
  wrapping Int64 is not one (−MIN = MIN), so the declared clause carries the
  zero-diagonal condition itself and the checker refutes it where it can
  (§3.4, §5.2).

Input array symmetry, dually, is CONSUMED on read (`lower₁₀` is trivial —
index permutations become element identity); it does not propagate through
non-commutative kernels. Raising (`raise₀₁`, `raise₁₂` — symmetric arrays ARE
commutative access functions; deduced commutativity for kernels over
symmetric arrays) is subsumed in S/T by nominal typing + identity detection +
commutativity checking.

### 11.3 OutputSymmetry

```blade sketch
OutputSymmetry(A₁...Aₙ, f) =
    groups = identity groups under c            // §8.3
    for each group: joint symmetry over the group's compound S-tuple (§8.4)
    reindex group contributions disjointly; append T-dim symmetry from f.tdim
```

The result guides index-type selection (§4.1 lowering table, extended by
`SymIdx<g, compound>` for multi-dim groups).

### 11.4 Alignment diagnostics

When declared commutativity cannot be exploited because structure prevents it
(same identity group but transposed or split dimension orders between
positions — impossible under literal identity, but reachable through views),
the compiler errors with a fix suggestion rather than silently iterating
rectangularly; `#[allow(unaligned_symmetry)]` suppresses.

## 12. Triangular Iteration and Storage

### 12.1 Bounds and left-justification

Within a symmetry group, iterate canonical tuples. Standard form (`j ≥ i`,
`k ≥ j`) and left-justified form (all loops from 0, bounds shrink:
`i₂ < n − i₀ − i₁`) cover the same canonical set; Blade uses
**left-justified** because iteration coordinates then EQUAL storage
coordinates — zero-overhead writes during bulk computation, with a coordinate
transform only for random access. (The literature default is the rising-bound
form plus per-access offset formulas; this choice is deliberate and
non-obvious.) The general left-justified storage bijection is proved
(proofs.md §DMWF; r = 2, 3 instances §Core; the affine descriptor unifies the
`lj` and strict/antisymmetric `alj` variants, δ = 0/1).

### 12.2 Access transform

Two phases, per symmetry group independently:

```
fold (canonicalize):  sort indices within the group          (5,2,7) → (2,5,7)
left-justify:         subtract predecessor within the group  (2,5,7) → (2,3,2)
```

`transformIndices = leftJustify ∘ foldIndices`; then direct storage indexing.
The rank-2 offset arithmetic is verified total/correct/in-range/injective
against a failure-model semantics, with typability alone discharging the
safety premises (proofs.md §Safety).

### 12.3 Cardinality and speedup

Unique elements of a rank-r symmetric space over extent N: C(N+r−1, r) ≈ Nʳ/r!
— the r! factor is the cube-to-simplex volume ratio. Iteration and storage
both shrink by r!.

### 12.4 Product symmetry — the corrected doctrine

Setting: one identity group of r identical arrays, each with d S-dimensions
(extents n₁, ..., n_d); commutative kernel.

**What holds (all machine-checked):**

1. **Diagonal group law**: the output is invariant under permuting whole
   argument index *tuples* — symmetry `SymIdx<r, compound(I₁ × ... × I_d)>`.
   Speedup r!.
2. **Per-dimension swap refuted**: permuting one dimension's indices across
   arguments independently is NOT an output symmetry (concrete
   counterexample).
3. **No lossless product layout** (general counting theorem): for d ≥ 2,
   nⱼ ≥ 2, r ≥ 2,
   `∏ⱼ C(nⱼ + r − 1, r) < C(∏ⱼ nⱼ + r − 1, r)` —
   per-dimension triangular factors cannot store the joint-symmetric output.
   Flattening to the compound space is forced in general.
4. **Cauchy storage split (r = 2 amendment)**: any jointly-symmetric T
   decomposes as 2T = Psym + Qalt with Psym carrying full S₂ × S₂ product
   symmetry and Qalt antisym ⊗ antisym; both components are per-dimension
   product-canonical; signed access through the two component stores is
   lossless; cell counts are exact (36 + 9 = 45 at 3×3). So r = 2 regains
   per-dimension product-STRUCTURED storage (SymIdx⊗SymIdx plus sign-tracked
   AntisymIdx⊗AntisymIdx) — the win is structure (per-dim layout, iteration,
   distribution), not fewer cells. r ≥ 3: open (mixed Schur components);
   the counting theorem is the shadow of the classical Cauchy decomposition,
   product storage being the leading term and Reynolds the projection onto it.

**What v10 claimed and is withdrawn**: independent S_r per data dimension for
one identity group, output `SymIdx<r, n>` per dimension, speedup (r!)^d
(v10 §14.5, §14.6, §10.9.5, and the (r!)^d framing in the abstract/intro).

**Where multiplicative speedups DO come from**: distinct identity groups.
k groups of sizes g₁, ..., g_k yield ∏ᵢ gᵢ! — block symmetry
(`SymIdx<g₁, ·>, SymIdx<g₂, ·>, ...`), sound because each factor permutes
whole argument slots of its own group. Reynolds adds its own factor (§5.3).

**Implementation status**: the v7 prototype implements the corrected lowering
(rewrite Phase 5, arc 1): a comm-covered identity group's plain-dense S-block
is fused into one compound loop level (`IR.fuseJointSLevels`), grouped jointly,
stored as `SymIdx<r, <I₁, ..., I_d>>` over the product extent `prod(n_j)` (the
factors ride the index record; §3.2 gives the two read spellings), with per-dim
coordinates decoded row-major inside the loop; nominal index-space matching was
removed as a symmetry license. Value-pinned by `tests/corpus/symmetry/012-016`
and `067-076`; the differential harness
asserts intentional divergence from pre-correction builds
(`DiffOracle.correctedSlice`).

### 12.5 Practical consequences

- Output index types for multi-dim identity groups are compound-joint
  (§8.4); storage is triangular over the compound extent ∏nⱼ.
- The JMCA-scale numbers change accordingly: rank-r comoments over flattened
  spatial grids get r! — which is what made the v7 prototype's numbers real,
  since v7 computed over flattened spatial indices.
- The r = 2 covariance-class regains per-dim structure via the split when
  layout/distribution wants it (file format, domain decomposition).
- Blade's per-dimension `SymIdx` types remain fully sound where the symmetry
  is genuinely per-dimension: declared symmetric data (§3.4), distinct
  identity groups (§12.4), Reynolds-symmetrized outputs per group.

## 13. Type System

### 13.1 Judgments

```
Δ ⊢ e : τ         expression typing
Δ ⊢ L : Loop[S]   loop with structure S
Δ ⊢ C : Comp[τ]   computation producing τ
```

### 13.2 Rules

```
Δ ⊢ T : BaseType   r ∈ ℕ   σ ∈ ℕʳ   ε ∈ ℕʳ
────────────────────────────────────────────  (Array-Intro)
Δ ⊢ array(T, r, σ, ε) : T^r(σ)

Δ, x₁:T₁^r₁, ..., xₙ:Tₙ^rₙ ⊢ body : T^r    metadata = (c, p, tdim) well-formed
────────────────────────────────────────────────────────────────  (Fun-Intro)
Δ ⊢ (fn(x₁...xₙ) where metadata -> T^r = body) : Function

Δ ⊢ Aᵢ : Tᵢ^rᵢ(σᵢ)   S = computeStructure(A₁...Aₙ)
────────────────────────────────────────────────  (MethodLoop-Intro)
Δ ⊢ method_for(A₁...Aₙ) : MethodLoop[S]

Δ ⊢ f : Function
─────────────────────────────  (ObjectLoop-Intro)
Δ ⊢ object_for(f) : ObjectLoop[f]

Δ ⊢ M : MethodLoop[S]   Δ ⊢ f : (T₁^r₁...Tₙ^rₙ) → T^r   compatible(S, f)
σ' = OutputSymmetry(M.arrays, f)   r' = S.dims + f.ORank
────────────────────────────────────────────────────────  (App-Method)
Δ ⊢ M <@> f : Comp[T^r'(σ')]

Δ ⊢ O : ObjectLoop[f]   Δ ⊢ Aᵢ : Tᵢ^rᵢ(σᵢ)   compatible(f, A₁...Aₙ)
S = computeStructure(A₁...Aₙ)   σ' = OutputSymmetry(A₁...Aₙ, f)   r' = S.dims + f.ORank
────────────────────────────────────────────────────────  (App-Object)
Δ ⊢ O <@> (A₁...Aₙ) : Comp[T^r'(σ')]

Δ ⊢ C₁ : Comp[α]   Δ ⊢ C₂ : Comp[β]
──────────────────────────────  (Parallel)
Δ ⊢ C₁ <&> C₂ : Comp[α × β]

Δ ⊢ M : MethodLoop[S]   Δ ⊢ M <@> f : Comp[α]   Δ ⊢ M <@> g : Comp[β]
──────────────────────────────────────────────  (Fusion)
Δ ⊢ (M <@> f) <&!> (M <@> g) : Comp[α × β]

Δ ⊢ C : Comp[α]   Δ ⊢ k : α → Comp[β]          Δ ⊢ v : α
────────────────────────────  (Bind)           ──────────────  (Pure)
Δ ⊢ C >>= k : Comp[β]                          Δ ⊢ pure v : Comp[α]
```

Arity-polymorphic application (§8.4) instantiates App-Method/App-Object with
r from input counting and σ' from identity groups; OutputSymmetry is the
computational form of §11.2's exact lowering law.

## 14. Operational Semantics

High-level model; full reduction rules and fusion-correctness proofs are
future work at the surface level (the materialized-value core is checked —
proofs.md §Compute).

### 14.1 Computation graph

Lazy until `|> compute`:

```
CompGraph = MethodLeaf(LoopSpec, Function) | ObjectLeaf(LoopSpec, Function)
          | Parallel(CompGraph, CompGraph, FusionDepth)
          | MethodFused(LoopSpec, [Function]) | ObjectFused(LoopSpec, [Function])
          | Bind(CompGraph, Value → CompGraph) | Pure(Value)
          | Choice(CompGraph, CompGraph) | Guard(Predicate, CompGraph)
```

The two leaves differ only in binding order; both lower to the same loop
structure.

### 14.2 Loop level types

```
LoopLevelType = { extent : ℕ, symcomState : SymcomState, parallelism : ParallelKind }
```

Two levels are fusable iff ALL components match — an OpenMP level and a serial
level are different types, as are Symmetric vs Commutative states and
different extents.

### 14.3 Fusion depth

`fusionDepth = longestCommonPrefix` of level-type lists; `<&>` fuses to that
depth and splits; `<&!>` requires full-depth equality (same MethodLoop).

### 14.4 Compute

```
compute(Pure v)              = v
compute(MethodLeaf(L, f))    = run L applying f
compute(Parallel(g₁,g₂,d))   = (compute g₁, compute g₂) fused to depth d
compute(*Fused(L, fs))       = run L applying all fs per point
compute(Bind(g, k))          = compute(k(compute g))
compute(Choice(g₁, g₂))      = compute g₁ <|> compute g₂
compute(Guard(p, g))         = p ? compute g : zero
```

At the value level this semantics is the loop-nest monad (bind = flat_map);
evaluation is a strict monoid homomorphism from plans, `V ∘ P = id`, and
evaluation is not injective (many plans, one value) — the checked core of the
S/T–T/S relationship (proofs.md §Compute, §TrinityAsym).

## 15. Concrete Syntax

### 15.1 Fundamentals

Newlines separate statements at top level and in blocks; ignored inside
`()`/`[]`/`{}`; consecutive newlines collapse; `;` optional. Bodies after `=`
(functions) or `->` (lambdas) are inline expressions unless `{` opens a block;
a block's final expression is its value.

**Statement terminators.** A statement or declaration ends at a newline, a
`;`, or a closer (`}` `)` `]` `|` `,`, end of file). Anything else on the
same line is refused (BL1001): two expressions side by side have no meaning --
there is no implicit multiplication and application needs parentheses -- so
`let a = 1 b` and `{ let a = 2.0 x ... }` are errors, not a statement plus a
silently printed or discarded `b`/`x`. Inside braces, where the lexer has
dropped the newline tokens, "on a later line" is decided from source lines.
`;` separates statements on one line at top level as in blocks.

**Line continuation.** A line that opens with a binary operator (`+ - * / %
^ == != < <= > >= && || :: ..`, the bracketed outer forms, or any combinator
such as `|>` `<@>` `>>@`) continues the expression on the line above, as if
the line break were a space -- it joins the innermost expression still open,
so after `if c then a else b` it extends `b`. For the arithmetic / comparison
/ logical operators the line must be indented PAST the column where the
statement began; at that column (or left of it) the line is refused (BL1001),
because `let y = x` over `- 3` reads as two statements to some readers and as
`x - 3` to others. Write `(-3)` for a statement that begins with a negation.
Inside `()`/`[]` opened within the statement a line break is always
whitespace. A line opening with `(`, `[` or `{` begins a new statement (it never
calls or indexes the line above, nor makes a struct of it); `.field` chains are
line-insensitive.

**Operator precedence**, loosest first (`e : T` is the postfix type
annotation):

| Level | Operators | Associativity |
|---|---|---|
| assignment | `=` `+=` `-=` `*=` `/=` | right |
| annotation | `e : T` | postfix |
| named infix | `:name:` | left |
| pipeline | `\|>` `\|@>` | left |
| choice | `<\|>` `<\|:>` | left |
| parallel | `<&>` `<&!>` | left |
| bind / compose | `>>=` `>>@` `@>>` `>>` | left |
| apply | `<@>` `<$>` | left |
| array product | `<*>` | left |
| or | `\|\|` `[\|\|]` | left |
| and | `&&` `[&&]` | left |
| equality | `==` `!=` `[==]` `[!=]` | none |
| comparison | `<` `<=` `>` `>=` (and `[<]` ...) | none |
| cons | `::` | none |
| range | `..` | none |
| additive | `+` `-` `[+]` `[-]` | left |
| multiplicative | `*` `/` `%` `[*]` `[/]` `[%]` | left |
| prefix | `-` `!` | prefix |
| power | `^` `[^]` | right |
| postfix | `f(x)`, `t[k]`, `.field` | left |

Prefix minus binds LOOSER than `^`, as in mathematics: `-t^2` is `-(t^2)`
(so `exp(-t^2)` is the Gaussian) and `-2.0 ^ 2` is `-4`. The exponent is
itself a prefix operand, so `2 ^ -1` parses. Equality and comparison do not
chain: `0 < x < 3` and `a == b == c` are refused with a steer -- write
`0 < x && x < 3`.

**Lambda bodies.** An inline (braceless) lambda body extends through the
apply level and no further: `lambda(x) -> a <@> b |> compute` is
`(lambda(x) -> a <@> b) |> compute`. This holds THROUGH an `if`'s else
branch, a final match arm or a `let` at the body's own nesting depth, so

```blade
type I = Idx<3>
let E = method_for(range<I, I>) <@> lambda(i, j) -> if i == j then 1.0 else 0.0 |> compute
```

computes the whole map (it does not pipe `0.0` into `compute`). Positions a
keyword fences -- an `if` condition and then-branch, a match scrutinee, a
non-final match arm -- and anything inside parentheses keep the full grammar.
A `for <kernel>` former binds its kernel the same way.

A lambda piped into `compute` where it is a value, `let k = lambda(a) -> E |>
compute`, is the lambda that computes its result, `lambda(a) -> (E |>
compute)`: `k` is the declaration it abbreviates (§4.3), as `function k(a) = E
|> compute` is.

**Numeric literals.** Decimal integers and floats (`12`, `1.5`, `2e-3`) take
`_` digit separators between two digits (`1_000_000`, `0.000_1`). `0x` / `0b`
introduce hexadecimal / binary integers (`0xFF_FF`, `0b1010`), read as 64-bit
bit patterns: values up to `2^64 - 1` are accepted and interpreted two's
complement (`0xFFFFFFFFFFFFFFFF` is `-1`). A number glued to a name (`2x`) is
a malformed literal (BL0003), not an implicit product.

### 15.2 Declarations

```blade sketch
type LatIdx = Idx<180>                       // type aliases
type OceanIdx = CompoundIdx<ocean_mask>

let data: Array<Float64 like LatIdx, LonIdx, TimeIdx>
let cov:  Array<Float64 like SymIdx<2, n>>
let v = [1, 2, 3]                            // literals; nested for rank ≥ 2
let ragged = [[1, 2, 3], [4], [5, 6]]        // ragged literal → RaggedIdx
// `[]`, `Idx<0>`, `0..0`: a dimension with no content is never written (BL3039)
```

No separate List type — static-size arrays suffice; dynamic collections are a
library concern.

### 15.3 Functions, lambdas, statics

§5 covers semantics. Grammar reminders: `where` before return type; `omp`/
`cuda`/`tdim` clauses; `lambda(args) -> body`; `static` values/functions;
`static type` functions (**(planned)**); local `function` = an immutable lambda binding
(internally the same marker `let static` uses).

### 15.4 Control and data

- `match ... with | pat -> expr` (values, tuples, guards, sum-type payloads,
  brace blocks); match is an expression; `if c then a else b` is sugar for
  Bool match.
- Sequential recurrences: there is no imperative `for x in RANGE { body }`
  statement — it is expressed as a recursive array (structural induction on
  extent; see §7.5), with folds as `reduce(...)` and parallel maps as
  `method_for(range<...>) <@> lambda(...)`. Iterate-to-convergence is the
  inductive arm's `while` guard, `| prefix :: n while COND -> prefix :: e`
  (§7.5.1): defined until the guard goes false, frozen after, BL8010 if the
  budget runs out with the guard still true. `while` is not a keyword — it is
  recognized positionally between the step variable and `->`, so a program
  may still bind the name.
- Tuples: `(a, b)` literals; destructuring exact / wildcard / `head :: tail`;
  `()` unit; `(e)` is grouping, not a 1-tuple.
- Sum types: `type Reading = Value : Float64 | Missing`; construction
  `Value(x)`; matched by payload pattern (a tuple payload by a tuple pattern,
  `Pt((u, v))`). The payload is a concrete type: a declaration takes no type
  parameters, and `type Option<T>` or `struct Pair<T>` is refused at the list
  (BL1004).
- Structs: named fields, construction `Point { x = 1.0, y = 2.0 }`, field
  access, destructuring, functional update `Point { x = 3.0, ..p }`; dependent
  records (field bounds referencing earlier fields), constrained records
  (struct-level `where`), mutually constrained records (`type A = S and B = S
  where ...`, joint assignment) — all checked at construction.
  A struct value is checked where it is made, whatever expression it stands in
  (`P { a = n }.a`, an argument, a kernel's result), and a field write checks the
  struct written to and the structs that hold it (BL8001). The names of a clause
  mean what they mean at the declaration.
- Interfaces: signatures only; `impl I for S { ... }`. Interface composition
  (`interface P : M, T { ... }`) is not built.
- Modules: `module Name` groups declarations; `import M [as a]` / `from M
  import x, y` resolve other files (stdlib and search roots) into ONE
  program. A non-main module's members are namespaced in the emitted C++
  (`M__x`), and every top-level name is declared once per module (BL2009).
  An imported name is not a declaration: a module that declares it too has its
  own. Its own `function` or `let static` is the name everywhere in the module
  (`from Lib import f` beside `static function f` binds nothing), and its own
  `let` is the name from its line on.

### 15.5 Loops and combinators

```blade sketch
let loop = method_for(A, B)         let obj = object_for(f)
loop <@> f                          obj <@> (A, B)
for (A, B) in range<I> <@> lambda(a, b, i) -> ...
c₁ <&> c₂    (M<@>f) <&!> (M<@>g)    L₁ <*> L₂    o₁ >>@ o₂    c₁ @>> c₂
c >>= k      pure v     f <$> c      guard(p, c)  sequence [..]  replicate n c
c |> compute
0..n         // anonymous range (§7.3): a rank-1 Int64 array value —
             // method_for(0..n), reduce(0..n, (+)), x0 + dx * Float64(0..n)
```

### 15.6 Pseudo-native mathematics

Rank-0 collapse (§10.3) makes conventional notation sound without paradigm
commitment: `a + b`, `a * b`, `-a` lift elementwise over arrays at any rank
(the primitive is always elementwise; rank never changes its meaning);
`[+]`-family gives outer products; contractions are named functions built
from primitives (`reduce`, `prodsum`, `gram`, `gram_apply`, and the math
module's `m.matmul`; `sum`, `dot`, `matvec` as core names are **(planned)**). The S/T machinery stays
explicit at structure level (`method_for`, `comm`, `compute`); kernels read
pseudo-natively. Equivariance annotations flow through pseudo-native ops
(inference-failure ⇒ non-equivariant, not error).

### 15.7 Relational surface forms

`mask(A, p)`, `compound(A, m)`, `intersect/union/unique/contains`,
`group_keys/group_by`, `sort(A, key)`, `reduce(A[, k])`, `extents(A)` — all
call-shaped special forms; semantics in [features/sql.md](features/sql.md).

### 15.8 Named infix operators

`a :name: b` parses as `name(a, b)`; uniformly lowest precedence;
left-associative; parenthesize when mixing with native operators. Domain
notation without operator extension. The name may be a function, a lambda value or a
section value (`let op = (+)`, the lambda it abbreviates, section 5.2), and the infix use
is a DIRECT call by that name: it decides an open lambda's types as `name(a, b)` does.

### 15.9 Assorted

Boolean ops `&& || !` (short-circuit; no keywords, no bitwise); fused
assignment `+= -= *= /=` including array elements (the target is evaluated once,
section 2.4); single-wildcard partial
application; sectioned operators `(+)`, `(*)`, ... in kernel position, and as values
bound to a name, where each is the lambda it abbreviates (section 5.2).

---

## Appendix A: Notation summary

| Symbol | Meaning |
|--------|---------|
| `T^r(σ)` | array type: element T, rank r, symmetry σ |
| `method_for` / `object_for` | the two loop constructors |
| `()` / `zero` | empty array tuple (identity for `<*>`) / zero kernel |
| `<@>` `>>=` `<$>` `pure` | application, bind, map, lift |
| `<&>` `<&!>` | parallel composition, mandatory fusion |
| `<*>` | array product (MethodLoop concatenation; outer product on arrays) |
| `>>@` / `@>>` | compose-then-apply / apply-then-compose |
| `<\|>` / `<\|:>` | computation choice / array fallback |
| `zip` `stack` `transpose` `join` `subset` `split` `decompact` | array combinators (planned: `align` `stencil` `diag` `reverse(A, d)` `shift`, §2.6) |
| `guard` `sequence` `replicate` | conditional / collection combinators |
| `\|> compute` | materialize |
| `comm(...)` `Poly<T^k>` `arity(a)` | commutativity, arity polymorphism |
| `omp(x: n)` `cuda` `tdim(...)` | backend/parallelism/T-dim clauses |
| `mask` `compound` `intersect` `union` `unique` `contains` `group_keys` `group_by` `sort` `reduce` `extents` | relational forms |
| `gram` `gram_apply` `hermitian` `conj` | linear-algebra value operators |
| `reynolds(g[, Antisymmetric])` | symmetrizing kernel wrapper |
| `range<I>` `reverse<I>` `m..n` | virtual arrays (`m..n` anonymous, half-open) |
| `Nat<I>` | unit-tagged index value |

## Appendix B: Glossary

| Term | Definition |
|------|------------|
| Arity polymorphism | Input count determines output rank/depth/symmetry |
| Commutativity | Kernel argument interchangeability; licenses triangular iteration under array identity |
| Computation | Unevaluated loop application; materialized by `compute` |
| Diagonal (joint) symmetry | Invariance under permuting whole argument index tuples — the symmetry one identity group licenses |
| Dimensional currying | Partial indexing lowers rank; arrays as curried functions |
| Identity group | Maximal run of neighboring syntactically-identical loop arguments |
| Kernel | Function applied within a loop; receives values (T-world), not indices |
| Left-justified iteration | All loops start at 0 with shrinking bounds; iteration coords = storage coords |
| Loop object | Reified iteration pattern (`method_for` / `object_for`) |
| Product symmetry | Independent symmetry factors across *identity groups* (NOT across one group's data dimensions); multiplies factorial speedups |
| Residual compound | The compound index left after partially indexing a CompoundIdx |
| S-dimension / T-dimension | From iterating inputs / introduced by kernel output |
| SymcomState | Per-position symmetry/commutativity state (Neither/Symmetric/Commutative/Both) |
| Virtual array | Type-level iteration source; erases in codegen |

### Guard expression delimiter

A match arm's `if` guard and a recursive-array arm's `while` guard accept
expressions up to the arm's `->`. Parentheses, brackets and braces enclose
nested expressions, including lambda bodies and arrow types. A lambda written
at guard depth must be parenthesised: `if (lambda(v) -> v > 0)(n) -> ...`.
An unparenthesised trailing lambda is ambiguous and is refused with BL1003.
Parenthesise an arrow-type ascription as well. Previously accepted guards keep
their existing precedence and syntax tree.
