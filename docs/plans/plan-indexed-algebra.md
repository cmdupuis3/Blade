# Scoped algebra over typed index domains

Status: EXPERIMENTAL 2026-12-22, reviewed 2026-12-25. Not on master. The first
implementation (`codex/alias-float-correspondence`, baseline `fa9173e4`) is
merged with master `2cc77d2b` on `claude/indexed-algebra-review`. The owner's
rulings of 2026-12-25 are in the next section. Where the older sections
below disagree with it, the next section holds.

## Rulings and direction, 2026-12-25

The owner's rulings, after the review of the first implementation:

1. **The marker is a request, as `|> compute` is.** In the end compiled code
   applies every admitted rewrite without it. `|> algebra` stays useful where
   a lane does not do the work by itself: the interpreter, a notebook cell.
   The name may be a misnomer for now.
2. **Do not rewrite what the back end rewrites anyway.** The layer is for
   accuracy that g++ and LLVM cannot deliver, and it should grow well past
   identities inside one cell.
3. **Compensated arithmetic is not to be sacrificed unnecessarily.** Balance
   the two, or marry them.
4. **Algebra runs early**, and this plan is reconciled with
   [NaN as poison](plan-nan-poison.md).

### The design session behind this plan

The plan came out of a discussion between the owner and ChatGPT on
2026-12-21 and 22 ("Floating Point Philosophy"), read on 2026-12-25 from the
owner's export. What it settled, and where the plan below moved away from it:

- **The aim, in the owner's words.** "I'm not especially concerned about
  conforming to IEEE results of dense array reductions, for example, versus
  a symmetric reduction with deduced values. What I mean is, if we can use
  e.g. antisymmetry to prove that some element should be 0, then we can use
  that directly rather than hope that the dense result would have its ulps
  cancel. Likewise with something like (1 + 1e16) - 1e16 yielding 1 or 0."
  The machinery is to reach "higher accuracy than ordinary, without
  conforming to the usual standards".
- **Scope: levels 1 and 2.** Local identities and cancellation; polynomial
  equivalence, factoring, symmetry decomposition. Numerical stability
  analysis "sparingly, where needed". General symbolic mathematics is not a
  goal. The question the layer answers is whether an expression has a
  property that permits a transformation, not what its simplest form is.
  Everything outside the ring stays an opaque atom.
- **Structure is rigid, algebra is flexible.** The owner, on a separable sum
  over a product: it "should maybe not be refactored automagically, because
  part of the value in Blade is the compiler feedback from iterating
  incorrectly". So the layer removes work the declared structure makes
  redundant, and it never chooses the structure. A change of algorithm is
  advice. This is the "Contract" section below.
- **The marker is an effort scope.** `|> algebra |> compute` asks for
  complete normalization of that computation, while the program as a whole
  may run under a fast budget. Fast and thorough say how hard the compiler
  looks. They do not say what is legal, and they are independent of
  reproducibility.
- **Three numerical policies** (ChatGPT's proposal, inside a direction the
  owner called excellent; not ruled one by one): *algebraic*, the default,
  permits mathematically justified transformations; *accurate* adds stronger
  accumulation and error guarantees; *reproducible* keeps the written order
  and rounding.
- **Rounding boundaries.** The layer's vocabulary was to include "explicit
  rounding and conversion boundaries", and rules for NaN, infinities and
  signed zero were to be kept "separate from the freedom to reassociate
  ordinary finite arithmetic".

The session's design therefore has the algebraic policy as the default, and
the marker gives no permission. The plan then made the marker double as the
permission for a float rewrite, as a conservative release policy that it
proposed for review ("Evidence and numerical policy" below). Ruling 1 above
is the session's design again. The rest of this
section follows it: reproducible is `where repro` (C1), a rounding boundary
is C2, accurate is C3.

### What the layer rewrites

| Rewrite | Who else can do it | This layer |
|---|---|---|
| An integer ring identity inside one cell, `(x + 7) - 7` | g++ and LLVM, in every compiled build | Analysed and left alone. Rewritten on request, for the interpreter. BUILT 2026-12-25 |
| Odd terms over a complete antisymmetric pair fold | Nobody: it needs the index type | Automatic for integers, in every build. BUILT. Floats: see below |
| A float identity, `(x + 1.0e16) - 1.0e16` | Nobody: IEEE arithmetic forbids it without a licence | The purpose of the layer. Today behind the marker and a literal range. PROVISIONAL |

### What is built, and what is provisional

- **Built and exact:** the integer rewrites above. They give the same bits as
  the written program, so a reproducible build takes them too (since
  2026-12-25; before that `BLADE_FP_REPRO=1` declined them, and `test
  opt-diff` and `test interp` never saw the pass).
- **Provisional: the float rule.** The delivery sequence below said to decide
  the float policy before any rewrite that changes rounding. The first
  implementation did both at once, and formalism 10.1 described the result as
  the language's rule. It has not been ruled. As built, a float rewrite needs
  the marker, and integral inputs below 1e300 (1e35 for Float32) read from
  literal arrays in the source. It therefore fires on test programs only. It
  proves a real-polynomial identity, which the float pair law round rejected
  as a proof of a float law. It stays as a witness until the three kinds below
  replace it.
- **Open: a marked map cannot be differentiated** (measured 2027-01-01).
  With `w = method_for(v) <@> f |> algebra |> compute` and a fold of `w`,
  `ad.grad` refuses with BL5500 ("no statically-known extent"). Without the
  marker it gives the gradient. The derivative pass runs before typing and
  does not see through `algebra(...)`. The marker may not change what a
  program means, so the pass has to read it as its argument.
- **Open from the review:** a declined request says nothing at compile time
  (only `blade plan` does); `BLADE_ALGEBRA=off` leaves marked maps rewritten,
  so `test opt-diff` cannot compare them; `OptimizerPlans.AlgebraRegions` is
  written and never read; `plus` in `OptimizeAlgebra.fs` repeats
  `foldKernelBuiltinOp` and `foldReorderLicensed`; the float witnesses are in
  `tests/check-algebra.py`, outside the harness and CI.

### Floats: three kinds of rewrite

The first implementation put all three behind one marker and one range rule.
They need different permissions.

| Kind | Example | Permission |
|---|---|---|
| 1. The same bits | `(x + 4.0) - 4.0` where `x` is an integer below 2^53: every intermediate is exact | None. A range proof is enough. Automatic |
| 2. A licensed sum, regrouped | Odd terms of a mixed kernel over an antisymmetric pair fold | The fold's own reorder licence, and one new clause (below). Automatic. `where repro` keeps the written form |
| 3. A different, more accurate value | `(x + 1.0e16) - 1.0e16` to `x` | Changes the answer. Depends on the rule for compensated arithmetic (below) |

**Kind 1** needs ranges. The source is the fact pass of
[NaN as poison, section 6](plan-nan-poison.md#6-proving-it-away): a literal,
`Float64(i)`, an index and `Float64<min=a, max=b>` are finite with known
bounds. One pass serves both plans. It replaces `bounds` in
`OptimizeAlgebra.fs`, which reads literal arrays only.

**Kind 2** is exact in the worst case if parity is read off the kernel TREE,
as `parityOf` in `OrbitFold.fs` does, and not off the normalized polynomial.
`+`, `-` and `*` round the same way for `x` and `-x`. So a term that is odd as
written has exactly opposite values at the two mirrored cells, and the pair
sums to exactly zero. Dropping the pair is then one association of the sum.
The clause the contract needs:

> A licensed `+` fold may regroup the top-level summands of its map kernel
> together with its own terms.

Contraction already crosses that boundary (a fold's `+` fused with the
kernel's `*`). With the clause, the float projection needs no marker. For
finite terms it needs no range either. The one difference left is an odd
term that is infinite: it gives `inf - inf` as written and nothing when
dropped. The ruling of 2026-12-27 on NaN covers that case ("Order, and
NaN"). The lemma belongs in `proofs/floats/BladeFloatMirror.v`.

**Kind 3** is where accuracy and compensated arithmetic meet.

### Compensated arithmetic

The same real-number identity that recovers `(x + 1.0e16) - 1.0e16 = x` also
deletes error-free transformations. `(a + b) - a` is how a program reads back
the part of `b` that survived the sum; its difference from `b` is the
rounding error that Kahan summation carries. As polynomials both are trivial.
Neither shape nor range tells the two apart: the rounding trick
`(x + 6755399441055744.0) - 6755399441055744.0` and the owner's example are
the same expression in the same range.

So intent has to come from the program. Proposed rules, to be ruled:

- **C1. `where repro` keeps arithmetic as written.** Built. It is already
  what such code needs, because contraction can change a product's error
  term today.
- **C2. A shared float intermediate is a rounding boundary.** A `let` used
  more than once, a parameter, a stored cell and another map's cell are atoms
  of the polynomial. Every error-free transformation uses the rounded sum
  twice (once as the result, once to measure it), so the usual spellings of
  two-sum, Kahan and Neumaier are kept by construction, with no pattern
  matching. Today the analysis is stricter: any `let` in a kernel makes the
  cell opaque.
- **C3. Compensated arithmetic becomes first-class.** `two_sum(a, b)` and
  `two_prod(a, b)` as tuple-valued intrinsics beside `fma`, and a compensated
  form of the `+` fold. Each lane emits them with a rounding boundary. The
  layer knows what they mean (the sum, and its exact error), keeps them, and
  may introduce them. This is the marriage: an identity removed and a
  compensation added are two ways to the same real value, and the layer
  picks the more accurate one.
- **C4. What is left** is a probe written as one expression with nothing
  shared, such as `((A + B) - A) - B` lifted over two arrays. Kind 3 turns it
  into zeros. The design session and ruling 1 both make the marker an effort
  scope and no permission, so kind 3 becomes automatic once C2 and C3 exist,
  and such a probe is then written with `two_sum` or under `where repro`.
  Until C2 and C3 are built, kind 3 keeps the marker. To confirm with the
  owner: that a single-expression probe then needs one of those two
  spellings.

### Accuracy rewrites worth building

Each is something a C++ compiler may not do, or cannot see. Herbie (Panchekha
et al., PLDI 2015) is the prior art for the cell-level ones; it ranks
candidates by sampled error, which the worst-case ruling of 2026-12-21 does
not allow, so each rule here needs a proved worst-case error bound that is
no larger than the written form's.

| Rewrite | Kind | Needs |
|---|---|---|
| Odd terms over an antisymmetric pair fold, floats | 2 | Tree parity; the clause |
| The orbit sum itself, simplified: write out the contributions of one orbit and normalize them, so that even and odd kernels are two cases of one rule. From the design session, its first step | 2 | The clause. Rank two is built for polynomials; higher ranks and other groups are not |
| An integrand that is odd under exchange of its bound indices, with no antisymmetric array in sight; a contraction of a symmetric with an antisymmetric array, which is zero | 2 | The Reynolds and parity deductions that exist, read at the fold. From the design session |
| `sum(x + c)` as `sum(x) + n * c` | 2 | The clause |
| A telescoping sum `sum(a(i + 1) - a(i))` as two cells | - | Advice first: it removes the traversal, and the session's rule for borderline cases is compiler feedback |
| `x * x - y * y` as `(x - y) * (x + y)` | 3 | Nothing new. Also removes the NaN that contraction makes in `sqrt(x * x - y * y)` at `x = y` (NaN as poison, 4.1) |
| `a * b - c * d` through `fma` | 3 | `fma` exists |
| A licensed `+` fold as a compensated or pairwise sum where the facts cannot bound its condition; a sum accumulated exactly and rounded once | 3 | C3. The session's "accurate" policy |
| A sum of integer-valued floats as an exact sum | 1 | The fact pass |
| `log(1.0 + x)`, `exp(x) - 1.0`, `sqrt(x * x + y * y)` as `log1p`, `expm1`, `hypot` | 3 | The intrinsics in every lane |
| Never expand a factored form: `(x - m) ^ 2` stays, `x * x - 2.0 * m * x + m * m` is advice | - | Built: emission reuses written subtrees only |

### Order, and NaN

The first plan already fixes both. Its words are in "Delivery sequence", step
2, and in "Evidence and numerical policy", items 1 and 4, below. This section
holds them against [NaN as poison](plan-nan-poison.md) and the failure
contract of formalism 2.4.

- **Position (step 2).** After the write rules
  (`refuseDeferredWritesAndUnorderedIfs`), width adaptation, seed resolution
  and deferred extent resolution. Before `Optimize.fuseSelectedTerminalModule`
  can consume a region. The code agrees: `OptimizeAlgebra.run` is the first
  optimizer pass in `Lowering.lowerTypedProgramWith`, and the kernels it
  clones join the program's callables before the next pass reads them. It
  runs before the lanes split, so the interpreter evaluates the rewritten
  program too. It stays there. The design session put it the same way:
  cancel "before performing any floating-point arithmetic", and exhaust the
  algebra "before committing to an execution strategy", in the context of
  the map's consumer.
- **Failures are kept (the contract, and item 1).** "Preserve the source
  diagnosis even when the answer simplifies to zero." A read that may fail
  still runs when it is multiplied by zero. Algebra declines across writes,
  unproved calls, guards and rounding conversions.
- **NaN (item 4).** A float rewrite needs finite operands, and range evidence
  for every affected intermediate **on both paths**. With unknown ranges the
  source stays. So where algebra fires, no NaN exists on either path: it
  neither makes one nor removes one.

Item 4 is the rule that fits NaN as poison, and it needs nothing new. Once a
NaN that reaches a store is a failure (BL8018), clause (b) of the failure
contract applies: a program whose statement fails under the reference
reading fails there, in every lane and build. A rewrite that removed the
NaN would break it. Item 4 cannot.

What follows:

- **Stores are untouched.** Algebra never drops a store, a cell or an axis.
  The list of tested stores in NaN as poison 2.1 does not change, and its
  tests go on the program algebra leaves. That is the order in the code
  since the merge of 2027-01-01: `OptimizeAlgebra.run`, then
  `NanPoison.markModule` (behind `BLADE_NAN_POISON`, off by default), then
  every other pass. A test is an operator in the cell's expression, which
  is no ring node, so the other order would stop algebra at every test.
- **Laundering points are opaque.** Comparisons, `^`, sort keys and the rest
  of NaN as poison 2.2 are not ring nodes, so no arithmetic moves across one.
- **The differentials need no exception.** NaN as poison 10 has `test
  opt-diff` check that a program stops at the same statement with every pass
  off. `test opt-diff` and `test interp` pin a reproducible build. There no
  float rewrite runs today, and only kind 1 will: it has a range proof by
  definition.
- **One fact pass.** The facts of NaN as poison 6 are the range evidence of
  item 4. They are to replace `bounds` in `OptimizeAlgebra.fs`. Master has
  the first of them (`NanPoison.factOf`: can this value be a NaN?) and no
  ranges yet.

Where the proposals of this section stand against item 4:

| Proposal | Against item 4 |
|---|---|
| Kind 1 | Inside it |
| Kind 3, cell rewrites | Inside it, and it stays there. A worst-case error bound needs the same ranges. `x * x - y * y` as `(x - y) * (x + y)` with proved ranges changes no stop: the NaN of NaN as poison 4.1 comes from contraction, not from the written arithmetic |
| Kind 3 on unbounded data | Needs the guarded variant item 4 defers: test the range once, keep the written evaluation on the other branch. Not built |
| Kind 2 with no range | Outside it, and **allowed by the ruling below**. An odd term that is infinite (a stored `inf`, or a cube that overflows) gives `inf - inf` as written and nothing when dropped. The program then completes where the written one stops |

Kind 2 with no range is the case a reassociated fold already is: the second
row of the table in NaN as poison 4.1. The owner ruled that plan's seven
points on 2026-12-27 (decision G848), and formalism 2.4 now says it: "a
licence covers the NaN too: where a build may reassociate a fold or fuse
`a * b + c`, it may meet a NaN that the written order does not, or miss one
that the written order does." So once the clause of kind 2 makes the
projection a regrouping of a licensed fold, it may miss the NaN and needs no
range. Until the clause is accepted the projection keeps item 4's range, as
built.

The orbit fold on master is stricter than it has to be. For a kernel proved odd it
still computes the half sum and adds its negation, so that an infinity
still shows (`OrbitFold.fs`, the header). The design session named the
alternative, "given appropriate domain guarantees, we could simply emit
zero", and asked for the rules on infinities to be explicit.

### Next steps

1. The owner rules on the clause of kind 2. The NaN half of that question
   was settled on 2026-12-27: with the clause, kind 2 needs no range. C4 has its direction from the design session; the owner confirms it.
2. Kind 2 by tree parity, replacing the marker and range rule for the orbit
   projection; the lemma in the float mirror model.
3. C2, with corpus witnesses of two-sum, Kahan and Neumaier that must keep
   their values in every build.
4. The fact pass, shared with NaN as poison; kind 1.
5. C3, then the fold and cell rewrites of the table.
6. The review's open items, and `tests/check-algebra.py` moved into the
   harness.

## Implementation checkpoint

The shipped subset is described in [formalism §10.1](../formalism.md#101-core).
The sections below retain the first design and its rollout criteria.

- [AlgebraRing.fs](../../src/AlgebraRing.fs) and [OrbitWalk.fs](../../src/OrbitWalk.fs)
  supply the exact algebra and the existing logical walk recognition.
  [OptimizeAlgebra.fs](../../src/OptimizeAlgebra.fs) checks the scalar
  candidate, projects a strict rank-two pair at its additive consumer and
  clones private kernels before backend scheduling.
- The reusable unit is a local map kernel. A nested map's output stays a
  parameter. Region facts are local to one lowering. Captured or opaque
  expressions do not share proofs across distinct callable IDs. Mark an
  effectful or body-local producer at its definition. A stored value cannot
  be reopened. The mixed-orbit rewrite requires a stored representative.
- Floating-point emission is opt-in for the affected map and conservative
  about integral bounds. Dynamic guards, subnormal error analysis, general
  polynomial synthesis, cross-module caching and guarantees for transforms
  such as AD are outside this version. Exact coefficient comparison does
  not confer a global accuracy guarantee.
- Factor advice recognizes a two-operand plain Cartesian map and describes
  a possible full additive consumer. No change of iteration algorithm is
  licensed. General dependence analysis through opaque calls is deferred.
- Run `blade test algebra` and `python tests/check-algebra.py` after a
  Release build. The latter checks deliberate policy-dependent differences,
  the large cubic witness, range refusals, plan evidence and effort limits.
  The pre-existing Rocq correspondence suite checks the imported decisions
  only. It does not prove the new optimizer.

## Contract

Blade checks the iteration the author wrote. Within that structure it may
simplify scalar expressions and combine contributions whose relationship
follows from the index types and proven symmetries. The initial scope is
local identities and bounded polynomial algebra (levels 1 and 2). Numerical
analysis is limited to safety checks and specific known failure cases.

**Preserve the source diagnosis even when the answer simplifies to zero.**
Apply this rule to warnings, rejected programs, observable effects and
failures. Keep the source traversal in `blade plan` even when no arithmetic
survives. Leave the choice of a different algorithm to the author.

| Candidate | Decision in v1 |
|---|---|
| Collect like terms, cancel opposites, extract a common scalar factor within a cell | Integers: on request only, since the compiled lanes fold them (ruling 2). Floats: provisional |
| Remove odd contributions over a complete antisymmetric orbit | Eligible with proof of closure and multiplicities |
| Reuse an invariant scalar | Let existing hoisting decide placement |
| Split a Cartesian sum into separate reductions, change the folded axes or introduce a new intermediate reduction | Advice only, including under explicit `algebra` |
| Substitute zip for an outer product, infer a missing constraint, reorder a recurrence or relax an index check | Never |

For example, for `type K = <I, J>`, a sum over K of
`f(i) + g(j) + h(i)*q(j)` stays a sum over K. Report the factor dependencies
and possible O(|I| + |J|) formulation in `blade plan` only when a full,
independent product and applicable sum laws are proven. In particular, a
band, mask or set of keys does not inherit that conclusion from its shape.
Do not issue a new default warning for an explicitly requested product.
An accidental product still gets the existing BL4004 where applicable.
Use [the product rules](../formalism.md) for the nominal factors after
flattening. Distinguish occurrences even in `<I, I>`.

## Surface and scope

Proposed examples, with X and Y arrays and each kernel returning a scalar.

```blade sketch
let p = method_for(X, X) <@> left_kernel |> algebra
let q = method_for(Y, Y) <@> right_kernel |> algebra
let cells = method_for(zip(p, q)) <@> combine
let a = cells |> compute
let b = cells |> algebra |> compute
let s = reduce(p, (+), axes = 2)
```

- `algebra : Computation α -> Computation α` is a compile-time request.
  It never forces a map, creates storage, releases a borrow, changes whether
  a value prints, or changes rank, layout, units or precision. Existing
  forcing rules at call, tuple, local binding and copy sites still apply.
  Initially accept deferred maps. Diagnose a stored value or an already
  evaluated scalar with guidance to move the marker before the consumer.
- Finish p and q separately. A later consumer sees each normalized result as
  a shared, opaque expression with a summary. In a, ordinary effort applies
  to `combine`. In b, exhaust the local rules for `combine` using both
  summaries. Neither spelling recursively expands p or q. To request one
  larger region, mark the combined expression and leave its inner maps
  unmarked. Repeating the marker on the same expression is idempotent.
- For s the marker covers p's cell algebra. The reduction may use its summary
  to prove a complete orbit at this use. It never exports a cancellation
  back to p or to a different consumer. A strict request for the reduction
  itself would need a deferred fold surface. Defer that language extension.
- Cache per compilation and concrete specialization. Key by region, typed
  operand identities and orientations, factor positions, captures, arithmetic
  policy and rule version. Include demand and folded axes for consumer facts.
  Share completed results only. Never let a partial fast result satisfy a
  strict request. Track distinct nodes, visits, products and coefficient
  growth so shared DAGs and huge constants cannot evade limits.

| Effort | Required behavior |
|---|---|
| Fast, default | Cheap local rules and a small per-region normalization budget. Retain a proven simplification or the source on exhaustion. |
| Thorough, build option | Same legality rules with larger deterministic budgets and the full v1 rule set. Record any incomplete region. |
| Explicit `\|> algebra`, either build | Complete the supported rules for that region or issue a source diagnostic. Charge it independently of other expressions. |

Completion means one canonical polynomial for the admitted scalar fragment,
followed by a deterministic common-factor pass and the applicable orbit
checks at eligible consumers. A normal form proves an identity. It need
never be emitted as expanded arithmetic. Opaque inputs are declared leaves,
listed in the plan. Reject an unsupported marked root, an exhausted hard
limit or a lost request. Report the span, first reason, counters and a
suggestion to mark smaller producers. A completed analysis may retain the
source when no safe improvement exists. Report that distinction explicitly.
No promise of global minimum operation count, runtime or rounding error.

## First end-to-end case

Use [symmetry/113](../../tests/corpus/symmetry/113_orbit_fold_antisym2_even_odd_kernels.blade).
At the baseline, `blade plan` reports separate positive and negative
accumulators for `general`. The odd case still forms a sum and its negative.
The target is a single pass over the same strict pool for the mixed case.

This small baseline uses only current syntax. The three strict cells have
squares 1, 4 and 1. Both forms must give 30 including the nine constants.

```blade check
type Part = Idx<3>
let x = method_for(range<Part>) <@> lambda(i) -> Float64(i) |> compute
let l = method_for(x, x) <@> lambda(a, b) where anticomm(a, b) -> a - b |> compute
let mixed = reduce(method_for(range<Part>) <@> lambda(i) ->
    reduce(method_for(range<Part>) <@> lambda(j) ->
        l(i, j) * l(i, j) * l(i, j) + l(i, j) * l(i, j) + 2.0, (+)), (+))
let even = reduce(method_for(range<Part>) <@> lambda(i) ->
    reduce(method_for(range<Part>) <@> lambda(j) ->
        l(i, j) * l(i, j) + 2.0, (+)), (+))
// EXPECT: mixed = 30.0
// EXPECT: even = 30.0
```

For an antisymmetric n by n array L, let f(x) = x³ + x² + 2. In exact
arithmetic each mirrored pair contributes 2x² + 4. Each of the n diagonal
cells contributes f(0) = 2. Hence the full result is
`2 * sum(i < j, L(i,j)^2) + 2*n^2`. Use this as an oracle. The implementation
can keep the existing weight and diagonal machinery by replacing the
per-member polynomial with `x*x + 2` and using the even path. No cubic
product, no second accumulator, no new traversal. Keep the outer seed once.

Start with rank two, a full licensed additive fold, a known strict source
and one scalar read up to permutation. Prove every swapped coordinate is
present with equal multiplicity. A single row, a triangular restriction,
an asymmetric predicate or unmatched weights fails this test. Check the
zero class separately, including a singleton domain with an empty strict
pool. Never turn an empty unseeded reduction into a successful zero.
A proven pure odd polynomial can drop its paired arithmetic only when the
remaining evaluation obligations are discharged. Keep producer elimination
out of this first change.

## Evidence and numerical policy

The following conservative release policy is proposed for review. Keep the
existing implicit floating-point licenses intact until the broader arithmetic
contract is adopted. Fast and thorough govern effort independently of what
arithmetic changes are legal.

1. Check the original program through specialization, symmetry claims,
   borrow checks, subscript and failure checks. Preserve evaluation points,
   diagnostics and source spans. A potentially failing read times zero still
   runs. Use `IRTotality`, `scheduleMayWriteIn`, `aliasWriteClosure` and
   `storedArrayProof` where needed. Decline across writes, unproved calls,
   guards, rounding conversions, explicit FMA, materialized boundaries and
   observations of intermediate results. Do not derive execution rights from
   a sampled or trusted claim alone.
2. Keep separate evidence for index identity, exact polynomial equivalence
   and permission to change rounding. Use the branch's certified root **and
   transformation word** for view aliases. Preserve orientation, visibility
   and write guards. A copy does not establish shared storage. Two unrelated
   arrays with identical factors are distinct atoms. Reuse the decisions in
   [the alias and float proofs](../proofs.md#bladeviewaliasv-6-theorems)
   only within their premises. Neither `floatPairLaw` nor the mirror theorem
   proves finiteness or arbitrary real-ring rewrites.
3. Admit width-preserving integer ring operations modulo the element width.
   For Float32/64 form exact dyadics from the actual rounded operands.
   Initially allow new real-algebra rounding changes only in explicitly
   marked arithmetic with a proven safe domain. Keep unmarked programs on
   existing licenses. Record further opportunities in analysis mode.
   `where repro` and build repro take precedence. Retain the original
   evaluation where required and report the blocked rewrite. No new
   blanket fast-math flags.
4. Require finite operands and sufficient range evidence for affected
   intermediates on both paths. Treat NaN, infinities, overflow, subnormal
   sensitivity and observable signed zero conservatively. Start with
   statically bounded witnesses. For unknown ranges retain the source.
   A later guarded variant must preserve original evaluation on fallback
   without duplicating effects. An exact ring proof alone cannot justify
   changing `(x-y)^2` to the expanded polynomial. Preserve existing
   factorizations and reject candidates introducing risky intermediate
   cancellation. No general numerical search in v1.

A useful distinction for tests is that `(x + y) - y` has the same y twice.
Three independent dynamic inputs to `x + y + z` do not establish `z = -y`.
Keep [symmetry/086](../../tests/corpus/symmetry/086_comm_float_canonical_evaluation_licence.blade)
unchanged. Add a separate marked binary64 witness with a known repeated
term, x = 1 and y = 1e16. Expect 1 under the proposed algebraic policy and
0 under strict evaluation. Never infer cancellation from one sample.

## Delivery sequence

Each step should be independently reviewable. Keep emission unchanged through step 2.

(2026-12-25: the first implementation built steps 1 to 3 in one commit, the
float rewrite included, before the float policy was decided. "Rulings and
direction" above says what stands.)

### 1. Freeze the baseline and build the analysis

- Record `blade plan --json` results for symmetry/086 and 113, including
  `general`, `odd`, `abs_seeded` and `lone`. Pin warning and refusal
  behavior before adding syntax. Check both named and anonymous compact
  maps from commits `184ea788` and `3a972e5d`.
- Extract only the rational and polynomial primitives from
  [Deduce.fs](../../src/Deduce.fs) into a small shared module. Leave its
  typed claim prover, caps and authority unchanged. Add an IR adapter for
  literals, stable typed atoms, unary negation, addition, subtraction and
  multiplication. Start with syntactic common factors. Keep division, powers
  outside repeated multiplication and general calls opaque. Do not use the
  claim prover's string rendering to reconstruct executable code.
- Represent a region by its original DAG, typed atom table, factor
  dependencies, polynomial, effect and range facts, and replayable rule
  decisions. Use the existing caps (512 terms, 20,000 product pairs,
  64 inlines, 50,000 visits) as calibration data, not a change to deduction.
  Test exact budget boundaries with injected tiny limits. Keep stack guards.
- Register new files in dependency order in [Blade.fsproj](../../Blade.fsproj).
  Put analysis before its first consumer. The optimizer builds before
  `OrbitFold.fs`, so extract reusable orbit facts into an earlier module.
  Do not call backend recognition from the type checker.

**Exit:** the analyzer identifies the surviving even polynomial in 113
and the separable product as advice, with identical emitted code, existing
claim decisions and diagnostics. Compare the branch proof bridge before
and after extraction.

### 2. Carry explicit requests without forcing them

- [ParserGrammar.fs](../../src/ParserGrammar.fs) already desugars ordinary
  pipe targets to calls. Prefer a shadowable builtin handled during inference
  over another reserved spelling. Check both `algebra(p)` and the pipe form,
  respecting a user function named algebra. Unlike `ExprCompute`, retain
  the deferred type and all existing identity and borrow judgments.
- Give each request a source span and region ID. Preserve it through typed
  substitutions, specialization, deferred references and cloning. Track
  the concrete binding or use, never the source span alone. Keep AD on the
  original typed program. A specialization or differentiation path that
  cannot transport the marker must diagnose it. Never silently discard one.
- In [Lowering.fs](../../src/Lowering.fs), run after
  `refuseDeferredWritesAndUnorderedIfs`, width adaptation, effective seed
  resolution and deferred extent resolution. Start before
  `Optimize.fuseSelectedTerminalModule` can consume a region. Recompute
  affected callable and use facts after any later rewrite. Do not leave
  stale references in plans or foreign-use sets.
- Store per-run summaries and decisions in `OptimizePlans.OptimizerPlans`.
  Record `algebra v1` in text and JSON with subject, span, source domain,
  effort, limits used, completion, reuse, proof, applied rule or first
  decline and separate advice. Example for 113 before emission changes:
  `general | I × I | complete orbit | odd cubic cancels | analysis only`.
  Register proposed `BLADE_ALGEBRA=off|fast|thorough` in `Knobs.fs`, with
  one per-call parser, harness reset, cache and optimizer gate coverage.
  Off disables automatic work only. An explicit request remains binding.

**Exit:** changing an unrelated large expression cannot starve a marked
producer. A marked producer used twice is normalized once per specialization.
Test the same marker with one materializing consumer and one fold, and two
independent scopes feeding an outer marker. Check negative cases for a
stored value, a forbidden write, an unknown consumer and a hard limit.

### 3. Emit local arithmetic, then extend to full orbits

1. Rewrite scalar cells in shared IR. Start with integer cancellation and
   factor extraction, then the bounded explicit float witness. Use the
   existing admission builder and publish the proof and policy for every
   change. Never widen types silently or create a different axis.
2. For the full fold, build a consumer-private replacement of the mapped
   polynomial with its even terms. For a stored antisymmetric L, preserve
   the original read of L, map only the surviving terms and pass the full
   fold to the existing planner. When a producer marker sits upstream of
   an ordinary consumer, use its summary only within the consumer's own
   permissions. For the first float witness mark the map applying f to
   L, so the arithmetic affected by the projection is in scope.
3. Realize the equivalent logical computation in shared IR before backend
   selection. Then [OrbitFold.fs](../../src/OrbitFold.fs) can recognize
   `PEven` and reuse `OrbitPlan` weights, zero class and `OuterSeed`.
   Audit compact row classes, C++ and LLVM, including builds with orbit
   scheduling disabled. The interpreter must see the simplified logical
   computation too. Keep strict paths and unsupported devices on their
   legal source form. Check that an emitted plan matches the actual route.
4. Add advisory separability reporting for full products only after the
   unchanged-traversal tests pass. Defer higher ranks, multiple compact
   reads, arbitrary group actions and inter-module summary persistence.

**Exit:** matched and declined cases pass the verification matrix below.
Document the approved arithmetic contract and surface in
[formalism.md](../formalism.md), [features.md](../features.md) and the knob
notes. Update the generated knob index and walker census where applicable.

## Verification and rollout

| Area | Required evidence |
|---|---|
| Source structure | Same BL4004 on distinct co-iterable operands in implicit outer form. Keep explicit outer and zip distinct, BL3033 in diagnostics/050–051, BL4005 on a borrowed write and BL8006 on a required invalid read. Pin the original axes and absence of a split plan on the product example. |
| Branch correspondence | Structural-identity cases 055–060, mixed and negative view chains, shadowing, mutation and dense ascription. Build the Rocq project per [proofs/README.md](../../proofs/README.md), then run `dotnet fsi proofs/check-view-float.fsx` against the new Release assembly. |
| Arithmetic | Exhaust small integer grids and swapped pairs against independent exact sums. Check width-specific float witnesses against exact dyadic references. For a 2×2 antisymmetric array with entry 2^54 the mixed result is 2^109 + 8 before final binary64 rounding. Include both signed zeros, NaN, infinities, subnormals and near-overflow declines. |
| Orbit coverage | Verify diagonal-only, seeded, unseeded empty, row-only, masked and full domains, multiple consumers, and a scalar factor depending on one axis. Confirm one accumulator and no cubic in the admitted mixed fold. Verify no lost seed, failure, write or subsequent consumer. |
| Effort and cost | Compare fast, thorough, explicit and automatic-off on the same programs. Count visits, peak terms and cache hits for repeated DAGs, products of sums and separately marked subregions. Measure compile time on a fixed sample before choosing default limits. |
| Regression | Release build with zero warnings. Run `blade test ring-prover`, `structural-identity`, `symmetry`, `diagnostics`, `deferred-borrow`, new `algebra` corpus, `docs` and `knobs` suites. Run `interp`, `llvm`, `opt-diff` and `opt-diff-licensed` on affected directories. Check totals and skips. |

Reproducible differentials must stay byte-identical. A shared optimizer bug
can pass interpreter comparisons, so retain the independent mathematical
oracle and plan assertions. Put intentionally different floating-point
answers in a dedicated policy test with separate expected values. Do not
loosen a global tolerance or silently change an existing corpus pin.

**First implementation commit:** analysis-only mixed-orbit witness,
source-diagnostic regressions and a plan record. Decide the opt-in float
policy, including signed zero and range admission, before enabling a
rounding-changing rewrite. The branch's current proof coverage remains
unchanged until new theorems and executable comparisons land.
