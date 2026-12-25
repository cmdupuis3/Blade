# Scoped algebra over typed index domains

Status: EXPERIMENTAL 2026-12-22. Initial implementation on
`codex/alias-float-correspondence`. Baseline `fa9173e4`.

## Implementation checkpoint

The shipped subset is described in [formalism §10.1](../formalism.md#101-core).
The sections below retain the broader design and rollout criteria.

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
| Collect like terms, cancel opposites, extract a common scalar factor within a cell | Eligible after arithmetic and effect checks |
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
