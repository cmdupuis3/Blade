# Identity, structural transpose, and compute

## Shared algebra implemented; the equality deduction is enabled

**Status, 2026-12-20.** Step 1 of "What to implement in Blade" below is
built on `claude/identity-transform-deductions`: a chain of transposes,
negations and conjugations over a stable root is interned by its summary,
so a neutral chain joins its root's class and equal views share (rule
`structural-identity v1`, formalism §8.3 "Structural views"). The first
slice of step 2 is built too: two views that differ by a negation form one
storage group under a proved kernel law (rule `relative-action v1`,
formalism §8.3 "Relative views"). **2026-12-21:** steps 3 to 5 are built in
their first versions: an odd integer pair law infers `AntisymIdx`, and the
private mirror (option B) is selected for a computed pair space under a
declared dense layout, with its traversal judged on its own and every
observation of the dense elaboration kept (rule `private-mirror v1`,
formalism §8.3 "Private mirrors"; "Built: steps 3 to 5" below). The same
day, after landing: floats in the antisymmetric deduction, a mirror fill for
`decompact`, the leak of a returned conversion's operand, and three findings
of an outside review ("After landing: follow-ups" below).

[StructuralTransform.fs](../../src/StructuralTransform.fs) now owns the
uniform transformation algebra. The compiler uses it at these existing
decision points.

| Consumer | Shared operation | Decision that stays local |
|---|---|---|
| `OptimizeTranspose.tnfNormal` | Fold swaps and action bits, synthesize the existing minimal swap order, replay both components | Typed chain extraction, copy cost, alias and effect checks |
| `IRStorage.behaviorFor` | One mirror per simple class supplies the class, whole-pool transpose and scalar read | Rank checks, strict diagonal, rectangular moves and wreath fold |
| `TypeCheckInferArith` | `signRoute` chooses reuse, dense gather or signed compact gather | Eligible ranks, units, base compatibility, joint parity and actual elaboration |
| `TypeCheckInferArrayOps` | Real versus complex Gram mirror | Same-array evidence and shape checks |
| `TypeCheckSupport.compactClassInheritError` | Required mirror for a simple or multilevel index | Interprocedural parity, conjunction with other claims and diagnostics |

| `TypeCheckSupport.operandIdentity` | `summarize` gives the sharing key (root, permutation, action) of a chain operand | Root stability, dense ascriptions, the fresh identity of every other operand |

The relative query is exercised directly by the comparison harness. No
type-checking or planning path consumes it. The equality query is consumed
by the loop formers, `gram` and the sharing partition of a call, as
described under "Built: step 1" below.

### Evidence before enabling deductions

[BladeSharedTransform.v](../../proofs/BladeSharedTransform.v) proves the
one-pass fold agrees with the earlier equations on words of any length.
Replaying a candidate with the same summary preserves every structural
read. The sign dispatch has separate mirror and zero proofs over exact
integer addition, subtraction and multiplication. Division decisions
retain their existing diagonal restrictions and have regression coverage.

[BladeStructuralAB.v](../../proofs/BladeStructuralAB.v) makes the two
proposed changes independently checkable.

* **A changes the typing judgment.** At a fixed type and rank, use the
  stripped root, version, permutation and action as the sharing key.
  Known positions have the same first-occurrence label exactly when
  their keys agree. Replacing either or both arguments with equal keys
  preserves the chosen pair layout and canonical reads. A dense comparison
  requires the additional kernel law. A stable double transpose passes
  the proposed equality test. A new version and a residual negation fail it.
* **B preserves the existing judgment.** Under a proved exchange law,
  compute a private inclusive triangle and recover dense logical reads
  through a mirror. A downstream consumer in the materialization calculus
  observes the same outputs, ordered effects, failure and store under
  either retention policy. This requires a pure total producer and a
  common stable base. It leaves actual source scheduling and profitability
  open. A canonical evaluation licence alone cannot change an already
  chosen dense result.

### Legible index types and traversal

Treat a name as a promise about the complete logical read and iteration
contract. Prefer a programmer's declared name when compatible. Otherwise
use a known class only when axes, nominal tags, representative order,
diagonal policy and payload action all agree. For example, two negations
cancel to the ordinary symmetric action only if the result also has the
right stored diagonal. A shifted mirror can use a triangular buffer
without qualifying as `SymIdx`.

For a structure that lacks a public name, keep the logical type at its
existing boundary. A plan or IDE explanation could show the following
without adding type syntax.

```text
Result      Array<Int64 like I, I>
Storage     private upper triangle in (i, p(j))
Partner     (p(j), inverse(p)(i))
Read        add b[j] - b[inverse(p)(i)] on reflected cells
Traversal   forward in packed order
```

If a new public class becomes useful, expose a stable named family or
user-declared alias with its reconstruction rule available on expansion.
Keep normalized words, compiler IDs and allocation choices out of types.
Changing a private plan should never rename a user value.

Keep forward contiguous traversal mandatory for this implementation.
It is a predictable performance heuristic. A future exception could admit
a reverse contiguous stream when no legal forward plan exists and target
measurements support it. Require a separate scheduling decision with
explicit plan output, unchanged logical order, strict reductions,
failure order and printed order. Reversal must never silently choose the
opposite canonical representative. No such exception is enabled.

## Proof follow-up from master `fd3ae94a`

The original proof round kept the compiler fixed. The tasks below cut across the
implementation phases in §6. Those phase numbers still describe the original rollout.

* **P1. Identity, substitution and structural normalization.** Start at the
  identities admitted by `loopOperandIdentity`. Follow the first-occurrence classes
  of `sharingInstanceHead` into a layout-sensitive call. Separate the evidence
  available at type checking from the equalities discovered in `OptimizeTranspose`.
* **P2. Borrowing and materialization.** Start at the root and use summaries
  consumed by `judgeBorrows`. Compare a finite saved payload with reads of the
  current mutable backing. Track which writes invalidate that comparison and
  which snapshots have to survive.

### P1 results

[BladeStructuralCalls.v](../../proofs/BladeStructuralCalls.v) starts after
alias eligibility and selection of the relevant parameters. It models a
single array sort per substitution. The F# judgements and the proofs line up
as follows.

| Implementation | What the proof establishes | Still required from the compiler |
|---|---|---|
| `Types.sameIdentity`, `TypeCheckSupport.loopOperandIdentity` | Certified aliases can be replaced simultaneously at a pair call without changing its return layout or its canonical reader, even under chains. | Correct interning, stable versions and a justification for each alias edge. |
| `TypeCheckSupport.sharingInstanceHead` | For any arity the first representative determines the label. Known arguments share exactly on equal stripped roots. Opaque positions get distinct labels. | The relevant positions, fresh sentinels, eligibility, variant rechecking and generic fallback. The layout proof covers a single eligible pair. |
| `OptimizeTranspose.tnfNormal` and its acceptance check | For arbitrary rank, equal composed permutations and commuting involutive payload actions give identical structural reads, including structural zeros. The normalized operand can replace the original inside an already typed call. | Valid axis types, bit-exact action laws, unchanged backing, and traversal legality. No claim that the swap search is minimal. |

The distinction between substitution theorems matters. `structural_substitution`
composes arbitrary operand chains at the level of reads. `alias_substitution`
also preserves the layout but requires a bare alias with the same root.
The latter proof needs no commutativity law. Comparing the canonical result
to an independently evaluated dense one needs exact exchange on equal inputs.

In a variant of `index-types/563`, Blade infers `SymIdx` for `f(Q,Q)` and a
dense result for `f(Q,transpose(transpose(Q,[0,1]),[0,1]))`. The optimizer
reports `2 copies -> 0` for the second call. **Keep the call's chosen type
and canonical region fixed during this rewrite.** Moving normalization into
the call judgement would change the language. Evaluate that proposal with
explicit return type, ascription and numerical compatibility tests.

### What changes if a double transpose counts as the same operand?

**Built 2026-12-20 as the "Proposed identity rule" column** (the owner's
standing decision of 2026-10-24 that the fastest way decides applies; the
rule is on a branch and is one function to turn off). Before it, formalism
§8.3 gave every non-variable argument a fresh class. For the Gram helper in
`tests/corpus/index-types/563`, let `T` exchange axes 0 and 1 of a square
dense matrix. These are results of `blade check` and `blade ide check`
on the Release build. The last column assumes an eligible direct call
with one stable version of `Q`.

| Expression | Current | Proposed identity rule |
|---|---|---|
| `f(Q,Q)` | `SymIdx` | `SymIdx` |
| `f(Q,T(Q))` | Dense | Dense for general Q |
| `f(Q,T(T(Q)))` | Dense, both copies eliminated | `SymIdx` |
| Same double swap, explicit `SymIdx<2,I>` | BL3001 | Accepted when the shared instance checks |
| Same double swap, explicit `I,I` | Accepted dense | Keep the dense elaboration |

A separate probe with both arguments spelled `T(Q)` inferred dense in
the IDE while `blade check` reported BL6001 for unresolved `T?10004` in
the generic helper. That failure was independent of the extension: an
inline `transpose` argument carried no type for call-site specialization
(`IR.exprTypeIfKnown`), so a generic callee whose array arguments were all
transposes learned nothing. Fixed with the rule (`structural-identity/002`,
`016`); under the rule the two equal views share and the result is packed.

1. **Define typed operand identity before call specialization.** In
   `TypeCheckSupport.sharingInstanceHead`, use one structural recognizer
   shared with direct loop operands and Gram deduction. A recognized
   operand carries a proved root, the logical version it reads, its typed
   coordinate map and its payload action. Compare effects, units, extents
   and index types before accepting a cancellation. A variable is the
   empty chain. An unrecognized expression still gets its own class.
   `compute` snapshots, rebindings, writes between argument evaluations,
   and aliases whose stability is unproved must not disappear by spelling.
2. **Recognize equality first.** Normalize well-typed pure chains using
   the same swap composition and action parity as `tnfNormal`. A neutral
   chain over the same version joins the root's class. Two nontrivial
   chains with the same normalized map and action can also share. Preserve
   adjacent-only grouping and recheck the specialization. No new syntax
   is necessary. The type decision must be deterministic with optimizer
   flags on or off and must be used by the interpreter and both emitters.
3. **Keep the existing escape hatches.** A declared dense result or a
   dense ascription keeps the generic dense elaboration, including
   evaluation order. Preserve independent AD slots and existing
   specialization exclusions. Inferred types, stored cardinalities,
   iteration domains, printing and representable downstream operations
   may change. A kernel carrying only a canonical-order licence can also
   change numerical results. Audit existing programs before enabling this.
4. **Keep unequal actions separate.** Use a second relation for operands
   with a known transform between them. Do not merge `Q` and `-Q` into
   one ordinary parameter class. A callee reading its second parameter
   must still get the transformed value. Specializing on that relation
   needs the residual action in the instance key and a kernel law for
   each use. Unknown effects or an unsupported mirror retain dense behavior.

### A group action can permit additional compact results

[BladeRelativeAction.v](../../proofs/BladeRelativeAction.v) checks these
ideas separately from today's type checker. At one fixed root and version,
the plain-axis permutations form a permutation group. Negation and
conjugation generate a commuting group of involutions on stored cells
(a representation of \(C_2\times C_2\), possibly nonfaithful).
The product description assumes the maps commute with those actions.
Type-changing permutations compose only when the intermediate types match.

`relative_sound` compares **both** normalized permutations. If they agree,
the remaining transform \(\rho\) is the XOR of the two action parities.
The same operation applies at every stored cell, with structural zeros
handled separately. This is a constant *operation*, not a constant value.
An index-type certificate may also replace a coordinate swap by an action,
as in `BladeLayout.transpose_negates_when_antisymmetric`. There is no
general rule that a transpose of an arbitrary dense matrix is one pointwise
operation on its rows.

For a pair kernel \(K\), write \(R_{ij}=K(q_i,\rho q_j)\). An exact
output mirror \(\mu\) works for every input exactly when

\[
  K(y,\rho x)=\mu\bigl(K(x,\rho y)\bigr).
\]

This is the exchange action of the two-element group on the two output
indices. `exchange_iff` proves necessity using a two-entry input and
sufficiency by substitution. `triangle_read` proves reconstruction from
the upper triangle. `strict_triangle` also requires a proof that the
diagonal is the representation's implicit zero. A fixed point under
negation need not be that zero in every scalar type.

A small compiler rule can combine two kernel certificates. If exchange
acts by \(s\), applying \(\rho\) to both arguments acts by \(t\), and
\(\rho^2=1\), the mirror is \(s\circ t\). Two commuting involutions give
an involutive mirror. This is a sufficient rule. A direct exchange proof
can cover other cases. The examples below use exact integer arithmetic.

| \(K(x,y)\) with \(\rho=-1\) | Result | Representation |
|---|---|---|
| \(xy\) | \(-q_i q_j\) | Symmetric |
| \(x+y\) | \(q_i-q_j\) | Antisymmetric with zero diagonal |
| \(x+y+xy\) | \(q_i-q_j-q_i q_j\) | Neither sign mirror, even though K commutes |
| Row dot product, antisymmetric Q and second operand \(Q^T\) | \(-q_i\cdot q_j\) | Symmetric by `antisymmetric_gram` |

For more axes, a permutation of contracted coordinates may survive if the
kernel has the corresponding invariance. This needs its own proof,
especially for strict reductions. A conjugating mirror needs the declared
diagonal and storage rules of its index type. The integer examples do not
license floating-point changes involving NaNs, infinities or signed zero.

[BladeKernelMirror.v](../../proofs/BladeKernelMirror.v) is an executable
prototype of a compiler decision for sign actions. Substitute the sign
of the second argument, then collect coefficients of
\(1,x,y,x^2,xy,y^2\). For symmetry the two linear coefficients must
agree, as must the two square coefficients. For antisymmetry each pair
must be opposite and both the constant and cross term must vanish. The
second test guarantees zero on the diagonal. `detect_sound` proves
reconstruction for the chosen result. The implementation admits sums,
differences and products of affine forms. It falls back to dense on
unsupported products, including higher degrees. Matching a polynomial
is an analysis step. Evaluation still uses the original kernel tree.

**Optimizer-only option.** Reuse the structural recognizer after typing to
cancel redundant copies or evaluate a proved mirror internally. Keep the
declared logical reads, observable layout, effects, failure behavior and
licensed forward traversal. If the final type is dense, satisfy that
boundary. Reconstructing the second half can save kernel work while
retaining dense output traffic. Changing the inferred type or authorizing
a new canonical evaluation belongs to the type judgement above.

### Full generalization from program structure

Keep **equality**, **relative transformation** and **result structure**
as three separate judgments. Equality can affect the sharing partition.
A relative transformation relates reads while preserving distinct argument
slots. A result structure needs a law of the consuming expression. Two
functions receiving the same pair can legitimately choose different layouts.

#### Construct the relative transformation

[BladeIndexedAction.v](../../proofs/BladeIndexedAction.v) starts with a
single operation \(F=(p_F,a_F)\). Its read at output index \(i\) is
\(a_F(i,Q[p_F(i)])\). The coordinate \(i\) may be an index tuple.
Composition in program order, first \(F\) then \(G\), is

\[
 p_{G\circ F}(i)=p_F(p_G(i)),\qquad
 a_{G\circ F}(i,x)=a_G(i,a_F(p_G(i),x)).
\]

This explains why a sign mask followed by a permutation has to permute
the mask too. Folding these equations handles arbitrary finite chains.
For bijective coordinates and invertible payload operations on a fixed
sort, these are group actions with the permutation acting on the indexed
operations by reindexing. Uniform commuting signs and conjugations are
the simpler case already handled in the transpose normalizer. Across
different shapes, compose only at matching types. Invertible typed maps
then form a groupoid. The current Rocq construction works at one sort.

For two reads \(L(Q),R(Q)\) from the same stable version, compute
\(H=R\circ L^{-1}\) when the inverse is certified. Otherwise try to
establish \(H\circ L=R\) directly. For example, if both sides first
gather the same possibly repeated indices and add different offsets,
subtracting the two offsets suffices. The gather never needs an inverse.
A residual that discards coordinates may still justify a read rewrite.
It cannot by itself justify a permutation of the output.

The executable fragment normalizes reads to
\(s_i Q[p(i)]+b_i\) over integers with \(s_i\in\{-1,1\}\).
The functions can be symbolic expressions of indices and stable parameters.
Examples include parity of a tile index, a dimension-dependent reversal
or a common captured scale that cancels before extracting the relative
map. Captures require the same dependency tracking as ordinary reads.
A compiler can compare normalized syntax, discharge simple range and
parity facts, then decline an unproved case. General equality of functions
is unnecessary. The proof takes index functions as inputs. Synthesizing
or efficiently comparing them from Blade IR remains compiler work.

#### Ask what a consumer preserves

Write \(u=L(Q)\). Each example below follows from the program without
inspecting array values. Use exact integer operations here.

| Logical cell \(C(i,j)\) | Partner of \((i,j)\) | Partner value from \(z=C(i,j)\) |
|---|---|---|
| \(u_i(s_j u_j)\) | \((j,i)\) | \(s_i s_j z\) |
| \(u_i+u_j+b_j\) | \((j,i)\) | \(z+b_i-b_j\) |
| \(u_i+u_{p(j)}+b_j\) | \((p(j),p^{-1}(i))\) | \(z+b_{p^{-1}(i)}-b_j\) |

An alternating \(s_i=(-1)^i\) makes the first result symmetric on
same-parity pairs and sign-reversing on opposite-parity pairs. Its
diagonal is generally nonzero. The second mirror can have infinite
order as a translation. The reverse step cancels it because its indices
are exchanged. In the last row, the fixed cells satisfy \(i=p(j)\).
Reversal puts them on the anti-diagonal. Storage still uses the ordinary
upper triangle in coordinates \((i,p(j))\). Calling the logical result
an ordinary symmetric matrix would give the wrong reads.

For several generators, prove the local law
\(C(g i)=a_g(i,C(i))\) once per generator. Compose along a path using
the current index. [BladeOrbitEmission.v](../../proofs/BladeOrbitEmission.v)
proves that different paths to a cell agree on actual payloads. A path
returning to its source fixes that payload. A strict triangle needs the
stronger fact that every omitted value equals the structural zero.
A supplied route proves coverage, and a separate separation condition
rules out storing two representatives of the same orbit. No enumeration
of all words or uniform orbit size is assumed. Consumers that require
strict order replay all logical visits, including repeats and fixed cells.

For the last row, the proof emits exactly \(n(n+1)/2\) forward consecutive
slots. Given \(k=p(j)\), use \(a=\min(i,k), d=\max(i,k)\) and read slot

\[
  a(2n-a+1)/2 + d-a.
\]

When \(i>k\), add \(b_j-b_{p^{-1}(i)}\) to the fetched representative.
The proof identifies the enumeration with BladeDMWF and reuses
BladeSafety's address calculation. It assumes the permutation respects
the finite domain and uses mathematical naturals for offsets. An emitter
still needs safe intermediate widths and a legal source traversal.

#### What to implement in Blade

1. **Recognize once.** Share a typed structural summary between
   `TypeCheckSupport.loopOperandIdentity`, `sharingInstanceHead`, direct
   loop deduction and `OptimizeTranspose.tnfNormal`. Keep the root,
   version, map, action and dependencies. Compare against one anchor per
   root. A proven neutral chain can join its class before specialization.
   Preserve existing eligibility, adjacency and independent AD slots.
2. **Compose laws.** Use the same rules for `TypeCheckInferArrayOps`
   transpose and Gram deduction, `TypeCheckInferArith` sign propagation,
   and `TypeCheckInferApply` joint parity and conjugation checks. Products
   multiply sign characters and sums preserve a common character.
   Keep operation-specific side conditions. For instance `S / A` must
   evaluate the diagonal division by zero. A sign alone cannot authorize
   its omission. Treat BladeLayout's symmetric and antisymmetric transpose
   laws as generator certificates. Distinguish exact identities from
   licensed canonical evaluations throughout.
3. **Choose a representable layout.** First reuse existing public index
   types when the whole read contract matches. For more general laws,
   keep a private representative enumeration, rank, route and action.
   Specialize those operations into index helpers. Do not allocate an
   \(n^2\) route table for a triangle. If a new structure escapes into
   an inferred result, specify its type identity, printed order, iteration,
   conversions and ABI first. A private optimization may reconstruct the
   existing dense boundary. It may only skip work with exact equivalence
   or an existing licence.
4. **Enforce traversal independently.** Derive a forward contiguous
   traversal for each required bulk stream. In the shifted example, the
   outer value can be hoisted and the inner value read in common order.
   A general permutation can make the offset or source stream indirect.
   Simplify the address, fuse a producer in the required order, use an
   independently legal conversion, or decline the specialization. Retain
   a legal existing implementation if available. No slow arbitrary
   traversal becomes legal just because the algebra works. The proof
   establishes forward destination slots. Cache optimality across all
   streams needs a layout and cost argument.
5. **Preserve observations.** Carry required dependencies through
   `Lowering` and the borrow checks. Choose reuse, recomputation or
   snapshots in planning side tables for both emitters. A logical
   `compute` fixes which version was observed. The interpreter remains
   an independent eager oracle. Preserve explicit dense elaborations,
   failure behavior and strict reduction order. Check type and value
   agreement with optimizations disabled.

The first user-visible step needs no new syntax. Double transposes of a
stable operand can infer the same result as the original operand. The
second can be entirely private while results still have existing types.
An exported shifted or signed layout would be a larger language change,
since iterating stored cells would expose its choice of representatives.

#### Built: step 1, equality (rule `structural-identity v1`)

`Types.ArrayIdentity` has the case `AIDMapped (root, perm, negated,
conjugated)`, the key of `BladeStructuralAB.key` without its version
component. `TypeCheckSupport.operandIdentity` is the one recognizer. Every
loop former, `gram` and `sharingInstanceHead` call it where they used to
mint a fresh literal identity for a non-variable operand.

| Part | Where | Rule |
|---|---|---|
| Chain | `structuralChainOf` | `TExprTranspose`, `TExprArrayNegate` and `TExprArrayConjugate` nodes over a bare variable of a stored-shape array type. A conjugation over a real element type is dropped. |
| Summary | `StructuralTransform.summarize` | The fold the transpose normal form uses. A neutral summary gives the root's own identity. Any other gives `AIDMapped`. Both sit under an `AIDAlias` carrying the chain as written. |
| Version | `structuralRootStability` | The root is a member of a pure deferred alias class, or of a stored alias class whose root form is stored and for which the module's never-written proof holds over the root and the name read. Module level only. |
| Named views | `recordStructuralViewMember`, `TypeEnv.StructuralViewBinders`, `StructuralViewNames` | A module-level plain unascribed `let C = <chain>` over a stable root, with the never-written proof holding over `C`, names its view. The view takes the binder's identity, so `C` itself is unchanged for every existing consumer. A chain over `C` is read through to the root. Views are keyed by the root's alias class, so a name cannot split two operands that were equal before it (a Codex review finding, `021`). |
| Escape hatches | `loopOperandIdentity`, `sharingInstanceHead` | A dense ascription re-checks with fresh identities. Ineligible callees keep the generic declaration. AD slots are untouched. |
| Record | `blade plan` | `[structural-identity v1] <chain>: applied [...]` or `declined -- <first failed condition>`. |

The version component of the Rocq key is discharged by the stability proof:
one version exists for the whole program. A root that is written anywhere
declines, which is the `Input q 1 t` row of `a_and_b_differ`.

Evidence. Corpus `tests/corpus/structural-identity/001`-`021` pass in the
default lane, the interpreter differential, the LLVM differential (five
refused by the lane for reasons that predate the rule) and both optimizer
differentials. A sweep of the 200 corpus, example and doc programs that
spell a transpose, a conjugation or a unary minus in an argument position
found three existing programs where the rule applies (`index-types/560`,
`562`, `563`), each with a single view and no change of type or output.
The comparison script has eighteen new rows against `layoutA`.

Open after step 1.

* **Callable bodies.** A chain over a parameter or a local is its own
  class. Admitting it needs the callee's write effects at the call being
  judged, since a callee can write a caller's array through a captured name.
* **Duplicate and neutral named views.** The first binding of a view names
  it. A second binding of the same view, and a binding of a neutral chain
  (`let C = transpose(transpose(M, [0, 1]), [0, 1])`), keep their own
  identities beside the first name or the root. Joining them needs the
  stored-alias cross-check against the read-only alias plan.
* **Incremental checking.** The never-written proof is module-wide, so a
  notebook that checks an early cell before a later write inherits the open
  item of the stored-alias rule.
* **Steps 3 to 5.** Private layouts, their traversal and the planning side
  tables are not started. Step 2 has its first slice, below.

#### Built: step 2, first slice (rule `relative-action v1`)

The owner asked for it on 2026-12-20 ("Build step 2"). It is built as the
design below describes, with two differences from Codex's advice, both
wider.

* **Element types.** Floats are admitted, not only `Int32` / `Int64`,
  through two judgments written for this rule: `Deduce.exactSwapInvariant`
  (the two orders are one computation up to exchanging the operands of
  commutative operations) and `Deduce.exactJointSign` (each sign flip is
  carried exactly by the operation it passes through, by arithmetic: a
  product in both, a quotient in floats only, a sum of flipped terms in
  integers only).
* **Row kernels.** `prodsum(a, b)` over rows is admitted, read as
  `reduce(a * b, (+))` for the two exact queries
  (`TypeCheckInferApply.prodsumAsFold`). A jointly even product is the
  same bits under both signs, so the fold adds the same terms.

**What the review changed.** The first build took both laws from the
existing parity tables (`tablesPairLaw`, `deduceJointSignParity`). Codex's
review of that commit found three programs where the packed result
differed from the dense one, none of them caught by the differential lanes
(which share the elaboration). The tables are value laws, the right
standard for a law a user claims, and they are not bit exact.

| Witness | Gap | Now |
|---|---|---|
| `(a / 2) * (b / 2)` over `Int64` with the minimum integer | An integer quotient is not sign-odd at a fixed point of negation | No sign law through an integer quotient, and the kernel may fail (`034`) |
| `1.0 / ((a + b) * ((a - a) + (b - b)))` over floats | A cancelled float sum is +0 under either sign, so the zero's sign does not flip | No sign law through a float sum of flipped terms (`033`) |
| `{ let unused = 1 / (a + b + 3); a * b }` | The proof normalizes the unused binding away, and repeatable admits "may fail" | `Effects.isMovable` on the body as written (`035`, which must abort) |

A second pass on the exact judgments found four more, through kernels
wider than the proofs. They are closed by one decision: the rule judges
only a small CLOSED KERNEL LANGUAGE (`Deduce.exactKernelLanguage`:
literals, the parameters, scalar captures, `let`, elementwise `+ - * /`,
unary minus, `abs`, a two-operand `prodsum`).

| Witness | Gap | Now |
|---|---|---|
| `(a * c) * (b * c)` over `Complex128` | A complex product is a sum of products, so a cancelled component keeps its zero sign | The product sign rule holds over integers and floats only (`036`) |
| `a [*] b` over rows | Exchanging the operands of an outer product transposes the result | Outer `[op]` is outside the language (`036`) |
| `a * a + b * b` over `Float32`, contracted to `fma(a, a, b * b)` | A contraction rounds a different product in each order | A mirror SUM is exact over integers only (`036`) |
| An unused branch that forces a failing deferred map, or calls a diverging function | The effect summary follows neither | Calls and captured arrays are outside the language |
| `(a * a + b * b) * (a * a + b * b)` over floats (third pass) | The shared `mirrorEq` commutes float sums inside a mirrored product; the two factors are two code sites a compiler may contract apart | The rule's own `Deduce.exactMirror`: over floats no sum or difference inside a mirror pair (`036`) |

The first of these also shows `Deduce.mirrorEq` cross-matches the operands
of an outer `[op]` as if it commuted. The rule cannot reach that (no outer
op is in the language). The tables for a claimed `comm` are unchanged here.

| Part | Where | Rule |
|---|---|---|
| Relation | `relativeActionIdentities`, `structuralOperandOf` | Two operands that are views of one root class with equal permutations and a residual negation. A bare named view (`let N = -v`) is its chain. |
| Channel | `Types.AIDRelated (anchor, self)`, `sameGroupIdentity` | The second operand keeps its own identity for `sameIdentity` and groups under the first for `IRLoopStructure` (`rawAxisGroups`, `computeAllSymcomStates`, `partitionIntoIdentityGroups`, the fused-level partner test). The wreath tie, `gram` and the sharing partition read `sameIdentity` and see two arrays. |
| Where decided | `buildApplyKernelGrid` | The first stage that knows the kernel's input ranks. Both must be equal. |
| Evidence | `Deduce.exactSwapInvariant` (with `exactMirror`), `Deduce.exactJointSign` | A declared `comm(a, b)`, exact commutativity and exact joint sign evenness. Joint oddness declines (no strict triangle on a deduced law). Number classes are read from the operands' element types, since the kernel body is re-stamped after this stage. Exactness is a statement about the one kernel the program compiles: a mirrored read equals what that kernel computes at the mirrored pair. |
| Kernel | `Deduce.exactKernelLanguage`, `Effects.isMovable (effectsOfBody ..)`, `outerWritesOfBody` | The closed language, and a pure value that cannot fail, both judged on the body as written. No `cuda` / `mpi` strategy. |
| Record | `blade plan` | `[relative-action v1] <l>, <r>: applied [...]` or `declined -- <first failed condition>`, for candidates only. |

Evidence. Corpus `structural-identity/022`-`036` pass in the default lane,
the interpreter differential, the LLVM differential (two refused by the
lane) and both optimizer differentials. The differentials share the
elaboration, so they show the lanes agree, not that packed equals dense:
that rests on the dense twins pinned beside the packed results and on the
review. These tests are the first with two
DIFFERENT operands in one packed group, so they also establish that every
lane reads each operand by position. A sweep of the candidate programs
found two existing programs the rule judges (`functions/159`, `192`, both
through `stdlib/stats.blade`'s `c, conj(c)`), and it declines both. The
comparison script checks the compiler's decision on the eight detector
kernels over `(w, -w)`: wherever the compiler packs, `detect true` is
`Upper`.

Open after this slice.

* **Antisymmetric results.** Built with step 3 for integer kernels of two
  cells whose diagonal is proved the zero polynomial (below). Floats stay
  dense: a float sum of sign-odd terms has no exact sign law.
* **Conjugation.** `c, conj(c)` under a Hermitian law is the next relation
  (the stats module already writes it).
* **Calls.** `f(Q, -Q)` keeps the generic declaration. A relative instance
  needs the residual action in the instance key.
* **More than two operands, and compact operands.**
* **A complete exact prover.** The structural judgments decline
  `a * b + 2 * a * a * b * b` and `2.0 * a * b` (commutative as values; the
  second is not one computation when swapped). `BladeKernelMirror.detect`
  accepts the first over integers, where a ring normal form would be exact.
* **A wider kernel language.** Calls, `if`, captured arrays and an unseeded
  `reduce(a * b, (+))` are declined where `prodsum(a, b)` is admitted.
  Admitting any of them needs transitive totality (deferred producers,
  callee termination) and the proof that the mirrored evaluation fails
  exactly when the canonical one does.
* **The value tables at signed zero.** The review's second witness also
  shows `tablesPairLaw`'s "mirror-exact" proof kind is exact only up to the
  sign of a cancelled zero. That is the claimed-`comm` standard and is
  unchanged here.

The design notes the slice was built from follow.

* **Shape.** Exactly two adjacent operands of one loop former that are
  views of one stable root with equal coordinate maps and a residual
  action of negation only (`method_for(Q, -Q) <@> k`). Matching nominal
  axes and extents. Each lane already evaluates `K(L[i], R[j])` on
  `i <= j` by position, so no operand is substituted.
* **Evidence.** PROVED commutativity and PROVED joint evenness of the
  kernel under negating both arguments. A CONSISTENT or UNEVALUATED verdict
  is never enough: the deduction would store half the cells on a sampled
  law. Start with pure, total, division-free polynomial kernels over
  `Int32` / `Int64`, where `BladeWrapMirror` gives bit equality under
  wrapping. Row kernels need a lifting proof. Floating point needs its own
  exact statement.
* **Result.** `SymIdx` only. `AntisymIdx` waits: joint oddness does not
  give the structural zero on the diagonal (the minimum integer is a
  nonzero fixed point of negation, and a float diagonal has to be the
  stored zero bit pattern), and an omitted diagonal evaluation must be
  proved unable to fail.
* **Do not reuse the equality judgment.** The two operands must keep
  DISTINCT identities. Several consumers read "one identity" as "one
  array": `gram`'s same-array form, the BLAS `syrk` route, the comm
  witness's shared samples. Handing them `Q` and `-Q` as one identity
  would compute `Q Q^T` for `-(Q Q^T)`. The relation needs its own channel
  from the recognizer to the storage and iteration decision
  (`SymcomState.SCCommutative` is the existing state for "different arrays,
  triangular valid") and must reach nothing else.
* **Proof side.** No new abstract theorem: compose `relative_sound`,
  `derive_exchange` and `triangle_read` with the wrapping model, and add
  comparison rows for the classifier's decision on extracted kernels.

#### Built: steps 3 to 5 (the antisymmetric result, rule `private-mirror v1`)

The owner asked for them on 2026-12-20 ("Build steps 3-5 ... Have codex
review after each step"). Codex was asked first where the slicing misread
the plan; three of its answers shaped the build: keep the dense elaboration
in the typed tree and select the mirror later, prove stream contiguity
instead of inferring it from a rank, and prove the antisymmetric diagonal in
a fragment that is sound in wrapping arithmetic.

**Step 3, a representable layout.**

| Part | Where | Rule |
|---|---|---|
| Public type when the whole contract matches | `TypeCheckInferApply.relativePairLaw`, `Deduce.exactDiagonalZero` | A jointly sign-odd, exactly commutative closed-language kernel of two cells over a stable `Int32` / `Int64` array beside its negation, whose diagonal `k(x, -x)` is the zero polynomial (integer literals, variables, `+`, `-`, `*`, unary minus; bigint coefficients), infers `AntisymIdx<2, I>`. The pair is an antisymmetric storage group, and the application's own copy of the kernel is marked anticommutative in the two positions, because the lanes read strictness off the kernel they are handed; the claim check reads the clause as declared. |
| Private layout | `Types.AIDMirror`, `TypeCheckInferApply.privateMirrorCertificate`, `OptimizePrivateMirror.selectModule` | A computed two-operand application under a declared dense layout whose pair law is proved exact carries a certificate on its second operand's identity. The typed tree keeps the dense application. The selection, the FIRST optimizer pass of Lowering, turns the whole value of a top-level binding into `decompact` of its packed twin. No new public layout: the triangle is a temporary. |
| Descriptor | `blade plan` | `Result`, `Storage`, `Partner`, `Read`, then `Production`, `Conversion`, `Work`, the form "Legible index types and traversal" above proposes. |

**Step 4, traversal judged on its own** (`TypeCheckInferApply.mirrorTraversal`).
The kernel returns a scalar and takes one row of each operand; the operands
are matrices read in storage order (a variable, or a chain with the identity
coordinate map), so each row is one contiguous run; the kernel reads its
rows only as whole operands of a `prodsum`; the row length is a compile-time
constant, the kernel folds its rows at least once, a pair costs at least
`OptimizePrivateMirror.minPairWork` = 128 cells of arithmetic, and the pair
space has a pair below its diagonal. The triangle is produced in forward
streams (`BladeStructuralAB.b_forward`). The dense layout comes from the
existing compact-to-dense conversion, whose mirrored half is a gather: the
one stream that is not forward, admitted as the language's own conversion
and paid for by the threshold. The threshold is measured, default build,
dense time over mirrored time:

| Rows of | 33 | 65 | 97 | 131 | 257 |
|---|---:|---:|---:|---:|---:|
| `(Q, Q)`, n = 601 | 0.94 | 1.39 | 1.77 | 2.16 | 2.67 |
| `(Q, Q)`, n = 2001 | 0.87 | 1.19 | 1.40 | 2.06 | 2.57 |
| `(Q, -Q)`, n = 601 | 0.84 | 0.95 | 1.17 | 1.35 | |
| `(Q, -Q)`, n = 2001 | 0.76 | 0.84 | 1.08 | 1.33 | |

Short rows LOSE: the conversion costs more than the kernel work it saves.
The algebra alone would have admitted them.

**Step 5, observations preserved.**

* The gate `BLADE_PRIVATE_MIRROR` is an optimizer gate. No type, diagnostic
  or interpreter result depends on it.
* The interpreter evaluates every pair: the twin keeps its certificate
  inside its `AIDRelated`, and `OptimizePrivateMirror.denseForInterpreter`,
  at the interpreter's entry, turns an intact twin back into the dense
  application (a twin a later pass rewrote further is left as that pass
  left it: the same value, without the independent comparison). So `blade
  test interp` compares every pair against the triangle, and `opt-diff` /
  `opt-diff-licensed` compare the two compiled forms. These are the first differentials in this work that compare packed
  against dense.
* A logical `compute` fixes the version (`structural-identity/047`), an
  uncomputed dense map still borrows (`049`), a failing kernel keeps its
  failure (`048`), a strict fold over the result sees the dense logical
  order (`044`).
* In the reproducible build the two forms are identical bit for bit. In the
  default build each cell is a licensed fold in either form and the packed
  triangle may take the packed tile, so cells can differ in their last bits,
  as they do between the packed and dense spellings of one pair space.

**What the reviews changed.** Codex reviewed each step. Every finding below
was reproduced and fixed, and each fix closes a class, not a witness.

| Step | Finding | Now |
|---|---|---|
| 3 | With the gate on, a certified application bound inside a function body, or in an `if` arm, no longer emitted (the conversion's inline form is refused there) | Selected only at the whole value of a top-level binding; every other position records a decline (`043`) |
| 3 | A function whose return was mirrored was also planned, at lowering, to write into its caller's row, and the caller had dropped the copy | The selection moved from the emitters' entry to the first optimizer pass, so every plan sees the form that is emitted (`045`) |
| 4 | A kernel with no `prodsum` was credited with one fold; a one-row pair space was mirrored | No fabricated fold; a literal outer extent below 2 declines |
| 5 | (found here, with the sanitizer build) A function-local packed array that is converted and returned is not released at the function's exit: the same two nodes written by hand leak the triangle per call on master | Function returns are not selected. The leak itself predates the rule and is open |

Evidence. Corpus `structural-identity/037`-`049` pass in the default lane,
the interpreter differential, the LLVM differential and both optimizer
differentials. The optimizer block pins the decisions and the two forms of
the lowered program. The comparison script checks the compiler's
antisymmetric decision against `detect` (`StrictUpper` wherever the strict
triangle is stored) and has six new rows for the mirror (2,101 in all).

#### After landing: follow-ups (2026-12-21, branch `claude/mirror-followups`)

| Change | What it does | Where |
|---|---|---|
| Floats in the antisymmetric deduction (owner ruling: a deduced antisymmetric result over floats need not reproduce the dense form at the ulp level) | Over `Float32` / `Float64` cells `method_for(f, -f) <@> k` stores the strict triangle when the law can be read off the tree of `k`: its two orders differ only in the operand order of `+` and `*`, it is jointly sign-odd, its diagonal is an odd term plus its exchange, and no product or quotient stands below a sum (`+`, `-`, `*`, unary minus, `abs`, `/` by a non-zero literal). `a + b` is the pairwise difference; `c * (a + b)` and `(a + b) * abs(a * b)` are admitted, `a * a * a + b * b * b` is not; below a sum no capture and no `x + x`, over a stored array. Evaluated as written, the stored cell is the mirrored dense cell's own value up to the sign of a zero. The even (symmetric) law keeps its exact judgment | `Deduce.floatPairLaw`, `TypeCheckInferApply.relativePairLaw`; corpus `024`, `050`, `039` |
| Mirror fill | `decompact` of a symmetric pair group copies the stored half of each dense row forward and the mirrored half out of the dense upper triangle in tiles of 32 rows. It replaces one sorted pair and two subscripted reads per cell, for every hand-written `decompact` of a pair group too | `CodeGenExpr.materializeDecompactForm`; corpus `054` |
| Thresholds from the new measurements | One array twice is scheduled from 32 cells of arithmetic per pair, where both compiled lanes win (the C++ lane alone breaks even between 5 and 9, the LLVM lane near 25); an array beside its negation keeps 128 | `OptimizePrivateMirror.minPairWork`, `minRelativePairWork`; corpus `046`, `053` |
| Mirrored function returns | The whole return of a declared function with a declared dense return type is selected again; its triangle is a local, freed before the return | `OptimizePrivateMirror.selectModule`; corpus `042`, `045` |
| A proof standard for float laws | `proofs/BladeFloatMirror.v` (20 results, an abstract IEEE model). The owner asked how to make the numerics robust without assuming that ulp-level differences stay small, and whether a dynamic range could recover an identity such as (1 + 1e16) - 1e16 = 1. Answer: no error bound and no range is used. A rounding-error bound is relative to the terms, so it guarantees nothing where a kernel cancels; and a range is a property of run-time values the types do not carry (a declared bound on a float type would be a language feature; a run-time guard per cell costs what the pair costs). Instead the law is read off the tree, no association is moved, nothing is cancelled, and below a sum stand only the two cells and literals, so the kernel as written has one value (`plain_single`) and the stored cell is the mirrored cell's value up to the sign of a zero when the kernel is evaluated as written (`plain_antisymmetric_cell`, `plain_diagonal`; what a build may still fuse at the kernel's edges is rounding differences at one or more contraction sites, named in `docs/proofs.md`). The general theorems (`exchange`, `joint_sign`, `mirrored_cell`) also cover fused sums of products under a listed set of contractions; three review passes kept finding compiler simplifications outside the list, which is why the compiler uses the plain case only. `proofs/floats/BladeFloatMirrorWitness.v` shows on binary64 what the excluded moves cost | `docs/proofs.md` |
| The leak | A returned statement-shaped fresh form (`decompact`, `transpose`, ...) no longer pins its function-local operand: the packed triangle is freed before the return (it leaked 66 KB a call at 128 x 128). Fixed by an Opus agent, checked with the sanitizer build | `CodeGenLoopNest.computeScopeEscapes`; corpus `memfree/135` |

Dense time over mirrored time with the mirror fill (medians of interleaved
runs, default build, this host):

| Rows of | 1 | 3 | 5 | 9 | 17 | 33 | 65 | 131 |
|---|---|---|---|---|---|---|---|---|
| One array twice, n = 151 | 0.59 | 0.56 | | 1.32 | | 1.28 | | |
| One array twice, n = 601 | 0.88 | 0.89 | | 1.73 | | 2.61 | | 2.90 |
| One array twice, n = 2001 | 0.63 | 0.72 | 1.07 | 1.06 | 1.30 | 1.23 | 1.88 | 2.44 |
| Beside its negation, n = 601 | 1.03 | 1.42 | | 0.90 | | 0.83 | | 1.84 |
| Beside its negation, n = 2001 | 0.62 | 1.01 | 0.83 | 0.77 | 1.08 | 1.06 | 1.16 | 1.49 |

One array twice now breaks even between 5 and 9 cells (it was about 45); the
negated pair is within the noise of 1 up to 65 cells and wins at 131, so its
threshold did not move.

That table is the C++ lane. In the LLVM lane one array twice gives 0.32,
0.42, 0.73, 1.38, 2.30 at n = 2001 for rows of 5, 9, 17, 33, 131 (0.56,
0.73, 1.08, 1.90 at n = 601 for rows of 5, 9, 17, 33): it breaks even near
25 cells, because its dense pair nest is two to three times faster than the
C++ lane's at short rows. The selection is made before the lanes split, so
the threshold is 32.

An outside review of master `7c232bd6` (ChatGPT) reported three defects, all
reproduced and fixed here:

| # | Finding | Cause | Fix |
|---|---|---|---|
| 1 | `reduce(A, (+), axes = 2)` over an uncomputed packed `A = method_for(v, -v) <@> k` failed in the C++ back end (BL9002) | An older defect the new packed results reach: a deferred map's inline operand is a let of the map's own value, declared in `main`, and a kernel nested in a kernel forces the map inside a namespace-scope function. `nested` in corpus `051` fails the same way with no packed result | The opening lets of a demanded deferred map are declared at namespace scope with the map (`CodeGen.genModuleBinding`) |
| 2 | `method_for(C, -(-C))` was dense where `method_for(C, C)` was packed, for a named view `C` | A chain over a name was read through to its root while the bare name kept its own identity | The bare name is keyed as a chain over it is (`TypeCheckSupport.loopOperandIdentity`): a neutral view is its root, and a later binding of a view is the first name that holds it. Corpus `052` |
| 3 | `method_for(Q, N)` with `let N = -Q` under a dense ascription missed the private mirror the inline `-Q` gets | The certificate's two-variable case stopped at the identity comparison | Two names that are not one array are read structurally, as chains are. Corpus `053` |

Codex reviewed the follow-ups and then the proof model (verdict BLOCK on several passes):

| # | Finding | Fix |
|---|---|---|
| 1 | The float law was first an identity of real polynomials. `((a + 1e308) + b) - 1e308` is commutative, odd and zero on the diagonal over the reals; in floats its diagonal overflows (dense `inf`, packed `0.0`) | The law is read off the tree: commutative up to the operand order of `+` and `*`, no association moved, nothing cancelled |
| 2 | A divisor `((a + 1.0) - a) + 1.0` passed "reads neither parameter" after cancellation: the real constant 2, the float 1 at a large `a` (packed -1e16, dense -5e15) | A divisor is a non-zero literal, judged on the expression as written |
| 3 | The mirror fill's `__dcG_n` collided with a user binding of that name | The new names are rows of `CodeGenEmitterNames.familyPatterns` |
| 4 | (second pass; older than this work) `decompact` of a pair group behind a leading axis of ANOTHER extent, `2 x SymIdx<2, 3>`, took every bound from the first axis: the C++ lane allocated 2 x 2 x 2 and read past it, the interpreter truncated, the LLVM lane was right | Each leading axis keeps its own extent and the group reads its own (`CodeGenExpr.materializeDecompactForm`, `Interp.ArrayOps.decompactArray`). Corpus `symmetry/291`. An antisymmetric group behind a leading axis is already refused (BL3033) |
| 5 | (proof review) The docs claimed the triangle's 0 is a value the dense form may compute at every input; `diagonal` allows not-a-number: `(a + b) * (a * a + b * b)` at 1e308 has the diagonal 0 x inf | The claim is stated as proved: a zero, or not a number where an intermediate overflows (a NaN is not a Blade value) |
| 6 | (proof review, three passes) The contraction model listed a product, or a negated product, fused into its sum. Compilers simplify and then fuse outside the list: `-(-(a * c)) + ..`, `x / 2.0 + c`, `(a * c) * 1.0 + ..`, `l - (-(a * c))`, `abs(a * a) + ..` | The compiler admits only kernels with no product or quotient below a sum, which have one value as written (`plain_single`); no list of contractions is relied on |
| 7 | (proof review) A product can cross the kernel's edge: a capture bound to `d * e` read below a sum was fused as `fma(d, e, ..)`, in one probe by the packed nest and not the dense one; `x + x` is rewritten as `2 * x` and fused; and the docs still said "one value in every build" | Below a sum only the two cells and literals, over a stored array, and no `x + x`. The claim is stated as proved (the kernel as written) with the unproved edge named: rounding differences at one or more contraction sites, which later arithmetic can magnify as it can between two builds of the dense program. Closing it needs a rounding boundary in the emitted code |

Open after steps 3 to 5 and the follow-ups.

* **Block-local bindings** are still not mirrored (the conversion's inline
  form in both emitters). A declared function's whole return is, since the
  leak that kept returns out was fixed (corpus `042`, `045`; the triangle is
  freed before the return).
* **The C++ lane's dense pair nest is slow at short rows**: at n = 2001 and
  rows of 5 to 17 cells it takes 22 to 25 ms where the LLVM lane's takes 7 to
  17. That, not the mirror, is why the C++ lane alone breaks even so early.
* **The negated pair's threshold** (128) is far above one array's (32): its
  triangle takes the general packed nest, not the packed tile, and both forms
  pay for a negated copy of the operand.
* **The even law over floats** keeps its exact judgment, which already
  admits every plain kernel that is even (products of mirrors) and declines
  `a * a + b * b` beside a negation for the reason the float law now
  declines a sum of products: a build may fuse it.
* **A rounding boundary for float kernels.** The float law is proved for a
  kernel evaluated as written. At its edges a build may still fuse a product
  (one forwarded through a stored cell into the kernel's sum, or the
  kernel's top product into a consumer's addition), in one of the packed and
  dense forms and not the other: rounding differences at one or more
  contraction sites, which later arithmetic can magnify. Emitting the
  kernel's operations without permission to contract would close this and
  would also admit sums of products (`a * a * a + b * b * b`, `a * a + b *
  b`), whose value would then be unique. In the LLVM lane that is the
  `contract` flag on the kernel's instructions; in the C++ lane g++ has no
  per-expression switch, `where repro` is a call per cell, and a register
  barrier stops the pair loop from vectorizing. Not built.
* **The LLVM lane's `decompact`** keeps its per-cell canonical read: a
  mirror fill emitted there was correct and changed nothing measurable
  (clang compiles the read branch-free; that lane's mirrored form is held at
  short rows by the packed tile kernel), so it was not kept.
* **A row length known only at run time** is declined.
* **Antisymmetric private mirrors** (a negated reconstruction) and
  **indexed actions** (the shifted and alternating layouts of "Ask what a
  consumer preserves") are not started: v1 has uniform actions only.
* **The triangle outlives its use** at top level, like every top-level
  array; an early release would cut the peak by a third.

### P2 results

[BladeBorrowExecution.v](../../proofs/BladeBorrowExecution.v) starts after
`Lowering.judgeBorrowsTables` has computed storage roots, mentions and
external writes. The caller supplies those summaries as events, including
implicit final prints. `Off`, `Clean` and `Dirty` project live membership and
the domain of the first-write map. They discard diagnostic locations.

* `checked_execution` relates cached and live executions at every command.
  A write may leave an old buffer stale. It causes a refusal only when a
  later use, including a snapshot, needs a dirty borrower. Rebinding starts
  a new clean version. The branch join is safe on either taken path.
* `private_compute_elimination` compares a finite payload saved before a
  fragment with a read of the **current** store afterwards. Reserve the
  borrower's ID, check the fragment starting with that borrower clean,
  and require a clean final use. The two executions agree on outputs,
  detached snapshots and the final store. With equal policies inside the
  fragment, eliminating the temporary saves precisely its payload length
  in slots written. This count excludes recomputation work and peak memory.
* A detached `compute` can outlive a write. In `deferred-borrow/004` it
  keeps the old first cell, 2. Reading the changed source instead gives 10.
  Detachment does not authorize a later use of the original dirty borrower.
  The distinction between printing a named operand and reading it privately
  in a kernel explains the opposite decisions in cases 050 and 052.
* [BladeBorrowLoop.v](../../proofs/BladeBorrowLoop.v) covers a single
  `IRForRange` over a fixed summarized body. Two successful walks suffice for
  any iteration count and fresh branch choices per iteration under
  `scope_ok`. A newly introduced clean binder must stay clean when starting
  the next pass clean. Existing live binders reach a fixed point after
  one pass. The equal-dirty shortcut is proved when live membership is
  stable. `dirty_domain_alone_insufficient` uses a read before its bind
  to show why arbitrary traces need a scope argument. It is **not** a
  source-level counterexample.

The execution model uses pure, total cells with explicit footprints,
immutable detached lists indexed by borrower, and externally selected
branch outcomes. It assumes well-scoped uses. The slot model does not
prove safe pool reuse, release or a forward traversal schedule.

### Correspondence with the existing borrow checks

* [BladeStoredAlias.v](../../proofs/BladeStoredAlias.v) models the
  declaration graph in `TypeCheck.storedAliasWriteProof`. It derives the
  possible writers and the names reached from the seeds, including a
  call's backward reach where applicable. `alias_criterion` excludes any
  writing declaration in that reach or touching a class member.
  `stored_read_preserved` lifts this to a sequence of store writes given
  source coverage. `chosen_guard` in `BladeRelativeAction` checks root
  resolution, shadowing, module and callable restrictions at the use.
  The free-name and assignment scan must still cover actual effects.
* [BladeBorrowIR.v](../../proofs/BladeBorrowIR.v) derives borrowers,
  transitive reads, mentions and print uses from a restricted IR. Reachability
  includes kernel captures. Print forcing follows named deferred operands,
  with separate seeds for indexing and materialization. A private kernel
  reference can affect reads without forcing a print. `certified_summary`
  verifies the closure when the computed frontiers are closed.
  `footprint_adequate` proves that masking away other roots preserves the
  modeled finite cell evaluation. `projected_elimination` compares cache
  policies for the resulting trace of uses. That trace does not specify
  the emitted program's scalar output or its print formatting.
* [BladeBorrowScope.v](../../proofs/BladeBorrowScope.v) supersedes the
  stable-live restriction for a single loop and its continuation. A use
  before a guaranteed bind must refer to an outer live borrower. A bind
  inside a conditional is guaranteed only when both arms bind. Under this
  scoping rule, stale local entries at an iteration boundary cannot be
  observed before rebinding. `decision_exact` covers the compiler's
  equal-dirty shortcut over a finite domain containing all live and bound
  IDs. `scoped_range_elimination` gives observation equality for arbitrary
  finite unrollings and branch choices, without requiring all local states
  to be fixed points.

### Extended borrow and machine proofs

* [BladeBorrowEffects.v](../../proofs/BladeBorrowEffects.v) follows reads
  through views, spliced producers, extent expressions and calls. Writes
  follow callees to stores and possible backing roots. A query can gather
  using an index computed by another read. If the graph covers those
  reads and writes and a live borrower survives the call check, every
  covered finite sequence of writes preserves the query. An unclosed
  frontier forces a conservative answer. Unknown callees must be marked
  explicitly by the projection. A missing edge cannot be detected by
  checking closure alone.
* [BladeNestedBorrow.v](../../proofs/BladeNestedBorrow.v) composes
  sequences, branches and nested ranges. A candidate invariant must
  cover entry and hold again after one verified body. This suffices for
  private cache elimination under arbitrary finite iteration counts at
  all depths. The proof requires this additional check. It leaves open
  whether the current two-walk shortcut always supplies such evidence.
* [BladeWrapMirror.v](../../proofs/BladeWrapMirror.v) proves the sign
  detector preserves result bits with wrapping addition, subtraction,
  multiplication and reconstruction negation at 32 and 64 bits.
  This applies to the polynomial detector above, independently of
  the shifted stream proof over mathematical integers. The minimum
  signed value illustrates why a negation-fixed bit pattern need not be
  zero. Division, floating point and target instructions need separate laws.

### Implementation comparisons and next work

Run [check-structural-borrows.fsx](../../proofs/check-structural-borrows.fsx)
as described in the [proof README](../../proofs/README.md). The script
asks Rocq to check **1,855 comparisons** using the Release build.
Another **246 prototype checks** bring the total to **2,101**. These
include 16 proposed detector decisions on eight extracted `IRBinOp` trees,
169 pairs of words through length two over swap, parity sign and index
offset, 49 pairs without signs checked on every cell of a 3-by-3 packed
result, and 12 modular arithmetic tables over five boundary values per
width. These expectations come from regression cases and independent
F# evaluation. They do not imply Blade implements those optimizations.

| Count | Comparison |
|---:|---|
| 64 | All pairs of eight `ArrayIdentity` examples, including nested aliases and tag collisions |
| 781 | Every word through length three at ranks 2, 3 and 4 over ascending swaps, negation and conjugation. Check the emitted permutation, operations and validation flag. |
| 63 | Direct calls to `borrowBind`, `borrowWrite`, `borrowUse` and `borrowJoin` on one borrower, three statuses and two known roots plus unknown |
| 10 | Seven inferred pair types and three reported partitions from `symmetry/161`, `symmetry/163` and an extension of `index-types/563`. The double transpose is compared with `identity_extension` since step 1. |
| 18 | Inferred pair types of eight view pairs over `index-types/563`, the two calls of `structural-identity/006`, the five calls through named views of `structural-identity/017` and `018` and the three calls through an alias of the root of `021` against `BladeStructuralAB.layoutA`: equal views, cancelling and residual negations, mixed orders of negation and transpose, a written root as distinct versions, a named view as its chain, and a view of an alias before and after a binding names it |
| 11 | Acceptance or BL4005 for `deferred-borrow` cases 001–004, 006, 007, 016, 017, 047, 050 and 052 |
| 256 | Direct `loopOperandIdentity` comparisons varying table priority, stale roots, shared parameters, scope, qualifiers, dotted names and dense ascription. Fresh literals are compared up to renaming. |
| 60 | Parsed one-binder declaration graphs against `storedAliasWriteProof` for non-call roots, with and without imports by another module |
| 48 | Projected static rank-one IR modules against `judgeBorrowsTables` and `borrowPrintingClasses`. Vary indexing versus compute, alias depth, captured roots, and write order. Check closure, borrower and mention membership, print set and whether any hit occurs. |
| 24 | `IRForRange` with a new local map, an outer map, an optional later use and a write at different positions. Compare the actual judgment to `decide_range`. |
| 441 | All pairs of 21 rank-three words of length 0–2 over two adjacent swaps and the two payload actions. Compare the shared `relative` query directly to `relative_test`. |
| 8 | The compiler's `relative-action` decision on the eight detector kernels over one stable array and its negation: where it infers `SymIdx`, `detect true` is `Upper`, and where it infers `AntisymIdx`, `StrictUpper` (the product and the sum of squares must pack; the sum must store the strict triangle) |
| 6 | The compiler's `private-mirror` selection on three row kernels built from `prodsum`, over one stable integer matrix twice and beside its negation, under a declared dense layout: wherever the lowered program holds the private twin, the detector chooses `Upper` for the kernel's scalar analog (the plain fold must be mirrored in both; the declared type is unchanged) |
| 20 | Arithmetic routes for the four ordered sign pairs under addition, subtraction, multiplication, division and a non-preserving operator. |
| 3 | Compare simple-class storage actions, scalar mirrors and strictness with the Rocq signatures. |
| 2 | Real and complex Gram classes. |
| 28 | Every two-, three- or four-level wreath sign pattern and its map obligation. |
| 12 | Lower all ordered pairs of symmetric and antisymmetric arrays under addition, subtraction and multiplication. Compare the result index classes to the sign laws. |

The original CLI cases use hand-written summaries. The IR comparisons
construct variants from a lowered module and serialize their supported
forms. They call the judgment directly, including on variants that would
be rejected. They compare membership and hit presence, without asserting
diagnostic equivalence. No theorem translates arbitrary F# into Rocq.

The next obligations are to translate real IR into a covering effect graph,
derive scope and nested invariant certificates from the lowered program,
and connect emitted reads and writes to the selected descriptor. A
non-allocating `compute` must preserve possible view edges until there is
evidence of detachment. The graph model alone cannot discharge the
compiler's `UnprovedDetached` cases.

## Original rollout and design history

Status: DESIGN revised 2026-10-24 (Claude, after review and a Codex consultation;
the original draft is Codex's, on `codex/structural-transpose-proofs` at c6a9b8b3,
base master 361504b6). WAVES 1-3 BUILT 2026-10-25 and ON MASTER
(`BLADE_TRANSPOSE_ELIDE`, `BLADE_COMPUTE_ELIDE`, `BLADE_CALL_ELIDE`, `BLADE_RECOMPUTE`,
`src/CostModel.fs`; the branch was `claude/structural-transpose-proofs-review-f6bd01`): every phase P1-P5 has its entry and its remainder
marked BUILT in §6 (P1 in three steps: the alias classes, the sharing partition with the
declared-layout, AD and sampler rules; P2 the normal form with actions, named chains and
licensed absorption; P3/P4 compute and call elision in bodies, across modules and in
kernels; P5 the cost model, the cost and legality lines and the recompute selection),
each with its open items listed there. The four Rocq models compile on Rocq 9.0.1, are axiom-free,
pass `coqchk` and the assumption audit (2205 results); their prose in `proofs/README.md`
and `docs/proofs.md` is re-scoped to §7 (40fd0a5f).
The review that drove this revision is
[review-identity-transpose-compute-2026-10-24.md](review-identity-transpose-compute-2026-10-24.md).

The goal is to preserve Blade's structural index types and canonical evaluation
while making array identity independent of variable spelling, treating transpose
as a typed structural function, and letting `|> compute` participate in planning
across functions and files without forcing intermediate allocations.

[`formalism.md`](../formalism.md) remains the language specification. The owner has
allowed small semantic changes to it for this work; each one is named below as a
LANGUAGE CHANGE with its migration, and lands with its implementation, never ahead of it.

## 0. Why: the performance case, measured

The design invariant is "the fastest way is the only way": storage, iteration and
routing derive from structure, never from how a program happens to be spelled. Today
identity is spelled. Three probes on master cf2028cc (sources in the review):

```blade sketch
let A = [1.0, 2.0, 3.0]
let B = A
function f(x: T^1, y: T^1) where comm(x, y) =
    method_for(x, y) <@> lambda(a, b) where comm(a, b) -> a * b |> compute
function g(x: T^1) =
    method_for(x, x) <@> lambda(a, b) where comm(a, b) -> a * b |> compute
let PAA = f(A, A)   // DENSE today: "the commuting positions hold different arrays (x, y)"
let PAB = f(A, B)   // dense
let GA  = g(A)      // packed, "triangular-iteration ... speedup x2"
```

- Extracting a two-parameter helper loses the packed layout and the x2 (r! for an
  r-way group) for every caller, including `f(A, A)`. The body never sees call-site
  sharing: `IRMono.canonTypeKey` ignores identity, so `f(A, A)` and `f(A, B)` are ONE
  instance.
- A deferred-map alias is already the SAME value by the formalism (§10.2, W4-1), yet
  `method_for(g, g2)` with `let g2 = g` prints dense while `method_for(g, g)` prints
  packed. The language contradicts itself on this point today.
- `transpose(transpose(M))` emits two full copies with zero plan decisions; a SymIdx
  transpose is erased at typecheck but the alias binding still copies the pool; an
  antisym transpose negates into a fresh pool.
- A single-consumer `|> compute` always allocates a pool at top level; the same program
  without `compute` fuses with no pool. Inside function bodies every let and return
  combinator is forced (`Lowering.forceCallableBody`, Lowering.fs:490), so helpers
  allocate what top level would fuse.

Expected gains (operation and storage counts, not measured speedups): a shared pair
group goes from n^2 to n(n+1)/2 cells (factor 2n/(n+1)); an r-way group from n^r to
C(n+r-1, r) (approaching r!); a double transpose from two copies to none; a read-only
compact transpose alias from one pool copy to none; a single-consumer pure producer
from one N-cell pool plus N writes and N reads to none. Possible losses, each a reason
to keep the materialized candidate and measure: recomputing an expensive producer for
several consumers, retaining an old input across a write, a packed-to-dense boundary
conversion, a lost BLAS or vectorized route, extra specializations.

## 1. Decisions and invariants

1. Binding identifiers, semantic operand keys, and storage identities are distinct.
2. An identity-transparent alias preserves the complete semantic operand key.
3. Transpose composes a typed structural map. It is not an ordinary strided array
   view and does not create a new logical root.
4. Canonical applications commit to their sharing relation, descriptor,
   reconstruction rules and numerical evaluation contract during elaboration.
5. `compute : Computation<T> -> T` commits a logical value and its observable
   obligations (§4). Allocation and physical realization are planner choices.
6. Every surviving bulk traversal satisfies the forward, contiguous curried storage
   contract. A conversion kernel has its own checked contract; increasing destination
   addresses are not a universal requirement.
7. Materialization elimination preserves snapshots, required effects, failures and
   numerical observations. It does not imply that elimination is cheaper.
8. `Optimize.fs` remains the home for deterministic semantic-equivalence rewrites;
   realization decisions are SIDE TABLES read by both emitters (as `PoolReuseTable`,
   `HotRowTable` are), never tree rewrites, so the eager interpreter stays an
   independent oracle (§8).
9. A declared type fixes the layout AND the elaboration at that boundary (§2.3).
10. AD elaborates its differentiated function with independent argument slots (§2.4).
11. Alias transparency is a LANGUAGE CHANGE, never a gated optimization: no knob may
    change meaning.

## 2. Identity and alias semantics

Conceptual descriptor (not a final F# API):

```text
BindingId       = existing scoped IR identifier
ValueVersion    = stable logical definition / SSA version (globally unique token)
OperandKey      = (ValueVersion, normalized structural map/action, ordered frame)
Representation  = (allocation, storage layout, ownership, lifetime, residency)
```

Aliases copy `OperandKey`. A mutation mints a fresh `ValueVersion` for the affected
value; at control-flow joins a new version is used unless equality is established.
Two independently mutated copies of one origin must never collide.

**The existing copy contract is preserved.** `let B = A` at top level deep-copies
(loops/081); `B(0) = 9.0` leaves `A` intact; a `mut` parameter's element writes alias
the caller's array (functions/145, BL4005 on a plain `let` argument). Semantic key
equality decides structural sharing at a canonical application; storage alias analysis
decides which live descriptors a write invalidates. Neither replaces the other.

Do not compare contents or pointers to establish identity. Separately defined
computations keep different keys even when equal in value. Optimizer CSE may share a
buffer without merging the keys of already-elaborated applications.

### 2.1 Where to start: deferred-map aliases (P1 entry point)

Master's §10.2 (W4-1, 5d4a28d0) already says a top-level `let g2 = g` over a pure
deferred map binds the SAME deferred value, that the map and its aliases form one alias
class fixed at its first forcing event, and that writes through any member are BL4005.
No write is possible, so the equality witness is free. P1 begins by making the identity
groups of §8.3 see one array through such an alias, which repairs today's contradiction
(`method_for(g, g2)` dense) with no version machinery. Stored arrays with provable
no-write intervals come second; function parameters (§2.2) third.

### 2.2 Sharing-dependent calls

For adjacent inputs and a licensed commutative pair kernel, a call with partition
`[0,0]` returns a symmetric pair space and `[0,1]` a dense one; the argument TYPES are
identical. The relationship belongs in the call judgment and the inferred return type.

Identity-sensitive functions (a body whose comm/anticomm application involves two or
more parameters, directly or through resolved callees) are specialized on the
normalized sharing partition of their relevant operands plus the supported structural
map relations between them, in addition to ordinary type information: at most Bell(k)
instances for k relevant operands, only the partitions actually encountered, never root
ids or caller names. Identity-insensitive functions keep today's specialization.

Positions are preserved: `[0,1,0]` does not license regrouping `(A, B, A)`; the
adjacent-only rule of §8.3 (f882eb22, TypeCheckInfer.fs:10650-10709) and its BL4010
advisory stay until a separate implementation justifies more.

A higher-order or exported interface that hides sharing must fix a representation
contract, carry a witness, or refuse. Assuming hidden aliases distinct is not this
model; runtime pointer equality is not a witness.

### 2.3 Declared signatures and ascriptions (LANGUAGE CHANGE)

Today `let P: Array<Float64 like I, I> = method_for(A, A) <@> comm-kernel |> compute`
is BL3001 (got `SymIdx<2, I>`), and a function declared `-> Array<Float64 like I, I>`
with a comm body called as `mk(A, A)` returns dense (index-types/242 `make_g`).

Rule: an explicit annotation (a `let` ascription or a declared return type) fixes the
externally visible descriptor AND the elaboration at that boundary: the body is
elaborated to the declared layout exactly as today, so declared-dense results keep
today's cells, bits and pins (index-types/242 unchanged). A declaration is the
optimization interface; writing a dense type is opting out of sharing specialization
there. The top-level ascription above therefore becomes ACCEPTED with dense elaboration
(migration: today's BL3001 cases). An UNANNOTATED helper infers its layout from the
partition and may return packed.

Recorded alternative (Codex): elaborate the body to its sharing-specialized canonical
meaning and coerce compact to dense at the boundary by reconstructing logical reads.
Same cells for kernels whose canonical and per-cell evaluations agree bitwise, but a
changed canonical evaluation for kernels like `(x + y) + z` (the paper's incompatibility
proposition) and a dense fill either way. Deferred until P2's reconstruction laws exist
and a case needs it.

### 2.4 AD (contract, new)

`ad.grad`, `ad.jvp`, `ad.vjp` elaborate their function with INDEPENDENT formal argument
slots and freeze that instance's canonical descriptors before transformation. Equal
primal arguments never collapse slots: `ad.grad(floss)(A, A, ...)` over
`floss(a, b) = gram(a, b)` differentiates the two-input dense-gram contract with
distinct per-slot cotangents, and its returned primal belongs to that AD instance (never
replaced by a sharing-specialized ordinary call whose canonical evaluation may differ).
Tied differentiation is explicit: `h(a) = floss(a, a)`. A packed pullback needs the
adjoint of reconstruction (orbit multiplicities, sign and conjugation actions): a
separate contract, not implied by equal primals. ad-jvp-comb/020 and /091 are the pins.

### 2.5 The commutativity sampler (LANGUAGE CHANGE)

formalism.md:1332 today: "two names bound to one array (`let v = w`) are sampled
independently ... a claim true only because they alias is refused." Replacement rule:

> Captured array reads are sampled by semantic operand key and canonical coordinate,
> honouring reconstruction. Identity-transparent aliases of one observed version share
> samples; distinct or unproved keys are sampled independently. A write mints a fresh
> version and invalidates every equality witness that depended on the old one; a law
> checked under capture equality applies only while that equality holds, else it is
> rechecked without it or refused. Formal kernel arguments stay independently sampled
> unless the law carries a sharing constraint.

A version minted after a write never retroactively repairs an unconditional certificate
accepted earlier; a deferred capture needs invocation-time validity or a lifetime proof.

### 2.6 Flow-sensitivity cost (stated, accepted)

Because a write mints a version, the output TYPE of `method_for(A, B)` with `B = A`
depends on whether a write to either can occur between the alias and the application.
That proof happens at elaboration, while today's write analysis is IR-level
(`Optimize.scheduleMayWriteIn` and friends). A conservative elaboration-time analysis
means a program's type can change when an unrelated helper gains a write. Accepted: the
analysis is fail-closed (dense), its decision is recorded by `blade plan`, and the
deferred-alias entry point (§2.1) needs none of it.

### 2.7 Identity minting sites (audit list)

Not only `sameIdentity` (Types.fs:105-110, where `AIDParameter` is never constructed
and `AIDDerived` never compares equal). Identities are minted from spelling at about ten
TypeCheckInfer.fs sites (9714, 9923, 10069, 14699, 15237, 15586, 16340, 16592), by
IRMono `coIterIdentityOf` (1839-1842; keyed by var id, with one shared
`AIDVariable "__coi"` fallback for every non-variable operand), by providers from file
variable names (CsvProvider.fs:302, NetcdfProvider.fs:482/536, ZarrProvider.fs:1176: two
stores with a same-named variable may collide today), and read by CodeGenCuda.fs:1946-1971
and Optimize.fs:2828/6496. P1 replaces every minting site.

## 3. Transpose as a structural function

Represent supported coordinate permutations and payload actions explicitly, retaining
the source's canonical read and ordered frame. Normalize composition, identity and
inverse; consume index-type certificates for symmetric identity, antisymmetric negation
and Hermitian conjugation (`inferTranspose` already selects among these,
TypeCheckInfer.fs:5138-5146, intra-slot only; `TDataMove` within a slot is refused).

An ordinary transpose keeps the origin and version but changes the oriented key. A
symmetric certificate may erase that distinction. Negation and conjugation stay explicit
actions unless a carrier-specific law simplifies them. Absorbing a transpose uses the
source's reconstruction law: never re-evaluate the producer in a new canonical region
or change its floating-point tree; an antisymmetric implicit diagonal zero keeps its
prescribed representation (no blind negation of every logical read).

**Fold order under absorption (new rule).** `reduce` is a left fold in ascending storage
order of its operand, pinned bitwise by `test interp` and `diff-oracle` under
`BLADE_FP_REPRO=1 BLADE_FP_CONTRACT=off`. A general dense transpose feeding a strict
fold (repro build, `where repro`, or an unlicensed kernel) keeps the transpose or
conversion unless an exact-order supported traversal is proved: the consumer's operand
sequence, association, seed, empty-input behaviour and failures are preserved, not only
the producer's tree. In a licensed fast build a contiguous source-order reduction may
replace the transposed traversal only when the kernel's own licence admits that
permutation and the logical domain is unchanged; a partial reduction must also keep
which output each cell feeds. Double transpose, certified symmetric identity and other
order-preserving cases are eligible in every build. No unrestricted strided walk.

A transformed value is realized by certified structural simplification, absorption
into a compatible consumer, a supported explicit materialization or conversion, or
rejection with a refactoring diagnostic. Compact-boundary refusals stay until their
target descriptors and lowering exist; nothing is silently decompacted.

## 4. Compute semantics and whole-program planning

`|> compute` keeps its typing and its place in dependency analysis. It COMMITS, at its
program point: a snapshot of its inputs' versions; complete evaluation of its domain
(so an empty-input BL8003 or a failing cell stays at the compute's site, in its order);
once-only effects of a writing producer; a stable result with fixed descriptor and
numerical contract; an ordinary value eligible for independent mutation and for the
existing printing rules. A pure deferred `let` commits none of these: its fused
consumers read CURRENT inputs, and its forcing and alias-class printing follow §10.2.
That is the observable difference between the spellings after P3, and it is why the
BL4005 remedy "bind `w |> compute` first" keeps its meaning: writing through the result
needs independent writable storage before the write. Only after these obligations are
explicit in the core may the marker stop emitting a loop or an allocation.

The whole-program graph is rooted in all observable values and ordered events (returns,
output, visible writes, external reads, failures, interface demands). Libraries and
unknown callees need explicit summaries; this is not a closed-world rule.

```text
typed canonical value graph + ordered obligations
    -> legal realization candidates
    -> deterministic cost selection
    -> explicit storage / fused / streamed / conversion plan (side tables)
    -> backend emission
```

Snapshots are preserved by static provenance, ownership and dependency analysis; keep
the materialization when old data cannot be proved available. A version label is not an
availability proof: eliminating a transpose buffer before a later input write requires
scheduling the reads first, retaining the old backing, or copying. Runtime version
counters, borrowing syntax, immutable storage and copy-on-write are later options.

Failing and effectful producers stay opaque in the first planner: an unused `compute`
that must fail is not dropped; a consumer's conditional read cannot suppress a required
failure; moving a check needs proof of identical success/failure and order; termination
is a precondition for pure elimination.

**Function boundaries ("THE CALLEE FORCES", Lowering.fs:458-475).** The documented
decision stands at every SURVIVING boundary: a call that is not inlined or jointly
lowered, an export, an unknown callback, a foreign interface keeps a materialized-array
ABI and the callee's logical forcing point. P4 relaxes only the mandatory PHYSICAL
allocation across analyzable internal boundaries by inlining or jointly lowering a
supported call after its commitments are preserved; when that proof fails the call and
its buffer stay. P1's inferred return types vary by sharing partition only (§2.2), never
by whether a caller writes `compute`.

## 5. What already exists and what changes

| Area | Existing implementation | Required extension |
|---|---|---|
| Identity | `Types.fs` `ArrayIdentity`/`sameIdentity`; `TypeEnv.fs` `VarInfo.Identity`; the minting sites of §2.7 | Versioned operand descriptor; every minting site replaced |
| Aliases and calls | `TypeCheckInfer.fs` name-derived identities; §10.2 deferred alias classes (`Lowering.deferredAliasClasses`, `refuseDeferredWritesAndUnorderedIfs`) | Propagate keys through the alias class first (§2.1); sharing-sensitive return typing |
| Specialization | `IRMono.fs` `canonTypeKey` (ignores identity) | Partition-keyed instances for identity-sensitive functions only |
| Iteration/storage | `IRLoopStructure.fs` `partitionIntoIdentityGroups`; `IR.fs` `ApplyInfo.Identities` | Consume resolved keys; freeze descriptor metadata |
| Transpose | `IRStorage.fs` `TransposeWithin`/`ReadTransform`; `inferTranspose`; `negate_pool`/`conjugate_pool` (nested_array_utilities.hpp:887-895) | Typed normalizer, certificates, the fold-order rule of §3 |
| Compute | `IRTComputation`, `TExprCompute`, `IRCompute`; `Lowering.forceCallableBody` (490) and `forceReturnCombinator`; G45 (writing maps computed at definition) | Commitments represented independently of allocation; the forcing kept as logical, not physical |
| Write legality | `Optimize.fs` `intervalPayloadOf` (1501), `scheduleMayWriteIn` (1531), `scheduleMayWrite` (1591), `storedArrayProof` (3688), `callbackTable`, the `IRTotality` whitelist, the five-party audit matrix | The producer graph generalizes these and inherits their audits |
| Existing eliminations | compaction fusion v2, hash join, group-aggregate, slice-write fusion, row-fold fusion, cell epilogues, the A7c kept inline (`BLADE_EPILOGUE_LEGS`, opt-in, G69 open) | Subsume as instances of the realization plan; do not duplicate |
| Effects | `Effects.fs` summaries (`isMovable` has no readers) | Read/write/version dependencies, demand and termination evidence |
| Program visibility | `Lowering.fs` whole-program shape specialization; `Optimize.optimizeModule` per module (3136) | Cross-module use census and producer graph |
| Validation | `IRValidate.fs`, decision records, lane differentials, `opt-diff` | Descriptor/version/plan consistency checks; migration pins (§8) |

Do not remove `IRCompute` patterns wholesale: lowering and emitter dispatch use them to
tell deferred computations from values.

## 6. Implementation sequence and exit gates

### P0 — Characterize the existing contract (mostly done by W4-1)

Master's W4-1 (5d4a28d0) pins alias and copy behaviour, compute force points, tuple
member ordering, `if`-value refusals and failure ordering across module, block,
function and lambda scope (loops/540-561, tuples/044-067), and records the open lane
holes G60, G77, G79; W4-2 (2bd7b485) covers function-body folds, captures and scope-exit
frees; W4-3 (f46fdfc0) makes the unseeded fold seed route-dependent (G80 open). P0 adds
only what those lack: sharing-dependent output types through helpers and aliases
(§0's probes as corpus tests), the comm-sampler alias case, declared-signature cases,
the AD slot cases, and the transpose emission baselines.

Exit: every behavioural difference in this plan is classified as a language change
(§2.3, §2.5, alias transparency), an exact optimization, or unsupported, and each
language change has a pinned before-case.

### P1 — Stable identities and typed sharing

Deferred-alias classes first (§2.1), then stored arrays with a fail-closed no-write
interval, then parameters (§2.2). Build the sharing partition before output deduction;
extend instance keys and call typing; replace every minting site of §2.7; implement
the declared-signature rule (§2.3) and the sampler rule (§2.5); update the formalism
wording in the same change.

Exit: aliases, alpha-renaming and helper extraction preserve canonical structure (the
§0 probes print packed); `[0,0]` and `[0,1]` calls do not share an instance; independent
copies stay independent; `(A, B, A)` keeps the adjacent-only rule; declared-dense
signatures keep today's bits; AD pins unchanged; a migration manifest lists every
changed expected type or output.

BUILT (wave 1, §2.1 only): a module-level `let g2 = g` over a module-level pure
deferred map takes g's identity (`Types.AIDAlias`, seen through by `sameIdentity`;
`TypeEnv.DeferredAliasRoots`; `TypeCheckSupport.loopOperandIdentity` at every spelled
operand site), so `method_for(g, g2)`, chains, `object_for` packs and `zip` behave as
the same-array spelling; both lanes and the interpreter unchanged below typecheck. Fails
closed (fresh identity, dense) unless the root is a plain `let` of a repeatable,
write-free apply combinator whose outside reads are transitively admissible, the alias
a plain unascribed `let` of a bare same-module name, and the use at module level in that
module. Corpus symmetry/146-148 (packed), 149-151 (the P0 before-cases: helper, stored
alias, scoped alias, all dense), 152-153 (fail-closed edges); formalism §8.3 and §10.2
reworded. A sweep of the 112 corpus/example files with a top-level bare alias changed
only 146-148. Open: stored arrays with a no-write interval, parameters / the sharing
partition (§2.2), §2.3, §2.4, §2.5 (the sampler is still binder-keyed), the IRMono
`__coi` fallback and the provider minting sites (§2.7). Noted: a module deferred alias
read only by a function body is BL9002 on master (pre-existing).

BUILT (wave 2, workstream B: §2.1's second step, §2.5, §2.7): a module-level
plain `let B = A` (chains included) over a STORED root -- an array literal, a
`|> compute` of a computed value, a call of a declared function -- of a plain or
compact array type takes A's identity (`AIDAlias`; `TypeEnv.StoredAliasRoots`,
`TypeCheckSupport.recordStoredAliasMember`, `aliasRootOf`) when the module's
NEVER-WRITTEN PROOF holds: a PRE-PASS over the module's SURFACE declarations
(`TypeCheck.storedAliasWriteProof`, installed before the first declaration is
checked, because identity is decided at typecheck and the write may come later
in the source -- lifting the typed-AST check was not possible, the later
declarations are untyped when the identity is needed), syntactic, module-wide and
fail-closed, mirroring `Optimize.aliasWriteClosure` and stricter than it at
every point (members = seeds plus every top-level binder whose declaration names
a member; refused when a member-naming declaration holds any assignment --
lambda parameter defaults, align pads and halo offsets scanned too -- names
an import that may write (its source is judged the same way, through further
imports too, by stricter rules; G610) or a qualified name no import explains, or
names a writing definition, transitively; a
root that may share what it names -- a call, a `|> compute` of anything but a
map -- adds its whole reach to the seeds and is judged by its own and its
reach's declarations; any importer module refuses). The read-only alias plan
gained the same roots with the same reach (`aliasPlanChain`; a reach that names
a binding this module cannot see -- another module's array -- declines), so
every identity alias is one the plan may share; Lowering records
`[alias-identity v1]` per judged alias and cross-checks each applied one
against the plan's admission (`recordAliasIdentity`: a disagreement is an
internal error, not a record -- a Codex review found three holes, all closed
and pinned, symmetry/155, 160, `blade test optimize`); `[symmetric-storage v1]`
names `identity-transparent aliases: B = A`. `gram(M, N)` with `let N = M` is
the same-array gram. `BLADE_TRANSPOSE_ELIDE=0` changes the storage only. The
comm sampler (§2.5) keys captured array reads by `witnessArrayKey` (the root for
both alias kinds, at module level; binder keys elsewhere; formal arguments
unchanged). §2.7: IRMono's `coIterIdentityOf` mints a fresh literal identity per
non-variable operand (no shared `__coi`); provider identities carry the store
(`Types.providerVarIdentity`, `<provider>:<binding>.<var>`); `AIDDerived` is
retired (never constructed, never equal), `AIDParameter` kept with its
definition for §2.2. Corpus symmetry/154-160, loops/598; migration manifest
[plan-identity-transpose-compute-w2b-manifest.md](plan-identity-transpose-compute-w2b-manifest.md);
formalism §8.3 and the
sampler passage of §4 reworded. Open: provider-read roots (a provider load names
an import, so the proof declines them), a write-free import judged through its
callee's effects (imports decline today), the module-level-only scope (a
function body reading two aliases keeps two identities), an incremental notebook
path that checks an early cell before a later write.

BUILT (wave 2 workstream A, §2.2-§2.4): SHARING-PARTITION INSTANCES. After its
generic check a declaration's RELEVANT parameters are recorded
(`TypeCheckSupport.noteSharingRelevance`, `TypeEnv.SharingDeclSources`): array
parameters filling two or more bare-operand positions of one comm / anticomm
(or `reynolds`, or let-bound-kernel) application, a `gram`, or an eligible
identity-sensitive callee's relevant positions. A call whose relevant
arguments share an identity (`loopOperandIdentity`: name, deferred alias class,
an enclosing instance's parameter class -- any future key flows through) is the
call of the instance over that first-occurrence-normalized partition
(`TypeCheckInfer.checkSharingVariant`, cached per (origin, partition), named
`f__shareN`, placed after its origin like an arrow instance), whose relevant
parameters carry `AIDAlias (AIDParameter (instance, class), name)`
(`TypeEnv.SharingParamIdentities`): the first construction of `AIDParameter`.
The C++ / LLVM lanes and the interpreter consume the same specialized IR.
Fails closed to the generic (all-distinct) declaration with a `[sharing-partition
v1] f: declined -- ...` record: callbacks / lambda values / unresolved heads,
recursion, `static` / `mpi` / `cuda`, packs, array instances, `mut` or assigned
relevant parameters, synthesized declarations (`__` names, generated decls: the
AD bodies, §2.4), a declared non-scalar return type (§2.3), and an instance that
does not check. §2.3's ascription half: a dense `let` ascription the ordinary
check does not meet is re-checked with fresh operand identities at its own level
(`TypeEnv.DenseAscription`), accepted dense (was BL3001). `gram`'s same-array
test keys on identity, not spelling. The same re-check covers a declared dense
return's BODY and a tuple holding a dense array, transactionally (substitution
snapshot, instance caches, side channels, plan records). A call through a `let`
alias of the declaration is never re-targeted (the alias is reassignable).
Corpus symmetry/149 (pin updated: packed), 161-167 (renumbered at the merge: 154-160 are workstream B's), ad-jvp-comb/115,
multifile/043; `tests/OptimizeTests.fs` `plan_sharing_partition_*`; formalism
§5.1 and §8.3; migration manifest
[identity-transpose-compute-wave2a-manifest.md](identity-transpose-compute-wave2a-manifest.md)
(1252 candidates swept: only symmetry/149 changes). Open: the IRMono `__coi` fallback and provider minting
sites (§2.7), stored arrays with a no-write interval, §2.5 (the sampler), and
the structural-map relations of §2.2 (a transposed argument is its own class).

### P2 — Structural transpose normal forms

Typed map/action algebra, certificates, the fold-order rule of §3. Normalize before
sharing-dependent elaboration where it affects identity; after elaboration, rewrites
preserve the selected canonical application.

Exit: double transpose restores the original operand and frame with zero copies; a
read-only compact transpose alias copies nothing; symmetric collapse and
antisymmetric/Hermitian actions agree with existing reads; unsupported compact
transforms keep their diagnostics; strict-build fold bytes unchanged.

BUILT (wave 1, the two easy exits; `BLADE_TRANSPOSE_ELIDE`, an optimizer gate, rule
`transpose-normal-form v1`): `Optimize.normalizeTransposesModule` composes a transpose
chain to one permutation rebuilt as its minimal swaps and makes an identity chain its
base (an IR normal form every lane and the interpreter consume; admitted over a fresh
base, as an assignable binding's whole value, or read in place by a top-level expression
whose never-written closure holds; declined as a function's return value); and the
READ-ONLY ALIAS PLAN (`planAliasElision`, side table `AliasElideTable`, both emitters,
main's top level only, the interpreter keeps its copy): a never-written top-level
`let X = Y` over a stored fresh-rooted plain or compact array shares Y's storage --
this covers the erased SymIdx transpose `let ST = S` and, deliberately, EVERY plain
alias (limiting it to transposes would key on spelling). The never-written proof is the
syntactic `aliasWriteClosure` (assignments, writing statements and callees, other
modules), not `scheduleMayWriteIn`, which treats writes to fresh local storage as
private -- exactly the copies this removes (two Codex-found holes closed that way).
Corpus index-types/545-555; antisym / Hermitian actions kept and recorded as declines.
BUILT (wave 3, the P2 remainder; same gate and rule): CHAINS THROUGH NAMED BINDINGS --
let C = transpose(M, ..) read by 	ranspose(C, ..) splices C's ops and reads M when
the never-written closure holds for C and M's fresh-root chain and the spliced normal
form is shorter; C is dropped only when nothing reads it (payloads, types, functions,
minted kernels, provider writes, other modules) and a single-module print selection
excludes it. PAYLOAD ACTIONS as explicit normal-form nodes (negation, conjugation:
exact involutions commuting with the permutation, so an even count cancels; one
survivor keeps 
egate_pool / conjugate_pool; a mixed survivor is declined).
ABSORPTION under the fold-order rule: the rank-2 accumulator nest (rankKDesugar) and
the where omp fused terminal fold a stored base in source order only in a licensed
build with a licensed, write-free, IRTotality-total kernel; strict folds decline
naming the rule; a computed top-level pointwise map over a transposed operand becomes
the range map over the output's axes gathering X(j, i), in every build. The 2.2
relation: f(A, transpose(A)) keeps the all-distinct partition (recorded); a SymIdx
operand's erased transpose takes the shared instance. Corpus index-types/556-565.
Open: partial reductions over a transposed operand (each output's cell set is a
column), named chains and pointwise absorption inside function bodies, a surviving
mixed swap + action chain, normalization before sharing-dependent elaboration (a
double transpose argument is still its own class at typecheck); unchecked: an
incremental notebook path that compiles an early cell before a later write.

### P3 — Compute commitments and local materialization planning

Extract the graph of fixed canonical producers in finite, terminating, pure regions;
opaque boundaries for effects, partial operations without a certificate, unknown calls,
unsupported traversal, writable or external representations. Realization decisions are
side tables; the current materialized plan is the always-available baseline.

Exit: a single-consumer pure `compute` fuses without a pool at top level and inside a
function body; repeated consumers share or recompute only under the declared contract;
a write after `compute` cannot change the computed value; unused required failures and
empty-input BL8003 still occur at the compute's site; `test interp` passes with the
interpreter eager.

BUILT (wave 1, function / lambda / block bodies; `BLADE_COMPUTE_ELIDE`, an optimizer
gate, rule `compute-elision v1`; `Optimize.elideSingleConsumerComputesModule`): a
computed let with exactly ONE reader that is a fold (`reduce(x, k[, s])` as the whole
value of a later statement of x's spine) becomes the fused `IRReduceCompute`, or a
pointwise co-iteration reading x's cell once takes x's map as its operand and
elementwise fusion splices it. Admission (fail closed): one reader per function body; a
plain dense total (IRTotality) write-free producer over stored names or ranges with
literal-or-affine extents; no write or provider effect from the let through the
consumer (`scheduleMayWriteIn`); an unseeded builtin fold only over a literal extent
>= 1, its seed by W4-3's route rule (`Lowering.lowerUnseededSeed`: the exact identity on
a strict route, the base seed on a licensed one); CUDA modules, static / MPI /
arity-polymorphic callables skipped. A TREE REWRITE before the lane split (rule 8's
side-table form NOT built), so the interpreter runs the rewritten tree and `opt-diff` is
the gate. Corpus functions/539-547; `blade test optimize` pins no `allocate<` /
`blade_alloc_cells` in either lane for an elided x; the two pool-reuse fixtures run with
the gate off (accepted). WAVE 2 (workstream C): ONE LEVEL DEEPER -- a producer whose
operand is an elided map that passes the producer admission itself is admitted, so
`x0 -> x1 -> fold` reads both maps in place (functions/565; a third level declines);
TOP LEVEL UNDER A PRINT SELECTION -- in a single-module program with `BLADE_PRINT` /
`--print` set, the binding list is one spine and a binding the selection excludes is a
candidate (the record says the selection licensed it; printed bindings, provider and
side-table bindings are never candidates; `blade test` refuses `--print`, so its pins are
`blade test optimize` cases). Open: deeper chains, run-time-extent unseeded folds (need an emptiness
guard reproducing BL8003 in every lane), the side-table form; a BL8011 extent-mismatch
message after a pointwise elision names the producer's input rather than the temporary.

### P4 — Whole-program visibility

Cross-module producer/consumer and capture analysis after specialization; qualified ids,
export contracts, module initialization order and callable summaries kept consistent;
inline or jointly lower supported calls under the boundary rule of §4; recursive SCCs,
unknown higher-order calls and foreign interfaces opaque.

Exit: splitting a supported computation across files or helpers forces no avoidable
intermediate; effects keep their order; every escaping value has a realizable lifetime;
`blade run --memcheck` (ASan) and `test memfree-stress` are green on the new fixtures
(W4-2's merge-time fix and G69 are the precedent: the likely P4 failure is a
use-after-free at a scope exit, which value parity cannot see).

BUILT (wave 2, helpers in ONE module; `BLADE_CALL_ELIDE`, an optimizer gate, rule
`call-elision v1`; `Optimize.elideCallsModule`): a DIRECT call that is a statement's only
call and the sole operand of a fold (`reduce(prep(A), k[, s])`) or one operand of a
pointwise map / co-iteration is jointly lowered at that site -- the callee's scalar let
spine inlined under fresh ids, its one dense `|> compute` map (parameters replaced by the
arguments) the fused fold's `IRReduceCompute` operand or the map's operand (elementwise
fusion splices it) -- so the call allocates no return pool; the callee keeps its ABI and
forcing point at every other site (§4). LIFETIME ARGUMENT: the inline owns no allocation
(lets must be scalars; the map is read in place, or is the consumer's computed operand when
fusion declines), so no return-boundary event is needed (G69's IRReleasePools is not
used). A map kernel capturing the callee's scalars is CLONED onto the inlined copies
(DerivedFuncOrigins keeps it at its origin). Admission fails closed: another module's
callee, static / generic / repro / omp / cuda / mpi callees, a repro caller, captures,
recursion, a callee referenced as a value, non-stored arguments (deferred, streamed,
function-valued, `mut` / assigned), a writing callee, a body that is not a scalar let
spine ending in one plain dense total map over its parameters, names the body or kernel
does not bind, parameter-dependent map extents, a declared return layout the map does not
produce, a writing statement (the snapshot), several calls in one statement; the fold by
compute elision's rule (`elidedFoldSeed`, now shared). Corpus functions/554-564 (ASan clean
under `--memcheck`, both lanes where the LLVM lane takes the program), `blade test
optimize` call-elision cases (no call and no allocation at the elided site in C++ and
LLVM; the declines keep their calls). FOUND AND FIXED on the way (not gated): both C++
reduce emitters spell an inline array-returning CALL operand at every element read, so
`reduce(prep(A), k)` called prep n + 1 times (O(n^2)), leaked n + 1 pools and let a
writing fold kernel change the values later calls read; a fold call the pass KEEPS (a
decline, or the gate off) at statement level is now bound to its own let right before its
statement, evaluated once (functions/561 pins the snapshot). A first attempt in `IRLift`
was withdrawn after a Codex review: IRLift's call-argument walker hoists such a let ahead
of EARLIER arguments (`combine(bump(M), reduce(prep(M), (+)))` then printed 12 for 30;
functions/564 pins the order). Codex's other finding, a capturing lambda applied in a
callee's scalar let, now declines (functions/564). Open: the per-cell call in a fold
NESTED inside a larger expression or a kernel body (both C++ emitters), calls across
modules, a let-bound single-reader call (`let x = prep(A); reduce(x)`), kernel-body
callers, a non-scalar let in the callee (needs the return-boundary event), run-time-extent
unseeded folds (as in P3).

BUILT (wave 3, workstream B): the NESTED fold bind-once -- both C++ reduce emitters bind an
inline array-returning call once at the fold's own evaluation point (an IIFE in expression
position, a statement before a fold binding) and free a FreshPool result after the fold; the
LLVM lane already evaluated it once (functions/566). Under `BLADE_CALL_ELIDE`: (a) a let-bound
single-reader call moves to its reader when nothing between writes (functions/567); (b) a
callee in another module, given Lowering's program-wide value-reference census
(`Optimize.CallElideProgram`), its kernel cloned into the caller's module, declining when its
body or kernel names a module value or another module's callable (multifile/044); (c) kernel
(lambda) bodies as callers, declining for a parallel-strategy kernel or one reachable from a
`where repro` body (functions/568, a capturing callee kernel cloned into a kernel included);
(d) a non-scalar callee let still DECLINES, its record naming G69 and scope model A
(functions/569). ASan clean on functions/554-569 and multifile/044. Also fixed: the LLVM lane
now forces a top-level compute's deferred operands as the C++ lane does (formalism 10.2;
symmetry/147, loops/599). Open: (d); a fold nested in a larger expression is bound once but not
jointly lowered; prodsum over an inline call is evaluated once but its pool not freed.

### P5 — Broader deterministic selection

A bounded family of storage, fusion, streaming, conversion and recomputation
alternatives in Optimize; the decision record reports the rule, facts and declines;
boundaries carry live versions, frames, layouts, sharing and effect progress; prune only
same-interface resource-dominated alternatives; preserve ties later consumers
distinguish. Optimality is claimed only for the enumerated family and stated cost model.

## 7. Proof correspondence (scoped to what the files prove)

| Artifact | Established result | What it does NOT establish |
|---|---|---|
| [BladeStructuralIdentity.v](../../proofs/BladeStructuralIdentity.v) (new, 18) | Key laws: transpose is an involution on the oriented key and keeps origin/epoch; `bind_alias` copies the key (by definition); same keys select `SymmetricPair`, distinct keys `DensePair` (by definition); two computed witnesses (`ordinary_types_do_not_determine_result_layout`, `distinct_add_outer_need_not_be_symmetric`) | Layout soundness (no theorem links `SymmetricPair` to a symmetric read); any mutation model (`epoch` is never incremented); the paper's alias-substitution theorem (prose only) |
| [BladeMaterialization.v](../../proofs/BladeMaterialization.v) (new, 21) | `packed_read_equals_virtual`: a finite buffer tabulated from a descriptor reads back the virtual reader (obligation `locate_bound`), with structural zeros ahead of actions; lifted by congruence to graphs (`pure_graph_materialization_elimination`) and to an ordered effect/snapshot skeleton (`materialization_elimination`: final store, trace and result equal for every retention policy) | Anything operational: the policy selects between two readers defined from the SAME tree over a persistent environment, so allocation counts, evaluation counts, lifetimes and old-version availability are untouched; live reads of mutable backing (pure nodes never read the store); failing or effectful cells (scalars are total) |
| [BladeLayout.v](../../proofs/BladeLayout.v) (pre-existing) | Licensed transpose/direction laws; minimum summed-Kendall schedule | A cache model |
| [BladeLayoutOptimizationBridge.v](../../proofs/BladeLayoutOptimizationBridge.v) (new, 10) | `existing_canon_if_admissible` reuses BladeLayout's minimality on an admissible subset; argmin properties | "Forward" (schedules carry no direction; `admissible` is an opaque bool); resource dominance (assumed by `resource_factor`/`resource_monotone`) |
| [BladeCompositionalOptimization.v](../../proofs/BladeCompositionalOptimization.v) (new, 35) | Correct Pareto-frontier pruning at a fixed depth: `dominates` is a partial order, the frontier covers the exhaustive set, an optimum survives for every `cost_le`-monotone objective; reindex/packing laws under assumed `rank`/`enumerate` bijections | That pruning prunes (all theorems hold for `prune := id`); depth-varying plans; the paper's composite theorem (tex l.563, not mechanized); any link to BladeDMWF's proved bijections |

P5's static cost model (`src/CostModel.fs`, model v1) mirrors all three fields of the Rocq `cost` record -- `work`, `traffic`, `peak` -- with `compose` as add, add, max and `cost_le` componentwise (symbolic extents compared coefficient-wise), and the `recompute v1` selection claims optimality only for its two-candidate family {materialize, recompute per consumer} under that model, not for any wider plan space or for measured time.

Before the proofs merge: the README entries and `docs/proofs.md` must say the above
(per-file `##` sections, "at a glance" rows, "What remains unproved" entries, README
entries appended in `_CoqProject` order, trailing `Print Assumptions` removed, the tex's
"validation records accompany" sentence removed). Codex has accepted this re-scoping.

## 8. Validation matrix

| Case | Required observation / evidence |
|---|---|
| Alias, alpha-renaming, helper extraction | Same key relationships, packed result, exact reads; the §0 probes as pins |
| Same/distinct arguments with identical types | Correct return layout; distinct instances per partition |
| Two copies independently mutated from one origin | Unique versions; no semantic or storage alias |
| Declared dense signature / ascription with shared arguments | Dense, today's bits; index-types/242 unchanged; the former BL3001 case accepted |
| `ad.grad` / `jvp` / `vjp` over a two-parameter body at `(A, A)` | Independent slots; ad-jvp-comb/020, /091 unchanged |
| Comm sampler over an alias, with and without an intervening write | Claim accepted / refused per §2.5 |
| Double transpose; Sym/Antisym/Herm inputs; negated compact reads | Normal form and reconstruction agreement, zeros and fixed points, signed-zero cases |
| Transposed consumer of a strict fold | Bytes equal to today under `BLADE_FP_REPRO=1 BLADE_FP_CONTRACT=off` |
| Pure compute with one/many consumers, empty domain, in a helper | Values; justified allocation and evaluation counts; BL8003 at the compute's site |
| Producer may fail in an unrequested cell; conditional consumer | Required failure preserved; output prefix and abort code |
| Snapshot, input write, transposed consumer | Reads the earlier version; backing/copy/scheduling accounted for |
| Writing producer with several consumers | Once-only writes in order; never duplicated by recomputation |
| Program split across modules or helpers | Same observations; no accidental module barrier; ASan clean |
| Foreign/writable return or unknown call | Explicit boundary or conservative refusal |

Gates. A non-gated elaboration change is invisible to `opt-diff`, and to `test interp`
and `diff-oracle` (the interpreter consumes the same typed IR: Interp/Loops.fs:1110
reads `info.Identities`). Only corpus pins catch a P1 regression, and today NO corpus
file feeds a plain `let X = Y` array alias into a comm or gram application: P1 ships a
W4-1-style refusal-and-emission sweep with a manifest
(`bench/notes/round3/w4-1-sweeps/` is the template) and new pins, not just updated
ones. P3/P4 realization decisions are side tables, so `test interp`, `diff-oracle` and
`opt-diff` all keep their power; `--memcheck` is part of P4's gate. Pin numerical modes
where a bit-exact comparison needs them; measure cost separately from correctness, at
non-power-of-two extents with interleaved A/B runs.

## 9. Non-goals and follow-up decisions

No live mutable transpose view, no content-based identity, no unrestricted strided
traversal, no runtime COW by default, no claim of globally fastest hardware execution.
The normalizer is bounded. Before P4: the exported sharing-witness ABI, the resource
model and candidate family, the ownership/borrowing policy for external and writable
values, and whether the compact-to-dense boundary coercion of §2.3 is wanted. None is a
prerequisite for P1 or P2.

Incidental: a `Poly<T^1>` tail-pack kernel applied via `object_for(cg) <@> (A, A)`
raises BL6001 "dangling VarId reference" on master (review §2.12); unrelated, to be
filed separately.

## Appendix: Codex consultation (2026-10-24, read-only, PAL clink)

Codex, asked the eight questions behind §2.3-§2.5, §3's fold rule, §4's boundary rule,
§0 and §7: proposed the sampler wording adopted in §2.5; confirmed the compute
commitments of §4 (adding the BL8003 empty-input point); proposed keeping a materialized
ABI at surviving boundaries while relaxing physical allocation internally (adopted, §4);
proposed compact-to-dense boundary coercion (recorded as the alternative in §2.3; the
simpler declared-layout rule was chosen); proposed independent AD slots (adopted, §2.4);
proposed the strict/licensed fold-order split (adopted, §3); gave the gain and loss
inventory of §0; accepted re-scoping the proof prose, holding that
`materialization_elimination` does conclude full observation equality and that
`snapshot_read_preserved_by_later_write` does model a store write followed by a
persistent snapshot read (both true and both reflected in §7's wording). Its factual
corrections to the review: "no mutation" should read "no live reads of mutable
backing" (`write_store` exists), "nothing is stored" should read "no operational
retention semantics" (a finite list is defined), and the paper does state the
reduction-order obligation (tex l.355-356) without a concrete rule.
