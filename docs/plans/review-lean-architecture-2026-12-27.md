# Bringing Lean proofs into Blade's compiler

First review, 27 December 2026 · `claude/quirky-mendel-s4nj16` at `cd908fe4a`

**Keep the Lean models and the differential tests. Start compiler integration by checking
one real transpose rewrite against a theorem.** Packed integer division shows why
checking the actual decision matters.

A useful question for every proof link is *what would make this particular decision
invalid, and where does the compiler rule it out?* Today a citation can be correct, the
compiler and Lean can choose the same route, and that route can still produce a wrong
answer. The first job is to separate a theorem's hypotheses from the conditions under
which Blade applies a rule.

## 1. A route both implementations agree on can be wrong

**High priority.** In C++, LLVM and the interpreter, dividing a packed antisymmetric
integer array by a symmetric one can return the wrong sign or suppress a required failure.
The routing logic predates the Lean branch. The branch adds a citation whose wording
overstates its scope. I found no contradiction in the Lean theorems.

### Wrong sign with a nonzero divisor

```blade check
let A: Array<Int32 like AntisymIdx<2, 2>> = [[-2147483647 - 1], []]
let S: Array<Int32 like SymIdx<2, 2>> = [[2, 2], [2]]
let Q = A / S
let D = decompact(A, 0) / decompact(S, 0)
let lower = A(1, 0)
let packed = Q(1, 0)
let scalar = A(1, 0) / S(1, 0)
let dense = D(1, 0)
lower
packed
scalar
dense
```

For the second run substitute `Int64` for both element types and `-9223372036854775807 - 1`
for the stored value. All three lanes gave these results.

| Element | Lower numerator | Packed quotient | Scalar and dense quotients |
|---|---:|---:|---:|
| Int32 | −2,147,483,648 | +1,073,741,824 | −1,073,741,824 |
| Int64 | −9,223,372,036,854,775,808 | +4,611,686,018,427,387,904 | −4,611,686,018,427,387,904 |

Wrapping negation fixes the minimum integer. Both halves of `A` therefore read the same
minimum. Dividing each by two must give the same negative number. Blade divides the
upper entry, then negates the quotient for the lower read. This changes the answer.

### Lost failure on the diagonal

```blade check
let A: Array<Int32 like AntisymIdx<2, 2>> = [[6], []]
let S: Array<Int32 like SymIdx<2, 2>> = [[0, 2], [2]]
let Q = A / S
let diagonal = Q(0, 0)
diagonal
```

This returned `0` with exit code 0. Changing only the right hand side of `Q` to
`decompact(A, 0) / decompact(S, 0)` raised `BL8013` and exited 1. A strict triangle
synthesizes zero without evaluating the division. A proof that reflected **values**
agree would still need a separate argument that omitted evaluations cannot fail.

### Why the checks allow this

1. [StructuralTransform.fs](../../src/StructuralTransform.fs#L53) chooses `Gather true`
   for `A / S`. [TypeCheckInferArith.fs](../../src/TypeCheckInferArith.fs#L512) turns that
   decision into a strict range at lines 560–576. The decision has no element type or
   information about divisor values. `blade plan` confirms antisymmetric storage for `Q`.
2. [SharedTransform.lean](../../proofs/lean/BladeProofs/SharedTransform.lean#L101)
   makes the same decision. But `dispatch_mirror` and `dispatch_zero` both require
   `exact_op op = some f`. Only addition, subtraction and multiplication on mathematical
   integers qualify. Division returns `none`. The separate `division_boundary` only
   computes two route choices. [The proof notes](../proofs.md#L2750) state this limit.
3. [The citation](../../src/ProofLinks.fs#L129) describes a general guarantee.
   [The bridge](../../tests/ProofBridgeTests.fs#L256) compares the route enum for division.
   Its [inferred layout checks](../../tests/ProofBridgeTests.fs#L376) cover `+`, `-`, `*`.
   Neither check compares the quotient or the failure behavior. Even a successful Lean
   comparison of the two dispatchers would leave both examples undetected.

**Recommended correction.** Address [§8.5](../formalism.md#L4189) together with the
[integer contract](../formalism.md#L251). For signed integer `A / S`, use a dense result
unless both reflection and safe omission of the diagonal are established. This can
change the inferred index type, so document the typing change and retain ordinary
ascription checks. Pin the two programs against scalar and dense evaluation in each
lane. Review unsigned and floating division separately under their own contracts.
Scope `sign-routes` to the operators and domain proved, with a separate machine-arithmetic
lemma before claiming a result for wrapping values.

## 2. Where proof evidence should live

Blade already has three useful kinds of evidence. They answer different questions.

| Evidence | Question it answers | Limit |
|---|---|---|
| [ClaimVerdicts](../../src/TypeCheckIde.fs#L245) and [ProofKind](../../src/Deduce.fs#L3865) | What did Blade deduce, sample or accept from a declaration? | A polynomial identity, a machine identity and a user licence have different uses. A concrete refutation takes precedence. |
| [ProofLinks](../../src/ProofLinks.fs#L245) and the [audit](../../proofs/lean/scripts/Audit.lean#L318) | Which model result is cited, and what assumptions does it use? | The audit checks names and allowed dependencies. The correspondence to the prose and the F# rule still needs review. |
| [ProofBridgeTests](../../tests/ProofBridgeTests.fs#L1379) | Do selected observations agree with computations in Lean? | Generated equalities cover particular inputs. The bridge can compare a routing choice without validating its consequence. |

The missing question is *did this instance satisfy a theorem's premises?* Record that at
the point where the compiler chooses the representation or rewrite. Keep the answer
separate from the verdict on a user's claim. For example, an accepted `comm` declaration
must not silently become evidence of bitwise exchange, purity or safe omission of a call.

### Reuse the compiler's existing distinctions

[ArrayIdentity](../../src/Types.fs#L141) distinguishes the same value (`AIDMapped` over
a stable root), a related operand that can share an iteration group (`AIDRelated`), and
a dense result with permission to use private storage (`AIDMirror`). Preserve those
distinctions. Use a small typed witness specific to each rule. For a packed operation,
record the operator and arithmetic domain, the input and result index classes, the
exchange relation, and the diagonal and failure obligations. A proof of equal cells
alone grants no permission to change aliasing, storage or evaluation order.

The private mirror shows where to carry this information. [The type checker](../../src/TypeCheckInferApply.fs#L575)
runs two judgments, discards both successful explanations and retains the two identities
in `AIDMirror`. [The optimizer](../../src/OptimizePrivateMirror.fs#L272) checks the shape
again and constructs a fresh explanation. Preserve the facts needed for replay across
that handoff, tied to the kernel and operand versions. Keep the work threshold a cost
decision. Changing the threshold should leave the semantic theorem alone.

[Effects.Decisions](../../src/Effects.fs#L108) already has a rule and version. Its
collector is optional, deduplicates records and supports withdrawal and rollback.
Use it to **display** the status of evidence held by the actual decision. A compiler
check must run even with the collector off. Project structured fields to `plan --json`
for the rule, theorem, checked property, assumptions still trusted and replay outcome.
Keep the existing plain-text explanation. Avoid parsing it to authorize a rewrite.

## 3. First integration experiment

**Check a shorter, nonempty chain of transposes on one dense base.** Restrict the
first case to plain axes, swaps only, no named-chain splicing. The compiler can keep
its existing search for a short sequence. A cheap equality test suffices to check
what it found.

In [index-types/546](../../tests/corpus/index-types/546_transpose_chain_composes.blade),
`blade plan` reports the following applied rewrite for `R`.

| Fact | Source | Replacement |
|---|---|---|
| Base | `A` | `A` |
| Swaps, innermost first | `(0,1) (1,2) (0,1)` | `(0,2)` |
| Map from base axes to output axes | `[2,1,0]` | `[2,1,0]` |
| Eager copies | 3 | 1 |

The indexed citation [checked_normalization](../../proofs/lean/BladeProofs/StructuralCalls.lean#L370)
justifies constructing a normal form from a swap candidate. For checking the **actual
replacement**, [replay_sound](../../proofs/lean/BladeProofs/SharedTransform.lean#L145)
is a closer fit. It turns equality of complete summaries into equality of modeled reads.
The general theorem assumes two commuting involutions. In the swap-only fragment the
payload never changes, so both actions can be instantiated with identity. No theorem
about optimality of the swap search is needed.

1. **Capture the actual pair.** At [the rewrite](../../src/OptimizeTranspose.fs#L1163),
   project the original IR and the rebuilt candidate independently. Include the base
   binding and version, logical rank, ordered axis identities, element type and swap
   lists. Derive the second list from the rebuilt IR to catch a rebuilding error.
   Compare the two result types, keeping named axes distinct even at equal extents.
   Reject mismatched bases, out-of-range axes and unsupported nodes.
2. **Prove the checker once.** Have Lean recompute both summaries from the lists. Prove
   that acceptance implies equality of structural reads by applying `replay_sound`.
   Keep the existing F# type and storage guards. The projector, binding identity and
   the correspondence between Blade's IR and the model remain trusted. State those
   limits even when replay succeeds. The existing [781 normal-form rows](../../tests/ProofBridgeTests.fs#L221)
   cover ranks 2–4 through depth three. They call the helper before IR rebuilding.
3. **Replay in CI first.** Batch real rewrite records through one checker using fixed,
   versioned data. Use the existing kernel-based test path for the pilot. Require a
   result for every eligible instance, including duplicate-looking sites. A missing
   record, stale schema, rejected substitution or unavailable checker must fail that
   job. Compare realized outputs with the optimization off as a separate test.
4. **Only then put it on the compilation path.** Measure a prebuilt Lean checker over
   a batch or via a narrow library interface. Keep Mathlib and tactic execution out of
   ordinary builds. A native checker adds trust in compilation and the data boundary.
   Distinguish this from kernel replay. In a mode requiring validation, keep the
   original IR if the checker cannot authorize an optional rewrite.

**Acceptance tests.** Change the proposed swap to `(0,1)`, reverse a noncommuting
two-swap sequence, change the root to another array of the same shape, and try an
out-of-range axis. Each must be caught at the appropriate boundary. Keep
[index-types/554](../../tests/corpus/index-types/554_transpose_identity_nested_view_write.blade)
as a negative control. Its double transpose preserves reads, but removing the last
copy could expose a write. The current plan correctly declines. Extending the pilot
to empty chains needs an additional storage argument.

## 4. What to streamline

**Separate migration bookkeeping from compiler contracts.** All 2,717 Rocq ledger
rows already have a disposition. Keep Rocq's independent checks and the ledger as
the port history. Allow new compiler obligations to originate in Lean without a
placeholder Rocq result. Give each compiler-facing rule a stable Lean declaration
with an explicit expected proposition. Check the implementation against that type
and audit its dependencies regardless of ledger status. Review changes to the
proposition itself. A typed declaration catches a changed premise that retaining
the same theorem name would hide.

[Audit.lean](../../proofs/lean/scripts/Audit.lean#L237) retains rows by name.
[Its declaration check](../../proofs/lean/scripts/Audit.lean#L318) tests existence and
inspects axioms for `ported` and `subsumed` rows, while `mathlib` rows receive the
existence check. It cannot establish equivalence to a Rocq statement or the English
citation. For instance, [wreath-repeat](../../src/ProofLinks.fs#L174) mentions a general
`(r!)^k` factor. Its [single cited theorem](../../proofs/lean/BladeProofs/Wreath.lean#L665)
computes a rank-three example for `x * x * y`. Label this as a counterexample to
unconditional block exchange, or supply the general result with its hypotheses.

**Share the tested computation.** The bridge calls
[StructuralTransform.relative](../../src/StructuralTransform.fs#L85) on 441 examples.
Production computes the same permutation comparison and action composition at
[the pair candidate](../../src/TypeCheckInferApply.fs#L342) and
[the mirror candidate](../../src/TypeCheckInferApply.fs#L552). Call `relative` in
both. Leave eligibility with the callers. In particular, equal actions should still
be handled differently in the two paths.

**Measure coverage by property.** Of 25 citation IDs, 13 have at least one bridge group
tagged `Compiler`, one has only arithmetic rows (`wrapping-triangle`) and 11 have
no group assigned directly. This counts labels, not semantic coverage. The six
[private-mirror cases](../../tests/ProofBridgeTests.fs#L944) compare selection with
a scalar analogue of a row kernel. They do not reconstruct a dense result.
[StructuralAB.b_exact](../../proofs/lean/BladeProofs/StructuralAB.lean#L238) takes
exchange as a hypothesis. For the next proof after transpose, establish exchange for
one actual `Int64` row `prodsum` by lifting pointwise wrapping multiplication through
the same ordered fold. Compare the packed stream and all reconstructed reads with
a dense execution, including edge sizes. Keep that test separate from selection.

**Tighten CI and remove duplicate work.** Require nonempty expected groups for rules
used to authorize rewrites. Today's [one-way check](../../tests/ProofBridgeTests.fs#L1512)
accepts an omitted group, and an empty group still gets a
[completion marker](../../tests/ProofBridgeTests.fs#L1382). Run the inexpensive
citation check on every compiler change. Include [Types.fs](../../src/Types.fs#L182)
in [the workflow](../../.github/workflows/proofs.yml#L34) and
[TestMap](../../tests/TestMap.fs#L72). The bridge calls `sameIdentity` directly.
Include the actual consuming pass when a rule gains replay. Run the full audit once
per job. [The workflow](../../.github/workflows/proofs.yml#L212) invokes it directly
and [the bridge](../../tests/ProofBridgeTests.fs#L1474) invokes it again. Retain
the zero-skips gate. All 91 Lean modules import Mathlib wholesale. Isolate the small
executable definitions needed for a checker and keep their proofs in the full library.

## Scope and checks

Reviewed the locally available branch tip, without merging the ten intervening commits
on local `master` (`548011101`). Its sign-routing code is the same apart from comments.
Line references above refer to the reviewed revision.

| Check | Result |
|---|---|
| Release build using cached .NET packages | 0 warnings, 0 errors |
| `blade test proof-links` | 6 passed, 0 failed |
| `blade test proof-bridge` | 27 passed, 0 failed, **36 skipped**. Built 3,254 rows across 35 groups. Lean comparison and the audit did not run. |
| `proofs/count-theorems.ps1 -Check` | 2,468 counted results in the 81-file main tower. This checks counts, not proofs. |
| Static inventory of all three lanes | 91 ledgers. 2,554 ported, 131 Mathlib, 26 subsumed, 6 dropped, 0 pending. Of 14 rows marked native, none is among the 57 distinct Lean names linked by the compiler. |
| Compiler evidence | Read plans for structural-identity 024, 037, 040 and index-types 546, 554. Ran four division probes in each of the three lanes. |

I used `blade run --print-form test` for C++ and LLVM, enabling `BLADE_LLVM=1` for the
latter and confirming that each build emitted LLVM IR. For the interpreter I passed
the same sources through `Blade.Lowering.lower` and `Blade.Interp.Run.runProgram`.
Every lane consumed the same representation choice. A test that only compares lanes
would miss the problem.

The checkout pins Lean and Mathlib 4.37.1. Lake was unavailable and the shell could
not resolve GitHub. I did not rebuild the Lean or Rocq libraries or run either proof
checker. This review changes no compiler behavior.
