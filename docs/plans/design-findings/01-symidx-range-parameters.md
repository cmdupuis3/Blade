# 1. `range<SymIdx>` hands the kernel prefix offsets

**Status:** BUILT 2026-12-19 (claude/df-index, commit "range<SymIdx> and range<AntisymIdx> hand
the kernel canonical indices"): the three binding sites add the level's bound dependencies and
strict step, the AD tangent and sign-ruled operator loops stopped compensating, the corpus programs
and the three probes are migrated, formalism 7.3 states the canonical rule.

**Ruling (owner, 2026-12-19):** "agreed, the natural interpretation of range<SymIdx> is an index tuple
in the canonical range, not the raw index values." Option 1 below is the plan.

## The finding

`method_for(range<SymIdx<r, N>>) <@> lambda(p0, p1, ...)` binds each parameter to the raw triangular
loop counter, not to the canonical index. The natural kernel is silently wrong off the first row:

```blade sketch
let A: Array<Float64 like Idx<3>> = [1.0, 2.0, 4.0]
let naive = method_for(range<SymIdx<2, 3>>) <@> lambda(p0, p1) -> A(p0) * A(p1) |> compute
let right = method_for(range<SymIdx<2, 3>>) <@> lambda(p0, p1) -> A(p0) * A(p0 + p1) |> compute
// naive(1, 1) = 2.0, naive(1, 2) = 4.0, naive(2, 2) = 4.0
// right(1, 1) = 4.0, right(1, 2) = 8.0, right(2, 2) = 16.0
```

Run on the build of 2026-12-19 (interpreter lane). Formalism 7.3 records it as "observed behaviour,
not endorsed semantics"; the intended reading is canonical. Nothing on master has changed it since the
review of 2026-11-20, and the deep review 2 page has no row for it.

## What the research found

Read from the source by Codex, not run; the three producer comments were confirmed by grep.

- **Binding sites.** C++: `CodeGenLoopNest.genElementBindingPeel`, reached through
  `genElementBindingNew`. Interpreter: `peelElement` inside `Interp.Loops.interpretNest`. LLVM:
  `EmitLlvm.applyToArr`, which already has an `absoluteAt` helper that computes the absolute coordinate.
  All three bind the counter and skip the level's bound dependencies and strict offset.
- **Compiler-generated ranges that compensate today.** `GradSweeps.tangentOfMapCore` and
  `TypeCheckInferArith.inferArithShapes` build ranges over a symmetric type and rebuild the canonical
  index from prefix sums themselves. They must change in the same commit, or the conversion is applied
  twice.
- **Programs whose values change.** 14 corpus programs: `loops/170`-`175`, `index-types/239`, `480`,
  `481`, `482`, `484`, `failure-contract/019`, `private-memo/030`, `symmetry/037`. `index-types/577`
  builds changed values but keeps its pinned abort. Three probe programs under
  `docs/research/latent-symmetry/probes/`. No program in `examples/`. Eight further corpus programs use
  the construct and do not change (five rejections, three kernels that ignore the coordinates).
- **A diagnostic to reword.** The BL5500 text in `GradNormalize` and its pin in `ad-jvp-comb/104`
  describe the offsets.

## Options

1. **Canonical parameters, in one change.** The natural kernel becomes right. Existing kernels written
   against the offsets (`A(p0 + p1)`) change meaning or fail their bounds check.
2. **A transition spelling.** Add an explicit canonical form, refuse the old one for a release, then
   reassign it. Two meanings live side by side for a while, plus new syntax and diagnostics.
3. **Keep the offsets and name them.** No migration, but the storage layout stays in the language and
   every user keeps reconstructing the index by hand.

## Recommendation

Option 1. Codex and I agree. The offsets have no use a subscript does not already serve (`A(i, j)`
reads canonically), no example relies on them, and the formalism already calls them unintended. The
14 corpus programs are the whole known blast radius; a transition spelling would cost more than the
migration it protects.

**Question for the owner:** may `range<SymIdx>` and `range<AntisymIdx>` hand the kernel canonical
indices from the next landing on, with the 14 corpus programs and the three research probes migrated
in the same change?

## Phases

1. **Witnesses first.** Expected canonical tuples at ranks 2 and 3, written by hand from the
   definition, for symmetric and strict antisymmetric ranges, mixed slots (`range<SymIdx<2, I>, J>`),
   aliases and the inline form. Two lanes agreeing is not evidence here: they share the omission.
2. **One atomic change.** The three binding sites add the dependency counters and the strict offset;
   the two internal producers drop their prefix sums. Loop bounds and storage addressing stay
   left-justified, so this is a parameter-binding change only.
3. **Migrate and reword.** The 14 corpus programs, the three probes, BL5500 and its pin, formalism 7.3
   (the paragraph shrinks to one sentence).
4. **Validate.** Zero-warning build; `loops`, `index-types`, `symmetry`, `ad-jvp-comb` blocks; the
   interpreter, LLVM and optimizer differentials; `blade test docs`.

## Risks

- A kernel that compensated for the offsets becomes wrong or out of bounds. Inside the repository the
  list above is complete as far as a static search can tell; code outside it is not known.
- The unmerged `feat/lie-stdlib-p0` branch builds on the research probes and must be migrated with them.
- `docs/plans/plan-scheduled-recurrences.md` defines a recurrence's history by the canonical
  enumeration of its domain and leaves symmetry quotients out for now. This change makes ranges over
  symmetric types agree with that definition before induction reaches them.
- Not verified: execution of any affected program after the change, LLVM admission, performance.
