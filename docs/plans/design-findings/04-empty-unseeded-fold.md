# 4. An empty unseeded fold fails when stored and returns a seed when deferred

**Status:** BUILT 2026-12-19 ("Empty dimensions written in the source are refused; an unseeded fold
over no cells fails in both spellings"). The table under "Fourth ruling" is built as stated:
- BL3039 ("dimension with no content") refuses, in `check`, a static range with lo >= hi
  (`TypeCheckInfer.inferDotDotRange`), and in a pre-pass over the program as parsed
  (`TypeCheck.emptyDimensionErrors`) an index type of static extent zero (`Idx<0>`, a compact index
  type over a base of extent 0; any extent that folds to 0, G615, built 2026-12-22 and not tested)
  and an empty literal `[]` written as a value. BOUNDARY: an empty row inside a literal (a strict triangle's last row, a ragged empty
  row) and an extent the compiler deduces are not refused. A static-struct domain whose conjuncts
  admit no solution was left warning (BL4010) by this build; the owner ruled on 2026-12-20 (G537)
  that it is an error, and it is now BL3040 at the struct's declaration (formalism 3.5).
- An unseeded deferred fold over a computation not proved to have a cell (every axis a literal
  extent of at least one) carries its seed in the new IR node `IRNonEmptySeed` (one per unseeded leg
  of a join; `(*)` seeds are marked unseeded now too). The interpreter counts the cells it folds;
  the C++ lane tests the nest's extents after the fold (`CodeGenBinding.reduceNonEmptyGuard`); the
  LLVM lane tests them before it (gap G536). All fail BL8003 over no cells. A seeded fold over no cells is its seed.
- Partial folds (`axes = k`) fold each kept cell's run under the same rule; each leg of a `<&!>` tree
  or reduction join is its own fold; `prodsum` is the seeded sum from zero (0 over no cells).
- The gate of "Recommendation": a fold whose extent is a literal of at least one carries no guard and
  its plans are unchanged; a guarded fold declines the plans that need a literal or total seed (the
  producer-carried hot-row and epilogue-leg forms are set aside in C++).
Formalism 2.3, 6.4, 7.3 and 15.2, features/sql.md section 10. Witnesses: anon-ranges/020, 021,
static/039, 040, sql-reduce/064 to 068; migrated programs are listed in the lane report.

**Ruling (owner, 2026-12-19):** "0..0 is not a valid range, so they should both fail on that. Maybe
it's a missing error code?" Both spellings fail (option 1 below), and the empty range is itself the
error.

## The range itself

The owner's hunch is right: no code exists for an empty range. On the build of 2026-12-19:

```blade sketch
let r = 0..0                     // accepted: Array<Int64 like Idx<0>>
let s = reduce(0..0, (+))        // BL3007, raised by the fold, not by the range
let k = 3..1                     // accepted; extent 0 at run time
let m = method_for(0..n) <@> f |> compute      // n = 0 at run time: accepted, extent 0
```

So the ruling adds a rule the language does not have: `m..n` needs `m < n`. Statically that is a
compile-time refusal at the range; with a bound known only at run time it is a panic where the range
is built. Both need a code (none of BL3007, BL3016, BL8003 or BL8006 says "empty range"). With it, the
witness above fails at the range in both spellings, before either fold is reached.

**Second ruling (owner, 2026-12-19), on whether this reaches `Idx<0>`:** "Yes, Idx<0> is semantically
trivial, and nonsensical in context because we wouldn't ordinarily be interested in a dimension with
no content. The question of what Idx<0> might mean could be interesting though, take a beat to
consider it."

So a dimension declared with no content is refused: `Idx<0>`, `range<I>` over it, `0..0`, a reversed
range, an empty literal `[]`. Arrays that are empty by DATA (a filter that keeps nothing,
`compound(a, mask(a, p))`) stay legal; their stored unseeded fold is BL8003 already and their deferred
fold fails the same way, which is option 1 below.

### What `Idx<0>` means

- **As a domain it has no members.** `Nat<Idx<0>>` is uninhabited, so a kernel over it never runs, and
  an array over it is the one empty function: it holds no information.
- **Among index types it is the zero.** It is the identity of concatenation (`join` of an `Idx<m>` and
  an `Idx<n>` axis is `Idx<m + n>`) and it annihilates products (a frame with an `Idx<0>` factor has
  no cells), as `Idx<1>` is the unit of products.
- **The language already has it, as a base case and never as data.** The `| zero -> zero` arm of a
  `let rec` is the family at extent 0, the empty prefix. The seed of a fold is the value of that fold
  over no cells. In both, someone else supplies the meaning: the arm, the seed.
- **It is what `<|>`'s zero would be if shapes could vary** ("first non-empty"). Shapes are static, so
  the choice operator encodes absence as a zero value instead (note 10).

Read that way the ruling is exact: `Idx<0>` is not a dimension a program declares or holds, it is the
question a base case answers. The only place a program legitimately meets no cells is data, where the
count is a run-time fact.

**Third remark (owner, 2026-12-19):** "In either case, I think it's safe to say that Idx<0> isn't
something a user would write intentionally, so it's probably fine to use the `zero` concept if the
need arises." So there is no surface form for an empty dimension: where one is needed, it is `zero`.
My reading, not the owner's words: a fold's seed is its `zero`, so a seeded fold over a range that is
empty at run time keeps returning its seed, and only the unseeded one fails. To be put to the owner
when this note is built.

**Fourth ruling (owner, 2026-12-19):** "We'll return the seed."

So a fold WITH a starting value over a range that is empty at run time gives that value, as today.
It follows that a range empty at run time cannot itself be the error; the rules are then:

| Case | Rule |
|---|---|
| A dimension with no content, written in the source (`0..0`, `3..1`, `Idx<0>`, `[]`) | refused at compile time (the new code) |
| A range or array that turns out empty at run time | legal, like a filter that keeps nothing |
| A fold with no starting value over no cells, stored or deferred | fails (BL8003), in both spellings |
| A fold with a starting value over no cells | its starting value |

### The questions as they were put

(Put to the owner again on 2026-12-19 in plainer words, since "returning its seed" was not clear: a
fold may be given a starting value as its third argument, `reduce(xs, (+), 0.0)`; over no cells its
answer is that starting value. The question is whether that still holds when the cells are a range
that turned out empty at run time, or whether the empty range fails first.)

- **A run-time empty RANGE under a seed.** `reduce(0..n, (+), 0)` with `n = 0` returns the seed today
  (sql.md section 10: a seeded fold over a dynamically empty operand is its `init`). If the empty range
  is itself the error, this fails at the range. The base-case reading says the seed answers it; the
  other reading says a range's bounds are computed by the program, so an empty one is a mistake in a
  way an empty filter result is not.
- **What moves.** 31 files in the corpus and the docs name `Idx<0>`. Among them are the witnesses of
  the December rule that a kernel over zero cells forces nothing (`failure-contract/090`, `098`,
  `444`); that rule stays for data-empty arrays and its witnesses would be rewritten over one. A
  `static struct` domain with no solutions "warns and iterates zero times" today (formalism 3.5) and
  would be refused instead. 160 corpus files and 3 examples build a range with a non-literal bound;
  how many can be empty at run time is not counted.

## The finding

```blade sketch
// n is 0 at run time
let deferred_sum = reduce(method_for(0..n) <@> lambda(i) -> Float64(i) * 2.0, (+))    // 0.0
let stored = method_for(0..n) <@> lambda(i) -> Float64(i) * 2.0 |> compute
let stored_sum = reduce(stored, (+))                                                  // BL8003
```

Run on the build of 2026-12-19 (interpreter lane). Formalism 6.4 and `docs/features/sql.md` section 10
state it: "the two spellings keep distinct empty-input rules".

This is what remains of the first finding of the 2026-11-20 review. Its main case, a deferred map
answering differently per consumer after a write, was closed by the borrow rule (decision 1 of deep
review 2, 2026-11-23). On 2026-11-24 the owner refused zero-moving stages (BL4022) on the criterion
that `|> compute` must not change a value when no write is involved. Here it changes a value into a
failure, with no write. The deep review 2 page has no row for it.

## What the research found

Read from the source by Codex, not run.

- **Stored guards.** C++: `CodeGenBinding.genReduceBindingInner`, `CodeGenExpr.renderReduceExpr`.
  Interpreter: `Interp.ArrayOps.reduceArray`. LLVM: `EmitLlvm.emitReduceCore`. Specialized forms carry
  their own: `renderCompactionFold`, `genJoinAggFold`, `genGroupAggPeelCpp`, `tryGenRowFoldJamNest`,
  and LLVM `bindGroupAggPeelIn`.
- **Deferred seeds.** `TypeCheckInferReduce.tryInferReduceComputeLeaves` and
  `TypeCheckInfer.inferReductionJoin` synthesize a zero for `(+)` and mark it unseeded
  (`TypedAst.markUnseeded`); for `(*)` they synthesize a one with no mark. `Lowering.lowerUnseededSeed`
  resolves the mark by route (-0.0 on a strict route, +0.0 on a licensed one, gap G74) and removes it
  before the optimizer runs. So after lowering nothing records that a seed was implicit.
- **Pins.** 14 corpus tests require BL8003 on an empty unseeded fold (12 with builtin `+`, 2 with a
  custom kernel): `basic/525`, `functions/193`, `195`, `200`, `544`, `562`, `585`, `index-types/517`,
  `loops/634`, `635`, `sql-group-by/066`, `sql-joins/005`, `sql-masks/018`, `sql-reduce/031`. Five pin
  the deferred success: `sql-reduce/032`, `033`, `functions/589`, `private-memo/116`, `150`. One pins the
  static refusal, `loops/531` (BL3007).

## Options

1. **Both spellings refuse.** An unseeded fold needs at least one cell: BL3007 when the extent is
   statically zero, BL8003 at run time. A seed (`reduce(x, (+), 0.0)`) defines the empty case. The
   deferred fold gains a guard, and the implicit-seed mark must survive lowering for both operators.
   Five tests flip.
2. **Builtin `+` and `*` return their identity in both spellings.** An empty sum is zero, an empty
   product one; a custom kernel still needs a seed or a cell. The stored guards for builtin folds go.
   Twelve tests flip, and an empty mean becomes a float division of zero by zero instead of a refusal.
3. **Keep the split** and record it as an exception to "compute changes no value".

## Recommendation

Option 1 is ruled. The gate below still applies to how it is built.

Codex recommended option 1. So did I, with one gate it did not propose.

Option 1 fits the language's habit (refuse, and let the user write the seed), keeps the empty mean a
coded failure, and leaves the G74 seed sign a matter of rounding only. Its cost is in the optimizer:
a deferred unseeded fold over a run-time extent is total today and would become able to fail, and
several plans admit only total folds (compute elision, sibling folds, epilogue legs, the fused
recurrence folds). Option 2 moves the other way and makes more folds total.

So: adopt option 1 only if no bench kernel and no corpus `blade plan` record loses an applied plan
because of the new guard; a fold whose extent is a literal of at least one needs no guard and loses
nothing. If the gate fails, bring option 2 back to the owner with the measured losses.

**Question for the owner:** should an unseeded fold over no cells be refused in both spellings, or
should the builtin sum and product of nothing be zero and one in both?

## Phases

1. **Contract.** The rule for static emptiness, for a rank-k full fold, for each leg of a join and for
   an empty group of a grouped fold, written as accept / refuse examples.
2. **Keep the origin.** The unseeded mark covers `(*)` and survives to the emitters and to `IRTotality`.
3. **Guards in every lane**, at the deferred terminals: C++ `genReduceFoldNestLines`, interpreter
   `forceReduceComputeBody`, LLVM `emitReduceComputeBody`. The guard runs once before the nest, never
   forces an empty map's body, and never evaluates a range bound twice.
4. **Optimizer.** `OptimizeComputeElision.elidedFoldSeed` and its consumers already keep BL8003 for the
   stored form; they take the same care for the deferred one. Run the gate above here.
5. **Witnesses and text.** Stored and deferred twins for run-time zero, static zero, one cell,
   products, joins, partial and full folds, with and without a seed; formalism 6.4, sql.md section 10
   and the G74 ledger row.

## Risks

- Plans that needed a total fold decline. That is the gate.
- Programs that sum an empty deferred range and rely on zero now fail and need a seed. Five corpus
  tests do; examples were not counted.
- Not verified: lane parity of the current behaviour beyond the interpreter probe, and every number in
  the pins list beyond a text search.
