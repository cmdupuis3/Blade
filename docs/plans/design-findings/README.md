# Design findings from the formalism review

**Status:** BUILT 2026-12-20 on `claude/design-findings` (master fd3ae94a merged in first). The owner
ruled on all ten notes on 2026-12-19 and asked for the build the same day; nine notes are built and
note 10 is no action. On 2026-12-20 the owner ruled on the four questions the build had left, and
those are built too ("The rulings of 2026-12-20" below). Notes 1, 2, 5, 6 and 10 are finished and their
files are removed ("Removed notes" below); the others quote their rulings and carry their own Status
line. "What was built" below is the short form; "Left open" lists what the build did not
reach.

## Where these come from

On 2026-11-20 a read of `docs/formalism.md` for places where the DESIGN is less tight than it should
be gave ten findings. The owner asked for the list to be cut to what is truly problematic: a user
writes the natural program and gets a wrong or surprising answer, or two rules contradict. On
2026-12-19 the list was checked again against master (bc50def5), against the deep review 2 page, and
against the recursive-array work in `plan-scheduled-recurrences.md`.

Each note was drafted with Codex (one read-only research pass per finding: compiler sites, corpus
counts, options), then checked by probes on the build of 2026-12-19 and rewritten. Where a statement
rests on Codex's reading of the source and was not run, the note says so.

## What happened to the original ten

| 2026-11-20 finding | Today |
|---|---|
| 1. A deferred map answers differently per consumer | **Closed** by the borrow rule (deep review 2 decision 1, 2026-11-23): the witness is BL4005. The empty-fold split is what is left: note 4. |
| 2. `range<SymIdx>` prefix offsets | Unchanged: note 1. |
| 3. `T^0` is `T` | Unchanged; partly a ruling (D1): note 5. |
| 4. Int32 literal default against Int64 index integers | Unchanged, and narrower than first stated: note 6. |
| 5. Aliasing depends on the storage class | Mostly closed by the ruling of 2026-12-16 (returned arrays, `w = a`, compound second names). Ragged arrays are left, and the lanes disagree on them: note 2. |
| 6. `EnumIdx` positions and keys; index arithmetic | Index arithmetic **closed** (decision 11, 2026-12-15). The generic-callee case is left: note 8. |
| 7. Lambda typing regimes | Unchanged, and now set against the owner's principle of 2026-12-09: note 3. |
| 8. `<\|>` reads zero as absent | Kept by the owner on 2026-11-24: note 10, no action. |
| 9. `reynolds` needs a `comm` that is false about `g` | Answered by the LICENCE verdict (2026-12-16). A sentence in the formalism is left: note 9. |
| 10. Tuples and packs | The destructuring claim was overstated and is withdrawn; `::` binding a key is now the design. One seam is left, and it is a defect: note 7. |

## The notes, ranked

| # | Note | What was wrong on 2026-12-19 | Verdict |
|---|---|---|---|
| 1 | `range<SymIdx>` parameters | The natural kernel computes wrong cells, silently, in every lane | **RULED:** canonical indices |
| 2 | A second name of a ragged array | Shared in C++ and the interpreter, copied in LLVM: two answers for one program | **RULED:** copy |
| 3 | [Lambda and function typing](03-lambda-function-typing.md) | An alias of a lambda is monomorphic where an alias of a function is generic; a block refuses what the top level accepts | **RULED:** lambdas behave as functions; a performance gate first |
| 4 | [Empty unseeded fold](04-empty-unseeded-fold.md) | `\|> compute` turns 0.0 into BL8003 with no write involved | **RULED:** an unseeded fold over no cells fails in both spellings; a seeded one returns its seed; a dimension with no content written in the source (`0..0`, `Idx<0>`) is a compile-time error (new code) |
| 5 | `T^0` | A signature that says "scalar" accepts and returns arrays | **RULED:** `^0` means rank 0 |
| 6 | Integer literal width | Naming a literal makes `extents(a) * k` a refusal | **RULED:** the Int, Float and Complex defaults stay together (Int32 stays); the better message remains |
| 7 | [Width-only `Tuple<N>`](07-width-only-tuple.md) | Array components pass `check`, run in the interpreter, and are an internal error (BL9002) in C++ | **RULED:** the wrong bracket is a compile error; `Tuple<N>` is a partial type and must work for any components; patterns match the top-level width, with nested patterns; splice kept, regroup retired |
| 8 | [`EnumIdx` observation](08-enumidx-observation.md) | A function that looks at its argument and returns it changes a later grouping order | **RULED:** the value keeps its `EnumIdx` type, as the annotated twin already does; plus one defect to ledger |
| 9 | [`reynolds` licence](09-reynolds-licence.md) | Nothing; the formalism still calls it open | **RULED:** keep the explicit licence and advise |
| 10 | `<\|>` and zero | Nothing new | **RULED:** no action |

## Removed notes

Source comments, corpus headers and the formalism cite these notes by number ("design-finding note
5"); this table is what the number means now. The full text of each, options and research included, is
in git: `git show 2a5d2f36:docs/plans/design-findings/<file>`.

| Note | The rule, and why it is settled | Where it lives | File in git |
|---|---|---|---|
| 1 | `range<SymIdx>` and `range<AntisymIdx>` hand the kernel a canonical index tuple, not storage coordinates. The unmerged branch `feat/lie-stdlib-p0`, written against the old coordinates, was migrated when master was merged into it (a1cab37e) | formalism 7.3 | `01-symidx-range-parameters.md` |
| 2 | A second name of a stored array is a copy in every lane, ragged and dependent-index arrays included. Grouped cell writes stay BL7004 in C++ | formalism 2.7 | `02-second-name-storage.md` |
| 5 | A written `T^0` declares a scalar. A bare `T` keeps any rank, so it may stand for a whole array. **SUPERSEDED IN PART by the owner's ruling of 2026-12-25 (gap G1092):** the note read a bare `T` beside a written `T^0` as the same variable, a scalar; it is rank-free there too, and `T`, `T^0` and `T^k` share one element type. The note's reading "was written before it was clear they'd need to be distinguished" | formalism 5.1, `arity/511`-`523` | `05-caret-zero.md` |
| 6 | A named integer literal stays Int32: the Int, Float and Complex defaults move together or not at all, so Int64 for integers alone is out. The BL3020 message names the binding instead | formalism 2.4, `numeric-defaults/179`-`181` | `06-integer-literal-width.md` |
| 10 | `<\|>` keeps taking the first non-zero cell. No action, and not to be raised again without new evidence: programs use zero as the fallback signal on purpose, the laws of formalism 10.4 are stated for it, and data with real missing values has `compound` and `<\|:>` | formalism 10.4 | `10-choice-zero.md` |

## What was built

Four lanes built the rulings from one base (fe93a923) and were merged in the order I, S, T, L.

| Note | Built | New refusals and codes | Corpus migrated |
|---|---|---|---|
| 1 | `range<SymIdx>` / `range<AntisymIdx>` hand the kernel canonical indices in the C++ generator, the interpreter and the LLVM lane; the AD and arithmetic consumers that compensated for offsets no longer do | none | loops/170-175, index-types/239, 480-482, 484, failure-contract/019, private-memo/030, symmetry/037, ad-jvp-comb/104 |
| 2 | A second name of a ragged, dependent-index or ragged-row array copies its rows into a fresh pool (the length tables are shared); the interpreter and C++ now agree with LLVM | none | ad/075 (its refusal rested on the shared reading; it now runs) |
| 3 | `let NAME = lambda(...) -> ...` is typed, generalized and instantiated as `function NAME(...)` in the same place, at top level and in a block; the block retry (D5) is gone | 24 refusals became accepts (renamed tests) | functions, basic, numeric-widths, numeric-defaults, index-types/653 |
| 4 | BL3039 for a dimension with no content written in the source (`0..0`, `3..1`, `Idx<0>`, a `[]` value); an unseeded fold not proved to have a cell carries `IRNonEmptySeed` and fails BL8003 over no cells, stored or deferred, per join leg; a seeded fold gives its seed | BL3039 | about 40 programs: the empty dimension moved to run time, or a seed added |
| 5 | A written `T^0` / `T<u>^0` is rank 0: an array argument, an array result, and arity lifting around the position are BL3001; a bare `T` is any rank (the call-site lift itself was retired on 2026-12-25, gap G1143) | BL3001 (existing code, new message) | arity/034-042, 050; functions/405, 521, 523; numeric-defaults/055, 065; zero-combinators/009; quickstart-1 `add` |
| 6 | The BL3020 message for a named Int32 literal beside an Int64 names the binding and both fixes | none | none |
| 7 | Every leaf of a nested let-pattern has the type of the component it names; a pattern matches the value's width at every depth; BL3035 (array read with `[]`), BL3036 (tuple or pack read with `()`); `Tuple<N>` is a partial type instantiated per call at the argument's own component types; the regroup at `<@>` is a BL3002 arity error, the splice is kept | BL3035, BL3036, BL3004 for pattern shape, BL3002 for the regroup | 31 programs: 20 wrong brackets, 5 flat patterns, 4 regroups, 2 others; basic/040 had pinned the leaf-typing bug |
| 8 | An `EnumIdx` array handed to a generic callee that observes its values calls the callee's array instance and keeps its type; a negated literal that is a written value of the enum is one literal of that enum | none | index-types/646, 647, 649, 650, 667 |
| 9 | A clause-free `reynolds(g)` with one array in adjacent positions draws the BL4010 advice naming `where comm(..)`; formalism 5.3 states the ruled rule | BL4010 (advice) | pins on reynolds/032, 037, failure-contract/514, numeric-defaults/113 |

Two diagnoses in the notes turned out wrong and are corrected in the notes' Status lines:

- **The `-1` literal (note 8).** The cause was not the excluded-marker exemption: the checker
  resolves bottom-up, so the operand `1` was translated to its hidden ordinal before the negation
  was applied.
- **The REPL BL9001 (found on the way).** It was not a REPL defect: a stored alias of a call with a
  computed argument (`pick(xs + 0)`) lost its identity in `OptimizeTranspose`. Witness symmetry/290.

## The rulings of 2026-12-20

The build left four owner questions. All four were ruled the same day and built by the lanes that
owned the notes (L, S, T), merged in that order.

| Question | Ruling | Built | Witnesses |
|---|---|---|---|
| Note 7: a direct call `f(a, b)` against `f(p: Tuple<2>)` still regrouped | Retire it: a tuple parameter takes one tuple argument everywhere | The direct-call regroup is BL3002 naming the grouping to write; the one-level splice of a lone tuple argument over several tuple parameters at a direct call went with it. This is the state before 2026-08-08, when the regroup came in with Design C | tuples/314, 315; migrated tuples/008, 013, diagnostics/064 |
| Note 7: an infix `<&!>` / `<&>` chain was typed left-nested and destructured flat | The join is flat | A join is typed as the flat tuple of its legs (`IR.joinTupleType`); the reading that rested on the expression's shape is gone. A tuple the program writes around a join stays nested | tuples/316, 317, sibling-folds/014 |
| Note 4: a static struct whose constraints admit no cell | An error, and a new one: the constraint bounds a variable its type already bounds | BL3040 at the declaration; the BL4010 "domain is EMPTY" advisory is gone. A conjunct that only narrows a field stays legal | sql-reduce/069, index-types/266, 758; domains/022 |
| Note 3: a block-bound lambda reading a field of an unannotated parameter was judged by its uses | A block-bound lambda behaves exactly as one outside a block; refuse it for now | BL3024 for a block-bound named lambda that reads a field or tuple component of an unannotated parameter, as at top level | structs/067-069 |

## Left open

Each of these is a row of the gap ledger (`bench/notes/gap-register.md`, G533 and after).

- **Note 3, exclusions.** CLOSED 2026-12-24 (G538, G540): a generic declaration is instantiated at
  each use as a value. What stays one value is stated in formalism 4.3.
- **Note 8, lambda values and static callees.** CLOSED 2026-12-24 (G533): both keep the `EnumIdx` type.
- **Note 3, block against top level.** The owner's principle of 2026-12-20 is wider than field
  reads: six more differences between a block-bound lambda and the same lambda at top level are
  listed in G547 and are not ruled. Since 2026-12-24 all six pairs give the same answer; one other
  difference (a literal against the instance's width) is noted there. G546 (a block-bound lambda
  annotated with a type variable reaches BL6001) is one of them and is older than this work.
- **Note 7, direct calls.** CLOSED 2026-12-20: the regroup is retired (see above).
- **Note 7, join chains.** CLOSED 2026-12-20: a join is the flat tuple of its legs (see above). Not
  probed: an INFIX join one of whose legs has a bare tuple as its own type (a tuple-seeded fold);
  by the rule its components are spliced. The same leg in the `object_for(<&!>)` form stays one
  component.
- **Note 4, derived emptiness.** CLOSED 2026-12-20 (G537, owner ruling of that day): a static struct
  whose constraints admit no cell is BL3040, a new error code, at its declaration; the BL4010
  "domain is EMPTY" advisory is gone. One conjunct over one field that contradicts the field's
  declared bounds is named with the field and its range; a narrowing conjunct stays legal. Witnesses
  sql-reduce/069, index-types/266, 758 (refused) and domains/022 (narrowing accepted).
- **Note 4, cost.** A guarded unseeded fold skips two fast C++ fold forms and is declined by the
  LLVM lane; five tests lost their LLVM coverage (memfree/064, 067; private-memo/150, 157, 161).
- **Found by lane S, older than this work:** shape specialization bakes a run-time-shaped argument
  at the static extent of another argument sharing its `T^1`, and reads past its end.

## The questions, in one place

All ten were answered on 2026-12-19; each note quotes its ruling. The questions below are kept as
they were put. Note 7 is fully ruled: `Tuple<N>` is a partial type and stays, a
pattern matches the top-level width with nested patterns for depth, the splice stays and the regroup
goes.

- **Note 1.** May `range<SymIdx>` and `range<AntisymIdx>` hand the kernel canonical indices, with 14 corpus
  programs migrated in the same change?
- **Note 2.** Does `let b = a` copy the cells of every stored array, ragged and dependent-index ones included?
- **Note 3.** Should "lambdas and functions behave identically aside from naming" also govern typing?
- **Note 4.** Should an unseeded fold over no cells be refused in both spellings, or should the builtin sum and
  product of nothing be zero and one in both?
- **Note 5.** Should an explicit `^0` on a type variable require rank 0?
- **Note 6.** (Only if the diagnostic is not enough) should the integer literal default become Int64?
- **Note 8.** Should a call whose result silently stops being an `EnumIdx` value draw an advisory?
- **Note 9.** Confirm that `reynolds` keeps its explicit packing licence?

Notes 7 and 10 ask nothing.

## Found on the way

These are not design findings; they came up while probing. All four are fixed in the build.

- **A negated literal key in an `EnumIdx` array literal** (`EnumIdx<[-1, 0, 1]>`, cells `[-1, 1, 0]`)
  passed `blade check` and failed at run time with BL8006. FIXED with note 8.
- **`Tuple<2>` given two arrays** was BL9002 in the C++ lane. FIXED with note 7.
- **A REPL echo of a call result raised BL9001** ("stored-alias identity disagreement"). FIXED: a
  compiler defect, not a REPL one (symmetry/290).
- **Stale sentences in the formalism:** 2.7 (compound stores), 2.8 (a nested value through
  `Tuple<N>`), 5.3 (the `reynolds/022`-`023` pair). All three REWRITTEN with their notes.

## What was and was not verified

Run on the build in the main checkout of 2026-12-19 (branch `codex/index-domain-induction`, within
two commits of master; none of the rules here differ): every witness quoted in a note, in the lane
the note names. Notes 2 and 7 were run in the interpreter, the C++ lane and with `BLADE_LLVM=1`.

Not run at the time: any change proposed here; Codex's corpus counts (static searches); its
compiler-site lists beyond a grep for the three producer comments of note 1 and the two `reynolds`
files of note 9.

For the build of 2026-12-20: each lane ran its witnesses, the corpus directories it touched in
`test`, `test interp` and `test llvm`, the docs pages it edited, and smoke; every lane swept
`blade check` over the corpus and the examples against the base and accounted for each change of
verdict. Codex read the merged diff once and its six findings were reproduced and fixed.

The full batch then ran three times, each on a frozen binary in trees nobody edited:

- **Run 1** (the ten rulings): suite `--omp` 12633 passed, 22 failed; interp 5946 / 1; llvm 1994 /
  4; opt-diff 4476 / 0; docs 159 / 0. One failure was a real regression (the interpreter's copy of
  a ragged array copied the offset table a grouping is recognised by; sql-group-by/052), one was
  inherited from master (two emitter names of the band-threads commit were unregistered), and the
  rest were harness tests, written as F# strings, that still used a refused spelling.
- **Run 2** (those fixed): suite 12646 / 0, 4 skipped; interp 5947 / 0; llvm 1998 / 0; the
  whole-corpus LLVM differential 2703 / 1, the one failure being G342, which master has; docs
  159 / 0.
- **Run 3** (the four rulings of 2026-12-20 merged): suite 12650 / 5; interp 5952 / 4; llvm 1997 /
  0; whole-corpus LLVM 2702 / 1 (G342); opt-diff 0 failed; docs 160 / 0. All five failures were
  tests, not the compiler: three BL3040 pins counted the `// TEST:` line, which the harness does
  not, and two tests (sibling-folds/014 and one optimizer plan case) still read a join as nested
  pairs. They were corrected, their directories and the optimizer block passed, and the suite and
  the interpreter differential were rerun on the final tip before it landed.

Before each full run the merged tip was compared with the base on emitted C++ (131 of 133 bench
and example programs identical; the two differences are the intended named-lambda specializations
of note 3) and on `blade check` time over the gate programs (0.6 % slower on the final tip,
against a 3 % limit).
