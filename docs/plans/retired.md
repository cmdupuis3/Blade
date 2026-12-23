# Retired plans

Plans whose work is finished are replaced by a short page in `docs/features/`, and the plan file is
removed. Source comments, test headers and `bench/notes` still cite the plans by file name and
section. This page says what each citation means now. The full texts are in git:
`git show 2a5d2f36:docs/plans/<file>`.

The seven structural plans, 01 to 07, have [their own page](structural/README.md).

| Plan | Now | What is open |
|---|---|---|
| `plan-forward-mode-ad.md` | [automatic-differentiation.md](../features/automatic-differentiation.md) | `match` in differentiated code |
| `plan-ad-combinators.md` | the same page | joins, `>>=`; `compound` and `<\|:>` in reverse |
| `plan-match-statements.md` | [match.md](../features/match.md); the `while` guard in [recursive-array-storage.md](../features/recursive-array-storage.md) | function clauses, `converged_at`, several patterns per arm |
| `plan-rec-array-windowing.md`, `plan-rec-array-windowing-p2.md` | [recursive-array-storage.md](../features/recursive-array-storage.md) | elementwise results during the sweep, writing rows to a file |
| `plan-toolchain-packaging.md` | [toolchain.md](../features/toolchain.md) | setup presets, a Linux check that runs programs |
| `plan-group-rowmap-ungroup.md` | [sql.md §7c](../features/sql.md#7c-segmentsa-filesa-ungroup--structural-groupings-of-a-segmented-axis) | `ungroup` of a key grouping, a scatter (section 5.4, gap G138); more kernel shapes (G137, G139) |

## The sections cited

### `plan-ad-combinators.md`

| Section | What it says |
|---|---|
| 2.5.3 | The reverse rule for a map over several arrays |
| 2.12 | The reverse of `compound` is the scatter `cot <\|:> zeros`. Blade can spell it; reverse mode has no rule for it |
| 2.13 | Why `<\|>` is refused for good: its result jumps where the left side reaches zero |
| 2.17a, 2.17c | A group cannot be passed around as a value, so the reverse of `group_by` works on rows through `group_bucket`; and the rewrite that does this for sums, means and counts |
| 2.19a | Kernels over whole rows, and calls inside kernels: the two steps that differentiating pack kernels needed first |
| 4, C6 | "Do not build a general reverse pass through combinators." Later relaxed to allow eager maps, expanded into loops |
| 6 | The test every rule must pass: the same derivative computed two ways, with a difference of zero |

### `plan-match-statements.md`

| Section | What it says |
|---|---|
| 3 | The `while` guard: budget, repeated last row, BL8010 |
| 4, P2, P3 | Folding one axis off an array of declared rank `T^k` (built); recursion on rank (open) |
| 5, R1 | Behaviour that depends on types belongs in function clauses, not in `match` arms. Until they exist, two functions with one name are BL2009 |
| 5, R7 and design B | `while` and the hand-written freeze are two contracts: one aborts without convergence, the other does not |
| 5, R9 | A `match` on `arity` or `rank` cannot have a guard (BL3021) |

### `plan-rec-array-windowing.md`

| Section | What it says |
|---|---|
| 3 to 5, P1 | Which arrays get a ring, how the ring and the kept rows are laid out, and how the later reads are rewritten |
| 7, P3 | The top-level form, which runs the loop again to print |
| 9, P2 | Folds advanced while the rows are produced |
| 9b, P4 | Writing each row to a store as it is produced. Open. For Zarr with leading chunks of c rows the memory needed is the larger of the ring and c rows |
