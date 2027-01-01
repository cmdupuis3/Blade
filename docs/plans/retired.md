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
| `plan-call-judgment.md` | [call-checking.md](../features/call-checking.md) | nothing |
| `plan-fp-default-fastest.md` | [fast-folds.md](../features/fast-folds.md) | vector forms for multi-axis and mixed folds, threads for joins |
| `plan-icechunk-provider.md` | [icechunk.md](../features/icechunk.md) | `read_window`, the blocked layout, writing |
| `plan-graphs-trees.md` | [trees.md](../features/trees.md); the design stays in [graphs-trees.md](../features/graphs-trees.md) | nested shapes, run-time paths, subtree values, graphs |
| `plan-equivariant-nn-notebooks.md` | [notebooks.md](../features/notebooks.md), [examples/README.md](../../examples/README.md) | saved chart output; the rows of the gap list still open |
| `plan-llvm-backend.md`, `plan-llvm-runtime-shapes.md` | [llvm-backend.md](../features/llvm-backend.md) | threads, padded rows, compiling at run time |
| `plan-compact-sym-folds.md` | [symmetric-arrays.md](../features/symmetric-arrays.md) | folds over some of the axes, a name for the stored-cell fold |
| `plan-simplex-blocked-compute.md` | [symmetric-arrays.md](../features/symmetric-arrays.md) | an array stored block by block; dropping the row pointers |
| `plan-unroll-and-jam.md` | [linear-algebra.md](../features/linear-algebra.md) | the same treatment for `prodsum` and `reduce` inside any map |
| `plan-fortran-killer-2.md` | [intermediate-arrays.md](../features/intermediate-arrays.md), [linear-algebra.md](../features/linear-algebra.md), [random-numbers.md](../features/random-numbers.md), [input-records.md](../features/input-records.md) | in [plan-fortran-killer.md](plan-fortran-killer.md), which is shortened to its open part |
| `plan-test-tiers.md` | [testing.md](../testing.md) | merged test programs |
| `plan-subset-split.md` | [subset-split.md](../features/subset-split.md) | the subscript spelling `v(1..3)`, bounds computed at run time, `split` over an axis of unknown length |
| `plan-paper-1-comoment.md` (text: `git show 83e5e88e~2:docs/plans/plan-paper-1-comoment.md`) | the draft, [paper-1-comoment-draft.md](../research/paper-1-comoment-draft.md) | a re-run of the benchmarks at one commit ([plan-cloud-bench-campaign.md](plan-cloud-bench-campaign.md), 2.4) |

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

### `plan-call-judgment.md`

| Section | What it says |
|---|---|
| 2 | The order of the checks. Only a declared function's own type variables are copied for each call; a lambda's or a parameter's are not |
| 3 | Fixed lengths are compared after types are unified, never as part of it, because a length is not part of a type's identity |
| 9, F7 | Each operand of `f >> g` is checked at its own copy, so one composition does not fix a generic function's types |

### `plan-fp-default-fastest.md`

| Section | What it says |
|---|---|
| 2.1 | Which fast form each kind of fold takes |
| 4 | Byte-for-byte test runs use the reproducible build; the ordinary suite runs the fast one at 1e-9 |
| 6.2 | Folds over matrix rows keep the form that computes several rows at once: measured faster on large matrices, slower on small ones |

### `plan-icechunk-provider.md`

| Section | What it says |
|---|---|
| 2 | The file format: a 39-byte header, FlatBuffers compressed with zstd, chunk files stored raw |
| 3.1 | A checkout is rewritten to a load of `path@kind:name`, and the store's state is read once per compilation |
| 5.2 | When two checkouts share an axis: same name, length and coordinate records. Histories are not walked, because a store may prune them |
| 5.3 | The table of axes of one compilation. Each axis carries a tag, which is what arithmetic compares; packed arrays have one too |
| 6.1, 9 | What the reader refuses |
| 6.2 | Decided: FlatBuffers code generated from Icechunk's own schemas, and a zstd library in managed code |
| 7, 12 (P4) | Zarr and Icechunk share the code that assembles chunks. The blocked triangular layout and `read_window` sit outside it, so Icechunk refuses them |
| 8, 11 | What the provider offers; why a write is a commit; why the Rust library is not called |
| 13 | The notebook, and what the editor shows for a checkout |

### `plan-graphs-trees.md`

| Section | What it says |
|---|---|
| 5, P1, P2 | The path arithmetic, checked against listing every path; the type without storage |
| 6 | Why each refusal exists: a loop over a tree would hand its shape to an output that cannot keep it |
| 10 | Decided: a tree is one axis whose positions are whole paths, so its size is the number of leaves. A number of axes that depends on the path was rejected, because rank is a fixed number everywhere in the compiler |

### `plan-equivariant-nn-notebooks.md`

| Section | What it says |
|---|---|
| 3, 3b | The moment-descriptor notebook, removed after losing, and the one built where moments are the only signal |
| 4 | The format of a live chart's messages, frozen between this repository and the editor extension |
| 5.2 | Reverse mode expands an eager map into the loop it already differentiates, instead of having a rule for maps |
| 6 | The list of 71 gaps met while building, not kept up to date |

### `plan-llvm-backend.md`

| Section | What it says |
|---|---|
| 0.1 to 0.4 | What it covers, and the measurements of 2026-08-18 |
| 0.7 | An array made inside a kernel was never freed. Fixed: folds no longer store it, and functions and loop steps free what they allocate |
| 1, 2 | Most facts Blade proves are used by choosing which loops to write, and C++ can express those too |
| 2, T1.1 | A packed triangle's positions are not linear in the indices, which stops LLVM's vectorizer |
| 3, R6 | The strongest reason for the back end: skipping the C++ front end |
| 5 | The shape of the emitter: text, one clang step, stack slots for variables |
| 6 | Folds are reordered only with a licence, and tests of reordered folds use whole numbers |

### `plan-llvm-runtime-shapes.md`

| Section | What it says |
|---|---|
| 0, C1 | Reading ragged arrays never needed sizes at compile time. What is missing is something that builds one at run time; only `group_by` does |
| 3, D1 to D7 | One block and a table of row starts. The emitter allocates, the called code fills |

### `plan-compact-sym-folds.md`

| Section | What it says |
|---|---|
| 3.2 | The type checker counted a symmetric pair as one axis and the code generator as two. A fold's `axes` counts it as two |
| 4.1, 4.3 | `reduce` means the full array, mirrored cells included, so that it agrees with `decompact`. For [1, 2, 3] times itself that is 36, not the 25 of the stored cells |
| 4.4 | The fold over stored cells only should have its own name. `pool(A)` was the favourite |
| 5.6 | With a licence: one pass, one sum for each number of mirror images, combined by additions. Rows, not square blocks, are the unit of work |
| 5.7 | Without a licence: one pass that hands each stored cell to both of its rows, in the order the full array would |
| P6 | Folds over a symmetric part of a larger array are refused in the same way |

### `plan-simplex-blocked-compute.md`

| Section | What it says |
|---|---|
| 0 | Square blocks over the existing storage: 1.07 times slower for a map at n = 6007, also when the size divides evenly. They pay when every cell reads whole rows. The eighth measurement: packed storage has no power-of-two slowdown |
| 0a | Any rank works; the savings are 92% to 95% of the best possible in LLVM |
| 0b | C++ writing straight into the block of memory was 1.5 times faster at rank 4. Finding 2 was the change to the generator that followed |
| 0c | More than half of these small programs' time was the memory allocator |
| 0d | The gain of 0b came from not building row pointers, not from the way cells are addressed |
| 4a, 4b, 5 (S0, S1) | Two ways to use blocks, and two storage orders. S1, storing block by block, was never tried |
| 6 | Splitting work between processes needs blocks of equal size, so it keeps its own arithmetic |
| 7 | Combining block sums reorders a fold, so it needs a licence |
| 8.3 | The block size setting exists for measurements only |

### `plan-unroll-and-jam.md`

| Section | What it says |
|---|---|
| 1 | Computing up to four cells at once gave the same bits; eight did not, because the C++ compiler then fused multiply and add. The fix, turning that off, cannot be done inside a function body |
| 3 | The running sums must be separate variables. As an array they were three times slower |
| 4 | Grouped rows of different lengths must not be computed together: it would read past the short ones |
| 5, 7 | The comparison with the interpreter cannot see a change in the last two digits. The speedup depends on the row length: 2.8 at 257, 3.5 at 2003 |
| P1 | The other folds inside maps. 16 places in the whole corpus would have used it, so it was not built |

### `plan-fortran-killer-2.md`

| Section | What it says |
|---|---|
| 3 (P0) | One summary per function: reads, writes, output, may fail, unknown. Repeating a computation and moving it are different permissions |
| 4 | Gate 1: a file writer uses the array's own memory. Gate 2: a finished array's memory is used again |
| 5 | Random samples with addresses |
| 6.1 | A gradient has the unit of the loss divided by the unit of the parameter |
| 6.2, 6.3 | A factorization as a value; `jvp` and `vjp` for functions that return arrays. Solves are differentiated by more solves with the same factors |
| 7 | The input list, the run record, and the check of a file's shape before reading |
| Appendix A | A recursion whose test had a side effect was cut short and gave a wrong answer. Fixed 2026-09-05 |
| Appendix B | Poisson draws ignored a large mean. Fixed 2026-09-05 with a second method for means of 10 and above |

### `plan-fortran-killer.md`, before it was shortened

| Section | What it says |
|---|---|
| 1, arc 1 | Joining elementwise steps into one loop |
| 2, arc 2 | The `while` guard |
| 6, arc 6 | Derivatives through recurrences |
| 7, B1 to B18 | The bug list |

### `plan-paper-1-comoment.md`

| Section | What it says |
|---|---|
| 8.1 | The closest earlier work for each claim; the entries are in [blade_literature_survey.md](../blade_literature_survey.md) |
| 8.2 | What the SySTeC paper states about its own symmetric kernels |
| 10, E4 | A `comm` claim over whole rows was believed without a check (gap G343) |
| 12, D9 | `f(A, B, A)` is three separate operands: stored dense, axes in operand order, with the BL4010 advice. Only neighbours share a group (formalism 8.3) |

### `plan-test-tiers.md`

| Section | What it says |
|---|---|
| 3, D1 | Decided: a test counts as run if its program is run and checked, even when an unchanged program is not compiled again |
| 7, D3 | Decided: joined test programs, about 25 tests each, one module per test. A trial with 25 programs of `basic` worked without renaming anything |
| 8, D4 | How to check that `test integration` can be trusted: 10 double runs with equal results, each optimizer pass switched off once, 20 planted faults of which it must catch 90%. Done in December 2026, except 7 of the double runs; the results are in [testing.md](../testing.md) |
| D5 | Decided: the examples stay in their folder and run behind a flag |
| P0 to P6 | Timing report; reuse of executables; comparisons in parallel; splitting the hand-written blocks (open); `test integration` and the table of keys; the check above; headers compiled once |
