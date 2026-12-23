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
