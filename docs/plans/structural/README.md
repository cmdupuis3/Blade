# The structural plans

Status: CLOSED as plans 2026-12-22. Seven design documents, numbered 01 to 07, were written on
2026-09-05 and 2026-09-06 and built that autumn. What they built is described in
`docs/features/`; what they left is listed below. The files are removed.

Source comments, test headers and generated C++ cite them by number ("structural/06 §2.4"). This page
is what those numbers mean now. The full texts, with the alternatives weighed, the probes and the
file lists, are in git: `git show 2a5d2f36:docs/plans/structural/<file>`.

| No. | Subject | Now | File in git |
|---|---|---|---|
| 01 | Reverse-mode AD of recurrences in linear time | [Recurrences](../../features/automatic-differentiation.md#recurrences) | `01-linear-reverse-ad.md` |
| 02 | One description of a stencil's reads, used forwards and in reverse | [Stencils](../../features/automatic-differentiation.md#stencils) | `02-access-descriptions.md` |
| 03 | Reductions that never store the pair array | [Normalized pairwise sums](../../features/streaming-reductions.md#normalized-pairwise-sums), [the rewrite](../../features/streaming-reductions.md#the-fold-the-compiler-rewrites) | `03-streaming-reductions.md` |
| 04 | Reusing output tiles across Icechunk snapshots | [Tile reuse](../../features/chunked-data.md#tile-reuse-across-snapshots) | `04-revision-reuse.md` |
| 05 | Applying a Gram matrix without forming it | [Applying a Gram matrix](../../features/streaming-reductions.md#applying-a-gram-matrix) | `05-structured-operators.md` |
| 06 | Constrained index domains | [domains.md](../../features/domains.md) | `06-enumerable-domains.md` |
| 07 | Chunks and files as groupings of an axis | [Segments](../../features/chunked-data.md#segments), [sql.md §7c](../../features/sql.md#7c-segmentsa-filesa-ungroup--structural-groupings-of-a-segmented-axis) | `07-segmented-domains.md` |

## The sections cited from the source

| Citation | What it says |
|---|---|
| 01 §2.1, §2.3; milestones A, B | The reverse rule: `c(t-1) = g(t-1) + c(t) * ds(t)/ds(t-1)`, run from the last step down. A is the additive step, where the factor is 1; B is any first-order step, where it is read off the stored trajectory |
| 02 §1.5 | The defect that a window read outside the declared offsets compiled and read past the array; now BL4019 |
| 02 §2.1, §3.1 | The access record (`HaloAccess`) and the one matcher for window reads (`src/IRAccess.fs`) |
| 02 §3.2, §3.3 | Its users: the extent guards and the rolling buffer; the reverse rule as a scatter (route S) or a gather (route G), equal bit for bit |
| 03 §1.3, piece D | The partial fold over an unnamed outer product, and its rewrite to one fold per row |
| 03 §2.1, §2.2 | The two-pass row (maximum, then join) and the one-pass row with a tuple as its state |
| 03 D1, D2 | Two defects, both fixed: the type of a tuple projection in a row kernel; a join leg that recomputed the map it shares |
| 04 §2.1, §2.2 | What a tile's key contains; what "pure" must mean for a tile: repeatable, reading only its own region, stored after it completes |
| 04 §3.1, §3.4, §3.5 | The store; the read in two phases (what the computation needs, then what is still observed); why printing an input hides the saving |
| 05 §3.2, step 1 | The `gram_apply` node, its BLAS route and its derivative rules |
| 05 step 2 | An operator as a value: open |
| 05 D7 | `blade plan` reports a Gram matrix that is formed only to be applied, and does not rewrite it |
| 06 §2.4 | When a constrained domain may be stored by symmetry: only if its condition is unchanged by the group. Open |
| 06 §3.1, §3.3 | Recognizing linear conditions and projecting them to loop bounds; offsets over a constrained domain |
| 07 §2.1, §2.2 | A segmentation is a partition of an axis into runs, and a grouping that needs no permutation table |
| 07 §2.3 | A run remembers its place in the axis, so a stencil can read the neighbouring cells it needs |
| 07 §2.7 | Files, then chunks inside each file, as two levels on one axis. The nested shape is open |
| 07 §3.1 to §3.4 | The type, the grouping, `ungroup`, and reading one segment at a time |
| 07 §4.1b, D8, D10 | The tile grouping of a two-dimensional array, in slot order only |
| 07 D2 | `segments(A)` can be evaluated at compile time |
| 07 D6 | A fold over a chunked axis is never reassociated |

## What is open

Each feature page ends with its own list. The items large enough to need a plan of their own:

| Item | From | Waits on |
|---|---|---|
| Recurrences with deeper lags in reverse mode | 01 milestone C | `if` in the reverse subset, or separate first steps |
| Stencils over a streamed array, on the shared access record | 02 P1c | partly met: 07 streams a rank-1 stencil over a chunked axis |
| Reverse rules through symmetric storage in a stencil | 02 §2.5 | a differentiation convention for complex numbers |
| Per-particle symmetric pair sums | 03 §3.4 | [plan-compact-sym-folds](../plan-compact-sym-folds.md) §5.6 |
| Tiles on more than the leading axis; stencils in the tile cache | 04 | nothing |
| Operators as values; separable operators | 05 step 2 | a design for what forces the matrix. `m.lu` is the first operator value ([plan-fortran-killer-2](../plan-fortran-killer-2.md) §6.2) |
| Symmetric storage over a constrained domain | 06 §2.4 | the invariance check, designed there |
| Congruences in closed form | 06 class A3 | nothing |
| Streaming of rank 3 and above, rank-2 stencils, NetCDF and Icechunk; the nested file and chunk shape; two-dimensional mosaics of stores | 07 | nothing |

## The two overview pages

`plan-structural-performance-opportunities.md` (the survey that proposed items 1 to 6) and
`plan-structural-synthesis.md` (the order of work and the decisions put to the owner) are removed with
the plans; both are in git at `2a5d2f36:docs/plans/`. Every decision they listed was taken, except the
spelling of an operator value (05 D5), and the feature pages describe the result.

The survey named the closest published work, which any claim of novelty has to start from:

- reverse rules for scans: [Futhark](https://arxiv.org/abs/2310.03568);
- parallelism-preserving AD: [Dex](https://arxiv.org/abs/2104.05372);
- symmetry-aware sparse code: [SySTeC](https://arxiv.org/abs/2406.09266);
- tiled attention: [FlashAttention](https://arxiv.org/abs/2205.14135) and its compiled variants,
  [Flashlight](https://arxiv.org/abs/2511.02043);
- incremental computation:
  [differential dataflow](https://www.frankmcsherry.org/differential/dataflow/2015/04/07/differential.html);
- planning of tensor programs: [Galley](https://arxiv.org/abs/2408.14706).

What it proposed as Blade's own is that one index declaration determines the storage, the reverse
pass and the data dependencies together. That is shown so far for stencils (02), and not for compact
storage.
