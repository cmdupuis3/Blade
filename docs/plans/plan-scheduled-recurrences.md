# Plan: recurrences over index domains, in an order the compiler derives

> **Status: DESIGN 2026-12-17. Nothing built. P0 MEASURED 2026-12-18: the gate is passed
> (section 8.1).** Three witnesses below are checked by `blade test docs`; every other block is
> a sketch. Owner decisions D1 to D7 (section 9) are open. Origin: the myPi port
> (`bench/mypi/README.md`), where one recurrence had to be written three times, in three orders
> chosen by hand, to be fast.

## 1. The observation

The Rabinowitz-Wagon spigot is one recurrence over cells (pass `p`, position `i`). A cell reads
the cell above it, `(p - 1, i)`, and the cell to its right, `(p, i + 1)`. `bench/mypi` holds it
three times:

| Program | Order of the cells | 10,000 digits | 100,000 digits |
|---|---|---:|---:|
| `pi_serial` | as written: one chain per position | 1.07 s | |
| `pi_wave`, `pi_wave9` | anti-diagonals, each one a row | 0.31 s | 2.80 s |
| `pi_tiles` | anti-diagonals of tiles, tiles on threads | | 2.34 s on 1 thread, 0.51 s on 16 |

(Ryzen 7 5800HS, medians of 5, 2026-12-17. C: 1.09 s; 7.54 s and 0.59 s.)

The three programs compute the same cells from the same inputs. Only the order differs, and the
order was chosen by hand: `pi_wave` renames the cells to `t = p + (len - i)`, `pi_tiles` cuts the
grid into rectangles and passes their edges around. Both are index arithmetic of the kind the
style guide forbids ("iteration order, storage layout and parallelism are derived, never
hand-authored"). The hand work also leaks into the types. The cells a pass needs form a plain
triangle in `(p, i)`, since pass `p` needs 30 positions fewer than pass `p - 1`. After the
renaming the same cells are a slanted wedge, `31 * p <= t`. A `let rec` row has one fixed extent,
so `pi_wave9` computes the cells outside the wedge too, about half its work.

This plan removes the hand work: the program states the domain and the cell rule, and the
compiler derives the order, the parallel rows, the tiles and the storage.

## 2. What exists today (probed on `claude/mypi-round2`, 833e6b84)

A recurrence in two axes can be written already, by nesting, and runs in the written order:

```blade check
type P = Idx<5>
type Q = Idx<7>
let rec table: Array<Int64 like P, Q> =
    match table with
    | zero -> zero
    | prefix :: i -> prefix :: {
        let rec row: Array<Int64 like Q> =
            match row with
            | zero -> zero
            | zero :: s -> zero :: 1
            | done :: j -> done :: done(j - 1) + prefix(i - 1, j)
        row
    }
let corner = table(4, 6)
// EXPECT: corner = 210
```

`blade plan` rings the outer recursion (`rec-window v1`, 2 rows) and declines the inner one. The
inner chain is serial: this is `pi_serial`'s order.

A triangular domain is an index type already, and its natural form enumerates in closed form:

```blade check
let static passes = 6
let static len = 30
static struct Cells { p: Int32<min=0, max=passes-1>, k: Int32<min=0, max=len-1> } where k >= 5 * p
let natural = reduce(method_for(range<Cells>) <@> lambda(p, k) -> 1, (+))
// EXPECT: natural = 105
```

(`domain-enum v1`: `p in [0, 5], k in [max(0, 5 * p), 29]`, a streamed fold.) The same 105 cells
in the hand-skewed coordinates, `{ t, p } where 6 * p <= t && t - p <= len - 1`, are NOT closed
form: the level's own field has coefficient 6, the domain is tabled (BL4010) and a fold over it
is refused (BL7004). So the skewed spelling is worse than the natural one even before any
recursion is involved.

A recursion over such a domain is refused:

```blade rejects
let static n = 6
static struct Tri { t: Int32<min=0, max=n-1>, k: Int32<min=0, max=n-1> } where k <= t
let rec tri: Array<Float64 like Tri> =
    match tri with
    | zero -> zero
    | prefix :: t -> prefix :: 1.0
// ERROR: BL3030
```

Pieces this plan would reuse, all on master:

| Piece | Where | What it gives |
|---|---|---|
| lag classification of prefix reads | `TypeCheckSupport.recArrayMaxLag`, `recArrayWindowVerdict` | which reads are constant lags |
| ring storage, snapshots of fixed rows, columns kept beside folds | rules `rec-window`, `rec-fold-ring` (G517) | storage that follows the reads |
| a step that writes its row; a threaded step | rules `row-dest v1` (G520), `BLADE_REC_STEP_OMP` | a row of independent cells as one loop |
| closed-form nests for linear domains | `StructIdxFence.domainPlanOf`, `CodeGenLoopNest.genDomainLoopHeader` | exact loop bounds, Fourier-Motzkin projected |
| chunked axes | `Chunked<I, K>`, `segments` (structural/07) | a partition of an axis the types know |
| the unique solution of a `let rec` | `proofs/BladeInduction.v` (`letrec_unique`) | the reason any legal order is correct; nested recursions are not modelled yet |

## 3. The model

A recurrence is three things.

- **A domain** `D`: the index type of the array's leading `k` axes, the RECURSION AXES. A
  rectangle (`P, Q`), or a `static struct` with linear conjuncts (a triangle, a band). The
  remaining axes are the slice, as today.
- **A cell rule**: the inductive arm, which now binds one ordinal per recursion axis and yields
  the slice at that cell.
- **Its reads**: each `prefix(e1, .., ek, ..)`. On each recursion axis the argument is either
  `ordinal - c` with `c` a compile-time integer (a LAG, any sign) or anything else (a FREE
  argument: a gather, a whole row).

Today's `let rec` is the case `k = 1`: one recursion axis, the inner axes in the slice.

**Productivity rule** (syntactic, the generalization of "the recursive occurrence sits at a
strictly smaller extent"): reading a read's arguments in axis order, the first non-zero lag is
positive and comes before any free argument. Such a read names a cell that is EARLIER in the
lexicographic order of the axes. That order is well-founded on a finite domain, so the
definition has exactly one solution, and the lexicographic sweep is always a legal way to build
it. It is the order the interpreter uses and the order every lane falls back to.

**Meaning.** The binding is the unique array on `D` that satisfies the cell rule, with `prefix`
read as that array and every read outside `D` reading zero (decision D2). Nothing in the meaning
names an order.

**Legal orders.** Write each read as its lag vector `d` over the non-free axes. An integer vector
`tau`, zero on every axis that some read leaves free, is a SCHEDULE when `tau . d >= 1` for every
read. The cells with `tau . x = s` form FRONT `s`. No cell of a front reads another cell of it,
so a front is a map: it vectorizes, and it threads under a licence. This is Lamport's hyperplane
method for the uniform recurrence equations of Karp, Miller and Winograd. For the spigot the
lags are `(1, 0)` and `(0, 1)`, the only small schedule is `tau = (1, 1)`, and the fronts are
the anti-diagonals. For today's `let rec` the schedule is the leading axis and the fronts are
the rows.

**Reordering is exact.** Every cell is the same expression of the same inputs in every legal
order. No value changes, so no licence is needed for the order (threads still need `where omp`,
D6), and `test opt-diff` can compare bytes under the reproducible build.

## 4. Surface (decision D1)

Proposed: the inductive arm destructures the ordinal into the recursion axes. For a
`static struct` domain these are its fields, positionally, as a `range<R>` kernel takes them.

```blade sketch
// positions counted from the right, k = len - i, so that both reads point backwards
static struct Cells { p: Int32<min=0, max=passes-1>, k: Int32<min=0, max=len-1> } where k >= 30 * p
type Part = Idx<2>                      // a cell keeps its remainder and hands on its carry

let rec spigot: Array<Float64 like Cells, Part> =
    match spigot with
    | zero -> zero
    | prefix :: (p, k) -> prefix :: {
        let i = Float64(len - k)                                 // the position; 1 is leftmost
        let kept = if p > 0 then prefix(p - 1, k, 0) else 2.0    // the remainder of the pass above
        let x = base * kept + prefix(p, k - 1, 1) * i            // the carry from the right: zero outside Cells
        let carry = floor(x / (2.0 * i - 1.0))
        [x - carry * (2.0 * i - 1.0), carry]
    }
let head = method_for(range<Pass>) <@> lambda(p) -> spigot(p, len - 1, 1) |> compute
```

(Position 1's special case is left out.) This one definition would stand for `pi_serial`,
`pi_wave9` and `pi_tiles`. What the hand versions spell out falls out of it:

- **The truncation.** A pass that starts at `k = 30 * p` reads its right neighbour outside
  `Cells`, which is zero: "no carry enters". No `if` guards it and no cell outside is computed.
- **The slant.** The fronts are `t = p + k`, so front `t` holds `p <= t / 31`. The program never
  writes it.
- **One division a cell.** The cell is a two-cell slice, as in `pi_serial` today.
- **The output.** `spigot(p, len - 1, 1)` for every `p` is an EDGE of the domain (one recursion
  axis fixed). Only the edge is stored (section 5).

Because the slice is a cell or a small fixed row, **no row of varying length reaches the type
system**. That was the cost of the first proposal (a `let rec` whose rows follow a slanted
domain); it is deferred as D7.

The alternative surface is none at all: recognise the nested form of section 2. It stays valid
and keeps the written order. Converging the two spellings to one emission is P6.

## 5. What the compiler derives

One optimizer plan in the usual template: rule `rec-front v1`, gate `BLADE_REC_FRONT` in
`optimizerGates`, an `admission { }` that records its first failed condition, a `blade plan`
record either way, corpus witnesses, `opt-diff`.

1. **The schedule.** Search `tau` in `{-1, 0, 1}^k`, zero on free axes, `tau . d >= 1` for every
   read. Take the one with the fewest fronts over the domain's bounding box, ties by a fixed
   order (D4). None found: decline, keep the lexicographic sweep. For `k = 1` this reproduces
   today's behaviour.
2. **The front as a loop.** Drop one axis whose `tau` component is `+-1`. A front is then indexed
   by the other axes, and every read is a constant shift into an earlier front: unit-stride
   loads, the shape `row-dest` and the threaded step already handle for rows.
3. **The front's bounds.** The domain's conjuncts are rewritten in `(s, remaining axes)` and
   projected. This needs a bound with a floor or ceiling division (`p <= t / 31`), which
   `domainPlanOf` declines today (section 2). Lifting that is useful on its own: it closes the
   BL4010 class "a level's bound must have coefficient +-1 on its own field" for every declared
   domain. It is P1.
4. **Storage, from the consumers.** A whole use stores the array in its natural layout; fronts
   are only the order of the writes. Otherwise a ring of `max(tau . d) + 1` fronts, plus a
   capture of each edge or fixed cell a later statement reads, taken when it is written (the
   snapshot and kept-column mechanisms of `rec-window` and G517). Folds over the array ride the
   sweep as `rec-fold-ring` does.
5. **Tiles.** When every lag is non-negative on every axis, rectangular tiles are legal and the
   grid of tiles is the same recurrence one level up, with lags in `{0, 1}^k` (Wolf and Lam's
   fully permutable nests). So the plan applies to itself: fronts of tiles, tiles of one front
   in parallel, fronts of cells inside a tile. A tile's inputs are the faces of its neighbours,
   `max lag` deep: what `pi_tiles` passes around by hand as `Port`.
6. **Threads** over the tiles of a front, under `where omp` on the inductive arm (D6), subject to
   the existing length cutoff.

## 6. Out-of-core arrays

`let rec` was built so that a trajectory too large for memory is produced slab by slab along
its leading axis. Front order would break that: one anti-diagonal touches every slab. Tiles
restore it. A tile is a rectangle in the natural coordinates, so when a recursion axis is
`Chunked<I, K>` the tile along it is the chunk. A chunk is then computed whole and written
once, and chunks of one tile-front are independent. With no chunked axis and a whole-array
consumer, the tile size is a machine parameter, a decision of the kind
`plan-fastest-way-principles.md` calls parametric (that plan is itself unbuilt).

This section is the least checked part of the plan. Nothing here has been tried against the
segmented-domain code or the Zarr write path, and the write terminal for recursions (P4 of
`plan-rec-array-windowing.md`) is itself unbuilt.

## 7. Non-goals and refusals

- **No general polyhedral scheduling.** Lags are compile-time constants. A read such as
  `prefix(p / 2, k)` is a free argument, never an affine dependence to analyse.
- **No systems of arrays.** Two arrays defined in terms of each other stay refused; quantities
  that travel together are one cell with a small slice, as above.
- **No effects.** A step over more than one recursion axis has no written order for a write to
  keep, so a step that writes captured storage is refused (D3).
- **No `while` guard** on a multi-axis arm in v1, and no differentiation through one: both
  decline with a named reason.
- **No change to `k = 1`.** Row-valued steps stay, and stay the right spelling when a row needs
  an intermediate that all its cells share.

## 8. Phases

Each phase ends with its witnesses and one test block. The full suites run once at the end of a
phase that changes emission.

| Phase | Work | Gate to go on |
|---|---|---|
| P0 | **Measure, no compiler work.** Write three more recurrences twice in today's Blade, in written order and hand-skewed: edit distance (lags `(1,0)`, `(0,1)`, `(1,1)`), a binomial tree (a triangle), a Gauss-Seidel sweep (its schedule is `(2, 1, 1)`, which tests whether the search range of section 5 is too small). Record the gain, and where fronts lose (short fronts, a long narrow domain). | at least two of the three gain 2x on one thread; otherwise stop and record the verdict here |
| P1 | Division bounds in closed-form domain nests (section 5, item 3), in all three lanes. Independent of recursion. | the skewed domain of section 2 streams; `domains/` witnesses; `opt-diff` |
| P2 | The surface and its meaning: the multi-axis arm, the productivity rule, zero outside the domain, for rectangles and linear `static struct` domains. Lexicographic sweep in the interpreter and both compiled lanes; natural storage. | the values of `pi_serial`; `test interp`, `test llvm`; formalism 7.5 updated |
| P3 | `rec-front v1`: schedule, front loop, ring of fronts, edge captures. | the section 4 program within 10% of `pi_wave9`'s hand-skewed time, and faster than it once the triangle is declared |
| P4 | Tiles and threads. | within 10% of `pi_tiles` at 1, 4, 8 and 16 threads |
| P5 | Chunked axes and the out-of-core terminal (section 6). | a trajectory larger than memory, written chunk by chunk, peak memory bounded by a tile-front |
| P6 | The nested form of section 2 takes the same plan; a SAME-EMIT pin for the two spellings. | byte-identical emission |
| P7 | Proofs: `letrec_unique` over a well-founded order on a finite domain; every legal schedule builds that solution; work is one question a cell. | `coqc` and `coqchk` clean, no axioms; `docs/proofs.md` rows |

P1 and P0 are worth doing even if the rest is not. P2 without P3 gains no speed: it is the
language change, and should not land alone.

### 8.1 P0, measured (2026-12-18)

**The gate is passed: all three recurrences gain 2x or more on one thread in the derived order.
Written by hand in today's Blade, the same order is not worth having.** The programs and the
harness are in `bench/recurrences/` (`python bench.py`).

Each recurrence was measured four ways. "C, fronts with exact bounds" is a hand-written stand-in
for the loop nest `rec-front` would emit: the cells of the domain and no others, a ring of
fronts, the two edge cells peeled. It is not compiler output. Ryzen 7 5800HS, one thread, wall
time of the whole process in seconds, median of 5 interleaved runs, every result checked against
the others of its row.

| Recurrence and size | C, written order | Blade, written order | Blade, fronts by hand | C, fronts with exact bounds | Gain of the last over the first |
|---|---:|---:|---:|---:|---:|
| edit distance, 20,000 x 20,100 | 0.530 | 0.617 | 1.315 | 0.080 | 6.6x |
| edit distance, 1,000 x 200,000 | 0.266 | 0.321 | 0.323 | 0.036 | 7.3x |
| edit distance, 30 x 4,000,000 | 0.171 | 0.297 | 0.699 | 0.045 | 3.8x |
| Gauss-Seidel, 50 sweeps of 3,000 x 3,000 | 1.829 | 4.008 | 1.868 | 0.184 | 9.9x |
| Gauss-Seidel, 500 sweeps of 600 x 600 | 0.717 | 1.223 | 2.232 | 0.089 | 8.0x |

The binomial tree (30,000 steps) is a different question, since its written order is already
the front order (both reads are one level back). There the measure is the domain:

| | Seconds |
|---|---:|
| C, rows over the rectangle | 0.242 |
| Blade, rows over the rectangle (`tree_rows`) | 0.245 |
| Blade, cell by cell (`tree_cells`, the nested form of section 2) | 1.490 |
| C, rows over the triangle | 0.121 |

What the numbers say:

1. **The prize is not narrow.** Edit distance and Gauss-Seidel gain 4x to 10x from the front
   order with exact bounds; the tree gains 2.0x from the triangle alone, as section 1 predicted
   for the spigot.
2. **The search range must reach 2.** Gauss-Seidel's schedule is `(2, 1, 1)`, and with it all
   four reads land on the front before. Its fronts are stored over `(s, i)`, two of them: 2 MB
   where the written order streams a 69 MB grid. Part of its 10x is that, not vectors.
3. **Where fronts lose (D5).** In C, at 120 million cells: fronts of 2 cells 1.2x, of 4 cells
   0.9x, of 8 cells 1.5x, of 16 cells 2.2x, of 30 cells 3.8x. The cutoff is about two vectors
   wide, far shorter than the omp cutoff.
4. **By hand, the order costs more than it gains.** Against Blade's own written order the
   hand-fronted programs run at 0.47x, 1.0x and 0.42x on edit distance and at 2.1x and 0.55x on
   Gauss-Seidel. Four causes, each of which the derived form does not have:
   - *The wedge.* A row has one shape, so a front computes every position: 2x the cells for the
     square edit distance, 2.1x and 6.7x for the two Gauss-Seidel sizes.
   - *An input read along the front.* `b(t - i)` runs backwards from a moving start. No guard
     proves it, so the letters travel as a second row of the recurrence, one more pass a step.
   - *Copies.* A step that returns two rows is copied twice (`row-dest` declines it).
   - *A fragile vector loop.* g++ kept the kernel scalar until the cells were Float64 (the fast
     row path covers Float64 kernels only), until no arithmetic stood inside one arm of a select
     (under trapping math a value computed for one arm only is not speculated), and until a
     guard's bound was a literal (a `let static` reaches the kernel as a run-time capture).
5. **The written order has headroom too.** Blade's nested recurrence runs at 0.58x to 0.86x of C on edit
   distance, at 0.46x to 0.59x on Gauss-Seidel, and the tree written cell by cell is 6x slower
   than its rows. The inner row is zero-filled, then copied twice before its store. That is the
   lane P2 falls back to, so P2 inherits it.

Found on the way: a leak of one whole grid a sweep in the written-order Gauss-Seidel program
(a returned recursion whose step is a recursion; ledger G523, fixed); `rec-fold-ring` declines a
rank-3 trajectory, so the hand-fronted Gauss-Seidel sums its answer inside the recurrence; and a
`halo` traversal covers the interior only, so it cannot supply the zero edge a front needs.

## 9. Decisions for the owner

| | Question | Recommendation |
|---|---|---|
| D1 | Surface: a multi-axis ordinal `prefix :: (p, k)`, or only the nested form? | the ordinal: one admission rule, one error message, no pattern recognition across a function call. The nested form converges later (P6) |
| D2 | A prefix read outside the domain: zero, or the checked subscript (BL8006) a sparse-shaped array gives today? | zero. It is the implicit zero history extended to every recursion axis, and it is what makes a truncated domain need no guards. The cost: a lag that runs off an edge by mistake is silent |
| D3 | A multi-axis step that writes captured storage | refused (BL4005), as in an `omp` body |
| D4 | Several legal schedules | fewest fronts, fixed tie-break, named in `blade plan`; no user control |
| D5 | Where the front order loses (short fronts) | a length rule; below it, the lexicographic sweep. P0 puts the cutoff near 8 to 16 cells a front (section 8.1, item 3), far below the omp cutoff |
| D6 | Threads | only under `where omp` on the arm; vectorizing a front needs no licence |
| D7 | `k = 1` over a non-rectangular domain: rows whose length follows the domain (the first proposal) | defer. It needs slice types of varying extent through function parameters, and the cell form covers the case that raised it |

## 10. Risks

- **The prize may be narrow.** P0 answered this for three more recurrences (section 8.1): 4x to
  10x for the two with a skewed order, 2x for the triangle. All four are small textbook
  kernels; none is a user's program.
- **Fronts are not always faster.** A front shorter than a vector, or a domain a few cells wide,
  makes the as-written chain the better order. D5 must be a measured rule, not a guess.
- **Three lanes.** The LLVM lane must not lose to the C++ lane; a phase that lands in C++ only
  records a gap row and is not turned on by default.
- **Contraction.** A cell compiled in a vector loop and in a scalar one may contract differently
  under the default floating-point policy, as any map may. Byte equality is claimed for the
  reproducible build only.
- **Section 6 is unchecked** (said there).

## References

- R. M. Karp, R. E. Miller, S. Winograd, "The organization of computations for uniform
  recurrence equations", J. ACM 14 (1967).
- L. Lamport, "The parallel execution of DO loops", Comm. ACM 17 (1974).
- M. E. Wolf, M. S. Lam, "A loop transformation theory and an algorithm to maximize
  parallelism", IEEE TPDS 2 (1991).
- `bench/mypi/README.md` (the measurements), `plan-rec-array-windowing.md` (storage),
  `structural/06-enumerable-domains.md` (domains), `structural/07-segmented-domains.md` (chunks),
  `plan-fastest-way-principles.md` (derived, parametric and licensed decisions).
