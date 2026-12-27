# Structural induction over index domains

> **Implementation branch, 2026-12-18.** Product indices and induction share
> the existing index machinery. Section 7 records the outstanding work.
> Section 8.1 predates the compiler changes; section 8.2 measures them.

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

## 2. The index type is the induction domain

A recursive array always grows along its **first index type**. It adds one value
of the remaining type at each step. A leading index can have more than one
component. This distinction already matters for constrained, symmetric and
compound slots (formalism 3.2).

| Declaration | Key introduced by the step | Value added |
|---|---|---|
| `Array<T like P, Q>` | `i : Nat<P>` | a row over Q |
| `Array<T like Grid>`, `type Grid = <P, Q>` | `(i, j)` | a scalar |
| `Array<T like Cells, Part>` | one valid `(p, k)` | a slice over Part |

An unrestricted product erases to consecutive dense axes. For example,
`type Plane = <X, Y>` followed by `type Volume = <Plane, Z>` gives
the three coordinates `(x, y, z)` in that order. In particular
`range<Grid>` binds the same arguments as `range<P, Q>`, and its result can
be passed to functions written over the two factors. A restricted product
uses the existing keyed index. `range<Cells>` takes one argument per field
and `a((p,k), part)` consumes one key and one trailing slot. A single range
containing a sparse slot and another slot remains refused.

```blade check
type Row = Idx<19>
type Col = Idx<21>
type Grid = <Row, Col>
let rec paths: Array<Int64 like Grid> =
    match paths with
    | zero -> zero
    | h :: (i, j) -> h :: {
        if i == 0 && j == 0 then 1
        else h(i - 1, j) + h(i, j - 1)
    }
let corner = paths(3, 4)
// EXPECT: corner = 35
```

The first component retains Row provenance and the second retains Col
provenance. The same factor used twice has the same tag in both places.
In a restricted product, a field `p: Nat<Pass>` inherits the box from Pass.
The constraint filters combinations of otherwise valid coordinates.
Explicit numeric boxes remain useful for translated and signed domains.

```blade check
type Pass = Idx<6>
type Position = Idx<30>
static struct Cells { p: Nat<Pass>, k: Nat<Position> } where k >= 5 * p
let natural = reduce(method_for(range<Cells>) <@> lambda(p, k) -> 1, (+))
// EXPECT: natural = 105
```

## 3. One prefix semantics

Let the canonical enumeration of D be x[0], ..., x[N-1]. Define `H[n](y)`
to be the value at y when y belongs to D and its rank in that enumeration
is less than n. Otherwise `H[n](y)` is zero. Step n produces the slice at
x[n] from x[n] and H[n]. The zero arm is the empty prefix. This is
ordinary induction on n. Existence follows by construction. For uniqueness,
two solutions agreeing on the first n keys give the step identical
histories and therefore agree on key n.

For products and linear constrained domains, rank comparison is lexicographic
comparison in factor order. The proof needs no runtime rank computation.
A nonuniform read such as `h(i / 2, j)` remains meaningful. A current key,
a future key or an absent key reads zero even if an alternative traversal
has physically written that address. The guard is local to **history**.
An absent key of the finished array retains the normal checked lookup.
The trailing slice keeps its own subscript judgment.

The initial product form requires a nonempty static domain and repeatable
steps with full-key scalar history reads. Dense products may carry fixed
plain slice axes. The keyed implementation supports one trailing plain
axis. A condition on the key supplies a seed region. Guarded termination
and differentiation of product induction require separate semantics.
An arbitrary key table, a symmetry quotient, or a mask needs its own
membership and enumeration proof before it can use this lowering.

## 4. The motivating program

```blade sketch
type Pass = Idx<passes>
type Position = Idx<len>
type Part = Idx<2>
static struct Cells { p: Nat<Pass>, k: Nat<Position> } where k >= 30 * p

function firstDigits(base: Float64) -> Array<Float64 like Pass> = {
    let rec spigot: Array<Float64 like Cells, Part> =
        match spigot with
        | zero -> zero
        | prefix :: (p, k) -> prefix :: {
            let i = Float64(len - k)
            let kept = if p > 0 then prefix((p - 1, k), 0) else 2.0
            let x = base * kept + prefix((p, k - 1), 1) * i
            let carry = floor(x / (2.0 * i - 1.0))
            [x - carry * (2.0 * i - 1.0), carry]
        }
    method_for(range<Pass>) <@> lambda(p) -> spigot((p, (len - 1 : Position)), 1) |> compute
}
```

As in the original sketch, position 1's special case is omitted. On the
boundary k = 30p the key (p,k-1) is absent and supplies zero carry. The
output has the Pass index because the consumer explicitly requests it.
The final map in this block requests a complete column. When both ends
are in the domain, all intermediate keys are valid by linearity. This
allows the compiler to capture one scalar per pass while recycling old
fronts. A module-level definition of spigot would expose its full value.

## 5. Derived enumeration and storage

1. **Restriction and projection.** A linear inequality bounds its highest
   field. Divide by the coefficient magnitude, rounding upper bounds down
   and lower bounds up even for negative numerators. Difference constraints
   retain their Fourier-Motzkin projection. General constraints can leave
   empty inner runs. The compile-time counter, interpreter, C++ streams and
   key builder, and LLVM share the same signed integer bounds.
2. **Dependence.** A uniform read of x-d can be scheduled by a vector tau
   when tau.d is positive for every dependence. Try weights 0, 1 and 2
   with final weight 1, up to six factors. Minimize the bounding-box
   span, breaking ties lexicographically. A nonuniform read, an unproved
   projection or a mean width below eight keeps the canonical walk. So does
   an array stored whole: there the fronts only stride across the rows
   (measured 2026-12-19, edit distance 8000 x 8100: 0.45 s against 0.16 s).
   This deliberately conservative search includes (2,1,1) for Gauss-Seidel.
3. **Reindexing.** Replace the final coordinate by s minus the weighted
   sum of the other coordinates. Substitute into the original inequalities
   and project again. For the spigot this gives p <= floor(s/31).
   A front consists of all solutions at fixed s. The change of coordinates
   is bijective because the eliminated coefficient is one.
4. **Storage.** Full consumers retain canonical storage. For a final
   fixed-cell read or a complete column map in a block, a smaller ring
   with 1 + max(tau.d) slots retains the live fronts. Capture the result
   at its write. A read
   with lag L is still live at the next L fronts. Its slot cannot be
   overwritten before then. The membership and prefix tests precede the
   physical slot lookup. Escaping arrays, other consumers and unproved
   cases retain the full buffer. In particular an order-sensitive fold
   sees the canonical sequence.
5. **Tiles.** Componentwise nonnegative dependencies stay nonnegative
   under coordinatewise floor division by positive tile sizes. Between
   distinct tiles the sum of tile coordinates therefore strictly decreases.
   Two-dimensional tile fronts can use a regular `Chunked` factor's edge,
   defaulting to 64 on unpartitioned axes. Intersect the tile with the
   original bounds and walk its interior in canonical order. A
   `where omp` licence after the tuple binder admits C++ teams over
   independent tiles with the normal length cutoff. Other lanes retain
   serial evaluation of the same partition.
   Where the ring of item 4 is admitted, the licence takes BANDS of the
   ring instead (2026-12-19, section 8.4). The first coordinate is cut into
   bands of P rows and the fronts into blocks of W. A band runs a block once
   the band above has finished it, and at most one block ahead of the band
   below; no barrier separates the blocks. A band owns its rows of the ring,
   behind a halo of the H rows above it (H is the largest row lag), so every
   cell reads the ring and the inner loop is the one of item 4. Its last H
   rows go down through a face of 2 W + depth fronts, copied out after each
   front and into the halo below before each front. The storage is the ring
   plus bands x (2 W + depth) x H cells. Block-major order is the serial
   meaning, which the interpreter and the LLVM lane run.
6. **Nested definitions.** Only a returned inner recurrence with proven
   older-row reads and same-row inner lags can collapse into one product
   step. The original is checked first. An outer `prefix(i,j-1)` inside
   row i always reads zero. A flat history could observe the previous
   cell there. Keep the nested definition in that case.

## 6. Where the implementation lives

| Responsibility | Code |
|---|---|
| Product grammar and leading key | `ParserTypes.fs`, `ParserGrammar.fs`, `Ast.fs` |
| Factor bounds, provenance, dense expansion | `StaticEval.fs`, `TypeCheckInferDecl.fs`, `TypeLower.fs`, `TypeCheckSupport.fs` |
| Integer bounds and coordinate changes | `Types.fs`, `StructIdxFence.fs` |
| History, traversal admission, ring and nested recognition | `TypeCheckDomainInduction.fs`, `TypeCheckInferRecArray.fs`, `TypeCheckInfer.fs` |
| Physical storage and tile licence | `Lowering.fs`, `OptimizePlans.fs`, `CodeGen*.fs`, `Interp/Core.fs`, `EmitLlvm.fs` |

`blade plan` reports `rec-front` and `rec-window`. Setting
`BLADE_REC_FRONT=0` retains the canonical traversal, and
`BLADE_REC_WINDOW=0` retains full storage.

## 7. Validation and remaining work

The new witnesses are under `tests/corpus/domains` and
`tests/corpus/recursive-arrays`. Check both optimizer settings, the
interpreter and LLVM differentials, and the OpenMP lane. Include signed
nonunit bounds, equal-sized named axes, boundary holes, a data-dependent
gather, a snapshot overwritten by ring reuse and clipped final tiles.

The following engineering and validation work is still open.

- Generalize point and column retention to other edges and multiple
  consumers. A fold can travel with a reordered producer
  only under its own reorder licence or a proof of identical order.
- Implement a bounded-memory chunk writer. Alignment with chunk boundaries
  alone still allocates the result. A pending Zarr write terminal is
  listed as open in [recursive-array-storage](../features/recursive-array-storage.md). (The face exchange exists for
  the ring, section 8.4; tiles of a stored array still store all of it.)
- Extend the induction development in `proofs/BladeInduction.v` to the
  finite-key reindexing lemma and certify projection and ring liveness.
- Reach the original target, within 10% of the hand-written orders. Section
  8.2 has the first measurement: the emitted fronts do not vectorize, and
  each cell tests membership and prefix order that its position already
  proves. Sections 8.3 and 8.4 close this for the spigot, on one thread and on several.

## 8. Measurement record

### 8.1 P0, measured (2026-12-18)

**Historical measurements, pending revalidation.** The recorded ratios suggest at least
2x on one thread in the derived order. The original harness checked preliminary values only,
discarded failed timed runs and used the first surviving program as the baseline. Recheck the
gate with the corrected harness before relying on these ratios. The programs and the
harness are in `bench/recurrences/` (`python bench.py`).

Each recurrence was measured four ways. "C, fronts with exact bounds" is a hand-written stand-in
for the loop nest `rec-front` would emit: the cells of the domain and no others, a ring of
fronts, the two edge cells peeled. It is not compiler output. Ryzen 7 5800HS, one thread, wall
time of the whole process in seconds, five interleaved runs requested per program.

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
3. **Where fronts lose.** In C, at 120 million cells: fronts of 2 cells 1.2x, of 4 cells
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

### 8.2 The compiler's own orders, measured (2026-12-19)

Same machine, method and validation limits as 8.1 (one thread unless stated otherwise). "Product" is the recurrence over the product or
constrained key.

| | C, written order | C, fronts | Blade today, best form | Product, ring of fronts |
|---|---:|---:|---:|---:|
| edit distance, 20,000 x 20,100 | 0.518 | 0.078 | 0.597 (nested) | 0.880 |
| Gauss-Seidel, 50 sweeps of 3,000 x 3,000, one cell read | 1.820 | 0.185 | | 0.996 |
| binomial tree, 30,000 steps | 0.240 | 0.116 | 0.248 (rows) | 1.105 |
| pi, 10,000 digits | 1.09 (12-17) | | 0.315 (`pi_wave`) | 0.520 |

1. **The order is derived and the storage is small** (1 to 3 MB in every row), but only Gauss-Seidel
   and the spigot beat the written order, and none reaches the hand-written fronts: 1.7x behind
   `pi_wave`, 5x to 11x behind the C fronts.
2. **Fronts over a whole stored array lose** (edit distance 8,000 x 8,100: 0.45 s against 0.15 s in
   canonical order), so that case now keeps the canonical walk.
3. **Tiles with `where omp` store the whole array**: 1.5 GB for the edit distance, 1.97 s on one
   thread and 0.69 s on eight, no better than the nested form on one.
4. A step that yields a literal slice allocated it in every cell (the spigot took 38.6 s); the
   capture reads the ring slot instead, and the literal is stored directly (rule `literal-row`).

### 8.3 The interior of a front (2026-12-19)

The cells of a front whose every history read lies in the domain form an interval, so the inner loop
is split into a guarded edge, an interior without a single test, and a guarded edge (ledger G529).
Same machine and method as 8.2; the programs are `bench/recurrences/*_product.blade`.

| | C, written order | C, fronts | Product key before | Product key now |
|---|---:|---:|---:|---:|
| edit distance, 20,000 x 20,100 | 0.510 | 0.080 | 0.852 | 0.080 |
| edit distance, 1,000 x 200,000 | 0.258 | 0.035 | 0.294 | 0.041 |
| binomial tree, 30,000 steps | 0.239 | 0.125 | 1.060 | 0.190 |
| Gauss-Seidel, 50 sweeps of 3,000 x 3,000, one cell read | 1.820 | 0.185 | 0.889 | 0.366 |

The spigot keeps one column and a pair a cell. A front crosses a column at one row at most when
the rows have a positive weight, so the column's cell is taken from the ring once, after the front;
the test `weight * row + column = front` decides whether there is one. Its step is a literal pair,
so the ring holds a contiguous row for each part (slot, part, rows): with the parts last, each cell
was reached through its own row pointer, and that alone kept the loop scalar. Every history read
must name its part by a literal inside the slice, or the parts stay last and the read is checked.

| Seconds, one thread, every digit checked | Product key before | Product key now | `pi_wave` / `pi_wave9` | `pi_tiles` |
|---|---:|---:|---:|---:|
| 10,000 digits, one a pass (`bench/mypi/pi_product.blade`) | 0.567 | 0.113 | 0.301 | |
| 100,000 digits, nine a pass (`pi_product9.blade`) | 5.604 | 1.093 | 2.677 | 2.778 |

A recurrence that reads at a computed key, or runs in tiles, still walks with its guards, and so
does a kept column whose rows have weight zero (the whole column lies on one front).

### 8.4 Bands of the ring on threads (2026-12-19)

`where omp` on the step used to mean tiles of the stored array (8.2, point 3): for the nine-digit
spigot that is 59 GB, so the licensed program could not run. It now means bands of the ring
(section 5, item 5; ledger G532). `bench/mypi/pi_bands9.blade` is `pi_product9.blade` with the
licence. Same machine, 100,000 digits, whole process, median of 5 interleaved runs, every digit
checked; the last column pins the process to one logical processor a core (median of 7).

| Threads | C (`c-mt/pi.c`) | `pi_tiles` (cut by hand) | `pi_bands9` | `pi_bands9`, one thread a core |
|---:|---:|---:|---:|---:|
| 1 | 7.49 | 2.35 | 1.22 | |
| 2 | 3.77 | 1.70 | 0.82 | 0.61 |
| 4 | 1.90 | 0.96 | 0.42 | 0.36 |
| 8 | 1.00 | 0.80 | 0.26 | 0.22 |
| 16 | 0.58 | 0.55 | 0.22 | |

1. **The design was measured by hand first.** A C++ program with the same bands and scheduler ran
   in 1.15 s on one thread and 0.20 to 0.23 s on 8 and 16 (its own timer). The compiler's output
   matches it.
2. **The ceiling is the processor.** Eight independent copies of `pi_product9` do 5.0 times the
   work of one, sixteen 5.7 times; of the C program 7.3 and 13.3 times. A second thread on a core
   gives this loop nothing (two threads pinned to one core: 1.06 s; to two cores: 0.61 s). libgomp
   on Windows cannot bind threads, so unpinned runs below one thread a core vary.
3. **What a band costs.** About 20 ns each time it starts a front: bounds, the halo copy, the face
   copy, three loop entries. One thread, by band height: 128 rows 1.31 s, 224 rows 1.18 s, 512 rows
   1.11 s, one band 1.05 s. With 16 threads 224 rows take 0.22 s and 512 rows 0.28 s (22 bands do
   not keep 16 threads busy). The block length is flat from 128 to 1024 fronts. Defaults:
   `clamp(rows / 48, 64, 256)` rows rounded down to a multiple of 8, and `131072 / rows` fronts.
4. **A first version read the band above through a branch** in a separate first-row loop: 1.22 s
   at 224 rows and 1.45 s at 128. The halo removed the loop and the branch.
5. **No barrier.** `pi_tiles` waits for the slowest tile of each diagonal. Here a band waits only
   for the band above, and a thread that cannot go on takes another band.

Open: binding threads to cores on Windows; choosing the band height from the thread count at run
time (one band on one thread would remove the 12 to 14% the licence costs there); bands for a key
of three or more factors and for a kept column whose rows have weight zero.

## References

- R. M. Karp, R. E. Miller, S. Winograd, "The organization of computations for uniform
  recurrence equations", J. ACM 14 (1967).
- L. Lamport, "The parallel execution of DO loops", Comm. ACM 17 (1974).
- M. E. Wolf, M. S. Lam, "A loop transformation theory and an algorithm to maximize
  parallelism", IEEE TPDS 2 (1991).
- `bench/mypi/README.md` (the measurements), [recursive-array-storage](../features/recursive-array-storage.md) (storage),
  [domains](../features/domains.md), [chunked data](../features/chunked-data.md),
  `plan-fastest-way-principles.md` (derived, parametric and licensed decisions).
