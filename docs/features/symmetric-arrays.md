# Symmetric arrays: folding and speed

Status: built. A symmetric array stores each group of equal cells once. This page covers adding one up,
and what the storage is worth. The types and their storage are in [formalism.md](../formalism.md) §3.9
and §8. Tests: `tests/corpus/symmetry/`, `index-types/`, `blade test orbit-scatter`.

## Adding up a symmetric array

`reduce` over all the axes means every cell of the full array, mirrored ones included:

```blade
let a: Array<Float64 like Idx<3>> = [1.0, 2.0, 3.0]
let s = method_for(a, a) <@> lambda(x, y) where comm(x, y) -> x * y |> compute
let total = reduce(s, (+), axes = 2)
let same = reduce(decompact(s, 0), (+), axes = 2)
// EXPECT: s = [[1.0, 2.0, 3.0], [4.0, 6.0], [9.0]]
// EXPECT: total = 36.0
// EXPECT: same = 36.0
```

The six stored cells add up to 25; the nine cells of the full array add up to 36. Blade reads each stored
cell once, keeps one sum for the diagonal and one for the rest, and combines them. It never builds the
full array. A sum over an antisymmetric array is zero, as it should be.

A build that must be reproducible ([fast-folds.md](fast-folds.md)) keeps the exact order of additions of
the full array and still makes only one pass over the stored cells.

A fold over some of the axes means the same thing: it folds the cells of the full array.

```blade
let a: Array<Float64 like Idx<3>> = [1.0, 2.0, 3.0]
let s = method_for(a, a) <@> lambda(x, y) where comm(x, y) -> x * y |> compute
let rows = reduce(s, (+))
// EXPECT: rows = [6.0, 12.0, 18.0]
```

A cell that is not stored is read as its mirror: negated in an antisymmetric array, conjugated in a Hermitian
one. The axes that are left keep their symmetry: one axis of a `SymIdx<3, N>` array folded leaves a
`SymIdx<2, N>` one. Each result cell reads its own row, so half of the reads go to mirrored cells; a single pass
over the stored cells that adds each one to both of its rows is not built.

These are refused (most as BL3026), with `decompact` as the way through:

- `prodsum` over symmetric arrays;
- full folds over Hermitian arrays, and every fold over nested symmetries;
- a partial fold over an axis whose length only the run knows.

## How Blade represents counts

`orbit_count` asks how many logical positions read a particular stored cell.
`orbit_count_at` asks how many of those positions have a specified first
coordinate. The array supplies the index type. The compiler can answer
literal queries at compile time and lower dynamic ones to integer arithmetic.

```blade
type N = Idx<4>
let S: Array<Int64 like SymIdx<3,N>> = method_for(range<SymIdx<3,N>>) <@> lambda(i,j,k) -> Int64(i) * 100 + Int64(j) * 10 + Int64(k) |> compute
let all_words = orbit_count(S,1,1,2)
let in_one = orbit_count_at(S,1,1,1,2)
let in_two = orbit_count_at(S,2,1,1,2)
let rows = reduce(S,(+),axes = 2)
// EXPECT: all_words = 3
// EXPECT: in_one = 2
// EXPECT: in_two = 1
// EXPECT: rows = [174, 1135, 1619, 1788]
```

The three reads are `112`, `121` and `211`. The first two contribute to
row 1, the last to row 2. The fold can visit the ten sorted suffixes per
row instead of all sixteen ordered pairs. It still uses the original
array's accessor to combine the fixed prefix with each suffix.

| Consumer | Physical representation |
| --- | --- |
| No fold or just a query | No count buffer |
| Constant multiplicity | Constant in the final sum |
| Several multiplicities, including mixed products | Separate sums for patterns of equal coordinates, combined by weight |
| Eligible short symmetric suffix reused across rows | One static byte per sorted suffix, shared by the rows of that fold |

For example, a rank-four `Int64` array of extent four folded over three
axes can use one 20-byte column. The current heuristic chooses a column
for a single symmetric suffix of rank 3–5, extent at least four, a fixed
prefix and at most 4,096 suffix cells. The accumulator must be `Int64`
or a `Float64` with the weight-product permission below. Larger cases
use the pattern sums. There is no new field in a Blade array.

For `SymIdx<2,N>, AntisymIdx<2,M>`, `axes = 4` takes all four coordinates.
The key `01,02` has weight four, split evenly between positive and negative
reads. A sum of squares counts all four. The raw sum cancels. A kernel
like $x^2+1$ must also add one for every strict collision, even though
there is no corresponding stored cell. Reducing just the last axis
leaves a symmetric pair followed by a plain axis.

The new C++ and LLVM paths handle licensed builtin sums of `Int64` or
`Float64` over two or more folded coordinates of independent static
groups. They require a stored operand, a matching logical suffix and a
pure scalar expression of the read. Up to six folded coordinates the
loop nest is specialised by which coordinates repeat. Above six there is
one loop per coordinate and each cell's count is read from a running
product of run-length factorials, so the generated code grows with the
rank and not with 2^rank. The bound is the largest count fitting `Int64`:
rank 20 for one symmetric group.
Use `blade plan` to inspect the chosen form and visit counts.
`BLADE_ORBIT_FOLD=0` disables this optimization. Reproducible mode
and ineligible folds keep the ordinary reduction order. See
[the count laws](../formalism.md#orbit-cardinality) for query limits.

## Automatic fused multiply-add

A sum of products can accumulate a multiply and an addition with one
rounding. The packed loop reads each canonical value once. For example,
the mixed sum below can use `fma(x,x,acc)` for each stored value.

```blade
type M = Idx<3>
let T: Array<Float64 like SymIdx<2,M>, AntisymIdx<2,M>> = method_for(range<SymIdx<2,M>>, range<AntisymIdx<2,M>>) <@> lambda(i,j,k,l) -> Float64(i) + Float64(j) + 1.0 |> compute
let energy = reduce(method_for(range<M,M,M,M>) <@> lambda(i,j,k,l) -> T(i,j,k,l)*T(i,j,k,l), (+), 7.0, axes = 4)
// EXPECT: energy = 565.0
```

| Build | Product written in the map | Weight inferred by the compiler |
| --- | --- | --- |
| Default | Eligible products fuse into the accumulator | Combine classes by addition |
| `BLADE_FP_REASSOC=1` with contraction enabled | Same | Fuse eligible class weights or use a shared suffix column |
| `BLADE_FP_CONTRACT=off` | Round the multiply and add separately | Combine classes by addition |
| `where repro` | Keep separate rounding in that body | Keep the logical walk |

The ordinary regrouping licence permits changing the order of additions.
Turning three copies of a class sum into `fma(3.0, sum, acc)` can give a
rounded result that no such tree produces. That step needs the explicit
setting. The planner only converts exactly representable counts. It keeps
the two signs of a strict orbit together so an odd kernel cancels without
leaving a rounding residual. A stored byte weight applies to the entire
kernel result. The seed is added once.

`blade plan` identifies product FMA, class-weight FMA and per-cell
suffix FMA. The fixed dot-product tree keeps its separate product
roundings. Explicit `fma(a,b,c)` always rounds once. To match interpreter
order and rounding across a build, use `BLADE_FP_REPRO=1` with
`BLADE_FP_CONTRACT=off` and BLAS disabled.

## What the storage is worth

Measured 2026-08-19 on one thread, against the same program without its `comm` clause:

| Array | Cells stored / full | Faster | Best possible |
|---|---|---|---|
| 3 equal axes of 301 | 4.6 / 27.3 million | 5.4x | 5.9x |
| 4 equal axes of 61 | 0.6 / 13.8 million | 16x (C++), 21x (LLVM) | 21.8x |

What was learned on the way:

- **Cutting the triangle into square blocks does not help a map.** It was 7% slower at n = 6007, because
  the plain loop already runs through memory in order. Blocks pay only when each cell reads whole rows,
  and there the packed tiles do the work ([linear-algebra.md](linear-algebra.md)).
- **Packed storage has no bad sizes.** Dense arrays slow down at powers of two; the triangle's rows all
  differ in length, so nothing lines up. Sizes 2003, 2016 and 2048 took the same time per cell.
- **For small arrays of high rank, setting up the row pointers costs more than the arithmetic.** At rank 4
  it was about 40% of the run. All row pointers of an array have since been put in one block of memory:
  setting up and releasing a 20^4 symmetric array fell from 11 to 2.3 microseconds. Removing them
  altogether means teaching every reader the position formula.

## Not built

- The folds listed as refused above.
- A name for folding only the stored cells.
- `eigh` on a packed matrix: the LAPACK route exists, but the call refuses the type (BL5200).
