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

Not every fold has a meaning that is safe to guess, so these are refused (most as BL3026), with `decompact` as the
way through:

```blade rejects
let a: Array<Float64 like Idx<3>> = [1.0, 2.0, 3.0]
let s = method_for(a, a) <@> lambda(x, y) where comm(x, y) -> x * y |> compute
let r = reduce(s, (+))
// ERROR: BL3026
```

- a fold over some of the axes, which includes a plain `reduce(s, (+))`;
- `prodsum` over symmetric arrays;
- full folds over Hermitian arrays and nested symmetries.

For the sum of each row, write the row: `reduce(method_for(range<I>) <@> lambda(j) -> s(i, j), (+))`.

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
