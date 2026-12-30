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
- a partial fold over an axis whose length only the run knows, or one that leaves two axes of a group beside
  other axes.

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
