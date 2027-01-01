# Fast folds and reproducible results

Status: built. A sum of floating-point numbers depends on the order of its additions. Blade uses the
fastest order the program allows, and gives a reproducible one when asked. The contract is
[formalism.md](../formalism.md) §2.4; the knobs are in
[knob-notes.md](../reference/knob-notes.md). Tests: `blade test omp-reduce`, `blade test setup`,
`tests/corpus/loops/7601` and `7602`, `functions/7604`.

## When a fold may be reordered

| The fold | Order |
|---|---|
| `reduce(x, (+))`, `(*)`, `prodsum` | free |
| a kernel marked `where omp` or `comm(a, b)`, when the compiler can prove it associative | free |
| a kernel marked so, but not proved associative, such as `(a + b) / 2.0` | first to last |
| a kernel that can fail (integer division, a checked read) or that writes | first to last |
| a kernel that picks one of its two arguments by a comparison (a maximum, a minimum) | the answer of first to last, in vectors, in every build |
| any other kernel | first to last |

Reordering changes values in the last digits. It never changes which failures can happen: that is why a
kernel that may fail keeps its order.

## What the compiler does with that freedom

`blade plan` prints one line per fold:

```
[fold-form] s: applied  [chains(32) over terms; reduce over a materialized array]
[fold-form] p: applied  [simd K-lanes(8) dot; prodsum]
[fold-form] m: applied  [maximum in vectors, the serial chain's bits; ...]
[fold-form] h: declined -- serial (associativity not proved: ...)
[fold-form] w: declined -- serial (no reorder licence)
```

A free fold is split into several running totals that fit the machine's vector units. This also covers
folds over a map that is never stored, folds over several axes, and several folds in one pass (`<&!>`). The
rows of a matrix are folded eight at once. `where omp` allows threads as well, and still vectorizes in a build
without them.

Three forms need no freedom, because they answer what the ordered fold answers:

- **A maximum or a minimum** (`max`, `min`, or `lambda(a, b) -> if a > b then a else b` in any spelling) runs in
  vectors. With `max` and `min` a NaN is the answer. A comparison still treats a NaN as it does alone:
  `if a > b then a else b` forgets what came before one, `if b > a then b else a` skips it. `argmax` and `argmin`
  find the place in vectors and build the pair once.
- **A fold of every column** of a row-major array runs row by row, each column's additions in the written order:
  `reduce(transpose(A, [0, 1]), (+))`, or a map over columns whose kernel folds one. `blade plan` says
  `[column-fold]`, and the transpose is not built.
- **A function that folds its argument**, called on an expression (`mean(a * b)`, `any(x > 2.0)`), folds the terms as
  they are made. `any` and `all` stop once they are decided. The LLVM back end marks the same folds as
reorderable and leaves the splitting to LLVM; it has no threads.

A fold of a few cells whose length is known when compiling (fewer than 8 `Float64`, 16 `Float32`) is written
out in place, first to last: at that length it is the same sum, bit for bit. `blade plan` says `[short-fold]`.
Each product is rounded before it is added. `BLADE_SHORT_FUSE=1` leaves that out (C++ back end, off by default and not
timed): the last digits may then differ, also between two places that spell the same fold.

A maximum or a minimum of fewer than 32 cells of known length stays first to last, cell by cell.

Separately, `a * b + c` may be rounded once instead of twice. For
[orbit sums](symmetric-arrays.md#automatic-fused-multiply-add), this applies
to written products by default. Fusing a compiler-derived count as a
weight also requires explicit `BLADE_FP_REASSOC=1`.

## Asking for reproducible results

| Setting | Effect |
|---|---|
| nothing | the fastest form |
| `where repro` on a function | its folds run first to last, with separate rounding |
| `BLADE_FP_REPRO=1` | every fold in the build runs first to last, on one thread |
| `BLADE_FP_CONTRACT=off` | every multiply and add is rounded separately |
| both knobs, BLAS off | the same bits as the interpreter |

A sum of products over a matrix's axis (`matmul`, `gram`, or the same sum
[written as a map](linear-algebra.md#a-product-written-as-a-map)) runs on a register tile. Its additions are
always first to last. Inside a `where repro` function its products are rounded separately too. Under
`BLADE_FP_REPRO=1` alone they may be fused, so the last digit can differ from the plain loop's; set both
knobs for the same bits.

`BLADE_FP_REASSOC=0` is an older name for `BLADE_FP_REPRO=1`.

The byte-for-byte test runs (`test interp`, `test opt-diff`) set both knobs. The ordinary suite runs the
fast form and compares at 1e-9 relative, so a test about a value that nearly cancels should use whole
numbers or a kernel that cannot be reordered.

## Not built

Each of these prints its reason in `blade plan`:

- vectors inside the thread chunks of a `where omp` fold over several axes;
- a vector form for `<&!>` over several axes, or when a leg has a kernel that is neither `+`, `*` nor a maximum or minimum;
- threads for `<&!>`, for `prodsum`, and for a fold used inside a larger expression;
- vectors for a sum of complex products, whose multiplication checks for NaN;
- the column form and the early end of `any` and `all` in the LLVM back end, which strides and stores the mask.
