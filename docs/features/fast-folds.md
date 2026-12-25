# Fast folds and reproducible results

Status: built. A sum of floating-point numbers depends on the order of its additions. Blade uses the
fastest order the program allows, and gives a reproducible one when asked. The contract is
[formalism.md](../formalism.md) §2.4; the knobs are in
[knob-notes.md](../reference/knob-notes.md). Tests: `blade test omp-reduce`, `blade test setup`.

## When a fold may be reordered

| The fold | Order |
|---|---|
| `reduce(x, (+))`, `(*)`, `prodsum` | free |
| a kernel marked `where omp` or `comm(a, b)`, when the compiler can prove it associative | free |
| a kernel marked so, but not proved associative, such as `(a + b) / 2.0` | first to last |
| a kernel that can fail (integer division, a checked read) or that writes | first to last |
| any other kernel | first to last |

Reordering changes values in the last digits. It never changes which failures can happen: that is why a
kernel that may fail keeps its order.

## What the compiler does with that freedom

`blade plan` prints one line per fold:

```
[fold-form] s: applied  [K-lanes(8); reduce over a materialized array]
[fold-form] p: applied  [simd-reduction; ...]
[fold-form] h: declined -- serial (associativity not proved: ...)
[fold-form] w: declined -- serial (no reorder licence)
```

A free fold is split into several running totals that fit the machine's vector units. This also covers
folds over a map that is never stored, and several folds in one pass (`<&!>`). `where omp` allows threads
as well, and still vectorizes in a build without them. The LLVM back end marks the same folds as
reorderable and leaves the splitting to LLVM; it has no threads.

A fold of a few cells whose length is known when compiling (fewer than 8 `Float64`, 16 `Float32`) is written
out in place, first to last: at that length it is the same sum, bit for bit. `blade plan` says `[short-fold]`.

Separately, `a * b + c` may be rounded once instead of twice.

## Asking for reproducible results

| Setting | Effect |
|---|---|
| nothing | the fastest form |
| `where repro` on a function | its folds run first to last, with separate rounding |
| `BLADE_FP_REPRO=1` | every fold in the build runs first to last, on one thread |
| `BLADE_FP_CONTRACT=off` | every multiply and add is rounded separately |
| both knobs, BLAS off | the same bits as the interpreter |

`BLADE_FP_REASSOC=0` is an older name for `BLADE_FP_REPRO=1`.

The byte-for-byte test runs (`test interp`, `test opt-diff`) set both knobs. The ordinary suite runs the
fast form and compares at 1e-9 relative, so a test about a value that nearly cancels should use whole
numbers or a kernel that cannot be reordered.

## Not built

Each of these prints its reason in `blade plan`:

- a vector form for a fold over several axes of a map that is not stored; `where omp` can still thread
  its outer axis;
- a vector form for `<&!>` when its folds use different operators or a named kernel;
- threads for `<&!>`, for `prodsum`, and for a fold used inside a larger expression;
- choosing between two forms for a fold over each row of a matrix. The one in use was 1.1 to 1.3 times
  faster at 2003 x 1009, and the other 1.1 to 1.3 times faster at 403 x 251.
