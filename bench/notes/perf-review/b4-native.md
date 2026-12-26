# Native bodies for the dense solvers and the transforms: a proposal

Lane b4, 26 Dec, branch `perf/b4-native`, one commit on top of lane b4's first. **It changes the shape of the design, so the
owner decides.** Closes G1274 if taken.

## What it does

`m.inv`, `m.det`, `m.cholesky`, `m.qr`, `sp.fft`, `sp.ifft`, `sp.fft2` and `sp.ifft2` are Blade functions that the elaborators
write. `m.lu`, `m.lu_solve` and `m.solve` are plain loops that the C++ emitter writes. With this commit a licensed C++
build without LAPACK calls a C++ body of the runtime in their place (`src/cpp/blade_dense.hpp`, 380 lines, and
`src/cpp/blade_fft.hpp`, 300 lines). The source stays the definition: the interpreter, the LLVM lane, `where repro` and
`BLADE_FP_REPRO=1` run it. One switch, `BLADE_NATIVE_BODIES=0`, compiles it everywhere.

So these kernels get two definitions, where the house rule is one. That is the price; the table is what it buys.

| program | source | native | best other |
|---|---|---|---|
| `lu`, n = 1003 | 109.7 | 17.2 | 48.3 plain C; 19.3 OpenBLAS |
| `det`, n = 1003 | 237.9 | 17.1 | 48.9 plain C |
| `inv` | 132.5 | 10.8 | 9.3 OpenBLAS |
| `chol` | 126.3 | 14.8 | 12.5 OpenBLAS |
| `qr` | 120.0 | 26.9 | 10.7 OpenBLAS |
| `small3`, `inv` and `det` of 3 x 3 in a kernel | 81.2 | 12.0 | 4.8 closed formula, no pivoting |
| `smallsolve`, 6 x 6 in a kernel | 37.6 | 25.2 | 27.6 C |
| `fft1`, 301 real transforms of 4096 | 23.1 | 5.0 | 5.3 C |

Milliseconds, C++ lane, reserved core, medians, 26 Dec 06:10 to 08:20, on a loaded machine and on this lane's build BEFORE the
rebase. `examples/09_qg_atmosphere` as a whole: 1080 to 994. The `inv`, `chol` and `qr` gain is what a program without LAPACK
sees; with LAPACK linked the routed call is taken before and after. Since then lane a2 landed range proofs that drop
checks the `det` and `cholesky` sources paid for, so their first column may be lower today. Not remeasured.

## (a) Can the two pick different pivots?

**They could in the version first delivered (7870be64). In this one they cannot, in one build.** Both take the first of the largest
magnitudes, but the first version multiplied a column by the pivot's reciprocal where the source divides. The last
digits then differ, and a near-tie can go the other way. The user then sees another permutation and other factors
altogether, not other last digits. Both are correct factorizations: the largest error of `P A - L U` was the same,
1e-14. `lu_solve` stays accurate; a program that prints or compares the factors changes.

Now the native body divides too, and does every cell's operations in the source's order, block by block. Same
compiler and flags, native against the emitted loops, random matrices from 4 x 4 to 200 x 200:

| matrices | first version: other pivots, or only one refuses | this version |
|---|---|---|
| uniform reals | 0 of 13150 | 0 of 6500; no bit differs |
| integers 0 to 9 (many near-ties) | 54 of 13150 | 0 of 6500; no bit differs |
| -1/3, 0, 1/3 (many near-ties, many singular) | 281 of 13150 | 0 of 6500; no bit differs |

The straight code for n = 2, 3, 4, 6 and 8 also agrees to the bit, on 200000 matrices a size. The division cost nothing that
can be measured (14.9 ms at n = 1003 either way).

What is left is older than this proposal. A build that fuses multiply and add (the C++ lane) and one that does not (the
interpreter, `BLADE_FP_REPRO=1`) round differently, and the SOURCE form itself then picks other pivots: 3 of 1500 of the
integer matrices at n = 30, 97 of 1500 of the thirds. LAPACK routing has the same property. An exactly singular matrix
can also be refused (BL8007) by one and not by the other, when rounding leaves 1e-17 where the zero should be.

For the others: `lu_solve(lu(A), b)` equals `solve(A, b)` to the bit, in both forms (test 7807). `det`, `inv`, `cholesky`,
`qr` and the transforms agree with their source to rounding, 3e-14 relative in the tests below, not to the bit. `cholesky`
could refuse a matrix that is semidefinite to the last digit where its source does not, or the other way round.

## (b) What the source of LU loses, and what the compiler could close

n = 1003, one job, alternated, same pivots:

| form | ms |
|---|---|
| as emitted: one column, then the whole rest of the matrix | 108.0 |
| the same, rows held as `restrict` pointers | 108.4 |
| cut into strips of 48 columns, plain loops | 64.8 |
| strips, and the update on the register tile (this commit) | 14.9 |

Nothing is lost in how a cell is read. Every one of the 1003 steps walks the whole trailing matrix, 8 MB, to do one
multiply-add per cell, so it runs at the speed of memory. Strips keep 48 steps in cache (1.7x), and only then does
holding a tile of the result in registers pay (4.3x more).

The compiler could close it, but not by a better loop pass. No pass here moves a triangular loop with a pivot search across
strips, and one recurrence in the library does not justify one. **The design that needs no second definition is to
write the blocked algorithm in the source:** factor a strip, then `A22 - L21 * U12` as a contraction, which lane a4's
register tile already runs. `cholesky`, `det` and `inv` come out of the same step, and every lane gets it. It
needs one thing Blade does not have: a contraction subtracted in place from a block of a `mut` array. The interpreter's twin of
`lu` would be blocked with it. For the transforms it is twiddle tables made once per length, and butterflies that work
in place.

So the native bodies are a stopgap. They are worth taking if the 4x to 14x on the large solvers and 4.6x on
transforms are wanted before that is built, and they come out by deleting two headers and the arms behind one switch.

## (c) What keeps the two definitions from drifting

- `math/7809` and `spectra/7810`: random matrices and signals (`uniform_at`), at the sizes where the native code changes shape:
  3 and 8, 9, 40, 41 and 97 for the solvers; 2, 8, 30, 45, 60, 64, 8 x 16 and 9 x 10 for the transforms. Every kernel, one weighted
  sum over all cells and the pivots. The pins are the SOURCE's values, and every lane is held to them: the C++ lane runs the
  native body, the interpreter and a repro build the source. A change to either side that moves a value by 1e-9 fails.
- `math/7811`: the same for `det`, `cholesky` and `qr` with cells the LLVM lane can compile. **The LLVM lane has no test of its
  own for the rest**: it refuses every program with `lu`, `inv` or a transform and falls back to C++, before and after this.
- `math/7807` and `spectra/7808`: the results put back into the equation or the sum that defines them.
- `LapackTests`: rows `.._source` pin the emitted loops, two rows pin the native calls.

Not covered: Float32 at random (only the emitted text is pinned), matrices with near-ties in the corpus (their pivots
differ between lanes without this commit too), and refusals at the edge of singular.
