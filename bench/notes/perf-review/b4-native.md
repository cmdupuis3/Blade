# Native bodies for the dense solvers and the transforms

Lane b4. **Decided by the owner on 2026-12-26: landed, on by default, as a stopgap.** The second definition goes when Blade has the
block contraction described under "The design without a second definition". Closes the time of gap G1274 in the licensed
C++ lane; the design stays open.

## What it does

`m.inv`, `m.det`, `m.cholesky`, `m.qr`, `sp.fft`, `sp.ifft`, `sp.fft2` and `sp.ifft2` are Blade functions that the elaborators
write. `m.lu`, `m.lu_solve` and `m.solve` are plain loops that the C++ emitter writes. A licensed C++
build without LAPACK calls a C++ body of the runtime in their place (`src/cpp/blade_dense.hpp`, 380 lines, and
`src/cpp/blade_fft.hpp`, 300 lines). The source stays the definition: the interpreter, the LLVM lane and
`BLADE_FP_REPRO=1` run it. One switch, `BLADE_NATIVE_BODIES=0`, compiles it everywhere.

**`BLADE_FP_REPRO=1` compiles the source of every one of these kernels, and a `where repro` function that of the `lu`, `lu_solve` and
`solve` in its body, so the slow form stays there.** `inv`, `det`, `cholesky`, `qr` and the transforms are functions a body
calls, and `where repro` is not transitive (formalism §2.4): called from such a function they still run the native body, as
their source ran in its licensed form before.

The price is two definitions of each kernel, where the house rule is one. The table is what it buys.

| program | source | native | source / native | best of C and OpenBLAS |
|---|---|---|---|---|
| `lu` and one solve, n = 1003 | 107.8 | 16.9 | 6.4 | 48.4 |
| `det`, n = 1003 | 106.1 | 16.4 | 6.5 | 48.4 |
| `inv` | 129.8 | 10.5 | 12.4 | 9.2 (OpenBLAS) |
| `chol` | 46.7 | 14.5 | 3.2 | 12.7 (OpenBLAS) |
| `qr` | 67.2 | 26.6 | 2.5 | 10.8 (OpenBLAS) |
| `small3`, `inv` and `det` of 3 x 3 in a kernel | 37.7 | 12.2 | 3.1 | 4.8 (closed formula, no pivoting) |
| `smallsolve`, 6 x 6 in a kernel | 31.4 | 24.8 | 1.3 | 27.5 |
| `fft1`, 301 real transforms of 4096 | 19.4 | 5.4 | 3.6 | 5.5 |

Milliseconds, C++ lane, one compiler (463a8456, on 94cd37a0; 3e44b735, which was delivered, changes only what is emitted inside `where repro` bodies, and these programs have none), `BLADE_NATIVE_BODIES=0` against the default, the forms and
the C alternated in one job on the reserved core, medians of 9, 26 Dec 12:15 to 12:19 UTC. Spread 1 to 8 percent; `det` native 18, and
the C of `chol` and `qr` 15 and 12. Other lanes were still running on the other cores. `lu` and `det` beat my C because
that C has no register tile; against OpenBLAS `lu` was 17.2 to 19.3 in the first census.

**The gap shrank**, because lane a2's range proofs now drop checks in the sources: `det` went from 238 to 106
ms, `chol` from 126 to 47, `qr` from 120 to 67, `small3` from 81 to 38, `fft1` from 23 to 19. For `lu` and `inv` nothing changed.
With LAPACK linked, the routed calls are taken with and without this. `examples/09_qg_atmosphere` as a whole gained 8 percent
(1080 to 994) on the build before the rebase; not measured again.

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

What is left is older than the native bodies. A build that fuses multiply and add (the C++ lane) and one that does not (the
interpreter, `BLADE_FP_REPRO=1`) round differently, and the SOURCE form itself then picks other pivots: 3 of 1500 of the
integer matrices at n = 30, 97 of 1500 of the thirds. LAPACK routing has the same property. An exactly singular matrix
can also be refused (BL8007) by one and not by the other, when rounding leaves 1e-17 where the zero should be.

**To the bit and only to rounding, in one build:**

| kernel | native against source |
|---|---|
| `lu` | factors, pivots and refusals (BL8007) to the bit |
| `lu_solve(lu(A), b)` against `solve(A, b)` | to the bit, in each of the two forms (math/7807) |
| `lu_solve`, `lu_solve_t`, `solve`, against the source form | rounding |
| `det`, `inv`, `cholesky`, `qr`, `fft`, `ifft`, `fft2`, `ifft2` | rounding; 1e-13 relative or better in the tests below |

A refusal is one report in both forms: the kernel returns a status and the call raises the source's own code, text and line, at no cost
when it does not fail (`LapackTests`, `.._refuses_alike_in_both_definitions`; math/074, 085, 324 and 7812 to 7814). The first
landed version lost the line for `cholesky`. `inv` of a singular matrix names no line in any compiled form, the baseline's included.

`cholesky` could refuse (BL8008) a matrix that is semidefinite to the last digit where its source does not, or the other way round.

## (b) What the source of LU loses, and what the compiler could close

n = 1003, one job, alternated, same pivots:

| form | ms |
|---|---|
| as emitted: one column, then the whole rest of the matrix | 108.0 |
| the same, rows held as `restrict` pointers | 108.4 |
| cut into strips of 48 columns, plain loops | 64.8 |
| strips, and the update on the register tile (the native body) | 14.9 |

Nothing is lost in how a cell is read. Every one of the 1003 steps walks the whole trailing matrix, 8 MB, to do one
multiply-add per cell, so it runs at the speed of memory. Strips keep 48 steps in cache (1.7x), and only then does
holding a tile of the result in registers pay (4.3x more).

So the native body is a stopgap. The compiler has no pass that moves a triangular loop with a pivot search across strips, and one
recurrence in the library does not justify one. The way to close it is in the source, next.

## The design without a second definition: the follow-up

Write the blocked algorithm in the source and give Blade the one operation it lacks: **a contraction subtracted in place from a
block of a `mut` array.** One step of LU, on the strip of columns `k..e`, would read

```
W(e..n, e..n) -= m.matmul(W(e..n, k..e), W(k..e, e..n))     // not Blade today
```

It means: evaluate the right side from the old cells, then write the block; the three blocks share a border and no cell, which
the checker proves from the shared bound `e`. `det`, `inv` and `cholesky` use the same line, every lane runs the same source,
and lane a4's register tile does the work.

What is missing today:

1. A block as a place. `v(1..4)` is refused (BL4003), `subset` is always a copy, and a `subset` on the left of `=` passes
   `blade check` and is refused by the back end (BL7004).
2. Bounds the run knows. `subset` folds `lo` and `hi` at compile time (BL4004); here they are steps of the strip loop. The
   difference `e - k` is static except for the last strip.
3. A tile that subtracts into its destination. `blade_pgemm::gemm_driver` overwrites it. It takes row pointers, so a block costs nothing
   more.
4. A loop over strips. The elaborators have one inside; a user would write it as a `let rec` whose state is the matrix, which must
   then be updated in place and not stored per step.

Size, an estimate and not a measurement: 1 to 3 are about 1000 to 1500 lines of compiler over the checker, the storage rules
(BL4005), lowering, the interpreter and the C++ emitter, plus tests: as much again as the native bodies took. The LLVM lane can go on refusing at
first. The blocked sources are about 200 lines in `MathDecls.fs` in place of the present ones, and `lu` in the emitter and the interpreter
becomes one of them. Point 4 for users is a question of its own and is not needed for the library. `qr` needs a second form (two
products an update). The transforms are not helped by any of this: they need twiddle tables made once per length and butterflies in
place.

The native bodies then come out by deleting two headers and the arms behind one switch, except the transforms'.

## (c) What keeps the two definitions from drifting

- `math/7809` and `spectra/7810`: random matrices and signals (`uniform_at`), at the sizes where the native code changes shape:
  3 and 8, 9, 40, 41 and 97 for the solvers; 2, 8, 30, 45, 60, 64, 8 x 16 and 9 x 10 for the transforms. Every kernel, one weighted
  sum over all cells and the pivots. The pins are the SOURCE's values, and every lane is held to them: the C++ lane runs the
  native body, the interpreter and a repro build the source. A change to either side that moves a value by 1e-9 fails.
- `math/7811`: the same for `det`, `cholesky` and `qr` with cells the LLVM lane can compile.
- `math/7807` and `spectra/7808`: the results put back into the equation or the sum that defines them.
- `LapackTests`: rows `.._source` pin the emitted loops, two rows pin the native calls, and one that a `where repro` body keeps the
  source of `solve`, `lu` and `lu_solve`.

Not covered: Float32 at random (only the emitted text is pinned), matrices with near-ties in the corpus (their pivots
differ between lanes without the native bodies too), and refusals at the edge of singular.

**The LLVM lane** compiles `det`, `cholesky` and `qr` from the Blade source and refuses every program with one of the others, which
then runs through the C++ lane and so gets the native body. Checked one routine at a time on 463a8456:

| routine | LLVM lane |
|---|---|
| `det`, `cholesky`, `qr` | compiled |
| `lu`, `lu_solve`, `inv` | refused: no arm for the `lu` node (`IRLu`), which `inv` uses inside |
| `solve` | refused: no arm for the `solve` node (`IRSolve`) |
| `fft`, `ifft`, `fft2`, `ifft2` | refused: arrays of Complex128 |

That was so before the native bodies too. It means that for those routines no test compares the LLVM lane's own code with anything.
