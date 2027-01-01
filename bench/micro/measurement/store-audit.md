# Store audit of the rows the memory hint flagged

Final build 1f34b57b, baseline master 2750139. Full size, serial.

**Not comparable with Fortran as they stand: the default rows of `recur`, `hashjoin` and `haloadjoint`.** Each has a second row,
`STORED`, built with a switch that keeps the array. That is the row to compare.

| kernel | what the spec wants stored | verdict on the default row | row to use against Fortran |
|---|---|---|---|
| gram | G, packed or dense | fair | default |
| antisym | L, strict triangle, packed or dense | fair | default |
| haloadjoint | y and dx; the Blade arm must also keep the loss tape d and dw | **not comparable** (final build): d is not stored | `BLADE_GATHER_ELIDE=0` |
| recur | the whole trajectory, 301 x 20011 | **not comparable** (both builds): checksum-only, 2 rows kept | `BLADE_REC_FOLD=0` |
| pm50_stride | nothing; y is the input | fair, with a note (no Fortran arm) | none |
| groupagg, groupagg_dyn | s, q, c, one value per group | fair, with a note | default |
| hashjoin | the relation `matched` | **not comparable** (both builds): not stored | `BLADE_JOIN_AGG=0`, C++ lane only |

## How it was checked

`pagewatch.c` is preloaded into each program. For every block of 256 KB or more (5000 bytes for hashjoin) it prints the size and how much
of it was **written**; pages only read, or never touched, do not count. `pagewatch_selftest.c` checks that: of four 8 MB blocks it reports
0, 0, 4 and 8 MB for untouched, read, half written and written. It does not name arrays, so blocks were matched by size, and by
reading the emitted C++ for haloadjoint, groupagg, antisym and pm50_stride. Checksums agree in every arm to 11 digits or more.
Raw output: `results/store-audit-1f34b57.txt`, `results/store-audit-baseline-stored.txt` (the baseline with the switches) and
`results/store-audit-hashjoin.txt`. MB here are 2^20 bytes.

## Kernel by kernel

**gram.** Every arm writes X (12.23) and a packed G (9.78). Fortran stores packed too, so nobody stores the full square. The difference is
work space: Fortran copies its panels into two blocks of 12.3 MB each; Blade uses one of 0.6 (C++) or 4.2 (LLVM).

**antisym.** Every arm writes the input (7.35) and a packed L (5.50). Fortran adds four panel blocks, 14.8 MB together. The two Blade lanes
differ by work space only: the LLVM lane has one panel block of 7.54 MB, about the size of the input; the C++ lane's blocked
tile has three small ones, 1.8 MB together. The baseline's C++ lane had two of 3.74.

**haloadjoint.** Blocks of 7.63 MB, two of them the inputs:

| build | blocks | which |
|---|---|---|
| Fortran | 4 | x, w, y, dx |
| final, default | 5 | x, w, y, dx, dw |
| final, `BLADE_GATHER_ELIDE=0` | 6 | the same and d |
| baseline, with or without the switch | 7 | the same and d's cotangent |

y and dx, the required outputs, are stored in every arm. But the spec says that removing d "is NOT permitted under this source", and the
final build folds it as it is computed. The cotangent is made by the compiler, so it may go. In the default row, base/now therefore
includes the gain from not storing d; the STORED row does not. Even there Blade does more than Fortran (d and dw), as the spec wants.

**recur.** Default: one block of 0.31 MB, two rows, in both builds and both lanes. With `BLADE_REC_FOLD=0`: one block of 45.95 MB, fully
written, as in Fortran; it works in both builds and both lanes. **`BLADE_REC_WINDOW=0` does not do it**: the block stays at 0.31 MB.

**pm50_stride.** Both lanes store the 45.78 MB input. The C++ lane writes a second block of the same size: its table of row pointers, one
8-byte pointer for each of the 6,000,011 rows of one cell. The LLVM lane has no such table. Nothing the spec names is missing. The C++ loop reads
through the table (`y[j][c]`), so it moves twice the memory; that is a real cost of that lane, not an unfair row.

**groupagg, groupagg_dyn.** Blade takes 17 to 20 MB, as Fortran does: the two inputs and nothing else that is large. s, q and c are stored
(8 KB each). The baseline, and the final build with `BLADE_GROUP_AGG=0`, write two more 7.63 MB blocks, the row order and the gathered
rows. The spec does not ask for them, so they are a cost of the baseline.

**hashjoin.** `matched` is 0.04 MB. Fortran (gfortran and ifx) writes it; Blade's default does not, in either build. With `BLADE_JOIN_AGG=0`
both builds write it. The LLVM lane falls back to C++ here, so it has no number. The timed region is only about 0.1 ms.

## The 24 other kernels, by reading (28 Dec 2026)

These were not run under pagewatch. `blade plan` and `blade emit` of each kernel's program at its default size were read (`BLADE_BLAS=0`, the C++
lane, the compiler of that day). The question was: does the emitted code allocate every array the spec names, and write each cell? This says
nothing about what g++ removes afterwards, nor about the LLVM lane. **No kernel of these leaves out an array that its spec names.**

| kernel | what the spec names as stored | what the emitted C++ does |
|---|---|---|
| band | the input; the output is a number | stores it; the domain is folded without an array, as the spec says |
| dot, fusedchain, onepass | the inputs; the outputs are numbers | stores them, in one sweep with the folds, 512 cells at a time |
| comoment3 | T | stores the input and the packed T |
| maskagg | y, the kept cells | stores x, the mask and y; the squares of y are folded without an array, and the spec does not ask for them |
| pairaction | pts, v0 to v2, w, z, u, y | stores all twelve, w packed |
| pairkernel | K | stores it packed |
| saxpy | y2 | stores x, y and y2; the checksum follows its stores in blocks of 256 cells |
| stencil | lap | stores it; the sum of each row follows the row |
| tensorop | X, A, B, C and Y | stores them, and the two arrays between, which the spec leaves free |
| twofir | y1 and y2 | stores both, written in one walk |
| pm08_churn | no spec file; the program's text: two fresh arrays a pass, freed | allocates, fills and frees both every pass |
| pm49 (four kernels), pm53_triad_omp | no spec file; the text: every row is stored, in a ring of two | does that, each row written in place |
| pm51_gather | no spec file; the text: y and the index array | stores both |
| pm56 (three kernels) | no spec file; the text: the kept cells | stores the inputs, the mask and the kept cells |
| st05_cheap, st05_costly | no spec file; the text leaves the storage of p to the compiler | stores the inputs; p is folded without an array |

Two texts do not say what they should:

- `pm53_triad_omp.blade` says that its step is copied, five streams a step. It no longer is: the plan has `rec-step-parallel` and
  `slice-write-fusion` as applied, so a step reads two streams and writes one. A bandwidth computed from five streams would be too high.
- The twelve kernels without a `spec.md` name their arrays only in the head of the program.

## Not checked

- **The machine code of the 24 kernels above**, and their LLVM lane. The memory hint did not flag them, which is no proof: it misses a missing
  array that is under a quarter of the peak, and it does not judge band, comoment3, pm08_churn and pm56_member_small at all (under 16 MB).
- **Threaded runs** were not run under pagewatch. For haloadjoint and recur, peak memory with 1, 2 and 4 threads agrees with the serial finding.
- The 512-bit Fortran arms were not run under pagewatch. They are the same sources as the plain ones.
