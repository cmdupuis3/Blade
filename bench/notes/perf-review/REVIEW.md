# Performance review, 2026-12-26

Twelve lanes compared Blade's emitted code with C and Fortran and built what they could. Baseline:
master 2750139. Branch: `claude/quirky-meitner-lxwt95`. Each lane's notes are `<lane>.md` in this
folder, its programs `bench/perf-review/<lane>/`. The gap rows are in `bench/notes/gap-register.md`,
section "Performance review, 2026-12-26".

## 1. Result

Measured once, on 2026-12-26, on a 4-core Emerald Rapids cloud VM with nothing else running:
`bench/RESULTS.md` section 22, rows in `bench/results/stats.csv` under the label
`perf-review-2026-12-26`. Build measured: 1f34b57b. C++ lane, 32 bench kernels, serial and 1, 2 and
4 threads; a row counts only where its whole 95% interval lies on one side of 1.

| Against | clearly faster | interval includes 1 | clearly slower |
|---|---|---|---|
| master 2750139 | 77 of 87 rows | 10 | 0 |
| the best Fortran arm (gfortran 16.2, ifx 2026.3, plain or 512-bit) | 45 of 63 rows | 10 | 8 |

Serial, against the best Fortran arm with 512 bits allowed, Blade is ahead on 14 of the 19 kernels
that have one (1.10 to 2.00 times), level on pairkernel, pairaction and maskagg, and behind on
haloadjoint with its output stored (0.65) and on hashjoin with its output stored (0.64, a kernel of
0.1 ms). The largest gains over master: tensorop 11.6 times, band 4.8, groupagg 3.2, haloadjoint 3.2 (stored),
st05_costly 3.1.

Where it is behind:
- haloadjoint with its output stored: 0.65 against the best Fortran arm serial, 0.29 at 4 threads.
- At 4 threads: tensorop 0.61 (its time does not fall with threads), pairkernel 0.85, pairaction 0.89;
  comoment3 may be slower than master (0.86 [0.84, 1.02]).
- Whole programs against C (the lanes' programs): conjugate gradient 3.1 and 2.7 times C's time,
  N-body 1.7, Lyapunov vectors 1.6. tanh, sinh, cosh, atan, atan2 and Float32 exp are behind libmvec.
- Blade's own sin and cos are 1.5 to 1.9 times behind gcc's libmvec at 1003 cells; they hold under
  0.85 units in the last place where libmvec allows itself about 4.

A regression of this branch found by the measurement: on the measured build two fold idioms (row sums,
matrix times vector) were 1.4 and 1.7 times slower than master. Fixed in bf85a2b8; section 22 states
them as measured and carries a dated note with the re-timed step. One idiom stays slower than master:
a sum of row sums written as two nested folds (1.06 to 1.15).

## 2. Measurement

Driver, store audit, summaries and lane logs: `bench/perf-review/final/`. The two Blade builds are
arms of one harness session per kernel, so the seeded order of each round alternates them with each
other and with Fortran. What limits the result:
- The harness marks 56 of 79 blocks as indicative only (a trend, or drift in its controls).
- Three kernels do not store what the spec names by default and are compared by a second row with
  the output stored: recur (`BLADE_REC_FOLD=0`), hashjoin (`BLADE_JOIN_AGG=0`), haloadjoint
  (`BLADE_GATHER_ELIDE=0`). 24 of the 32 kernels are not audited.
- stencil at 4 threads has no valid number: it aborted on drift twice. Four more kernels passed on
  their one rerun. The cause is the machine with libgomp's spinning waits, in both builds and in
  gfortran alike (`c3-spikes.md`); the harness's 3x rule stops the faster arm for a loss the slower
  arm hides.
- Three lane scripts take one compiler at a time, so their two builds are not alternated.
- One machine, one day. 694 MB of raw sessions are not in the repository.
- Every number in a lane's notes is from the shared machine during the review and is not final.

## 3. Decided by the owner on 2026-12-26

| Decision | Commit | What it costs |
|---|---|---|
| Native C++ bodies for lu, lu_solve, solve, det, inv, cholesky, qr and the transforms, default on, as a stopgap | cb23170f | Two definitions per function. LU agrees with the source bit for bit; the others to rounding. Goes when Blade can subtract a contraction in place from a block of a `mut` array (`b4-native.md`). |
| The one-pass per-group fold is the default (G71) | 9d465f44 | Sums equal the interpreter's; prodsum differs in the last place in some groups. Two value pins of the cli cancellation fixture moved (1.0 to 5.0, and 1.0 to 2.0). |
| Blade's own exp, log, pow, sin, cos in the default regime; the platform libm's bits under `where repro`, `BLADE_FP_REPRO=1` and `BLADE_MATH=libm` | ba2e7da0 | Printed values of these functions may change in the last bit. The list of moved pins is in `b1.md`. |

Left to the owner: the pool band for blocks of 1 KB to 16 KB (acba1ee2), a commit of its own that
reverts alone.

## 4. Decided by the reviewer

- **Copy elision is opt-in** (97cdff5d). The pass left out copies that something still held: a name
  inside a type, a kernel shared by two instances, a closure that outlives the scope, a loop object
  that writes the original. The last two printed wrong values. Its escape rule is now stated once
  and it stays tested with the switch on. What a default-on version needs: `c4.md`, row G1319.
- **Range proofs keep caller facts.** A named function's parameter takes its bounds from every call
  in the program. This is sound only because Blade compiles whole programs. The assumption and the
  paths where a caller arrives later (sessions, the notebook's render lane, a second module) are
  written in the pass's header and pinned by tests.
- **The LLVM lane's unroll note is removed** (0cd10625). It cost up to 6.6 times on short sums.
- **Not built:** arrays without a row table (`c1-row-table.md`); check replay as one transformation
  of the shared IR instead of two text passes (`c2.md` section 12).

## 5. Faults the gates found in this branch, and their fixes

| Fault | Found by | Fixed in |
|---|---|---|
| Tiles fused multiply-adds inside `where repro` functions (partly a defect of master) | review | fdfa8ffb |
| Eight optimize text pins failed on the merged tree; one decline test had stopped testing anything | optimize | d6222f2b, 94cd37a0 |
| The blocked sweep no longer applied in a serial join | optimize | 94cd37a0 |
| Short folds read a fresh temporary with wider loads than its stores: 2.0 times master on a 45-cell sum | lane c2 | b04ffa35 |
| The fix for that made the eight-row fold run scalar: row sums and matrix times vector slower than master | the idle-machine measurement | bf85a2b8 |
| The native cholesky lost its source line when it refuses a matrix | llvm all | c9dff411 |
| A bare invalidArg in the new math module | full suite | e245d201 |
| 23 generated names were not reserved: a program naming an array `__cj` failed with BL9002 | emitter-names | 48005fff |
| Folds over several axes handed a row to a scalar kernel: six programs failed to compile | full suite | 79053f5e |
| Copy elision: one compile failure, two wrong values | full suite, lane c4 | b21eee6d, 97cdff5d |
| lu, lu_solve and solve inside a `where repro` function ran the native body | lane b4 | cb23170f |

Defects of master found on the way: tiles fusing inside `where repro` (G1238); `prodsum` under
`where repro` (G1250); a row-kernel map followed by a map over `(m, m)` is refused with BL4005 though
nothing writes; the paper draft pinned BL3001 where the compiler gives BL3027; `syrk_tile_tests` ran
17 to 36 s a row because of subnormal inputs.

## 6. Open

The register's section has every row. The ones a reader should know first:
- Threads: the matrix-product tile starts a team too early (`GEMM_GRAIN`, 2^18 multiply-adds: 13.0,
  15.6 and 15.7 ms at 1, 2 and 4 threads for 400 products of 97 x 101 x 103), and the triangle tile
  opens 21 teams where it opened 3 (`TRI_NC` 240 for 2048), which costs gram 195 ms against master's
  87 when a core is taken away. Both constants want a fit on an idle machine.
- Copy elision is off by default until its escape rule is argued as a whole (G1319).
- The native bodies are a second definition of eight functions; the design that removes them is in
  `b4-native.md`.
- The LLVM lane lacks the contraction route, the blocked antisymmetric schedule, and lu, solve, inv
  and the transforms.
- The Windows reserved-name list is not regenerated; nothing of this review ran on Windows, ARM64 or
  with CUDA except by emulation of the math functions' bits.
- For the owner: the pool band (acba1ee2); whether Blade's runtime should set a passive OpenMP wait
  policy (it nearly removes the 4-thread outliers at 0 to 13% on the median); whether the bench
  harness's drift rule should use an absolute threshold when two builds of different speed share a
  session.

## 7. Gates

On 6a9a8895: full suite with examples 14767 passed, 3 failed, 13 skipped (corpus 7328/0); interpreter,
whole corpus, 7617/0; opt-diff, 79 folders, 5693 passed, 1 failed (a test too slow with the optimizer
off, resized since); llvm all 3417/1; bare llvm 2486/0; docs 212/0; linalg all blocks. The four
failures were fixed and pass on 1f34b57b with the keys they touch (diagnostics, owned-move, access,
math, lapack, intrinsics, vector-math, omp-reduce, llvm and interp of math and intrinsics). On the
row-fold fix (bf85a2b8): optimize 1564/0, omp-reduce 135/0, functions 917/0, loops 693/0, sibling-folds 80/0,
index-types 798/0, symmetry 276/0, opt-diff sibling-folds 99/0 and loops 575/0, interp sibling-folds 83/0,
llvm functions 410/0. Not repeated on the last tip: the full suite, the
whole-corpus interpreter run and llvm all. Not run: the file-format keys beyond what the suite
samples, MPI, CUDA, Windows.
