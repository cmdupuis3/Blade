# Performance review, 2026-12-26

Twelve teams compared the code Blade emits with C and Fortran, subject by subject, and built what they
could. The baseline is master 2750139; the work landed on master as the squash 5c87e8b2. This file is the
whole record: the result and its limits (part A), then what each subject found, built, proposed and
refuted (part B). The measurements are `bench/RESULTS.md` section 22 and the rows of
`bench/results/stats.csv` with the label `perf-review-2026-12-26`. The gaps are rows G1200 to G1319 of
`bench/notes/gap-register.md`, section "Performance review, 2026-12-26".

The programs are in `bench/micro/`, one folder a subject (`bench/micro/README.md`). The gap register
names the teams by letter; the table says which subject and folder a letter means.

| Section | Subject | Folder in `bench/micro/` | Lane in the register | Rows |
|---|---|---|---|---|
| 8 | streaming kernels and joined folds | `streams/` | a1 | G1200 to G1205 |
| 9 | stencils, bands, halo adjoints, range proofs | `stencils/` | a2 | G1210 to G1218 |
| 10 | pair kernels and recurrences | `pairs/` | a3 | G1220 to G1228 |
| 11 | tiles, contractions, group and join aggregates | `tiles/` | a4 | G1230 to G1239, G1308 |
| 12 | elementwise maps and math functions | `math/` | b1 | G1240 to G1245 |
| 13 | folds | `folds/` | b2 | G1207, G1208, G1246 to G1259 |
| 14 | whole programs | `programs/` | b3 | G1260 to G1266 |
| 15 | library functions | `library/` | b4 | G1206, G1270 to G1279 |
| 16 | vector width and loops that can stop | `vectors/` | c1 | G1280 to G1289 |
| 17 | the LLVM lane | `llvm/` | c2 | G1290 to G1299 |
| 18 | threads | `threads/` | c3 | G1209, G1300 to G1309 |
| 19 | storage | `storage/` | c4 | G1310 to G1319 |
| 2 | the final measurement | `measurement/` | | |

Commit ids in this file are those of the review's branch, `claude/quirky-meitner-lxwt95`. Master holds
the branch as one commit, so none of them can be checked out or reverted alone there.

# Part A. The review

## 1. Result

Measured once, on 2026-12-26, on a 4-core Emerald Rapids cloud VM with nothing else running. Build
measured: 1f34b57b. C++ lane, 32 bench kernels, serial and 1, 2 and 4 threads; a row counts only where
its whole 95% interval lies on one side of 1.

| Against | clearly faster | interval includes 1 | clearly slower |
|---|---|---|---|
| master 2750139 | 77 of 87 rows | 10 | 0 |
| the best Fortran arm (gfortran 16.2, ifx 2026.3, plain or 512-bit) | 45 of 63 rows | 10 | 8 |

Serial, against the best Fortran arm with 512 bits allowed, Blade is ahead on 14 of the 19 kernels
that have one (1.10 to 2.00 times), level on pairkernel, pairaction and maskagg, and behind on
haloadjoint with its output stored (0.65) and on hashjoin with its output stored (0.64, a kernel of
0.1 ms). The largest gains over master: tensorop 11.6 times, band 4.8, groupagg 3.2, haloadjoint 3.2
(stored), st05_costly 3.1.

Where it is behind:
- haloadjoint with its output stored: 0.65 against the best Fortran arm serial, 0.29 at 4 threads.
- At 4 threads: tensorop 0.61 (its time does not fall with threads), pairkernel 0.85, pairaction 0.89;
  comoment3 may be slower than master (0.86 [0.84, 1.02]).
- Whole programs against C: conjugate gradient 3.1 and 2.7 times C's time, N-body 1.7, Lyapunov
  vectors 1.6 (section 14). tanh, sinh, cosh, atan, atan2 and Float32 exp are behind libmvec.
- Blade's own sin and cos are 1.5 to 1.9 times behind gcc's libmvec at 1003 cells; they hold under
  0.85 units in the last place where libmvec allows itself about 4 (section 12).

A regression of the branch found by the measurement: on the measured build two fold idioms (row sums,
matrix times vector) were 1.4 and 1.7 times slower than master. It was fixed afterwards (bf85a2b8,
section 13); RESULTS.md section 22 states them as measured and carries a dated note with the re-timed
step. One idiom stays slower than master: a sum of row sums written as two nested folds (1.06 to 1.15).

## 2. Measurement

Driver, store audit, summaries and logs: `bench/micro/measurement/` (its README lists every file and
says how to run it elsewhere). The two Blade builds are arms of one harness session per kernel, so the
seeded order of each round alternates them with each other and with Fortran. What limits the result:
- The harness marks 56 of 79 blocks as indicative only (a trend, or drift in its controls).
- Three kernels do not store what the spec names by default and are compared by a second row with
  the output stored: recur (`BLADE_REC_FOLD=0`), hashjoin (`BLADE_JOIN_AGG=0`), haloadjoint
  (`BLADE_GATHER_ELIDE=0`). 24 of the 32 kernels are not audited.
- stencil at 4 threads has no valid number: it aborted on drift twice. Four more kernels passed on
  their one rerun. The cause is the machine with libgomp's spinning waits, in both builds and in
  gfortran alike (section 18); the harness's 3x rule stops the faster arm for a loss the slower
  arm hides.
- Three of the subjects' scripts take one compiler at a time, so their two builds are not alternated.
- One machine, one day. 694 MB of raw sessions are not in the repository.
- Every number in part B was taken on the shared machine while other teams worked, unless it says
  "idle machine". Such a number shows a direction, not a final value.

## 3. Decided by the owner on 2026-12-26

| Decision | Commit | What it costs |
|---|---|---|
| Native C++ bodies for lu, lu_solve, solve, det, inv, cholesky, qr and the transforms, default on, as a stopgap | cb23170f | Two definitions per function. LU agrees with the source bit for bit; the others to rounding. Goes when Blade can subtract a contraction in place from a block of a `mut` array (section 15). |
| The one-pass per-group fold is the default (G71) | 9d465f44 | Sums equal the interpreter's; prodsum differs in the last place in some groups. Two value pins of the cli cancellation fixture moved (1.0 to 5.0, and 1.0 to 2.0). |
| Blade's own exp, log, pow, sin, cos in the default regime; the platform libm's bits under `where repro`, `BLADE_FP_REPRO=1` and `BLADE_MATH=libm` | ba2e7da0 | Printed values of these functions may change in the last bit. The list of unpinned values that moved is in section 12. |

Left to the owner: the pool band for blocks of 1 KB to 16 KB (G1316, section 19). On the branch it was
a commit of its own (acba1ee2); on master the switch is what turns it off.

## 4. Decided by the reviewer

- **Copy elision is opt-in** (97cdff5d). The pass left out copies that something still held: a name
  inside a type, a kernel shared by two instances, a closure that outlives the scope, a loop object
  that writes the original. The last two printed wrong values. Its escape rule is now stated once
  and it stays tested with the switch on. What a default-on version needs: section 19, row G1319.
- **Range proofs keep caller facts.** A named function's parameter takes its bounds from every call
  in the program. This is sound only because Blade compiles whole programs. The assumption and the
  paths where a caller arrives later (sessions, the notebook's render lane, a second module) are
  written in the pass's header and pinned by tests (section 9).
- **The LLVM lane's unroll note is removed** (0cd10625). It cost up to 6.6 times on short sums.
- **Not built:** arrays without a row table (section 16); check replay as one transformation of the
  shared IR instead of two text passes (section 17).

## 5. Faults the gates found in the branch, and their fixes

| Fault | Found by | Fixed in |
|---|---|---|
| Tiles fused multiply-adds inside `where repro` functions (partly a defect of master) | review | fdfa8ffb |
| Eight optimize text pins failed on the merged tree; one decline test had stopped testing anything | optimize | d6222f2b, 94cd37a0 |
| The blocked sweep no longer applied in a serial join | optimize | 94cd37a0 |
| Short folds read a fresh temporary with wider loads than its stores: 2.0 times master on a 45-cell sum | the LLVM team | b04ffa35 |
| The fix for that made the eight-row fold run scalar: row sums and matrix times vector slower than master | the idle-machine measurement | bf85a2b8 |
| The native cholesky lost its source line when it refuses a matrix | llvm all | c9dff411 |
| A bare invalidArg in the new math module | full suite | e245d201 |
| 23 generated names were not reserved: a program naming an array `__cj` failed with BL9002 | emitter-names | 48005fff |
| Folds over several axes handed a row to a scalar kernel: six programs failed to compile | full suite | 79053f5e |
| Copy elision: one compile failure, two wrong values | full suite, the storage team | b21eee6d, 97cdff5d |
| lu, lu_solve and solve inside a `where repro` function ran the native body | the library team | cb23170f |

Defects of master found on the way: tiles fusing inside `where repro` (G1238); `prodsum` under
`where repro` (G1250); a row-kernel map followed by a map over `(m, m)` is refused with BL4005 though
nothing writes (G1246, open); the paper draft pinned BL3001 where the compiler gives BL3027;
`syrk_tile_tests` ran 17 to 36 s a row because of subnormal inputs.

## 6. Open

The register's section has every row. The ones a reader should know first:
- Threads: the matrix-product tile starts a team too early (`GEMM_GRAIN`, 2^18 multiply-adds: 13.0,
  15.6 and 15.7 ms at 1, 2 and 4 threads for 400 products of 97 x 101 x 103), and the triangle tile
  opens 21 teams where it opened 3 (`TRI_NC` 240 for 2048), which costs gram 195 ms against master's
  87 when a core is taken away. Both constants want a fit on an idle machine (G1308).
- Copy elision is off by default until its escape rule is argued as a whole (G1319).
- The native bodies are a second definition of eight functions; the design that removes them is in
  section 15.
- The LLVM lane lacks the contraction route, the blocked antisymmetric schedule, and lu, solve, inv
  and the transforms.
- The Windows reserved-name list is not regenerated; nothing of this review ran on Windows, ARM64 or
  with CUDA except by emulation of the math functions' bits.
- For the owner: the pool band (G1316); whether Blade's runtime should set a passive OpenMP wait
  policy (it nearly removes the 4-thread outliers at 0 to 13% on the median, G1309); whether the bench
  harness's drift rule should use an absolute threshold when two builds of different speed share a
  session (G1209).

## 7. Gates

All on Linux. On 6a9a8895: full suite with examples 14767 passed, 3 failed, 13 skipped (corpus
7328/0); interpreter, whole corpus, 7617/0; opt-diff, 79 folders, 5693 passed, 1 failed (a test too
slow with the optimizer off, resized since); llvm all 3417/1; bare llvm 2486/0; docs 212/0; linalg all
blocks. The four failures were fixed and pass on 1f34b57b with the keys they touch (diagnostics,
owned-move, access, math, lapack, intrinsics, vector-math, omp-reduce, llvm and interp of math and
intrinsics). On the row-fold fix (bf85a2b8): optimize 1564/0, omp-reduce 135/0, functions 917/0, loops
693/0, sibling-folds 80/0, index-types 798/0, symmetry 276/0, opt-diff sibling-folds 99/0 and loops
575/0, interp sibling-folds 83/0, llvm functions 410/0. Not repeated on the last tip: the full suite,
the whole-corpus interpreter run and llvm all. Not run: the file-format keys beyond what the suite
samples, MPI, CUDA, Windows. The squash on master was built on Windows with 0 warnings and not run.

# Part B. Findings by subject

Each section says what was measured, then one item per finding: BUILT (in the compiler), PROPOSED
(measured by hand, not built), REFUTED (tried, no gain), OPEN, or NOT A GAP. Unless a section says
otherwise: the machine is the review's VM (Emerald Rapids, AVX-512, 4 vCPU, 2 MB L2 a core) with one
core reserved; Blade's C++ is built by g++ 14.2 and its LLVM lane by clang 18, `BLADE_BLAS=0`; the
rivals are gfortran 16.2 and ifx 2026.3 with the suite's licensed flags, and gcc 16.2 and clang 18 for C
with `-O3 -march=native`, the same licence to reorder sums on the same loops, and no `-ffast-math`;
times are medians of alternated rounds, in ms, of the program's own timed region. "Baseline" is the
compiler of master 2750139. Each folder's `run.sh` rebuilds and prints its section's tables.

## 8. Streaming kernels and joined folds

Programs: `bench/micro/streams/` (expert C for saxpy, dot, twofir, fusedchain and onepass, beside the
suite's Blade and Fortran sources). The store audit (`store_audit.py`) finds every named array written
in every arm.

Before the review, serial Blade was level with Fortran and behind expert C on twofir (15.0 against
12.5), and the threaded build at one thread took 1.24 to 1.62 times the serial build. After it, with
everything landed but the storage work, 13 alternated rounds, spreads 12 to 53%:

| kernel | serial, before | serial, now | 1 thread, before | 1 thread, now | gfortran | gcc | clang |
|---|---|---|---|---|---|---|---|
| dot | 20.8 | 14.8 | 31.5 | 14.0 | 20.2 | 18.1 | 16.5 |
| onepass | 19.7 | 12.7 | 28.3 | 12.2 | 20.7 | 17.8 | 14.8 |
| twofir | 14.4 | 11.2 | 18.6 | 11.0 | 11.5 | 11.1 | 10.8 |
| saxpy | 15.1 | 12.0 | 23.4 | 13.4 | 14.4 | 13.5 | 12.2 |

dot and onepass are ahead of the best C, twofir and saxpy level with it. fusedchain, one step earlier:
serial 6.3 to 5.0, one thread 9.9 to 6.9, clang 6.2. Blade's loops use 512-bit vectors where section 16
chose them; the Fortran and C arms of this table do not have that flag.

- **Where the time goes.** In a C model of saxpy (three arrays of 16 MB), filling two cold arrays
  takes 13.5 ms and filling them again 5.1: the difference is page faults. Huge pages (section 19),
  512-bit vectors (section 16) and block-wise fusion (below) gave 0.91, 0.91 and 0.94 of the time
  alone and 0.65 together.
- **The threaded build at one thread** lost the ranges of its counters in OpenMP bodies; the fix is
  section 18. With it the one-thread time is 0.98 to 1.01 of the serial build on all five kernels.
- **BUILT: the folds of twofir ride the shared walk** (G1200, C++ lane). Its two FIR maps shared one
  walk over x (`sibling-maps`), but their checksum folds read y1 and y2 again. A halo map with a
  planned fold (`cell-epilogue`) now hands the fold to the shared walk: a licensed fold takes
  `omp simd reduction` there, a threaded one an accumulator per chunk with the fixed-order combine, a
  strict one its ordered chain. The team reads its arrays through copies of its own; through the
  region's shared references g++ 14 kept the loop scalar. twofir: serial 16.7 to 13.4, threaded build at
  one thread 20.9 to 17.7. Tests: sibling-maps/7100, 7101.
- **BUILT: `blocked-sweep`** (G1201, G1205, C++ lane; knob `BLADE_BLOCKED_SWEEP`). When a reduction
  join folds stored rank-1 maps, the maps' loops move into the join's loop and run 512 cells at a
  time, so the folds find each block in the first-level cache. Every array is still stored whole.
  `call-elision` writes out `let x = f(..)` in place when f is one map and x is folded later in the same
  scope, so the map behind the call is seen. In a serial join the block loop goes around the 32
  interleaved chains of section 13, which keep their cells, order and bits. 21 alternated rounds:

  | kernel, serial | baseline | chains only | sweep only | both | clang C |
  |---|---|---|---|---|---|
  | dot | 29.9 | 21.2 | 17.5 | 17.4 | 25.4 |
  | onepass | 22.9 | 14.9 | 11.6 | 11.0 | 19.2 |
  | saxpy | 21.0 | 14.5 | 13.2 | 13.1 | 17.0 |

  It fires rarely in what the repository holds: none of 114 candidate programs of `tests/corpus/loops`
  changed its plan. It takes long arrays that are stored and folded at least twice. Tests:
  sibling-folds/7102, 7103; plan and text cases in tests/OptimizeTests.fs.
- **BUILT: ranges and the function a written-out call leaves behind** (G1202). The range analysis
  still walked the body of a function nothing reaches, which widened its callees' ranges. It now skips
  such a function and reads the module's own functions first. Test: loops/7104.
- **Loads reused across iterations.** g++ did not carry loads from one step of twofir's walk to the
  next, because it could not see that a pool block aliases nothing; `__attribute__((malloc))` on
  `blade_pool::alloc` fixes it (built with section 19). Whole-program medians of the 32 bench kernels
  with only the attribute changed: 0.93 to 1.03.
- **OPEN** (G1203, G1204): `blocked-sweep` covers joins and rank-1 maps only and has no LLVM form; a
  single fold over a stored map is outside it; a fold whose map sits in a called function (saxpy)
  stays outside the block loop. Writing out `kernel(x, y)` too gave 0.87 of the serial time by hand
  where the compiler reaches 0.93; it needs the lifetime audit of G69.
- **REFUTED:** aligning or staggering the arrays of twofir and saxpy (0.98 to 1.03); feeding twofir's
  folds in blocks of 256 cells behind the walk (slower, cause not looked for).

## 9. Stencils, bands, halo adjoints, range proofs

Programs: `bench/micro/stencils/` (the experts' algorithms of band, haloadjoint and stencil in C, and
two programs of its own, `halofold` and `heat`). Peak memory per arm shows that every arm keeps the
named arrays.

| kernel | Blade before | Blade after | LLVM lane before / after | best Fortran | best C |
|---|---|---|---|---|---|
| band, n = 20011, w = 101 | 2.73 | 0.455 | 5.38 / 0.66 | 0.88 (gfortran) | 0.77 (clang) |
| haloadjoint, n = 1000003, output stored | 61.8 | 27.5 | 59 / 48 to 50 | 12.2 (gfortran, 512 bits) | 11.2 (clang) |
| stencil, 1501 x 2003 | 12.0 | no change made | 10.6 | 10.5 (ifx) | 10.7 (clang) |
| halofold, n = 100003, 200 sweeps | 8.0 | 3.4 | 7.6 / 4.9 | not written | 3.4 (clang) |

- **BUILT: range proofs** (G1210; `src/OptimizeRanges.fs`, the first optimizer pass, rule
  `range-proof`, knob `BLADE_RANGE_PROOF`). A checked cast or subscript, `x((j : Nx))`, tests its
  range in every cell (BL8006); the test is a second exit from the loop, and neither g++ nor clang
  vectorizes a loop with one. The pass derives integer ranges from index sets, halos, static domains,
  counted loops, `let`s and branch conditions, over all uses of a kernel, on the shared IR, so all
  three lanes have it. Other passes call it as a query (`intervalOf`, `decide`, `kernelEnvs`). band:
  2.72 to 0.85 ms (C++), 5.38 to 0.66 (LLVM). Tests: loops/7201, domains/7200; checks that must stay:
  loops/7202, 7203, 7205, sum-types/7200, multifile/7200.
- **What the proof may assume of a function's parameters.** A named function's parameter has the hull
  of what every call in the program passes. Blade compiles whole programs, so these are all the
  callers that can exist: with `g(A, 1)` as the only call, `g` reads without its check; add `g(A, 7)`
  and the check is back. A call in a function that nothing calls does not count. A session lowers all
  its cells again for each cell and keeps finished values only, so no code outlives the callers it was
  compiled for. The rule for later features (separate compilation, a library, a foreign caller) stands
  in the header of `src/OptimizeRanges.fs`. Tests: index-types/7200 to 7205, multifile/7201, the blocks
  `instance-guards` and `ide-eval`. A parameter is looked up by name, and a name two parameters share
  answers nothing.
- **BUILT: a band's fold in four chains** (G1211, C++ lane; `BLADE_DOMAIN_DIAGONAL=single` turns it
  off). g++ keeps one vector accumulator per reduction variable. The diagonal walk now takes four
  diagonals to an inner run, each with its own sum; Blade may because the fold's licence lets it
  reorder and the band is in the type. 0.85 to 0.455 ms: 1.9 times faster than gfortran, 1.7 than
  clang's C. Against rivals that may use 512 bits too: 1.45 times the best of them. Six diagonals were
  much slower; cutting rows into stretches gained nothing. The LLVM lane has no such form; clang
  interleaves by itself. Test: domains/7201.
- **BUILT: threaded folds no longer gather from contiguous arrays** (G1212). Inside a parallel region
  g++ reads a captured array's `.data` again in every trip and turns the loads into gathers. Rank-1
  arrays that the cell only subscripts are read through a pointer bound inside the region. band's
  threaded build at one thread: 3.85 to 0.48 ms together with the four chains.
- **BUILT: the halo adjoint in one pass** (G1213, partly). `ad.grad` of a stencil made one guarded
  pass over the gradient per read of the kernel, each recomputing every temporary; it stored the
  cotangent of an array that is only summed; and it summed that array in a strict chain, twice. Now:
  one pass (`ad-gather-fuse v2`), with no guard where every window exists; rule `ad-fold`
  (`src/GradFolds.fs`, knob `BLADE_AD_FOLD`): the forward sum stays a fold and the cotangent of an
  array that is only summed is one number; rule `halo-terminal`: a stencil read only by the fold
  behind it is not stored; and the unguarded part asks for 512-bit vectors, written twice behind a
  run-time test that the arrays share no storage (no program was found that reaches the overlapping
  case). 61.8 to 27.5 ms with the loss tape stored, 22.5 by default; the gap to the best expert went
  from 6.8 times to about 2.5. Tests: ad/7200 to 7203, loops/7204. Left: the adjoint is serial in a
  threaded build, because reverse mode refuses `where`; Blade's source names arrays the expert does
  not compute.
- **PROPOSED** (G1216): a costly pure function of one array read at several offsets of a loop is
  computed once per offset. haloadjoint reads sin(x(j-2)) and sin(x(j)); a strip of 1024 cells
  computed first serves both: 10.2 to 8.2 ms by hand.
- **FINDING: `|> compute` is no store guarantee** (G1217). The suite's specs rely on it to force a
  store. Compute elision already dropped such arrays for some producers; `halo-terminal` adds
  stencils, under these conditions: the map walks one dense halo over a literal length and its kernel
  returns a scalar; the window is used only in reads `A(w(k))` of stored rank-1 arrays of the halo's
  length; the array is read once, by a `reduce` that is the entire value of the next statement, and is
  not captured, assigned, returned, named in a length or in the print selection. `BLADE_GATHER_ELIDE=0`
  or `BLADE_COMPUTE_ELIDE=0` stores it. A bench spec that needs a store must say how it is kept.
- **BUILT: a fold written over a halo map** (G1214) was refused every simd form and lacked the length
  test (BL8009) a stored halo map has. A dense halo's level now counts as the plain sweep it is.
  halofold: 8.0 to 3.4 ms with the 32 chains of section 13, level with clang's C.
- **NOT A GAP: stencil** in the serial build. Its threaded build at one thread lost the range of its
  index (section 18).
- Conditions on the index in a kernel (`heat.blade`, fixed ends written as an `if`): built in
  section 14.

## 10. Pair kernels and recurrences

Programs: `bench/micro/pairs/`; `run.sh <case>` prints each table, and its `proto_*` cases
are hand edits made from the compiler's own output by `prototypes.py`. The recurrences are those of
`bench/recurrences/`, timed as whole processes.

- **BUILT: direct rows** (G1220; rule `direct-rows`, knob `BLADE_DIRECT_ROWS`, C++ lane). A kernel
  over the rows of a dense rank-2 array got each row as a pointer loaded from the row table, and g++
  left the nest's innermost loop scalar. The row is now `X.data[0] + i * X.extents[1]`: every plain
  dense array is one pool in row-major order. Not converted: rows folded by `reduce(row, (+))`, the
  sibling halo sweep, subscripts in kernel bodies, streamed sources and MPI slabs. `pairdist`
  (1 / sqrt(r2 + 0.01), packed, n = 2503): 14.8 to 9.5 ms, gfortran 10.7. Tests: loops/7300.
- **pairkernel** needed a vector exp too (section 12). Together: 51.4 to 22.3 ms, gfortran 19.7 (17.8
  with 512 bits). The vector exp gains nothing without the direct rows. What is left, 10 to 20%, is
  not diagnosed. The LLVM lane still calls the scalar exp here.
- **BUILT: row fronts** (G1221). A product recurrence is walked in fronts `tau . key`, and the search
  always gave the last coordinate weight 1, so a recurrence that reads only row t - 1 was walked on
  slanted fronts. The search now also tries tau = (1, 0, .., 0), when one cell of the result is kept
  and the step has no `omp` licence. The change is in the type checker, so all lanes get it. Binomial
  tree, 30,000 steps: 262 to 209 ms (gcc 211, clang 190); heat equation, 4001 x 20011: 34.8 to 26.4
  (gcc 24.1, clang 19.9). Test: recursive-arrays/7300.
- **NOT A GAP, but the suite's comparison is not like for like: recur** (G1222). Blade's ring keeps 2
  rows of the trajectory; the spec names the trajectory as a stored output and the experts store all
  301 rows (13 MB against 48). With 2 rows on both sides: Blade 4.8, gfortran 4.9. With 301 on both
  (`BLADE_REC_FOLD=0`): 13.2 against 13.3. The spec or the harness should say which it means.
- **PROPOSED: one pass for sibling orbit actions** (G1223). pairaction is level with gfortran (46.0 to
  22.5 ms, gfortran 23.7) and still makes four passes over the 25 MB matrix, one per action, where the
  expert makes one. By hand, one pass with four channels is 9 to 15% faster, and the four channels
  behind each row as it is produced 13 to 23%. It needs a planner that joins `orbit action` siblings
  over one pool. Several weights against one stored symmetric matrix is a common shape.
- **BUILT: 512-bit vectors for the cell loops of recurrences** (G1225; rule `vector-width`, under the
  conditions of section 16). g++ prefers 256-bit vectors on this CPU, and a step that computes
  something gains from 512. 256 against auto, one compiler: recur 0.74, Gauss-Seidel 50 x 3000 x 3000
  0.73, binomial tree 0.87, edit distance 20,000 x 20,100 0.87, Gauss-Seidel 500 x 600 x 600 0.90; the
  heat equation shows no effect. Against the strongest arm of each row with 512 bits allowed to the
  rivals, Blade's C++ is at 1.05, 0.90, 0.91, 1.05, 0.90 and 0.72 (heat). Tests:
  recursive-arrays/7301.
- **OPEN** (G1224): the LLVM lane on a product recurrence with fronts of 30 cells (edit distance,
  30 x 4,000,000) was 3.8 times slower than the C++ lane; section 17 improved it.
- **REFUTED** for the long Gauss-Seidel: row pointers taken once per row, the Int64 to Float64
  conversion of the indices, 4K aliasing between the two ring slots. The cause was the vector width.
- From the final measurement: the matrix product written as a map does not gain from threads (G1226);
  pairkernel and pairaction at 4 threads are behind the best Fortran arm (G1227); comoment3 at 4
  threads may be slower than master (G1228).

## 11. Tiles, contractions, group and join aggregates

Programs: `bench/micro/tiles/` (`run.sh` parts `kernels`, `tiles`, `small`, `packed`, `groups`, `teams`;
`oldnew` alternates two compilers). `*` marks a C program that calls OpenBLAS 0.3.26 on one thread: a
library, so the comparison is unequal.

| kernel | Blade before | Blade after | gfortran expert | ifx expert | C |
|---|---|---|---|---|---|
| gram 1601 x 1001 | 55.2 | 47.4 | 100.1 | 96.1 | 45.5* |
| antisym 1201 x 401 | 34.7 | 23.8 | 48.2 | 46.3 | 24.2* |
| comoment3 171 x 201 | 9.6 | 8.1 | 13.1 | 13.5 | 10.8 |
| tensorop 89 x 97 x 101 | 190.9 | 17.5 | 27.3 | 27.6 | 18.3* |
| groupagg | 19.0 | 6.6 | 8.9 | 8.4 | 7.1 |
| groupagg_dyn | 24.4 | 11.2 | 22.6 | 25.0 | 8.3 |
| hashjoin | 0.109 | 0.088 | 0.061 | 0.062 | 0.058 |
| maskagg | 3.7 | 3.7 | 3.7 | 4.8 | 3.0 |

In hashjoin Blade does not store the relation when a print selection leaves it out
(`join-aggregate v1`), while Fortran and C do: the Blade number is checksum-only and still loses.

- **BUILT: the register tile keeps its vectors in registers** (G1230). `memcpy(&b[h], p, 64)` into an
  element of a local array of 64-byte vectors made g++ 14.2 store the three column vectors on the
  stack and load them back at every step; g++ 16.2 does it with 32-byte stores and a 64-byte load,
  which cannot be forwarded. The tile now loads through an unaligned vector type (`blade_tile_load`).
  gram 55.2 to 47.4 (g++ 16.2: 139.2 to 46.7), comoment3 9.6 to 8.1. Against OpenBLAS, kernels alone,
  the lead RESULTS.md section 21 measured for the library is gone, but for syrk at 1601 x 1001, where
  it keeps 6 percent.
- **BUILT: blocking for L2.** syrk's packed column block was 2048 columns, in L3; 240 stay in L2. The
  antisymmetric tile (G1232, closes G882) ran the whole sample chain per tile; the new schedule runs
  96 rows x 240 columns x 256 samples at a time and keeps the exact partials in a local buffer. The
  old visits stay behind `BLADE_TILE_TUNE` and `BLADE_ANTISYM_TILE=4x4`. The LLVM lane still has the
  old schedule (G1236). Loop order alone in gemm was refuted as a cause.
- **BUILT: extents in the type** (G1233). A call of the tile names its extents as template arguments:
  rows are cut into tiles of 8 and two shorter ones of equal height, the ragged column panel has its
  own width, A is read in place and B is packed only from 24 rows on. ns per multiply-add, plain loop /
  old tile / new / OpenBLAS: 4 x 4 x 4 0.227 / 1.39 / 0.098 / 0.371; 8 x 8 x 8 0.203 / 0.244 / 0.030 /
  0.076; 101 x 101 x 101 0.181 / 0.032 / 0.027 / 0.039. The crossovers were refitted on 616 shapes and
  four builds: `matmul` takes the tile from 48 multiply-adds on (it was 32768).
- **BUILT: contractions** (G1231; `LinAlgPatterns.classifyContraction`, plan rule `contraction v1`). A
  sum of products of two dense operands over one index is recognised by its subscripts and runs on the
  tile, whatever its spelling: a fold over a range, `prodsum(a(i), b(j))`, `reduce(a(i) * b(j), (+))`,
  rows of two arrays, batched, transposed, with more axes, Float64 or Float32. `m.mode_product` is now
  such a map. Each cell is one ascending chain, so no licence to reorder is used. tensorop 190.9 to
  17.5; a matrix product as a map, 301 x 257 x 303, 26.4 to 1.8. Declined, with the reason in
  `blade plan`: the innermost output axis in both operands, an axis read by anything but its whole
  index, a seed other than zero, a run-time extent, a vector operand, shapes below the crossover. Not
  built: the LLVM lane, complex elements, two summed indices. Cost: about 0.4 s more g++ time in a
  program that has such a product.
- **Values.** A program with such a sum prints other last digits in the default build and under
  `BLADE_FP_REPRO=1` alone, as one with `matmul` always could; with `BLADE_FP_REPRO=1` and
  `BLADE_FP_CONTRACT=off` together all cells are equal, which is what the documented promise names.
  The raw-bit test (`blade test syrk-tile`) passes 11776 of 11776 in both builds.
- **FIXED: tiles fused inside `where repro` bodies** (G1238, partly a defect of master). The function
  carries `fp-contract=off`, the tile lives outside it and fused. In such a body the rectangular tile
  now rounds every product itself, and the triangular tiles and the packed route decline. Tests:
  math/7404, 7405.
- **OPEN: the tile starts a team too early** (G1308, G1226). 400 products of 97 x 101 x 103 on the
  idle machine: 13.0 ms on one thread, 15.6 on two, 15.7 on four. The tile gives a thread 2^18
  multiply-adds (`GEMM_GRAIN` in `blade_packed_gemm.hpp`), fitted when the products were slower. One
  size was measured: it shows that 2^18 is too few, not what the right number is. To settle it, time
  1, 2 and 4 threads at sizes from 2^19 to 2^24 multiply-adds, for `matmul` too. `run.sh teams` has the
  one size.
- **The raw-bit test took 17 to 36 s a row**, nine tenths of it on subnormal inputs in the `gram`
  section. They now stop at a million multiply-adds a shape (40 cases dropped of 11816), and the
  harness sets `OMP_WAIT_POLICY=passive`.
- **BUILT: join aggregates walk the probe once** (G1234). Every fold over an unstored equijoin walked
  the hash join's probe again; the counting pass now feeds every fold whose seed is a literal or
  absent. A 200003 x 20011 join: 9.64 to 5.85 ms. hashjoin is still a loss, about 1.3 times where it
  was 1.8.
- **BUILT: packed symmetric matrix times vector** (G1235). `y(i) = sum over j of S(i, j) * v(j)` over
  `SymIdx<2, n>` read the first half of every row through the mirror; contraction v1 now takes this
  form in functions too. 20 products at n = 2003: 90.6 to 12.8 ms, level with C or ahead.
- **PROPOSED, not landed: the same lanes for every row action** (G1239).
  `u(i) = sum over j of g(S(i, j), v(i), v(j))` with a licensed `+` still adds one written chain a
  row. `bench/micro/tiles/row_action_lanes.patch` sends it to the lanes the packed product uses: 0.44
  times the time on ten actions at n = 2003. It moves default-build values in the last place, so it
  was left out.
- **BUILT: the one-pass group aggregate in every build** (G1237, closes G71; the owner's decision).
  `BLADE_GROUP_AGG=0` still gives the old form (the CSR, a gather for each `group_by`, one pass for
  each aggregate). Ahead of both Fortran experts at both sizes; level with C for positional keys,
  behind it for dynamic keys (1.35 times at the small size, 1.04 at the large one: the C map is sized
  for the group count up front). On data that rounds, the default sums are now the repro build's, and
  both lanes agree bit for bit; a `prodsum` still differs in the last place, because its product is
  fused with the sum. Test: sql-group-by/7406. Open: a top-level grouping and `where omp` peels still
  take the CSR.
- **REFUTED or not worth building here:** `vcompress` for `compound` (1.28 to 1.22 ms on maskagg; the
  rest is page faults and the mask); laying the states of a group side by side; and, from RESULTS.md
  section 21, the KRS repack, prefix-sum segmented folds and the 4 x 4 transpose for `decompact`.

## 12. Elementwise maps and math functions

Programs: `bench/micro/math/`. `idioms.py` holds one table of 65 idioms in Blade, C and Fortran; each
program applies one kernel that stores its n cells, many times, with n = 1003 (first-level cache) and
n = 2000003 (memory). `run.sh` builds every arm, compares the answers and audits the stores.

- **BUILT: vector bodies with the scalar libm's bits** (G1240; `src/cpp/blade_vecmath.h`, rule
  `vector-math`, knob `BLADE_VECTOR_MATH`). Formalism 2.4 makes a transcendental the platform libm's
  value, so the calls carried no licence for a vector library, and one scalar call kept the whole loop
  scalar: 3 to 7 times slower than gfortran, which calls libmvec at plain `-O3`. glibc computes exp,
  log, pow, sin, cos, expm1, tanh, sinh, cosh, log10, atan and atan2 with short table-driven
  algorithms; the header does the same operations with the same fused multiply-adds, four lanes at a
  time (eight with AVX-512), and gives the scalar function's bits. Nothing links libmvec, no contract
  changes, and repro builds use them too. `blade test vector-math` compares every entry with the
  scalar function on 800,000 cells per function and run. A libm with other bits is found at program
  start, by 32 arguments a function, and the values then stay the platform's. Limits: x86-64 glibc,
  AVX2 and FMA, g++ 12 or later; elsewhere the calls stay scalar. tan, asin and acos are not covered.
  With the libm's bits sin and cos stay about 4 times behind libmvec.
- **A fault of g++ 14.2** (G1243): for a call in the `else` arm of an `if` it passes the mask of the
  `then` arm to a masked simd clone. The bodies are total and have no effects, so they do not read
  the mask. Program: `bench/micro/math/simdclone_else_mask.c`.
- **BUILT: Blade's own exp, log, sin, cos and pow** (G1245; the owner's decision). In the default
  regime these are Blade's own functions; `where repro`, `BLADE_FP_REPRO=1` and `BLADE_MATH=libm` take
  the platform libm's, with the vector bodies above. One body a function
  (`src/cpp/blade_math_body.h`), compiled at 1, 4 and 8 lanes, and the same operations in F#
  (`src/BladeMath.fs`). The constants are computed by `tools/blade-math/generate.py`; nothing is taken
  from another library. Every fused operation is written out, and a build without the instruction
  computes it in integers. Largest error against libquadmath over 60 million arguments a range: exp
  0.61 units in the last place, log 0.75, sin 0.80, cos 0.80, pow 0.63, and 0.79 for subnormal
  results. Stated bounds: 0.65, 0.8, 0.85, 0.85, 0.7, and 0.85 for subnormal results; measured, not
  proved. At 1003 cells exp and pow are ahead of libmvec and log is level; sin and cos stay 1.5 to 1.9
  times behind gcc's libmvec, which allows itself about 4 units and evaluates one polynomial where
  these evaluate two. The same hashes of all results on ARM64 (qemu) and in a Windows build
  (mingw-w64 under wine), with and without AVX2 and FMA; not checked on a real Windows or ARM64
  machine, the MSYS2 ucrt64 g++, macOS or CUDA. `docs/features/math-functions.md` is the feature page.
- **Printed values that change with Blade's own functions.** No pinned value changes (1,265 programs
  in the interpreter, examples 01 to 11 compiled). Unpinned values that do, in the last printed digits
  unless noted: intrinsics/021 `amp_sin` (it magnifies the last bit by 1e17 on purpose), 7905, 8005;
  spectra/063, 7808; sgs/004 `pr` (1.2e-32 to 0); examples/10 (`ys`, `u_ref`, `attended`,
  `attended_online`, `dev2`); examples/11, a chaotic model, where `lyapunov`, `reanalysis`,
  `error_change` and `mean_cost_after` move by up to 2.4e-11 of their size while its seven pins hold.
- **BUILT: operator chains over matrices are fused** (G1241). `a * b + c` over rank 2 was one stored
  temporary per operator: the admission of `elementwise-fusion` compared list lengths that agree at
  rank 1 alone. The pass and the map-to-map arm of `compute-elision` now admit any rank. Test:
  basic/7500. The chain is one loop now and stays about 10 ms behind C at n = 1003, as much as the
  axpy control does.
- **BUILT: the rows of a map are written in place** (G1242; `BLADE_ROW_DEST`).
  `method_for(a) <@> lambda(row) -> row * c + row(0)` made, copied and freed an array per row. The
  kernel's second body now writes the output's row: 109.4 to 34.6 ms at n = 1003, gcc 30.4. Test:
  basic/7501. Open: rows of run-time length, rank above 2, the LLVM lane.
- **BUILT for maps: Complex128 products** (G1244). libgcc's product recovers an infinity where both
  parts of the plain formula come out NaN, and the test keeps a loop scalar. A map now runs in blocks
  of 512 cells with the plain formula; the block's output is searched for a NaN, and a block that
  holds one runs again as written (the check replay of section 16, `BLADE_CHECK_REPLAY`). `-x` and
  `conj(z)` of a whole array, as an operand of a map, go into the kernel instead of being stored
  first. `w * conj(w)` at n = 1003: 106.0 to 43.4 ms; gcc and clang with `-fcx-limited-range`, which
  drops the recovery, 19.2. The search costs 15 to 21% of the small programs. Test: loops/7500.
- **PROPOSED: Complex128 folds** (G1259). `reduce(z * w, (+))` still takes eight scalar lanes with the
  exact product. By hand: 256 cells with the plain product into a buffer on the stack, the buffer
  added in four vector chains, and the fold as written if the sum is NaN: 1.8 to 0.7 ns per cell for
  `z * conj(z)`. The place is the K-lane arm of the fold emitter (`genReduceLanesKLane`); the
  condition is `nanReachesOutput`, the same as for maps.
- **PROPOSED: integer division in blocks.** x86 has no vector integer division. A division of doubles
  is exact for Int32 always, and for Int64 while both operands are at most 2^52 in size, which a block
  can check. Hand-written blocks of 512 cells with a flag and the original loop as replay: Int64
  `(i + c) / j` 48.6 to 10.2 ms (clang 29.2); Int32 57.6 to 19.9 (ifx 15.4).
- **NOT GAPS:** arithmetic on vectors, `zip` maps, `>>@` chains, floor, int-to-float conversion,
  division, `sqrt` in the C++ lane and units are within 0.02 to 0.08 ns per cell of C at n = 1003
  (about 70 ns a call for the frame and the allocation) and level at n = 2000003.
- Folds over these functions gain with no change to the fold emitters: a sum of exp(c x) 100.3 to
  27.1 ms, a Gaussian kernel sum 132.1 to 35.7 (`folds/run.sh` in the folder).

## 13. Folds

Programs: `bench/micro/folds/`. The census (`census/`) has 61 idioms, one function each, against C
(gcc 16.2 with 256 and with 512 bit vectors, clang 18) and Fortran, all with `omp simd reduction` where
Blade may reorder. Times are of the kernel call alone. Sizes: S 2003 cells or 41 x 51, M 100003 or
403 x 251, L 3000017 or 2003 x 1009. `run.sh` prints the whole table; `short/run.sh` times short folds.

Counts in the C++ lane, of 61 idioms, against the best of the five C and Fortran builds: at S 35
ahead, 14 level within 5%, 12 behind; at M 31, 18, 12; at L 3, 47, 11 (memory bound). LLVM lane, of 55:
S 12, 4, 39; M 11, 7, 37. All values agree within 1e-9.

- **BUILT: maximum and minimum folds in vectors** (G1251; `src/cpp/blade_select_fold.h`, used by both
  lanes; recogniser `CodeGenExprSupport.foldKernelPick`; knob `BLADE_PICK_FOLDS`).
  `reduce(x, lambda(a, b) -> if a > b then a else b)` ran one scalar chain, 5 to 16 times slower than
  C. The built form uses no licence: a selection returns one of the cells, never a rounded value, so
  order can show only after a NaN and in the sign of a zero result. The vector loop notes a NaN and
  then folds again after the last one; a zero is looked up. Same bits in every build over 1.6 million
  random folds. Picking a cell twice changes nothing, so the loop has no scalar ends: one unaligned
  vector covers each end, overlapping the aligned main loop. Test: loops/7601.
- **BUILT: argmax and argmin as a search** (G1252). The library folds the pair (value, place), 10 to
  22 times slower than C, and the LLVM lane refused it. A fold whose kernel picks a whole tuple by one
  component is a search: the place first, in vectors, then the map's tuple at that one place. Tests:
  loops/7601, functions/7605.
- **BUILT: folds over several axes** (G1253). `reduce(A, (+), axes = 2)` was a scalar nest written by
  the type checker. It now goes through the fused fold; over dense arrays read cell by cell the levels
  are one sweep of the pool. 4 to 11 times faster. Test: loops/7602.
- **BUILT: 32 chains to a fold** (G1254, G1215; `blade_fold::terms`, knob `BLADE_FOLD_TERMS`). g++
  gives an `omp simd reduction` one vector accumulator. The runtime keeps 32 chains over a fixed inner
  loop, which g++ turns into four 64-byte vectors; 16 chains under 128 terms. Row reads and data
  pointers are taken out of the loop, because g++ otherwise reads contiguous rows with gathers.
  Several folds in one pass keep their own 32 chains each in one loop, sums beside maxima. Folding
  each leg over blocks of 512 cells was 3 times slower: refuted. Tests: loops/7602,
  sibling-folds/7603.
- **BUILT: row folds** (G1255; `blade_fold::rows`): eight rows at once, a vector of chains each. 403 x
  251: 22100 to 10600 ns; clang's C 8560.
- **BUILT: column folds** (G1256, C++ lane; knob `BLADE_COLUMN_FOLDS`).
  `reduce(transpose(A, [0, 1]), (+))` built the transpose. Each column is one chain, so the loops may
  change places: the outputs take one step per row, four rows a pass, and it holds under `where repro`
  too. Test: functions/7604.
- **FIXED: `prodsum` in a `where repro` function was reordered** (G1250, a defect of master), in both
  lanes; the LLVM lane also rounded once where such a function demands two roundings.
- **BUILT: a `where repro` fold no longer pays a call per cell** (G1257). Inside a function with the
  same attribute a kernel that is one operation is written out. Test: functions/7600.
- **BUILT: `any`, `all`, `mean` of an expression** (G1258; knob `BLADE_CALL_ELIDE`). `any(x > 2.0)` and
  `mean(a * b)` stored their argument, then called a function that folds it. A function that is one
  fold of its parameter and arithmetic is now written over the map, and a fold with `||` or `&&` stops
  at the block that decides it. Test: functions/7605.
- **FIXED: short folds of cells written just before** (G1249, a loss the branch made). A short map
  stores 32 bytes at a time; the fold read 64 bytes at a time, and a load that spans two stores still
  under way waits. For a length known to be under 128, sums and joins now use 16 chains in 32-byte
  vectors, and maxima 32-byte vectors from the array's own start. A sum over 45 cells: 34.2 ms on the
  baseline, 12.9 now.
- **FIXED: the eight-row fold ran scalar in the measured build** (G1207). A shared pragma took its
  width from a name that means the number of chains in `rows`, so it asked for one lane. `omp-reduce`
  now counts packed and scalar additions in the assembly, because a plan line cannot see such a fault.
  rowsum, master / measured build / fixed: 23.1 / 32.7 / 10.8 us; matvec 34.5 / 58.3 / 11.1.
- **Where Blade is ahead of the best C, and why.** (a) Knowledge a C compiler cannot have from the
  loop: a pick is idempotent, a tuple is picked by one component, an array argument is read by one
  fold only. (b) Knowledge it could have but does not use: a dense array of two axes is one run of
  cells. (c) Tuning only: the number and width of accumulators. (c) is most of the sum rows, and a C
  programmer who writes 32 accumulators by hand gets it too.
- **OPEN:** a sum of row sums written as two nested folds stays two folds, 1.06 to 1.15 of master
  (G1208; proposed: fold both axes at once where both folds are the same builtin). A few cells made in
  a `let rec` step and folded there are stored in the C++ lane, because compute elision does not look
  into a recurrence's step (G1248). Row folds of Float32 and maxima on rows of about 50 cells; column
  folds of a matrix that fits the first cache (2.5 times the best C at S); folds in threaded chunks
  keep the one-accumulator form; `any` and `all` in the LLVM lane still store the mask; a sum joined
  with a minimum and a maximum in one body takes two passes.
- **NOT GAPS:** `dot` and `norm2`, scans (`cumsum`, `let rec`: every compiler runs them scalar),
  ordered recurrences, every fold at size L once it is vector code.

## 14. Whole programs

Programs: `bench/micro/programs/`. They are cut from `examples/`, with the parts that print or read
files left out, against C written for the purpose. What counts as an output is the printed scalars;
`l96` and `lyap` read their whole trajectories afterwards and both sides store them, the others read
only the last rows and both sides keep two levels.

| program | what it is | baseline | after the review | best C | after / C |
|---|---|---|---|---|---|
| `l96` | Lorenz-96, RK4 from functions of functions, 40 sites x 60000 steps (examples/11) | 25.4 | 11.8 | 11.9 | 1.0 |
| `burgers` | DNS on 1200 points x 4000 steps, filter, regression, two LES runs (examples/08) | 28.8 | 14.7 | 14.4 | 1.02 |
| `heat` | fixed ends written as an `if`, 4001 cells x 2000 steps | 5.32 | 2.78 | 2.1 | 1.3 |
| `qg` | pseudo-spectral vorticity, AB3 state as a stack, 64 x 64 x 1500 (examples/09) | 274 | 168 | 203 | 0.83 |
| `cg` | conjugate gradients on 150 x 150, a guarded `let rec` over a stacked state | 200 s | 24.5 | 10.9 | 2.3 |
| `lyap` | 40 tangent vectors by `ad.jvp`, Gram-Schmidt every step, 3000 steps (examples/11) | 358 | 280 | 81 | 3.4 |
| `nbody` | 150 bodies x 400 steps, a parameter struct, tuples of arrays | 25.7 | 26.5 | 15.0 | 1.8 |

`qg` is faster than the C that runs the same five transforms a step, and slower than a C that packs two
real transforms into one (134 ms, another algorithm). `lyap` is the team's own build, before the other
subjects' work was merged. The idle-machine figures are in section 1: conjugate gradient 3.1 and 2.7
times C's time, N-body 1.7, Lyapunov vectors 1.6 (G1266).

Free already, seen in the emitted text: calls with array arguments and small array results, a step's
row written in place, two-level storage of an unguarded recursion, units, named axes, tuples of
numbers, lambdas.

- **BUILT: periodic neighbours and conditions on the index** (G1260; `src/OptimizeWrapSplit.fs`, rule
  `wrap-split v1`, knob `BLADE_WRAP_SPLIT`). `x((i + 1) % n)` is how the language writes a periodic
  neighbour, and the remainder keeps g++ from vectorizing. The pass cuts the innermost loop of a map
  where a remainder or a comparison of its counter changes: the long interior reads `x(i + 1)`, the
  cells at the ends keep the kernel as written. Same cells, same order, same bits; both compiled
  lanes; it looks at the final IR, so the kernels `ad.jvp` makes are covered. `l96` 26.2 to 11.2 ms,
  `burgers` 29.1 to 14.9, `lyap` 351 to 274, `heat` 5.32 to 2.78. Declines: an offset or a modulus
  that is no literal and no module constant, a run-time length, a loop or a write in the kernel, a
  fold, a threaded loop with more than one long stretch, a triangle's level, fused maps, a kernel of
  more than 4000 nodes in all copies, no long stretch (`i % 2`). Removing the range check alone gains
  nothing.
- **BUILT: a guarded recursion keeps a ring** (G1261; `src/OptimizeGuardRing.fs`, rule
  `guard-ring v1`, under `BLADE_REC_WINDOW`). A `let rec` with a `while` guard that is read at its
  last row allocated the whole budget, filled it with zeros and copied the frozen row into every row
  behind the stop: 324 MB for `cg`. It now keeps K + 1 rows and freezes only those. An IR rewrite,
  every lane.
- **BUILT: a step that ends in `stack(..)`** (G1262; rule `row-dest v1`, now for maps too) copied
  every field twice, into the stack and into the trajectory. A step function that ends in a stack now
  fills the caller's row, and a stack written in the loop itself is taken apart: each field goes to
  its own place. `qg` 277 to 262 ms. In a step function the fields are still copied once.
- **BUILT: a scalar factor with a sum over two axes is computed once** (G1264).
  `r + (dot2(r, r) / rr) * p` with `dot2 = reduce(a * b, (+), axes = 2)`: the hoist left the factor in
  the kernel, because it took every assignment for a write and a fold over several axes is a nest
  with a running sum. `writesOnlyInside` (OptimizeAnalysis) tells a value's assignments to its own
  names from a write. `cg`: 200 s of processor time to 0.29 s by this alone.
- **BUILT, one step short for `nbody`: a kernel that reads a struct's field** (G1263) counted as one
  that may fail, so a named map read by one fold was stored. The totality check knows a field access
  now. The pair forces of `nbody` are an array of tuples, and the check refuses a tuple too; with the
  fold written in place `nbody` takes 22.2 ms and not 31.7. PROPOSED: admit tuples of numbers, after
  an audit of the readers of `IRTotality.walk` that expect one number a cell.
- **A 512-bit request kept a loop scalar when its kernel has a `let`** (G1265, a loss the branch
  made). A `let` in a kernel is rendered as an immediately called lambda that takes the counter's
  address, and under `omp simd simdlen(8)` g++ 14 gives up. The width rule now declines such a kernel
  (G1287 is the gain it leaves).
- **What is left in `cg`:** three copies `let x = prefix(n - 1, 0)` and six temporaries a step that
  are freed when the function returns, and the inner product through a stored array.
- **REFUTED:** hoisting work in a mapped body that does not depend on the element (the primal stages
  inside 40 tangents): sharing them gains 9 percent in the C port, not worth an interprocedural pass.
- **Seen on the way:** `lyap.blade` (90 lines, one `ad.jvp`) takes 35 to 40 CPU-seconds in the type
  checker, and `examples/11` takes 46; no other program here takes more than 4.

## 15. Library functions

Programs: `bench/micro/library/`, in five folders: `relational/` (compound indexes, table domains,
band arrays, grouping, `unique`, sort), `linalg/` (solvers, packed and symmetric forms, `gram_apply`),
`transforms/`, `ad/` and `rng/`. Each program has a C twin and some a Fortran one; `run.sh` and
`measure.py` at the top build and time them. Kernel only: inputs are built before the clock starts.
The C forces its named arrays to be stored (`keep()` in `ci.h`); clang had removed them at first, which
changed three ratios.

Before the review, against the best C (Blade's time over C's): a loop over `range<CompoundIdx<m>>` 54,
a table-enumerated domain walked in a kernel 63, `compound(g, m)` of a 6M grid 52, `group_keys(k1, k2)`
over 3M rows 49, a fold over a band array 17, `m.inv` and `m.det` of a 3 x 3 in a kernel 17, `ad.jvp`
of a least-squares loss 6.4, a variance per group 3.5, `m.lu` and one solve at n = 1003 2.3, a median
per group 2.3, `unique` / `intersect` / `union` 2.2, `ad.grad` of a recurrence 2.0, `gram_apply` 1.7,
`sort` of 3M floats against a radix sort 1.4. At par: packed triangles, `decompact`, `uniform` and
`uniform_at`.

| program | before | after | best C or Fortran of that run |
|---|---|---|---|
| `cmpd2` (`compound` of a grid, map, fold) | 1310 | 33.3 | 28.4 |
| `cmpdkey` (loop over a compound index) | 140.9 | 7.9 | 3.3 |
| `tabdom` (table domain in a kernel) | 926 | 17.0 | 14.7 |
| `bandmv` (fold over a band array) | 41.3 | 2.8 | 2.3 |
| `grp2k` (two group keys) | 1435 | 96.4 | 29.4 |
| `grpdyn` (variance per group) | 102.2 | 69.9 | 28.0 |
| `uniq` | 219.8 | 102.7 | 104.0 |

- **BUILT: a compound index is the mask's bits** (G1270). `compound_index_t<k>` built a hash map from
  tuple to rank and a table of all kept tuples. The set is a mask over the full grid, so the rank of
  a cell is the number of kept cells before it: one bit a cell and one count per 64 cells answer it
  with two loads and a popcount. The tuple table is built only when something reads it.
- **BUILT: one flat table for the relational operations** (G1271; `src/cpp/blade_first_index.hpp`:
  open addressing, 16-byte slots, the distinct keys in first-occurrence order). `group_keys` with a
  dynamic key probed a node-based map about five times a row; `unique`, `intersect` and `union` made
  two passes. Now the table is asked once a row. `SparseIdx` keys and `EnumIdx` lookups use it too.
  What is left against C in `grp2k` and `grpdyn` is the permutation and the gather: C adds straight
  into the groups, which is the one-pass aggregate of section 11, and that does not cover two keys or
  a variance.
- **BUILT: a key set known at compile time is built once** (G1272). The table is `static` per site
  and shared; a closed-form domain hands over one run per outer prefix instead of 16 bytes a cell.
- **BUILT: a domain array read at the coordinates of the walk is read by position** (G1273; rule
  `walked-reads`). `b((i, j))` in a loop over the array's own domain checked the prefix, loaded the
  row's run and checked `j`, per cell. The fold now goes row by row with a row pointer above the
  innermost run. Open: keys known only at run time, and `CompoundIdx` (7.1 to 5.9 ms on `cmpdkey` by
  hand).
- **FIXED: the interpreter's `group_keys`** (G1275) took -0.0 and +0.0 as two keys and joined several
  string keys without a separator.
- **PROPOSED: fuse the reverse sweep** (G1276). `ad.grad` of an elementwise loss makes 8 passes over
  arrays of the size of the input, four of them temporary, and evaluates `exp` again in the sweep.
  One fused loop with the temporaries as scalars: 43.2 to 12.1 ms by hand. It needs an IR pass over
  the loops of a synthesized derivative: adjacent loops of one range in which every array that one
  writes and another touches is read and written at the loop's own index. It adds in the same order,
  so it holds under repro. The sweep of a recurrence also stores the whole trajectory a second time.
- **OPEN:** `ad.grad` refuses a fold inside a map's kernel and an outer-product map above 65536 cells
  (G1277); a median per group sorts a permutation with two allocations a group (G1278); `m.inv` of a
  singular matrix names no source line in compiled code (G1206, older than the review).

### Native bodies for the dense solvers and the transforms (G1274)

Decided by the owner on 2026-12-26: landed, on by default, as a stopgap. `m.inv`, `m.det`,
`m.cholesky`, `m.qr`, `sp.fft`, `sp.ifft`, `sp.fft2` and `sp.ifft2` are Blade functions that the
elaborators write; `m.lu`, `m.lu_solve` and `m.solve` are loops the C++ emitter writes. A licensed C++
build without LAPACK now calls a C++ body of the runtime in their place (`src/cpp/blade_dense.hpp`,
`src/cpp/blade_fft.hpp`). The source stays the definition: the interpreter, the LLVM lane and
`BLADE_FP_REPRO=1` run it, and `BLADE_NATIVE_BODIES=0` compiles it everywhere. A `where repro` function
keeps the source of the `lu`, `lu_solve` and `solve` in its body; `inv`, `det`, `cholesky`, `qr` and
the transforms are functions a body calls, and `where repro` is not transitive (formalism 2.4), so
called from such a function they still run the native body.

| program | source | native | best of C and OpenBLAS |
|---|---|---|---|
| `lu` and one solve, n = 1003 | 107.8 | 16.9 | 48.4 |
| `det`, n = 1003 | 106.1 | 16.4 | 48.4 |
| `inv` | 129.8 | 10.5 | 9.2 (OpenBLAS) |
| `chol` | 46.7 | 14.5 | 12.7 (OpenBLAS) |
| `qr` | 67.2 | 26.6 | 10.8 (OpenBLAS) |
| `small3`, `inv` and `det` of 3 x 3 in a kernel | 37.7 | 12.2 | 4.8 (closed formula, no pivoting) |
| `smallsolve`, 6 x 6 in a kernel | 31.4 | 24.8 | 27.5 |
| `fft1`, 301 real transforms of 4096 | 19.4 | 5.4 | 5.5 |

The range proofs of section 9 had already shrunk the gap in the sources: `det` 238 to 106 ms, `chol`
126 to 47, `qr` 120 to 67.

- **The two definitions pick the same pivots, in one build.** The native body divides where the
  source divides and does every cell's operations in the source's order, block by block: over 6500
  random matrices of each of three kinds (uniform reals, integers 0 to 9, thirds with many near-ties
  and many singular) no bit differs. The first version multiplied by the pivot's reciprocal and picked
  other pivots in up to 281 of 13150.
- **To the bit:** `lu` (factors, pivots and refusals), and `lu_solve(lu(A), b)` against `solve(A, b)`
  in each form. **To rounding** (1e-13 relative or better): `lu_solve`, `solve` against the source
  form, `det`, `inv`, `cholesky`, `qr` and the transforms. A refusal is one report in both forms, with
  the source's code, text and line. `cholesky` could refuse (BL8008) a matrix that is semidefinite to
  the last digit where its source does not, or the other way round.
- **Older than the native bodies:** a build that fuses multiply and add and one that does not round
  differently, and the source form itself then picks other pivots (3 of 1500 integer matrices at
  n = 30). LAPACK routing has the same property.
- **What the source of LU loses.** As emitted, every one of the 1003 steps walks the whole trailing
  matrix, 8 MB, to do one multiply-add per cell: 108.0 ms. Cut into strips of 48 columns: 64.8. Strips
  with the update on the register tile: 14.9. Nothing is lost in how a cell is read.
- **The design without a second definition** (G1279). Write the blocked algorithm in the source and
  give Blade the one operation it lacks, a contraction subtracted in place from a block of a `mut`
  array:

  ```
  W(e..n, e..n) -= m.matmul(W(e..n, k..e), W(k..e, e..n))     // not Blade today
  ```

  Evaluate the right side from the old cells, then write the block; the three blocks share a border
  and no cell, which the checker proves from the shared bound `e`. Missing today: a block as a place
  (`v(1..4)` is refused with BL4003, `subset` is always a copy, and a `subset` on the left of `=`
  passes `blade check` and is refused by the back end with BL7004); bounds known only at run time
  (`subset` folds its bounds at compile time, BL4004); a tile that subtracts into its destination; a
  loop over strips. An estimate, not a measurement: 1000 to 1500 lines of compiler plus tests, and
  about 200 lines of blocked sources in `MathDecls.fs`. `qr` needs a second form, and the transforms
  are not helped: they need twiddle tables made once per length and butterflies in place. The native
  bodies then come out by deleting two headers and the arms behind one switch, except the transforms'.
- **What keeps the two definitions from drifting:** math/7809 and spectra/7810 (random matrices and
  signals at the sizes where the native code changes shape, pinned to the source's values, every lane
  held to them); math/7811 (the same for the LLVM lane); math/7807 and spectra/7808 (results put back
  into the equation that defines them); `LapackTests`. Not covered: Float32 at random, matrices with
  near-ties, refusals at the edge of singular.
- **The LLVM lane** compiles `det`, `cholesky` and `qr` from the source and refuses every program
  with `lu`, `lu_solve`, `inv`, `solve` or a transform, which then runs through the C++ lane. For
  those routines no test compares the LLVM lane's own code with anything.

## 16. Vector width and loops that can stop

Programs: `bench/micro/vectors/` (`run.sh` prints its tables). Ratios in this section are new over
old, so below 1 is faster.

- **BUILT: the vector width is chosen loop by loop** (G1280; rule `vector-width v1`, knobs
  `BLADE_VECTOR_WIDTH`, `BLADE_IVDEP_WIDE`). Under `-march=native` g++ prefers 256-bit vectors on this
  CPU. The flag `-mprefer-vector-width=512` helps most kernels and made tensorop 1.75 times slower,
  so the generator asks loop by loop, with `omp simd simdlen(n)`. Rule: maps only; a literal length
  of 64 cells or more; unit-stride reads; no check that may fail; no library function without an
  8-lane form; no `let` in the kernel. Taken on targets with AVX512-BF16; only Emerald Rapids is
  measured. dot 0.76, saxpy 0.77, fusedchain 0.77, onepass 0.78, stencil 0.82, twofir 0.85; tensorop
  and recur 1.00. At 7 cells the wide form loses up to 36%; from 29 cells on it never lost more than
  6%. With the 64-byte alignment of section 19 the gain in the first-level cache doubles. The math
  functions with an 8-lane form are admitted: exp 0.68, sin 0.69 at 1003 cells, same bits.
  **Rivals must get the same width** (`-mprefer-vector-width=512`, ifx `-qopt-zmm-usage=high`):
  against them this closes a gap and is no win.
- **BUILT: check replay** (G1281; rule `check-replay v1`, knob `BLADE_CHECK_REPLAY`). A run-time
  check leaves the loop when it fails, so a loop with `Int64(floor(x))` or an integer division by a
  variable stayed scalar. The map now runs in blocks of 512 cells with quiet twins that set a flag; a
  flagged block runs again as written, so the first failing cell stays the one reported
  (failure-contract/7902). The twin of Int64 `/` divides Float64, which is exact up to 2^52. Int64
  division over 1003 cells: 13.37 to 2.97 ms; gcc 13.4, clang 10.6. Covers flat and rank-1 maps; not
  the inner loop of a nest of several axes, folds, unsigned `/` and `%`, an unproven index. The LLVM
  lane has its own form under the same gate (section 17).
- **OPEN** (G1282): where every block is flagged (dividends past 2^53) each block runs twice, an 18%
  loss. A counter that gives up after a few flagged blocks would bound it.
- **Pointers left inside fold loops** (G1283). Where a fold reads an array through a wrapper, the
  pointer is loaded in the loop; g++ then gathers contiguous cells and keeps the accumulator on the
  stack. One hoisted pointer by hand: matvec 73.3 to 26.5 ms. Built with the folds of section 13 for
  one-level folds.
- **g++ 16.2 against 14.2.** Slower on four of 22 kernels: gram 2.45, comoment3 2.14, antisym 1.88
  (the tile's memcpy of 64-byte vectors, fixed in section 11), and band 1.39 from
  `-fno-tree-forwprop`, the guard against wrong values of gap G780 (G1284). The guard is still
  needed: G780 was reproduced on 16.2 and no fixed release is known. With the new band code the two
  compilers are level.
- **BUILT: transpose by destination rows** (G1286; knob `BLADE_DIRECT_ROWS`, plan rule `direct-rows`,
  C++ lane). Every rank-2 transpose was copied cell by cell in source order through both row tables,
  all scalar. A matrix of 8 or more source rows is now copied by destination rows through the two
  pools, 256 source rows at a time: contiguous writes, reads at one stride. 203 x 157, 1001 times:
  26.3 to 8.6 ms. Under 8 rows the old form is faster and is kept. An 8 x 8 kernel in registers is
  about twice as fast again at 40 x 40 and slower from 61 x 101 up; not built.
- **PROPOSED: kernels with a `let` at 512 bits** (G1287). The width rule declines all of them since
  the fault of section 14. Polynomials of a `let` gained 0.86 to 0.88 before it. What to do: write the
  kernel's lets as statements of the loop body, as the recurrence loops do, instead of a lambda.
- **Why loops did not vectorize.** g++ 14.2's reports over 156 emitted programs: 1234 loops were
  vectorized. The report is a poor guide to causes: g++ tries a loop at several vector sizes and
  prints one reason only, and the largest group ("no vector type for a statement", 252 loops) is
  mostly loops of fewer than 16 cells. Groups whose reason means something: 87 loops with a branch
  that leaves the loop, mostly a run-time check; 76 whose base address comes from a row table; 43
  with a call that may write memory. `firstreason.py` takes the first reason g++ gives.
- **REFUTED: flags.** Over twenty kernels, `-flto`, `-static`,
  `-fvisibility=hidden -fno-semantic-interposition -fno-plt`, `-falign-loops=64 -falign-functions=64`
  and `-ffinite-math-only -fno-signed-zeros` all stay within 0.94 to 1.07. `-funroll-loops` makes
  tensorop 2.20 times slower: do not use. `-O2` is up to 3.5 times slower. Of Ubuntu's hardening only
  `_FORTIFY_SOURCE` costs anything (5 to 8% on the three tile kernels, through memcpy). Run-time
  overlap checks, telling g++ that cells are aligned, and module constants as `static constexpr`:
  nothing. Profile-guided builds and clang as the C++ back end were not tried.
- **OPEN: `-fwrapv`.** Without it dot, saxpy, fusedchain and onepass ran at 0.83 to 0.86; the
  difference is sign handling of `%` in the input generator, which section 18 removes by other means.
  The flag was not measured again afterwards.
- **REFUTED as a cause: complex arithmetic in the quasi-geostrophic program.** 78 loops that copy
  Complex128 cells stay scalar, and a profile shows they are cold. Where the time of `qg` goes, by
  hand edits each on top of the one before (`qg/edit.py`): baseline 280.1 ms; without the 476 range
  checks 253.4; the AB3 sum as one loop instead of six 244.1; with the runtime headers of section 19
  187.7; a C with split real and imaginary parts and radix 4, 148.7.
- **The compiler is not slower:** `blade emit` of examples/11 takes the same CPU time before and
  after.

### Proposal: dense arrays without a row table (G1285)

Nothing here is built; it is for the owner. The C++ lane stores a rank-2 array as one pool of cells
plus a table with one pointer per row, and reads a cell as `A[i][j]`. The LLVM lane has no table. For
reads a dense rectangular array does not need it: every cell is in one pool in row-major order, so
the row is at `base + i * stride`.

What the table costs, by hand edits of the emitted C++:

| program | table | without | what changed |
|---|---|---|---|
| pm50_stride, 6,000,011 rows of 1 cell | 100.7 ms | 60.3 | the table is not built or read |
| the same, only the reads changed | 100.7 | 91.1 | the table is still built (48 MB) |
| pairkernel with a vector exp | 37.1 | 13.7 | the loop over rows becomes a vector loop |
| tensorop, 256-bit vectors | 188.5 | 198.8 | flat is slower, cause not known |
| tensorop, 512-bit vectors | 330.1 | 188.5 | with the table g++ gathers across rows |
| stencil, rows of 2003 | 16.8 | 16.8 | nothing to gain on long rows |

The cost appears in three places: a vector loop that runs over a table axis (g++ sees a pointer load
per step, knows no stride, and stays scalar or gathers); arrays with many short rows (8 bytes per row,
built and read); small matrices, where the cells and the table are two blocks (gap G687). In 152
emitted programs, 119 of 2398 innermost loops index a row table with their own loop variable.
`docs/plans/plan-static-array-erasure.md` measured the same change as worth nothing and is right about
what it measured: long rows.

What would change: a type for dense arrays whose `data` is a small value in place of `T**`:

```cpp
template<class T> struct Rows { T* base; size_t stride; T* operator[](size_t i) const { return base + i * stride; } };
```

`A[i][j]` and `A.data[i]` keep their spelling, so loops do not change; the prototypes `flat.py` and
`flat3.py` did exactly this and all printed values stayed the same. The index types decide: every axis
plain, rank 1, no symmetry, no dependence on another axis, no halo window (`isPlainDenseAxis`). Packed
symmetric and antisymmetric, orbit, ragged and grouped arrays keep the table. So must the window of a
streamed source, which is dense by its type but not in memory: only the window's rows are set. Until
that has a base moved back by the window's start, or its own type, the type alone cannot decide, and
that is the main open point of the design. The runtime's `allocate`, `deallocate` and `pool_base` need
a dense form, and the LAPACK, linalg and tile headers a flat overload.

Risks: a producer of row tables not found (the sites were read, not run); a rank-2 view of a rank-3
array must carry its strides; tensorop was 5% slower at 256 bits; many harness tests pin emitted text;
CUDA is untested.

Stages, each of which can land alone: one function in the generators that names an array's C++ type
from its index types; flat overloads in the runtime headers; the dense type for locals that never
leave their function, behind a switch; parameters, results and struct fields; the streamed window.

Recommendation: the direct rows of section 10 and the hoisting of section 13 already take the measured
losses in loops at little risk. Decide on the representation for its memory (many short rows) and for
small matrices, not for loop speed.

## 17. The LLVM lane

Programs: `bench/micro/llvm/` (23 small programs; `run.sh` rebuilds and prints the tables, with
`PERF_BASE=<baseline compiler>` for the "before" columns and `ARMS=...` to leave out one change at a
time). Serial; clang 18.1.3 and g++ 14.2.

Over 47 programs (24 bench kernels and the 23 here), against the C++ lane of the same baseline: before
the review the lane's median was 0.97 of the C++ lane's time, but it was behind by more than 3% on 13
programs, by up to 5.5 times. After: median 0.86, and behind on three. The lane refuses `hashjoin` and
`math.matmul`. Stores were read in the optimized IR where the lane wins by more than a third:
`pm56_member_small` does not store `set` (11 cells, folded to constants), so its ratio is that of a
checksum-only program.

- **BUILT: 512-bit vectors** (G1295). `BLADE_VECTOR_WIDTH` is one knob for both lanes; `auto` takes
  512 bits on a target with AVX512-BF16. This lane takes them for the whole program, the C++ lane loop
  by loop, because here an array is one block with a known stride and tensorop gains (0.92) where g++
  gathers across rows. A `.ll` file takes no `-mprefer-vector-width`, so the lane takes the tuning
  feature `prefer-256-bit` off instead. Over 39 programs 512 bits were faster on 36: recur 0.65,
  onepass 0.82, dot 0.83.
- **BUILT: calls that were opaque** (G1290, G1291). The lane's runtime is a C object of its own, so
  every call into it, and into libm, ended vectorization. `sqrt`, `floor`, `ceil` and `abs` are now
  LLVM's intrinsics (f32map 1.27 to 0.66 ms); literal powers are products in the source's order
  (powlit 7.32 to 1.01); integer division has a body in the module (pm56_mask 27.5 to 11.5); the hash
  probe and the membership test are C (`src/cpp/blade_llvm_inline.c`) compiled to bitcode and linked
  into the module before clang optimizes it.
- **BUILT: check replay** (G1292; rule `check-replay`, knob `BLADE_CHECK_REPLAY`). A cell that
  converts a float to an integer, or that indexes with a value nothing bounds, can stop the program,
  and the branch out of the loop keeps it scalar. A Blade kernel is pure, and the cells before the
  bad one are written to storage that nobody will read, so the loop is written twice: first a copy
  that only notes a failure, then, if there was one, the loop as it was, which finds the same cell
  and prints the same message. A C compiler cannot do this, because it cannot know that the earlier
  stores are unobservable. toint 1.85 to 1.09 ms, pm51_gather 120 to 83, band 5.38 to 2.42. It
  declines when the loop reads the storage it writes, writes storage it did not allocate, or calls
  anything that is not a function of its arguments. The C++ lane's form (section 16) has blocks and
  the division and lacks unproven indexes.
- **Built, landed, REFUTED and taken out: a loop note for sums over short rows** (G1293, G1299). LLVM
  unrolls a loop of a small known length completely before it looks for loops to vectorize. The note
  `llvm.loop.unroll.disable` gained 0.58 to 0.94 on rows of 17 to 61 cells, and was wrong twice: it
  also stops interleaving, so a long sum ran on one accumulator (norm of 100003 cells 5.8 to 16.3 us);
  and where the cells are a small array made in the same step, complete unrolling keeps them in
  registers, and with the note they went through memory (a 45-cell sum 6.3 to 41.6 ms). The two cases
  look alike in the emitted loop and the loss is larger than the gain. The lesson for the method: the
  test programs had rows up to 203 cells inside large matrices, and then only arrays of millions;
  lengths near 1000 in the cache, and short arrays made inside a loop, were missing. `rows.py` and
  `temps.py` cover them now.
- **BUILT: one loop over a whole array** (G1294). `a * c + b` on a 59 x 17 array: 179 ms before, 26.5
  with `-enable-loop-flatten`; the C++ lane 45.0. The pass is stock LLVM and off by default; it
  applies because the lane's arrays are one block. For the C++ lane this needs the flat storage of
  section 16.
- **BUILT: a recurrence's front says its cells are independent** (`llvm.loop.parallel_accesses`):
  edit distance 30 x 4,000,000, 132 to 109 ms; the C++ lane 60 (G1224 stays open at 1.8 times).
- **REFUTED as a gain:** `noalias`, TBAA and scoped alias metadata (after inlining clang emits a
  run-time overlap check in one of 43 programs; the allocator's `noalias` result is enough); `nsw` and
  `nuw`.
- **The clang version.** The same IR under clang 23.1.7 against 18.1.3 is level within 3% on 37 of 39
  programs. What the lane says is worth more than the version.
- **BUILT: vector math** (G1240) on the functions of section 12. A call names its vector forms and
  the loop vectorizer does the rest: pairkernel 37.8 to 13.6 ms, sinmap 13.8 to 5.89, haloadjoint
  62.8 to 23.1. libmvec is never used: its functions have the same names and other bits, so the forms
  are declared only where the target has them and all of those are defined in the object linked in.
  The call must not carry `nobuiltin`, or clang's vectorizer ignores the vector forms.
- **PROPOSED: threads** (G1296). The lane has none. Because every local is a stack slot, a parallel
  loop can be cut out as text: the loop's lines become a function of (context, first, last), and
  libgomp's `GOMP_parallel` starts the team, as g++'s own code does. Blockers: the shim's allocator
  is a plain global, the shadow-frame stack is a global, and a fault inside a team must stop the
  program once. About 600 lines; not built.
- **PROPOSED: which lane for which program.** The lane refuses at least 11 of the 13 example programs
  and at least 24% of a corpus sample (sorts, guards, structs, segments, files, complex numbers,
  stacks, rows returned by a kernel). Where it runs it is level with or faster than g++ on 44 of 47
  serial programs, and it compiles faster. It has no threads. So it is not ready to be the default,
  but the choice could be made per program: LLVM when clang is there, the lane accepts the program
  and the build has one thread. Against it: two compilers in the default path mean two sets of last
  digits in licensed folds, and clang is one more thing to install. The owner decides.
- **PROPOSED: check replay once, in the shared IR** (G1298). It exists twice, each time as a pass over
  emitted text: the C++ lane's swaps names in the C++ it has written, the LLVM lane's reads IR lines
  with regular expressions and relies on the emitter's label names. Both are safe (a loop that does
  not look as expected keeps its checks), but a renamed label switches the pass off without a sound,
  and the two lanes admit different loops. One transformation would need: a mode on each check,
  *stop* or *note*, where *note* yields a stated value and sets a flag (the interpreter only ever
  sees *stop*); a node `replayed(block, noted body, body)`; the admission test once, from the effect
  analysis; two renderings, which both exist; and a place in the pipeline after fusion and inlining,
  which is the hard part, because the innermost loop of a fused nest exists only in the emitters, so
  the pass must attach its decision to the apply or fold as a plan. A guess at the size: 300 to 400
  lines for the plan and the admission, less than 100 in each lane, and both text passes go. Lost at
  first: replay in loops the emitters make on their own.
- **OPEN** (G1297, G1236): `math.matmul`, `mode_product` and products written as maps on the C tile
  core, as `gram` is; the matcher of section 11 needs only its code generator argument loosened, and
  the lane a gemm entry in `blade_llvm_tiles.c`. Small arrays returned in a tuple go to the caller's
  frame in the C++ lane only.

## 18. Threads

Programs: `bench/micro/threads/`.

`run.sh` prints four builds side by side: serial and threaded, by the baseline compiler and by the one
under test. Every ratio in this section is Blade against Blade. "One thread" is `OMP_NUM_THREADS=1`.
Numbers for 2 and 4 threads were taken while other work ran on the machine and are indicative only,
except where the text says "idle machine". `touched.py` reads each program's peak memory and page
faults: the four builds touch the same memory in every kernel but `licensed_step`, where the
difference is the finding.

- **BUILT: sign-free division** (G1300; rule `sign-free-division`,
  `OptimizeRanges.markSignFreeModule`, knob `BLADE_SIGN_FREE_DIVISION`). The threaded build at one
  thread lost 5 to 68 percent, and the loss is in the benchmarks' input fill, not in their kernels.
  The fill is a threaded map that hashes its index with seven `%` and `/` by powers of two. Serial g++
  knows that the index is in [0, N), so `x % 2^31` is one `and`. The body of a parallel loop is
  compiled as a function of its own, where the bounds of the loop and the values of captured integers
  are unknown, and each `%` becomes a compare, two masks, an add and a subtract. Where the range
  analysis of section 9 proves the dividend of a `/` or `%` by a positive literal non-negative, the
  node is marked and the C++ and LLVM lanes divide unsigned. It states nothing to g++ that g++ would
  have to believe. The mark is on the node's `SrcLoc` and takes part in the equality of nodes, so a
  proved division is never merged with an unproved one of the same text. Programs with this shape:
  any `where omp` map or fold with an integer `/` or `%` on its index (a hash, a checkerboard, a block
  number, a calendar). Threaded over serial, same compiler, before and after: fusedchain 1.68 to
  1.03, dot 1.62 to 1.00, saxpy 1.47 to 1.01, onepass 1.45 to 0.99, stencil 1.28 to 0.99, twofir 1.25
  to 1.02. Test: loops/8100. Refuted alternatives: `__builtin_unreachable` on the counter alone (it
  repairs three kernels of six), `omp parallel for simd`, a literal seed.
- **FIXED** (G1301): the literal of `x32 % 5` reached the generators as `Int32(5)`, which no lane took
  for a literal, so every Int32 division by a literal called the checked helper. Test:
  numeric-widths/8105.
- **BUILT: `collapse` leaves the innermost loop to the vectorizer** (G1302;
  `CodeGenLoopNest.genNestPragma`, knob `BLADE_COLLAPSE_ROWS`). `where omp(x: 1, y: 1)` on a 2-D map
  emitted `collapse(2)`, and g++ does not vectorize a collapsed loop. When the levels outside the
  innermost one have at least 128 iterations by their literal extents, only they are threaded. Fewer,
  or run-time extents, keep the whole collapse. An outer product over 1501 x 2003 cells: 1.46 times
  the serial build before, 1.02 after. Test: loops/8101.
- **BUILT: a threaded builtin fold no longer gathers** (G1303). Inside the parallel region the array
  is a struct behind a pointer, and in a simd loop g++ reads its data pointer again at every step.
  One fold over 16 MB: 1.486 ms, through a pointer taken before the loop 0.497. Test: loops/8102.
- **BUILT: a licensed step keeps a recurrence's ring** (G1304). x(n) = 0.999 x(n-1) + 1 on 600,011
  cells, 201 steps, one row read afterwards: the serial build keeps two rows (22 MB), the threaded
  build stored all 201 (929 MB) and spent its time in page faults, 3.3 times slower at one thread.
  The ring is now declined only where the stored loop has a persistent team and the ring's loop has
  not. Test: recursive-arrays/8103.
- **BUILT: dynamic schedules claim runs of rows** (G1305; `blade_omp_row_chunk` in
  `blade_portability.hpp`). Threaded loops over groups, ragged rows and triangles used
  `schedule(dynamic)`, one row a claim: sums over 1,000,001 groups of 4 cells were 5.5 times slower
  than serial at one thread, and slower with each further thread. Now 64 claims a thread over the
  loop, so a run holds at most 1/64 of a thread's even share. A triangle whose row count only the run
  knows keeps single rows. Test: loops/8104.
- **PROPOSED, needs an idle machine: when a team should start** (G1306). `BLADE_OMP_MIN_LENGTH` is
  500,000 plain cells, the break-even measured on Windows, where a team costs 30 to 75 us. Here an
  empty region on a warm team costs about 1 us, so a team pays from about 10,000 to 20,000 cells: a
  sweep on 4 threads took 0.52 of the serial time at 20,011 cells. Against it, a short region needs
  every thread to be running: with the cutoff at 0 on a machine where other work held three cores,
  the same steps took up to 8 times the serial time. A low cutoff is worth up to 2 times on an idle
  machine and costs up to 8 times on a shared one. The default was not changed; the choice is the
  owner's.
- **PROPOSED: row views in a threaded pair map** (G1307). In the parallel body g++ does not know what
  `m.extents` points to, so the kernel's checks of equal lengths stay: 1.22 times serial on rows of 40
  cells, 1.01 with the literal table in that place. It would take a record of which `static constexpr`
  tables are in scope where a nest is written.
- **OPEN: the tiles' team constants** (G1308). The matrix-product tile starts a team too early
  (section 11). The triangle tile's column block went from 2048 to 240 columns so that the packed
  block stays in L2; the driver opens a team for each column block and each K block, 21 teams where it
  opened 3 for gram at 1601 x 1001. With a core taken away on purpose gram takes 195.5 ms against
  master's 87.4, and the same compiler with `TRI_NC` = 2048 takes 87.3. Proposed: open the team once
  around both loops, or keep the wide block when there is a team.
- **Looked at, no gap:** false sharing in fold accumulators; which schedule (`sched.cpp`); a chain of
  maps opening a team per map (`chain.cpp`: at one thread no cost; joining the regions buys
  robustness on a shared machine and on an idle one probably nothing).
- `OMP_WAIT_POLICY=active` changes nothing (libgomp already spins for longer than 200 us);
  `GOMP_SPINCOUNT=30000` made a 200 us gap a cold start.

### Slow runs at 4 threads: the machine and libgomp, not the build (G1309)

Measured on the otherwise idle machine with the bench stage's own executables. At the start of a
program the system sometimes puts two of the four threads on one core. The threads of libgomp wait
for each other by spinning, so both look busy, and the system swaps them in slices of 4 ms. Until it
moves one of them away, each parallel region costs up to 8 ms more, however little it computes. A
library in front of `GOMP_parallel` timed each region and thread over 1050 runs: in 16 of the 16 slow
runs that came from threads, two threads shared a core in the first region; of the 1006 other runs 8
had that. So it is a cost of short programs with as many threads as cores.

A run 10 ms or more over its arm's median, at 4 threads, over haloadjoint, gram and stencil: the final
build 8 of 390, the baseline 5 of 390, gfortran 9 of 390; the difference is chance. With 3 threads: 0,
2 and 21. No switch of the final build changes the count. `OMP_WAIT_POLICY=passive` lets a waiting
thread sleep: 22 of 1170 slow runs by default against 2 of 1170 under it, with medians 0 to 13%
higher. This is no proposal for a default: what sleeping costs a program with many short regions was
not measured.

Why the bench harness saw it in the final build: its rule stops a block at the second run over 3
times the median. A loss of 25 to 60 ms is over 3 times a median of 5 to 20 ms and not over 3 times
one of 66 ms, so the faster arm is flagged for a loss that the slower arm hides (G1209).

## 19. Storage

Programs: `bench/micro/storage/`.

`run.sh` builds and prints everything. Page faults on the review's machine take 16 KB, and
`transparent_hugepage/enabled` reads `madvise`.

- **FIXED: the result of `f(x) |> compute` was never freed** (G1310, a leak of master in both
  compiled lanes). A function whose result is a forced call told its caller nothing about who owns the
  array. 100,000 calls over 1003 cells: C++ 213.3 to 13.4 ms, peak 789 to 5 MB. A forced row of a local
  array leaked the whole array in the same way. Fix: `Lowering.returnBareCalls`, in the shared IR.
  Test: memfree/8200.
- **BUILT: where a fresh block lies** (G1311, Linux; knobs `BLADE_POOL_ALIGN`, `BLADE_POOL_HUGE`).
  glibc's `new[]` answers an address at 16 modulo 64, so every second 32-byte access crosses a cache
  line: the same axpy loop takes 0.144 against 0.100 ns a cell in the first-level cache. The C++ lane
  now aligns blocks of 4 KB and more, and of 1 KB and more with the pool band below; the LLVM lane
  aligned every block already. No runtime here asks
  for huge pages, not Blade's, libgfortran's or Intel's; both lanes now ask from 4 MB on. saxpy: C++
  25.8 to 23.7 ms, LLVM 17.9 to 15.1, page faults 3200 to 724, peak memory the same. How: the
  generated program replaces the global `operator new[]` and `delete[]`, as the standard allows, so
  every `new[]` of the program is placed and no release site changes. On Windows `free()` does not
  take an aligned block, so every array would have to come from `_aligned_malloc`; not built, because
  nothing in the review could run it.
- **BUILT: complex arrays are not filled with zeros** (G1312). `new std::complex<F>[n]` writes zeros,
  and the pool wrote zeros again over every block it reused. Three 24 MB maps: 29.3 to 21.0 ms; the
  quasi-geostrophic program 275 to 238. Guard: `BLADE_POOL_POISON=1` fills every block with NaN bytes
  before the program gets it, in both lanes; over 136 corpus files that use complex arrays no program
  read a cell it had not written.
- **BUILT, OFF BY DEFAULT: copy elision** (G1313; rule `copy-elision v1`,
  `src/OptimizeCopyElision.fs`, opt-in with `BLADE_COPY_ELIDE=1`). `let b = a` in a function always
  copies, also where neither array is written. The pass makes b a second name of a where nobody can
  tell; the file's head gives the conditions, `blade plan` the reason for each copy that stays. It was
  on by default for an afternoon, in which four ways to miss a reader or a writer were found: a
  length inside a type, and a kernel that two instances of a function share (C++ that did not
  compile, G1318); a closure that keeps b after the scope (a wrong value and no message, G1319); a
  loop object of the module, applied in the scope, whose kernel writes the original (again a wrong
  value). Of eighteen further shapes written after the closure case, eleven gave a wrong value. All
  are now declined by one rule, `escapes`, and tested with the pass on (arity/8206, mutability/047,
  050, 8207). Off is the default because each hole was found by a program, not excluded by an
  argument. The repaired pass applies in 63 of 2,276 corpus programs, and all 63 print the same text
  with the switch on and off. What off costs: a read-only copy of 24 MB, 5.4 against 12.6 ms.
- **What a default-on copy elision needs** (G1319). One statement of what may hold the second name,
  with a test for each: b as a result; a member of a tuple, an array or a struct; an assigned value;
  a view of b; a closure (returned, chosen, handed on, nested); a partial application; a waiting map;
  a call that may hand its argument back; a length in a type; a side table; a kernel or a body shared
  by instances. And of what may write the original: a store, a callee, a kernel, a loop object or a
  waiting map bound outside the scope. The lowering decides which returned arrays a closure keeps
  (G364) before this pass runs, so the pass must use that analysis or run ahead of it. The rule as a
  whitelist: a use that is not known to end with the scope keeps the copy; the renaming itself is
  still a list of known exceptions. Then `blade test opt-diff` over the whole corpus with the pass on
  (a mirror in `optimizerGateMirrors`), and a second reader's search for holes that finds none.
- **BUILT: small arrays in tuples and structs stay in the frame** (G1314, C++ lane). 2,000,000 calls
  returning (3 x 3, 3): 96.2 to 26.6 ms. The LLVM lane does not have it. Test: memfree/8202.
- **BUILT: `frame_pools` without heap structures** (G1315). Arrays that a waiting map may still read
  are held by the function's `frame_pools`, which used a vector, a set and `std::function` on the heap
  for each call. The first eight now stand in the object. Test: memfree/8203.
- **BUILT, the owner decides: the pool keeps blocks of 1 KB to 16 KB** (G1316; `BLADE_POOL_MID=0`
  turns it off). Freed blocks of that size went back to malloc, whose pair costs 18 to 35 ns there.
  They are now kept in slots of their own: at most 16 blocks, 256 KB, a thread in the C++ lane and
  for the process in the LLVM lane. A function that makes two arrays, called again and again: at 203
  cells 104.6 to 51.7 ms (gfortran with buffers kept and 512 bits 42.5), at 1003 cells 68.4 to 41.6
  (59.0), at 5003 no change. Six bench kernels with and without it: 0.99 to 1.02, peak memory equal.
  It is not the retention arm of bench/README.md section 1 point 6, but the owner may see it
  otherwise.
- **BUILT: a recursion's step frees its arrays** (G1317). An array whose last use the emitter cannot
  place is handed to `frame_pools`; inside a recursion's loop that kept every step's arrays until the
  call returned. Each step now has a holder of its own where the body gives no array to a name from
  outside. Conjugate gradients with the factor named (`steps.blade`): page faults 20,900 to 960. Test:
  recursive-arrays/8204.
- **PROPOSED: non-temporal stores.** 16 MB written on memory already mapped: 2.95 to 1.30 ms. On fresh
  pages they lose (4.15 to 5.42). So they fit only a block the pool hands back, from about 5 MB up.
- **NOT A GAP:** 3 x 3 matrices in a recursion (19.0 ms, gfortran 22.6); offsets modulo 4096 between
  the arrays of one loop; `MADV_POPULATE_WRITE` ahead of the loop (slower).
- **Not done:** the LLVM twin of the small results; small results that the arms of an `if` return;
  threads (neither first touch with huge pages nor the memory each thread's pool keeps was measured).
