# Microkernels: small programs beside the bench suite

The suite in `bench/kernels/` compares 32 kernels with expert Fortran under one harness. This folder
holds the smaller programs of the performance review of 2026-12-26: Blade programs with twins in C or
Fortran, hand edits of emitted C++, and the scripts that build and time them. Each folder is one
subject. What each subject found is one section of `bench/notes/perf-review-2026-12-26.md`; the open
gaps are in `bench/notes/gap-register.md`, section "Performance review, 2026-12-26", whose rows name
the subjects by the letter in the last column.

| Folder | What is in it | Review section | Register |
|---|---|---|---|
| `streams/` | expert C for the suite's streaming kernels (saxpy, dot, twofir, fusedchain, onepass) in `c/`; a store audit | 8 | a1 |
| `stencils/` | the experts' algorithms of band, haloadjoint and stencil in C; `halofold` and `heat` in Blade and C | 9 | a2 |
| `pairs/` | pair kernels over rows (`pairdist`), recurrences on fronts (`heat`, `gs_one.c`, `recur_ring.f90`); `prototypes.py` makes hand edits of emitted C++ | 10 | a3 |
| `tiles/` | C for the dense and relational suite kernels in `c/`; matrix products of fixed sizes and as maps; the tile bench (`tilebench.cpp`, `sweep.hpp`, `gsweep.py`, `fit.py`); packed matrix times vector; the team threshold (`omp_map_*.blade`); a patch that was not landed | 11 | a4 |
| `math/` | 65 elementwise idioms in Blade, C and Fortran from one table (`idioms.py`); folds over math functions (`folds/`); hand-written blocks (`byhand/`); a g++ 14.2 fault (`simdclone_else_mask.c`) | 12 | b1 |
| `folds/` | the fold census, 61 idioms against C and Fortran (`census/`); short folds (`short/`) | 13 | b2 |
| `programs/` | whole programs cut from `examples/` with C twins: `l96`, `burgers`, `heat`, `qg`, `cg`, `lyap`, `nbody` | 14 | b3 |
| `library/` | library functions against C: `relational/`, `linalg/`, `transforms/`, `ad/`, `rng/`; shared headers and `measure.py` at the top | 15 | b4 |
| `vectors/` | vector width per loop, check replay (`idiv.*`), transpose, kernels with a `let` (`let/`), the hand edits of the quasi-geostrophic program (`qg/`), dense arrays without a row table (`flat.py`, `flat3.py`) | 16 | c1 |
| `llvm/` | 23 small programs for the LLVM lane against the C++ lane; row lengths (`rows.py`) and short temporaries (`temps.py`) | 17 | c2 |
| `threads/` | threaded builds against serial ones: `collapse_*`, `threaded_fold`, `licensed_step`, `short_groups`, `step_length`; team cost, schedules and map chains in C++ | 18 | c3 |
| `storage/` | allocation and placement: alignment and huge pages (`color.cpp`, `thr.cpp`), complex arrays, small arrays in tuples, functions that make arrays (`maps.py`), a recursion's step (`steps.blade`) | 19 | c4 |
| `measurement/` | the driver of the review's final measurement, its store audit, and what it printed | 2 | |

## Running a folder

Every folder but `measurement/` has a `run.sh` that builds its programs and prints the tables of its
section. Its head names the settings. Common to all:

- Linux only. They were written for the review's machine and have not been run anywhere else.
- `PERF_BLADE` is the compiler (default: this checkout's `bin/Release/net10.0/Blade`); most take a
  second compiler to compare with (`PERF_BASE`, `PERF_BLADE_OLD` or `PERF_BLADE2`, as the head says).
- The rival compilers are looked for under `/home/user/perf/tc` (`fbin/{gfortran,ifx}`,
  `gnu/{bin,lib}`, `intel/{bin,lib}`), and the timing tools under `/home/user/perf/bin`: `perf-ab`
  alternates programs and prints medians, `perf-time` and `perf-time-mt` hold a lock and pin the run
  to a core, `perf-bg` runs work at idle priority. **The timing tools are not in the repository**: the
  review kept them in a folder named `bin/`, which `.gitignore` leaves out. `measurement/perf-ab1` is
  a one-round stand-in for `perf-ab`.
- Output goes to a folder outside the repository unless the script's head says otherwise.

`measurement/measure.sh` runs every folder's script in turn (stage `lanes`, or `lanes-short` for the
rows the review sets against C or Fortran) and the bench suite itself (stage `bench`); see its README.

## What a number here means

The sections of the review give each table's machine, compilers and rounds. Unless a table says
"idle machine", its numbers were taken while other work ran on the same machine: they show a
direction, and the final values are `bench/RESULTS.md` section 22. New measurements go to
`bench/results/stats.csv` through the harness, as for every other round.
