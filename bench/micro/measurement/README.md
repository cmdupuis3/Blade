# The final measurement of the performance review (2026-12-26)

Baseline master 2750139 against 1f34b57b. The results are in `bench/RESULTS.md` section 22, the rows in
`bench/results/stats.csv`, label `perf-review-2026-12-26`. The review is `bench/notes/perf-review-2026-12-26.md`.

The other folders of `bench/micro/` are the review's subjects; `measure.sh` calls them by folder name. During the review they were
lanes a1 to c4 (`../README.md` has the table), and what the run PRINTED still says so: the texts inside `results/` name the lanes.

| File | What it is |
|---|---|
| `measure.sh` | the driver: stages `preflight`, `bench`, `lanes`, `lanes-short`, `summary`, `all`. Its head explains every setting |
| `bench_driver.py` | one bench kernel through `bench/harness/run.py`, with both Blade builds and the 512-bit Fortran arms in one session |
| `summary.py`, `verdicts.json` | the bench table, with the store audit's verdict beside each row |
| `stalls.py` | how often a run is far above its arm's median |
| `mem.py`, `perf-ab1` | peak memory of the subjects' programs; a one-round `perf-ab` for tries |
| `bin/` (NOT IN THE REPOSITORY: `.gitignore` leaves out every `bin/`) | the timing tools: `perf-ab` alternates programs, `perf-time` and `perf-time-mt` hold the lock and pin, `perf-bg` runs idle work |
| `store-audit.md` | which rows store what their spec names |
| `audit.sh`, `pagewatch.c`, `pagewatch_selftest.c`, `rus.c` | the audit's tools |
| `results/summary-final.txt` | what `measure.sh summary` printed |
| `results/stalls.txt` | what `stalls.py` printed, over all 37 sessions, the aborted ones too |
| `results/subjects/` | every log of the `lanes-short` stage and its memory pass, whole; only the build folder's path is cut. Named by folder |
| `results/subjects/folds-bf85a2b8.log` | the `folds` step again after its fix: `run.sh mid`, then `small large` for `rowsum\|matvec` |
| `results/subjects/folds-fix-alternated.log` | two jobs of the `folds` programs, C++ lane only: master, 1f34b57b and the fix alternated |
| `results/store-audit-*.txt` | what the audit printed |

## Run it elsewhere

Linux, a .NET build of each compiler, g++, clang, and the two Fortran compilers.

```bash
export PERF_ROOT=$HOME/perf                    # locks, tools and output; default /home/user/perf
export PERF_TC=$PERF_ROOT/tc                   # fbin/{gfortran,ifx}, gnu/{bin,lib}, intel/{bin,lib}
PERF_BLADE=/path/new/Blade PERF_BASE=/path/old/Blade PERF_TRY=1 ./measure.sh bench dot   # plumbing only
PERF_BLADE=/path/new/Blade PERF_BASE=/path/old/Blade ./measure.sh all                    # the real thing
```

- `PERF_CPUS` (default `0-3`) and `PERF_SERIAL_CPU` (default `3`) choose the cores. For other thread counts set `PERF_THREADS`.
- `PERF_FREEZER` names a cgroup folder in which `perf-bg` work is frozen during a timing. Without it nothing is frozen, so run
  nothing else.
- **The `lanes` and `lanes-short` stages need `/home/user/perf`.** They call the scripts in `bench/micro/<subject>/`, and some of those
  write that path out for the compilers (`tc`) and the timing tools (`bin`). Make it a link to your `PERF_ROOT`, and link its
  `bin` to a folder that holds the timing tools, which are not in the repository (`measure.sh` looks for them in `bin/` beside
  itself). The `bench` stage needs `perf-bg` only in a try.
- `PERF_LABEL` is the label of the new rows. They go to `stats.csv` in the output folder, never to the repository's table.

## What differs from the run

The run used an earlier copy of these files, with this container's paths in them. Changed since: the paths became settings; the label takes
the day's date; `summary.py` prints no number for a block that aborted; `audit.sh` took in a second script that did the baseline's
`STORED` builds. Tried after the change, one round each and on the same machine: `bench hashjoin`, `lanes-short tiles-teams` (then named `a4-teams`), `summary` and `audit.sh` on
hashjoin. The other steps and another machine have not been tried.

On 2026-12-26, after the landing, the programs moved from `bench/perf-review/<lane>/` to `bench/micro/<subject>/`, the steps of `measure.sh` and `mem.py`
took the folders' names, the logs in `results/` were renamed to match, and the library programs went into five folders that
`library/measure.py` searches. Checked on Windows only: every script parses, and every item of `library/run.sh` is found.
Nothing was run on Linux after the move.

## What is not in the repository

The output folder of the run, 694 MB, stays on the machine that ran it and goes with it: 37 raw sessions (172 MB, of which 26 MB are the
`session.json` files), the harness's builds (297 MB), its smoke runs (12 MB) and the lanes' programs (150 MB). The table's
confidence intervals and `results/stalls.txt` were computed from the raw sessions, so they cannot be recomputed from this folder.
