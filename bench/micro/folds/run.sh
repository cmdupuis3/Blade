#!/usr/bin/env bash
# run.sh [size ...]: builds and times the fold census behind bench/notes/perf-review-2026-12-26.md (section 13) and prints one table per
# size: small (2003 cells, 41 x 51), mid (100003, 403 x 251), large (3000017, 2003 x 1009). Default: all three.
#   PERF_BLADE  the compiler under test (default: this worktree's build). Both of its lanes are timed.
#   PERF_BASE   an older compiler, its C++ lane timed beside it as `old` (default: none)
#   PERF_WORK   where the programs are built (default: a temporary folder)
#   ROUNDS      runs per program (default 3), in alternating order; a cell is the median of the runs' medians
#   ONLY        a regular expression over the idioms' names (default: all)
#   LANES       default blade,llvm,gcc,gcc512,clang,gfort,ifx
# Each table's last columns are Blade's time over the best of the five C and Fortran builds. Every value is compared
# (1e-9 relative, 2e-3 for a Float32 sum); a line that ends in VALUES DIFFER is a failure. The last line of a table
# counts the idioms at which Blade is ahead, level (within 5%) and behind.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"; root="$(cd "$here/../../.." && pwd)"
export PERF_BLADE=${PERF_BLADE:-$root/bin/Release/net10.0/Blade} CENSUS_OUT=${PERF_WORK:-$(mktemp -d)} ROUNDS=${ROUNDS:-3}
export OMP_NUM_THREADS=1 BLADE_OMP_THREADS=1 BLADE_BLAS=0
L=${LANES:-${PERF_BASE:+old,}blade,llvm,gcc,gcc512,clang,gfort,ifx}
[[ $# -gt 0 ]] || set -- small mid large
timer=/home/user/perf/bin/perf-time; [[ ! -x $timer ]] || export CENSUS_TIMER=$timer   # one process at a time
bg=/home/user/perf/bin/perf-bg; [[ -x $bg ]] || bg=                                   # compiles beside the timings
for s in "$@"; do
  $bg python3 "$here/census/run.py" build "$s" "$L"
  python3 "$here/census/run.py" run "$s" "$L" ${ONLY:+--only "$ONLY"}
done
