#!/usr/bin/env bash
# Threads: every number of bench/notes/perf-review-2026-12-26.md, section 18, unattended, in under 20 minutes on an idle machine.
#   PERF_BLADE=<compiler>  the compiler under test (default: this worktree's build)
#   PERF_BASE=<compiler>   the "before" compiler (default: the review's baseline)
#   PERF_THREADS="1 2 4"   team sizes
#   PERF_OUT=<folder>      where programs are built and results.json is left (default: a new temporary folder)
#   PERF_ROUNDS=9          rounds per program and team size, after one that is dropped
#   PERF_KERNELS="..."     only these bench kernels
#   PERF_JOBS=4            programs built at once
# Never run it under perf-bg: its timings would freeze themselves. It builds, then times one program at a time and prints ONE table at the end. See measure.py.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); root=$(cd "$here/../../.." && pwd)
export PERF_BLADE=${PERF_BLADE:-$root/bin/Release/net10.0/Blade} PERF_BASE=${PERF_BASE:-/home/user/perf/base/bin/Release/net10.0/Blade}
export PERF_OUT=${PERF_OUT:-$(mktemp -d)} PERF_ROOT=$root PERF_HERE=$here BLADE_BLAS=0
mkdir -p "$PERF_OUT"
export PYTHONDONTWRITEBYTECODE=1
exec python3 "$here/measure.py"
