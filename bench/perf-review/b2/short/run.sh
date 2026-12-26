#!/usr/bin/env bash
# run.sh [program ...]: times the short-fold programs of gen.py, C++ lane, one alternated job per program, by the program's own
# timer. PERF_BLADE: the compiler under test (default: this worktree's build). PERF_BASE: an older one beside it.
# PERF_WORK: where to build (default: a temporary folder). PERF_N: rounds (default 7).
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"; root="$(cd "$here/../../../.." && pwd)"
P=/home/user/perf/bin; W=${PERF_WORK:-$(mktemp -d)}; python3 "$here/gen.py" "$W"; cd "$W"
NEW=${PERF_BLADE:-$root/bin/Release/net10.0/Blade}; BASE=${PERF_BASE:-}; export BLADE_OMP_THREADS=1
[[ $# -gt 0 ]] || set -- $(for n in 7 17 31 45 101; do for f in sum norm2 dot poly max two sumc; do echo $f$n; done; done)
for p in "$@"; do
  arms=()
  if [[ -n $BASE ]]; then "$P/perf-bg" "$BASE" compile $p.blade -o $p.base.x --print checksum > $p.log 2>&1; arms+=(./$p.base.x); fi
  "$P/perf-bg" "$NEW" compile $p.blade -o $p.new.x --print checksum >> $p.log 2>&1; arms+=(./$p.new.x)
  echo "== $p"; for a in "${arms[@]}"; do $a | grep checksum; done
  "$P/perf-time" "$P/perf-ab" -n ${PERF_N:-7} --field 'completed in ([0-9.e+-]+)s' "${arms[@]}"
done
