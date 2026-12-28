#!/usr/bin/env bash
# Folds over math functions, with and without the vector forms (one compiler, BLADE_VECTOR_MATH=0 and unset), serial.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); blade=${PERF_BLADE:-$here/../../../../bin/Release/net10.0/Blade}
work=${1:-$here/work}; mkdir -p "$work"; export BLADE_OMP_THREADS=1
bin=/home/user/perf/bin
for i in 1 2 3 4; do
  BLADE_VECTOR_MATH=0 "$blade" compile "$here/fold_math_$i.blade" -o "$work/$i.scalar" --print checksum > /dev/null 2>&1
  "$blade" compile "$here/fold_math_$i.blade" -o "$work/$i.vector" --print checksum > /dev/null 2>&1
  [ "$("$work/$i.scalar" | grep checksum)" = "$("$work/$i.vector" | grep checksum)" ] || echo "fold_math_$i: the checksums differ"
  $bin/perf-time $bin/perf-ab -n 7 --field 'completed in ([0-9.e-]+)s' "$work/$i.scalar" "$work/$i.vector"
done
