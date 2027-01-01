#!/usr/bin/env bash
# Rebuilds the programs behind the numbers marked [run.sh] in bench/notes/perf-review-2026-12-26.md (section 16) and prints the tables.
#   PERF_BLADE  the compiler under test (default: this worktree's build); PERF_BASE  the compiler to compare with
#   PERF_RUN    a prefix for timed commands, e.g. /home/user/perf/bin/perf-time (default: none, for an idle machine)
#   PERF_AB     the alternating timer; GCC16  a newer gcc (skipped when missing)
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd); root=$(cd "$here/../../.." && pwd)
new=${PERF_BLADE:-$root/bin/Release/net10.0/Blade}; old=${PERF_BASE:-/home/user/perf/base/bin/Release/net10.0/Blade}
run=${PERF_RUN:-}; ab=${PERF_AB:-/home/user/perf/bin/perf-ab}; g16=${GCC16:-/home/user/perf/tc/gnu/bin/gcc}
out=$(mktemp -d "${PERF_TMP:-$here}/build.XXXXXX"); echo "programs in $out (not deleted)"
export OMP_NUM_THREADS=1
time_them() { $run "$ab" -t 1 -n 9 --field 'completed in ([\d.e+-]+)s' "$@"; }
echo "== integer division: Blade old, Blade new, gcc, gcc 16, clang (C at 512 bits)"
for p in idiv idiv_big; do
  big=$([ $p = idiv_big ] && echo -DBIG=9007199254740992)
  "$old" compile "$here/$p.blade" -o "$out/${p}_old" >/dev/null && "$new" compile "$here/$p.blade" -o "$out/${p}_new" >/dev/null || exit 1
  f="-O3 -march=native -mprefer-vector-width=512 $big"
  gcc $f "$here/idiv.c" -o "$out/${p}_gcc"; set -- "$out/${p}_old" "$out/${p}_new" "$out/${p}_gcc"
  [ -x "$g16" ] && "$g16" $f "$here/idiv.c" -o "$out/${p}_gcc16" && set -- "$@" "$out/${p}_gcc16"
  command -v clang >/dev/null && clang $f "$here/idiv.c" -o "$out/${p}_clang" && set -- "$@" "$out/${p}_clang"
  [ "$(for x in "$@"; do "$x" | grep total; done | sort -u | wc -l)" = 1 ] || { echo "$p: answers differ"; exit 1; }
  time_them "$@"
done
echo "== bench kernels: old, new"
for k in dot saxpy fusedchain onepass stencil twofir st05_cheap antisym gram pm53_triad_omp tensorop recur groupagg; do
  s=$root/bench/kernels/$k/$k.blade
  "$old" compile "$s" -o "$out/${k}_old" >/dev/null && "$new" compile "$s" -o "$out/${k}_new" >/dev/null || exit 1
  [ "$("$out/${k}_old" | grep -a checksum)" = "$("$out/${k}_new" | grep -a checksum)" ] || echo "$k: checksums differ (sums may be reordered): $("$out/${k}_old" | grep -a ^checksum) old, $("$out/${k}_new" | grep -a ^checksum) new"
  time_them "$out/${k}_old" "$out/${k}_new"
done
echo "== the new compiler against itself: exp and sin at 256 and 512 bits, transpose through the row tables and by destination rows"
for f in exp sin; do for w in 256 auto; do BLADE_VECTOR_WIDTH=$w "$new" compile "$here/wide_$f.blade" -o "$out/${f}_$w" >/dev/null || exit 1; done
  [ "$("$out/${f}_256" | grep total)" = "$("$out/${f}_auto" | grep total)" ] || { echo "$f: answers differ"; exit 1; }; time_them "$out/${f}_256" "$out/${f}_auto"; done
for g in 0 1; do BLADE_DIRECT_ROWS=$g "$new" compile "$here/transpose_run.blade" -o "$out/tr_$g" >/dev/null || exit 1; done
[ "$("$out/tr_0" | grep total)" = "$("$out/tr_1" | grep total)" ] || { echo "transpose: answers differ"; exit 1; }; time_them "$out/tr_0" "$out/tr_1"
for p in width_len align_tell transpose; do
  echo "== $p"; g++ -std=c++17 -O3 -march=native -ffp-contract=fast -fno-math-errno -fno-trapping-math -fwrapv -fopenmp "$here/$p.cpp" -o "$out/$p" && $run "$out/$p"
done
