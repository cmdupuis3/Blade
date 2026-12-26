#!/usr/bin/env bash
# zab.sh <workdir>: complex products of maps, one table a program and size, every arm alternated in one timing job.
# Arms: BASE and TIP (two older compilers), NEW (the compiler under test), nosearch (NEW whose holds_nan answers "no"
# without looking: what the search of the output block costs), gcc 16 and clang 18 with -fcx-limited-range, which is
# C without any recovery, and gcc 16 without that flag (`gccx`: the same rule for infinities as Blade's).
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd); W=${1:-$here/work}; mkdir -p "$W"
NEW=${PERF_BLADE:-$here/../../../bin/Release/net10.0}; NEW=${NEW%/Blade}
BASE=${PERF_BASE:-/home/user/perf/base/bin/Release/net10.0}; TIP=${PERF_TIP:-/home/user/perf/lanes/main/bin-6a5017e}
TC=/home/user/perf/tc; G="-O3 -march=native -ffp-contract=fast -fno-math-errno -fno-trapping-math"
export BLADE_EXE_CACHE=0 BLADE_OMP_THREADS=1
if [ "${BUILD:-1}" = 1 ]; then
  rm -rf "$W/nosearch"; cp -r "$NEW" "$W/nosearch"
  hdr=$(find "$W/nosearch" -name blade_runtime.hpp); sed -i '/inline int64_t holds_nan(const double\* p, size_t n) {/a\    return 0;' $hdr
fi
for n in ${NAMES:-z_mul z_conj}; do for s in ${SIZES:-s l}; do
  f=$W/${n}_$s
  if [ "${BUILD:-1}" = 1 ]; then
    (cd "$here" && python3 -c "import idioms; idioms.write('$W', '$n', '$s')")
    for a in base:$BASE tip:$TIP new:$NEW nosearch:$W/nosearch; do rm -f $f.${a%%:*}; ${a#*:}/Blade compile $f.blade -o $f.${a%%:*} --print checksum > $f.${a%%:*}.log 2>&1; done
    $TC/gnu/bin/gcc -std=gnu17 $G -fcx-limited-range $f.c -o $f.gcc -Wl,-rpath,$TC/gnu/lib -lm
    $TC/gnu/bin/gcc -std=gnu17 $G $f.c -o $f.gccx -Wl,-rpath,$TC/gnu/lib -lm
    clang -std=gnu17 $G -fcx-limited-range $f.c -o $f.clang -lm
    for a in base tip new nosearch gcc gccx clang; do echo "$n $s $a $($f.$a | grep checksum)"; done
  fi
done; done
[ "${TIME:-1}" = 1 ] || exit 0
for n in ${NAMES:-z_mul z_conj}; do for s in ${SIZES:-s l}; do f=$W/${n}_$s; echo "== $n $s"
  PERF_TIME_MAX=280 /home/user/perf/bin/perf-time /home/user/perf/bin/perf-ab -n ${ROUNDS:-11} --field 'completed in ([0-9.e-]+)s' $f.base $f.tip $f.new $f.nosearch $f.gcc $f.gccx $f.clang
done; done
