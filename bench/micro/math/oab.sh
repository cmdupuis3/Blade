#!/usr/bin/env bash
# oab.sh <workdir> fn...: Blade's own math functions against the old bodies and libmvec, one alternated job a row.
# libm = the platform libm's bits in vectors (BLADE_MATH=libm); own = Blade's own function; each at 256 and 512 bits.
# gcc 16 and clang 18 compile the same loop in C with libmvec. SIZES: s (n = 1003), l (n = 2000003).
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd); W=$1; shift; mkdir -p "$W"; B=${PERF_BLADE:-$here/../../../bin/Release/net10.0/Blade}
TC=/home/user/perf/tc; G="-O3 -march=native -ffp-contract=fast -fno-math-errno -fno-trapping-math"
export BLADE_EXE_CACHE=0 BLADE_OMP_THREADS=1
for n in "$@"; do for s in ${SIZES:-s l}; do f=$W/${n}_$s; list=()
  (cd "$here" && python3 -c "import idioms; idioms.write('$W', '$n', '$s')")
  for w in 256 512; do
    BLADE_MATH=libm BLADE_VECTOR_WIDTH=$w $B compile $f.blade -o $f.libm$w --print checksum > $f.log 2>&1
    BLADE_VECTOR_WIDTH=$w $B compile $f.blade -o $f.own$w --print checksum > $f.log 2>&1
    $TC/gnu/bin/gcc -std=gnu17 $G -mprefer-vector-width=$w -fopenmp-simd -DMVEC $f.c -o $f.gcc$w -Wl,-rpath,$TC/gnu/lib -lmvec -lm
    clang -std=gnu17 $G -mprefer-vector-width=$w -fveclib=libmvec $f.c -o $f.clang$w -lmvec -lm
    list+=($f.libm$w $f.own$w $f.gcc$w $f.clang$w)
  done
  echo "== $n $s"; for x in "${list[@]}"; do echo "$(basename $x) $($x | grep checksum)"; done | sort -k4 | awk '{printf "%s=%s ", $1, $4} END {print ""}'
  [ "${TIME:-1}" = 1 ] && PERF_TIME_MAX=280 /home/user/perf/bin/perf-time /home/user/perf/bin/perf-ab -n ${ROUNDS:-9} --field 'completed in ([0-9.e-]+)s' "${list[@]}" | awk '{print $1, $4, "ms", $9, $10, $NF}' | sed "s|$W/||"
done; done
