#!/usr/bin/env bash
# run.sh [case ...]: builds and times the programs behind bench/notes/perf-review-2026-12-26.md (section 10). Cases: pairkernel pairaction
# pairdist recur_stored recur_ring tree heat edit_thin edit_wide gs_long gs_small (default: all of these), and the hand
# edits of the emitted C++ (prototypes.py): proto_pairkernel proto_pairaction proto_gs.
#   PERF_BLADE  the compiler under test (default: this worktree's build)
#   PERF_BASE   a second compiler, timed beside it (default: none)
#   PERF_WORK   where the programs are built (default: a temporary folder)
#   PERF_N      rounds (default 9)
# The arms named gf16w, gccw and clangw are built with -mprefer-vector-width=512, ifxw with -qopt-zmm-usage=high: Blade picks the width loop by loop, so its
# rivals are also given the wide form. cpp256 is Blade C++ under BLADE_VECTOR_WIDTH=256.
# One thread. The pair kernels and recur are timed by their own timer, printing excluded; the recurrences by the wall time
# of the process, each arm printing one value.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"; root="$(cd "$here/../../.." && pwd)"
P=/home/user/perf; T=$P/tc; N=${PERF_N:-9}; W=${PERF_WORK:-$(mktemp -d)}; mkdir -p "$W"; W=$(cd "$W" && pwd)
NEW=${PERF_BLADE:-$root/bin/Release/net10.0/Blade}; BASE=${PERF_BASE:-}
export OMP_NUM_THREADS=1 BLADE_OMP_THREADS=1 BLADE_BLAS=0 BLADE_LLVM_CLANG=/usr/bin/clang
LIC="-O3 -march=native -ffp-contract=fast -cpp -DBENCH_LICENSED -fopenmp-simd"
IFX="-O3 -xHost -fp-model=precise -mllvm -fp-contract=fast -DBENCH_LICENSED -qopenmp-simd"
low() { "$P/bin/perf-bg" "$@"; }
blade() { # tag source [--print name --print-form test]
  local tag=$1 src=$2; shift 2
  low "$NEW" compile "$src" -o "$W/$tag.cpp.x" "$@" > "$W/$tag.log" 2>&1
  BLADE_VECTOR_WIDTH=256 low "$NEW" compile "$src" -o "$W/$tag.cpp256.x" "$@" >> "$W/$tag.log" 2>&1
  BLADE_LLVM=1 low "$NEW" compile "$src" -o "$W/$tag.llvm.x" "$@" >> "$W/$tag.log" 2>&1
  if [[ -n $BASE ]]; then low "$BASE" compile "$src" -o "$W/$tag.base.x" "$@" >> "$W/$tag.log" 2>&1; fi; }
fort() ( # tag source; in a subshell in $W, since both compilers write their .mod files where they stand
  cd "$W"
  PATH=$T/fbin:$PATH low bash "$root/bench/fortran/build_gfortran.sh" "$W/$1.gf16.x" $LIC "-Wl,-rpath,$T/gnu/lib" -- "$2" 2>> "$W/$1.log"
  PATH=$T/fbin:$PATH low bash "$root/bench/fortran/build_gfortran.sh" "$W/$1.gf16w.x" $LIC -mprefer-vector-width=512 "-Wl,-rpath,$T/gnu/lib" -- "$2" 2>> "$W/$1.log"
  PATH=$T/fbin:$PATH BENCH_INTEL_BIN=$T/fbin low bash "$root/bench/fortran/build_ifx.sh" "$W/$1.ifx.x" $IFX "-Wl,-rpath,$T/intel/lib" -- "$2" 2>> "$W/$1.log"
  PATH=$T/fbin:$PATH BENCH_INTEL_BIN=$T/fbin low bash "$root/bench/fortran/build_ifx.sh" "$W/$1.ifxw.x" $IFX -qopt-zmm-usage=high "-Wl,-rpath,$T/intel/lib" -- "$2" 2>> "$W/$1.log" )
c() { # tag source defines
  local tag=$1 src=$2; shift 2
  low "$T/gnu/bin/gcc" "-Wl,-rpath,$T/gnu/lib" -O3 -march=native -o "$W/$tag.gcc.x" "$@" "$src" -lm
  low clang -O3 -march=native -o "$W/$tag.clang.x" "$@" "$src" -lm
  low "$T/gnu/bin/gcc" "-Wl,-rpath,$T/gnu/lib" -O3 -march=native -mprefer-vector-width=512 -o "$W/$tag.gccw.x" "$@" "$src" -lm
  low clang -O3 -march=native -mprefer-vector-width=512 -o "$W/$tag.clangw.x" "$@" "$src" -lm; }
arms() { # tag
  local a; for a in base cpp256 cpp llvm gf16 gf16w ifx ifxw gcc gccw clang clangw; do [[ -x $W/$1.$a.x ]] && echo "$W/$1.$a.x"; done; return 0; }
timed() { # tag [--field RE]
  local tag=$1; shift; echo "== $tag"
  local x; for x in $(arms "$tag"); do printf '%s: ' "$(basename "$x")"; "$x" | grep -E '^(checksum|total|d|v|u) = ' | tr '\n' ' '; echo; done
  "$P/bin/perf-time" "$P/bin/perf-ab" -n "$N" "$@" $(arms "$tag") | sed "s#$W/##"; }
OWN=(--field 'completed in +([0-9.E+-]+)s')
K=$root/bench/kernels; R=$root/bench/recurrences
sized() { # source out name=value ...
  local s=$1 o=$2; shift 2; cp "$s" "$o"; local kv; for kv in "$@"; do sed -i -E "s/^let static ${kv%%=*} = [0-9]+/let static ${kv%%=*} = ${kv##*=}/" "$o"; done; }
CXX="-std=c++17 -O3 -march=native -ffp-contract=fast -fno-math-errno -fno-trapping-math -fwrapv -fopenmp"
proto() { # tag source BLADE_DIRECT_ROWS perf-ab-flags... : emit, edit by hand (prototypes.py), build, time
  local tag=$1 src=$2 rows=$3 f; shift 3; local d=$W/$tag; mkdir -p "$d"
  BLADE_DIRECT_ROWS=$rows low "$NEW" emit "$src" -o "$d/emit/$tag.cpp" > "$W/$tag.log" 2>&1 || { mkdir -p "$d/emit"; BLADE_DIRECT_ROWS=$rows low "$NEW" emit "$src" -o "$d/emit/$tag.cpp" > "$W/$tag.log" 2>&1; }
  python3 "$here/prototypes.py" "${tag#proto_}" "$d/emit/$tag.cpp" "$d"
  echo "== $tag"
  for f in "$d"/*.cpp; do low g++ $CXX -I"$d/emit" "$f" -o "${f%.cpp}.x" -lmvec -lm; printf '%s: ' "$(basename "$f" .cpp)"; "${f%.cpp}.x" | grep -E '^(checksum|total) = '; done
  "$P/bin/perf-time" "$P/bin/perf-ab" -n "$N" "$@" "$d"/*.x ${EXTRA:-} | sed "s#$W/##"; }
one() { case $1 in
  proto_pairkernel) fort pairkernel "$K/pairkernel/expert.f90"; low "$NEW" compile "$K/pairkernel/pairkernel.blade" -o "$W/compiler.x" --print checksum > /dev/null 2>&1; EXTRA="$W/compiler.x $W/pairkernel.gf16.x $W/pairkernel.gf16w.x" proto $1 "$K/pairkernel/pairkernel.blade" 0 "${OWN[@]}" ;;
  proto_pairaction) fort pairaction "$K/pairaction/expert.f90"; gfortran $LIC -fno-external-blas -J"$W" -I"$root/bench/fortran" "$K/pairaction/expert.f90" "$W/pairaction.gf16.x.qpc.o" -o "$W/pairaction.gf13.x"
        EXTRA="$W/pairaction.gf16.x $W/pairaction.gf13.x" proto $1 "$K/pairaction/pairaction.blade" 1 "${OWN[@]}" ;;
  proto_gs) sized "$R/gs_product.blade" "$W/$1.blade" sweeps=50 n=3000
        c proto_gs_c "$here/gs_one.c" -DS=50 -DN=3000
        sed 's/(double)(i + 1) \* (double)(r - i + 1)/((double)i + 1.0) * ((double)(r - i) + 1.0)/' "$here/gs_one.c" > "$W/gs_float.c"; c proto_gs_cfloat "$W/gs_float.c" -DS=50 -DN=3000
        EXTRA="$(arms proto_gs_c) $(arms proto_gs_cfloat)" BLADE_VECTOR_WIDTH=256 proto $1 "$W/$1.blade" 1 ;;
  pairkernel|pairaction|recur) blade $1 "$K/$1/$1.blade" --print checksum; fort $1 "$K/$1/expert.f90"; timed $1 "${OWN[@]}" ;;
  pairdist) blade $1 "$here/pairdist.blade"; fort $1 "$here/pairdist.f90"; timed $1 "${OWN[@]}" ;;
  recur_stored) BLADE_REC_FOLD=0 blade $1 "$K/recur/recur.blade"; fort $1 "$K/recur/expert.f90"; timed $1 "${OWN[@]}" ;;
  recur_ring) blade $1 "$K/recur/recur.blade"; fort $1 "$here/recur_ring.f90"; timed $1 "${OWN[@]}" ;;
  tree) sized "$R/tree_product.blade" "$W/$1.blade" steps=30000; blade $1 "$W/$1.blade" --print v --print-form test
        c $1 "$R/tree.c" -DN=30000 -DTRI; timed $1 ;;
  heat) blade $1 "$here/heat.blade" --print u --print-form test; c $1 "$here/heat.c"; timed $1 ;;
  edit_thin) sized "$R/edit_product.blade" "$W/$1.blade" n=30 m=4000000; blade $1 "$W/$1.blade" --print d --print-form test
        c $1 "$R/edit_fronts.c" -DN=30 -DM=4000000; timed $1 ;;
  edit_wide) sized "$R/edit_product.blade" "$W/$1.blade" n=20000 m=20100; blade $1 "$W/$1.blade" --print d --print-form test
        c $1 "$R/edit_fronts.c" -DN=20000 -DM=20100; timed $1 ;;
  gs_long) sized "$R/gs_product.blade" "$W/$1.blade" sweeps=50 n=3000; blade $1 "$W/$1.blade" --print total --print-form test
        c $1 "$here/gs_one.c" -DS=50 -DN=3000; timed $1 ;;
  gs_small) sized "$R/gs_product.blade" "$W/$1.blade" sweeps=500 n=600; blade $1 "$W/$1.blade" --print total --print-form test
        c $1 "$here/gs_one.c" -DS=500 -DN=600; timed $1 ;;
  *) echo "unknown case $1" >&2; exit 2 ;; esac; }
[[ $# -gt 0 ]] || set -- pairkernel pairaction pairdist recur_stored recur_ring tree heat edit_thin edit_wide gs_long gs_small
for k in "$@"; do one "$k"; done
