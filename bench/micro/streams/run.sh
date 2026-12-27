#!/usr/bin/env bash
# run.sh [-n rounds] [kernel ...] -- builds every arm of the five streaming kernels and prints one table per kernel.
# PERF_BLADE = the compiler under test (default: this worktree's build); PERF_BLADE2 = a second one, measured beside it.
# Serial, reserved core (perf-time). Times are the programs' own "completed in" (allocation and first touch included).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); root=$(cd "$here/../../.." && pwd)
blade=${PERF_BLADE:-$root/bin/Release/net10.0/Blade}; rounds=11
[ "${1:-}" = -n ] && { rounds=$2; shift 2; }
kernels=("$@"); [ $# -gt 0 ] || kernels=(saxpy dot twofir fusedchain onepass)
tc=/home/user/perf/tc; out=${A1_OUT:-/home/user/perf/lanes/a1/out}; mkdir -p "$out"
export BLADE_LLVM_CLANG=${BLADE_LLVM_CLANG:-/usr/bin/clang} BLADE_BLAS=0
cd "$out"   # gfortran writes its .mod file into the working directory
for k in "${kernels[@]}"; do
  src=$root/bench/kernels/$k; b=$out/$k
  comp() { local d; d=$(mktemp -d "$out/b.XXXX"); cp "$src/$k.blade" "$d/"; ( cd "$d"; env "${@:3}" "$1" compile $k.blade -o "$2" --print-form test >"$2.log" 2>&1 ) || { tail -20 "$2.log"; exit 1; }; rm -rf "$d"; }
  comp "$blade" "$b.cpp.out" BLADE_OMP_THREADS=1
  comp "$blade" "$b.mt.out" BLADE_EXE_CACHE=1
  comp "$blade" "$b.llvm.out" BLADE_LLVM=1 BLADE_OMP_THREADS=1
  arms=("$b.cpp.out" "$b.llvm.out" "OMP_NUM_THREADS=1 $b.mt.out")
  if [ -n "${PERF_BLADE2:-}" ]; then comp "$PERF_BLADE2" "$b.cpp2.out" BLADE_OMP_THREADS=1; comp "$PERF_BLADE2" "$b.mt2.out" BLADE_EXE_CACHE=1; arms+=("$b.cpp2.out" "OMP_NUM_THREADS=1 $b.mt2.out"); fi
  gf=(-O3 -march=native -ffp-contract=fast -fopenmp-simd -DBENCH_LICENSED)
  PATH=$tc/fbin:$PATH bash $root/bench/fortran/build_gfortran.sh $b.gfortran "${gf[@]}" -Wl,-rpath,$tc/gnu/lib -- $src/expert.f90 2>/dev/null
  PATH=$tc/fbin:$PATH bash $root/bench/fortran/build_ifx.sh $b.ifx -O3 -xHost -fp-model=precise -mllvm -fp-contract=fast -qopenmp-simd -DBENCH_LICENSED -Wl,-rpath,$tc/intel/lib -- $src/expert.f90 2>/dev/null
  cf=(-O3 -march=native -ffp-contract=fast -fno-math-errno -fno-trapping-math -fopenmp-simd)
  $tc/gnu/bin/gcc "${cf[@]}" $here/c/$k.c -o $b.gcc -lm
  clang "${cf[@]}" $here/c/$k.c -o $b.clang -lm
  arms+=("$b.gfortran" "$b.ifx" "$b.gcc" "$b.clang")
  echo "=== $k  (compiler: $blade)"
  for a in "${arms[@]}"; do bash -c "$a" | grep -h checksum | paste -sd' ' | sed "s|^|${a##*/}: |"; done
  python3 "$here/store_audit.py" $(for a in "${arms[@]}"; do echo "${a##* }"; done) || echo "STORE AUDIT: see above"
  /home/user/perf/bin/perf-time /home/user/perf/bin/perf-ab -n $rounds --field 'completed in ([0-9.eE+-]+)s' "${arms[@]}"
done
