#!/usr/bin/env bash
# audit.sh : builds the Blade arms of the flagged kernels and runs every arm under pagewatch. No timing. Prints what each arm wrote.
#   PERF_BLADE  the final compiler    PERF_BASE  the baseline    PERF_REPO  the checkout (default: this one)
#   PERF_TC     the Fortran compilers (default $PERF_ROOT/tc)     AUDIT_OUT  where to build (default $PERF_ROOT/final-audit)
set -uo pipefail
F=$(cd "$(dirname "$0")" && pwd); B=${PERF_BLADE:?}; P=${PERF_ROOT:-/home/user/perf}; O=${PERF_BASE:-$P/base/bin/Release/net10.0/Blade}; R=${PERF_REPO:-$(cd "$F/../../.." && pwd)}; TC=${PERF_TC:-$P/tc}
W=${AUDIT_OUT:-$P/final-audit}; mkdir -p "$W"; cd "$W"; [[ -x rus ]] || gcc -O2 -o rus "$F/rus.c"
gcc -O2 -shared -fPIC -o pagewatch.so "$F/pagewatch.c" -ldl
export BLADE_OMP_THREADS=1 BLADE_BLAS=0 OMP_NUM_THREADS=1 BLADE_LLVM_CLANG=${PERF_LLVM_CLANG:-/usr/bin/clang}
b() { # name compiler kernel [settings...]
  local n=$1 c=$2 k=$3; shift 3
  env "$@" "$c" compile "$R/bench/kernels/$k/$k.blade" -o "$W/$k.$n.x" --print checksum,input_checksum > "$W/$k.$n.log" 2>&1 || echo "build failed: $k $n"
}
f() { # kernel
  ( cd "$W"; PATH=$TC/fbin:$PATH bash "$R/bench/fortran/build_gfortran.sh" "$W/$1.gfortran.x" -O3 -march=native -ffp-contract=fast -DBENCH_LICENSED -fopenmp-simd -Wl,-rpath,$TC/gnu/lib -- "$R/bench/kernels/$1/expert.f90"
    PATH=$TC/fbin:$PATH BENCH_INTEL_BIN=$TC/fbin bash "$R/bench/fortran/build_ifx.sh" "$W/$1.ifx.x" -O3 -xHost -fp-model=precise -mllvm -fp-contract=fast -DBENCH_LICENSED -qopenmp-simd -Wl,-rpath,$TC/intel/lib -- "$R/bench/kernels/$1/expert.f90" ) > "$W/$1.fortran.log" 2>&1
}
for k in ${KERNELS:-gram antisym haloadjoint recur pm50_stride groupagg groupagg_dyn hashjoin}; do
  b final "$B" $k; b final-llvm "$B" $k BLADE_LLVM=1; b base "$O" $k; b base-llvm "$O" $k BLADE_LLVM=1
  case $k in
    haloadjoint) b final-stored "$B" $k BLADE_GATHER_ELIDE=0; b final-llvm-stored "$B" $k BLADE_LLVM=1 BLADE_GATHER_ELIDE=0; b base-stored "$O" $k BLADE_GATHER_ELIDE=0; b base-llvm-stored "$O" $k BLADE_LLVM=1 BLADE_GATHER_ELIDE=0 ;;
    recur) b final-window0 "$B" $k BLADE_REC_WINDOW=0; b final-stored "$B" $k BLADE_REC_FOLD=0; b final-llvm-stored "$B" $k BLADE_LLVM=1 BLADE_REC_FOLD=0; b base-stored "$O" $k BLADE_REC_FOLD=0; b base-llvm-stored "$O" $k BLADE_LLVM=1 BLADE_REC_FOLD=0 ;;
    hashjoin) b final-stored "$B" $k BLADE_JOIN_AGG=0; b base-stored "$O" $k BLADE_JOIN_AGG=0; export PAGEWATCH_MIN=5000 ;;   # its relation is 40 KB
    groupagg*) b final-old "$B" $k BLADE_GROUP_AGG=0 ;;
  esac
  [[ $k = pm50_stride ]] || f $k
  echo "######## $k"
  for x in $k.*.x; do
    echo "== $x: $(./$x | grep '^ *checksum') peak $(./rus ./$x 2>&1 >/dev/null)"
    LD_PRELOAD=$W/pagewatch.so ./$x 2>&1 >/dev/null | grep pagewatch | sort | uniq -c
  done
done
