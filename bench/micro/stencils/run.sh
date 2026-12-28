#!/usr/bin/env bash
# Builds and times every program behind bench/notes/perf-review-2026-12-26.md (section 9). Serial, one table per kernel.
#   PERF_BLADE  the compiler (default: this worktree's)     PERF_OUT  build folder (default: ./out)
#   ROUNDS      rounds per program (default 11)             TIME      "perf-time" here, empty elsewhere
set -u
here="$(cd "$(dirname "$0")" && pwd)"; root="$(cd "$here/../../.." && pwd)"
B="${PERF_BLADE:-$root/bin/Release/net10.0/Blade}"; out="${PERF_OUT:-$here/out}"; T=/home/user/perf/tc
P=/home/user/perf/bin; TIME="${TIME-$P/perf-time}"; F="$root/bench/fortran"
CF="-std=gnu11 -O3 -march=native -ffp-contract=fast -fno-math-errno -fno-trapping-math -fopenmp-simd"
mkdir -p "$out"; gcc -O2 -c "$F/qpc_linux.c" -o "$out/qpc.o"
blade() { # blade <lane> <source> <exe>
  local lane=(); case $1 in llvm) lane=(BLADE_LLVM=1 BLADE_LLVM_CLANG=/usr/bin/clang BLADE_OMP_THREADS=1);; cpp) lane=(BLADE_OMP_THREADS=1);; esac
  env BLADE_BLAS=0 BLADE_EXE_CACHE=0 "${lane[@]}" "$B" compile "$2" -o "$3" --print checksum --print-form test > "$3.log" 2>&1 || { echo "FAILED: $3"; tail -3 "$3.log"; }; }
for k in ${KERNELS:-haloadjoint band stencil halofold}; do
  mkdir -p "$out/$k"; cd "$out/$k" || exit 1
  src="$root/bench/kernels/$k/$k.blade"; [ -f "$src" ] || src="$here/$k.blade"
  blade cpp "$src" blade-cpp; blade llvm "$src" blade-llvm; blade mt "$src" blade-mt1
  # the source's `|> compute` arrays that only one fold reads are stored again (haloadjoint: the loss tape d)
  BLADE_GATHER_ELIDE=0 blade cpp "$src" blade-cpp-stored
  "$T/gnu/bin/gcc" $CF "$here/$k.c" -o c-gcc -lmvec -lm "-Wl,-rpath,$T/gnu/lib"
  clang $CF -fveclib=libmvec "$here/$k.c" -o c-clang -lmvec -lm
  "$T/gnu/bin/gcc" $CF -mprefer-vector-width=512 "$here/$k.c" -o c-gcc-512 -lmvec -lm "-Wl,-rpath,$T/gnu/lib"
  clang $CF -fveclib=libmvec -mprefer-vector-width=512 "$here/$k.c" -o c-clang-512 -lmvec -lm
  progs=(./blade-cpp ./blade-cpp-stored ./blade-llvm ./blade-mt1 ./c-gcc ./c-clang ./c-gcc-512 ./c-clang-512)
  if [ -f "$root/bench/kernels/$k/expert.f90" ]; then
    PATH=$T/fbin:$PATH gfortran -O3 -march=native -ffp-contract=fast -fno-external-blas -cpp -DBENCH_LICENSED -fopenmp-simd "-I$F" "$root/bench/kernels/$k/expert.f90" ../qpc.o -o gfortran "-Wl,-rpath,$T/gnu/lib"
    PATH=$T/fbin:$PATH ifx -O3 -xHost -fp-model=precise -mllvm -fp-contract=fast -fpp -DBENCH_LICENSED -qopenmp-simd "-I$F" "$root/bench/kernels/$k/expert.f90" ../qpc.o -o ifx "-Wl,-rpath,$T/intel/lib"
    PATH=$T/fbin:$PATH gfortran -O3 -march=native -mprefer-vector-width=512 -ffp-contract=fast -fno-external-blas -cpp -DBENCH_LICENSED -fopenmp-simd "-I$F" "$root/bench/kernels/$k/expert.f90" ../qpc.o -o gfortran-512 "-Wl,-rpath,$T/gnu/lib"
    PATH=$T/fbin:$PATH ifx -O3 -xHost -qopt-zmm-usage=high -fp-model=precise -mllvm -fp-contract=fast -fpp -DBENCH_LICENSED -qopenmp-simd "-I$F" "$root/bench/kernels/$k/expert.f90" ../qpc.o -o ifx-512 "-Wl,-rpath,$T/intel/lib"
    progs+=(./gfortran ./ifx ./gfortran-512 ./ifx-512)
  fi
  echo "== $k (time the program reports: fills, kernel, sums; blade-mt1 is the threaded build at one thread; blade-cpp-stored is built with BLADE_GATHER_ELIDE=0)"
  for p in "${progs[@]}"; do
    python3 -c '
import subprocess, resource, sys
out = subprocess.run([sys.argv[1]], stdout=subprocess.PIPE, text=True).stdout
cs = [l.split(" = ")[1] for l in out.splitlines() if l.startswith("checksum = ")]
print(f"  {sys.argv[1]:20} checksum {cs[0] if cs else None}  peak {resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss // 1024} MB")' "$p"; done
  OMP_NUM_THREADS=1 $TIME "$P/perf-ab" -n "${ROUNDS:-11}" --field 'completed in ([0-9.Ee+-]+)s' "${progs[@]}"
done
