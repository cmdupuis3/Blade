#!/usr/bin/env bash
# Builds every program behind section 19 of the review (storage) and prints the tables. Run it on an idle core (perf-time run.sh).
#   PERF_BLADE   the compiler under test   (default: this worktree's build)
#   PERF_BASE    the compiler to compare   (default: /home/user/perf/base's)
#   PERF_WORK    where to build            (default: a new folder under ${TMPDIR:-/tmp})
# Times are the programs' own timers, so printing is not in them. Every named array is stored in every arm: the peak
# memory of the big programs (last table) shows it.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"; root="$(cd "$here/../../.." && pwd)"
new="${PERF_BLADE:-$root/bin/Release/net10.0/Blade}"; old="${PERF_BASE:-/home/user/perf/base/bin/Release/net10.0/Blade}"
work="${PERF_WORK:-$(mktemp -d)}"; mkdir -p "$work"; cd "$work"
ab=/home/user/perf/bin/perf-ab; tc=/home/user/perf/tc; rounds="${ROUNDS:-9}"
export BLADE_LLVM_CLANG="${BLADE_LLVM_CLANG:-/usr/bin/clang}"
quiet() { "$@" >/dev/null 2>build.err || { cat build.err >&2; exit 1; }; }
gf()  { PATH="$tc/fbin:$PATH" gfortran -O3 -march=native -ffp-contract=fast -fopenmp-simd "$@" -Wl,-rpath,$tc/gnu/lib; }
ifx_() { PATH="$tc/fbin:$PATH" ifx -O3 -xHost -fp-model=precise -mllvm -fp-contract=fast -qopenmp-simd "$@" -Wl,-rpath,$tc/intel/lib; }
gcc -O2 "$here/rus.c" -o rus; python3 "$here/maps.py"
t() { "$ab" -n "$rounds" --field 'completed in +([0-9.E+-]+)' "$@"; }

for p in forced ro cplx tup st steps; do
  quiet "$old" compile "$here/$p.blade" -o "./$p.old"; quiet "$new" compile "$here/$p.blade" -o "./$p.new"
  BLADE_LLVM=1 quiet "$old" compile "$here/$p.blade" -o "./$p.lold"; BLADE_LLVM=1 quiet "$new" compile "$here/$p.blade" -o "./$p.lnew"
done
k="$root/bench/kernels/saxpy"
quiet "$old" compile "$k/saxpy.blade" -o ./saxpy.old; quiet "$new" compile "$k/saxpy.blade" -o ./saxpy.new
BLADE_POOL_HUGE=0 quiet "$new" compile "$k/saxpy.blade" -o ./saxpy.nohuge
BLADE_LLVM=1 quiet "$old" compile "$k/saxpy.blade" -o ./saxpy.lold; BLADE_LLVM=1 quiet "$new" compile "$k/saxpy.blade" -o ./saxpy.lnew
gcc -O2 -c "$root/bench/fortran/qpc_linux.c" -o qpc.o
gf -cpp -DBENCH_LICENSED -I"$root/bench/fortran" "$k/expert.f90" qpc.o -o saxpy.gf
ifx_ -fpp -DBENCH_LICENSED -I"$root/bench/fortran" "$k/expert.f90" qpc.o -o saxpy.ifx
gf -cpp -DNN=3 -DNS=400000 "$here/m3.f90" -o m3.gf; ifx_ -fpp -DNN=3 -DNS=400000 "$here/m3.f90" -o m3.ifx
quiet "$old" compile "$here/m3.blade" -o ./m3.old; quiet "$new" compile "$here/m3.blade" -o ./m3.new
gf "$here/cplx.f90" -o cplx.gf; ifx_ "$here/cplx.f90" -o cplx.ifx
for n in 203 1003 5003 20011 700001; do
  quiet "$old" compile maps_$n.blade -o ./maps_$n.old; quiet "$new" compile maps_$n.blade -o ./maps_$n.new
  BLADE_POOL_MID=0 quiet "$new" compile maps_$n.blade -o ./maps_$n.nomid
  for v in "" _kept; do gf maps_$n$v.f90 -o maps_$n$v.gf; ifx_ maps_$n$v.f90 -o maps_$n$v.ifx; done
  gf -mprefer-vector-width=512 maps_${n}_kept.f90 -o maps_${n}_kept.gf512
done

echo "== the result of f(x) |> compute, freed (100,000 calls)";   t ./forced.old ./forced.new ./forced.lold ./forced.lnew
echo "== a read-only copy of 24 MB";                             t ./ro.old ./ro.new ./ro.lold ./ro.lnew
echo "== complex maps, three 24 MB arrays (gfortran, ifx: no huge pages asked for)"; t ./cplx.old ./cplx.new ./cplx.gf ./cplx.ifx
echo "== (3 x 3, 3) returned in a tuple, 2,000,000 calls";       t ./tup.old ./tup.new ./tup.lold ./tup.lnew
echo "== the same in a struct, and two joined maps";             t ./st.old ./st.new ./st.lold ./st.lnew
echo "== a recursion whose steps make 150 x 150 arrays (the LLVM lane refuses it and falls back to C++)"; t ./steps.old ./steps.new
echo "== a recursion of 400,000 steps over 3 x 3 matrices"; t ./m3.old ./m3.new ./m3.gf ./m3.ifx
echo "== bench saxpy, 2,000,003 cells";                          t ./saxpy.old ./saxpy.new ./saxpy.nohuge ./saxpy.lold ./saxpy.lnew ./saxpy.gf ./saxpy.ifx
for n in 203 1003 5003 20011 700001; do
  echo "== two stored maps a call, $n cells (nomid: without the 1 to 16 KB band, equal to new where the compiler has none; Fortran allocating as Blade does; _kept: the caller keeps the buffers)"
  t ./maps_$n.old ./maps_$n.new ./maps_$n.nomid ./maps_$n.gf ./maps_$n.ifx ./maps_${n}_kept.gf ./maps_${n}_kept.ifx ./maps_${n}_kept.gf512
done
echo "== bench kernels, whole program (KERNELS=\"..\" to choose)"
for k in ${KERNELS:-saxpy stencil recur twofir pm08_churn onepass fusedchain groupagg}; do
  quiet "$old" compile "$root/bench/kernels/$k/$k.blade" -o "./k_$k.old"; quiet "$new" compile "$root/bench/kernels/$k/$k.blade" -o "./k_$k.new"
  t "./k_$k.old" "./k_$k.new"; for v in old new; do ./rus "./k_$k.$v" 2>&1 >/dev/null | grep rus; done
done
echo "== the cost of a fresh block, by page size and store (C++, no Blade)"
g++ -O3 -march=native "$here/fresh.cpp" -o fresh; for n in 100003 700001 2000003 6000011; do ./fresh $n 15; done
echo "== alignment and placement (C++, no Blade)";               g++ -O3 -march=native "$here/color.cpp" -o color; ./color
echo "== thresholds: 64-byte alignment by size, huge pages by size (C++, no Blade)"
g++ -O3 -march=native "$here/thr.cpp" -o thr; ./thr
echo "== non-temporal stores with a reader behind them (C++, no Blade)"; g++ -O3 -march=native "$here/ntread.cpp" -o ntread; ./ntread
echo "== page faults and peak memory"
for p in saxpy.old saxpy.new saxpy.gf cplx.old cplx.new cplx.gf ro.old ro.new forced.old forced.new steps.old steps.new; do echo "$p $(./rus ./$p 2>&1 >/dev/null | grep rus)"; done
