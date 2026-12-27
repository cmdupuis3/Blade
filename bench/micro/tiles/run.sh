#!/usr/bin/env bash
# run.sh [part...] : builds and times what bench/notes/perf-review-2026-12-26.md (section 11) reports. Parts: kernels tiles small packed groups; oldnew teams
#   PERF_BLADE  the compiler under test (default: this worktree's build)
#   PERF_BLADE_OLD  the compiler `oldnew` compares it with (needed for that part only)
#   KERNELS     the bench kernels of part `kernels` (default: all eight)
#   OUT         where the programs go (default: a fresh folder beside this script's worktree lane)
# Run under perf-time (serial) or on an idle machine. Every program checks or prints its result.
set -u
here="$(cd "$(dirname "$0")" && pwd)"; root="$(cd "$here/../../.." && pwd)"
B="${PERF_BLADE:-$root/bin/Release/net10.0/Blade}"
OUT="${OUT:-/home/user/perf/lanes/a4/out-$(date +%s)}"; mkdir -p "$OUT"
TC=/home/user/perf/tc; AB="${PERF_AB:-/home/user/perf/bin/perf-ab}"; TIME="${PERF_TIME:-/home/user/perf/bin/perf-time}"
CC="$TC/gnu/bin/gcc"; RP="-Wl,-rpath,$TC/gnu/lib"; BLAS=/usr/lib/x86_64-linux-gnu/libopenblas.so.0
export BLADE_BLAS=0 BLADE_OMP_THREADS=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
F='completed in +([0-9.eE+-]+)'
parts=("$@"); [ ${#parts[@]} = 0 ] && parts=(kernels tiles small packed groups)
blade() { "$B" compile "$1" -o "$2" --print "$3" >/dev/null || echo "BLADE FAILED: $1"; }
fortran() { # <kernel>
  cd "$OUT";   PATH="$TC/fbin:$PATH" bash "$root/bench/fortran/build_gfortran.sh" "$OUT/$1.gf" -O3 -march=native -ffp-contract=fast -DBENCH_LICENSED -fopenmp-simd "-Wl,-rpath,$TC/gnu/lib" -- "$root/bench/kernels/$1/expert.f90" 2>/dev/null
  cd "$OUT";   PATH="$TC/fbin:$PATH" BENCH_INTEL_BIN="$TC/fbin" bash "$root/bench/fortran/build_ifx.sh" "$OUT/$1.ifx" -O3 -xHost -fp-model=precise -mllvm -fp-contract=fast -DBENCH_LICENSED -qopenmp-simd "-Wl,-rpath,$TC/intel/lib" -- "$root/bench/kernels/$1/expert.f90" 2>/dev/null
}
for part in "${parts[@]}"; do case $part in
kernels)   # the eight bench kernels, whole timed region, against gfortran, ifx and the C in c/
  for k in ${KERNELS:-gram antisym comoment3 tensorop groupagg groupagg_dyn hashjoin maskagg}; do
    blade "$root/bench/kernels/$k/$k.blade" "$OUT/$k.blade.out" checksum,input_checksum; fortran $k
    src=$k; def=; [ $k = groupagg_dyn ] && { src=groupagg; def=-DDYN; }
    $CC -O3 -march=native -fopenmp-simd $def -idirafter /usr/include/x86_64-linux-gnu -I"$here/c" -o "$OUT/$k.c" "$here/c/$src.c" $BLAS -lm $RP
    echo "== $k"; "$TIME" "$AB" -n 9 --field "$F" "$OUT/$k.blade.out" "$OUT/$k.gf" "$OUT/$k.ifx" "$OUT/$k.c"
  done ;;
tiles)     # the tile drivers alone against OpenBLAS (UNEQUAL: a library)
  inc="$(dirname "$B")/cpp"
  g++ -std=c++17 -O3 -march=native -ffp-contract=fast -I"$inc" -I/usr/include/x86_64-linux-gnu -o "$OUT/tilebench" "$here/tilebench.cpp" -lopenblas
  for s in "gemm 24 65 24" "gemm 61 61 61" "gemm 101 101 101" "gemm 301 299 307" "gemm 1003 1001 997" "syrk 97 513" "syrk 301 257" "syrk 1601 1001" "anti 101 401" "anti 1201 401" "sym3 171 201"; do
    echo "$s: $("$TIME" "$OUT/tilebench" $s)"; case $s in sym3*) ;; *) echo "$s: $("$TIME" "$OUT/tilebench" $s -l)";; esac
  done
  if grep -q "struct FixedGemm" "$inc/blade_packed_gemm.hpp"; then   # the extents in the type: loop, run-time tile, fixed tile, OpenBLAS
    g++ -std=c++17 -O3 -march=native -ffp-contract=fast -I"$inc" -I/usr/include/x86_64-linux-gnu -o "$OUT/gemmsizes" "$here/gemmsizes.cpp" -lopenblas && "$TIME" "$OUT/gemmsizes"
  fi ;;
small)     # products written as maps
  blade "$here/mm.blade" "$OUT/mm" r; "$TIME" "$AB" -n 9 --field "$F" "$OUT/mm"
  for x in mm_3_5_7 mm_8_8_8 mm_16_16_16; do   # the crossover: the i-t-j loop against the tile
    BLADE_GEMM_TILE=0 blade "$here/$x.blade" "$OUT/$x.loop" s; blade "$here/$x.blade" "$OUT/$x.tile" s
    echo "== $x"; "$TIME" "$AB" -n 21 --field "$F" "$OUT/$x.loop" "$OUT/$x.tile"
  done
  for n in 8:200000 10:100000 24:20000; do s=${n#*:}; n=${n%:*}
    blade "$here/m$n.blade" "$OUT/m$n" s
    "$TC/fbin/gfortran" -O3 -march=native -ffp-contract=fast -fopenmp-simd -cpp -DNN=$n -DNS=$s -J"$OUT" -o "$OUT/f$n" "$here/small.f90" $RP
    "$TC/fbin/ifx" -O3 -xHost -fp-model=precise -fpp -qopenmp-simd -DNN=$n -DNS=$s -module "$OUT" -o "$OUT/i$n" "$here/small.f90" "-Wl,-rpath,$TC/intel/lib"
    echo "== n=$n"; "$TIME" "$AB" -n 9 --field "$F" "$OUT/m$n" "$OUT/f$n" "$OUT/i$n"
  done ;;
packed)    # y = S v over packed symmetric storage, 20 steps of p = 2003
  for f in sv_fun sv_dc sv_dense; do blade "$here/$f.blade" "$OUT/$f" r; done
  $CC -O3 -march=native -fopenmp-simd -I"$here/c" -o "$OUT/spmv" "$here/c/spmv.c" -lm $RP
  "$TIME" "$AB" -n 9 --field "$F" "$OUT/sv_fun" "$OUT/sv_dc" "$OUT/sv_dense" "$OUT/spmv" ;;
groups)    # gap G71: BLADE_GROUP_AGG=0 (CSR, gather, peels) against the default (one pass), gfortran, ifx, C; two sizes
  for k in groupagg groupagg_dyn; do for size in 1000003:1009 4000037:100003; do n=${size%:*}; g=${size#*:}; t="$OUT/$k.$n"
    def=; [ $k = groupagg_dyn ] && def=-DDYN
    for x in "bench/kernels/$k/$k.blade $t.blade" "bench/kernels/$k/expert.f90 $t.f90" "bench/micro/tiles/c/groupagg.c $t.c"; do set -- $x
      sed -E "s/\\b1000003\\b/$n/g; s/\\b1009\\b/$g/g" "$root/$1" > "$2"; done
    BLADE_GROUP_AGG=0 blade "$t.blade" "$t.csr" checksum,input_checksum; blade "$t.blade" "$t.pass" checksum,input_checksum
    (cd "$OUT"; PATH="$TC/fbin:$PATH" bash "$root/bench/fortran/build_gfortran.sh" "$t.gf" -O3 -march=native -ffp-contract=fast -DBENCH_LICENSED -fopenmp-simd "-Wl,-rpath,$TC/gnu/lib" -- "$t.f90"
     PATH="$TC/fbin:$PATH" BENCH_INTEL_BIN="$TC/fbin" bash "$root/bench/fortran/build_ifx.sh" "$t.ifx" -O3 -xHost -fp-model=precise -mllvm -fp-contract=fast -DBENCH_LICENSED -qopenmp-simd "-Wl,-rpath,$TC/intel/lib" -- "$t.f90") 2>/dev/null
    $CC -O3 -march=native -fopenmp-simd $def -idirafter /usr/include/x86_64-linux-gnu -I"$here/c" -o "$t.cc" "$t.c" -lm $RP
    echo "== $k, $n rows, $g groups"; "$TIME" "$AB" -n 9 --field "$F" "$t.csr" "$t.pass" "$t.gf" "$t.ifx" "$t.cc"
    for e in csr pass gf ifx cc; do echo "$e: $("$t.$e" | grep -i checksum | tr '\n' ' ')"; done
  done; done ;;
teams)     # does a thread team pay at 97 x 101 x 103? PERF_BLADE_OLD against PERF_BLADE at 1, 2 and 4 threads
  for f in omp_map_400:s omp_map_once:s; do v=${f#*:}; f=${f%:*}
    (unset BLADE_OMP_THREADS; "${PERF_BLADE_OLD:?set PERF_BLADE_OLD}" compile "$here/$f.blade" -o "$OUT/$f.old" --print $v >/dev/null; blade "$here/$f.blade" "$OUT/$f.new" $v)
    for t in 1 2 4; do echo "== $f, $t threads"; OMP_NUM_THREADS=$t "${PERF_TIME_MT:-/home/user/perf/bin/perf-time-mt}" "$AB" -n 9 --field "$F" "$OUT/$f.old" "$OUT/$f.new"; done
  done ;;
oldnew)    # two compilers alternated in one job: packed matvec, equijoin folds, ten row actions (row_action_lanes.patch)
  for f in sv_fun:r join_big:checksum rowact:r; do v=${f#*:}; f=${f%:*}
    "${PERF_BLADE_OLD:?set PERF_BLADE_OLD}" compile "$here/$f.blade" -o "$OUT/$f.old" --print $v >/dev/null; blade "$here/$f.blade" "$OUT/$f.new" $v
    echo "== $f"; "$TIME" "$AB" -n 9 --field "$F" "$OUT/$f.old" "$OUT/$f.new"
  done ;;
esac; done
