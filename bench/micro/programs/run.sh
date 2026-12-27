#!/bin/bash
# Whole programs, Blade against C (and Fortran for l96). Builds everything into $OUT, checks that the answers agree,
# and prints medians of the programs' own timers (no printing inside the timed part).
#   PERF_BLADE   the compiler to measure (default: this worktree's build)
#   PERF_BASE    a second compiler, measured beside it (default: the baseline build, when it exists)
#   ROUNDS       rounds a table (default 9);  PROGRAMS  a subset, e.g. "l96 cg"
cd "$(dirname "$0")" || exit 1
HERE=$PWD; ROOT=$(cd ../../.. && pwd)
BLADE=${PERF_BLADE:-$ROOT/bin/Release/net10.0/Blade}
BASE=${PERF_BASE:-/home/user/perf/base/bin/Release/net10.0/Blade}
OUT=${OUT:-$ROOT/../../lanes/b3/run}; mkdir -p "$OUT/mod"
BIN=/home/user/perf/bin; ROUNDS=${ROUNDS:-9}
# cg50 is cg.blade on a 50 x 50 field: with the baseline compiler the 150 x 150 one takes minutes, because a scalar
# factor is evaluated once a cell. CG_BASE=1 runs that one too, once, by the wall clock.
PROGRAMS=${PROGRAMS:-l96 burgers lyap qg cg50 cg nbody heat}
answers() { grep -vE "completed|F_TRUE|DT =|hd|hl|pi =|cflAcc|iterations|^n =|^u0 =|^f_est" | sed 's/^ *//' | head -4; }
sed 's/150/50/g; s/149/49/g; s/75/25/g' cg.blade > $OUT/cg50.blade; sed 's/N = 150/N = 50/; s/75/25/g' cg.c > $OUT/cg50.c; cp timing.h $OUT/
for p in $PROGRAMS; do
  src=$HERE; [ $p = cg50 ] && src=$OUT
  list=(); print=; [ $p = heat ] && print=checksum
  if [ -x "$BASE" ] && [ $p != cg ]; then BLADE_PRINT=$print "$BASE" compile $src/$p.blade -o $OUT/$p.base >/dev/null 2>&1; list+=("$OUT/$p.base"); fi
  BLADE_PRINT=$print "$BLADE" compile $src/$p.blade -o $OUT/$p.blade >/dev/null 2>&1; list+=("$OUT/$p.blade")
  if [ -f $src/$p.c ]; then
    XCF=; . ./common.sh; gcc16 $src/$p.c $OUT/$p.gcc && list+=("$OUT/$p.gcc"); clang18 $src/$p.c $OUT/$p.clang && list+=("$OUT/$p.clang")
  fi
  [ $p = qg ] && { XCF=-DPACKED; . ./common.sh; gcc16 $HERE/qg.c $OUT/qg.gcc-packed && list+=("$OUT/qg.gcc-packed"); }
  [ $p = nbody ] && { XCF=-DLICENSED; . ./common.sh; clang18 $HERE/nbody.c $OUT/nbody.clang-licensed && list+=("$OUT/nbody.clang-licensed"); }
  if [ -f $p.f90 ]; then XCF=; . ./common.sh; (cd $OUT/mod; gfort $HERE/$p.f90 $OUT/$p.gf; ifx26 $HERE/$p.f90 $OUT/$p.ifx); list+=("$OUT/$p.gf" "$OUT/$p.ifx"); fi
  echo "== $p"; for x in "${list[@]}"; do echo "-- $(basename $x): $($x | answers | tr '\n' ' ' | cut -c1-200)"; done
  $BIN/perf-time $BIN/perf-ab -n $ROUNDS --field 'completed in +([0-9.]+)s' "${list[@]}"
done
if [ "${CG_BASE:-0}" = 1 ] && [ -x "$BASE" ]; then
  "$BASE" compile $HERE/cg.blade -o $OUT/cg.base >/dev/null 2>&1; echo "== cg, baseline compiler, one run"; $BIN/perf-time timeout 1500 $OUT/cg.base | head -4
fi
