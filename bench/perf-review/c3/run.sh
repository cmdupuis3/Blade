#!/usr/bin/env bash
# Lane c3, threads: every number of bench/notes/perf-review/c3.md.
#   PERF_BLADE=<compiler>  the compiler under test (default: this worktree's build)
#   PERF_BASE=<compiler>   the "before" compiler (default: the review's baseline)
#   PERF_THREADS="1 2 4"   team sizes; 1 runs on the reserved core, more on all cores
#   PERF_OUT=<folder>      where programs are built (default: a new temporary folder)
# Prints, per program and team size, the medians of: the baseline's serial build, the baseline's threaded build,
# the new serial build, the new threaded build. Before that, the store audit: peak memory of each program.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); root=$(cd "$here/../../.." && pwd)
new=${PERF_BLADE:-$root/bin/Release/net10.0/Blade}; base=${PERF_BASE:-/home/user/perf/base/bin/Release/net10.0/Blade}
out=${PERF_OUT:-$(mktemp -d)}; tools=${PERF_TOOLS:-/home/user/perf/bin}; rounds=${PERF_ROUNDS:-9}
export BLADE_BLAS=0
mkdir -p "$out"; cd "$out"
kernels=${PERF_KERNELS:-"fusedchain dot saxpy onepass stencil twofir haloadjoint gram"}
python3 "$here/fullsize.py" "$root/bench/kernels" $kernels
cp "$here"/*.blade .
extra="collapse_outer collapse_index threaded_fold licensed_step short_groups"
for k in $kernels $extra; do
  case " $extra " in *" $k "*) p=s;; *) p=checksum,input_checksum;; esac
  for c in base new; do
    b=${!c}
    BLADE_OMP_THREADS=1 "$b" compile $k.blade --print $p -o $k.$c.ser > /dev/null
    "$b" compile $k.blade --print $p -o $k.$c.omp > /dev/null
  done
done
echo "== store audit (peak memory at one thread; the arrays a program names must all be there)"
for k in $kernels $extra; do python3 "$here/touched.py" ./$k.{base,new}.{ser,omp}; done
for t in ${PERF_THREADS:-1 2 4}; do
  timer=$tools/perf-time; [ "$t" = 1 ] || timer=$tools/perf-time-mt
  for k in $kernels $extra; do
    echo "== $k, $t thread(s)"
    $timer "$tools/perf-ab" -n "$rounds" -t "$t" --field 'completed in ([0-9.e-]+)s' ./$k.base.ser ./$k.base.omp ./$k.new.ser ./$k.new.omp
  done
done
if [ -z "${PERF_SKIP_TEAM:-}" ]; then
  g++ -O3 -march=native -fopenmp -o team "$here/team.cpp"
  for t in ${PERF_THREADS:-1 2 4}; do for gap in 0 200 5000; do OMP_NUM_THREADS=$t $tools/perf-time-mt ./team $gap; done; done
fi
# From which length does a team pay? The same recurrence at four lengths, once with every licensed loop threaded
# (cutoff 0) and once with the default cutoff of 500,000 cells, under which all four are serial.
# Only meaningful on an idle machine: with other work on the cores each step waits for a thread that is not running.
if [ -z "${PERF_SKIP_LENGTH:-}" ]; then
  for spec in "20011 5001" "50021 2001" "100003 1001" "200003 501"; do
    set -- $spec
    sed "s/Idx<20011>/Idx<$1>/; s/Idx<5001>/Idx<$2>/; s/x(5000)/x($(( $2 - 1 )))/" "$here/step_length.blade" > step$1.blade
    for cut in 0 500000; do BLADE_OMP_MIN_LENGTH=$cut "$new" compile step$1.blade --print s -o step$1.c$cut > /dev/null; done
    for t in ${PERF_THREADS:-1 2 4}; do
      echo "== step on $1 cells, $t thread(s): cutoff 500000 against 0"
      $tools/perf-time-mt "$tools/perf-ab" -n "$rounds" -t "$t" --field 'completed in ([0-9.e-]+)s' ./step$1.c500000 ./step$1.c0
    done
  done
fi
