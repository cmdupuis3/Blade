#!/usr/bin/env bash
# Which vector names the executables of variants.blade call, and whether any is left for libmvec to provide.
# For each build: the undefined symbols that begin with _ZGV (must be none), whether libmvec is loaded, the vector names
# called from outside the header's own functions, and the names defined.
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd); blade=${PERF_BLADE:-$here/../../../bin/Release/net10.0/Blade}
work=${1:-$here/work}; mkdir -p "$work"; export BLADE_EXE_CACHE=0
abi='_ZGV[bcde][NM][0-9]+v+_[a-z0-9]+'
for build in "" "BLADE_VECTOR_WIDTH=512" "BLADE_VECTOR_WIDTH=256" "BLADE_MARCH=x86-64-v3" "BLADE_MARCH=x86-64-v4" "BLADE_MARCH=x86-64-v2" "BLADE_FP_REPRO=1"; do
  exe=$work/variants.out; rm -f "$exe"
  env $build "$blade" compile "$here/variants.blade" -o "$exe" --print sum > "$work/log" 2>&1 || { echo "[$build] build failed"; tail -3 "$work/log"; continue; }
  echo "[${build:-default}] undefined _ZGV: $(nm -u "$exe" | grep -cE '_ZGV')  loads libmvec: $(ldd "$exe" | grep -c mvec)"
  echo "  called: $(objdump -d --no-show-raw-insn "$exe" | awk '/^[0-9a-f]+ </{f=$2} /call|jmp/{if (f !~ /^<_ZGV[bcde][NM]/) print}' | grep -oE "$abi" | sort | uniq -c | awk '{printf "%s x%s  ", $2, $1}')"
  echo "  defined: $(nm "$exe" | grep -oE " [tTwW] $abi" | wc -l)"
done
