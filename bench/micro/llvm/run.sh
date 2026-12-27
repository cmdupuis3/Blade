#!/usr/bin/env bash
# run.sh [-n rounds] [name ...]: both lanes over the programs of this folder and the bench kernels.
# Prints the kernel time of each arm ("completed in") and its ratio to the C++ lane.
#   PERF_BLADE  the compiler measured (default: this worktree's build)
#   PERF_BASE   a second compiler, for "before" columns (default: none)
#   PERF_CLANG  a second clang for the LLVM lane, e.g. /home/user/perf/tc/llvm/bin/clang (default: none)
#   ARMS        extra settings of PERF_BLADE's LLVM lane, space separated, each one a BLADE_LLVM_FACTS value
#               or a setting: ARMS="arith:off flatten:off BLADE_VECTOR_MATH=off BLADE_VECTOR_WIDTH=256 BLADE_CHECK_REPLAY=off"
# One value is printed by each program, so no array output is timed. Run it alone on a quiet core:
#   /home/user/perf/bin/perf-time ./run.sh dot recur      (the build runs under the lock too; build first with BUILD_ONLY=1)
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd); root=$(cd "$here/../../.." && pwd)
n=9; [ "${1:-}" = "-n" ] && { n=$2; shift 2; }
new=${PERF_BLADE:-$root/bin/Release/net10.0/Blade}; out=${PERF_OUT:-$here/out}; mkdir -p "$out"
export BLADE_OMP_THREADS=1 BLADE_BLAS=0
names=("$@")
if [ ${#names[@]} -eq 0 ]; then
  names=($(cd "$here" && ls *.blade | sed 's/\.blade$//') antisym band comoment3 dot fusedchain gram groupagg groupagg_dyn
         haloadjoint maskagg onepass pairaction pairkernel pm50_stride pm51_gather pm56_mask pm56_member_large pm56_member_small
         recur saxpy st05_costly stencil tensorop twofir)
fi
build() { # compiler lane-variables tag program source
  local exe="$out/$4.$3"; [ -x "$exe" ] && [ "$exe" -nt "$5" ] && [ "$exe" -nt "$1" ] && return
  local print=checksum; grep -q 'input_checksum' "$5" && print=checksum,input_checksum
  env $2 "$1" compile "$5" -o "$exe" --print "$print" > "$exe.log" 2>&1 || { echo "build failed: $4 $3 (see $exe.log)" >&2; rm -f "$exe"; }
  grep -h 'llvm lane refused' "$exe.log" >&2 || true
}
L="BLADE_LLVM=1 BLADE_LLVM_CLANG=${BLADE_LLVM_CLANG:-/usr/bin/clang}"
for k in "${names[@]}"; do
  src="$here/$k.blade"; [ -f "$src" ] || src="$root/bench/kernels/$k/$k.blade"
  tags=(cpp); build "$new" "BLADE_LLVM=" cpp "$k" "$src"
  if [ -n "${PERF_BASE:-}" ]; then
    build "$PERF_BASE" "BLADE_LLVM=" cpp-before "$k" "$src"; build "$PERF_BASE" "$L" llvm-before "$k" "$src"; tags+=(cpp-before llvm-before)
  fi
  build "$new" "$L" llvm "$k" "$src"; tags+=(llvm)
  for a in ${ARMS:-}; do
    set_to="BLADE_LLVM_FACTS=$a"; [[ $a == *=* ]] && set_to=$a; t="llvm-${a//[:=]/-}"
    build "$new" "$L $set_to" "$t" "$k" "$src"; tags+=("$t")
  done
  if [ -n "${PERF_CLANG:-}" ]; then build "$new" "BLADE_LLVM=1 BLADE_LLVM_CLANG=$PERF_CLANG" llvm-clang2 "$k" "$src"; tags+=(llvm-clang2); fi
  [ -n "${BUILD_ONLY:-}" ] && continue
  cmds=(); for t in "${tags[@]}"; do [ -x "$out/$k.$t" ] && cmds+=("$out/$k.$t"); done
  echo "== $k"; "$(command -v perf-ab || echo /home/user/perf/bin/perf-ab)" -n "$n" --field 'completed in ([0-9.eE+-]+) ?s' "${cmds[@]}" | sed "s#$out/##"
done
