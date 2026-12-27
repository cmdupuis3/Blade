#!/usr/bin/env bash
# run.sh [workdir] [names...]: build every arm of the census of maps, check the answers against each other, audit the
# stores and print ns per cell (medians of 7 alternated rounds). PERF_BLADE = the compiler under test (default: this
# worktree's build); SIZES = s (n = 1003), l (n = 2000003) or s,l; ARMS = a subset of the arms in census.py.
# To compare two compilers, run it twice with different work folders and the same names.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
export PERF_BLADE=${PERF_BLADE:-$here/../../../bin/Release/net10.0/Blade}
work=${1:-$here/work}; shift || true
sizes=${SIZES:-s,l}; arms=${ARMS:-cpp,llvm,gcc16,clang,mvec,gfort,ifxp,ifx}
timer=$(command -v perf-time || echo /home/user/perf/bin/perf-time); [ -x "$timer" ] || timer="taskset -c 3"
names=("$@"); [ ${#names[@]} -gt 0 ] || mapfile -t names < <(cd "$here" && python3 -c "import idioms; print('\n'.join(idioms.I))")
python3 "$here/census.py" build "$work" -s "$sizes" -a "$arms" "${names[@]}"
python3 "$here/census.py" check "$work" -s "$sizes" -a "$arms" "${names[@]}"
for s in ${sizes//,/ }; do python3 "$here/store_audit.py" "$work" "$s" | tail -n 1; done
# a few idioms at a time: the reserved core is shared, and a job on it has a time limit
for ((i = 0; i < ${#names[@]}; i += 6)); do
  $timer python3 "$here/census.py" time "$work" -s "$sizes" -a "$arms" "${names[@]:i:6}"
done
