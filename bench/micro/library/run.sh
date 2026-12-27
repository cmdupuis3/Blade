#!/usr/bin/env bash
# Structured and irregular data, and the library (the performance review of 2026-12-26, section 15).
# The programs are in relational/, linalg/, transforms/, ad/ and rng/; measure.py finds an item by its name.
#   ./run.sh                 build every program, then time them (reserved core, one program at a time)
#   ./run.sh cmpd2 grp2k     only those items
# $PERF_BLADE is the compiler (default: this checkout's), $OUT the build folder, $ROUNDS the rounds.
set -uo pipefail
cd "$(dirname "$0")"
export PERF_BLADE=${PERF_BLADE:-$(cd ../../.. && pwd)/bin/Release/net10.0/Blade}
export OUT=${OUT:-/home/user/perf/lanes/b4/run-$(basename "$(dirname "$(dirname "$(dirname "$(dirname "$PERF_BLADE")")")")")}
export OPENBLAS_NUM_THREADS=1 BLADE_LLVM_CLANG=${BLADE_LLVM_CLANG:-/usr/bin/clang}
mkdir -p "$OUT/inc"
# the conda g++ sees neither header folder of the system; these are the LAPACK ones the C programs need
cp /usr/include/lapack*.h /usr/include/x86_64-linux-gnu/openblas-pthread/{cblas,openblas_config}.h "$OUT/inc/"
items=("$@")
[ ${#items[@]} -gt 0 ] || items=(cmpd2 cmpdkey tabdom bandmv band1 grp2k grpdyn grpmed uniq selsort sort1
  lu lublas inv det qr chol gapply smallsolve small3 adelem adrec adsten jvplin
  sym1 symv decomp packmap packdense rng_uniform rng_uniform_at rng_normal rng_normal_at rng_exponential_at fft1 fft2 fft2b adeleq)
echo "compiler: $PERF_BLADE"
python3 measure.py build "${items[@]}"
for i in "${items[@]}"; do /home/user/perf/bin/perf-time python3 measure.py time -n "${ROUNDS:-9}" "$i"; done
