#!/usr/bin/env bash
# measure.sh <stage> [name ...] : the final measurement of the performance review, baseline build against final build.
#   preflight   is the machine fit to measure? (runs before every stage; PERF_FORCE=1 goes on in spite of it)
#   bench       the repo's harness, one session per kernel, both builds in each (bench_driver.py). Names: kernels.
#   lanes       each subject's bench/micro/<subject>/run.sh. Names: the folders (streams, stencils, pairs, tiles, math, folds, programs, library, vectors, llvm, threads, storage).
#   lanes-short the same scripts narrowed to the programs the review sets against C or Fortran. llvm and threads have none: skipped.
#   summary     tables from what bench and lanes have left so far
#   all         bench, lanes-short, summary (the full lanes stage is asked for by name)
# PERF_BLADE  the final compiler (required)          PERF_BASE  the baseline (default $PERF_ROOT/base/bin/Release/net10.0/Blade)
# PERF_REPO   the checkout whose bench/ is used (default: the one this script is in)
# PERF_ROOT   the machine's folder for tools and locks (default /home/user/perf); PERF_TC the rival compilers ($PERF_ROOT/tc)
# PERF_CPUS   the cores of a threaded run (default 0-3); PERF_SERIAL_CPU the core of a serial one (default 3)
# PERF_LLVM_CLANG  the clang of the LLVM lane (default /usr/bin/clang)
# PERF_OUT_ROOT  where everything goes (default $PERF_ROOT/final-out, outside the repository)
# For bench: PERF_THREADS="1,2,4" PERF_ROUNDS (default: the harness's rule, 11 or 21) PERF_COOLDOWN=0.1
# PERF_TRY=1  plumbing only: one or two rounds, few programs, under perf-bg, output under .../try. The numbers mean nothing.
# Resumable: a step that ended well leaves <step>.done and is skipped next time; a failed one is run again in a new attempt folder.
# Nothing is ever deleted. A step that hangs is stopped after PERF_STEP_MAX seconds (default 7200).
set -uo pipefail
F=$(cd "$(dirname "$0")" && pwd); export PERF_ROOT=${PERF_ROOT:-/home/user/perf}; P=$PERF_ROOT; BIN=$F/bin; CPUS=${PERF_CPUS:-0-3}
export PERF_TC=${PERF_TC:-$P/tc} PERF_FREEZER=${PERF_FREEZER:-/sys/fs/cgroup/freezer/perfbg}; mkdir -p "$P/queue"
export PERF_BASE=${PERF_BASE:-$P/base/bin/Release/net10.0/Blade} PERF_REPO=${PERF_REPO:-$(cd "$F/../../.." && pwd)}
try=${PERF_TRY:-0}; OUT=${PERF_OUT_ROOT:-$P/final-out}; [[ $try = 1 ]] && OUT=$OUT/try
STEP_MAX=${PERF_STEP_MAX:-7200}
# settings of the caller's shell must not reach a compile or a run
while read -r v; do unset "$v"; done < <(compgen -e | grep -E '^(BLADE_|OMP_|GOMP_|KMP_|OPENBLAS_NUM)')
unset ROUNDS KERNELS SIZES ARMS OUT_DIR PROGRAMS ONLY LANES PERF_WORK PERF_OUT PERF_N PERF_RUN PERF_TMP PERF_AB PERF_TIME PERF_CLANG BUILD_ONLY TIME
export PERF_TIME_MAX=$STEP_MAX BLADE_LLVM_CLANG=${PERF_LLVM_CLANG:-/usr/bin/clang} PYTHONDONTWRITEBYTECODE=1
mempre=(); [[ $try = 1 ]] && mempre=("$BIN/perf-bg")
stage=${1:-}; [[ $# -gt 0 ]] && shift
say() { echo "[$(date -u +%H:%M:%S)] $*"; }
die() { say "STOP: $*"; exit 2; }

preflight() {
  local bad=0 busy
  [[ -n ${PERF_BLADE:-} && -x $PERF_BLADE ]] || die "set PERF_BLADE to the final compiler"
  [[ -x $PERF_BASE ]] || die "no baseline compiler at $PERF_BASE"
  PERF_BLADE=$(readlink -f "$PERF_BLADE"); PERF_BASE=$(readlink -f "$PERF_BASE"); export PERF_BLADE PERF_BASE
  local a b; a=$(sha256sum < "$(dirname "$PERF_BLADE")/Blade.dll"); b=$(sha256sum < "$(dirname "$PERF_BASE")/Blade.dll")
  [[ $a != "$b" ]] || die "the two compilers are the same Blade.dll"
  say "final    $PERF_BLADE  (dll ${a:0:16})"; say "baseline $PERF_BASE  (dll ${b:0:16})"
  say "programs from $PERF_REPO at $(git -C "$PERF_REPO" rev-parse --short HEAD)$([[ -z $(git -C "$PERF_REPO" status --porcelain -- bench) ]] || echo ' WITH LOCAL CHANGES in bench/')"
  say "output   $OUT"
  [[ $try = 1 ]] && { say "PERF_TRY=1: plumbing only"; return; }
  busy=$(top -b -n 2 -d 2 | awk '/^top/{n++} n==2 && $1 ~ /^[0-9]+$/ && $9+0 > 5 && $12 != "top" {print "    " $1, $12, $9 "%"}')
  [[ -z $busy ]] || { say "NOT FIT: other processes use the processor:"; echo "$busy"; bad=1; }
  if flock -n $P/queue/time.lock true; then echo THAWED > "$PERF_FREEZER/freezer.state" 2>/dev/null; else say "NOT FIT: a timing job holds the lock"; bad=1; fi
  [[ $(df --output=avail -BG "$P" | tail -1 | tr -dc 0-9) -ge 10 ]] || { say "NOT FIT: under 10 GB of disk left"; bad=1; }
  [[ $bad = 0 ]] && say "fit" || [[ ${PERF_FORCE:-0} = 1 ]] || die "not fit; PERF_FORCE=1 measures all the same"
  # The shells of this container are confined to cores 0-2 while the lanes work. A threaded run needs all four, so this script (and what
  # it starts, nothing else) is given them, once the machine is found fit and never in a try.
  taskset -cp "$CPUS" $$ > /dev/null; [[ $(taskset -cp $$ | sed 's/.*: //') = "$CPUS" ]] || die "cannot use cores $CPUS: $(taskset -cp $$)"
}

# step <dir> <name> <ok exit codes> <command...> : run once, keep the log, remember that it went well
step() {
  local d=$1 n=$2 ok=$3; shift 3; mkdir -p "$d"
  [[ -f $d/$n.done ]] && { say "$n: done before, skipped"; return 0; }
  local i=1; while [[ -e $d/$n.$i.log ]]; do i=$((i+1)); done
  export STEP_WORK=$d/$n.work$i; mkdir -p "$STEP_WORK"; local t0=$SECONDS
  say "$n: attempt $i"
  timeout -k 20 "$STEP_MAX" "$@" > "$d/$n.$i.log" 2>&1 < /dev/null; local rc=$?
  if [[ $n =~ ^(streams|stencils|pairs|tiles|math|folds|programs|library|vectors|llvm|threads|storage)(-|$) ]]; then "${mempre[@]}" timeout 1800 python3 "$F/mem.py" "$d/$n.$i.log" "$STEP_WORK" > "$d/$n.$i.mem" 2>&1 || say "$n: the memory pass failed; $d/$n.$i.mem"; fi
  if [[ " $ok " == *" $rc "* ]]; then echo "exit $rc, $((SECONDS-t0)) s, attempt $i" > "$d/$n.done"; say "$n: exit $rc after $((SECONDS-t0)) s"
  else say "$n: FAILED, exit $rc after $((SECONDS-t0)) s; $d/$n.$i.log"; tail -n 3 "$d/$n.$i.log" | cut -c1-200 | sed 's/^/    /'; fi
}

bench() {
  local d=$OUT/bench k names=("$@") pre=()
  [[ ${#names[@]} -gt 0 ]] || mapfile -t names < <(cd "$PERF_REPO/bench/kernels" && for k in */; do [[ -f $k/kernel.json ]] && echo "${k%/}"; done)
  export PERF_THREADS=${PERF_THREADS:-1,2,4} PERF_COOLDOWN=${PERF_COOLDOWN:-0.1}
  if [[ $try = 1 ]]; then export PERF_ROUNDS=1; pre=("$BIN/perf-bg"); else exec 9< $P/queue/time.lock; flock -n 9 || die "a timing job holds the lock"; pre=(nice -n -15); fi
  # exit 3 is the harness's "completed, with flags" (AC power unknown is always one here)
  for k in "${names[@]}"; do step "$d/steps" "$k" "0 3" "${pre[@]}" python3 "$F/bench_driver.py" "$k" "$d"; done
  [[ $try = 1 ]] || exec 9<&-
}

# tiles-teams: the tile's team threshold. One program per compiler (threads are a run-time setting), 97 x 101 x 103 products under `where omp`,
# baseline and final alternated at 1, 2 and 4 threads. The final build's tile takes min(threads, multiply-adds >> 18) = at most 3 threads here.
# The programs are bench/micro/tiles/omp_map_{400,once}.blade.
teams() {
  local f t c rc=0 ab=("$BIN/perf-time-mt" "$BIN/perf-ab" -n 9); [[ $try = 1 ]] && ab=("$F/perf-ab1" -n 1)
  for f in omp_map_400 omp_map_once; do
    BLADE_BLAS=0 "$PERF_BASE" compile "$PERF_REPO/bench/micro/tiles/$f.blade" -o "$STEP_WORK/$f.old" --print s || return 1
    BLADE_BLAS=0 "$PERF_BLADE" compile "$PERF_REPO/bench/micro/tiles/$f.blade" -o "$STEP_WORK/$f.new" --print s || return 1
    for t in 1 2 4; do echo "== $f, $t threads (first line of the table: baseline, second: final)"
      for c in old new; do echo "$c: $(OMP_NUM_THREADS=$t "$STEP_WORK/$f.$c" | grep '^ *s = ')"; done
      "${ab[@]}" -t $t --field 'completed in +([0-9.eE+-]+)' "$STEP_WORK/$f.old" "$STEP_WORK/$f.new" || rc=1
    done
  done
  return $rc
}

lane() { # lane <name>: one lane's script, with what it needs. $STEP_WORK is a fresh folder.
  local l=$1 s=$PERF_REPO/bench/micro/${1%-*}/run.sh n=   # stencils-final and stencils-base are one script
  [[ $l = *-base ]] && export PERF_BLADE=$PERF_BASE
  # llvm and storage time without a pin of their own: they run under perf-time as a whole
  case $l:$try in
    tiles-teams:*) teams ;;
    streams:0) PERF_BLADE2=$PERF_BASE A1_OUT=$STEP_WORK bash "$s" ;;
    streams:1) PERF_BLADE2=$PERF_BASE A1_OUT=$STEP_WORK bash "$s" -n 1 dot ;;
    stencils-final:0) PERF_OUT=$STEP_WORK bash "$s" ;;
    stencils-base:0) PERF_OUT=$STEP_WORK bash "$s" ;;
    stencils-*:1) PERF_OUT=$STEP_WORK ROUNDS=1 KERNELS=band bash "$s" ;;
    pairs:0) PERF_WORK=$STEP_WORK bash "$s" && PERF_WORK=$STEP_WORK bash "$s" proto_pairkernel proto_pairaction proto_gs ;;
    pairs:1) PERF_WORK=$STEP_WORK PERF_N=1 bash "$s" pairdist proto_pairkernel proto_pairaction proto_gs ;;
    tiles:0) OUT=$STEP_WORK PERF_BLADE_OLD=$PERF_BASE bash "$s" kernels tiles small packed oldnew ;;
    tiles:1) OUT=$STEP_WORK PERF_BLADE_OLD=$PERF_BASE PERF_AB=$F/perf-ab1 KERNELS=gram bash "$s" kernels packed ;;
    math-final:0) bash "$s" "$STEP_WORK" ;;
    math-base:0) bash "$s" "$STEP_WORK" ;;
    math-*:1) n=$(cd "$(dirname "$s")" && python3 -c "import idioms; print(' '.join(list(idioms.I)[:2]))"); SIZES=s bash "$s" "$STEP_WORK" $n ;;
    folds:0) PERF_WORK=$STEP_WORK bash "$s" ;;
    folds:1) PERF_WORK=$STEP_WORK ROUNDS=1 bash "$s" small ;;
    programs:0) OUT=$STEP_WORK bash "$s" ;;
    programs:1) OUT=$STEP_WORK ROUNDS=1 PROGRAMS="l96 heat" bash "$s" ;;
    library-final:0) OUT=$STEP_WORK bash "$s" ;;
    library-base:0) OUT=$STEP_WORK bash "$s" ;;
    library-*:1) OUT=$STEP_WORK ROUNDS=1 bash "$s" cmpd2 symv ;;
    vectors:0) PERF_TMP=$STEP_WORK PERF_RUN=$BIN/perf-time bash "$s" ;;
    vectors:1) PERF_TMP=$STEP_WORK PERF_RUN=$BIN/perf-time PERF_AB=$F/perf-ab1 bash "$s" ;;
    llvm:0) PERF_OUT=$STEP_WORK BUILD_ONLY=1 bash "$s" && PERF_OUT=$STEP_WORK "$BIN/perf-time" bash "$s" ;;
    llvm:1) PERF_OUT=$STEP_WORK BUILD_ONLY=1 bash "$s" dot recur && PERF_OUT=$STEP_WORK "$BIN/perf-time" bash "$s" -n 1 dot recur ;;
    threads:0) PERF_OUT=$STEP_WORK bash "$s" ;;
    threads:1) PERF_OUT=$STEP_WORK PERF_ROUNDS=1 PERF_THREADS="1 2" PERF_KERNELS="dot" PERF_JOBS=1 bash "$s" ;;
    storage:0) PERF_WORK=$STEP_WORK "$BIN/perf-time" bash "$s" ;;
    storage:1) PERF_WORK=$STEP_WORK ROUNDS=1 KERNELS=recur bash "$s" ;;
    *) echo "no such lane step: $l"; return 2 ;;
  esac
}
short() { # short <name>: the headline rows
  local l=$1 s=$PERF_REPO/bench/micro/${1%-*}/run.sh one=0; [[ $try = 1 ]] && one=1
  [[ $l = *-base ]] && export PERF_BLADE=$PERF_BASE
  # in a try: one round, one or two programs
  pick() { [[ $one = 1 ]] && echo "$1" || echo "$2"; }
  case $l in
    tiles-teams) teams ;;
    streams) PERF_BLADE2=$PERF_BASE A1_OUT=$STEP_WORK bash "$s" -n $(pick 1 11) $(pick saxpy "") ;;
    stencils-final) PERF_OUT=$STEP_WORK ROUNDS=$(pick 1 11) KERNELS=$(pick halofold "haloadjoint band stencil halofold") bash "$s" ;;
    stencils-base) PERF_OUT=$STEP_WORK ROUNDS=$(pick 1 11) KERNELS=halofold bash "$s" ;;   # the other three are bench kernels: stage bench alternates the builds
    pairs) PERF_WORK=$STEP_WORK PERF_N=$(pick 1 9) bash "$s" $(pick tree "pairdist tree heat recur_ring edit_wide gs_long gs_small") ;;
    tiles) OUT=$STEP_WORK PERF_AB=$(pick "$F/perf-ab1" "$BIN/perf-ab") KERNELS=$(pick comoment3 "gram antisym comoment3 tensorop groupagg groupagg_dyn hashjoin maskagg") bash "$s" kernels $(pick "" "small packed") ;;
    math-*) SIZES=s bash "$s" "$STEP_WORK" $(pick exp "exp log sin cos pow tanh sinh cosh log10 atan atan2 magnus if_exp f4_exp i_divvar i4_divvar i4_modinv z_mul z_conj") ;;
    folds) PERF_WORK=$STEP_WORK ROUNDS=$(pick 1 3) bash "$s" $(pick small mid) ;;
    programs) OUT=$STEP_WORK ROUNDS=$(pick 1 9) PROGRAMS=$(pick burgers "l96 burgers lyap qg cg50 cg nbody heat") bash "$s" ;;
    library-*) OUT=$STEP_WORK ROUNDS=$(pick 1 9) bash "$s" $(pick bandmv "cmpd2 cmpdkey tabdom bandmv band1 grp2k grpdyn grpmed uniq lu small3 smallsolve gapply sort1 selsort jvplin adeleq adrec adsten symv") ;;
    # vectors and storage cannot be narrowed by their own means: the script's text up to its first part without a C or Fortran arm is run in its place
    vectors) PERF_TMP=$STEP_WORK PERF_RUN=$BIN/perf-time PERF_AB=$(pick "$F/perf-ab1" "$BIN/perf-ab") bash -c "$(cut_at '== bench kernels: old, new' "$s")" "$s" ;;
    storage) export PERF_WORK=$STEP_WORK ROUNDS=$(pick 1 9); $(pick "" "$BIN/perf-time") bash -c "$(cut_at '== bench kernels, whole program' "$s")" "$s" ;;
    *) echo "no such lane step: $l"; return 2 ;;
  esac
}
cut_at() { grep -qF "echo \"$1" "$2" || { echo "echo 'cut_at: \"$1\" is no longer in $2'; exit 9"; return; }; awk -v m="echo \"$1" 'index($0, m) == 1 {exit} {print}' "$2"; }
lanes_short() {
  local d=$OUT/lanes-short l s names=("$@") pre=()
  [[ ${#names[@]} -gt 0 ]] || names=(streams stencils pairs tiles tiles-teams math folds programs library vectors storage)
  [[ $try = 1 ]] && pre=("$BIN/perf-bg")
  for l in "${names[@]}"; do for s in $(steps_of "$l"); do step "$d" "$s" "0" "${pre[@]}" bash "$F/measure.sh" __short "$s"; done; done
}
steps_of() { case $1 in stencils|math|library) echo "$1-final $1-base" ;; *) echo "$1" ;; esac; }  # three scripts know one compiler: they run twice

lanes() {
  local d=$OUT/lanes l s names=("$@") pre=()
  [[ ${#names[@]} -gt 0 ]] || names=(streams stencils pairs tiles tiles-teams math folds programs library vectors llvm threads storage)
  [[ $try = 1 ]] && pre=("$BIN/perf-bg")
  for l in "${names[@]}"; do for s in $(steps_of "$l"); do step "$d" "$s" "0" "${pre[@]}" bash "$F/measure.sh" __lane "$s"; done; done
}

summary() {
  local f s d
  [[ -d $OUT/bench/sessions ]] && python3 "$F/summary.py" "$OUT/bench"
  for d in "$OUT/lanes-short" "$OUT/lanes"; do [[ -d $d ]] || continue
    echo "== $(basename "$d"): peak memory, arms marked < are under 3/4 of their group's largest (a hint, not a store audit)"
    for f in "$d"/*.mem; do [[ -f $f ]] || continue; echo "-- $(basename "$f" .mem): $(tail -n 1 "$f")"; grep ' <' "$f" | cut -c1-400; done
    echo "== $(basename "$d"): stencils, math and library know one compiler and were run twice, final then base. THEIR TWO BUILDS ARE NOT ALTERNATED: compare each"
    echo "   run's ratios to its own C and Fortran arms, never a time of the final run with a time of the base run."
    echo "== $(basename "$d"): words to look at in the logs"
    grep -aiEn 'differ|mismatch|FAILED|not as expected|error|refused|no such file|cut_at' "$d"/*.log 2>/dev/null | sed "s#$d/##" | cut -c1-220 | head -60
  done
  echo "== steps"
  for f in "$OUT"/bench/steps/*.log "$OUT"/lanes-short/*.log "$OUT"/lanes/*.log; do [[ -f $f ]] || continue
    s=${f%.*.log}; d=$(basename "$(dirname "$s")"); [[ -f $s.done ]] && echo "$d/$(basename "$s"): $(cat "$s.done")" || echo "$d/$(basename "$s"): NOT DONE"; done | sort -u
}

case $stage in
  __lane) lane "$1"; exit $? ;;
  __short) short "$1"; exit $? ;;
  preflight) preflight ;;
  bench) preflight; bench "$@" ;;
  lanes) preflight; lanes "$@" ;;
  summary) summary ;;
  lanes-short) preflight; lanes_short "$@" ;;
  all) preflight; bench; lanes_short; summary ;;
  *) sed -n '2,19p' "$0"; exit 2 ;;
esac
