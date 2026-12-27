#!/bin/bash
# One-slot build lock + Release build of one worktree.  build.sh <worktree> <who>
# Last line: "BUILD EXIT <code> (...)". Exit code = dotnet's.
WT="$1"; WHO="${2:-anon}"; T0=$(date +%s)
exec 9>/home/user/dr4/locks/build.lock
flock 9
echo "$WHO $WT $(date -Is) pid $$" > /home/user/dr4/locks/owner.txt
T1=$(date +%s)
cd "$WT" || { echo "BUILD EXIT 99 (no such worktree $WT)"; exit 99; }
touch Blade.fsproj
nice -n -10 dotnet build Blade.fsproj -c Release --nologo -v q 2>&1 | tail -30
CODE=${PIPESTATUS[0]}
T2=$(date +%s)
STAMP=$(date -Is -r bin/Release/net10.0/Blade.dll 2>/dev/null || echo MISSING)
echo "BUILD EXIT $CODE (lock wait $((T1-T0)) s, build $((T2-T1)) s, Blade.dll written $STAMP)"
exit $CODE
