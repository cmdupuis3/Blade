#!/usr/bin/env python3
"""mem.py <lane log> <work folder> : peak memory of every program a lane's script timed, one run each, grouped as they were timed.
Groups come from the log: the rows of one perf-ab table are one group. Scripts that do not use perf-ab (math, library) are grouped by file name.
An arm under 3/4 of its group's largest peak is marked `<`: it may not store what the others store. A HINT, NOT A STORE AUDIT: an arm can
also peak higher for another reason (a temporary), and a missing store under 1/4 of the total does not show. A group whose largest peak is
under 16 MB is not judged: the runtimes alone take 2 to 5 MB, and differ. Those groups are marked `small`.
The program is started by the harness's rusage_exec, so no interpreter's memory is counted."""
import os, re, subprocess, sys
from pathlib import Path
log, work = Path(sys.argv[1]), Path(sys.argv[2]).resolve(); lane = log.name.split('.')[0].split('-')[0]
repo = os.environ.get('PERF_REPO') or str(Path(__file__).resolve().parents[3]); tool = work / 'rusage_exec'
subprocess.run(['gcc', '-O2', '-o', str(tool), f'{repo}/bench/harness/rusage_exec.c'], check=True)
env = {**os.environ, 'OMP_NUM_THREADS': '1', 'OPENBLAS_NUM_THREADS': '1'}; ru = work / 'rusage.txt'
def peak(cmd, cwd):
    if ru.exists(): ru.write_text('')
    try: r = subprocess.run(['/bin/sh', '-c', f'exec {tool} {ru} env {cmd}'], cwd=cwd, env=env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=120)
    except subprocess.TimeoutExpired: return None
    t = ru.read_text().split() if ru.exists() else []
    return int(t[0]) / 1024 if r.returncode == 0 and t else None
files = [p for p in work.rglob('*') if p.is_file() and os.access(p, os.X_OK)]
def locate(path, header):
    """an executable named in a table: absolute, or relative to a folder the script had entered or cut from the name"""
    if os.path.isabs(path): return Path(path) if os.path.isfile(path) else None
    tail = path[2:] if path.startswith('./') else path
    hits = [p for p in files if str(p).endswith('/' + tail)]
    named = [p for p in hits if header and header in p.parts]
    return (named or hits or [None])[0] if len(named or hits) <= 1 or named else None
groups, header = [], ''
row = re.compile(r'^\s*[\d.]+ ms median .*? x\s*([\d.]+) of first\s+(.*\S)\s*$')
for line in log.read_text(errors='replace').splitlines():
    if m := re.match(r'^=+ *(\S.*)', line): header = m.group(1)
    if m := row.match(line):
        if not groups or groups[-1][2]: groups.append([header, [], False])
        groups[-1][1].append(m.group(2))
    elif groups: groups[-1][2] = True
todo = [(h[:60], [(c, c.split()[-1]) for c in cs], h.split()[0] if h else '') for h, cs, _ in groups]
if lane in ('math', 'library'):
    ends = {'math': 'cpp llvm gcc16 clang mvec gfort ifxp ifx', 'library': 'bc bl g16 cl gf ifx'}[lane].split(); by = {}
    for p in files:
        s, _, e = p.name.rpartition('.')
        if s and e in ends and p.parent == work: by.setdefault(s, []).append(p)
    todo = [(s, [(str(p), str(p)) for p in sorted(ps, key=lambda p: ends.index(p.suffix[1:]))], '') for s, ps in sorted(by.items())]
if lane == 'folds': print('folds: one program per compiler holds every idiom, so a peak says nothing about one idiom; the review checks the stores in the machine code')
low = small = 0
for name, arms, h in todo:
    got = []
    for cmd, path in arms:
        p = locate(path, h); label = path.replace(str(work) + '/', '')
        if p is None: got.append((label, None)); continue
        got.append((label, peak(cmd.replace(path, str(p)), p.parent)))
    top = max((v for _, v in got if v), default=0)
    judged = top >= 16; small += not judged; cells = []
    for l, v in got:
        flag = judged and v is not None and v < 0.75 * top; low += flag
        cells.append(f"{l} {'?' if v is None else f'{v:.0f}'}{' <' if flag else ''}")
    print(f"{name}{'' if judged else ' (small)'}: MB: " + ', '.join(cells))
print(f'{len(todo)} groups, {small} too small to judge, {low} arms under 3/4 of their group\'s largest peak')
