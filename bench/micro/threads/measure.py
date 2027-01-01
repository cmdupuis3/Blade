# measure.py: what run.sh runs. Sections of the table it prints:
#   programs  the serial and the threaded build, by the baseline compiler and by the one under test
#   length    a recurrence whose steps are threaded at any length (cutoff 0) against the default cutoff of 500,000
#             cells, under which these are serial: from which length does a team pay?
#   chain, sched, team  hand-written OpenMP (chain.cpp, sched.cpp, team.cpp): their own lines, printed last
# Times are the programs' own ("completed in"): allocation, input and kernel. Every ratio is against the baseline
# compiler's SERIAL build, measured in the same job, in alternating order.
import json, os, re, shutil, statistics, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
E = os.environ
FIELD = re.compile(r'completed in ([0-9.eE+-]+)s')

def job(threads, rounds, exes):                      # runs under the timing tool
    env = {**E, 'OMP_NUM_THREADS': str(threads)}
    t = {x: [] for x in exes}
    for r in range(rounds + 1):
        for x in (exes if r % 2 == 0 else exes[::-1]):
            o = subprocess.run([x], env=env, capture_output=True, text=True)
            if o.returncode: sys.exit(f'{x} failed: {o.stderr[-300:]}')
            if r: t[x].append(float(FIELD.findall(o.stdout)[-1]) * 1e3)
    print(json.dumps(t))

if len(sys.argv) > 1 and sys.argv[1] == 'job':
    job(int(sys.argv[2]), int(sys.argv[3]), sys.argv[4:]); sys.exit()

start = time.time()
here, out = E['PERF_HERE'], E['PERF_OUT']
comp = {'base': E['PERF_BASE'], 'new': E['PERF_BLADE']}
rounds = int(E.get('PERF_ROUNDS', 9)); teams = [int(x) for x in E.get('PERF_THREADS', '1 2 4').split()]
tools = E.get('PERF_TOOLS', '/home/user/perf/bin')
kernels = E.get('PERF_KERNELS', 'fusedchain dot saxpy onepass stencil twofir haloadjoint gram recur').split()
extra = ['collapse_outer', 'collapse_index', 'threaded_fold', 'licensed_step', 'short_groups']
lengths = [(20011, 5001), (50021, 2001), (100003, 1001), (200003, 501)]
os.chdir(out)
def say(s): print(f'[{(time.time() - start) / 60:4.1f} min] {s}', flush=True)
def timer(threads):
    tool = os.path.join(tools, 'perf-time' if threads == 1 else 'perf-time-mt')
    return [tool] if os.path.exists(tool) else []

subprocess.run([sys.executable, f'{here}/fullsize.py', f'{E["PERF_ROOT"]}/bench/kernels', *kernels], check=True)
for k in extra: shutil.copy(f'{here}/{k}.blade', '.')
src = open(f'{here}/step_length.blade').read()
for n, steps in lengths:
    open(f'step{n}.blade', 'w').write(src.replace('Idx<20011>', f'Idx<{n}>').replace('Idx<5001>', f'Idx<{steps}>').replace('x(5000)', f'x({steps - 1})'))

def build(b):
    who, prog, exe, printed, env = b
    r = subprocess.run([comp[who], 'compile', f'{prog}.blade', '--print', printed, '-o', exe], env={**E, **env}, capture_output=True, text=True)
    if r.returncode or not os.path.exists(exe): sys.exit(f'{exe}: {r.stdout[-400:]}{r.stderr[-400:]}')
todo = [(w, k, f'{k}.{w}.{v}', 'checksum,input_checksum' if k in kernels else 's', {'BLADE_OMP_THREADS': '1'} if v == 'ser' else {})
        for k in kernels + extra for w in comp for v in ('ser', 'omp')]
todo += [('new', f'step{n}', f'step{n}.cut{c}', 's', {'BLADE_OMP_MIN_LENGTH': str(c)}) for n, _ in lengths for c in (500000, 0)]
say(f'building {len(todo)} programs')
with ThreadPoolExecutor(int(E.get('PERF_JOBS', 4))) as pool: list(pool.map(build, todo))
for c in ('chain', 'sched', 'team'):
    subprocess.run(['g++', '-std=c++17', '-O3', '-march=native', '-ffp-contract=fast', '-fno-trapping-math', '-fwrapv', '-fopenmp', '-o', c, f'{here}/{c}.cpp'], check=True)
say('built')

def audit(exes):
    """The answers agree (to 1e-9), and the peak memory of each program in MB."""
    vals, mem = [], []
    for x in exes:
        p = subprocess.Popen(['/bin/sh', '-c', f'exec {x} > {x}.txt'], env={**E, 'OMP_NUM_THREADS': '1'})
        _, st, ru = os.wait4(p.pid, 0)
        text = open(f'{x}.txt').read()
        vals.append([float(v) for v in re.findall(r'^\w+ = ([-0-9.eE+]+)$', text, re.M)]); mem.append(ru.ru_maxrss / 1024)
        if st or not vals[-1]: sys.exit(f'{x}: no answer')
    same = all(len(v) == len(vals[0]) and all(abs(a - b) <= 1e-9 * max(1, abs(a)) for a, b in zip(v, vals[0])) for v in vals)
    return ('same' if same else 'DIFFER'), '/'.join(f'{m:.0f}' for m in mem)
def times(threads, exes):
    r = subprocess.run(timer(threads) + [sys.executable, f'{here}/measure.py', 'job', str(threads), str(rounds), *exes], capture_output=True, text=True)
    if r.returncode: return None
    return json.loads(r.stdout)

results, rows = {}, []
for name, exes in [(k, [f'./{k}.{w}.{v}' for w in ('base', 'new') for v in ('ser', 'omp')]) for k in kernels + extra] \
                + [(f'step {n}', [f'./step{n}.cut500000', f'./step{n}.cut0']) for n, _ in lengths]:
    agree, mem = audit(exes)
    for t in teams:
        r = times(t, exes)
        if r is None: rows.append((name, t, None, agree, mem)); say(f'{name}, {t} threads: FAILED or over time'); continue
        results[f'{name}/{t}'] = r
        rows.append((name, t, [(statistics.median(r[x]), min(r[x]), (max(r[x]) - min(r[x])) / statistics.median(r[x])) for x in exes], agree, mem))
    say(f'{name} timed')
json.dump(results, open('results.json', 'w'))
own = []
for t in teams:
    env = {**E, 'OMP_NUM_THREADS': str(t)}
    for cmd in [['./chain', n] for n in ('50021', '500009', '2000003')] + [['./sched', n] for n in ('201', '1201', '8003')] + [['./team', g] for g in ('0', '200', '5000')]:
        own.append(subprocess.run(timer(t) + cmd, env=env, capture_output=True, text=True).stdout)
say('done')

print(f'\nbaseline {comp["base"]}\nunder test {comp["new"]}\nms: median (min); x: median over the first column\'s; spread: the largest (max - min) / median of the row')
head = f'{"program":<15}{"T":>2}  {"base serial":>18}  {"base threaded":>18} {"x":>5}  {"new serial":>18} {"x":>5}  {"new threaded":>18} {"x":>5}  {"spread":>6}  answers  MB'
print(head + '\n' + '-' * len(head))
cell = lambda c: f'{c[0]:9.2f} ({c[1]:.2f})'.rjust(18)
for name, t, c, agree, mem in rows:
    if name.startswith('step') and name == f'step {lengths[0][0]}' and t == teams[0]:
        print(f'\n{"cells a step":<15}{"T":>2}  {"cutoff 500,000":>18}  {"cutoff 0":>18} {"x":>5}')
    if c is None: print(f'{name:<15}{t:>2}  FAILED'); continue
    line = f'{name:<15}{t:>2}  {cell(c[0])}' + ''.join(f'  {cell(x)} {x[0] / c[0][0]:5.2f}' for x in c[1:])
    print(line + f'  {100 * max(x[2] for x in c):5.0f}%  {agree:<7}  {mem}')
print('\n' + ''.join(own))
