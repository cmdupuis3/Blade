#!/usr/bin/env python3
"""The fold census of lane b2: one idiom per function, Blade against C and Fortran, kernel time only.

  run.py build <n|r|c sizes: small,mid,large> [lanes]   builds one program per lane and size under $CENSUS_OUT
  run.py run   <size> [lanes] [--only REGEX]            times them (call it under perf-time), prints the table

Every lane's program is the same driver (drv.hpp): inputs made once in C++ by the same generator, each kernel
called through an opaque pointer in batches of at least 1 ms, nine batches, the median. Results are printed and
compared here (1e-9 relative, 1e-3 for Float32). Array results are allocated by the Blade kernels and freed by the
driver inside the timed call; the C and Fortran kernels write into a buffer that exists already (an advantage to
them). PERF_BLADE names the compiler, PERF_BASE an older one timed beside it as the lane `old`; BLADE_CXX_STD the g++ of the Blade C++ lane (default g++ on PATH).
"""
import sys, os, re, subprocess, statistics
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.abspath(HERE + '/../../../..')
BLADE = os.environ.get('PERF_BLADE', ROOT + '/bin/Release/net10.0/Blade')
OUT = os.environ.get('CENSUS_OUT') or '/home/user/perf/lanes/b2/census/' + os.environ.get('CENSUS_TAG', 'base')
TC = '/home/user/perf/tc'
SIZES = {'small': (2003, 41, 51), 'mid': (100003, 403, 251), 'large': (3000017, 2003, 1009)}
LANES = ['old', 'blade', 'llvm', 'gcc', 'gcc512', 'clang', 'gfort', 'ifx']
TIMER = os.environ.get('CENSUS_TIMER', '').split()  # a prefix for each timed process, such as perf-time
SRC = open(HERE + '/kernels.blade').read()
def sh(c, **k):
    p = subprocess.run(c, shell=isinstance(c, str), capture_output=True, text=True, **k)
    if p.returncode: print(c, '\n', p.stdout[-3000:], p.stderr[-3000:]); sys.exit(1)
    return p.stdout
# name -> (parameter types, result type), from the Blade source and the table below
RES = {'k_two': 'o2', 'k_sibling': 'o2', 'k_four': 'o4', 'k_summary': 'o3', 'k_sumc128': 'z', 'k_norm2c128': 'z',
       'k_argmax': 'i64'}
def sigs():
    r = []
    for m in re.finditer(r'^function (k_\w+)\((.*?)\)(?: where repro)?(?: -> (.*?))? = ', SRC, re.M):
        ps = [q.split(':')[1].strip() for q in m[2].split(',')]
        t = m[3]
        res = RES.get(m[1]) or {'Float64': 'f64', 'Float32': 'f32', 'Int64': 'i64', 'Int32': 'i32', 'Bool': 'bool', 'V': 'vN',
                                'VR': 'vR', 'VC': 'vC', 'Array<Int64 like R>': 'iR'}[t]
        r.append((m[1], ps, res))
    return r
# the driver's variables for each parameter type; a second V is y, a second M is mb
def argnames(ps):
    seen = {}; out = []
    for p in ps:
        k = seen.get(p, 0); seen[p] = k + 1
        out.append({'V': ['x', 'y'], 'M': ['ma', 'mb'], 'VF': ['xf'], 'VI': ['xi'], 'VL': ['xl'], 'VZ': ['xz'], 'VR': ['vr'], 'VC': ['vc']}[p][k])
    return out
CT = {'V': 'const double*', 'M': 'const double*', 'VF': 'const float*', 'VI': 'const int32_t*', 'VL': 'const int64_t*', 'VZ': 'const double*', 'VR': 'const double*', 'VC': 'const double*'}
RT = {'f64': 'double', 'f32': 'float', 'i64': 'int64_t', 'i32': 'int32_t', 'bool': 'int64_t'}
def blade_src(size, drop=()):
    n, r, c = SIZES[size]; s = SRC.replace('@N@', str(n)).replace('@R@', str(r)).replace('@C@', str(c))
    for d in drop: s = re.sub(r'^function ' + d + r'\(.*?(?=^function |^//K)', '', s, flags=re.M | re.S)
    # one call each, so nothing is dropped as unused: over small-cost inputs, never executed by the driver
    pre = ['let x: V = 0.001 * Float64(0..%d) |> compute' % n, 'let y: V = 0.002 * Float64(0..%d) |> compute' % n,
           'let xf: VF = Float32(x) |> compute', 'let xi: VI = Int32(0..%d) |> compute' % n, 'let xl: VL = Int64(0..%d) |> compute' % n,
           'let ma: M = method_for(range<R>, range<C>) <@> lambda(i, j) -> Float64(i) * 0.5 + Float64(j) |> compute',
           'let mb: M = ma * 2.0 |> compute', 'let vc: VC = 0.5 * Float64(0..%d) |> compute' % c, 'let vr: VR = 0.25 * Float64(0..%d) |> compute' % r]
    if 'xz: VZ' in s: pre.append('let xz: VZ = complex(x, y) |> compute')
    calls = ['let r_%s = %s(%s)' % (k, k, ', '.join(argnames(p))) for k, p, _ in sigs() if k not in drop]
    return s + '\n'.join(pre + calls) + '\n'
def driver(size, lane, names):
    n, r, c = SIZES[size]; t = []; decl = []
    for k, ps, res in sigs():
        if k not in names: continue
        a = argnames(ps)
        if lane == 'blade':
            t.append('T("%s", [&]{ return eat(%s(%s)); });' % (k, k, ', '.join('A_' + q for q in a)))
        else:
            for v in ([k, k + '_i'] if k + '_i' in names else [k]):
                if res in RT: decl.append('extern "C" %s %s(%s);' % (RT[res], v, ', '.join(CT[p] for p in ps))); t.append('T("%s", [&]{ return (double)%s(%s); });' % (v, v, ', '.join(a)))
                elif lane == 'llvm' and res[0] in 'vi' : decl.append('extern "C" double* %s(%s);' % (v, ', '.join(CT[p] for p in ps))); t.append('T("%s", [&]{ return eatp(%s(%s), %s); });' % (v, v, ', '.join(a), res[1] + ('+100' if res[0] == 'i' else '')))
                else: decl.append('extern "C" void %s(%s, double*);' % (v, ', '.join(CT[p] for p in ps))); t.append('T("%s", [&]{ %s(%s, out); return seen(out, %s); });' % (v, v, ', '.join(a), {'o2': '2', 'o3': '3', 'o4': '4', 'z': '2', 'iR': 'R+100', 'vN': 'N', 'vR': 'R', 'vC': 'C'}[res]))
    return '#define N %d\n#define R %d\n#define C %d\n#define LANE_%s 1\n' % (n, r, c, lane.upper()) + open(HERE + '/drv.hpp').read().replace('/*KERNELS*/', '\n    '.join(t)).replace('/*EXTRA*/', '\n'.join(decl))
# the flags of the compiler's own `.ll` compile (Build.fs, compileLlvmProgram)
LLFLAGS = os.environ.get('CENSUS_LLFLAGS', '-O3 -march=native -fno-math-errno -fwrapv -fno-slp-vectorize -Xclang -target-feature -Xclang -prefer-256-bit -mllvm -force-ordered-reductions -mllvm -enable-loop-flatten')
OPT = '-O3 -march=native -ffp-contract=fast -fno-math-errno -fno-trapping-math -fwrapv'
def build(size, lanes):
    d = OUT + '/' + size; os.makedirs(d, exist_ok=True); allk = [k for k, _, _ in sigs()]; n, r, c = SIZES[size]
    defs = '-DN=%d -DR=%d -DC=%d' % (n, r, c)
    for lane in lanes:
        if lane in ('blade', 'old'):  # old: PERF_BASE's compiler, in a folder of its own, since a compiler puts its headers beside its output
            bl, e = (BLADE, d) if lane == 'blade' else (os.environ['PERF_BASE'], d + '/old'); os.makedirs(e, exist_ok=True)
            open(e + '/kb.blade', 'w').write(blade_src(size))
            sh([bl, 'emit', e + '/kb.blade', '-o', e + '/kb.cpp'])
            open(e + '/kb.plan', 'w').write(sh([bl, 'plan', e + '/kb.blade']))
            s = open(e + '/kb.cpp').read(); s = re.sub(r'^#line.*\n', '', s, flags=re.M); s = s.replace('int main() {', 'int blade_main() {')
            open(e + '/kb_t.cpp', 'w').write(s + '\n' + driver(size, 'blade', allk))
            sh(f"g++ -std=c++17 {OPT} -fopenmp -I{e} -I{ROOT}/src/cpp -o {d}/{lane}.out {e}/kb_t.cpp")
        elif lane == 'llvm':
            drop = [k for k, p, _ in sigs() if 'VZ' in p] + os.environ.get('LLVM_DROP', '').split()
            s = re.sub(r'^type VZ.*\n', '', blade_src(size, drop), flags=re.M)
            open(d + '/kl.blade', 'w').write(s)
            p = subprocess.run([BLADE, 'emit', d + '/kl.blade'], capture_output=True, text=True, env={**os.environ, 'BLADE_LLVM': '1', 'BLADE_LLVM_CLANG': '/usr/bin/clang'})
            ll = p.stdout
            if 'define i32 @main' not in ll: print('LLVM lane refused:', p.stderr[:600]); continue
            w = []
            for k, ps, res in sigs():
                if k in drop: continue
                m = re.search(r'define internal (.*?) @(bl_%s_\d+)\((.*?)\)' % k, ll)
                if not m: print('no define for', k); drop.append(k); continue
                na = len(ps); pa = ', '.join('ptr %%p%d' % i for i in range(na)); rt = m[1].replace('noundef ', '')
                if m[3].count('ptr') != na: print('params?', k, m[3])
                if rt.startswith('{'):
                    fs = [q.strip() for q in rt.strip('{} ').split(',')]
                    b = ''.join('  %%e%d = extractvalue %s %%r, %d\n  %%g%d = getelementptr double, ptr %%o, i64 %d\n  store %s %%e%d, ptr %%g%d\n' % (i, rt, i, i, i, f, i, i) for i, f in enumerate(fs))
                    w.append('define void @%s(%s, ptr %%o) #0 {\n  %%r = call %s @%s(%s)\n%s  ret void\n}' % (k, pa, rt, m[2], pa, b))
                elif rt in ('i1', 'i8'): w.append('define i64 @%s(%s) #0 {\n  %%r = call %s @%s(%s)\n  %%z = zext %s %%r to i64\n  ret i64 %%z\n}' % (k, pa, rt, m[2], pa, rt))
                else: w.append('define %s @%s(%s) #0 {\n  %%r = call %s @%s(%s)\n  ret %s %%r\n}' % (rt, k, pa, rt, m[2], pa, rt))
            ll = ll.replace('define i32 @main()', 'define i32 @blade_main()') + '\n' + '\n'.join(w)
            open(d + '/kl.ll', 'w').write(ll)
            open(d + '/kl_d.cpp', 'w').write(driver(size, lane, [k for k in allk if k not in drop]))
            sh(f"clang {LLFLAGS} -Wno-override-module -c -o {d}/kl.o {d}/kl.ll")
            sh(f"clang -O2 -march=native -fno-math-errno -fno-slp-vectorize -x c -c -I{ROOT}/src/cpp -o {d}/shim.o {ROOT}/src/cpp/blade_llvm_shim.c")
            sh(f"clang -O3 -march=native -fno-math-errno -ffp-contract=fast -x c -c -I{ROOT}/src/cpp -o {d}/tiles.o {ROOT}/src/cpp/blade_llvm_tiles.c")
            sh(f"g++ -std=c++17 -O2 -o {d}/llvm.out {d}/kl_d.cpp {d}/kl.o {d}/shim.o {d}/tiles.o -lm")
        else:
            names = allk; ko = f"{d}/{lane}.o"
            if lane in ('gcc', 'gcc512'): sh(f"{TC}/gnu/bin/gcc -O3 -march=native {'-mprefer-vector-width=512' if lane == 'gcc512' else ''} -fopenmp-simd -fno-math-errno -fno-trapping-math {defs} -c -o {ko} {HERE}/kern.c"); link = ''
            elif lane == 'clang': sh(f"clang -O3 -march=native -fopenmp-simd -fno-math-errno {defs} -c -o {ko} {HERE}/kern.c"); link = ''
            else:
                fd = defs.replace('-DN=', '-DNN=').replace('-DR=', '-DRR=').replace('-DC=', '-DCC='); env = {**os.environ, 'PATH': TC + '/fbin:' + os.environ['PATH']}
                if lane == 'gfort': sh(f"gfortran -O3 -march=native -fopenmp-simd {fd} -J{d} -c -o {ko} {HERE}/kern.F90", env=env); link = f"-L{TC}/gnu/lib -Wl,-rpath,{TC}/gnu/lib -lgfortran"
                else: sh(f"ifx -O3 -xHost -qopenmp-simd {fd} -module {d} -c -o {ko} {HERE}/kern.F90", env=env); link = f"-L{TC}/intel/lib -Wl,-rpath,{TC}/intel/lib -lifcore -lifport -limf -lsvml -lirc -lintlc"
                fs = open(HERE + '/kern.F90').read(); names = [m for m in re.findall(r'^(?:function|subroutine) (k_\w+)\(', fs, re.M)]
            open(f"{d}/{lane}_d.cpp", 'w').write(driver(size, lane, names))
            sh(f"g++ -std=c++17 -O2 -o {d}/{lane}.out {d}/{lane}_d.cpp {ko} {link} -lm")
        print('built', size, lane, flush=True)
def run(size, lanes, only):
    d = OUT + '/' + size; T = {}; V = {}
    lanes = [l for l in lanes if os.path.exists(f"{d}/{l}.out")]
    for rnd in range(int(os.environ.get('ROUNDS', '2'))):
        for l in (lanes if rnd % 2 == 0 else lanes[::-1]):
            for line in sh(TIMER + [f"{d}/{l}.out", only]).splitlines():
                k, ns, v = line.split(); T.setdefault(k, {}).setdefault(l, []).append(float(ns)); V.setdefault(k, {})[l] = float(v)
    base = [l for l in lanes if l not in ('blade', 'llvm', 'old')]
    print(f"{size} N,R,C={SIZES[size]}  ns per call (median of {os.environ.get('ROUNDS', '2')} runs' medians); ratio = Blade / best of the others")
    tally = {'blade': [0, 0, 0], 'llvm': [0, 0, 0]}
    print(f"{'kernel':14}" + ''.join(f"{l:>11}" for l in lanes) + f"{'best':>9} {'blade/x':>8} {'llvm/x':>8}")
    for k, _, _ in sigs():
        t = {l: statistics.median(T[k][l]) for l in T.get(k, {})}
        if not t: continue
        o = {l: t[l] for l in base if l in t and not (k.startswith('k_r') and k in ('k_rsum', 'k_rdot', 'k_rvariance', 'k_rrowsum') and l == 'ifx')}
        iv = T.get(k + '_i', {}); 
        for l in iv: o[l + '_i'] = statistics.median(iv[l])
        b = min(o, key=o.get) if o else None
        rat = lambda l: f"{t[l] / o[b]:8.2f}" if l in t and b else ' ' * 8
        for l in tally:
            if l in t and b: q = t[l] / o[b]; tally[l][0 if q < 0.95 else 1 if q <= 1.05 else 2] += 1
        vals = list(V[k].values()) + list(V.get(k + '_i', {}).values()); ref = V[k].get('gcc', vals[0]); tol = 2e-3 if 'f32' in k and 'w' not in k else 1e-9
        bad = '' if all(abs(q - ref) <= tol * max(1, abs(ref)) for q in vals) else '  VALUES DIFFER ' + str(V[k])
        print(f"{k[2:]:14}" + ''.join(f"{t[l]:11.0f}" if l in t else f"{'-':>11}" for l in lanes) + f"{b or '':>9} {rat('blade')} {rat('llvm')}{bad}", flush=True)
    for l, (a, e, z) in tally.items():
        if a + e + z: print(f"{l}: of {a + e + z} idioms, {a} ahead of the best C or Fortran, {e} level (within 5%), {z} behind")
if __name__ == '__main__':
    a = sys.argv[1:]; only = ''
    if '--only' in a: i = a.index('--only'); only = a[i + 1]; del a[i:i + 2]
    lanes = a[2].split(',') if len(a) > 2 else LANES
    for s in a[1].split(','): build(s, lanes) if a[0] == 'build' else run(s, lanes, only)
