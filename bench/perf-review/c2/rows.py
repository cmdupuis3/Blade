#!/usr/bin/env python3
"""rows.py build|time DIR : notes section 5. A norm and a sum over rows of 17 to 3001 cells (12007 cells in all, in L2),
each compiled from one .ll with four loop notes: none, unroll.disable, and that with interleave.count 2 and 4.
  python3 rows.py build out && perf-time python3 rows.py time out
PERF_BLADE is the compiler (default: this worktree's build), PERF_SHIM an object of src/cpp/blade_llvm_shim.c."""
import os, re, subprocess, sys
here = os.path.dirname(os.path.abspath(__file__)); root = os.path.normpath(os.path.join(here, '..', '..', '..'))
verb, out = sys.argv[1], os.path.abspath(sys.argv[2]); os.makedirs(out, exist_ok=True)
blade = os.environ.get('PERF_BLADE', root + '/bin/Release/net10.0/Blade'); clang = os.environ.get('BLADE_LLVM_CLANG', '/usr/bin/clang')
D = '!"llvm.loop.unroll.disable"'
NOTES = {'none': [], 'note': [D], 'ic2': [D, '!"llvm.loop.interleave.count", i32 2'], 'ic4': [D, '!"llvm.loop.interleave.count", i32 4']}
ROWS = (17, 31, 61, 101, 151, 251, 401, 601, 1003, 3001); KINDS = {'norm': 'prodsum(b(i), b(i))', 'sum': 'reduce(b(i), (+))'}

def noted(ll, notes):
    t = ll.split('\n'); start = {}; md = []; n = 0
    for i, l in enumerate(t):
        m = re.match(r'loop\.cond(\d+):$', l)
        if m: start[m[1]] = i
        m = re.match(r'  br label %loop\.cond(\d+)$', l)
        if notes and m and m[1] in start:
            body = t[start[m[1]]:i]
            if sum(bool(re.match(r'loop\.cond', b)) for b in body) == 1 and any('fadd reassoc' in b for b in body):
                t[i] = l + f', !llvm.loop !{100 + n}'
                md.append(f'!{100 + n} = distinct !{{!{100 + n}, ' + ', '.join(f'!{50 + j}' for j in range(len(notes))) + '}'); n += 1
    return '\n'.join(t + md + [f'!{50 + j} = !{{{x}}}' for j, x in enumerate(notes)]) + '\n'

if verb == 'build':
    shim = os.environ.get('PERF_SHIM')
    if not shim:
        shim = out + '/shim.o'; subprocess.run([clang, '-c', '-O2', '-I', root + '/src/cpp', '-o', shim, root + '/src/cpp/blade_llvm_shim.c'], check=True)
    env = dict(os.environ, BLADE_LLVM='1', BLADE_LLVM_CLANG=clang, BLADE_OMP_THREADS='1', BLADE_BLAS='0')
    for n in ROWS:
        m = max(1, 12007 // n); q = max(3, 40000000 // (m * n))
        for kind, body in KINDS.items():
            k = f'{out}/{kind}{n}'
            open(k + '.blade', 'w').write(f'''type M = Idx<{m}>
type N = Idx<{n}>
type Q = Idx<{q}>
let b: Array<Float64 like M, N> = method_for(range<M>, range<N>) <@> lambda(i, j) -> Float64((Int64(i) * 31 + Int64(j) * 7) % 1009) * 0.001 |> compute
let c = method_for(range<Q>) <@> lambda(q) -> 1.0 + Float64(Int64(q)) * 0.0001 |> compute
let a = method_for(range<Q>, range<M>) <@> lambda(q, i) -> c(q) * {body} |> compute
let checksum = reduce(reduce(a, (+)), (+))
''')
            ll = subprocess.run([blade, 'emit', k + '.blade', '--print', 'checksum'], env=env, capture_output=True, text=True).stdout
            for v, notes in NOTES.items():
                open(f'{k}.{v}.ll', 'w').write(noted(ll, notes))
                subprocess.run([clang, '-O3', '-march=native', '-fno-math-errno', '-fwrapv', '-fno-slp-vectorize', '-Xclang', '-target-feature', '-Xclang', '-prefer-256-bit',
                                '-mllvm', '-force-ordered-reductions', '-mllvm', '-enable-loop-flatten', '-Wno-override-module', '-o', f'{k}.{v}.x', f'{k}.{v}.ll', shim, '-lm'], check=True)
else:
    for kind in KINDS:
        for n in ROWS:
            print(f'== {kind} {n}', flush=True)
            subprocess.run(['/home/user/perf/bin/perf-ab', '-n', '5', '--field', r'completed in ([0-9.eE+-]+) ?s'] + [f'{out}/{kind}{n}.{v}.x' for v in NOTES], check=True)
