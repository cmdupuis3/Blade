#!/usr/bin/env python3
"""temps.py build|time DIR : notes section 5. Norm, dot, sum and a polynomial sum over a temporary of 7 to 100003 cells,
made anew in each step of a recurrence. Arms: base (PERF_BASE, LLVM lane; left out when unset), new and cpp (PERF_BLADE)."""
import os, subprocess, sys
here = os.path.dirname(os.path.abspath(__file__)); root = os.path.normpath(os.path.join(here, '..', '..', '..'))
verb, out = sys.argv[1], os.path.abspath(sys.argv[2]); os.makedirs(out, exist_ok=True)
new = os.environ.get('PERF_BLADE', root + '/bin/Release/net10.0/Blade'); base = os.environ.get('PERF_BASE')
arms = ({'base': (base, '1')} if base else {}) | {'new': (new, '1'), 'cpp': (new, '')}
FOLDS = {'norm': 'prodsum(w, w)', 'dot': 'prodsum(w, y)', 'sum': 'reduce(w, (+))', 'poly': 'reduce(method_for(w) <@> lambda(v) -> ((v * 0.3 + 0.7) * v - 0.2) * v + 1.1, (+))'}
for n in (7, 17, 45, 1003, 100003):
    q = 60000000 // n
    for k, fold in FOLDS.items():
        f = f'{out}/{k}{n}'
        if verb == 'time':
            print(f'== {k} {n}', flush=True)
            subprocess.run(['/home/user/perf/bin/perf-ab', '-n', '5', '--field', r'completed in ([0-9.eE+-]+) ?s'] + [f'{f}.{a}.x' for a in arms], check=True); continue
        open(f + '.blade', 'w').write(f'''type N = Idx<{n}>
type Q = Idx<{q}>
let x: Array<Float64 like N> = method_for(range<N>) <@> lambda(i) -> Float64((Int64(i) * 31) % 1009) * 0.001 |> compute
let y: Array<Float64 like N> = method_for(range<N>) <@> lambda(i) -> Float64((Int64(i) * 17) % 1013) * 0.001 |> compute
let c = method_for(range<Q>) <@> lambda(q) -> 1.0 + Float64(Int64(q)) * 0.0001 |> compute
let rec s: Array<Float64 like Q> =
    match s with
    | zero -> zero
    | prefix :: t -> prefix :: {{ let w = method_for(x) <@> lambda(v) -> v |> compute
                                 prefix(t - 1) * 0.5 + c(t) * {fold} }}
let checksum = s(({q - 1} : Q))
''')
        for a, (blade, llvm) in arms.items():
            env = dict(os.environ, BLADE_LLVM=llvm, BLADE_OMP_THREADS='1', BLADE_BLAS='0'); env.setdefault('BLADE_LLVM_CLANG', '/usr/bin/clang')
            subprocess.run([blade, 'compile', f + '.blade', '-o', f'{f}.{a}.x', '--print', 'checksum'], env=env, check=True, stdout=subprocess.DEVNULL)
