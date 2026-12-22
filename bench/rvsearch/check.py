"""Agreement check, not a benchmark: build and run rvsearch.blade and rvsearch.f90 once each on
the committed star, then test every output of both against the dense reference at the noise model
each of them fitted.

    python check.py            (Windows: MSYS2 ucrt64 at C:\\msys64\\ucrt64)
"""
import os
import re
import subprocess
import sys
import tempfile
import numpy as np
import reference as ref

HERE = os.path.dirname(os.path.abspath(__file__))
BLADE = os.path.join(HERE, '..', '..', 'bin', 'Release', 'net10.0', 'Blade.exe')
UCRT = r'C:\msys64\ucrt64\bin'
NAMES = ['theta', 'lnl', 'chi2', 'z_sum', 'z_max', 'peak', 'period', 'k_planet', 'log10_fap']


def parse(text):
    out = {}
    for line in text.splitlines():
        m = re.match(r'\s*(\w+)\s*=\s*(.*)$', line)
        if m and m.group(1) in NAMES:
            out[m.group(1)] = [float(v) for v in re.findall(r'[-+]?\d+\.?\d*(?:[eE][-+]?\d+)?', m.group(2))]
    missing = [k for k in NAMES if k not in out]
    if missing:
        sys.exit(f'no value printed for {missing}:\n{text[-2000:]}')
    return out


def run(cmd, env):
    r = subprocess.run(cmd, cwd=HERE, env=env, capture_output=True, text=True, encoding='utf-8', errors='replace')
    if r.returncode:
        sys.exit(f'{cmd[0]} failed ({r.returncode})\n{(r.stdout + r.stderr)[-3000:]}')
    return r.stdout


def main():
    env = dict(os.environ, PATH=UCRT + os.pathsep + os.environ['PATH'])
    env.setdefault('OMP_NUM_THREADS', '4')
    got = {}
    with tempfile.TemporaryDirectory() as tmp:
        exe = os.path.join(tmp, 'rvsearch_f.exe')
        run([os.path.join(UCRT, 'gfortran.exe'), '-O3', '-march=native', '-fopenmp', '-ffree-line-length-none',
             '-Wl,--stack,268435456', 'rvsearch.f90', '-J', tmp, '-o', exe], env)
        got['fortran'] = parse(run([exe], env))
    got['blade'] = parse(run([BLADE, 'run', 'rvsearch.blade', '--print', ','.join(NAMES), '--print-form', 'display'], env))

    t, y, sig = ref.load(os.path.join(HERE, 'data', 'star200.csv'))
    freqs = ref.F_LO + ref.DF * np.arange(ref.N_FREQ)
    bad = 0
    for lane, g in got.items():
        th = dict(zip(ref.THETA, g['theta']))
        chi2, lnl, z, _, _ = ref.dense(t, y, sig, th, freqs)
        k = int(z.argmax())
        X = {'lnl': lnl, 'chi2': chi2, 'z_sum': z.sum(), 'z_max': z[k], 'peak': k, 'period': 1 / freqs[k]}
        for name, want in X.items():
            err = abs(g[name][0] - want) / abs(want)
            ok = err < 1e-9
            bad += not ok
            print(f'{lane:8s}{name:8s}{g[name][0]:22.13g}  dense {want:22.13g}  rel {err:.1e}  {"ok" if ok else "FAIL"}')
    for name in NAMES:
        err = max(abs(a - b) / max(abs(a), 1e-300) for a, b in zip(got['blade'][name], got['fortran'][name]))
        ok = err < 1e-9
        bad += not ok
        print(f'blade / fortran  {name:10s} rel {err:.1e}  {"ok" if ok else "FAIL"}')
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
