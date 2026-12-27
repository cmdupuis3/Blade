#!/usr/bin/env python3
"""bench_driver.py <kernel> <run root> : one kernel through the repo's own harness (bench/harness/run.py), two Blade builds in one session.

The harness is imported, not copied, and nothing under the repo is written. What this file changes, and why:
  arms      `blade-cpp@base`, `blade-llvm@base` are the same source built by $PERF_BASE; `gfortran-expert@w512` and
            `ifx-expert@w512` are the same source with 512-bit vectors allowed. They are ordinary arms of one block, so the harness's
            seeded random order in every round alternates the two compilers: a phase of the core hits both.
  stored    `@stored` and `@base_stored`, for haloadjoint, recur and hashjoin only: the build with the switch that keeps the array the
            spec names (store-audit.md). Those are the rows to compare with Fortran.
  reference every ratio is median(arm) / median(blade-cpp), serial too (the box's serial tables use blade-llvm).
  threads   the LLVM lane has no thread form, so its two arms run in the serial regime only.
  pinning   the harness pins serial arms to one CPU; here CPU 3 (config says 2). Threaded arms are unbound, all four cores.
  cooldown  $PERF_COOLDOWN seconds between runs (harness floor 0.5); 0 to 1 s between kernels and sessions.
  one session per kernel, so a stop loses one kernel. The harness's drift controls therefore judge drift inside a kernel only.
  stats     rows go to <run root>/stats.csv with the label in $PERF_LABEL, never to bench/results/stats.csv.
Environment: PERF_REPO, PERF_BASE, PERF_BLADE, PERF_THREADS (1,2,4), PERF_ROUNDS (default: the harness's own rule), PERF_COOLDOWN, PERF_LABEL,
PERF_SIZE (full), PERF_SERIAL_CPU (3), PERF_REGIMES (serial,mt)."""
import contextlib, dataclasses, datetime, importlib.util, json, os, sys
from pathlib import Path

E = os.environ
REPO = Path(E.get('PERF_REPO') or Path(__file__).resolve().parents[3]).resolve(); TC = Path(E.get('PERF_TC') or Path(E.get('PERF_ROOT', '/home/user/perf')) / 'tc')
FINAL = Path(E['PERF_BLADE']).resolve(); BASE = Path(E['PERF_BASE']).resolve()
kernel, root = sys.argv[1], Path(sys.argv[2]).resolve()
LABEL = E.get('PERF_LABEL') or 'perf-review-' + datetime.date.today().isoformat()
threads = [int(x) for x in E.get('PERF_THREADS', '1,2,4').replace(' ', ',').split(',') if x]
wanted = E.get('PERF_REGIMES', 'serial,mt').split(',')
cooldown = float(E.get('PERF_COOLDOWN', '0.1')); size = E.get('PERF_SIZE', 'full')
for b in (FINAL, BASE):
    if not b.is_file(): sys.exit(f'no compiler at {b}')
if FINAL == BASE: sys.exit('PERF_BLADE and PERF_BASE are the same file')

# before the import: the harness finds its tools once. fbin holds the two Fortran compilers and nothing else, so g++ stays the system's.
E['PATH'] = f'{TC}/fbin:' + E['PATH']; E['BENCH_INTEL_BIN'] = f'{TC}/intel/bin'
sys.dont_write_bytecode = True
hdir = REPO / 'bench' / 'harness'; sys.path.insert(0, str(hdir))
spec = importlib.util.spec_from_file_location('run', hdir / 'run.py'); H = importlib.util.module_from_spec(spec); sys.modules['run'] = H
spec.loader.exec_module(H)
import stats

H.BUILD_ROOT = root / 'harness-build'; H.SMOKE_EVIDENCE = H.BUILD_ROOT / 'smoke-evidence.json'
H.LAST_SESSION_END = H.BUILD_ROOT / 'last-bench-session-end.txt'
H.MIN_RUN_COOLDOWN_S = min(H.MIN_RUN_COOLDOWN_S, cooldown); H.MIN_KERNEL_COOLDOWN_S = 0.0; H.SESSION_COOLDOWN_S = 1.0
H.BLADE_EXE = FINAL

# ---- arms ----
_parse = H.ArmSpec.parse
def parse(name):
    twin = name.endswith('-inputonly'); base = name[:-len('-inputonly')] if twin else name
    head, sep, variant = base.partition('@')
    if sep and head in ('gfortran-expert', 'ifx-expert', 'gfortran-natural', 'ifx-natural'):
        if variant != 'w512': raise H.HarnessError(f'arm {name!r}: the only variant of a Fortran arm is w512')
        return dataclasses.replace(_parse(head + ('-inputonly' if twin else '')), name=name, variant=variant)
    return _parse(name)
H.ArmSpec.parse = staticmethod(parse)

@contextlib.contextmanager
def compiler_of(arm):
    old = H.BLADE_EXE; H.BLADE_EXE = BASE if arm.family == 'blade' and (arm.variant or '').startswith('base') else FINAL
    try: yield
    finally: H.BLADE_EXE = old

_blade = H.Toolchain.blade
def blade(self):                       # one identity per compiler, not one per session
    key = 'blade:' + str(H.BLADE_EXE)
    if key not in self._cache:
        self._cache.pop('blade', None); self._cache[key] = _blade(self)
        if not self._cache[key].get('dll_sha256'): sys.exit(f'no Blade.dll beside {H.BLADE_EXE}')
    return self._cache[key]
H.Toolchain.blade = blade
_all = H.Toolchain.all
def all_(self):
    d = _all(self)
    with compiler_of(parse('blade-cpp@base')): d['blade_base'] = blade(self)
    return d
H.Toolchain.all = all_

wide = {'on': False}
_flags = H.fortran_flags
def fortran_flags(family, regime, config, twin):
    f = _flags(family, regime, config, twin)
    f.append(f'-Wl,-rpath,{TC}/' + ('gnu/lib' if family == 'gfortran' else 'intel/lib'))
    if wide['on']: f.append('-mprefer-vector-width=512' if family == 'gfortran' else '-qopt-zmm-usage=high')
    return f
H.fortran_flags = fortran_flags
_build = H.build_arm
def build_arm(k, arm, *a, **kw):
    wide['on'] = arm.family != 'blade' and arm.variant == 'w512'
    try:
        with compiler_of(arm): return _build(k, arm, *a, **kw)
    finally: wide['on'] = False
H.build_arm = build_arm
_hashes = H.Session._evidence_hashes
def hashes(self, src, a, k=None):
    with compiler_of(a): return _hashes(self, src, a, k)
H.Session._evidence_hashes = hashes
_arms_in = H.Kernel.arms_in
H.Kernel.arms_in = lambda self, regime: [a for a in _arms_in(self, regime) if not (regime.threaded and a.startswith('blade-llvm'))]
H.Session._ratio_reference = lambda self, regime, live: 'blade-cpp' if 'blade-cpp' in {a.name for a in live} else None

STORED = {'haloadjoint': (('cpp', 'llvm'), ('BLADE_GATHER_ELIDE', '0')), 'recur': (('cpp', 'llvm'), ('BLADE_REC_FOLD', '0')), 'hashjoin': (('cpp',), ('BLADE_JOIN_AGG', '0'))}
_discover = H.discover
def discover(d):
    ks = _discover(d)
    for k in ks:
        tier = 'expert' if (k.dir / k.sources['expert']).is_file() else 'natural' if (k.dir / k.sources['natural']).is_file() else None
        k.arms = ['blade-cpp', 'blade-cpp@base'] + (['blade-llvm', 'blade-llvm@base'] if any(a.startswith('blade-llvm') for a in k.arms) else [])
        # the default arm of these kernels does not store what the spec names (store-audit.md); the switch makes it, and is timed beside it
        if k.name in STORED:
            lanes, knob = STORED[k.name]
            for v, who in (('stored', 'final'), ('base_stored', 'baseline')): k.raw.setdefault('variants', {})[v] = {'compile': dict([knob])}
            k.arms += [f'blade-{l}@{v}' for l in lanes for v in ('stored', 'base_stored')]
        if tier: k.arms += [f'{f}-{tier}{v}' for f in ('gfortran', 'ifx') for v in ('', '@w512')]
        k.inputonly = False; k.regime_arms = {}; k.raw.setdefault('variants', {}).update({'base': {}, 'w512': {}})
    return ks
H.discover = discover

if E.get('PERF_TRY') == '1': H._blade_plan = lambda b, *a: None   # a try skips `blade plan` beside every build (a third of its time); a measurement keeps it

# ---- the table ----
stats.CSV = root / 'stats.csv'; stats._label_for = lambda bundle: LABEL
_rows = stats.rows_of
def rows_of(p):
    d = json.loads(Path(p).read_text(encoding='utf-8-sig')); rows = _rows(p)
    sha = str(d.get('toolchain', {}).get('blade_base', {}).get('dll_sha256') or '')[:16]
    for r in rows:
        if '@base' in r['arm']: r['blade_dll_sha'] = sha
    return rows
stats.rows_of = rows_of

cfg = json.loads((hdir / 'config.json').read_text(encoding='utf-8-sig'))
cfg['threads'] = threads; cfg['serial_affinity_cpu'] = int(E.get('PERF_SERIAL_CPU', '3'))
root.mkdir(parents=True, exist_ok=True); cfile = root / 'config.json'; cfile.write_text(json.dumps(cfg, indent=1))

fams = [r for r in next(k for k in _discover(REPO / 'bench/kernels') if k.name == kernel).regimes if r in ('serial-licensed-native', 'mt-licensed-native')]
regimes = [r for f in fams for r in ([f] if f.startswith('serial') else [f'mt{n}-licensed-native' for n in threads]) if ('serial' if f.startswith('serial') else 'mt') in wanted]
if not regimes: print(f'{kernel}: no regime asked for'); sys.exit(0)
common = ['--regimes', ','.join(regimes), '--config', str(cfile), '--build-dir', str(H.BUILD_ROOT), '--threads', ','.join(map(str, threads))]
rc = H.main(['smoke', '--kernels', kernel, *common, '--out-dir', str(root / 'smoke' / kernel)])
print(f'### smoke {kernel}: exit {rc}', flush=True)
rounds = ['--rounds', E['PERF_ROUNDS']] if E.get('PERF_ROUNDS') else []
rc2 = H.main(['bench', '--kernels', kernel, *common, '--size', size, '--cooldown', str(cooldown), '--kernel-cooldown', '0',
              '--drop-control-excursions', *rounds, '--out-dir', str(root / 'sessions' / kernel)])
print(f'### bench {kernel}: exit {rc2} (0 clean, 1 failures, 2 refused, 3 completed with flags)', flush=True)
sys.exit(rc2)
