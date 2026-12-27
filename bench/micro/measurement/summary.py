#!/usr/bin/env python3
"""summary.py <bench run root> : what the bench stage measured, from the session.json files. Writes summary.md beside them and prints it.
Times are medians in ms. `base/now` is median(baseline build) / median(final build) of the same lane, so above 1 the final build is faster;
`rival/now` is the fastest Fortran arm over the C++ lane, first without and then with 512-bit vectors allowed. Brackets: the harness's
round-block bootstrap, 95%, recomputed here with its own class. `*` marks a block the harness calls indicative (trend or control drift).
Memory: an arm whose peak is under 3/4 of the largest peak of its block is listed: it may not store what the others store.
Blocks whose largest peak is under 16 MB are not judged: the runtimes alone take 2 to 5 MB."""
import importlib.util, json, sys, os
from pathlib import Path
sys.dont_write_bytecode = True
root = Path(sys.argv[1]).resolve(); repo = Path(os.environ.get('PERF_REPO') or Path(__file__).resolve().parents[3])
spec = importlib.util.spec_from_file_location('run', repo / 'bench/harness/run.py'); H = importlib.util.module_from_spec(spec); sys.modules['run'] = H; spec.loader.exec_module(H)
latest, aborts = {}, {}
for p in sorted(root.glob('sessions/*/session-*/session.json')):
    d = json.loads(p.read_text(encoding='utf-8-sig'))
    for b in d['blocks'] if d.get('aborted') else []:
        if f"{b['kernel']}/{b['regime']}" in d['aborted']: aborts.setdefault((b['kernel'], b['regime']), set()).add(p)
    for b in d['blocks']:
        if not b.get('gate_only') and b['size'] == d.get('size', b['size']): latest[(b['kernel'], b['regime'])] = (p, d, b)
verdicts = json.loads((Path(__file__).resolve().parent / 'verdicts.json').read_text())
out, holes, mem, small = [], [], [], []
def series(b): return {n: {x['round']: x['time_s'] for x in a['samples'] if x['ok'] and x['kind'] == 'round' and not x.get('excursion_dropped')} for n, a in b['arms'].items() if a['status'] == 'ok'}
def f(r): return '' if not r or r.get('ratio') is None else f"{r['ratio']:.2f} [{r['ci95'][0]:.2f}, {r['ci95'][1]:.2f}]"
out.append('| kernel | regime | n | C++ base | C++ now | base/now | LLVM base | LLVM now | base/now | gfortran | 512 | ifx | 512 | rival/now | rival 512/now | store audit |')
out.append('|' + '---|' * 16)
for (k, reg), (p, d, b) in sorted(latest.items(), key=lambda kv: (kv[0][0], H.regime_sort_key(kv[0][1]))):
    s = {n: v for n, v in series(b).items() if v}; med = lambda n: '' if n not in s else f"{H.statistics.median(s[n].values()) * 1e3:.3g}"
    boot = H.RoundBootstrap(s, 4000, 7) if s else None
    ratio = lambda a, c: boot.ratio(a, c, 0.1) if a in s and c in s else None
    fast = lambda names: min((n for n in names if n in s), key=lambda n: H.statistics.median(s[n].values()), default=None)
    F = [n for n in b['arms'] if n.startswith(('gfortran', 'ifx'))]; plain = fast([n for n in F if '@' not in n]); anyw = fast(F)
    g = next((n for n in F if n.startswith('gf') and '@' not in n), ''); i = next((n for n in F if n.startswith('ifx') and '@' not in n), '')
    rows = [('', '', verdicts.get(k, {}).get('default', 'not audited'))]
    if 'blade-cpp@stored' in b['arms']: rows.append((', STORED', 'stored', verdicts[k]['stored']))
    if p in aborts.get((k, reg), ()):   # the newest session stopped inside this block: a few rounds are no result
        times = {1: 'once', 2: 'twice'}.get(len(aborts[(k, reg)]), f'{len(aborts[(k, reg)])} times')
        out.append(f"| {k} | {reg.split('-')[0]} | {'| ' * 13}no valid number: aborted on drift {times} |"); continue
    for tag, v, says in rows:
        now, was = ('@' + v if v else ''), ('@base_' + v if v else '@base'); C, L = 'blade-cpp', 'blade-llvm'
        # a row whose Blade arm lacks an array the rivals store gets no ratio against them
        bad = says.startswith('NOT COMPARABLE'); vs = lambda r: '--' if bad else f(ratio(r, C + now))
        out.append(f"| {k}{tag}{'*' if b.get('suppressed') else ''} | {reg.split('-')[0]} | {b.get('rounds', {}).get('n', '')} | {med(C + was)} | {med(C + now)} | {f(ratio(C + was, C + now))} | {med(L + was)} | {med(L + now)} | {f(ratio(L + was, L + now))} | {med(g)} | {med(g + '@w512')} | {med(i)} | {med(i + '@w512')} | {vs(plain)} | {vs(anyw)} | {says} |")
    for n, a in b['arms'].items():
        if a['status'] != 'ok': holes.append(f"- {k} {reg} {n}: {a['status']}: {a.get('reason', '')[:160]}")
    ws = {n: a['peak_working_set_max'] / 2**20 for n, a in b['arms'].items() if a.get('peak_working_set_max')}
    if ws and max(ws.values()) < 16: small.append(f'{k} {reg.split(chr(45))[0]}')
    elif ws:
        top = max(ws.values()); low = [f'{n} {v:.0f}' for n, v in ws.items() if v < 0.75 * top]
        if low: mem.append(f"- {k} {reg}: largest {top:.0f} MB; below 3/4 of it: {', '.join(low)}")
    if d.get('aborted'): holes.append(f"- {k}: session {p.parent.name} ABORTED: {d['aborted'][:200]}")
text = '\n'.join(['# bench: baseline against final', '', *out, '', '## Arms without a number', '', *(sorted(set(holes)) or ['none']), '', '## Peak memory that differs (a hint, not a store audit)', '', *(mem or ['none']), '', 'Not judged, largest peak under 16 MB: ' + (', '.join(small) or 'none'), ''])
(root / 'summary.md').write_text(text); print(text)
