"""stalls.py <bench root> : runs far above their arm's median, in ms over the median, per build family and thread count (all timed rounds, dropped ones too)"""
import json, sys, statistics as S
from pathlib import Path
from collections import defaultdict
n = defaultdict(int); hit = defaultdict(int); rel = defaultdict(int); big = []
for p in sorted(Path(sys.argv[1]).glob('sessions/*/session-*/session.json')):
    for b in json.loads(p.read_text())['blocks']:
        for a, r in b['arms'].items():
            t = [(s['time_s'] * 1e3, s['round']) for s in r.get('samples', []) if s['ok'] and s['kind'] == 'round']
            if len(t) < 5: continue
            m = S.median(x for x, _ in t)
            fam = ('Blade base' if '@base' in a else 'Blade final') if a.startswith('blade') else a.split('-')[0]
            k = (b['regime'].split('-')[0], fam)
            for x, i in t:
                n[k] += 1; hit[k] += x - m > 10; rel[k] += x > 3 * m
                if x > 3 * m or x - m > 25: big.append((x - m, b['kernel'], k[0], a, i, m, x, p.parent.name))
print('regime family            runs  >10 ms over median   >3x median')
for k in sorted(n): print(f'{k[0]:7}{k[1]:14}{n[k]:8}{hit[k]:8} {100*hit[k]/n[k]:5.1f}%{rel[k]:10} {100*rel[k]/n[k]:5.1f}%')
for x in sorted(big, reverse=True): print('  +%.1f ms %s %s %s round %s: median %.2f, took %.2f (%s)' % x)
