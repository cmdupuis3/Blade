"""The caps of check_screen.py (`lie.allowed`) and check_motion.py on noisy measurements.

Every measured number, of the state and of the next state, gets independent normal noise
with a standard deviation of `level` times that coordinate's own. Random laws and lenses.
WRONG: a cap below what the law allows.

    python check_noise.py state|motion [laws a kind] [levels] [seed] [times] [one] [now] [guard|plain]

`times` multiplies the sample size (2000 states, 4000 motions): more data shrinks the scatter
but not the bias. `one`: only the first measured position, now and next, is noisy.
`guard`: the uncertainty is at least the estimated bias (check_screen.shift).
"""
import sys, numpy as np
from collections import Counter
from multiprocessing import get_context
import check_motion as cm, check_screen as cs
ALLOW = dict(all=3, pair=1, turn=1, apart=0, none=0)
def noisy(x, level, g, one):
    e = level*x.std(0)*g.normal(size=x.shape)
    if one:
        e[..., 1:] = 0
        if x.ndim == 3: e[:, 1::2] = 0
    return x+e
def job(a):
    what, level, kind, k, seed, m, one, now, guard = a; g = np.random.default_rng([seed, k, len(kind), ord(kind[0])])
    if what == 'state':
        X, Y = cs.randlaw(kind, g)[0](2000*m); s = cs.screen(noisy(X, level, g, one), noisy(Y, 0 if now else level, g, one), g, guard=guard)
        c = None if s is None or s[2] < 3 else 0 if s[1] > 3 else 1 if s[0] > 3 else 3
    else:
        cm.force, W = cm.random_law(kind, g); q = g.normal(size=(4000*m, 3))*cm.cp.hv(g, 4000*m); v = 1.2*g.normal(size=q.shape)
        x = np.asarray(cm.push(W, np.stack([q, v, *cm.flow('', q, v)], 1)), float); y = noisy(x, level, g, one)
        if now: y[:, 2:] = x[:, 2:]
        s = cm.screen(y, g, guard=guard); c = None if s is None else s[0]
    return level, kind, c
if __name__ == "__main__":
    what = sys.argv[1]; n = int(sys.argv[2]) if len(sys.argv) > 2 else 40; seed = int(sys.argv[4]) if len(sys.argv) > 4 else 61
    m = int(sys.argv[5]) if len(sys.argv) > 5 else 1; one = 'one' in sys.argv
    levels = [float(x) for x in sys.argv[3].split(',')] if len(sys.argv) > 3 else [0, .003, .01, .03, .1]
    kinds = ('all', 'pair', 'turn', 'apart' if what == 'state' else 'none')
    with get_context("spawn").Pool(4) as P: o = Counter(P.imap_unordered(job, [(what, l, t, k, seed, m, one, 'now' in sys.argv, 'guard' in sys.argv if what == 'state' else 'plain' not in sys.argv) for l in levels for t in kinds for k in range(n)], 2))
    print('level kind   cap0 cap1 cap3 none')
    for l in levels:
        for t in kinds:
            r = [o[l, t, c] for c in (0, 1, 3, None)]; w = sum(o[l, t, c] for c in (0, 1) if c < ALLOW[t]); print('%5g %-6s' % (l, t), *('%4d' % x for x in r), 'WRONG %d' % w if w else '')
