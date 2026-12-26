"""Minimax polynomials with mpmath. fit(f, w, a, b, n): the n coefficients p, lowest first, that minimise the largest
|w(x) (f(x) - p(x))| on [a, b] (Remez exchange), rounded to doubles, and that largest error after the rounding. The
callers' weights fall with x, so a coefficient's rounding is far below the error of the polynomial."""
import mpmath as mp


def solve(f, w, a, b, k):
    span = b - a; mid = (a + b) / 2
    pts = [mid - span / 2 * mp.cos(mp.pi * (2 * i + 1) / (2 * (k + 1))) for i in range(k + 1)]
    pts = [x if abs(x) > span / 100 else x + span / 50 for x in pts]      # (the weight is 0 at 0)
    grid = [mid - span / 2 * mp.cos(mp.pi * i / (24 * (k + 1))) for i in range(24 * (k + 1) + 1)]
    grid = [x for x in grid if abs(x) > span * mp.mpf(10) ** -4]
    F = [f(x) for x in grid]; W = [w(x) for x in grid]
    best = None
    for _ in range(12):
        A = mp.matrix(k + 1, k + 1); y = mp.matrix(k + 1, 1)
        for i, x in enumerate(pts):
            for j in range(k): A[i, j] = x ** j * w(x)
            A[i, k] = (-1) ** i; y[i] = f(x) * w(x)
        s = mp.lu_solve(A, y); c = [s[j] for j in range(k)]; level = abs(s[k])
        E = [W[i] * (F[i] - mp.polyval(list(reversed(c)), x)) for i, x in enumerate(grid)]
        big = max(abs(e) for e in E)
        if best is None or big < best[1]: best = (c, big)
        if big <= level * mp.mpf("1.01"): break
        # the largest error between two changes of its sign, then the k + 1 of them that alternate best
        runs = []; top = 0
        for i in range(1, len(E)):
            if (E[i] > 0) != (E[i - 1] > 0): runs.append(top); top = i
            elif abs(E[i]) > abs(E[top]): top = i
        runs.append(top)
        while len(runs) > k + 1:
            j = min(range(len(runs)), key=lambda q: abs(E[runs[q]]))
            if j not in (0, len(runs) - 1) and len(runs) > k + 2:         # an inner one goes with a neighbour
                runs.pop(j); runs.pop(j - 1 if abs(E[runs[j - 1]]) < abs(E[runs[j]]) else j)
            else: runs.pop(0 if abs(E[runs[0]]) < abs(E[runs[-1]]) else -1)
        if len(runs) < k + 1: break
        pts = [grid[i] for i in runs]
    return best[0]


def fit(f, w, a, b, n):
    a, b = mp.mpf(a), mp.mpf(b)
    c = [float(q) for q in solve(f, w, a, b, n)]
    x = [a + (b - a) * i / 1999 for i in range(2000)]
    return c, max(abs(w(t) * (f(t) - mp.polyval([mp.mpf(q) for q in reversed(c)], t))) for t in x if t != 0)
