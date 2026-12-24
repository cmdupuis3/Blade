"""Independent numpy version of 48_symmetry_from_noisy_orbits, with the sweeps
quoted in the README. Same method, its own integrator and random draws.

    python noisy_orbits.py                  all cells (needs numpy; about an hour on 4 cores)
    python noisy_orbits.py 0.01,100         one cell: noise, orbits
"""
import os
import sys
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
from multiprocessing import Pool
import numpy as np

DT, SEEDS, FIRST_SEED = 0.05, 12, 50000
CENTRES, ANCHORS, TOL, STEPS = 900, 225, 0.02, 3
MARGIN, HIDDEN = 10.0, 0.40
LAWS = {  # q, soft, push, power, number of symmetries
    "kepler": ([1, 1, 1], 0.0, [0, 0, 0], 1.5, 4),
    "plummer": ([1, 1, 1], 1.0, [0, 0, 0], 1.5, 3),
    "flattened": ([1, 1, 1.5], 0.0, [0, 0, 0], 1.5, 2),
    "lopsided": ([1, 1.4, 2], 0.5, [0.15, 0.1, -0.1], 1.5, 0),
    "line": ([1, 1, 1], 0.0, [0, 0, 0], 1.0, 4),  # force 1/r, exponent 1
}
CELLS = [(0.01, 25), (0.01, 50), (0.01, 100), (0.01, 200), (0.03, 100), (0.03, 200), (0.003, 50)]


def accel(x, law):
    q, soft, push, power, _ = LAWS[law]
    return np.array(push) - x * q / ((q * x**2).sum(-1, keepdims=True) + soft) ** power


def orbits(n, law, rng, samples=100, sub=20):
    d = rng.uniform([-1.4, -1.2, -0.6], [1.4, 1.2, 0.9], (8 * n, 3))
    r = np.linalg.norm(d, axis=1)
    x = d[(r > 0.8) & (r < 1.5)][:n]
    assert len(x) == n
    v = rng.normal(size=x.shape)
    v -= x * (v * x).sum(1, keepdims=True) / (x**2).sum(1, keepdims=True)
    v /= np.linalg.norm(v, axis=1, keepdims=True)
    v *= np.sqrt(np.abs((accel(x, law) * x).sum(1, keepdims=True))) * rng.uniform(0.85, 1.15, (n, 1))
    return fly(x, v, law, samples, sub)


def fly(x, v, law, samples=100, sub=20):
    out, h = [], DT / sub
    for _ in range(samples):
        out.append(x)
        for _ in range(sub):
            v = v + 0.5 * h * accel(x, law)
            x = x + h * v
            v = v + 0.5 * h * accel(x, law)
    return np.stack(out, 1)


def smooth(y, m=8):  # quartic fit over 17 samples; the window stops at the ends
    samples, out = y.shape[1], np.empty_like(y)
    for t in range(samples):
        a = min(max(t - m, 0), samples - 2 * m - 1)
        w = np.linalg.pinv(np.vander((np.arange(2 * m + 1) + a - t) / m, 5, increasing=True))[0]
        out[:, t] = np.einsum("j,njc->nc", w, y[:, a : a + 2 * m + 1])
    return out


def twice(f):  # Numerov double integral in time
    out = np.zeros_like(f)
    out[:, 2:] = np.cumsum(np.cumsum(DT**2 / 12 * (f[:, 2:] + 10 * f[:, 1:-1] + f[:, :-2]), 1), 1)
    return out


def straight(f):  # remove each orbit's best straight line
    t = np.arange(f.shape[1]) - (f.shape[1] - 1) / 2
    slope = np.einsum("t,ntk->nk", t, f) / (t**2).sum()
    return f - f.mean(1, keepdims=True) - t[None, :, None] * slope[:, None]


def kernel(a, c, slopes=False):
    """Matern 5/2 with local length and size. a = (x, len, size, grad log len, grad log size)."""
    x, e, s, de, ds = a
    y, f, r = c[:3]
    w = (e**2)[:, None] + f**2
    d2 = np.maximum((x**2).sum(1)[:, None] + (y**2).sum(1) - 2 * x @ y.T, 0)
    q = np.sqrt(10 * d2 / w)
    p = (2 * e[:, None] * f / w) ** 1.5 * s[:, None] * r * np.exp(-q)
    k = p * (1 + q + q * q / 3)
    if not slopes:
        return k
    g, t = -p * 5 / 3 * (1 + q), 2 * (e**2)[:, None] / w
    along = [k * (ds[:, i : i + 1] + 1.5 * de[:, i : i + 1] * (1 - t))
             + g * (2 * (x[:, i : i + 1] - y[:, i]) / w - d2 / w * t * de[:, i : i + 1]) for i in range(3)]
    return np.stack([k] + along, 1)


def joint(a, b):
    """Prior covariance of (value, gradient) at a with (value, gradient) at b: (na, 4, nb, 4)."""
    x, e, s, de, ds = a
    y, f, r, df, dr = b
    w = (e**2)[:, None] + f**2
    gap = x[:, None] - y
    u = (gap**2).sum(2) / w
    q = np.sqrt(10 * u)
    size = (2 * e[:, None] * f / w) ** 1.5 * s[:, None] * r * np.exp(-q)
    k0, k1, k2 = size * (1 + q + q * q / 3), -size * 5 / 3 * (1 + q), size * 25 / 3  # derivatives in u
    t = 2 * (e**2)[:, None] / w
    v = 2 - t
    de, df = np.broadcast_to(de[:, None], gap.shape), np.broadcast_to(df, gap.shape)
    a1 = ds[:, None] + 1.5 * de * (1 - t)[..., None]
    b1 = dr - 1.5 * df * (1 - t)[..., None]
    ua = 2 * gap / w[..., None] - (u * t)[..., None] * de
    ub = -2 * gap / w[..., None] - (u * v)[..., None] * df

    def outer(p, q, c):
        return c[..., None, None] * p[..., :, None] * q[..., None, :]

    out = np.empty(w.shape + (4, 4))
    out[..., 0, 0] = k0
    out[..., 1:, 0] = k0[..., None] * a1 + k1[..., None] * ua
    out[..., 0, 1:] = k0[..., None] * b1 + k1[..., None] * ub
    out[..., 1:, 1:] = (outer(a1, b1, k0) + outer(de, df, 1.5 * t * v * k0) + outer(a1, ub, k1) + outer(ua, b1, k1)
                        + outer(ua, ub, k2) - (2 * k1 / w)[..., None, None] * np.eye(3)
                        - outer(gap, df, 2 * v * k1 / w) - outer(de, ub, t * k1) + outer(de, df, u * t * v * k1))
    return out.transpose(0, 2, 1, 3)


def fit(a, y):
    n, samples, _ = y.shape
    cum = np.cumsum(1 / a[1])
    at = np.searchsorted(cum, (np.arange(CENTRES) + 0.5) / CENTRES * cum[-1])
    c = tuple(v[at] for v in a)
    x = straight(twice(kernel(a, c).reshape(n, samples, -1))).reshape(n * samples, -1)
    t = straight(y).reshape(-1, 3)
    g, b, total, count = x.T @ x, x.T @ t, (t**2).sum(), 3 * n * (samples - 2)
    prior = kernel(c, c) + 1e-9 * np.mean(c[2] ** 2) * np.eye(CENTRES)
    det, best = np.linalg.slogdet(prior)[1], None
    for level in 10.0 ** np.arange(-4, 0.1, 0.5):
        h = level * prior + g
        w = np.linalg.solve(h, b)
        noise2 = (total - (b * w).sum()) / count
        score = -0.5 * count * np.log(noise2) - 1.5 * (np.linalg.slogdet(h)[1] - det - CENTRES * np.log(level))
        if best is None or score > best[0]:
            best = (score, level, noise2, w, h)
    return c, prior, best


def believe(y):
    """Anchors, mean of (F, dF) there, and its covariance with and without the data."""
    x = smooth(y).reshape(-1, 3)
    n = len(x)
    flat = (x, np.full(n, 0.8), np.ones(n), 0 * x, 0 * x)
    c, _, best = fit(flat, y)
    rough = np.einsum("nak,kc->nac", kernel(flat, c, True), best[3])
    f2 = (rough[:, 0] ** 2).sum(1)
    mid = np.median(f2)
    slope = np.einsum("nic,nc->ni", rough[:, 1:], rough[:, 0]) / (mid + f2)[:, None]
    size = np.sqrt(1 + f2 / mid)
    bent = (x, 0.7 * size**-0.6, size, -0.6 * slope, slope)
    c, prior, (_, level, noise2, w, h) = fit(bent, y)
    at = (n * ((np.arange(ANCHORS) + 0.5) * (5**0.5 - 1) / 2 % 1)).astype(int)
    near = tuple(v[at] for v in bent)
    phi = kernel(near, c, True).reshape(4 * ANCHORS, -1)
    # The centres cannot represent all of the prior at the anchors. What they miss
    # is unknown, not zero: without it the fit is falsely certain.
    exact = joint(near, near).reshape(4 * ANCHORS, -1)
    missed = exact - phi @ np.linalg.solve(prior, phi.T)
    return (x[at], (phi @ w).reshape(ANCHORS, 4, 3),
            noise2 * phi @ np.linalg.solve(h, phi.T) + noise2 / level * missed, noise2 / level * exact)


def split(e, z):  # generators -> A, and s with violation = s . (F, dF) - A F
    a = e[:, :9].reshape(-1, 3, 3)
    lam = np.broadcast_to(2 * e[:, 9][:, None, None], (len(e), len(z), 1))
    return a, np.concatenate([lam, np.einsum("gpq,nq->gnp", a, z)], 2)


def violation(e, z, w):
    a, s = split(e, z)
    return np.einsum("gna,nai->gni", s, w) - np.einsum("giq,nq->gni", a, w[:, 0])


def pull(e, z, r):  # transpose of violation as a map on w
    a, s = split(e, z)
    out = np.einsum("gna,knc->gknac", s, r)
    out[:, :, :, 0] -= np.einsum("gic,kni->gknc", a, r)
    return out


def analyse(belief, most=5):
    z, mu, post, prior = belief
    na, slack, eye = len(z), TOL**2 / len(z), np.eye(3)
    t = np.zeros((10, 3, na, 3))
    for g in range(9):
        t[g, 0] = mu[:, 1 + g // 3] * z[:, g % 3 : g % 3 + 1]
        t[g, 1, :, g // 3] = mu[:, 0, g % 3]
    t[9, 2] = 2 * mu[:, 0]
    d, u = np.linalg.eigh(np.einsum("gtni,htni->gh", t, t))
    to, back = u * np.sqrt(d), (u / np.sqrt(d)).T

    def frame(v, w):  # span of v first, then the rest, least violated first
        m, vt = len(v), v @ to
        inside = vt.T @ np.linalg.solve(vt @ vt.T, vt) if m else np.zeros((10, 10))
        rest, q = np.eye(10) - inside, violation(back, z, w).reshape(10, -1)
        e = np.linalg.eigh(rest @ q @ q.T @ rest + 1e3 * inside)[1].T
        return np.concatenate([e[::-1][:m], e[: 10 - m]]) @ back

    def system(v, s):  # 1 + S M, M = sum of squared violations / slack
        a, lev = split(v, z)
        b = np.einsum("ic,gna->gniac", eye, lev)
        b[:, :, :, 0] -= a[:, None]
        mm = np.einsum("gniac,gnibd->nacbd", b, b, optimize=True) / slack
        full = np.einsum("xanb,nbcde->xacnde", s.reshape(na, 4, na, 4), mm, optimize=True)
        blind = np.einsum("gniac,nab,hnibc->gh", b, s.reshape(na, 4, na, 4)[np.arange(na), :, np.arange(na)], b, optimize=True)
        return np.eye(12 * na) + full.reshape(12 * na, -1), np.sqrt(np.linalg.eigvalsh(blind)[-1])

    def improve(e, m):  # one Gauss-Newton step along the complement rows
        v, rest, k = e[:m], e[m:], 10 - m
        a = system(v, post)[0]
        w = np.linalg.solve(a, mu.ravel()).reshape(na, 4, 3)
        g = violation(rest, z, w)
        p = pull(v, z, g).reshape(m * k, na * 4, 3)
        sp = np.einsum("xb,gbc->gxc", post, p).reshape(m * k, -1)
        flat = g.reshape(k, -1)
        h = np.kron(np.eye(m), flat @ flat.T) - p.reshape(m * k, -1) @ np.linalg.solve(a, sp.T) / slack
        h += 1e-6 * np.trace(h) / len(h) * np.eye(len(h))
        step = -np.linalg.solve(h, (violation(v, z, w).reshape(m, -1) @ flat.T).ravel()).reshape(m, k)
        return frame(v + min(1, 0.5 / np.abs(step).max()) * step @ rest, w)

    e = frame(np.zeros((0, 10)), mu)
    scores, hidden, found = [0.0], [0.0], [e[:0]]
    for m in range(1, most + 1):
        for _ in range(STEPS):
            e = improve(e, m)
        a, blind = system(e[:m], post)
        w = np.linalg.solve(a, mu.ravel()).reshape(na, 4, 3)
        misfit = (violation(e[:m], z, w) * violation(e[:m], z, mu)).sum() / slack
        scores.append(0.5 * (np.linalg.slogdet(system(e[:m], prior)[0])[1] - np.linalg.slogdet(a)[1] - misfit))
        hidden.append(blind)
        found.append(e[:m])
    return np.array(scores), np.array(hidden), found


def trial(job):
    law, sigma, n, seed = job
    rng = np.random.default_rng(seed)
    y = orbits(n, law, rng)
    scores, hidden, found = analyse(believe(y + sigma * rng.normal(size=y.shape)))
    m, order = int(scores.argmax()), np.sort(scores)
    v = found[m]
    trace = v[:, [0, 4, 8]].sum(1) / 3
    exponent = (trace * v[:, 9]).sum() / (trace**2).sum() if m else np.nan
    return m, order[-1] - order[-2], hidden[m], exponent


if __name__ == "__main__":
    cells = [(float(s), int(n)) for s, n in (c.split(",") for c in sys.argv[1:])] or CELLS
    print("right / wrong / no verdict; then count(margin, hidden violation) per seed")
    for sigma, n in cells:
        jobs = [(law, sigma, n, FIRST_SEED + k) for law in LAWS for k in range(SEEDS)]
        with Pool(4) as pool:
            out = pool.map(trial, jobs, chunksize=1)
        for i, law in enumerate(LAWS):
            runs, truth = out[i * SEEDS : (i + 1) * SEEDS], LAWS[law][4]
            said = [m if gap >= MARGIN and hid <= HIDDEN else -1 for m, gap, hid, _ in runs]
            good = [r[3] for r, s in zip(runs, said) if s == truth]
            tally = (said.count(truth), sum(s not in (truth, -1) for s in said), said.count(-1))
            power = f"{np.mean(good):.3f} +- {np.std(good):.3f}" if good and truth in (2, 4) else ""
            print(f"{law:9s} {sigma:<5g} {n:3d}  {'/'.join(map(str, tally)):8s} {power:16s}",
                  " ".join(f"{m}({gap:.0f},{hid:.2f})" for m, gap, hid, _ in runs), flush=True)
