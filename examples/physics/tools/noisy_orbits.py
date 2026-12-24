"""Independent numpy version of 48_symmetry_from_noisy_orbits, with the sweeps
quoted in the README. Same estimator, its own integrator and random draws.

    python noisy_orbits.py          (needs numpy; under a minute on 4 cores)
"""
import os
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
from itertools import combinations_with_replacement
from multiprocessing import Pool
import numpy as np

DT, SEEDS, TOL = 0.05, 12, 0.01
LAWS = {  # q, soft, push, number of symmetries
    "kepler": ([1, 1, 1], 0.0, [0, 0, 0], 4),
    "plummer": ([1, 1, 1], 1.0, [0, 0, 0], 3),
    "flattened": ([1, 1, 1.5], 0.0, [0, 0, 0], 2),
    "lopsided": ([1, 1.4, 2], 0.5, [0.15, 0.1, -0.1], 0),
}


def accel(x, law):
    q, soft, push, _ = LAWS[law]
    return np.array(push) - x * q / ((q * x**2).sum(-1, keepdims=True) + soft) ** 1.5


def orbits(n, law, rng, samples=100, sub=20):
    d = rng.uniform([-1.4, -1.2, -0.6], [1.4, 1.2, 0.9], (8 * n, 3))
    r = np.linalg.norm(d, axis=1)
    x = d[(r > 0.8) & (r < 1.5)][:n]
    assert len(x) == n
    v = rng.normal(size=x.shape)
    v -= x * (v * x).sum(1, keepdims=True) / (x**2).sum(1, keepdims=True)
    v /= np.linalg.norm(v, axis=1, keepdims=True)
    v *= np.sqrt(np.abs((accel(x, law) * x).sum(1, keepdims=True))) * rng.uniform(0.85, 1.15, (n, 1))
    out, h = [], DT / sub
    for _ in range(samples):
        out.append(x)
        for _ in range(sub):
            v = v + 0.5 * h * accel(x, law)
            x = x + h * v
            v = v + 0.5 * h * accel(x, law)
    return np.stack(out, 1)


def smooth(y, m=8):
    fit = np.linalg.pinv(np.vander(np.arange(-m, m + 1) * DT, 5, increasing=True))
    w = np.lib.stride_tricks.sliding_window_view(y, 2 * m + 1, axis=1)
    return (w @ fit[0]).reshape(-1, 3), 2 * (w @ fit[2]).reshape(-1, 3)


def local_fit(x, a, anchors, reach):
    pairs = list(combinations_with_replacement(range(3), 2))
    force, jac, lev = [], [], []
    for z in anchors:
        u = (x - z) / reach
        w = 1 - (u**2).sum(1)
        near = w > 0
        u, w = u[near], w[near]
        b = np.column_stack([np.ones(len(u)), u] + [u[:, i] * u[:, j] for i, j in pairs])
        s = np.linalg.pinv((b * w[:, None]).T @ b) @ (b * w[:, None]).T
        c = s @ a[near]
        force.append(c[0])
        jac.append(c[1:4].T / reach)
        lev.append((s[1:4] ** 2).sum() / reach**2)
    return np.array(force), np.array(jac), np.array(lev)


def terms(z, f, j):
    n, eye = len(z), np.eye(3)
    t = np.zeros((3, n, 3, 10))
    t[0, :, :, :9] = np.einsum("nip,nq->nipq", j, z).reshape(n, 3, 9)
    t[1, :, :, :9] = -np.einsum("ip,nq->nipq", eye, f).reshape(n, 3, 9)
    t[2, :, :, 9] = 2 * f
    return t.reshape(3, 3 * n, 10)


def detect(job):
    law, sigma, half, reach, seed = job
    rng = np.random.default_rng(seed)
    y = orbits(2 * half, law, rng)
    y = y + sigma * rng.normal(size=y.shape)
    halves = [smooth(y[:half]), smooth(y[half:])]
    pool = np.concatenate([halves[0][0], halves[1][0]])
    z = pool[rng.choice(len(pool), 300, replace=False)]
    fits = [local_fit(x, a, z, reach) for x, a in halves]
    keep = np.argsort(np.maximum(fits[0][2], fits[1][2]))[:150]
    z = z[keep]
    (f1, j1), (f2, j2) = [(f[0][keep], f[1][keep]) for f in fits]
    t1, t2 = terms(z, f1, j1), terms(z, f2, j2)
    size = sum(t.T @ t for t in (*t1, *t2)) / 2
    cross = t1.sum(0).T @ t2.sum(0)
    d, u = np.linalg.eigh(size)
    w = (u / np.sqrt(d)).T
    e, v = np.linalg.eigh(w @ (cross + cross.T) / 2 @ w.T)
    v = w.T @ v
    hit = e < TOL
    trace = v[[0, 4, 8]].sum(0) / 3
    exponent = (hit * trace * v[9]).sum() / (hit * trace**2).sum() if hit.any() else np.nan

    def scaling(k):  # the best lambda for A = identity on the anchors k
        p = np.einsum("nip,np->ni", j1[k], z[k]) - f1[k]
        q = np.einsum("nip,np->ni", j2[k], z[k]) - f2[k]
        return -((p * f2[k]).sum() + (q * f1[k]).sum()) / (4 * (f1[k] * f2[k]).sum())

    r = np.linalg.norm(z, axis=1)
    drift = scaling(r > np.median(r)) - scaling(r <= np.median(r))
    return [e[0], hit.sum(), exponent, drift]


def main():
    rates = [(l, s, h, 0.45) for h in (200, 50) for l in LAWS for s in (0.0, 0.003, 0.01, 0.03)]
    bias = [(l, 0.0, 200, reach) for l in ("kepler", "plummer") for reach in (0.45, 0.3, 0.2)]
    with Pool(4) as pool:
        res = np.array(pool.map(detect, [(*c, s) for c in rates + bias for s in range(SEEDS)], chunksize=4))
    res = res.reshape(len(rates) + len(bias), SEEDS, 4)
    print("orbits  law        sigma  right wrong no-verdict")
    for (law, s, half, _), a in zip(rates, res):
        ok, right = a[:, 0] > -TOL, a[:, 1] == LAWS[law][3]
        print(f"{2 * half:6d}  {law:10s} {s:5.3f} {(ok & right).sum():6d}{(ok & ~right).sum():6d}{(~ok).sum():11d}")
    print("\nsigma = 0: exponent, and its outer-minus-inner drift, by reach")
    for (law, _, _, reach), a in zip(bias, res[len(rates):]):
        print(f"{law:10s} {reach:4.2f}  exponent {np.nanmedian(a[:, 2]):.3f}  drift {np.median(a[:, 3]):.3f}")


if __name__ == "__main__":
    main()
