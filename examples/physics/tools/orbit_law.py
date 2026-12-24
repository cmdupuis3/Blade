"""Independent numpy version of 49_law_from_noisy_orbits, with the sweep quoted
in the README. Same method, its own integrator and random draws.

    python orbit_law.py                  all cells (needs numpy)
    python orbit_law.py 0.01,10          one cell: noise, orbits
"""
import os
import sys
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
from multiprocessing import Pool
import numpy as np
from noisy_orbits import DT, orbits, smooth, straight, twice
import noisy_orbits

SEEDS, FIRST_SEED, RIVAL = 12, 80000, 3.0
Z = np.array([0, 0, 1.0])
PARTS = [(np.eye(3), 0 * Z), (np.outer(Z, Z), 0 * Z), (np.array([[0, 1, 0], [-1, 0, 0], [0, 0, 0.0]]), 0 * Z), (np.zeros((3, 3)), Z)]
NAMES = ["x", "a(a.x)", "a cross x", "a"]
MATS = np.array([PARTS[j // 7][0] for j in range(28)])  # rows act from the left: x @ M
CONS = np.array([PARTS[j // 7][1] for j in range(28)])
POWERS = np.array([j % 7 for j in range(28)])
KAPPAS, SOFTS = [0, -0.5, -0.3, 0.4, 1.0, 2.0], [0, 0.1, 0.3, 0.6, 1.0, 1.8]
TRUTH = {  # group, terms, softened; None: not in the term list, so the right answer is "refused"
    "kepler": (3, (3,), False), "line": (3, (2,), False), "plummer": (3, (3,), True),
    "flattened": (1, (3, 10), False), "stark": (1, (3, 21), False),
    "yukawa": None, "halo": None, "bulge": None, "swirl": None, "barely": None, "oblate": None, "lopsided": None,
}
CELLS = [(0.01, 5), (0.01, 10), (0.01, 25), (0.03, 10), (0.03, 25)]
older = noisy_orbits.accel


def accel(x, law):
    d, z = np.sqrt((x**2).sum(-1, keepdims=True)), x[..., 2:]
    if law == "stark":  # Kepler in a uniform field
        return -x / d**3 + 0.1 * Z
    if law == "yukawa":
        return -1.5 * x / d**3 * (1 + d / 2) * np.exp(-d / 2)
    if law == "halo":  # Navarro-Frenk-White
        return -3 * x / d**3 * (np.log(1 + d) - d / (1 + d))
    if law == "bulge":  # Hernquist
        return -3 * x / (d * (1 + d) ** 2)
    if law == "swirl":  # a push around the axis that fades with distance
        return -x / d**3 + 0.3 * np.exp(-d) * np.concatenate([-x[..., 1:2], x[..., :1], 0 * z], -1)
    if law in ("oblate", "barely"):
        return -x / d**3 - (0.15 if law == "oblate" else 0.01) * (x / d**5 - 5 * x * z**2 / d**7 + 2 * z * Z / d**5)
    return older(x, law)


noisy_orbits.accel = accel


def terms(x, js, kappa, soft):  # (n, 3, len(js))
    r2 = np.maximum((x**2).sum(1) + kappa * x[:, 2] ** 2 + np.maximum(soft, 0), 1e-3)
    return (np.einsum("nq,kqi->nik", x, MATS[js]) + CONS[js].T) * r2[:, None, None] ** (-0.5 * POWERS[js])


def turn(a, b):  # rotation by the small vector (b, -a, 0), acting on rows
    t = np.hypot(a, b) + 1e-9
    k = np.array([[0, 0, -a], [0, 0, -b], [a, b, 0]])
    return (np.eye(3) + np.sin(t) / t * k + (1 - np.cos(t)) / t**2 * k @ k).T


def frame(d):
    e = np.eye(3)[0 if abs(d[0]) < 0.7 else 1]
    u = e - (e @ d) * d
    u /= np.linalg.norm(u)
    return np.array([u, np.cross(d, u), d])


def normal(x, y, kappa, soft):
    n, samples, _ = x.shape
    f = terms(x.reshape(-1, 3), np.arange(28), kappa, soft).reshape(n, samples, -1)
    f = straight(twice(f)).reshape(-1, 28)
    return f.T @ f, f.T @ y.ravel()


def choose(g, b, pool, two):  # best one or two terms: gain, terms, coefficients
    d = np.diag(g)[:pool]
    b = b[:pool]
    if not two:
        j = int(np.argmax(b**2 / d))
        return b[j] ** 2 / d[j], (j,), [b[j] / d[j], 0.0]
    o = g[:pool, :pool]
    det = np.outer(d, d) - o**2
    ok = np.triu(np.ones((pool, pool), bool), 1) & (det > 1e-9 * np.outer(d, d))
    det = np.where(ok, det, 1)
    u, v = (d[None] * b[:, None] - o * b[None]) / det, (d[:, None] * b[None] - o * b[:, None]) / det
    gain = np.where(ok, u * b[:, None] + v * b[None], 0)
    j, k = np.unravel_index(gain.argmax(), gain.shape)
    return gain[j, k], (int(j), int(k)), [u[j, k], v[j, k]]


def find_axis(x, y):
    y = straight(y)

    def gain(d, kappa, soft):
        f = frame(d)
        return choose(*normal(x @ f.T, y @ f.T, kappa, soft), 28, True)[0]

    i = np.arange(24) + 0.5
    z, p = 1 - i / 24, i * np.pi * (3 - 5**0.5)
    dirs = np.c_[np.sqrt(1 - z**2) * np.cos(p), np.sqrt(1 - z**2) * np.sin(p), z]
    best, kappa, soft, j = max((gain(d, k, s), k, s, j) for j, d in enumerate(dirs) for k in (-0.4, 0, 0.5, 1.5) for s in (0, 0.4, 1.0))
    d, h = dirs[j], 0.15
    for _ in range(12):
        f, near = frame(d), []
        for p in np.arange(6) * np.pi / 3:
            e = d + h * (np.cos(p) * f[0] + np.sin(p) * f[1])
            near.append(e / np.linalg.norm(e))
        g = [gain(e, kappa, soft) for e in near]
        if max(g) > best:
            best, d = max(g), near[int(np.argmax(g))]
        else:
            h /= 2
    return d


def corrections(x, f, group, low, high):
    """Smooth changes of a force f that keep its symmetry, relative to its size: (n, 3, K)."""
    r = np.sqrt((x**2).sum(1))
    u, size = x / r[:, None], np.sqrt((f**2).sum(1))
    s = np.clip(2 * (np.log(r) - low) / (high - low) - 1, -1.2, 1.2)
    if group == 3:  # radial, any function of the radius
        return (size[:, None] * u)[:, :, None] * np.polynomial.chebyshev.chebvander(s, 5)[:, None]
    if group == 0:  # any direction: second degree in u, linear in log r
        a, b, c = u.T
        shape = np.stack([1 + 0 * a, a, b, c, a * b, a * c, b * c, a * a - b * b, 3 * c * c - 1], 1)
        shape = np.concatenate([shape, s[:, None] * shape], 1)
        return np.einsum("n,ic,nk->nick", size, np.eye(3), shape).reshape(len(x), 3, -1)
    ways = np.stack([u, np.broadcast_to(Z, u.shape), np.c_[-u[:, 1], u[:, 0], 0 * r]], 2)
    shape = np.einsum("nk,nl->nkl", np.polynomial.chebyshev.chebvander(s, 3), u[:, 2:] ** np.arange(3)).reshape(len(x), -1)
    return np.einsum("n,niv,nk->nivk", size, ways, shape).reshape(len(x), 3, -1)


def simulate(start, shared, js, sub=2, extra=None, among=None):
    """RK4 for a batch: start (m, n, 6), shared (m, 6) -> positions (m, n, 100, 3).
    extra (m, K) switches on `corrections`, described by among = (group, low, high)."""
    m, n, _ = start.shape
    w = np.repeat(shared, n, 0)
    x, v, h, out = start[..., :3].reshape(-1, 3), start[..., 3:].reshape(-1, 3), DT / sub, []

    def f(x):  # the same as `terms` times the constants, written out for speed
        z = x[:, 2]
        r2 = np.maximum((x * x).sum(1) + w[:, 2] * z * z + np.maximum(w[:, 3], 0), 1e-3)
        g = np.zeros_like(x)
        for i, j in enumerate(js):
            size = w[:, i] * r2 ** (-0.5 * (j % 7))
            if j < 7:
                g += size[:, None] * x
            elif j // 7 == 2:
                g += size[:, None] * (x @ MATS[j])
            else:
                g[:, 2] += size * z if j < 14 else size
        return g if extra is None else g + np.einsum("nik,nk->ni", corrections(x, g, *among), e)

    e = None if extra is None else np.repeat(extra, n, 0)
    for _ in range(100):
        out.append(x)
        for _ in range(sub):
            a = f(x)
            v2 = v + h / 2 * a
            b = f(x + h / 2 * v)
            v3 = v + h / 2 * b
            c = f(x + h / 2 * v2)
            v4 = v + h * c
            d = f(x + h * v3)
            x = x + h / 6 * (v + 2 * v2 + 2 * v3 + v4)
            v = v + h / 6 * (a + 2 * b + 2 * c + d)
    out = np.stack(out, 1).reshape(m, n, 100, 3)
    return np.stack([o @ turn(*s[4:]) for o, s in zip(out, shared)])


STRETCHES = [17, 30, 55, 100]  # samples of each orbit in view


def match(js, free, guess, x, y, start=None):
    """Least squares over the law's constants and every start. It begins with a short
    stretch of each orbit and takes a longer one when the noise is all that is left:
    a wrong phase late in the orbit is otherwise a trap. A `start` from another law
    that fits skips to the whole orbit."""
    n, js = len(y), np.array(js)
    stretch, tries, warm, lam, nudge = 0, 0, 2, 1e-3, 1e-5
    if start is None:
        f = np.einsum("nik,k->ni", terms(x.reshape(-1, 3), js, guess[2], guess[3]), guess[: len(js)]).reshape(y.shape)
        line = np.einsum("pt,ntc->npc", np.linalg.pinv(np.vander(np.arange(20) * DT, 2, increasing=True)), (y - twice(f))[:, :20])
        start = np.concatenate([line[:, 0], line[:, 1] - DT / 2 * f[:, 0]], 1)
    else:
        stretch, warm = 3, 0
    shared, live, sigma2 = np.array(guess, float), np.flatnonzero(free), (np.diff(y, 6, axis=1) ** 2).mean() / 924
    while True:
        horizon, moves = STRETCHES[stretch], live[:0] if warm else live
        s = np.repeat(start[None], 7 + len(moves), 0)
        w = np.repeat(shared[None], len(s), 0)
        for i in range(6):
            s[i + 1, :, i] += nudge
        for i, k in enumerate(moves):
            w[7 + i, k] += nudge
        p = simulate(s, w, js)[:, :, :horizon].reshape(len(s), n, -1)
        if not np.isfinite(p).all():
            return np.inf, shared, np.inf, start
        jac = ((p[1:] - p[0]) / nudge).transpose(1, 0, 2)
        r = y[:, :horizon].reshape(n, -1) - p[0]
        h = jac @ jac.transpose(0, 2, 1)
        g = np.einsum("nit,nt->ni", jac, r)
        a, c = h[:, :6, :6].copy(), h[:, :6, 6:]
        a[:, range(6), range(6)] *= 1 + lam
        solved = np.linalg.solve(a, np.concatenate([c, g[:, :6, None]], 2))
        left = h[:, 6:, 6:].sum(0) - np.einsum("nia,nib->ab", c, solved[:, :, :-1])
        left[np.diag_indices(len(moves))] += lam * np.diag(h[:, 6:, 6:].sum(0))
        step = np.linalg.lstsq(left, g[:, 6:].sum(0) - np.einsum("nia,ni->a", c, solved[:, :, -1]), rcond=1e-13)[0] if len(moves) else np.zeros(0)
        new, w = start + solved[:, :, -1] - solved[:, :, :-1] @ step, shared.copy()
        w[moves] += step
        was, now = (r**2).sum(), ((y[:, :horizon].reshape(n, -1) - simulate(new[None], w[None], js)[0, :, :horizon].reshape(n, -1)) ** 2).sum()
        better = now < was
        if better:
            start, shared = new, w
        lam = max(0.1 * lam, 1e-7) if better else 10 * lam
        if warm:
            warm -= 1
            continue
        tries += 1
        done = better and was - now < 0.05 * sigma2
        if stretch < 3 and (done or tries >= 8 or min(was, now) < 1.15 * sigma2 * 3 * n * horizon):
            stretch, tries, lam = stretch + 1, 0, 1e-3
        elif stretch == 3 and (done or tries >= 24 or lam > 1e6):
            break
    r = y - simulate(start[None], shared[None], js)[0]
    total = (r**2).sum()
    # left over from a wrong law is smooth in time, noise is not
    return total, shared, sum((r[:, lag:] * r[:, :-lag]).sum() for lag in range(1, 6)) / total, start


def improvement(js, free, shared, start, y, group):
    """How much a small smooth correction to the law would improve the fit, once every
    constant and start has moved along: chi-square and its degrees of freedom. Third,
    the relative error of the force itself, rms over the data, if it may be any
    smooth force of this symmetry; fourth, the radii this holds for."""
    n, js, live = len(y), np.array(js), np.flatnonzero(free)
    r = np.sqrt((y**2).sum(2))
    among = (group, *np.log(np.quantile(r, [0.01, 0.99])))
    k = corrections(np.ones((1, 3)), np.ones((1, 3)), *among).shape[2]
    m, nudge = 7 + len(live) + k, 1e-5
    s, w, e = np.repeat(start[None], m, 0), np.repeat(shared[None], m, 0), np.zeros((m, k))
    for i in range(6):
        s[i + 1, :, i] += nudge
    for i, c in enumerate(live):
        w[7 + i, c] += nudge
    e[range(m - k, m), range(k)] = nudge
    p = simulate(s, w, js, 2, e, among).reshape(m, n, -1)
    jac, r = ((p[1:] - p[0]) / nudge).transpose(1, 0, 2), y.reshape(n, -1) - p[0]
    a, c = jac[:, :6], jac[:, 6:]
    both = np.concatenate([c, r[:, None]], 1)
    both = both - np.einsum("nki,nit->nkt", np.linalg.solve(a @ a.transpose(0, 2, 1), a @ both.transpose(0, 2, 1)).transpose(0, 2, 1), a)
    q = both.transpose(1, 0, 2).reshape(len(both[0]), -1)
    law, add, left = q[: len(live)], q[len(live) : -1], q[-1]
    size = np.sqrt((add**2).sum(1))
    where = p[0].reshape(-1, 3) @ turn(*shared[4:]).T  # back to the law's own frame
    f = np.einsum("nik,k->ni", terms(where, js, shared[2], shared[3]), shared[: len(js)])
    ways = corrections(where, f / np.sqrt((f**2).sum(1, keepdims=True)), *among).reshape(-1, k) / size
    d, v = np.linalg.eigh((add / size[:, None]) @ (add / size[:, None]).T)
    keep = d > 1e-8
    spread = ((ways @ v[:, keep]) ** 2).sum(0) / d[keep] / len(where)
    base = np.linalg.qr(law.T)[0]
    add, left = add - (add @ base) @ base.T, left - base @ (base.T @ left)
    u, d, _ = np.linalg.svd(add.T / np.sqrt((q[len(live) : -1] ** 2).sum(1)), full_matrices=False)
    u = u[:, d > 1e-4]
    gain = ((left @ u) ** 2).sum()
    dof = left.size - 6 * n - len(live) - u.shape[1]
    noise2 = (left @ left - gain) / dof
    return gain / noise2, u.shape[1], np.sqrt(noise2 * spread.sum()), np.exp(among[1:])


def discover(y):
    n = len(y)
    x = smooth(y)
    f = frame(find_axis(x, y))
    x, y = x @ f.T, y @ f.T
    sigma2 = (np.diff(y, 6, axis=1) ** 2).mean() / 924
    count = 3 * n * 100 - 6 * n
    cells = [(k, s, normal(x, straight(y), k, s)) for k in KAPPAS for s in SOFTS]
    table = []
    for h in range(12):
        two, soft, bent, pool = h % 2 == 1, h // 2 % 2 == 1, h >= 8, 7 if h < 4 else 28
        (_, js, c), k, s = max((choose(*gb, pool, two), k, s) for k, s, gb in cells if (k != 0) == bent and (s != 0) == soft)
        free = [1, two, bent, soft, h >= 4, h >= 4]
        misfit, shared, smoothness, start = match(js, free, [*c, k, s, 0, 0], x, y)
        sets = pool * (pool - 1) / 2 if two else pool
        cost = count / 2 * np.log(misfit / count) + sum(free) / 2 * np.log(count) + np.log(sets)
        table.append((cost, misfit / count / sigma2, h, js, shared, smoothness, start, free))
    table.sort(key=lambda t: t[0])
    # misfit: four standard errors, counting that of the noise estimate. Smoothness:
    # three, around the -0.1 that fitting each start leaves in pure noise.
    limit, smooth_limit = 1 + 4 * np.sqrt(2 * 4.17 / (300 * n)), -0.1 + 3 * np.sqrt(5 / (300 * n))

    def faults(t):
        """Standard errors by which a smooth correction helps: inside the law's symmetry, and outside."""
        if not (t[1] < limit and t[5] < smooth_limit):
            return [np.inf, np.inf], None, None
        gains = [improvement(t[3], t[7], t[4], t[6], y, g) for g in (3 if t[2] < 4 else 1, 0)]
        return [((g / d) ** (1 / 3) - 1 + 2 / (9 * d)) / np.sqrt(2 / (9 * d)) for g, d, _, _ in gains], gains[0][2], gains[0][3]

    # the laws the data cannot tell apart by cost; accepted: those nothing smooth improves
    near = [(t, faults(t)) for t in table if t[0] < table[0][0] + RIVAL]
    good = [t for t, z in near if max(z[0]) < 3]
    best = good[0] if good else table[0]
    z, band, radii = next(z for t, z in near if t is best)
    # a rival is another accepted law that is not the best one with something added
    rivals = [t for t in good[1:] if not set(best[3]) <= set(t[3])]
    axis = Z @ turn(*best[4][4:]) @ f
    return bool(good), 3 if best[2] < 4 else 1, best, axis, rivals[0] if rivals else None, z, band, radii, f, table


def trial(job):
    law, sigma, n, seed = job
    rng = np.random.default_rng(seed)
    y = orbits(n, law, rng)
    y = y + sigma * rng.normal(size=y.shape)
    q = np.linalg.qr(rng.normal(size=(3, 3)))[0]
    q *= np.sign(np.linalg.det(q))
    with np.errstate(all="ignore"):
        fits, group, best, axis, rival, z, band, radii, f, _ = discover(y @ q.T)
    truth = TRUTH[law]
    right = truth is not None and (group, best[3], best[2] // 2 % 2 == 1) == truth
    if truth and law == "flattened":
        right = right and best[2] >= 8
    tilt = np.degrees(np.arccos(min(1, abs(axis @ q @ Z)))) if group == 1 else np.nan
    # how far the law found is from the true force, over the true positions
    x = orbits(n, law, np.random.default_rng(seed)).reshape(-1, 3)
    back = turn(*best[4][4:]) @ f @ q
    guess = np.einsum("nik,k->ni", terms(x @ back.T, np.array(best[3]), best[4][2], best[4][3]), best[4][: len(best[3])]) @ back
    true = accel(x, law)
    off = np.sqrt((((guess - true) ** 2).sum(1) / (true**2).sum(1)).mean())
    return fits, right, group, best, tilt, rival, z, band, radii, off


def name(js):
    return " + ".join(f"{NAMES[j // 7]}/R^{j % 7}" for j in js)


if __name__ == "__main__":
    cells = [(float(s), int(n)) for s, n in (c.split(",") for c in sys.argv[1:])] or CELLS
    print("right / wrong / cannot tell / refused")
    for sigma, n in cells:
        with Pool(4) as pool:
            out = pool.map(trial, [(law, sigma, n, FIRST_SEED + k) for law in TRUTH for k in range(SEEDS)], chunksize=1)
        for i, law in enumerate(TRUTH):
            runs = out[i * SEEDS : (i + 1) * SEEDS]
            said = ["refused" if not r[0] else "cannot tell" if r[5] else "right" if r[1] else "wrong" for r in runs]
            tally = "/".join(str(said.count(s)) for s in ("right", "wrong", "cannot tell", "refused"))
            print(f"{law:9s} {sigma:g} {n:3d}  {tally}")
            for s, (_, _, group, best, tilt, rival, z, band, radii, off) in zip(said, runs):
                print(f"    {s:11s} misfit {best[1]:.3f} faults {z[0]:.1f} {z[1]:.1f} {'rival ' + name(rival[3]) if rival else ''} | group {group}: {name(best[3])}",
                      np.round(best[4], 3).tolist(), f"axis off {tilt:.2f} deg" if group == 1 else "",
                      f"force known to {100 * band:.2f}% at R {radii[0]:.2f}-{radii[1]:.2f}, off by {100 * off:.2f}%" if band else "", flush=True)
