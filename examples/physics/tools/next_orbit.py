"""Which orbit to measure next, so that the laws still standing come apart.

`suggest` computes one: for each allowed start, how badly the best law would fail if a
competitor that still fits were true. The comparison below found it no better than one
orbit from each end of the allowed range, so example 49 uses that rule instead.

    python next_orbit.py                 the comparison quoted in the README, 45 min
"""
import os
import sys
from multiprocessing import Pool
import numpy as np
import orbit_law as ol
from noisy_orbits import fly, orbits, smooth

SIGMA, FIRST, SEEDS, FIRST_SEED = 0.01, 10, 12, 93000
RADII = np.geomspace(0.5, 4, 8)          # where an orbit may start; all of it must stay within 5% of these
SPEEDS = [0.85, 1.0, 1.2]                # in units of the circular speed there
LEANS = [0, np.pi / 4, np.pi / 2]        # the orbit's plane against the axis; one is enough without an axis


def starts(law, group):
    """All allowed starts, in the frame of the data, with speeds from the law found."""
    _, _, _, js, w = law[:5]
    out = []
    for r in RADII:
        for lean in LEANS if group == 1 else LEANS[:1]:
            x = r * np.array([np.cos(lean), 0, np.sin(lean)])
            f = ol.terms(x[None], np.array(js), w[2], w[3])[0] @ w[: len(js)]
            for s in SPEEDS:
                out.append(np.r_[x, 0, s * np.sqrt(abs(f @ x)), 0])
    out = np.array(out)
    path = np.linalg.norm(ol.simulate(turned(out, w)[None], w[None], np.array(js))[0], axis=2)
    return out[(path.min(1) > 0.95 * RADII[0]) & (path.max(1) < 1.05 * RADII[-1])]


def turned(z, w):  # a start in the data's frame -> in the law's own
    t = ol.turn(*w[4:]).T
    return np.concatenate([z[..., :3] @ t, z[..., 3:] @ t], -1)


def competitors(x, y, best, group, limit, sigma2, most=40):
    """Every law of the same symmetry that the data still allow: (weight, terms, constants)."""
    straight_y, count = ol.straight(y), 294 * len(y)
    pool = 7 if group == 3 else 28
    seen = {}
    for kappa in [0] if group == 3 else ol.KAPPAS:
        for soft in ol.SOFTS:
            g, b = ol.normal(x, straight_y, kappa, soft)
            for j in range(pool):
                for k in range(j, pool):
                    js = [j] if j == k else [j, k]
                    m = g[np.ix_(js, js)]
                    if j != k and m[0, 0] * m[1, 1] - m[0, 1] ** 2 < 1e-9 * m[0, 0] * m[1, 1]:
                        continue
                    c = np.linalg.solve(m, b[js])
                    key = (*js, kappa != 0, soft != 0)
                    if key not in seen or c @ b[js] > seen[key][0]:
                        seen[key] = (c @ b[js], js, [*c, *[0] * (2 - len(js)), kappa, soft, *best[4][4:]])
    out = []
    for _, js, guess in sorted(seen.values(), key=lambda t: -t[0])[:most]:
        free = [1, len(js) == 2, guess[2] != 0, guess[3] != 0, group == 1, group == 1]
        misfit, w = ol.match(js, free, guess, x, y, best[6])[:2]
        if misfit / count / sigma2 < limit:
            out.append((misfit / sigma2, js, w))
    low = min([best[1] * count, *[t[0] for t in out]])
    return [(np.exp(-(t[0] - low) / 2), t[1], t[2]) for t in out if t[0] < low + 12]


def tangent(js, free, w, z):
    """Positions from each start, and their response to the start and the free constants."""
    live, nudge = np.flatnonzero(free), 1e-5
    s, v = np.repeat(z[None], 7 + len(live), 0), np.repeat(w[None], 7 + len(live), 0)
    for i in range(6):
        s[i + 1, :, i] += nudge
    for i, k in enumerate(live):
        v[7 + i, k] += nudge
    p = ol.simulate(s, v, np.array(js)).reshape(len(s), len(z), -1)
    return p[0], ((p[1:] - p[0]) / nudge).transpose(1, 0, 2)


def suggest(y, found):
    """y (n, 100, 3) in the lab; found is what `discover` said. Returns the start of
    the next orbit, and for every allowed one the chance that the best law would be
    seen to fail if one of its competitors were true."""
    _, group, best, _, _, _, _, _, f, _ = found
    n, sigma2 = len(y), (np.diff(y, 6, axis=1) ** 2).mean() / 924
    y = y @ f.T
    limit = 1 + 4 * np.sqrt(2 * 4.17 / (300 * n))
    rivals = competitors(smooth(y), y, best, group, limit, sigma2)
    z, js, free, w = starts(best, group), best[3], best[7], best[4]
    # what the old orbits say about the constants, their starts being free
    _, jac = tangent(js, free, w, best[6])
    a, c = jac[:, :6], jac[:, 6:]
    known = (c @ c.transpose(0, 2, 1) - c @ a.transpose(0, 2, 1) @ np.linalg.solve(a @ a.transpose(0, 2, 1), a @ c.transpose(0, 2, 1))).sum(0)
    # on a new orbit the best law may move its start and, within `known`, its constants
    own, jac = tangent(js, free, w, turned(z, w))
    prior = np.zeros((jac.shape[1],) * 2)
    prior[6:, 6:] = known
    chance, total = np.zeros(len(z)), 1e-300
    for weight, terms, v in rivals:
        gap = ol.simulate(turned(z, v)[None], v[None], np.array(terms))[0].reshape(len(z), -1) - own
        ok = np.isfinite(gap).all(1) & np.isfinite(jac).all((1, 2))
        gap = np.where(ok[:, None], gap, 0)
        b = np.einsum("nit,nt->ni", np.nan_to_num(jac), gap)
        move = np.linalg.solve(np.nan_to_num(jac @ jac.transpose(0, 2, 1)) + prior + 1e-9 * np.eye(len(prior)), b[..., None])[..., 0]
        excess = ((gap**2).sum(1) - (b * move).sum(1)) / sigma2
        chance += weight * (1 - np.exp(-np.maximum(excess, 0) / 20))  # 20 is a clear chi-square
        total += weight
    chance /= total
    return z[int(np.argmax(chance))] @ np.kron(np.eye(2), f), chance, z, rivals


def fault_everywhere(found, law, q):
    """Relative error of the force found, rms over all allowed radii and directions."""
    best, f = found[2], found[8]
    d = np.random.default_rng(1).normal(size=(4000, 3))
    x = d / np.linalg.norm(d, axis=1, keepdims=True) * np.geomspace(RADII[0], RADII[-1], 4000)[:, None]
    back = ol.turn(*best[4][4:]) @ f @ q
    guess = np.einsum("nik,k->ni", ol.terms(x @ back.T, np.array(best[3]), best[4][2], best[4][3]), best[4][: len(best[3])]) @ back
    true = ol.accel(x, law)
    return np.sqrt((((guess - true) ** 2).sum(1) / (true**2).sum(1)).mean())


def verdict(found, law, q):
    fits, group, best, axis, rival = found[:5]
    right = ol.TRUTH[law] is not None and (group, tuple(best[3])) == ol.TRUTH[law][:2] and best[7][2] == (law == "flattened") and best[7][3] == ol.TRUTH[law][2]
    right = right and (group == 3 or abs(axis @ q[:, 2]) > np.cos(np.radians(5)))
    word = "refused" if not fits else "cannot tell" if rival else "right" if right else "wrong"
    return word, 100 * fault_everywhere(found, law, q)


def trial(job):
    """The same first orbits, then one or two more, chosen in several ways."""
    law, seed = job
    rng = np.random.default_rng(seed)
    q = np.linalg.qr(rng.normal(size=(3, 3)))[0]
    q[:, 0] *= np.linalg.det(q)
    first = (orbits(FIRST, law, rng)) @ q.T
    first = first + SIGMA * rng.normal(size=first.shape)

    def measure(z, rng):  # z in the lab
        p = fly(z[None, :3] @ q, z[None, 3:] @ q, law) @ q.T
        return p + SIGMA * rng.normal(size=p.shape)

    def end(which, rng):  # by hand: the nearest or the farthest allowed start, any speed and plane
        z = starts(before[2], before[1])
        r = np.linalg.norm(z[:, :3], axis=1)
        return rng.permutation(z[np.isclose(r, r[which(r)])])[0] @ np.kron(np.eye(2), before[8])

    with np.errstate(all="ignore"):
        before = ol.discover(first)
        out, picks = {"before": verdict(before, law, q)}, None
        def judge(way, new):
            found = ol.discover(np.concatenate([first, *new]))
            out[way] = verdict(found, law, q)
            return found

        r1, r2, r3 = (np.random.default_rng([seed, i]) for i in range(3))
        alike = orbits(2, law, r1) @ q.T
        judge("alike 2", [alike + SIGMA * r1.normal(size=alike.shape)])
        near, far = (measure(end(which, r2), r2) for which in (np.argmin, np.argmax))
        judge("near", [near])
        judge("far", [far])
        judge("near, far", [near, far])
        z = suggest(first, before)[0]
        one = measure(z, r3)
        found = judge("chosen 1", [one])
        w = suggest(np.concatenate([first, one]), found)[0]
        judge("chosen 2", [one, measure(w, r3)])
        picks = [round(float(np.linalg.norm(p[:3])), 2) for p in (z, w)]
    return out, picks


if __name__ == "__main__":
    laws = sys.argv[1].split(",") if len(sys.argv) > 1 else ["kepler", "plummer", "flattened", "yukawa", "halo", "bulge", "stark"]
    seeds, first = (int(sys.argv[2]), int(sys.argv[3])) if len(sys.argv) > 3 else (SEEDS, FIRST_SEED)
    print("right / wrong / cannot tell / refused, median error of the force from R 0.5 to 4")
    with Pool(int(os.environ.get("JOBS", 0)) or None) as pool:
        for law in laws:
            got = []
            for k, (out, picks) in enumerate(pool.imap(trial, [(law, first + k) for k in range(seeds)])):
                got.append(out)
                print("   ", law, first + k, *[f"{w}: {v} {e:.2f}%" for w, (v, e) in out.items()], picks, flush=True)
            for way in got[0]:
                words = [g[way][0] for g in got]
                print(f"{law:10}{way:11}" + "/".join(str(words.count(w)) for w in ("right", "wrong", "cannot tell", "refused")), f"{np.median([g[way][1] for g in got]):.2f}%", flush=True)
