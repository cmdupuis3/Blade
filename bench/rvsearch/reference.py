"""Independent dense reference for the radial-velocity search, and the synthetic data.

    python reference.py make  [n_epochs] [out.csv]   write a synthetic star
    python reference.py check [in.csv] [name=p,q,..] dense answers + a test of the scan identities,
                                                     at the true noise model, at a white one, and at
                                                     any model given as eleven numbers (order of THETA)

Nothing here is shared with rvsearch.blade or rvsearch.f90: the covariance is built
entry by entry from the kernel formulas and solved with numpy.linalg, at O(N^3).
"""
import sys
import numpy as np

# The noise model both programs use (rvsearch.blade names these in the same order).
THETA = dict(prot=25.0, q=6.0, f=0.4,
             vc=1.0, vr=2.0, lc=0.02, bc=-0.8, br=1.0,
             jrv=0.3, jhk=0.002, jbis=0.3)
PLANET = dict(period=37.3, k=1.1, phase=0.9)
F_LO, DF, N_FREQ = 1.0 / 200.0, 1.0e-5, 4096


def sho_blocks(dt, w0, q):
    """cov(X_i, X_j) for X = (G, G'/w0) of a unit-variance SHO, dt = t_i - t_j.

    Entries are the kernel and its derivatives (celerite eq. 26 differentiated):
    cov(G,G) = k, cov(G',G) = k', cov(G,G') = -k', cov(G',G') = -k''.
    """
    lam = w0 / (2 * q)
    wd = w0 * np.sqrt(1 - 1 / (4 * q * q))
    a = np.abs(dt)
    e, c, s = np.exp(-lam * a), np.cos(wd * a), np.sin(wd * a)
    k = e * (c + lam / wd * s)
    k1 = -np.sign(dt) * e * (w0 * w0 / wd) * s
    k2 = -w0 * w0 * e * (c - lam / wd * s)
    return k, k1 / w0, -k1 / w0, -k2 / (w0 * w0)


def covariance(t, sig, th):
    """3N x 3N covariance, ordered (epoch, series) with series = RV, log R'HK, BIS."""
    n = len(t)
    dt = t[:, None] - t[None, :]
    h = np.array([[th['vc'], th['vr']], [th['lc'], 0.0], [th['bc'], th['br']]])
    w1 = 2 * np.pi / th['prot']
    K = np.zeros((n, 3, n, 3))
    # G' is measured in units of the rotation rate, so the harmonic's G' counts double.
    for var, w0, sc in ((1.0, w1, 1.0), (th['f'], 2 * w1, 2.0)):
        gg, dg, gd, dd = sho_blocks(dt, w0, th['q'])
        for a in range(3):
            for b in range(3):
                K[:, a, :, b] += var * (h[a, 0] * h[b, 0] * gg + sc * h[a, 1] * h[b, 0] * dg
                                        + sc * h[a, 0] * h[b, 1] * gd + sc * sc * h[a, 1] * h[b, 1] * dd)
    K = K.reshape(3 * n, 3 * n)
    jit = np.array([th['jrv'], th['jhk'], th['jbis']])
    K[np.diag_indices(3 * n)] += (sig ** 2 + jit ** 2).ravel()
    return K


def base(t):
    """RV offset and slope, one offset per activity series."""
    n = len(t)
    u = (t - t.mean()) / (t[-1] - t[0])
    B = np.zeros((n, 3, 4))
    B[:, 0, 0], B[:, 0, 1], B[:, 1, 2], B[:, 2, 3] = 1.0, u, 1.0, 1.0
    return B.reshape(3 * n, 4)


def make(n, path):
    rng = np.random.default_rng(20261222)
    # one visit a night, observing seasons of 200 nights in 365, clear nights at random
    nights = np.arange(int(n * 365 / 200 / 0.55) + 400)
    nights = nights[(nights % 365) < 200]
    nights = np.sort(rng.choice(nights[:int(n / 0.55)], n, replace=False))
    t = nights + 0.5 + rng.uniform(-0.12, 0.12, n)
    sig = np.stack([rng.uniform(0.3, 0.6, n), rng.uniform(0.003, 0.006, n), rng.uniform(0.4, 0.8, n)], 1)
    y = np.linalg.cholesky(covariance(t, sig, THETA)) @ rng.standard_normal(3 * n)
    y = y.reshape(n, 3) + np.array([3.0, -4.9, 12.0])
    y[:, 0] += PLANET['k'] * np.cos(2 * np.pi * t / PLANET['period'] + PLANET['phase'])
    with open(path, 'w', newline='\n') as f:
        f.write('t,rv,s_rv,hk,s_hk,bis,s_bis\n')
        for i in range(n):
            f.write(f'{t[i]:.6f},{y[i,0]:.5f},{sig[i,0]:.5f},{y[i,1]:.6f},{sig[i,1]:.6f},{y[i,2]:.5f},{sig[i,2]:.5f}\n')


def load(path):
    d = np.loadtxt(path, delimiter=',', skiprows=1)
    y = d[:, [1, 3, 5]]
    return d[:, 0], y - y.mean(0), d[:, [2, 4, 6]]


def dense(t, y, sig, th, freqs):
    n = len(t)
    K = covariance(t, sig, th)
    B, v = base(t), y.ravel()
    Ki = np.linalg.inv(K)
    KB = Ki @ B
    P = Ki - KB @ np.linalg.solve(B.T @ KB, KB.T)       # K^-1 with the base projected out
    chi2 = v @ P @ v
    lnl = -0.5 * (chi2 + np.linalg.slogdet(K)[1] + 3 * n * np.log(2 * np.pi))
    rv = np.arange(0, 3 * n, 3)
    Prr, z = P[np.ix_(rv, rv)], (P @ v)[rv]
    tc = t - t.mean()
    out = np.empty(len(freqs))
    for k, f in enumerate(freqs):
        X = np.stack([np.cos(2 * np.pi * f * tc), np.sin(2 * np.pi * f * tc)], 1)
        out[k] = 0.5 * (X.T @ z) @ np.linalg.solve(X.T @ Prr @ X, X.T @ z)
    return chi2, lnl, out, Ki, rv


def fast_scan_check(t, sig, th, Ki, rv):
    """The RV block of K^-1 rebuilt from the absorbed generators, against the dense inverse."""
    n = len(t)
    w1, q = 2 * np.pi / th['prot'], th['q']
    H = np.array([[th['vc'], th['vr'], th['vc'], 2 * th['vr']], [th['lc'], 0, th['lc'], 0],
                  [th['bc'], th['br'], th['bc'], 2 * th['br']]])
    S0 = np.diag([1.0, 1.0, th['f'], th['f']])
    jit = np.array([th['jrv'], th['jhk'], th['jbis']])

    def trans(d):
        A = np.zeros((4, 4))
        for b, w0 in ((0, w1), (2, 2 * w1)):
            gg, dg, gd, dd = sho_blocks(np.array([d]), w0, q)
            A[b:b + 2, b:b + 2] = [[gg[0], gd[0]], [dg[0], dd[0]]]
        return A
    Pm = S0.copy()
    F, u, w, r, W = [], [], [], [], []
    for i in range(n):
        M, g = np.eye(4), np.zeros(4)
        Wi, wi, ri = np.zeros((4, 4)), np.zeros(4), 0.0
        for s in range(3):
            D = H[s] @ Pm @ H[s] + sig[i, s] ** 2 + jit[s] ** 2
            Kg = Pm @ H[s] / D
            # innovation of the column = d - (h M) x - (h g) c, with d = 1 for RV only
            hx, hc = H[s] @ M, (1.0 if s == 0 else 0.0) - H[s] @ g
            Wi += np.outer(hx, hx) / D
            wi += hx * hc / D
            ri += hc * hc / D
            M, g = M - np.outer(Kg, hx), g + Kg * hc
            Pm = Pm - np.outer(Kg, Kg) * D
        A = trans(t[i + 1] - t[i]) if i + 1 < n else np.zeros((4, 4))
        F.append(A @ M); u.append(A @ g); w.append(wi); r.append(ri); W.append(Wi)
        Pm = A @ Pm @ A.T + S0 - A @ S0 @ A.T
    L = np.zeros((4, 4))
    R = np.zeros((n, n))
    al = [None] * n
    for i in reversed(range(n)):
        R[i, i] = r[i] + u[i] @ L @ u[i]
        al[i] = F[i].T @ L @ u[i] - w[i]
        L = W[i] + F[i].T @ L @ F[i]
    for m in range(n):
        x = u[m]
        for i in range(m + 1, n):
            R[i, m] = R[m, i] = al[i] @ x
            x = F[i] @ x
    ref = Ki[np.ix_(rv, rv)]
    return np.abs(R - ref).max() / np.abs(ref).max()


if __name__ == '__main__':
    if sys.argv[1] == 'make':
        make(int(sys.argv[2]) if len(sys.argv) > 2 else 200, sys.argv[3] if len(sys.argv) > 3 else 'data/star200.csv')
    else:
        t, y, sig = load(sys.argv[2] if len(sys.argv) > 2 else 'data/star200.csv')
        freqs = F_LO + DF * np.arange(N_FREQ)
        white = dict(THETA, vc=0.0, vr=0.0, lc=0.0, bc=0.0, br=0.0,
                     jrv=y[:, 0].std(), jhk=y[:, 1].std(), jbis=y[:, 2].std())
        models = [('joint', THETA), ('white', white)]
        for arg in sys.argv[3:]:
            name, vals = arg.split('=')
            models.append((name, dict(zip(THETA, map(float, vals.split(','))))))
        for name, th in models:
            chi2, lnl, z, Ki, rv = dense(t, y, sig, th, freqs)
            k = int(z.argmax())
            print(f'{name}: chi2 = {chi2:.12g}  lnl = {lnl:.12g}  peak {k} P = {1/freqs[k]:.4f} d  z = {z[k]:.12g}  sum z = {z.sum():.12g}')
            print(f'   absorbed-generator identity, max relative error {fast_scan_check(t, sig, th, Ki, rv):.2e}')
