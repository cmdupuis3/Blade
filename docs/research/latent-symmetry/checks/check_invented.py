"""How often an encoder with no task invents a symmetry (plan cell N1).

The program of examples/13_invented_symmetry.blade in JAX, over many seeds: train an
invertible encoder to make every rotation of its output look like a symmetry, then
count symmetries (check_count.py) on 2000 fresh points before and after. Two laws:
`spindle` has one symmetry, `none` has none. Each line gives the counts, the ladder
after training, and how fast each rotation of the output moves the law's height and
squared radius (smallest first; 0 for a true symmetry of the spindle).

    python check_invented.py [law] [steps]     # 12 seeds; needs jax
"""
import os, sys
os.environ["XLA_FLAGS"] = "--xla_cpu_multi_thread_eigen=false"
import jax, jax.numpy as J, numpy as np
from multiprocessing import get_context
from check_count import discover
jax.config.update("jax_enable_x64", True)

UNITS, BATCH, BATCHES = 16, 256, 4
SO3 = np.array([[[0, -1, 0], [1, 0, 0], [0, 0, 0]], [[0, 0, -1], [0, 0, 0], [1, 0, 0]], [[0, 0, 0], [0, 0, -1], [0, 1, 0]]]) / np.sqrt(2)

def draw(law, n, g):
    z = g.normal(size=(n, 3)); s = np.where(g.random(n) < .5, .5, 1.5)[:, None]
    if law == "spindle": return np.c_[z[:, :2] * s, z[:, 2]]
    return np.c_[z[:, :1] * s, np.sign(z[:, 1:2]) * (1 + .4 * g.normal(size=(n, 1))), z[:, 2]]

def net(A, B, a, b, np_=J):
    h = np_.tanh(np_.outer(a, A[:, 0]) + np_.outer(b, A[:, 1]) + A[:, 2])
    return h @ B[:, :UNITS].T + B[:, UNITS]
def encode(p, x):
    c = [x[:, 0], x[:, 1], x[:, 2]]
    for k, (A, B) in enumerate(p):
        o = net(A, B, c[(k + 1) % 3], c[(k + 2) % 3]); c[k % 3] = c[k % 3] * J.exp(o[:, 0]) + o[:, 1]
    return J.stack(c, 1)
def decode(p, z):
    c = [z[:, 0], z[:, 1], z[:, 2]]
    for k, (A, B) in reversed(list(enumerate(p))):
        o = net(np.asarray(A), np.asarray(B), c[(k + 1) % 3], c[(k + 2) % 3], np); c[k % 3] = (c[k % 3] - o[:, 1]) * np.exp(-o[:, 0])
    return np.stack(c, 1)

def loss(p, x):
    z = encode(p, x); n = len(z); q = (z * z).sum(1); d = z @ z.T
    broken = ((J.exp(d - (q[:, None] + q) / 2) * (d - (q[:, None] * q - d * d) / 2)).sum() - q.sum()) / (n * (n - 1))
    m = z.mean(0); C = (z - m).T @ (z - m) / n
    return 100 * broken + (m * m).sum() + ((C - J.eye(3)) ** 2).sum()

def train(law, g, steps):
    p = [[g.normal(size=(UNITS, 3)) * .7, np.zeros((2, UNITS + 1))] for _ in range(6)]
    m = v = jax.tree.map(J.zeros_like, p); slope = jax.jit(jax.grad(loss))
    for t in range(1, steps + 1):
        d = jax.tree.map(lambda *a: sum(a) / BATCHES, *[slope(p, draw(law, BATCH, g)) for _ in range(BATCHES)])
        r = .01 * min(1, 2 * (1 - t / steps) + .02)
        m = jax.tree.map(lambda a, b: .9 * a + .1 * b, m, d); v = jax.tree.map(lambda a, b: .999 * a + .001 * b * b, v, d)
        p = jax.tree.map(lambda q, a, b: q - r * (a / (1 - .9 ** t)) / (J.sqrt(b / (1 - .999 ** t)) + 1e-8), p, m, v)
    return p

def speeds(p, x):
    z = np.asarray(encode(p, x)); mu = z.mean(0); l, v = np.linalg.eigh(np.cov(z.T, bias=True))
    R = v / np.sqrt(l) @ v.T; Ri = v * np.sqrt(l) @ v.T; w = (z - mu) @ R; h = 1e-4; rows = []
    for A in SO3:
        d = (decode(p, (w + h * w @ A.T) @ Ri + mu) - decode(p, (w - h * w @ A.T) @ Ri + mu)) / (2 * h)
        rows.append([d[:, 2] / x[:, 2].std(), 2 * (d[:, 0] * x[:, 0] + d[:, 1] * x[:, 1]) / (x[:, 0] ** 2 + x[:, 1] ** 2).std()])
    rows = np.array(rows)
    return np.linalg.eigvalsh(np.einsum("ajn,bjn->ab", rows, rows) / len(x))

def job(a):
    law, seed, steps = a; g = np.random.default_rng([9, seed]); p = train(law, g, steps); x = draw(law, 2000, g)
    before = discover(x, g, raw=True); after = discover(np.asarray(encode(p, x)), g, raw=True)
    return seed, before[0], after[0], [round(float(q[2]), 4) for q in after[3]], speeds(p, x).round(3)

if __name__ == "__main__":
    law = sys.argv[1] if len(sys.argv) > 1 else "spindle"; steps = int(sys.argv[2]) if len(sys.argv) > 2 else 700
    after = []
    with get_context("spawn").Pool(4) as P:
        for r in P.imap(job, [(law, s, steps) for s in range(20, 32)]):
            after.append(r[2]); print(*r, flush=True)
    print(law, steps, "steps, counts after:", {c: after.count(c) for c in sorted(set(after))})
