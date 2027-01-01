"""Do dynamics with position AND velocity stop an encoder from inventing a symmetry?

The lens acts on positions, x = W(q), and its derivative on velocities. So does the
encoder, so a symmetry is one of space. (An encoder of the whole phase space would also
meet rotations of each oscillator's own (q, v) plane, which every damped oscillator has.)
A sample is position, velocity, next position, next velocity: four vectors that one
generator must turn together. No translation acts on a velocity.

    python check_motion.py true                 # counts and caps, no encoder
    python check_motion.py screen               # the cap on random laws and lenses
    python check_motion.py train [steps] [laws] [seeds] [still] [so2]   # `still`: no next state, the control
"""
import os, sys
os.environ["XLA_FLAGS"] = "--xla_cpu_multi_thread_eigen=false"; os.environ["OPENBLAS_NUM_THREADS"] = "1"
import numpy as np, time, itertools
from multiprocessing import get_context
import jax, jax.numpy as J
import check_invented as ci, check_pairs as cp, check_screen as cs

TRUE = dict(central=3, axis=1, springs=0, lumps=0, linear=0)    # count of (points and law)
CAP  = dict(central=3, axis=1, springs=0, lumps=3, linear=3)    # what the law alone allows
def force(law, q, v):
    a, b, c = q.T; r2 = (q*q).sum(1)
    if law in ('central', 'lumps'): return -1.5*q/np.sqrt(1+.3*r2)[:, None]
    if law == 'linear': return -1.5*q-.3*v
    if law == 'axis':
        w = .9+.5*np.tanh(c); h = a*a+b*b; k = 1.2/np.sqrt(1+.2*h)
        return np.c_[-k*a-w*v[:, 1], -k*b+w*v[:, 0], -2.4*c+.5*np.tanh(h)]-.2*v
    return np.c_[-.8*a+.4*np.tanh(b)**2, -1.8*b+.4*np.tanh(c)**2, -3.2*c+.4*np.tanh(a)**2]-.2*v
def flow(law, q, v, dt=.8, n=16):
    h = dt/n; f = lambda q, v: (v, force(law, q, v))
    for _ in range(n):
        a = f(q, v); b = f(q+h/2*a[0], v+h/2*a[1]); c = f(q+h/2*b[0], v+h/2*b[1]); d = f(q+h*c[0], v+h*c[1])
        q, v = [x+h/6*(a[i]+2*b[i]+2*c[i]+d[i]) for i, x in enumerate((q, v))]
    return q, v
def latent(law, n, g):
    q = g.normal(size=(n, 3)); s = cp.hv(g, n); v = 1.2*g.normal(size=(n, 3))
    if law == 'central': q = q*s
    elif law == 'axis': q = np.c_[q[:, :2]*s, q[:, 2]]
    else:       # lopsided points, in position and in velocity
        lump = lambda z: np.c_[z[:, :1]*cp.hv(g, n), np.sign(z[:, 1:2])*(1+.4*g.normal(size=(n, 1))), z[:, 2]]
        q = lump(q); v = 1.2*lump(v/1.2)[:, [1, 2, 0]]
    return np.stack([q, v, *flow(law, q, v)], 1)
def lens(z, back=False):
    def W(z):
        a, b, c = z[:, 0], z[:, 1], z[:, 2]; a = a+.5*J.tanh(b)*b; c = c*J.exp(.4*J.tanh(a))+.5*J.sin(b); b = b+.5*J.tanh(c-.5*a); return J.stack([a, b, c], 1)
    return push(W, z)
def push(F, x):
    """x: sample, (q, v, q', v'), 3, or without the next state"""
    a, b = jax.jvp(F, (x[:, 0],), (x[:, 1],))
    if x.shape[1] == 2: return J.stack([a, b], 1)
    c, d = jax.jvp(F, (x[:, 2],), (x[:, 3],)); return J.stack([a, b, c, d], 1)
jlens = jax.jit(lens)

def count(x, g, draws=400):
    """check_pairs.discover_steps, with velocities neither centred nor translated"""
    import inspect
    global _d
    if '_d' not in globals():
        s = inspect.getsource(cp.discover_steps)
        s = s.replace("f=f-f.mean(0);", "f=(x-PT*x[:,::2].mean((0,1))).reshape(-1,d);").replace("np.ones((n,S,1))", "np.broadcast_to(PT,(n,S,1))").replace("def discover_steps", "def _d")
        assert s.count("PT") == 2
        ns = dict(cp.__dict__, PT=None); exec(s, ns); _d = ns['_d']
    _d.__globals__['PT'] = np.array([1., 0, 1, 0])[None, :x.shape[1], None]
    return _d(np.asarray(x, float), g, draws)

# ---- the cap: at rest, a symmetry of space commutes with each 3 x 3 block of the Jacobian ----
def feats(d, deg):
    return np.stack([np.prod([d[:, i] for i in c], 0) if c else np.ones(len(d)) for k in range(deg+1) for c in itertools.combinations_with_replacement(range(6), k)], 1)
def fit(X, Y, c, h, deg):
    d = (X-c)/h; w = np.exp(-(d*d).sum(1)/4); F = feats(d, deg)*w[:, None]
    A = F.T@F; b = np.linalg.solve(A+1e-10*np.trace(A)/len(A)*np.eye(len(A)), F.T@((Y-c)*w[:, None])); return b[0], b[1:7].T/h, (w*w).sum()
FITS = ((3, .5), (3, .6), (4, .6), (4, .8))   # chosen on 16 laws a kind (seed 54), scored on others
def point(X, Y, h, deg, c):
    c = c.copy()
    for _ in range(25):
        a, D, n = fit(X, Y, c, h, deg); st = np.linalg.solve(np.eye(6)-D, a); q = np.linalg.norm(st); c = c+st*min(1, .5/max(q, 1e-12))
        if abs(c).max() > 6: return None
        if q < 1e-9: break
    return (c, D, n) if q < 1e-6 else None
def screen(x, g, boots=6, guard=True):
    m = x[:, 0].mean(0); l, V = np.linalg.eigh(np.cov(x[:, 0].T)); R = V/np.sqrt(l); s = (x[:, 1]@R).std()
    X = np.c_[(x[:, 0]-m)@R, x[:, 1]@R/s]; Y = np.c_[(x[:, 2]-m)@R, x[:, 3]@R/s]; best = None
    for i in np.argsort(((Y-X)**2).sum(1))[:4]:
        q = point(X, Y, *FITS[1][::-1], X[i])
        if q and (best is None or q[2] > best[2]): best = q
    if best is None: return None
    Js = []
    for i in range(boots+1):
        k = np.arange(len(X)) if i == 0 else g.integers(0, len(X), len(X))
        for d, h in FITS:
            q = point(X[k], Y[k], h, d, best[0])
            if q: Js.append(q[1])
    if len(Js) < .8*len(FITS)*(boots+1): return None
    D = np.mean(Js, 0); more = cs.pull(X, Y, best[0], D, feats, .8, 4) if guard else 0*D
    iso = np.linalg.svd(np.eye(6)-D, compute_uv=False)[-1]/max(max(np.linalg.norm(a-D, 2) for a in Js), np.linalg.norm(more, 2))
    if iso < 3: return None, iso
    e = []
    for i in (0, 3):
        for j in (0, 3):
            B = D[i:i+3, j:j+3]; r = max(max(np.linalg.norm(a[i:i+3, j:j+3]-B, 2) for a in Js), np.linalg.norm(more[i:i+3, j:j+3], 2))
            e.append((np.linalg.svd(B-np.trace(B)/3*np.eye(3), compute_uv=False)[0]/r, cs.merge(B)/r))
    return min(0 if b > 3 else 1 if a > 3 else 3 for a, b in e), iso, np.round(e, 1).tolist()
def random_law(kind, g):
    """stiffness and turning with a known symmetry at rest, mild nonlinear terms that keep it, friction 0 to 0.4, a random lens"""
    k = np.sort(g.uniform(.6, 4, 3)); w = 0.
    while np.diff(k).min() < .4: k = np.sort(g.uniform(.6, 4, 3))
    if kind != 'none': k[1] = k[0]
    if kind in ('all', 'turn'): k[2] = k[0]
    if kind == 'turn': w = g.uniform(.4, 1.2)
    c = g.uniform(0, .4); e = g.uniform(-.3, .3, 3); C = g.uniform(-.3, .3, (3, 3))
    def force(_, q, v):
        r2 = (q*q).sum(1)[:, None]; h = (q[:, :2]**2).sum(1)[:, None]; F = -k*q/np.sqrt(1+.2*r2)-c*v
        if kind == 'none': return F+np.tanh(q)**2@C
        if kind != 'all': F = F+np.c_[w*np.c_[-v[:, 1], v[:, 0]]+e[0]*np.tanh(q[:, 2:])*q[:, :2], e[1]*np.tanh(h)]
        return F
    M = np.eye(3)+g.uniform(-.3, .3, (3, 3)); t = g.uniform(-.5, .5, 6)
    def W(z):
        a, b, c = z@M[0], z@M[1], z@M[2]; a = a+t[0]*b*J.tanh(b)+t[1]*J.sin(c); b = b*J.exp(t[2]*J.tanh(a))+t[3]*J.tanh(c)**2; return J.stack([a, b, c+t[4]*J.sin(a)+t[5]*J.tanh(b)], 1)
    return force, W
def jscreen(a):
    global force
    kind, k = a; g = np.random.default_rng([55, k, len(kind), ord(kind[0])]); force, W = random_law(kind, g)
    q = g.normal(size=(4000, 3))*cp.hv(g, 4000); v = 1.2*g.normal(size=q.shape); r = screen(np.asarray(push(W, np.stack([q, v, *flow('', q, v)], 1)), float), g)
    n = r is None or r[0] is None
    # margins: how close the evidence comes to ruling out what the law allows (3 would be a mistake)
    return kind, 'no answer' if n else 'cap %d' % r[0], None if n or kind == 'none' else max(e[0 if kind == 'all' else 1] for e in r[2])
def jtrue(a):
    law, k = a; g = np.random.default_rng([31, k]); z = latent(law, 2000, g); x = np.asarray(jlens(z), float)
    c = count(z, g); w = count(x, g); X = np.asarray(jlens(latent(law, 4000, g)), float); return law, k, 'no lens', c[0], [o[2] for o in c[3]], 'lens', w[0], 'cap', screen(X, g)

def loss(p, X, tgt):
    """aim: so(3), or the turns about the third axis, look exact on the encoded samples; pooled covariance held at 1"""
    n, S, _ = X.shape; v = push(lambda x: ci.encode(p, x), X); m = v[:, ::2].mean((0, 1)); z = v.reshape(-1, 3)
    C = z.T@z/len(z); s2 = float(S); q = (v*v).sum((1, 2)); d = J.einsum('asi,bsi->ab', v, v)
    if tgt == 3: D = d; own = q; c = J.einsum('asi,bsj->abij', v, v); c2 = ((c-c.transpose(0, 1, 3, 2))**2).sum((2, 3))/4
    else:
        h = v[:, :, :2]; D = J.einsum('asi,bsi->ab', h, h)/2; own = (h*h).sum((1, 2))/2; e = J.einsum('as,bs->ab', v[:, :, 0], v[:, :, 1]); c2 = (e-e.T)**2/2
    K = J.exp((d-(q[:, None]+q)/2)/s2); br = ((K*(D/s2-c2/s2**2)).sum()-own.sum()/s2)/n/(n-1)
    return 100*(3/tgt)*br+(m*m).sum()+((C-J.eye(3))**2).sum(), br
def train(law, tgt, seed, steps, S=4):
    g = np.random.default_rng([41, seed, tgt, sum(map(ord, law))]); p = [[g.normal(size=(16, 3))*.7, np.zeros((2, 17))] for _ in range(6)]
    B = 4; G = jax.vmap(jax.grad(lambda p, x: loss(p, x, tgt)[0]), (None, 0))
    @jax.jit
    def step(p, m, v, X, t, r):
        d = jax.tree.map(lambda a: a.mean(0), G(p, X)); m = jax.tree.map(lambda a, b: .9*a+.1*b, m, d); v = jax.tree.map(lambda a, b: .999*a+.001*b*b, v, d)
        return jax.tree.map(lambda q, a, b: q-r*(a/(1-.9**t))/(J.sqrt(b/(1-.999**t))+1e-8), p, m, v), m, v
    m = v = jax.tree.map(J.zeros_like, p)
    for t in range(1, steps+1):
        X = jlens(latent(law, 256*B, g))[:, :S].reshape(B, 256, S, 3); p, m, v = step(p, m, v, X, float(t), .01*min(1, 2*(1-t/steps)+.02))
    return p
def false_part(p, z, u, G, law):
    """each found generator carried back to the law's own positions: the share that no true rotation explains"""
    if CAP[law] == 0: return None
    F = lambda q: ci.encode(p, lens(J.stack([q, 0*q, q, 0*q], 1))[:, 0]); q = z[:, 0]; w = np.asarray(u[:, 0]); f = np.asarray(u)-np.array([1., 0, 1, 0])[None, :u.shape[1], None]*np.asarray(u[:, ::2]).mean((0, 1))
    l, V = np.linalg.eigh(f.reshape(-1, 3).T@f.reshape(-1, 3)/f.size*3); S = V/np.sqrt(l)@V.T; Si = np.linalg.inv(S)
    D = np.stack([np.asarray(jax.jvp(F, (q,), (np.broadcast_to(e, q.shape),))[1]) for e in np.eye(3)], 2); T = [q@A.T for A in ci.SO3[:1 if law == 'axis' else 3]]; M = np.stack([t.ravel() for t in T], 1); o = []
    for A in G:
        b = np.linalg.solve(D, (f[:, 0]@(Si@A@S).T)[:, :, None]).ravel(); o.append(round(float(((b-M@np.linalg.lstsq(M, b, rcond=None)[0])**2).sum()/(b@b)), 3))
    return o
def job(a):
    law, tgt, seed, steps, S = a; t = time.time(); p = train(*a); g = np.random.default_rng([42, seed]); z = latent(law, 2000, g); x = jlens(z)[:, :S]
    u = push(lambda x: ci.encode(p, x), x); c = count(u, g); pos = cp.discover_steps(np.asarray(u[:, :1]), g)
    return law, 'pairs' if S == 4 else 'still', steps, 'aim so%d' % (3 if tgt == 3 else 2), seed, 'count', c[0], [float(o[2]) for o in c[3]], 'positions alone', pos[0], 'false', false_part(p, z, u, c[4], law) if c[0] > 0 else '-', 'aim %.4f' % float(loss(p, x, tgt)[1]), round(time.time()-t)

if __name__ == "__main__":
    if sys.argv[1] == 'true':
        with get_context("spawn").Pool(4) as P:
            for r in P.imap(jtrue, [(l, k) for l in TRUE for k in range(4)]): print(*r, flush=True)
    elif sys.argv[1] == 'screen':
        from collections import Counter
        with get_context("spawn").Pool(4) as P: R = P.map(jscreen, [(t, k) for t in ('all', 'pair', 'turn', 'none') for k in range(60)], 1)
        o = Counter(r[:2] for r in R)
        for k in sorted(o): print(*k, o[k], 'largest evidence against a possible symmetry', max([r[2] for r in R if r[:2] == k and r[2] is not None], default='-'))
    else:
        steps = int(sys.argv[2]) if len(sys.argv) > 2 else 3000; laws = sys.argv[3].split(',') if len(sys.argv) > 3 else list(TRUE)
        seeds = int(sys.argv[4]) if len(sys.argv) > 4 else 4
        with get_context("spawn").Pool(4) as P:
            for r in P.imap_unordered(job, [(l, t, k, steps, 2 if 'still' in sys.argv else 4) for l in laws for t in ((1,) if 'so2' in sys.argv else (3, 1)) for k in range(seeds)]): print(*r, flush=True)
