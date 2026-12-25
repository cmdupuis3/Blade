"""How many symmetries can the dynamics allow at most? No encoder needed.

A connected compact symmetry fixes every isolated fixed point of the dynamics and
commutes with the Jacobian there, whose eigenvalues no change of coordinates alters.
In three dimensions: three different real eigenvalues allow 0, a triple one allows 3,
anything else 1. The Jacobian is fitted from pairs; a count is ruled out only when the
Jacobian is more than 3 times its uncertainty away from every matrix that allows it.
The factor was 2 at first and was raised after `shrink` failed; the scores below are on
laws drawn after that. Lines: what the law allows, sample size, the caps found (`None`:
no usable fixed point, or one that may not be isolated). `lie.allowed` in
stdlib/lie.blade is the same screen. `*` marks the laws of check_pairs.py. Under a minute.
"""
import os; os.environ["OPENBLAS_NUM_THREADS"] = "1"
import numpy as np, itertools
from check_pairs import pairs, TRUE

def feats(d,deg):
    return np.stack([np.prod([d[:,i] for i in c],0) if c else np.ones(len(d)) for k in range(deg+1) for c in itertools.combinations_with_replacement(range(3),k)],1)
def fit(X,Y,c,h,deg):
    d=(X-c)/h;w=np.exp(-(d*d).sum(1)/4);F=feats(d,deg)*w[:,None]   # weight^2 = exp(-d2/2)
    A=F.T@F;b=np.linalg.solve(A+1e-10*np.trace(A)/len(A)*np.eye(len(A)),F.T@((Y-c)*w[:,None]));return b[0],b[1:4].T/h,(w*w).sum()
def point(X,Y,h,deg,c=None):
    s=X.std(0).mean();best=None
    for c0 in ([c] if c is not None else [X[k] for k in np.argsort(((Y-X)**2).sum(1))[:4]]):
        c1=c0.copy()
        for _ in range(25):
            a,J,n=fit(X,Y,c1,h*s,deg)
            st=np.linalg.solve(np.eye(3)-J,a);q=np.linalg.norm(st);c1=c1+st*min(1,.5/max(q,1e-12))
            if abs(c1-X.mean(0)).max()>6 or q<1e-9:break
        if q<1e-6 and (best is None or n>best[2]):best=(c1,J,n)
    return best
FITS=((3,.45),(3,.6),(4,.6),(4,.8))
def merge(J):
    I=np.eye(3);m=np.trace(J)/3;R=np.linalg.norm(J-m*I,2);Z=[]
    P=[np.trace(np.linalg.matrix_power((J-m*I)/max(R,1e-300),k)) for k in range(5)]
    if np.linalg.eigvalsh(np.array([[P[i+j] for j in range(3)] for i in range(3)]))[0]<=1e-12:return 0.
    zs=np.linspace(m-R,m+R,81);g=np.r_[0,np.exp(np.linspace(-9,2,45))]
    A=np.zeros((81,46,6,6))
    for i in range(3):
        for j in range(3):A[:,:,i,j]=J[i,j];A[:,:,i+3,j+3]=J[i,j]
    for i in range(6):A[:,:,i,i]-=zs[:,None]
    for i in range(3):A[:,:,i,i+3]=g[None]
    return np.linalg.svd(A,compute_uv=False)[:,:,4].max(1).min()
def pull(X,Y,c,J,F,h,deg):
    """a limit on what noise in the measured state does to the Jacobian. All fits share it, so
    their disagreement misses it. E[true | measured x] = x + N grad log p(x) (Tweedie), so the
    slopes lose J N H with H = -hess log p. The fit's residual is R = N' + J N J^T, N' the noise of
    the next state, so J N <= R J^-T whatever N' is; the samples' weighted covariance is
    (H + 1/h^2)^-1."""
    d=(X-c)/h;w=np.exp(-(d*d).sum(1)/4);G=F(d,deg)*w[:,None];A=G.T@G;T=(Y-c)*w[:,None];t=(w*w).sum()
    e=T-G@np.linalg.solve(A+1e-10*np.trace(A)/len(A)*np.eye(len(A)),G.T@T);m=(X-(w*w)@X/t)*w[:,None]
    return e.T@e/max(t-(w**4).sum()/t*len(A),1.)@np.linalg.inv(J).T@(np.linalg.inv(m.T@m/t)-np.eye(len(J))/h**2)
def screen(X,Y,g,boots=6,guard=False):
    m=X.mean(0);l,v=np.linalg.eigh(np.cov(X.T));R=v/np.sqrt(l);X=(X-m)@R;Y=(Y-m)@R
    b=point(X,Y,*FITS[0][::-1])
    if b is None or b[2]<60:return None
    Js=[]
    for i in range(boots+1):
        k=np.arange(len(X)) if i==0 else g.integers(0,len(X),len(X))
        for d,h in FITS:
            q=point(X[k],Y[k],h,d,b[0])
            if q is not None and q[2]>=60:Js.append(q[1])
    if len(Js)<.8*28:return None
    J=np.mean(Js,0);r=max(max(np.linalg.norm(a-J,2) for a in Js),np.linalg.norm(pull(X,Y,b[0],J,feats,.6,4),2) if guard else 0)
    iso=np.linalg.svd(np.eye(3)-J,compute_uv=False)[-1]/r
    return np.linalg.svd(J-np.trace(J)/3*np.eye(3),compute_uv=False)[0]/r,merge(J)/r,iso,r
def randlaw(kind,g):
    """dynamics with a known Jacobian at 0, seen through a random smooth change of coordinates"""
    from scipy.spatial.transform import Rotation as Ro
    if kind=='all':D=g.uniform(.3,.9)*np.eye(3)
    elif kind=='pair':a=g.uniform(.3,.9);D=np.diag([a,a,g.uniform(.3,.9)])
    elif kind=='turn':a=g.uniform(.4,.9);t=g.uniform(.3,1.2);D=np.array([[a*np.cos(t),-a*np.sin(t),0],[a*np.sin(t),a*np.cos(t),0],[0,0,g.uniform(.3,.9)]])
    else:
        q=np.sort(g.uniform(.2,.95,3))
        while min(np.diff(q))<.1:q=np.sort(g.uniform(.2,.95,3))
        D=np.diag(q)
    if kind=='all':nl=lambda z:z/np.sqrt(1+.2*(z*z).sum(1))[:,None]
    elif kind in('pair','turn'):
        c1,c2=g.uniform(-.3,.3,2);nl=lambda z:np.c_[z[:,:2]*(1+c1*np.tanh(z[:,2:])),z[:,2]+c2*np.tanh((z[:,:2]**2).sum(1))]
    else:
        C=g.uniform(-.4,.4,(3,3));nl=lambda z:z+np.tanh(z)**2@C
    M=np.eye(3)+g.uniform(-.3,.3,(3,3));B=g.uniform(-.4,.4,(3,3,3));w1=g.uniform(-.5,.5,6)
    def ob(z):
        z=z@M.T;a,b,c=z.T;a=a+w1[0]*b*np.tanh(b)+w1[1]*np.sin(c);b=b*np.exp(w1[2]*np.tanh(a))+w1[3]*np.tanh(c)**2;c=c+w1[4]*np.sin(a)+w1[5]*np.tanh(b);return np.c_[a,b,c]
    def draw(n):
        z=g.normal(size=(n,3))*np.where(g.random(n)<.5,.6,1.3)[:,None];return ob(z),ob(nl(z)@D.T)
    return draw,D
def job(a):
    kind,k,n=a;g=np.random.default_rng([1300,k,n,len(kind),ord(kind[0])])
    X,Y=pairs(kind,n,g)[:2] if k>=1000 else randlaw(kind,g)[0](n)
    s=screen(X,Y,g);return kind+('*' if k>=1000 else ''),n,None if s is None or s[2]<3 else 0 if s[1]>3 else 1 if s[0]>3 else 3
if __name__=='__main__':
    from multiprocessing import Pool;from collections import Counter
    J=[(t,1000+k,2000) for t in TRUE for k in range(20)]+[(t,k,n) for n in(1000,2000) for t in('all','pair','turn','apart') for k in range(100)];o={}
    with Pool(4) as p:
        for a,n,c in p.imap_unordered(job,J,chunksize=4):o.setdefault((a,n),[]).append(str(c))
    for k,v in o.items():print(k,dict(Counter(v)))
