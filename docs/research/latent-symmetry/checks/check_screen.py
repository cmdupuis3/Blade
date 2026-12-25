"""How many symmetries can the dynamics allow at most? No encoder needed.

A connected compact symmetry fixes every isolated fixed point of the dynamics and
commutes with the Jacobian there, whose eigenvalues no change of coordinates alters.
In three dimensions: three different real eigenvalues allow 0, a triple one allows 3,
anything else 1. The Jacobian is fitted from pairs; a count is ruled out only when the
Jacobian is more than 3 times its uncertainty away from every matrix that allows it.
The factor was 2 at first and was raised after `shrink` failed; the scores below are on
laws drawn after that. Lines: what the law allows, sample size, the caps found (`None`:
no usable fixed point). `*` marks the laws of check_pairs.py. Under a minute.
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
def merge_distance(A):
    """2-norm distance to the nearest matrix with a double eigenvalue (Malyshev)."""
    n=len(A);I=np.eye(n)
    def f(z):
        M=A-z*I
        s=lambda t:np.linalg.svd(np.block([[M,np.exp(t)*I],[0*I,M]]),compute_uv=False)[2*n-2]
        ts=np.linspace(-9,2,23);v=[s(t) for t in ts];k=int(np.argmax(v));a,b=ts[max(k-1,0)],ts[min(k+1,22)]
        for _ in range(14):
            c,d=a+(b-a)/3,b-(b-a)/3
            if s(c)<s(d):a=c
            else:b=d
        return s((a+b)/2)
    e=np.sort(np.linalg.eigvals(A).real);return min(f(z) for u,v in zip(e[:-1],e[1:]) for z in np.linspace(u,v,13))
def screen(X,Y,g,boots=6):
    m=X.mean(0);l,v=np.linalg.eigh(np.cov(X.T));R=v/np.sqrt(l);X=(X-m)@R;Y=(Y-m)@R;Js=[];c=[]
    for i in range(boots+1):
        k=np.arange(len(X)) if i==0 else g.integers(0,len(X),len(X))
        for d,h in FITS:
            b=point(X[k],Y[k],h,d,c[0] if c else None)
            if b is None or b[2]<60:continue
            Js.append(b[1]);c.append(b[0])
    if len(Js)<.8*(boots+1)*len(FITS):return None
    J=np.mean(Js,0);r=max(np.linalg.norm(a-J,2) for a in Js);e=np.linalg.eigvals(J)
    s3=np.linalg.svd(J-np.trace(J)/3*np.eye(3),compute_uv=False)[0]
    circle=0. if abs(e.imag).max()>1e-9 else merge_distance(J)
    return s3/r,circle/r,np.sort_complex(e).round(3),r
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
def cap(s):
    if s is None:return None
    return 0 if s[1]>3 else 1 if s[0]>3 else 3
def jb(a):
    kind,k,n=a
    if kind in TRUE and k>=1000:
        g=np.random.default_rng([78,k,n]);X,Y,_,_=pairs(kind,n,g);s=screen(X,Y,g)
    else:
        g=np.random.default_rng([900,k,n,len(kind),ord(kind[0])]);dr,D=randlaw(kind,g);X,Y=dr(n);s=screen(X,Y,g)
    return kind+('*' if k>=1000 else ''),n,cap(s),s and (round(s[0],1),round(s[1],1))
if __name__=='__main__':
    from multiprocessing import Pool;from collections import Counter
    J=[(t,1000+k,2000) for t in TRUE for k in range(20)]+[(t,k,n) for n in(1000,2000) for t in('all','pair','turn','apart') for k in range(100)]
    o={}
    with Pool(4) as p:
        for a,n,c,s in p.imap_unordered(jb,J,chunksize=4):o.setdefault((a,n),[]).append((c,s))
    for k,v in o.items():print(k,dict(Counter(str(c) for c,_ in v)),[s for _,s in v][:4] if '*' in k[0] else '')
