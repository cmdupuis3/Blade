"""How often `lie.discover` (stdlib/lie.blade) counts a law's symmetries right.

A numpy replay of the function: same statistic, same thresholds, other random signs.
The thresholds RES and CLO were chosen on the laws in DEV with seeds 0 and 1, then
frozen; this script scores them on seed 2 and on the laws in HELD, which were first
drawn for the scoring. Every line is right / cannot tell / wrong, then per law, with
the wrong counts in brackets and the median detectable break. About two minutes.

The law `diag2` is drawn as two planes turned together, count 1, but its whitened
version is within 1e-3 (relative) of a round cloud in four dimensions, count 6: a law
whose symmetries are broken by less than the resolution. It is not scored.
"""
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
from multiprocessing import Pool
import numpy as np

hv=lambda g,n:np.where(g.random(n)<.5,.5,1.5)[:,None]
def rots(g,n):
    q=g.normal(size=(n,4));q/=np.linalg.norm(q,axis=1)[:,None];w,x,y,z=q.T
    return np.array([[1-2*(y*y+z*z),2*(x*y-z*w),2*(x*z+y*w)],[2*(x*y+z*w),1-2*(x*x+z*z),2*(y*z-x*w)],[2*(x*z-y*w),2*(y*z+x*w),1-2*(x*x+y*y)]]).transpose(2,0,1)
def draw(law,n,g):
    N=lambda k:g.normal(size=(n,k))
    bi=lambda:np.sign(N(1))*(1+.3*N(1))
    if law=='so3':return N(3)*hv(g,n)
    if law=='so2':return np.c_[N(2)*hv(g,n),N(1)]
    if law=='none3':return np.c_[N(1)*hv(g,n),N(1),bi()]
    if law=='skew':
        x=N(3)*hv(g,n);return np.c_[x[:,:2],x[:,2:]+.25*x[:,2:]**2]
    if law=='so4':return N(4)*hv(g,n)
    if law=='so3+1':return np.c_[N(3)*hv(g,n),bi()]
    if law=='so2xso2':return np.c_[N(2)*hv(g,n),(lambda z:z/np.sqrt((z**2).sum(1)/2+.3)[:,None])(N(2))]
    if law=='diag2':                                  # two planes turned together
        r=hv(g,n);a=N(2)*r;return np.c_[a,.8*a*np.sqrt(.5+g.random((n,1)))+.6*N(2)*r]
    if law=='pair2':
        t=2*np.pi*g.random(n);f=lambda p:np.c_[np.cos(t+p),np.sin(t+p)];return np.c_[f(0)*(1+.3*N(1)),f(1.)*(1+.3*N(1))]
    if law=='none4':return np.c_[N(1)*hv(g,n),N(1),bi(),g.random((n,1))]
    if law=='so3xso2':return np.c_[N(3)*hv(g,n),(lambda z:z/np.linalg.norm(z,axis=1)[:,None])(N(2))*(1+.3*N(1))]
    if law=='spin2':                                  # so(3) acting irreducibly on R^5
        R=rots(g,n);D=np.diag([1.,.1,-1.1]);Q=R@D@R.transpose(0,2,1)*(1+.2*N(1))[:,None];s=np.sqrt(2)
        return np.c_[s*Q[:,0,1],s*Q[:,1,2],s*Q[:,0,2],(Q[:,0,0]-Q[:,1,1])/s,Q[:,2,2]*np.sqrt(1.5)]
    if law=='cube':return g.random((n,3))-.5
    if law=='two vectors':                            # so(3) on x and y together
        R=rots(g,n);a=np.array([1.,0,0]);b=np.array([.5,.9,0.]);return np.c_[R@a*(1+.3*N(1)),R@b*(1+.3*N(1))]
    if law=='so2+2':return np.c_[N(2)*hv(g,n),bi(),g.random((n,1))]
    if law=='none5':return np.c_[N(1)*hv(g,n),N(1),bi(),g.random((n,1)),g.exponential(size=(n,1))]
TRUE={'so3':3,'so2':1,'none3':0,'skew':1,'so4':6,'so3+1':3,'so2xso2':2,'diag2':1,'pair2':1,'none4':0,'so3xso2':4,'spin2':3,'none5':0,'cube':0,'two vectors':3,'so2+2':1}
def white(x):
    x=x-x.mean(0);l,v=np.linalg.eigh(x.T@x/len(x));return x@v/np.sqrt(l)@v.T
RES=.01;CLO=.1
def discover(x,g,draws=400,raw=False):
    z=white(x);n,d=z.shape;s2=d/3;e=d+1;p=d*e;x1=np.c_[z,np.ones(n)]
    q=(z**2).sum(1);K=np.exp(-(q[:,None]+q-2*z@z.T)/2/s2);np.fill_diagonal(K,0)
    T=(K@np.einsum('br,bl,bt->brlt',x1,x1,x1).reshape(n,-1)).reshape(n,e,e,e)
    W=np.einsum('rl,at->arlt',np.eye(d),T[:,d,d]/s2)-(np.einsum('ar,al,at->arlt',z,z,T[:,d,d])-np.einsum('ar,alt->arlt',z,T[:,d,:d])-np.einsum('al,art->arlt',z,T[:,:d,d])+T[:,:d,:d])/s2**2
    H=np.einsum('as,arlt->rslt',x1,W).reshape(p,p)/n/(n-1);H=(H+H.T)/2;lam,V=np.linalg.eigh(H);B=V.T.reshape(p,d,e);k=d*(d-1)//2
    h=H.reshape(d,e,d,e);ref=np.mean([(h[i,j,i,j]+h[j,i,j,i]+2*h[i,j,j,i])/2 for i in range(d) for j in range(i)])
    f=np.einsum('irs,as->iar',B[:k],x1);P=np.einsum('iar,arlt,jlt->aij',f,W,B,optimize=True)/n/(n-1)
    w=np.where(g.random((draws,n))<.5,-1.,1.);Z=np.einsum('ca,aij->cij',w,P,optimize=True)
    base=[]
    for u in f:
        c=u@z.T;s=(z*u).sum(1);m=K*(u@u.T/s2-(s[:,None]-c)*(c.T-s)/s2**2);base.append(((w@m)*w).sum(1)/n/(n-1))
    cb=np.cumsum(base,0);out=[]
    for m in range(1,k+1):
        nul=cb[m-1]-(Z[:,:m,m:]**2/np.maximum(lam[m:],1e-12)).sum((1,2));t=lam[:m].sum()
        out.append((int((nul>=t).sum()),3*nul.std()/ref/m,lam[m-1]/ref))
    hi=max([i+1 for i in range(k) if out[i][0]>=1]+[0]);lo=max([i+1 for i in range(k) if (1+out[i][0])/(draws+1)>.05]+[0])
    A=B[:,:,:d];cl=0.
    if hi>1:
        G=np.array([a/np.linalg.norm(a) for a in A[:hi]]);F=G.reshape(hi,-1)
        for a in G:
            for b in G:
                c=(a@b-b@a).ravel();cl+=c@c-((F@c)**2).sum()
        cl/=2*hi
    v=hi if hi==lo and (hi==0 or (out[hi-1][1]<=RES and cl<=CLO)) else -1
    return (v,hi,lo,out,cl,lam,ref,A) if raw else (v,hi,lo,out[hi-1][1] if hi else 0,cl)
def job(a):
    law,n,k,off=a;g=np.random.default_rng([off,n,k,sum(map(ord,law))]);return discover(draw(law,n,g),g)
def score(laws,ns,R,off):
    J=[(l,n,k,off) for n in ns for l in laws for k in range(R)]
    with Pool(4) as p:r=p.map(job,J,chunksize=2)
    for n in ns:
        tot=np.zeros(3,int);line=[]
        for l in laws:
            q=[y for x,y in zip(J,r) if x[0]==l and x[1]==n];v=np.array([y[0] for y in q]);c=[int((v==TRUE[l]).sum()),int((v<0).sum()),int(((v>=0)&(v!=TRUE[l])).sum())];tot+=c
            line.append('%s %d/%d/%d%s res %.3f'%(l,*c,[int(a) for a in v if a>=0 and a!=TRUE[l]] or '',np.median([y[3] for y in q])))
        print(n,'right/cannot/wrong',tot,'|',' ; '.join(line),flush=True)
DEV=['so3','so2','none3','skew','so4','so3+1','so2xso2','pair2','none4','so3xso2','spin2','none5']
HELD=['cube','two vectors','so2+2']
if __name__=='__main__':
    score(DEV,(1000,2000),20,2);score(HELD,(500,1000,2000),20,2)
